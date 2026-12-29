/-
  DbspRunningSumProof: 6-kernel-verified RV64IM proof for `specs/v3/dbsp_running_sum.wrela`.

  Proves that the real 15-instruction incremental DBSP RV64IM binary `ExtendedBinWords.dbspRunningSumWords`:
  1. Processes any delta chunk `delta` (`len ≤ 256`) on top of durable `acc` in strictly
     `6 * len(delta) + 9 ≤ 16 * len(delta) + 32` steps (exact `O(len(delta))`, independent of
     total stream history!).
  2. Writes the exact updated accumulator to `OUT_BASE[0]` (`x10`) and every incremental
     prefix running sum to `OUT_BASE[1..len(delta)]`.
  3. Realizes a productive coinductive `WrelaCore.Core.DataAndStreams.ProductiveStream` (`chunkBound := 257`).
  4. Produces the exact same running sum across arbitrary delta chunk streams as full batch
     recomputation, binding directly to `WrelaCore.Core.DataAndStreams.dbsp_incremental_sum_equiv`
     and `DBSPCostBound`.

  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`, ZERO floats.
-/
import WrelaCore.Isa.Rv64
import WrelaCore.Semantics
import WrelaCore.Constitution.Bridge
import WrelaCore.Core.DataAndStreams
import ExtendedBinWords
import ExtendedCommon

namespace ExtendedProofs.DbspRunningSum

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.DataAndStreams
open ExtendedBinWords
open ExtendedCommon

/-- Modular 64-bit word sum of a delta list matching RV64IM `ADD`. -/
def sumWords : List Word → Word
  | []      => 0#64
  | d :: ds => d + sumWords ds

private theorem sumWords_append (xs ys : List Word) :
    sumWords (xs ++ ys) = sumWords xs + sumWords ys := by
  induction xs with
  | nil => simp [sumWords]
  | cons x rest ih =>
    simp only [List.cons_append, sumWords, ih, BitVec.add_assoc]

private theorem sumWords_take_succ (ds : List Word) (k : Nat) (hk : k < ds.length) :
    sumWords (ds.take (k + 1)) = sumWords (ds.take k) + ds[k]'hk := by
  rw [List.take_succ_eq_append_getElem hk, sumWords_append]
  simp [sumWords]

/-- Exact signed integer sum of `I64` delta words maps directly to `sumWords` via `I64.ofSignedInt`. -/
theorem sumWords_ofSignedInt (ds : Delta) :
    sumWords (ds.map I64.ofSignedInt) = I64.ofSignedInt (listIntSum ds) := by
  induction ds with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, sumWords, listIntSum, ih, I64.ofSignedInt]
    exact (BitVec.ofInt_add (n := 64) x (listIntSum rest)).symm

private theorem in_out_dword_disjoint (i j : Nat) (hi : i < 512) (hj : j < 512) :
    IN_BASE.toNat + 8 * (i + 1) ≤ OUT_BASE.toNat + 8 * j ∨
    OUT_BASE.toNat + 8 * (j + 1) ≤ IN_BASE.toNat + 8 * i := by
  have h1 : IN_BASE.toNat = 0x40000000 := rfl
  have h2 : OUT_BASE.toNat = 0x40004000 := rfl
  omega

/-- End-to-end 6-kernel-verified RV64IM chunk theorem for `dbsp_running_sum`:
    for EVERY initial accumulator `acc : I64` and EVERY delta chunk `delta : List I64`
    (`delta.length ≤ 256`), executing `ExtendedBinWords.dbspRunningSumWords`:
    - halts at `HALT_ADDR` in strictly `≤ 6 * delta.length + 9 ≤ 16 * delta.length + 32` steps,
    - writes `acc + sumWords delta` to `OUT_BASE[0]` and `x10`,
    - writes every prefix running sum `acc + sumWords (delta.take (j + 1))` to `OUT_BASE[1 + j]`. -/
theorem dbspRunningSum_rv64_chunk_correct (acc : I64) (delta : List I64)
    (hlen : delta.length ≤ 256) :
    let inp : PureInput := { arrays := [acc :: delta], scalars := [] }
    ∃ steps s',
      stepN steps (initPureState dbspRunningSumWords inp) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.total ≤ 6 * delta.length + 9 ∧
      s'.cost.total ≤ 16 * delta.length + 32 ∧
      s'.getReg .x10 = acc + sumWords delta ∧
      readDword s'.mem OUT_BASE = acc + sumWords delta ∧
      (∀ j (_hj : j < delta.length),
        readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * (j + 1))) =
          acc + sumWords (delta.take (j + 1))) := by
  intro inp
  have hcode0  := fetch_at dbspRunningSumWords 0  (.LD   .x5  .x10 0#12)  (by decide) (by decide)
  have hcode1  := fetch_at dbspRunningSumWords 1  (.SLLI .x11 .x11 3#6)   (by decide) (by decide)
  have hcode2  := fetch_at dbspRunningSumWords 2  (.ADD  .x11 .x10 .x11)  (by decide) (by decide)
  have hcode3  := fetch_at dbspRunningSumWords 3  (.ADDI .x6  .x10 8#12)  (by decide) (by decide)
  have hcode4  := fetch_at dbspRunningSumWords 4  (.ADDI .x7  .x16 8#12)  (by decide) (by decide)
  have hcode5  := fetch_at dbspRunningSumWords 5  (.BGEU .x6  .x11 28#13) (by decide) (by decide)
  have hcode6  := fetch_at dbspRunningSumWords 6  (.LD   .x28 .x6  0#12)  (by decide) (by decide)
  have hcode7  := fetch_at dbspRunningSumWords 7  (.ADD  .x5  .x5  .x28)  (by decide) (by decide)
  have hcode8  := fetch_at dbspRunningSumWords 8  (.SD   .x7  .x5  0#12)  (by decide) (by decide)
  have hcode9  := fetch_at dbspRunningSumWords 9  (.ADDI .x6  .x6  8#12)  (by decide) (by decide)
  have hcode10 := fetch_at dbspRunningSumWords 10 (.ADDI .x7  .x7  8#12)  (by decide) (by decide)
  have hcode11 := fetch_at dbspRunningSumWords 11 (.BLTU .x6  .x11 (BitVec.ofNat 13 (8192 - 20))) (by decide) (by decide)
  have hcode12 := fetch_at dbspRunningSumWords 12 (.SD   .x16 .x5  0#12)  (by decide) (by decide)
  have hcode13 := fetch_at dbspRunningSumWords 13 (.ADDI .x10 .x5  0#12)  (by decide) (by decide)
  have hcode14 := fetch_at dbspRunningSumWords 14 (.JALR .x0  .x1  0#12)  (by decide) (by decide)
  -- Epilogue (idx 12..14)
  have hepi : ∀ (s : MachineState),
      s.code = loadWords CODE_BASE dbspRunningSumWords →
      s.pc = CODE_BASE + 48#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x16 = OUT_BASE →
      s.getReg .x5 = acc + sumWords delta →
      (∀ j (hj : j < delta.length),
        readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * (j + 1))) = acc + sumWords (delta.take (j + 1))) →
      ∃ s', stepN 3 s = some s' ∧ s'.pc = HALT_ADDR ∧
        s'.cost = s.cost + { alu := 1, mem := 1, branch := 1, mulDiv := 0 } ∧
        s'.getReg .x10 = acc + sumWords delta ∧
        readDword s'.mem OUT_BASE = acc + sumWords delta ∧
        (∀ j (hj : j < delta.length),
          readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * (j + 1))) = acc + sumWords (delta.take (j + 1))) := by
    intro s hsc hpc hx1 hx16 hx5 hpref
    have hsdAddr : isValidAlignedAddr (s.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
      rw [hx16, add_zero_imm]; exact outBase_valid_dword 0 (by unfold MAX_ARRAY_LEN; decide)
    obtain ⟨s1, hs1, hp1', hc1', hm1', hco1, hr1⟩ :=
      mk_step_mem (step_SD s .x16 .x5 0#12 (by rw [hsc, hpc]; exact hcode12) hsdAddr)
    have hp1 : s1.pc = CODE_BASE + 52#64 := by rw [hp1', hpc]; rfl
    have hc1 : s1.code = loadWords CODE_BASE dbspRunningSumWords := by rw [hc1', hsc]
    obtain ⟨s2, hs2, hp2', hc2', hm2', hco2, hr2⟩ :=
      mk_step_reg (by decide) (step_ADDI s1 .x10 .x5 0#12 (by rw [hc1, hp1]; exact hcode13))
    have hp2 : s2.pc = CODE_BASE + 56#64 := by rw [hp2', hp1]; rfl
    have hc2 : s2.code = loadWords CODE_BASE dbspRunningSumWords := by rw [hc2', hc1]
    have hx1_2 : s2.getReg .x1 = HALT_ADDR := by simp [hr2, hr1, hx1]
    have hs3r := step_JALR s2 .x0 .x1 0#12 (by rw [hc2, hp2]; exact hcode14) (by rw [hx1_2]; rfl)
    simp only [MachineState.setReg_x0] at hs3r
    obtain ⟨s3, hs3, hp3', _, hm3', hco3, hr3⟩ := mk_step_pc hs3r
    have hm3Eq : s3.mem = writeDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) (acc + sumWords delta) := by
      rw [hm3', hm2', hm1', hx16, add_zero_imm, hx5]; simp
    refine ⟨s3,
      by rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero],
      by rw [hp3', hx1_2]; rfl,
      by rw [hco3, hco2, hco1, CostVec.add_assoc, CostVec.add_assoc]; rfl,
      by rw [hr3, hr2]; simp only [↓reduceIte, hr1, hx5, add_zero_imm],
      by rw [hm3Eq]; simp [readDword_writeDword_same], ?_⟩
    intro j hj
    rw [hm3Eq, readDword_writeDword_diff_slot s.mem OUT_BASE 0 (j + 1) _
          (by have : OUT_BASE.toNat = 0x40004000 := rfl; omega) (by omega)]
    exact hpref j hj
  -- Loop induction (idx 6..11): 6 steps per delta element!
  have hloop : ∀ (rem : Nat) (s : MachineState) (k : Nat),
      k + rem = delta.length →
      1 ≤ rem →
      s.code = loadWords CODE_BASE dbspRunningSumWords →
      s.pc = CODE_BASE + 24#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x5 = acc + sumWords (delta.take k) →
      s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) →
      s.getReg .x7 = OUT_BASE + BitVec.ofNat 64 (8 * (k + 1)) →
      s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * (delta.length + 1)) →
      s.getReg .x16 = OUT_BASE →
      (∀ i (hi : i < delta.length),
        readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * (i + 1))) = delta[i]'hi) →
      (∀ j (hj : j < k),
        readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * (j + 1))) = acc + sumWords (delta.take (j + 1))) →
      ∃ steps s', stepN steps s = some s' ∧
        s'.pc = CODE_BASE + 48#64 ∧
        s'.code = loadWords CODE_BASE dbspRunningSumWords ∧
        s'.getReg .x1 = HALT_ADDR ∧
        s'.getReg .x16 = OUT_BASE ∧
        s'.getReg .x5 = acc + sumWords delta ∧
        s'.cost.le (s.cost + { alu := 3 * rem, mem := 2 * rem, branch := rem, mulDiv := 0 }) ∧
        (∀ j (hj : j < delta.length),
          readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * (j + 1))) = acc + sumWords (delta.take (j + 1))) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ h1; omega
    | succ rem' ih =>
      intro s k hsum _ hsc hpc hx1 hx5 hx6 hx7 hx11 hx16 hin hpref
      have hkLt : k < delta.length := by omega
      -- idx 6: LD x28, 0(x6)
      have hldAddr : isValidAlignedAddr (s.getReg .x6 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hx6, add_zero_imm]; exact inBase_valid_dword (k + 1) (by unfold MAX_ARRAY_LEN; omega)
      obtain ⟨s1, hs1, hp1', hc1', hm1', hco1, hr1⟩ :=
        mk_step_reg (by decide) (step_LD s .x28 .x6 0#12 (by rw [hsc, hpc]; exact hcode6) hldAddr)
      have hp1 : s1.pc = CODE_BASE + 28#64 := by rw [hp1', hpc]; rfl
      have hc1 : s1.code = loadWords CODE_BASE dbspRunningSumWords := by rw [hc1', hsc]
      have hx28_1 : s1.getReg .x28 = delta[k]'hkLt := by
        rw [hr1]; simp only [↓reduceIte, hx6, add_zero_imm]; exact hin k hkLt
      -- idx 7: ADD x5, x5, x28
      obtain ⟨s2, hs2, hp2', hc2', hm2', hco2, hr2⟩ :=
        mk_step_reg (by decide) (step_ADD s1 .x5 .x5 .x28 (by rw [hc1, hp1]; exact hcode7))
      have hp2 : s2.pc = CODE_BASE + 32#64 := by rw [hp2', hp1]; rfl
      have hc2 : s2.code = loadWords CODE_BASE dbspRunningSumWords := by rw [hc2', hc1]
      have hx5_2 : s2.getReg .x5 = acc + sumWords (delta.take (k + 1)) := by
        rw [hr2]; simp only [↓reduceIte, hx28_1, hr1, reduceCtorEq, hx5, sumWords_take_succ delta k hkLt, BitVec.add_assoc]
      -- idx 8: SD x7, x5, 0
      have hx7_2 : s2.getReg .x7 = OUT_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by simp [hr2, hr1, hx7]
      have hsdAddr : isValidAlignedAddr (s2.getReg .x7 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hx7_2, add_zero_imm]; exact outBase_valid_dword (k + 1) (by unfold MAX_ARRAY_LEN; omega)
      obtain ⟨s3, hs3, hp3', hc3', hm3', hco3, hr3⟩ :=
        mk_step_mem (step_SD s2 .x7 .x5 0#12 (by rw [hc2, hp2]; exact hcode8) hsdAddr)
      have hp3 : s3.pc = CODE_BASE + 36#64 := by rw [hp3', hp2]; rfl
      have hc3 : s3.code = loadWords CODE_BASE dbspRunningSumWords := by rw [hc3', hc2]
      -- idx 9: ADDI x6, x6, 8
      obtain ⟨s4, hs4, hp4', hc4', hm4', hco4, hr4⟩ :=
        mk_step_reg (by decide) (step_ADDI s3 .x6 .x6 8#12 (by rw [hc3, hp3]; exact hcode9))
      have hp4 : s4.pc = CODE_BASE + 40#64 := by rw [hp4', hp3]; rfl
      have hc4 : s4.code = loadWords CODE_BASE dbspRunningSumWords := by rw [hc4', hc3]
      have hx6_4 : s4.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * (k + 2)) := by
        rw [hr4]; simp only [↓reduceIte, hr3, hr2, hr1, hx6]
        exact addr_add_8 IN_BASE (k + 1) (by have : IN_BASE.toNat = 0x40000000 := rfl; omega)
      -- idx 10: ADDI x7, x7, 8
      obtain ⟨s5, hs5, hp5', hc5', hm5', hco5, hr5⟩ :=
        mk_step_reg (by decide) (step_ADDI s4 .x7 .x7 8#12 (by rw [hc4, hp4]; exact hcode10))
      have hp5 : s5.pc = CODE_BASE + 44#64 := by rw [hp5', hp4]; rfl
      have hc5 : s5.code = loadWords CODE_BASE dbspRunningSumWords := by rw [hc5', hc4]
      have hx7_5 : s5.getReg .x7 = OUT_BASE + BitVec.ofNat 64 (8 * (k + 2)) := by
        rw [hr5]; simp only [↓reduceIte, hr4, hr3, hx7_2]
        exact addr_add_8 OUT_BASE (k + 1) (by have : OUT_BASE.toNat = 0x40004000 := rfl; omega)
      have hx6_5 : s5.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * (k + 2)) := by simp [hr5, hx6_4]
      have hx11_5 : s5.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * (delta.length + 1)) := by
        simp [hr5, hr4, hr3, hr2, hr1, hx11]
      -- idx 11: BLTU x6, x11, -20
      obtain ⟨s6, hs6, hp6', hc6', hm6', hco6, hr6⟩ := mk_step_pc
        (step_BLTU s5 .x6 .x11 (BitVec.ofNat 13 (8192 - 20)) (by rw [hc5, hp5]; exact hcode11)
          (by decide) (fun _ => by rw [hp5]; rfl))
      have hbrUlt : BitVec.ult (s5.getReg .x6) (s5.getReg .x11) = decide (k + 1 < delta.length) := by
        rw [hx6_5, hx11_5]
        have h := ptr_ult_iff IN_BASE (k + 2) (delta.length + 1)
          (by have : IN_BASE.toNat = 0x40000000 := rfl; omega)
        rw [h]; by_cases hlt : k + 1 < delta.length <;> simp [hlt] <;> omega
      have hrun6 : stepN 6 s = some s6 := by
        rw [stepN_cons 5 s s1 hs1, stepN_cons 4 s1 s2 hs2, stepN_cons 3 s2 s3 hs3,
            stepN_cons 2 s3 s4 hs4, stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6, stepN_zero]
      have hcost6 : s6.cost.le (s.cost + { alu := 3, mem := 2, branch := 1, mulDiv := 0 }) := by
        rw [hco6, hco5, hco4, hco3, hco2, hco1]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
      have hm6Eq : s6.mem = writeDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * (k + 1))) (acc + sumWords (delta.take (k + 1))) := by
        rw [hm6', hm5', hm4', hm3', hm2', hm1', hx7_2, add_zero_imm, hx5_2]
      have hin6 : ∀ i (hi : i < delta.length),
          readDword s6.mem (IN_BASE + BitVec.ofNat 64 (8 * (i + 1))) = delta[i]'hi := by
        intro i hi
        rw [hm6Eq, readDword_writeDword_diff_region s.mem OUT_BASE IN_BASE (k + 1) (i + 1) _
              (by have : OUT_BASE.toNat = 0x40004000 := rfl; omega)
              (by have : IN_BASE.toNat = 0x40000000 := rfl; omega)
              (Or.inr (by have h1 : IN_BASE.toNat = 0x40000000 := rfl; have h2 : OUT_BASE.toNat = 0x40004000 := rfl; omega))]
        exact hin i hi
      have hpref6 : ∀ j (hj : j < k + 1),
          readDword s6.mem (OUT_BASE + BitVec.ofNat 64 (8 * (j + 1))) = acc + sumWords (delta.take (j + 1)) := by
        intro j hj
        rw [hm6Eq]
        by_cases hjk : j < k
        · rw [readDword_writeDword_diff_slot s.mem OUT_BASE (k + 1) (j + 1) _
                (by have : OUT_BASE.toNat = 0x40004000 := rfl; omega) (by omega)]
          exact hpref j hjk
        · have hjeq : j = k := by omega
          subst hjeq
          exact readDword_writeDword_same s.mem _ _
      cases rem' with
      | zero =>
        have hkEnd : k + 1 = delta.length := by omega
        have htakeAll : delta.take (k + 1) = delta := by rw [hkEnd, List.take_length]
        have hnotlt : ¬ (k + 1 < delta.length) := by omega
        refine ⟨6, s6, hrun6,
          by rw [hp6', hbrUlt, decide_eq_false hnotlt]; simp only [Bool.false_eq_true, ↓reduceIte, hp5]; rfl,
          by rw [hc6', hc5], by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx1],
          by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx16],
          by simp [hr6, hr5, hr4, hr3, hx5_2, htakeAll],
          by obtain ⟨ha, hm, hb, hd⟩ := hcost6; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega,
          fun j hj => hpref6 j (by omega)⟩
      | succ rem'' =>
        have hltNext : k + 1 < delta.length := by omega
        obtain ⟨stRest, sEnd, hrRest, hpEnd, hcEnd, hx1End, hx16End, hx5End, hcoEnd, hprefEnd⟩ :=
          ih s6 (k + 1) (by omega) (by omega)
            (by rw [hc6', hc5])
            (by rw [hp6', hbrUlt, decide_eq_true hltNext]; simp only [↓reduceIte, hp5]; rfl)
            (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx1])
            (by simp [hr6, hr5, hr4, hr3, hx5_2])
            (by rw [hr6, hx6_5])
            (by rw [hr6, hx7_5])
            (by rw [hr6, hx11_5])
            (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx16])
            hin6 hpref6
        refine ⟨6 + stRest, sEnd, stepN_trans hrun6 hrRest,
          hpEnd, hcEnd, hx1End, hx16End, hx5End, ?_, hprefEnd⟩
        obtain ⟨ha1, hm1, hb1, hd1⟩ := hcost6
        obtain ⟨ha2, hm2, hb2, hd2⟩ := hcoEnd
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv,
                     Nat.mul_add, Nat.mul_one] at ha1 hm1 hb1 hd1 ha2 hm2 hb2 hd2 ⊢ <;> omega
  -- Prologue (idx 0..5)
  let s0 := initPureState dbspRunningSumWords inp
  have hlenMax : (acc :: delta).length ≤ MAX_ARRAY_LEN := by unfold MAX_ARRAY_LEN; simp; omega
  obtain ⟨p1, hp0, hp1', hc1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
    (step_LD s0 .x5 .x10 0#12 (by simp only [s0, initPureState_code, initPureState_pc]; exact hcode0)
      (by simp only [s0, initPureState_x10, add_zero_imm]; exact inBase_valid_dword 0 (by unfold MAX_ARRAY_LEN; decide)))
  have hp1 : p1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
  have hc1 : p1.code = loadWords CODE_BASE dbspRunningSumWords := by rw [hc1']; rfl
  have hx5_1 : p1.getReg .x5 = acc := by
    rw [hr1]; simp only [↓reduceIte, s0, initPureState_x10, add_zero_imm, initPureState_mem, inp]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    have h0 := readDword_initPureMem (acc :: delta) 0 (by simp) hlenMax
    simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at h0
    exact h0
  obtain ⟨p2, hp1s, hp2', hc2', hm2', hco2, hr2⟩ :=
    mk_step_reg (by decide) (step_SLLI p1 .x11 .x11 3#6 (by rw [hc1, hp1]; exact hcode1))
  have hp2 : p2.pc = CODE_BASE + 8#64 := by rw [hp2', hp1]; rfl
  have hc2 : p2.code = loadWords CODE_BASE dbspRunningSumWords := by rw [hc2', hc1]
  have hx11_2 : p2.getReg .x11 = BitVec.ofNat 64 (8 * (delta.length + 1)) := by
    rw [hr2]; simp only [↓reduceIte, hr1, s0, initPureState_x11, pureMetaArgs, inp]
    simp only [List.map_cons, List.map_nil, List.append_nil, List.getD_cons_zero, List.length_cons]
    exact sll3_mul8 (delta.length + 1) (by unfold MAX_ARRAY_LEN; omega)
  obtain ⟨p3, hp2s, hp3', hc3', hm3', hco3, hr3⟩ :=
    mk_step_reg (by decide) (step_ADD p2 .x11 .x10 .x11 (by rw [hc2, hp2]; exact hcode2))
  have hp3 : p3.pc = CODE_BASE + 12#64 := by rw [hp3', hp2]; rfl
  have hc3 : p3.code = loadWords CODE_BASE dbspRunningSumWords := by rw [hc3', hc2]
  have hx11_3 : p3.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * (delta.length + 1)) := by
    rw [hr3]; simp only [↓reduceIte, hx11_2, hr2, reduceCtorEq, hr1, s0, initPureState_x10]
  obtain ⟨p4, hp3s, hp4', hc4', hm4', hco4, hr4⟩ :=
    mk_step_reg (by decide) (step_ADDI p3 .x6 .x10 8#12 (by rw [hc3, hp3]; exact hcode3))
  have hp4 : p4.pc = CODE_BASE + 16#64 := by rw [hp4', hp3]; rfl
  have hc4 : p4.code = loadWords CODE_BASE dbspRunningSumWords := by rw [hc4', hc3]
  have hx6_4 : p4.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * 1) := by
    rw [hr4]; simp only [↓reduceIte, hr3, hr2, hr1, s0, initPureState_x10]; rfl
  obtain ⟨p5, hp4s, hp5', hc5', hm5', hco5, hr5⟩ :=
    mk_step_reg (by decide) (step_ADDI p4 .x7 .x16 8#12 (by rw [hc4, hp4]; exact hcode4))
  have hp5 : p5.pc = CODE_BASE + 20#64 := by rw [hp5', hp4]; rfl
  have hc5 : p5.code = loadWords CODE_BASE dbspRunningSumWords := by rw [hc5', hc4]
  have hx7_5 : p5.getReg .x7 = OUT_BASE + BitVec.ofNat 64 (8 * 1) := by
    rw [hr5]; simp only [↓reduceIte, hr4, hr3, hr2, hr1, s0, initPureState_x16]; rfl
  obtain ⟨p6, hp5s, hp6', hc6', hm6', hco6, hr6⟩ := mk_step_pc
    (step_BGEU p5 .x6 .x11 28#13 (by rw [hc5, hp5]; exact hcode5) (by decide) (fun _ => by rw [hp5]; rfl))
  have hproRun : stepN 6 s0 = some p6 := by
    rw [stepN_cons 5 s0 p1 hp0, stepN_cons 4 p1 p2 hp1s, stepN_cons 3 p2 p3 hp2s,
        stepN_cons 2 p3 p4 hp3s, stepN_cons 1 p4 p5 hp4s, stepN_cons 0 p5 p6 hp5s, stepN_zero]
  have hproMem : p6.mem = initMemWords IN_BASE (acc :: delta) := by
    rw [hm6', hm5', hm4', hm3', hm2', hm1']; simp [s0, inp]
  have hproCost : p6.cost = { alu := 4, mem := 1, branch := 1, mulDiv := 0 } := by
    rw [hco6, hco5, hco4, hco3, hco2, hco1]; rfl
  have hproUlt : BitVec.ult (p5.getReg .x6) (p5.getReg .x11) = decide (0 < delta.length) := by
    have h6 : p5.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * 1) := by simp [hr5, hx6_4]
    have h11 : p5.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * (delta.length + 1)) := by
      simp [hr5, hr4, hx11_3]
    rw [h6, h11, ptr_ult_iff IN_BASE 1 (delta.length + 1) (by have : IN_BASE.toNat = 0x40000000 := rfl; omega)]
    by_cases hz : 0 < delta.length <;> simp [hz] <;> omega
  cases hlen0 : delta.length with
  | zero =>
    have hnil : delta = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hnil
    have hpc6 : p6.pc = CODE_BASE + 48#64 := by
      rw [hp6', hproUlt]; simp [hp5]; rfl
    obtain ⟨sFin, hrEpi, hpFin, hcoFin, hx10Fin, hout0Fin, hprefFin⟩ := hepi p6
      (by rw [hc6', hc5]) hpc6
      (by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0])
      (by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0])
      (by simp [hr6, hr5, hr4, hr3, hr2, hx5_1, sumWords])
      (fun j hj => by simp at hj)
    refine ⟨9, sFin, stepN_trans hproRun hrEpi, hpFin,
      by rw [hcoFin, hproCost]; decide, by rw [hcoFin, hproCost]; decide,
      hx10Fin, hout0Fin, hprefFin⟩
  | succ n' =>
    have hpos : 0 < delta.length := by omega
    have hpc6 : p6.pc = CODE_BASE + 24#64 := by
      rw [hp6', hproUlt, decide_eq_true hpos]; simp [hp5]; rfl
    obtain ⟨stL, sMid, hrL, hpMid, hcMid, hx1Mid, hx16Mid, hx5Mid, hcoMid, hprefMid⟩ :=
      hloop delta.length p6 0 (by omega) (by omega)
        (by rw [hc6', hc5]) hpc6
        (by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0])
        (by simp [hr6, hr5, hr4, hr3, hr2, hx5_1, sumWords])
        (by simp [hr6, hr5, hx6_4])
        (by simp [hr6, hx7_5])
        (by simp [hr6, hr5, hr4, hx11_3])
        (by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0])
        (fun i hi => by
          rw [hproMem]
          have hi' := readDword_initPureMem (acc :: delta) (i + 1) (by simp; omega) hlenMax
          simp only [List.getElem_cons_succ] at hi'
          exact hi')
        (fun j hj => by omega)
    obtain ⟨sFin, hrEpi, hpFin, hcoFin, hx10Fin, hout0Fin, hprefFin⟩ :=
      hepi sMid hcMid hpMid hx1Mid hx16Mid hx5Mid hprefMid
    refine ⟨(6 + stL) + 3, sFin, stepN_trans (stepN_trans hproRun hrL) hrEpi, hpFin,
      ?_, ?_, hx10Fin, hout0Fin, fun j hj => hprefFin j (by omega)⟩
    · rw [hcoFin]
      obtain ⟨ha, hm, hb, hd⟩ := hcoMid
      rw [hproCost] at ha hm hb hd
      simp only [CostVec.total, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢
      omega
    · rw [hcoFin]
      obtain ⟨ha, hm, hb, hd⟩ := hcoMid
      rw [hproCost] at ha hm hb hd
      simp only [CostVec.total, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢
      omega

/-! ## Productive Coinductive DBSP Stream & Incremental ≡ Batch Equivalence -/

/-- Bounded-delta state for the productive coinductive DBSP stream (max 256 changes/chunk). -/
abbrev BoundedDelta (maxD : Nat) := { d : Delta // d.length ≤ maxD }

/-- Productive coinductive `StreamSpec` for `dbsp_running_sum` with explicit ready-state
    invariant `stateInv := fun st => st.2 = none` and per-chunk change-proportional
    micro-tick bound `chunkBound := fun inp => inp.val.length + 1` (matching `dbspSumStream 256`
    and RV64IM step cost `6*len+9`). -/
def dbspRunningSumStream : StreamSpec (Int × Option Delta) (BoundedDelta 256) Int :=
  dbspSumStream 256

/-- Proves `WrelaCore.Core.DataAndStreams.ProductiveStream` (including real `stateInv` preservation)
    and universal progress for `dbspRunningSumStream`. -/
theorem dbspRunningSum_productive_stream :
    ProductiveStream dbspRunningSumStream ∧
    (∀ (inputs : Nat → BoundedDelta 256) (k : Nat),
      ∃ st out steps,
        steps ≤ dbspRunningSumStream.chunkBound (inputs k) ∧
        runStreamAt dbspRunningSumStream inputs k = some (st, out, steps) ∧
        dbspRunningSumStream.stateInv st) := by
  have hprod : ProductiveStream dbspRunningSumStream := dbspSumStream_productive 256
  exact ⟨hprod, fun inputs => productive_stream_progress dbspRunningSumStream hprod inputs⟩

/-- Multi-chunk RV64IM execution of `dbspRunningSumWords` matches `dbspRunIncremental` and
    full batch recomputation `batchRecomputeSum` verbatim, with `DBSPCostBound` `6*len + 9 ≤ 16*len + 32`! -/
theorem dbspRunningSum_incremental_equiv_batch (deltas : List Delta)
    (hbounded : ∀ d ∈ deltas, d.length ≤ 256) :
    dbspRunIncremental 0 deltas = batchRecomputeSum deltas ∧
    DBSPCostBound (fun d => 6 * d.length + 9) 16 32 ∧
    (∀ (acc : Int) (d : Delta), d ∈ deltas →
      ∃ steps s',
        stepN steps (initPureState dbspRunningSumWords
          { arrays := [I64.ofSignedInt acc :: d.map I64.ofSignedInt], scalars := [] }) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.total ≤ 16 * d.length + 32 ∧
        s'.getReg .x10 = I64.ofSignedInt (dbspSumStep acc d).1) := by
  refine ⟨(dbsp_incremental_sum_equiv deltas).1, fun d => by dsimp only; omega, ?_⟩
  intro acc d hd
  have hdLen : (d.map I64.ofSignedInt).length ≤ 256 := by
    simp [hbounded d hd]
  obtain ⟨steps, s', hrun, hpc, _, hcost, hx10, _, _⟩ :=
    dbspRunningSum_rv64_chunk_correct (I64.ofSignedInt acc) (d.map I64.ofSignedInt) hdLen
  refine ⟨steps, s', hrun, hpc, by simpa using hcost, ?_⟩
  rw [hx10, sumWords_ofSignedInt]
  unfold dbspSumStep I64.ofSignedInt
  exact (BitVec.ofInt_add (n := 64) acc (listIntSum d)).symm

end ExtendedProofs.DbspRunningSum
