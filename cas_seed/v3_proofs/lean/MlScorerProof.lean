/-
  MlScorerProof: 6-kernel-verified RV64IM proof for `specs/v3/ml_scorer.wrela`.

  Proves that the real 26-instruction float-free quantized `Fixed<1000>` RV64IM binary
  `V3BinWords.mlScorerWords`:
  1. Computes the exact signed `Fixed<1000>` dot product with alternating quantized weights
     `[+60, -40, +60, -40, ...]`, scaled via `DIV 1000`, biased by `+500`, clamped to `[0, 1000]`,
     and thresholded at `500` (`decision = 1 ↔ score ≥ 500`), halting within `32 * n + 128` steps.
  2. Satisfies the exact 2-run Lipschitz stability hyperproperty from `specs/v3/ml_scorer.wrela`
     (`|features1[i] - features2[i]| ≤ 10` for all `i` ⇒ `|score1 - score2| ≤ 50`) for all
     input lengths `1..64`.
  3. Connects to `Wrela.Core.DataAndStreams.Fixed.mulTrunc_realBound` guaranteeing float-free
     exact rational quantization error `≤ 1 / 1000` per product.

  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`, ZERO floats.
-/
import Wrela.Isa.Rv64
import Wrela.Semantics
import Wrela.Constitution.Bridge
import Wrela.Core.DataAndStreams
import Wrela.Core.HyperProbReflect
import V3BinWords
import V3Common

namespace V3Proofs.MlScorer

open Wrela.Isa.Rv64
open Wrela.Semantics
open Wrela.Constitution
open Wrela.Core.DataAndStreams
open Wrela.Core.HyperProbReflect
open V3BinWords
open V3Common

/-- Alternating quantized `Fixed<1000>` weight vector: `+60` (`0.060`) at even indices,
    `-40` (`-0.040`) at odd indices. -/
def mlWeight (idx : Nat) : Int :=
  if idx % 2 = 0 then 60 else -40

private theorem mlWeight_step (idx : Nat) :
    20 - mlWeight idx = mlWeight (idx + 1) := by
  unfold mlWeight
  by_cases h : idx % 2 = 0
  · have h1 : (idx + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (idx + 1) % 2 = 0 := by omega
    simp [h, h1]

private theorem mlWeight_abs_le (idx : Nat) : (mlWeight idx).natAbs ≤ 60 := by
  unfold mlWeight; split <;> decide

/-- Exact mathematical signed dot product starting at weight index `idx`. -/
def dotSumFrom (idx : Nat) : List I64 → Int
  | []      => 0
  | x :: xs => I64.toSignedInt x * mlWeight idx + dotSumFrom (idx + 1) xs

private theorem dotSumFrom_append (idx : Nat) (xs ys : List I64) :
    dotSumFrom idx (xs ++ ys) = dotSumFrom idx xs + dotSumFrom (idx + xs.length) ys := by
  induction xs generalizing idx with
  | nil => simp [dotSumFrom]
  | cons x rest ih =>
    simp only [List.cons_append, dotSumFrom, List.length_cons, ih (idx + 1)]
    have hidx : idx + 1 + rest.length = idx + (rest.length + 1) := by omega
    rw [hidx, Int.add_assoc]

private theorem dotSumFrom_take_succ (xs : List I64) (k : Nat) (hk : k < xs.length) :
    dotSumFrom 0 (xs.take (k + 1)) =
      dotSumFrom 0 (xs.take k) + I64.toSignedInt (xs[k]'hk) * mlWeight k := by
  rw [List.take_succ_eq_append_getElem hk, dotSumFrom_append]
  have hlen : (xs.take k).length = k := List.length_take_of_le (by omega)
  simp [hlen, dotSumFrom]

/-- Feature domain predicate matching `specs/v3/ml_scorer.wrela`:
    `1 ≤ len ≤ 64` and every feature lies in `[-10000, 10000]`. -/
def ValidFeatures (xs : List I64) : Prop :=
  1 ≤ xs.length ∧ xs.length ≤ 64 ∧
  ∀ x ∈ xs, -10000 ≤ I64.toSignedInt x ∧ I64.toSignedInt x ≤ 10000

private theorem dotSumFrom_bounds (idx : Nat) (xs : List I64)
    (hfeat : ∀ x ∈ xs, -10000 ≤ I64.toSignedInt x ∧ I64.toSignedInt x ≤ 10000) :
    -(600000 * (xs.length : Int)) ≤ dotSumFrom idx xs ∧
    dotSumFrom idx xs ≤ 600000 * (xs.length : Int) := by
  induction xs generalizing idx with
  | nil => simp [dotSumFrom]
  | cons x rest ih =>
    have hx := hfeat x (List.Mem.head rest)
    have hrest := ih (idx + 1) (fun y hy => hfeat y (List.Mem.tail x hy))
    simp only [dotSumFrom, List.length_cons, Int.natCast_add, Int.natCast_one]
    unfold mlWeight
    split <;> omega

/-- Exact integer clamping function `clampInt x lo hi`. -/
def clampInt (x lo hi : Int) : Int :=
  if x < lo then lo else if hi < x then hi else x

/-- Exact float-free `Fixed<1000>` score matching `ml_scorer.bin`. -/
def mlScoreInt (xs : List I64) : Int :=
  clampInt (500 + (dotSumFrom 0 xs).tdiv 1000) 0 1000

/-- Exact binary decision matching `ml_scorer.bin`. -/
def mlDecision (xs : List I64) : Word :=
  if 500 ≤ mlScoreInt xs then 1#64 else 0#64

private theorem rvDiv64_by_1000 (z : Int) (hr : I64.inSignedRange z) :
    rvDiv64 (I64.ofSignedInt z) 1000#64 = I64.ofSignedInt (z.tdiv 1000) := by
  unfold rvDiv64
  have h1000ne0 : ((1000#64 : Word) == 0#64) = false := by decide
  have h1000neNeg1 : ((1000#64 : Word) == 0xffffffffffffffff#64) = false := by decide
  simp only [h1000ne0, h1000neNeg1, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have htoInt : (I64.ofSignedInt z).toInt = z := I64.toSignedInt_ofSignedInt z hr
  have h1000Int : (1000#64 : Word).toInt = 1000 := by decide
  rw [htoInt, h1000Int]
  rfl

private theorem inRange_of_abs_le (z : Int) (h : -100000000 ≤ z ∧ z ≤ 100000000) :
    I64.inSignedRange z := by
  unfold I64.inSignedRange I64.MIN_INT I64.MAX_INT
  omega

/-- End-to-end 6-kernel-verified RV64IM theorem for `ml_scorer.bin`:
    for EVERY valid quantized feature vector `features` (`1 ≤ len ≤ 64`, `∈ [-10000, 10000]`),
    executing `V3BinWords.mlScorerWords` halts at `HALT_ADDR` in `≤ 32 * len + 128` steps,
    writes `(score, decision)` to `OUT_BASE[0..1]`, returns `score` in `x10` and `decision` in `x11`,
    and satisfies all three hard `[PROVED]` ensures of `specs/v3/ml_scorer.wrela`! -/
theorem mlScorer_rv64_correct (features : List I64) (hvalid : ValidFeatures features) :
    let inp : PureInput := { arrays := [features], scalars := [] }
    let sc := mlScoreInt features
    let dec := mlDecision features
    ∃ steps s',
      stepN steps (initPureState mlScorerWords inp) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.total ≤ 32 * features.length + 128 ∧
      s'.getReg .x10 = I64.ofSignedInt sc ∧
      s'.getReg .x11 = dec ∧
      readOutWords s'.mem 2 = [I64.ofSignedInt sc, dec] ∧
      (0 ≤ sc ∧ sc ≤ 1000) ∧
      (dec.toNat ≤ 1) ∧
      (dec = 1#64 ↔ 500 ≤ sc) := by
  intro inp sc dec
  obtain ⟨h1len, h64len, hfeat⟩ := hvalid
  have hcode0  := fetch_at mlScorerWords 0  (.SLLI .x11 .x11 3#6)   (by decide) (by decide)
  have hcode1  := fetch_at mlScorerWords 1  (.ADD  .x11 .x10 .x11)  (by decide) (by decide)
  have hcode2  := fetch_at mlScorerWords 2  (.ADDI .x5  .x10 0#12)  (by decide) (by decide)
  have hcode3  := fetch_at mlScorerWords 3  (.ADDI .x6  .x0  0#12)  (by decide) (by decide)
  have hcode4  := fetch_at mlScorerWords 4  (.ADDI .x29 .x0  60#12) (by decide) (by decide)
  have hcode5  := fetch_at mlScorerWords 5  (.ADDI .x30 .x0  20#12) (by decide) (by decide)
  have hcode6  := fetch_at mlScorerWords 6  (.LD   .x7  .x5  0#12)  (by decide) (by decide)
  have hcode7  := fetch_at mlScorerWords 7  (.MUL  .x7  .x7  .x29)  (by decide) (by decide)
  have hcode8  := fetch_at mlScorerWords 8  (.ADD  .x6  .x6  .x7)   (by decide) (by decide)
  have hcode9  := fetch_at mlScorerWords 9  (.SUB  .x29 .x30 .x29)  (by decide) (by decide)
  have hcode10 := fetch_at mlScorerWords 10 (.ADDI .x5  .x5  8#12)  (by decide) (by decide)
  have hcode11 := fetch_at mlScorerWords 11 (.BLTU .x5  .x11 (BitVec.ofNat 13 (8192 - 20))) (by decide) (by decide)
  have hcode12 := fetch_at mlScorerWords 12 (.ADDI .x7  .x0  1000#12) (by decide) (by decide)
  have hcode13 := fetch_at mlScorerWords 13 (.DIV  .x6  .x6  .x7)   (by decide) (by decide)
  have hcode14 := fetch_at mlScorerWords 14 (.ADDI .x6  .x6  500#12) (by decide) (by decide)
  have hcode15 := fetch_at mlScorerWords 15 (.BGE  .x6  .x0  8#13)  (by decide) (by decide)
  have hcode16 := fetch_at mlScorerWords 16 (.ADDI .x6  .x0  0#12)  (by decide) (by decide)
  have hcode17 := fetch_at mlScorerWords 17 (.BGE  .x7  .x6  8#13)  (by decide) (by decide)
  have hcode18 := fetch_at mlScorerWords 18 (.ADDI .x6  .x7  0#12)  (by decide) (by decide)
  have hcode19 := fetch_at mlScorerWords 19 (.ADDI .x28 .x0  500#12) (by decide) (by decide)
  have hcode20 := fetch_at mlScorerWords 20 (.SLT  .x11 .x6  .x28)  (by decide) (by decide)
  have hcode21 := fetch_at mlScorerWords 21 (.XORI .x11 .x11 1#12)  (by decide) (by decide)
  have hcode22 := fetch_at mlScorerWords 22 (.SD   .x16 .x6  0#12)  (by decide) (by decide)
  have hcode23 := fetch_at mlScorerWords 23 (.SD   .x16 .x11 8#12)  (by decide) (by decide)
  have hcode24 := fetch_at mlScorerWords 24 (.ADDI .x10 .x6  0#12)  (by decide) (by decide)
  have hcode25 := fetch_at mlScorerWords 25 (.JALR .x0  .x1  0#12)  (by decide) (by decide)
  -- Loop induction (idx 6..11)
  have hloop : ∀ (rem : Nat) (s : MachineState) (k : Nat),
      k + rem = features.length →
      1 ≤ rem →
      s.code = loadWords CODE_BASE mlScorerWords →
      s.mem = initMemWords IN_BASE features →
      s.pc = CODE_BASE + 24#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * k) →
      s.getReg .x6 = I64.ofSignedInt (dotSumFrom 0 (features.take k)) →
      s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * features.length) →
      s.getReg .x16 = OUT_BASE →
      s.getReg .x29 = I64.ofSignedInt (mlWeight k) →
      s.getReg .x30 = I64.ofSignedInt 20 →
      ∃ steps s', stepN steps s = some s' ∧
        s'.pc = CODE_BASE + 48#64 ∧
        s'.code = loadWords CODE_BASE mlScorerWords ∧
        s'.getReg .x1 = HALT_ADDR ∧
        s'.getReg .x16 = OUT_BASE ∧
        s'.getReg .x6 = I64.ofSignedInt (dotSumFrom 0 features) ∧
        s'.cost.le (s.cost + { alu := 3 * rem, mem := rem, branch := rem, mulDiv := rem }) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ h1; omega
    | succ rem' ih =>
      intro s k hsum _ hsc hsm hpc hx1 hx5 hx6 hx11 hx16 hx29 hx30
      have hkLt : k < features.length := by omega
      have hldAddr : isValidAlignedAddr (s.getReg .x5 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hx5, add_zero_imm]; exact inBase_valid_dword k (by unfold MAX_ARRAY_LEN; omega)
      obtain ⟨s1, hs1, hp1', hc1', hm1', hco1, hr1⟩ :=
        mk_step_reg (by decide) (step_LD s .x7 .x5 0#12 (by rw [hsc, hpc]; exact hcode6) hldAddr)
      have hp1 : s1.pc = CODE_BASE + 28#64 := by rw [hp1', hpc]; rfl
      have hc1 : s1.code = loadWords CODE_BASE mlScorerWords := by rw [hc1', hsc]
      have hx7_1 : s1.getReg .x7 = features[k]'hkLt := by
        rw [hr1]; simp only [↓reduceIte, hsm, hx5, add_zero_imm]
        exact readDword_initPureMem features k hkLt (by unfold MAX_ARRAY_LEN; omega)
      obtain ⟨s2, hs2, hp2', hc2', hm2', hco2, hr2⟩ :=
        mk_step_reg (by decide) (step_MUL s1 .x7 .x7 .x29 (by rw [hc1, hp1]; exact hcode7))
      have hp2 : s2.pc = CODE_BASE + 32#64 := by rw [hp2', hp1]; rfl
      have hc2 : s2.code = loadWords CODE_BASE mlScorerWords := by rw [hc2', hc1]
      have hx7_2 : s2.getReg .x7 = I64.ofSignedInt (I64.toSignedInt (features[k]'hkLt) * mlWeight k) := by
        rw [hr2]; simp only [↓reduceIte, hx7_1, hr1, hx29]
        have hfx : features[k]'hkLt = I64.ofSignedInt (I64.toSignedInt (features[k]'hkLt)) :=
          (I64.ofSignedInt_toSignedInt _).symm
        conv => lhs; arg 1; rw [hfx]
        unfold I64.ofSignedInt
        exact (BitVec.ofInt_mul (n := 64) _ _).symm
      obtain ⟨s3, hs3, hp3', hc3', hm3', hco3, hr3⟩ :=
        mk_step_reg (by decide) (step_ADD s2 .x6 .x6 .x7 (by rw [hc2, hp2]; exact hcode8))
      have hp3 : s3.pc = CODE_BASE + 36#64 := by rw [hp3', hp2]; rfl
      have hc3 : s3.code = loadWords CODE_BASE mlScorerWords := by rw [hc3', hc2]
      have hx6_3 : s3.getReg .x6 = I64.ofSignedInt (dotSumFrom 0 (features.take (k + 1))) := by
        rw [hr3]; simp only [↓reduceIte, hx7_2, hr2, reduceCtorEq, hr1, hx6, dotSumFrom_take_succ features k hkLt]
        unfold I64.ofSignedInt
        exact (BitVec.ofInt_add (n := 64) _ _).symm
      obtain ⟨s4, hs4, hp4', hc4', hm4', hco4, hr4⟩ :=
        mk_step_reg (by decide) (step_SUB s3 .x29 .x30 .x29 (by rw [hc3, hp3]; exact hcode9))
      have hp4 : s4.pc = CODE_BASE + 40#64 := by rw [hp4', hp3]; rfl
      have hc4 : s4.code = loadWords CODE_BASE mlScorerWords := by rw [hc4', hc3]
      have hx29_4 : s4.getReg .x29 = I64.ofSignedInt (mlWeight (k + 1)) := by
        rw [hr4]; simp only [↓reduceIte, hr3, hr2, hr1, hx30, hx29, ← mlWeight_step k]
        by_cases hm : k % 2 = 0 <;> simp [mlWeight, hm] <;> decide
      obtain ⟨s5, hs5, hp5', hc5', hm5', hco5, hr5⟩ :=
        mk_step_reg (by decide) (step_ADDI s4 .x5 .x5 8#12 (by rw [hc4, hp4]; exact hcode10))
      have hp5 : s5.pc = CODE_BASE + 44#64 := by rw [hp5', hp4]; rfl
      have hc5 : s5.code = loadWords CODE_BASE mlScorerWords := by rw [hc5', hc4]
      have hx5_5 : s5.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
        rw [hr5]; simp only [↓reduceIte, hr4, hr3, hr2, hr1, hx5]
        exact addr_add_8 IN_BASE k (by have : IN_BASE.toNat = 0x40000000 := rfl; omega)
      have hx11_5 : s5.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * features.length) := by
        simp [hr5, hr4, hr3, hr2, hr1, hx11]
      obtain ⟨s6, hs6, hp6', hc6', hm6', hco6, hr6⟩ := mk_step_pc
        (step_BLTU s5 .x5 .x11 (BitVec.ofNat 13 (8192 - 20)) (by rw [hc5, hp5]; exact hcode11)
          (by decide) (fun _ => by rw [hp5]; rfl))
      have hbrUlt : BitVec.ult (s5.getReg .x5) (s5.getReg .x11) = decide (k + 1 < features.length) := by
        rw [hx5_5, hx11_5]
        exact ptr_ult_iff IN_BASE (k + 1) features.length (by have : IN_BASE.toNat = 0x40000000 := rfl; omega)
      have hrun6 : stepN 6 s = some s6 := by
        rw [stepN_cons 5 s s1 hs1, stepN_cons 4 s1 s2 hs2, stepN_cons 3 s2 s3 hs3,
            stepN_cons 2 s3 s4 hs4, stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6, stepN_zero]
      have hco6_le : s6.cost.le (s.cost + { alu := 3, mem := 1, branch := 1, mulDiv := 1 }) := by
        rw [hco6, hco5, hco4, hco3, hco2, hco1]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
      cases rem' with
      | zero =>
        have hkEnd : k + 1 = features.length := by omega
        have htakeAll : features.take (k + 1) = features := by rw [hkEnd, List.take_length]
        have hnotlt : ¬ (k + 1 < features.length) := by omega
        refine ⟨6, s6, hrun6,
          by rw [hp6', hbrUlt, decide_eq_false hnotlt]; simp only [Bool.false_eq_true, ↓reduceIte, hp5]; rfl,
          by rw [hc6', hc5], by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx1],
          by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx16],
          by simp [hr6, hr5, hr4, hx6_3, htakeAll],
          by obtain ⟨ha, hm, hb, hd⟩ := hco6_le; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega⟩
      | succ rem'' =>
        have hltNext : k + 1 < features.length := by omega
        obtain ⟨stRest, sEnd, hrRest, hpEnd, hcEnd, hx1End, hx16End, hx6End, hcoEnd⟩ :=
          ih s6 (k + 1) (by omega) (by omega)
            (by rw [hc6', hc5]) (by rw [hm6', hm5', hm4', hm3', hm2', hm1', hsm])
            (by rw [hp6', hbrUlt, decide_eq_true hltNext]; simp only [↓reduceIte, hp5]; rfl)
            (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx1])
            (by rw [hr6, hx5_5])
            (by simp [hr6, hr5, hr4, hx6_3])
            (by rw [hr6, hx11_5])
            (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx16])
            (by simp [hr6, hr5, hx29_4])
            (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx30])
        refine ⟨6 + stRest, sEnd, stepN_trans hrun6 hrRest, hpEnd, hcEnd, hx1End, hx16End, hx6End, ?_⟩
        obtain ⟨ha1, hm1, hb1, hd1⟩ := hco6_le
        obtain ⟨ha2, hm2, hb2, hd2⟩ := hcoEnd
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv,
                     Nat.mul_add, Nat.mul_one] at ha1 hm1 hb1 hd1 ha2 hm2 hb2 hd2 ⊢ <;> omega
  -- Prologue (idx 0..5)
  let s0 := initPureState mlScorerWords inp
  obtain ⟨p1, hp0, hp1', hc1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
    (step_SLLI s0 .x11 .x11 3#6 (by simp only [s0, initPureState_code, initPureState_pc]; exact hcode0))
  have hp1 : p1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
  have hc1 : p1.code = loadWords CODE_BASE mlScorerWords := by rw [hc1']; rfl
  have hx11_1 : p1.getReg .x11 = BitVec.ofNat 64 (8 * features.length) := by
    rw [hr1]; simp only [↓reduceIte, s0, initPureState_x11, pureMetaArgs, inp]
    simp only [List.map_cons, List.map_nil, List.append_nil, List.getD_cons_zero]
    exact sll3_mul8 features.length (by unfold MAX_ARRAY_LEN; omega)
  obtain ⟨p2, hp1s, hp2', hc2', hm2', hco2, hr2⟩ := mk_step_reg (by decide) (step_ADD p1 .x11 .x10 .x11 (by rw [hc1, hp1]; exact hcode1))
  have hp2 : p2.pc = CODE_BASE + 8#64 := by rw [hp2', hp1]; rfl
  have hc2 : p2.code = loadWords CODE_BASE mlScorerWords := by rw [hc2', hc1]
  have hx11_2 : p2.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * features.length) := by
    rw [hr2]; simp only [↓reduceIte, hx11_1, hr1, reduceCtorEq, s0, initPureState_x10]
  obtain ⟨p3, hp2s, hp3', hc3', hm3', hco3, hr3⟩ := mk_step_reg (by decide) (step_ADDI p2 .x5 .x10 0#12 (by rw [hc2, hp2]; exact hcode2))
  have hp3 : p3.pc = CODE_BASE + 12#64 := by rw [hp3', hp2]; rfl
  have hc3 : p3.code = loadWords CODE_BASE mlScorerWords := by rw [hc3', hc2]
  obtain ⟨p4, hp3s, hp4', hc4', hm4', hco4, hr4⟩ := mk_step_reg (by decide) (step_ADDI p3 .x6 .x0 0#12 (by rw [hc3, hp3]; exact hcode3))
  have hp4 : p4.pc = CODE_BASE + 16#64 := by rw [hp4', hp3]; rfl
  have hc4 : p4.code = loadWords CODE_BASE mlScorerWords := by rw [hc4', hc3]
  obtain ⟨p5, hp4s, hp5', hc5', hm5', hco5, hr5⟩ := mk_step_reg (by decide) (step_ADDI p4 .x29 .x0 60#12 (by rw [hc4, hp4]; exact hcode4))
  have hp5 : p5.pc = CODE_BASE + 20#64 := by rw [hp5', hp4]; rfl
  have hc5 : p5.code = loadWords CODE_BASE mlScorerWords := by rw [hc5', hc4]
  obtain ⟨p6, hp5s, hp6', hc6', hm6', hco6, hr6⟩ := mk_step_reg (by decide) (step_ADDI p5 .x30 .x0 20#12 (by rw [hc5, hp5]; exact hcode5))
  have hp6 : p6.pc = CODE_BASE + 24#64 := by rw [hp6', hp5]; rfl
  have hproRun : stepN 6 s0 = some p6 := by
    rw [stepN_cons 5 s0 p1 hp0, stepN_cons 4 p1 p2 hp1s, stepN_cons 3 p2 p3 hp2s,
        stepN_cons 2 p3 p4 hp3s, stepN_cons 1 p4 p5 hp4s, stepN_cons 0 p5 p6 hp5s, stepN_zero]
  have hproCost : p6.cost = { alu := 6, mem := 0, branch := 0, mulDiv := 0 } := by
    rw [hco6, hco5, hco4, hco3, hco2, hco1]; rfl
  -- Run loop over all `features.length` elements
  obtain ⟨stL, sMid, hrL, hpMid, hcMid, hx1Mid, hx16Mid, hx6Mid, hcoMid⟩ :=
    hloop features.length p6 0 (by omega) h1len
      (by rw [hc6', hc5]) (by rw [hm6', hm5', hm4', hm3', hm2', hm1']; simp [s0, inp]) hp6
      (by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0])
      (by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0, add_zero_imm])
      (by simp [hr6, hr5, hr4]; rfl)
      (by simp [hr6, hr5, hr4, hr3, hx11_2])
      (by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0])
      (by simp [hr6, hr5]; rfl)
      (by simp [hr6]; rfl)
  -- Epilogue (idx 12..25): scale /1000, +500, clamp [0, 1000], threshold 500, store & ret
  have hdotB := dotSumFrom_bounds 0 features hfeat
  have hdotRange : I64.inSignedRange (dotSumFrom 0 features) :=
    inRange_of_abs_le _ (by omega)
  let rawScore : Int := 500 + (dotSumFrom 0 features).tdiv 1000
  have hrawB : -50000 ≤ rawScore ∧ rawScore ≤ 50000 := by
    have hm := Int.mul_tdiv_add_tmod (dotSumFrom 0 features) 1000
    have hr : ((dotSumFrom 0 features).tmod 1000).natAbs < 1000 := by
      rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (by decide)
    omega
  have hrawRange : I64.inSignedRange rawScore := inRange_of_abs_le _ (by omega)
  obtain ⟨e1, he1, hpe1', hce1', hme1', hcoe1, hre1⟩ := mk_step_reg (by decide) (step_ADDI sMid .x7 .x0 1000#12 (by rw [hcMid, hpMid]; exact hcode12))
  have hpe1 : e1.pc = CODE_BASE + 52#64 := by rw [hpe1', hpMid]; rfl
  have hce1 : e1.code = loadWords CODE_BASE mlScorerWords := by rw [hce1', hcMid]
  obtain ⟨e2, he2, hpe2', hce2', hme2', hcoe2, hre2⟩ := mk_step_reg (by decide) (step_DIV e1 .x6 .x6 .x7 (by rw [hce1, hpe1]; exact hcode13))
  have hpe2 : e2.pc = CODE_BASE + 56#64 := by rw [hpe2', hpe1]; rfl
  have hce2 : e2.code = loadWords CODE_BASE mlScorerWords := by rw [hce2', hce1]
  have hx6_e2 : e2.getReg .x6 = I64.ofSignedInt ((dotSumFrom 0 features).tdiv 1000) := by
    rw [hre2]; simp only [↓reduceIte, hre1, hx6Mid]
    simpa using rvDiv64_by_1000 (dotSumFrom 0 features) hdotRange
  obtain ⟨e3, he3, hpe3', hce3', hme3', hcoe3, hre3⟩ := mk_step_reg (by decide) (step_ADDI e2 .x6 .x6 500#12 (by rw [hce2, hpe2]; exact hcode14))
  have hpe3 : e3.pc = CODE_BASE + 60#64 := by rw [hpe3', hpe2]; rfl
  have hce3 : e3.code = loadWords CODE_BASE mlScorerWords := by rw [hce3', hce2]
  have hx6_e3 : e3.getReg .x6 = I64.ofSignedInt rawScore := by
    rw [hre3]; simp only [↓reduceIte, hx6_e2]
    have h500 : BitVec.signExtend 64 500#12 = I64.ofSignedInt 500 := by decide
    rw [h500]; unfold I64.ofSignedInt rawScore
    rw [Int.add_comm 500 _]
    exact (BitVec.ofInt_add (n := 64) _ _).symm
  -- Clamp low at 0 (idx 15..16 -> idx 17 PC = CODE_BASE + 68)
  let loClamped : Int := if rawScore < 0 then 0 else rawScore
  have hloRange : I64.inSignedRange loClamped := by
    dsimp only [loClamped]; split <;> exact inRange_of_abs_le _ (by omega)
  have hclampLo : ∃ stLo eLo,
      stepN stLo e3 = some eLo ∧ eLo.pc = CODE_BASE + 68#64 ∧
      eLo.code = loadWords CODE_BASE mlScorerWords ∧
      eLo.getReg .x1 = HALT_ADDR ∧ eLo.getReg .x16 = OUT_BASE ∧
      eLo.getReg .x7 = 1000#64 ∧
      eLo.getReg .x6 = I64.ofSignedInt loClamped ∧
      eLo.cost.le (e3.cost + { alu := 1, mem := 0, branch := 1, mulDiv := 0 }) := by
    have hbr := step_BGE e3 .x6 .x0 8#13 (by rw [hce3, hpe3]; exact hcode15) (by decide) (fun _ => by rw [hpe3]; rfl)
    have hslt : BitVec.slt (e3.getReg .x6) (e3.getReg .x0) = decide (rawScore < 0) := by
      rw [hx6_e3]
      have h0 : e3.getReg .x0 = 0#64 := rfl
      have htoI : (I64.ofSignedInt rawScore).toInt = rawScore := I64.toSignedInt_ofSignedInt rawScore hrawRange
      rw [h0]
      by_cases h : rawScore < 0
      · rw [decide_eq_true h, BitVec.slt_iff_toInt_lt, htoI]
        simpa using h
      · rw [decide_eq_false h]
        cases hlt : BitVec.slt (I64.ofSignedInt rawScore) 0#64 with
        | false => rfl
        | true =>
          rw [BitVec.slt_iff_toInt_lt, htoI] at hlt
          exact absurd hlt h
    by_cases hlt0 : rawScore < 0
    · rw [hslt, decide_eq_true hlt0] at hbr; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      obtain ⟨ea, hea, hpea', hcea', _, hcoea, hrea⟩ := mk_step_pc hbr
      have hpea : ea.pc = CODE_BASE + 64#64 := by rw [hpea', hpe3]; rfl
      have hcea : ea.code = loadWords CODE_BASE mlScorerWords := by rw [hcea', hce3]
      obtain ⟨eb, heb, hpeb', hceb', _, hcoeb, hreb⟩ := mk_step_reg (by decide) (step_ADDI ea .x6 .x0 0#12 (by rw [hcea, hpea]; exact hcode16))
      refine ⟨2, eb, by rw [stepN_cons 1 e3 ea hea, stepN_cons 0 ea eb heb, stepN_zero],
        by rw [hpeb', hpea]; rfl, by rw [hceb', hcea],
        by simp [hreb, hrea, hre3, hre2, hre1, hx1Mid],
        by simp [hreb, hrea, hre3, hre2, hre1, hx16Mid],
        by simp [hreb, hrea, hre3, hre2, hre1],
        by simp [hreb, loClamped, hlt0]; rfl,
        by rw [hcoeb, hcoea]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega⟩
    · rw [hslt, decide_eq_false hlt0] at hbr; simp only [Bool.not_false, ↓reduceIte] at hbr
      obtain ⟨ea, hea, hpea', hcea', _, hcoea, hrea⟩ := mk_step_pc hbr
      refine ⟨1, ea, by rw [stepN_cons 0 e3 ea hea, stepN_zero],
        by rw [hpea', hpe3]; rfl, by rw [hcea', hce3],
        by simp [hrea, hre3, hre2, hre1, hx1Mid],
        by simp [hrea, hre3, hre2, hre1, hx16Mid],
        by simp [hrea, hre3, hre2, hre1],
        by simp [hrea, hx6_e3, loClamped, hlt0],
        by rw [hcoea]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega⟩
  obtain ⟨stLo, eLo, hrLo, hpLo, hcLo, hx1Lo, hx16Lo, hx7Lo, hx6Lo, hcoLo⟩ := hclampLo
  -- Clamp high at 1000 (idx 17..18 -> idx 19 PC = CODE_BASE + 76)
  have hscEq : (if 1000 < loClamped then 1000 else loClamped) = sc := by
    dsimp only [sc, mlScoreInt, clampInt, loClamped]
    by_cases h1 : rawScore < 0 <;> by_cases h2 : 1000 < rawScore <;> simp [h1, h2] <;> omega
  have hscBounds : 0 ≤ sc ∧ sc ≤ 1000 := by
    dsimp only [sc, mlScoreInt, clampInt]
    split
    · omega
    · split <;> omega
  have hscRange : I64.inSignedRange sc := inRange_of_abs_le _ (by omega)
  have hclampHi : ∃ stHi eHi,
      stepN stHi eLo = some eHi ∧ eHi.pc = CODE_BASE + 76#64 ∧
      eHi.code = loadWords CODE_BASE mlScorerWords ∧
      eHi.getReg .x1 = HALT_ADDR ∧ eHi.getReg .x16 = OUT_BASE ∧
      eHi.getReg .x6 = I64.ofSignedInt sc ∧
      eHi.cost.le (eLo.cost + { alu := 1, mem := 0, branch := 1, mulDiv := 0 }) := by
    have hbr := step_BGE eLo .x7 .x6 8#13 (by rw [hcLo, hpLo]; exact hcode17) (by decide) (fun _ => by rw [hpLo]; rfl)
    have hslt : BitVec.slt (eLo.getReg .x7) (eLo.getReg .x6) = decide (1000 < loClamped) := by
      rw [hx7Lo, hx6Lo]
      have h1000 : (1000#64 : Word).toInt = 1000 := by decide
      have htoI : (I64.ofSignedInt loClamped).toInt = loClamped := I64.toSignedInt_ofSignedInt loClamped hloRange
      by_cases h : 1000 < loClamped
      · rw [decide_eq_true h, BitVec.slt_iff_toInt_lt, h1000, htoI]
        exact h
      · rw [decide_eq_false h]
        cases hlt : BitVec.slt 1000#64 (I64.ofSignedInt loClamped) with
        | false => rfl
        | true =>
          rw [BitVec.slt_iff_toInt_lt, h1000, htoI] at hlt
          exact absurd hlt h
    by_cases hgt : 1000 < loClamped
    · rw [hslt, decide_eq_true hgt] at hbr; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      obtain ⟨ea, hea, hpea', hcea', _, hcoea, hrea⟩ := mk_step_pc hbr
      have hpea : ea.pc = CODE_BASE + 72#64 := by rw [hpea', hpLo]; rfl
      have hcea : ea.code = loadWords CODE_BASE mlScorerWords := by rw [hcea', hcLo]
      obtain ⟨eb, heb, hpeb', hceb', _, hcoeb, hreb⟩ := mk_step_reg (by decide) (step_ADDI ea .x6 .x7 0#12 (by rw [hcea, hpea]; exact hcode18))
      refine ⟨2, eb, by rw [stepN_cons 1 eLo ea hea, stepN_cons 0 ea eb heb, stepN_zero],
        by rw [hpeb', hpea]; rfl, by rw [hceb', hcea],
        by simp [hreb, hrea, hx1Lo], by simp [hreb, hrea, hx16Lo],
        by rw [← hscEq, if_pos hgt]; simp [hreb, hrea, hx7Lo, add_zero_imm]; rfl,
        by rw [hcoeb, hcoea]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega⟩
    · rw [hslt, decide_eq_false hgt] at hbr; simp only [Bool.not_false, ↓reduceIte] at hbr
      obtain ⟨ea, hea, hpea', hcea', _, hcoea, hrea⟩ := mk_step_pc hbr
      refine ⟨1, ea, by rw [stepN_cons 0 eLo ea hea, stepN_zero],
        by rw [hpea', hpLo]; rfl, by rw [hcea', hcLo],
        by simp [hrea, hx1Lo], by simp [hrea, hx16Lo],
        by rw [← hscEq, if_neg hgt, hrea, hx6Lo],
        by rw [hcoea]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega⟩
  obtain ⟨stHi, eHi, hrHi, hpHi, hcHi, hx1Hi, hx16Hi, hx6Hi, hcoHi⟩ := hclampHi
  -- Threshold + store + return (idx 19..25: 7 steps)
  obtain ⟨f1, hf1, hpf1', hcf1', _, hcof1, hrf1⟩ := mk_step_reg (by decide) (step_ADDI eHi .x28 .x0 500#12 (by rw [hcHi, hpHi]; exact hcode19))
  have hpf1 : f1.pc = CODE_BASE + 80#64 := by rw [hpf1', hpHi]; rfl
  have hcf1 : f1.code = loadWords CODE_BASE mlScorerWords := by rw [hcf1', hcHi]
  obtain ⟨f2, hf2, hpf2', hcf2', _, hcof2, hrf2⟩ := mk_step_reg (by decide) (step_SLT f1 .x11 .x6 .x28 (by rw [hcf1, hpf1]; exact hcode20))
  have hpf2 : f2.pc = CODE_BASE + 84#64 := by rw [hpf2', hpf1]; rfl
  have hcf2 : f2.code = loadWords CODE_BASE mlScorerWords := by rw [hcf2', hcf1]
  have hx11_f2 : f2.getReg .x11 = if sc < 500 then 1#64 else 0#64 := by
    rw [hrf2]; simp only [↓reduceIte, hrf1, hx6Hi]
    have h500 : BitVec.signExtend 64 500#12 = 500#64 := by decide
    have h500Int : (500#64 : Word).toInt = 500 := by decide
    have hscI : (I64.ofSignedInt sc).toInt = sc := I64.toSignedInt_ofSignedInt sc hscRange
    simp only [MachineState.getReg_x0, BitVec.zero_add, h500]
    by_cases hlt : sc < 500
    · simp only [hlt, ↓reduceIte]
      have hs : BitVec.slt (I64.ofSignedInt sc) 500#64 = true := by
        rw [BitVec.slt_iff_toInt_lt, hscI, h500Int]; exact hlt
      simp [hs]
    · simp only [hlt, ↓reduceIte]
      have hs : BitVec.slt (I64.ofSignedInt sc) 500#64 = false := by
        cases h : BitVec.slt (I64.ofSignedInt sc) 500#64 with
        | false => rfl
        | true =>
          rw [BitVec.slt_iff_toInt_lt, hscI, h500Int] at h
          exact absurd h hlt
      simp [hs]
  obtain ⟨f3, hf3, hpf3', hcf3', _, hcof3, hrf3⟩ := mk_step_reg (by decide) (step_XORI f2 .x11 .x11 1#12 (by rw [hcf2, hpf2]; exact hcode21))
  have hpf3 : f3.pc = CODE_BASE + 88#64 := by rw [hpf3', hpf2]; rfl
  have hcf3 : f3.code = loadWords CODE_BASE mlScorerWords := by rw [hcf3', hcf2]
  have hx11_f3 : f3.getReg .x11 = dec := by
    rw [hrf3]; simp only [↓reduceIte, hx11_f2]
    dsimp only [dec, mlDecision]
    have hx1 : (1#64 : Word) ^^^ BitVec.signExtend 64 1#12 = 0#64 := by decide
    have hx0 : (0#64 : Word) ^^^ BitVec.signExtend 64 1#12 = 1#64 := by decide
    by_cases hlt : sc < 500
    · have hge : ¬ (500 ≤ mlScoreInt features) := by dsimp only [sc] at hlt; omega
      simp [hlt, hge, hx1]
    · have hge : 500 ≤ mlScoreInt features := by dsimp only [sc] at hlt; omega
      simp [hlt, hge, hx0]
  have hx16_f3 : f3.getReg .x16 = OUT_BASE := by simp [hrf3, hrf2, hrf1, hx16Hi]
  have hx6_f3 : f3.getReg .x6 = I64.ofSignedInt sc := by simp [hrf3, hrf2, hrf1, hx6Hi]
  obtain ⟨f4, hf4, hpf4', hcf4', hmf4', hcof4, hrf4⟩ := mk_step_mem (step_SD f3 .x16 .x6 0#12 (by rw [hcf3, hpf3]; exact hcode22)
    (by rw [hx16_f3, add_zero_imm]; exact outBase_valid_dword 0 (by unfold MAX_ARRAY_LEN; decide)))
  have hpf4 : f4.pc = CODE_BASE + 92#64 := by rw [hpf4', hpf3]; rfl
  have hcf4 : f4.code = loadWords CODE_BASE mlScorerWords := by rw [hcf4', hcf3]
  obtain ⟨f5, hf5, hpf5', hcf5', hmf5', hcof5, hrf5⟩ := mk_step_mem (step_SD f4 .x16 .x11 8#12 (by rw [hcf4, hpf4]; exact hcode23)
    (by rw [hrf4, hx16_f3]; exact outBase_valid_dword 1 (by unfold MAX_ARRAY_LEN; decide)))
  have hpf5 : f5.pc = CODE_BASE + 96#64 := by rw [hpf5', hpf4]; rfl
  have hcf5 : f5.code = loadWords CODE_BASE mlScorerWords := by rw [hcf5', hcf4]
  obtain ⟨f6, hf6, hpf6', hcf6', hmf6', hcof6, hrf6⟩ := mk_step_reg (by decide) (step_ADDI f5 .x10 .x6 0#12 (by rw [hcf5, hpf5]; exact hcode24))
  have hpf6 : f6.pc = CODE_BASE + 100#64 := by rw [hpf6', hpf5]; rfl
  have hcf6 : f6.code = loadWords CODE_BASE mlScorerWords := by rw [hcf6', hcf5]
  have hx1_f6 : f6.getReg .x1 = HALT_ADDR := by simp [hrf6, hrf5, hrf4, hrf3, hrf2, hrf1, hx1Hi]
  have hf7r := step_JALR f6 .x0 .x1 0#12 (by rw [hcf6, hpf6]; exact hcode25) (by rw [hx1_f6]; rfl)
  simp only [MachineState.setReg_x0] at hf7r
  obtain ⟨f7, hf7, hpf7', _, hmf7', hcof7, hrf7⟩ := mk_step_pc hf7r
  have hrTail : stepN 7 eHi = some f7 := by
    rw [stepN_cons 6 eHi f1 hf1, stepN_cons 5 f1 f2 hf2, stepN_cons 4 f2 f3 hf3,
        stepN_cons 3 f3 f4 hf4, stepN_cons 2 f4 f5 hf5, stepN_cons 1 f5 f6 hf6,
        stepN_cons 0 f6 f7 hf7, stepN_zero]
  have hrE3 : stepN 3 sMid = some e3 := by
    rw [stepN_cons 2 sMid e1 he1, stepN_cons 1 e1 e2 he2, stepN_cons 0 e2 e3 he3, stepN_zero]
  have hrunAll : stepN (((((6 + stL) + 3) + stLo) + stHi) + 7) s0 = some f7 :=
    stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hproRun hrL) hrE3) hrLo) hrHi) hrTail
  have hmf7Eq : f7.mem = writeDword (writeDword f3.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) (I64.ofSignedInt sc))
      (OUT_BASE + BitVec.ofNat 64 (8 * 1)) dec := by
    simp only [hmf7', hmf6', hmf5', hmf4', hrf4, hx16_f3, hx11_f3, hx6_f3, add_zero_imm]; rfl
  refine ⟨_, f7, hrunAll, by rw [hpf7', hx1_f6]; rfl, ?_,
    by simp [hrf7, hrf6, hrf5, hrf4, hx6_f3, add_zero_imm],
    by simp [hrf7, hrf6, hrf5, hrf4, hx11_f3], ?_, hscBounds, ?_, ?_⟩
  · -- Total steps ≤ 32 * n + 128
    rw [hcof7, hcof6, hcof5, hcof4, hcof3, hcof2, hcof1]
    obtain ⟨haH, hmH, hbH, hdH⟩ := hcoHi
    obtain ⟨haL, hmL, hbL, hdL⟩ := hcoLo
    rw [hcoe3, hcoe2, hcoe1] at haL hmL hbL hdL
    obtain ⟨haM, hmM, hbM, hdM⟩ := hcoMid
    rw [hproCost] at haM hmM hbM hdM
    simp only [CostVec.total, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at *
    omega
  · unfold readOutWords readOutWordsAt
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
               List.map_nil, List.singleton_append, hmf7Eq]
    have r0 : readDword (writeDword (writeDword f3.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) (I64.ofSignedInt sc))
        (OUT_BASE + BitVec.ofNat 64 (8 * 1)) dec) (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = I64.ofSignedInt sc := by
      rw [readDword_writeDword_diff_slot _ OUT_BASE 1 0 _ (by have : OUT_BASE.toNat = 0x40004000 := rfl; omega) (by decide)]
      exact readDword_writeDword_same _ _ _
    have r1 : readDword (writeDword (writeDword f3.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) (I64.ofSignedInt sc))
        (OUT_BASE + BitVec.ofNat 64 (8 * 1)) dec) (OUT_BASE + BitVec.ofNat 64 (8 * 1)) = dec :=
      readDword_writeDword_same _ _ _
    exact List.cons.injEq .. |>.mpr ⟨r0, List.cons.injEq .. |>.mpr ⟨r1, rfl⟩⟩
  · dsimp only [dec, mlDecision]
    by_cases h : 500 ≤ mlScoreInt features <;> simp [h]
  · dsimp only [dec, mlDecision, sc]
    by_cases h : 500 ≤ mlScoreInt features
    · simp [h]
    · simp only [h, ↓reduceIte, iff_false]
      decide

/-! ## 2-Run Lipschitz Stability Hyperproperty (`|score1 - score2| ≤ 50`) & Quantization Bound -/

private theorem dotSumFrom_diff_bound (idx : Nat) (xs ys : List I64)
    (hlen : xs.length = ys.length)
    (hpert : ∀ i (hi : i < xs.length),
      (I64.toSignedInt (xs[i]'hi) - I64.toSignedInt (ys[i]'(hlen ▸ hi))).natAbs ≤ 10) :
    (dotSumFrom idx xs - dotSumFrom idx ys).natAbs ≤ 600 * xs.length := by
  induction xs generalizing idx ys with
  | nil =>
    cases ys with
    | nil => simp [dotSumFrom]
    | cons _ _ => simp at hlen
  | cons x rx ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ry =>
      have hlen' : rx.length = ry.length := by simp at hlen; omega
      have h0 : (I64.toSignedInt x - I64.toSignedInt y).natAbs ≤ 10 := by
        have h := hpert 0 (by simp)
        simp only [List.getElem_cons_zero] at h
        exact h
      have hrest := ih (idx + 1) ry hlen' (fun i hi => by
        have h := hpert (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at h
        exact h)
      simp only [dotSumFrom, List.length_cons]
      have hrearr : (I64.toSignedInt x * mlWeight idx + dotSumFrom (idx + 1) rx) -
          (I64.toSignedInt y * mlWeight idx + dotSumFrom (idx + 1) ry) =
          (I64.toSignedInt x - I64.toSignedInt y) * mlWeight idx +
          (dotSumFrom (idx + 1) rx - dotSumFrom (idx + 1) ry) := by
        rw [Int.sub_mul]; omega
      rw [hrearr]
      have hw : (mlWeight idx).natAbs ≤ 60 := mlWeight_abs_le idx
      have hterm : ((I64.toSignedInt x - I64.toSignedInt y) * mlWeight idx).natAbs ≤ 600 := by
        rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul h0 hw) (by decide)
      omega

private theorem tdiv_1000_diff_le_50 (a b : Int) (h : (a - b).natAbs ≤ 38400) :
    (a.tdiv 1000 - b.tdiv 1000).natAbs ≤ 50 := by
  have ha := Int.mul_tdiv_add_tmod a 1000
  have hb := Int.mul_tdiv_add_tmod b 1000
  have hra : (a.tmod 1000).natAbs < 1000 := by
    rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (by decide)
  have hrb : (b.tmod 1000).natAbs < 1000 := by
    rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (by decide)
  omega

private theorem clampInt_lip1 (a b lo hi : Int) (hlo : lo ≤ hi) :
    (clampInt a lo hi - clampInt b lo hi).natAbs ≤ (a - b).natAbs := by
  unfold clampInt
  by_cases h1 : a < lo <;> by_cases h2 : hi < a <;> by_cases h3 : b < lo <;> by_cases h4 : hi < b <;>
    simp [h1, h2, h3, h4] <;> omega

/-- Proved 2-run Lipschitz stability hyperproperty matching `specs/v3/ml_scorer.wrela`:
    for ANY two valid feature arrays of equal length `1..64` differing by at most `10`
    per coordinate, the RV64IM scorer outputs differ by at most `50`! -/
theorem mlScorer_lipschitz_50 (f1 f2 : List I64)
    (hv1 : ValidFeatures f1) (hv2 : ValidFeatures f2)
    (hlen : f1.length = f2.length)
    (hpert : ∀ i (hi : i < f1.length),
      (I64.toSignedInt (f1[i]'hi) - I64.toSignedInt (f2[i]'(hlen ▸ hi))).natAbs ≤ 10) :
    (mlScoreInt f1 - mlScoreInt f2).natAbs ≤ 50 := by
  have hdot := dotSumFrom_diff_bound 0 f1 f2 hlen hpert
  have hdot38400 : (dotSumFrom 0 f1 - dotSumFrom 0 f2).natAbs ≤ 38400 := by
    have h64 := hv1.2.1; omega
  have hdiv := tdiv_1000_diff_le_50 (dotSumFrom 0 f1) (dotSumFrom 0 f2) hdot38400
  unfold mlScoreInt
  have hcl := clampInt_lip1 (500 + (dotSumFrom 0 f1).tdiv 1000) (500 + (dotSumFrom 0 f2).tdiv 1000) 0 1000 (by decide)
  have hsub : (500 + (dotSumFrom 0 f1).tdiv 1000) - (500 + (dotSumFrom 0 f2).tdiv 1000) =
      (dotSumFrom 0 f1).tdiv 1000 - (dotSumFrom 0 f2).tdiv 1000 := by omega
  rw [hsub] at hcl
  omega

/-- Exact rational quantization bound connecting `Fixed 1000` feature-weight multiplication
    directly to `Wrela.Core.DataAndStreams.Fixed.mulTrunc_realBound` (zero IEEE-754 floats!). -/
theorem mlScorer_fixed_quantization_realBound (feat weight : Fixed 1000) :
    RealBound ((feat.mulTrunc weight).toWRat (by decide))
      (feat.toWRat (by decide) * weight.toWRat (by decide))
      ⟨1, 1000, by decide⟩ :=
  Fixed.mulTrunc_realBound (by decide) feat weight

end V3Proofs.MlScorer
