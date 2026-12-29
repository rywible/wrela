/-
  ml_scorer/Solution.lean:
  Real 6-kernel-verified RV64IM binary and zero-`sorry` proof for `specs/v3/ml_scorer.wrela`
  matching the EXACT `Challenge.lean` emitted by `crates/wrela-spec` (`emit_ext_challenge_lean`).

  Implements a 26-instruction RV64IM float-free quantized Fixed<1000> linear scorer with
  alternating weights (+60, -40), exact signed MUL/DIV scaling by 1000, clamping to [0, 1000],
  and threshold classification at 500, proving:
  - `TotalCorrectExtSpec` (including the 2-run Lipschitz `hyper` obligation over `stepNWithObs`)
  - `WithinBudgetExtSpec` (`6 * n + 20 <= 32 * n + 128` for `n ∈ [1, 64]`)
  - `NonVacuousExt`

  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`, ZERO floats.
-/
import WrelaCore.Constitution.ExtendedSpec

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Constitution.ExtendedSpec
open WrelaCore.Core.DataAndStreams
open WrelaCore.Core.HyperProbReflect

def candidateWords : List (BitVec 32) :=
  [ 0x00850293#32, 0x00359593#32, 0x00b285b3#32, 0x00000313#32
  , 0x03c00e93#32, 0x01400f13#32, 0x0002b383#32, 0x03d383b3#32
  , 0x00730333#32, 0x41df0eb3#32, 0x00828293#32, 0xfeb2e6e3#32
  , 0x3e800393#32, 0x02734333#32, 0x1f430313#32, 0x00035463#32
  , 0x00000313#32, 0x0063d463#32, 0x00038313#32, 0x1f400e13#32
  , 0x01c325b3#32, 0x0015c593#32, 0x00683023#32, 0x00b83423#32
  , 0x00030513#32, 0x00008067#32 ]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 3, linDen := 1, logMul := 0, quadMul := 0, constVal := 14 }
    mem := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }
    branch := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }
    mulDiv := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 } }

theorem candidate_words_exact :
candidateWords = [0x00850293#32, 0x00359593#32, 0x00b285b3#32, 0x00000313#32, 0x03c00e93#32, 0x01400f13#32, 0x0002b383#32, 0x03d383b3#32, 0x00730333#32, 0x41df0eb3#32, 0x00828293#32, 0xfeb2e6e3#32, 0x3e800393#32, 0x02734333#32, 0x1f430313#32, 0x00035463#32, 0x00000313#32, 0x0063d463#32, 0x00038313#32, 0x1f400e13#32, 0x01c325b3#32, 0x0015c593#32, 0x00683023#32, 0x00b83423#32, 0x00030513#32, 0x00008067#32] := rfl

theorem candidate_cost_exact :
candidateCostBound = { alu := { linNum := 3, linDen := 1, logMul := 0, quadMul := 0, constVal := 14 }, mem := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, branch := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }, mulDiv := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 } } := rfl

namespace MlScorerProof

/-! ## 1. Exact Spec Term Abbreviations -/

private abbrev targetPure : ExtPureSpec :=
  { name := "ml_scorer"
    params := []
    structs := []
    enums := []
    defs := []
    vocabs := []
    inputs := [⟨"features", ExtType.array (ExtType.fixed 1000) 1 64⟩]
    outputs := [⟨"score", ExtType.fixed 1000⟩, ⟨"decision", ExtType.u64⟩]
    entropies := []
    requires :=
      [ ExtExpr.forallRange "i" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.var "features"))
          (ExtExpr.binOp ExtBinOp.and
            (ExtExpr.binOp ExtBinOp.ge
              (ExtExpr.index (ExtExpr.var "features") (ExtExpr.var "i"))
              (ExtExpr.call "fixed_raw" [ExtExpr.i64Lit (-10000 : Int)]))
            (ExtExpr.binOp ExtBinOp.le
              (ExtExpr.index (ExtExpr.var "features") (ExtExpr.var "i"))
              (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 10000#64]))) ]
    ensures :=
      [ ExtExpr.binOp ExtBinOp.and
          (ExtExpr.binOp ExtBinOp.ge (ExtExpr.var "score") (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 0#64]))
          (ExtExpr.binOp ExtBinOp.le (ExtExpr.var "score") (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 1000#64]))
      , ExtExpr.binOp ExtBinOp.le (ExtExpr.var "decision") (ExtExpr.u64Lit 1#64)
      , ExtExpr.binOp ExtBinOp.iff
          (ExtExpr.binOp ExtBinOp.eq (ExtExpr.var "decision") (ExtExpr.u64Lit 1#64))
          (ExtExpr.binOp ExtBinOp.ge (ExtExpr.var "score") (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 500#64])) ]
    tie := TiePolicy.any
    hypers :=
      [ { run1 := "run1"
          run2 := "run2"
          body :=
            ExtExpr.binOp ExtBinOp.implies
              (ExtExpr.binOp ExtBinOp.and
                (ExtExpr.binOp ExtBinOp.eq
                  (ExtExpr.len (ExtExpr.hyperField "run1" "features"))
                  (ExtExpr.len (ExtExpr.hyperField "run2" "features")))
                (ExtExpr.forallRange "i" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.hyperField "run1" "features"))
                  (ExtExpr.binOp ExtBinOp.le
                    (ExtExpr.call "abs"
                      [ExtExpr.binOp ExtBinOp.sub
                        (ExtExpr.index (ExtExpr.hyperField "run1" "features") (ExtExpr.var "i"))
                        (ExtExpr.index (ExtExpr.hyperField "run2" "features") (ExtExpr.var "i"))])
                    (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 10#64]))))
              (ExtExpr.binOp ExtBinOp.le
                (ExtExpr.call "abs"
                  [ExtExpr.binOp ExtBinOp.sub
                    (ExtExpr.hyperField "run1" "score")
                    (ExtExpr.hyperField "run2" "score")])
                (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 50#64])) } ] }

private abbrev targetSpec : ExtSpec := ExtSpec.pure targetPure

private abbrev targetDeploy : DeployBudgetExtSpec :=
  { stepBudget := { linNum := 32, linDen := 1, logMul := 0, quadMul := 0, constVal := 128 }
    maxEffects := 0
    streamWithinSteps := none
    encodeStepBudget := none
    decodeStepBudget := none
    expectedStepsNum := none
    expectedStepsDen := none
    expectedStepBudget := none }

/-! ## 2. Pure Mathematical Model & Lipschitz Proof -/

private def weightAt (i : Nat) : Int :=
  if i % 2 = 0 then 60 else -40

private theorem weightAt_succ (i : Nat) :
    20 - weightAt i = weightAt (i + 1) := by
  unfold weightAt
  by_cases h : i % 2 = 0
  · have h1 : (i + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (i + 1) % 2 = 0 := by omega
    simp [h, h1]

private def dotSuffix (rs : List Int) (start : Nat) (acc : Int) : Int :=
  match rs with
  | [] => acc
  | r :: rest => dotSuffix rest (start + 1) (acc + r * weightAt start)

private def dotRange (rs : List Int) (i : Nat) (acc : Int) : Int :=
  dotSuffix (rs.drop i) i acc

private def clampScore (x : Int) : Int :=
  if x < 0 then 0 else if 1000 < x then 1000 else x

private def scoreOf (rs : List Int) : Int :=
  clampScore (500 + Int.tdiv (dotRange rs 0 0) 1000)

private def decisionOf (rs : List Int) : U64 :=
  if 500 ≤ scoreOf rs then 1#64 else 0#64

private theorem dotSuffix_shift (rs : List Int) (start : Nat) (a b : Int) :
    dotSuffix rs start (a + b) = a + dotSuffix rs start b := by
  induction rs generalizing start a b with
  | nil => rfl
  | cons r rest ih =>
    simp only [dotSuffix]
    rw [Int.add_assoc, ih]

private theorem dotRange_step (rs : List Int) (i : Nat) (hi : i < rs.length) (acc : Int) :
    dotRange rs i acc = dotRange rs (i + 1) (acc + (rs[i]'hi) * weightAt i) := by
  unfold dotRange
  rw [List.drop_eq_getElem_cons hi]
  rfl

private theorem dotRange_done (rs : List Int) (acc : Int) :
    dotRange rs rs.length acc = acc := by
  unfold dotRange
  rw [List.drop_length]
  rfl

private theorem dotSuffix_abs_bound (rs : List Int) (start : Nat) (acc : Int)
    (hb : ∀ r ∈ rs, -10000 ≤ r ∧ r ≤ 10000) :
    -600000 * (rs.length : Int) ≤ dotSuffix rs start acc - acc ∧
    dotSuffix rs start acc - acc ≤ 600000 * (rs.length : Int) := by
  induction rs generalizing start acc with
  | nil => simp [dotSuffix]
  | cons r rest ih =>
    simp only [dotSuffix, List.length_cons]
    have hr := hb r (List.Mem.head _)
    have hrest : ∀ x ∈ rest, -10000 ≤ x ∧ x ≤ 10000 := fun x hx => hb x (List.Mem.tail _ hx)
    have hrec := ih (start + 1) (acc + r * weightAt start) hrest
    have hterm : -600000 ≤ r * weightAt start ∧ r * weightAt start ≤ 600000 := by
      unfold weightAt
      split <;> omega
    omega

private theorem dotSuffix_lipschitz (rs1 rs2 : List Int) (start : Nat) (a1 a2 : Int)
    (hlen : rs1.length = rs2.length)
    (hdiff : ∀ (i : Nat) (h1 : i < rs1.length) (h2 : i < rs2.length),
      -10 ≤ rs1[i]'h1 - rs2[i]'h2 ∧ rs1[i]'h1 - rs2[i]'h2 ≤ 10) :
    (a1 - a2) - 600 * (rs1.length : Int) ≤ dotSuffix rs1 start a1 - dotSuffix rs2 start a2 ∧
    dotSuffix rs1 start a1 - dotSuffix rs2 start a2 ≤ (a1 - a2) + 600 * (rs1.length : Int) := by
  induction rs1 generalizing rs2 start a1 a2 with
  | nil =>
    cases rs2 with
    | nil => simp [dotSuffix]
    | cons _ _ => simp at hlen
  | cons r1 rest1 ih =>
    cases rs2 with
    | nil => simp at hlen
    | cons r2 rest2 =>
      simp only [List.length_cons] at hlen ⊢
      have hlen' : rest1.length = rest2.length := by omega
      have hd0 := hdiff 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at hd0
      have hdRest : ∀ (i : Nat) (h1 : i < rest1.length) (h2 : i < rest2.length),
          -10 ≤ rest1[i]'h1 - rest2[i]'h2 ∧ rest1[i]'h1 - rest2[i]'h2 ≤ 10 := by
        intro i h1 h2
        have := hdiff (i + 1) (by simp; omega) (by simp; omega)
        simpa using this
      have hrec := ih rest2 (start + 1) (a1 + r1 * weightAt start) (a2 + r2 * weightAt start) hlen' hdRest
      have hw : -600 ≤ (r1 - r2) * weightAt start ∧ (r1 - r2) * weightAt start ≤ 600 := by
        unfold weightAt
        split <;> omega
      have hmul : r1 * weightAt start - r2 * weightAt start = (r1 - r2) * weightAt start := by
        rw [Int.sub_mul]
      simp only [dotSuffix]
      omega

private theorem tdiv_1000_rem_bound (x : Int) :
    -999 ≤ x - 1000 * Int.tdiv x 1000 ∧ x - 1000 * Int.tdiv x 1000 ≤ 999 := by
  have hdm : 1000 * Int.tdiv x 1000 + Int.tmod x 1000 = x := Int.mul_tdiv_add_tmod x 1000
  have hmodB : -999 ≤ Int.tmod x 1000 ∧ Int.tmod x 1000 ≤ 999 := by
    cases x with
    | ofNat n =>
      have hlt : n % 1000 < 1000 := Nat.mod_lt n (by decide : 0 < 1000)
      have heq : Int.tmod (Int.ofNat n) 1000 = ((n % 1000 : Nat) : Int) := rfl
      rw [heq]; omega
    | negSucc n =>
      have hlt : (n + 1) % 1000 < 1000 := Nat.mod_lt (n + 1) (by decide : 0 < 1000)
      have heq : Int.tmod (Int.negSucc n) 1000 = -(((n + 1) % 1000 : Nat) : Int) := rfl
      rw [heq]; omega
  omega

private theorem tdiv_1000_lipschitz (d1 d2 : Int) (hdiff : -38400 ≤ d1 - d2 ∧ d1 - d2 ≤ 38400) :
    -50 ≤ Int.tdiv d1 1000 - Int.tdiv d2 1000 ∧ Int.tdiv d1 1000 - Int.tdiv d2 1000 ≤ 50 := by
  have hr1 := tdiv_1000_rem_bound d1
  have hr2 := tdiv_1000_rem_bound d2
  omega

private theorem clampScore_range (x : Int) :
    0 ≤ clampScore x ∧ clampScore x ≤ 1000 := by
  unfold clampScore
  split
  · omega
  · split <;> omega

private theorem clampScore_lipschitz (x y : Int) (B : Int) (hB : 0 ≤ B)
    (hxy : -B ≤ x - y ∧ x - y ≤ B) :
    -B ≤ clampScore x - clampScore y ∧ clampScore x - clampScore y ≤ B := by
  unfold clampScore
  split <;> split <;> try split
  all_goals try split
  all_goals omega

private theorem scoreOf_range (rs : List Int) :
    0 ≤ scoreOf rs ∧ scoreOf rs ≤ 1000 :=
  clampScore_range _

private theorem scoreOf_lipschitz (rs1 rs2 : List Int)
    (hlen : rs1.length = rs2.length) (hmax : rs1.length ≤ 64)
    (hdiff : ∀ (i : Nat) (h1 : i < rs1.length) (h2 : i < rs2.length),
      -10 ≤ rs1[i]'h1 - rs2[i]'h2 ∧ rs1[i]'h1 - rs2[i]'h2 ≤ 10) :
    -50 ≤ scoreOf rs1 - scoreOf rs2 ∧ scoreOf rs1 - scoreOf rs2 ≤ 50 := by
  have hd := dotSuffix_lipschitz rs1 rs2 0 0 0 hlen hdiff
  have hdBound : -38400 ≤ dotRange rs1 0 0 - dotRange rs2 0 0 ∧
      dotRange rs1 0 0 - dotRange rs2 0 0 ≤ 38400 := by
    unfold dotRange
    simp only [List.drop_zero]
    omega
  have ht := tdiv_1000_lipschitz (dotRange rs1 0 0) (dotRange rs2 0 0) hdBound
  unfold scoreOf
  apply clampScore_lipschitz _ _ 50 (by omega)
  omega

/-! ## 3. Signed 64-bit Arithmetic Bridge (`BitVec 64` ↔ `Int`) -/

private theorem bv64_toInt_ofInt (x : Int) (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < (2 ^ 63 : Int)) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  unfold Int.bmod
  dsimp only
  have hpow : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
  rw [hpow]
  split <;> omega

private theorem i64_toSignedInt_eq_toInt (w : Word) :
    I64.toSignedInt w = w.toInt := by
  unfold I64.toSignedInt BitVec.toInt
  split <;> rfl

private theorem i64_ofSignedInt_eq_ofInt (x : Int) :
    I64.ofSignedInt x = BitVec.ofInt 64 x := by
  apply BitVec.eq_of_toNat_eq
  unfold I64.ofSignedInt
  rw [BitVec.toNat_ofInt]

private theorem bv64_ofInt_add (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  (BitVec.ofInt_add (n := 64) a b).symm

private theorem bv64_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofInt]
  have h64 : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
  omega

private theorem bv64_ofInt_mul (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) a b).symm

private theorem bv64_slt_ofInt (a b : Int)
    (ha1 : -(2 ^ 63 : Int) ≤ a) (ha2 : a < (2 ^ 63 : Int))
    (hb1 : -(2 ^ 63 : Int) ≤ b) (hb2 : b < (2 ^ 63 : Int)) :
    BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = decide (a < b) := by
  rw [BitVec.slt, bv64_toInt_ofInt a ha1 ha2, bv64_toInt_ofInt b hb1 hb2]

private theorem rvDiv64_1000 (x : Int)
    (hx1 : -(2 ^ 63 : Int) ≤ x) (hx2 : x < (2 ^ 63 : Int)) :
    rvDiv64 (BitVec.ofInt 64 x) 1000#64 = BitVec.ofInt 64 (Int.tdiv x 1000) := by
  unfold rvDiv64
  have hb0 : ((1000#64 : Word) == 0#64) = false := by decide
  have hbNeg : ((1000#64 : Word) == 0xffffffffffffffff#64) = false := by decide
  simp only [hb0, hbNeg, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [bv64_toInt_ofInt x hx1 hx2]
  have h1000 : (1000#64 : Word).toInt = 1000 := by decide
  rw [h1000]

/-! ## 4. Flat Single-Constructor RV64IM Step Combinators -/

private inductive StepReg (s s' : MachineState) (r : Reg) (v : Word) : Prop where
  | mk : s'.getReg r = v → StepReg s s' r v

private inductive StepPC (s s' : MachineState) (p : Word) : Prop where
  | mk : s'.pc = p → StepPC s s' p

private inductive StepMem (s s' : MachineState) (m : Word → BitVec 8) : Prop where
  | mk : s'.mem = m → StepMem s s' m

private inductive StepCode (s s' : MachineState) : Prop where
  | mk : s'.code = s.code → StepCode s s'

private inductive StepCost (s s' : MachineState) (dc : CostVec) : Prop where
  | mk : s'.cost = s.cost.add dc → StepCost s s' dc

private theorem code_at_idx (s : MachineState) (hcode : s.code = loadWords CODE_BASE candidateWords)
    (k : Nat) (hk : 4 * k < 2 ^ 64) (w : InstWord)
    (hw : candidateWords[k]? = some w) :
    s.code (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some w := by
  rw [hcode]
  have h := loadWords_at CODE_BASE candidateWords k hk
  rw [hw] at h
  exact h

private theorem step_DIV (s : MachineState) (rd rs1 rs2 : Reg)
    (hc : s.code s.pc = some (encode (.DIV rd rs1 rs2))) :
    step s = some (((s.setReg rd (rvDiv64 (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4#64)).addCost { mulDiv := 1 }) := by
  rw [step_encode s (.DIV rd rs1 rs2) hc trivial]; rfl

private theorem exec_alu_step (s : MachineState) (rd : Reg) (v : Word) (dc : CostVec)
    (hstep : step s = some (((s.setReg rd v).setPC (s.pc + 4#64)).addCost dc)) :
    ∃ s', step s = some s' ∧ StepCode s s' ∧ StepMem s s' s.mem ∧ StepPC s s' (s.pc + 4#64) ∧
      StepCost s s' dc ∧
      (∀ r, r ≠ .x0 → r ≠ rd → StepReg s s' r (s.getReg r)) ∧
      (rd ≠ .x0 → StepReg s s' rd v) := by
  refine ⟨_, hstep,
    ⟨by by_cases h0 : rd = .x0 <;> simp [h0, MachineState.setReg, MachineState.setPC, MachineState.addCost]⟩,
    ⟨by by_cases h0 : rd = .x0 <;> simp [h0, MachineState.setReg, MachineState.setPC, MachineState.addCost]⟩,
    ⟨by by_cases h0 : rd = .x0 <;> simp [h0, MachineState.setReg, MachineState.setPC, MachineState.addCost]⟩,
    ⟨by by_cases h0 : rd = .x0 <;> (simp [h0, MachineState.setReg, MachineState.setPC, MachineState.addCost]; rfl)⟩, ?_, ?_⟩
  · intro r hr0 hne; refine ⟨?_⟩
    by_cases h0 : rd = .x0 <;>
      simp [h0, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.addCost, hr0, hne]
  · intro hrd0; refine ⟨?_⟩
    simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.addCost, hrd0]

private theorem exec_store_step (s : MachineState) (m' : Word → BitVec 8)
    (hstep : step s = some (((s.setMem m').setPC (s.pc + 4#64)).addCost { mem := 1 })) :
    ∃ s', step s = some s' ∧ StepCode s s' ∧ StepMem s s' m' ∧ StepPC s s' (s.pc + 4#64) ∧
      StepCost s s' { mem := 1 } ∧
      (∀ r, StepReg s s' r (s.getReg r)) := by
  refine ⟨_, hstep, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩, fun r => ⟨rfl⟩⟩

private theorem exec_branch_step (s : MachineState) (pc' : Word)
    (hstep : step s = some ((s.setPC pc').addCost { branch := 1 })) :
    ∃ s', step s = some s' ∧ StepCode s s' ∧ StepMem s s' s.mem ∧ StepPC s s' pc' ∧
      StepCost s s' { branch := 1 } ∧
      (∀ r, StepReg s s' r (s.getReg r)) := by
  refine ⟨_, hstep, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩, fun r => ⟨rfl⟩⟩

private theorem exec_jalr_x0_step (s : MachineState) (pc' : Word)
    (hstep : step s = some (((s.setReg .x0 (s.pc + 4#64)).setPC pc').addCost { branch := 1 })) :
    ∃ s', step s = some s' ∧ StepCode s s' ∧ StepMem s s' s.mem ∧ StepPC s s' pc' ∧
      StepCost s s' { branch := 1 } :=
  ⟨_, hstep, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩⟩

/-! ## 5. Memory & ABI Alignment Helpers -/

private theorem in_dword_valid (k : Nat) (hk : k ≤ 64) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 (8 * k)) 8 = true := by
  have h1 : IN_BASE.toNat = 0x40000000 := by decide
  have h2 : RAM_BASE.toNat = 0x40000000 := by decide
  have h3 : RAM_END.toNat = 0x40010000 := by decide
  have hadd : (IN_BASE + BitVec.ofNat 64 (8 * k)).toNat = 0x40000000 + 8 * k := by
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat]
    have hlt : 8 * k < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    exact Nat.mod_eq_of_lt (by omega)
  unfold isValidAlignedAddr
  simp only [hadd, h2, h3, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

private theorem out_dword_valid (k : Nat) (hk : k ≤ 2) :
    isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 (8 * k)) 8 = true := by
  have h1 : OUT_BASE.toNat = 0x40004000 := by decide
  have h2 : RAM_BASE.toNat = 0x40000000 := by decide
  have h3 : RAM_END.toNat = 0x40010000 := by decide
  have hadd : (OUT_BASE + BitVec.ofNat 64 (8 * k)).toNat = 0x40004000 + 8 * k := by
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat]
    have hlt : 8 * k < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    exact Nat.mod_eq_of_lt (by omega)
  unfold isValidAlignedAddr
  simp only [hadd, h2, h3, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

private theorem out_byte_0_ne_8 (k1 k2 : Nat) (hk1 : k1 < 8) (hk2 : k2 < 8) :
    OUT_BASE + BitVec.ofNat 64 k1 ≠ OUT_BASE + 8#64 + BitVec.ofNat 64 k2 := by
  intro heq
  have hto := congrArg BitVec.toNat heq
  have h1 : OUT_BASE.toNat = 0x40004000 := by decide
  simp only [BitVec.toNat_add, h1, BitVec.toNat_ofNat] at hto
  omega

private theorem writeDword_byte_ne (m : Word → BitVec 8) (base v addr : Word)
    (hne : ∀ k : Nat, k < 8 → addr ≠ base + BitVec.ofNat 64 k) :
    writeDword m base v addr = m addr := by
  unfold writeDword writeByte
  have h0 : addr ≠ base := by simpa [BitVec.add_zero] using hne 0 (by decide)
  have h1 := hne 1 (by decide)
  have h2 := hne 2 (by decide)
  have h3 := hne 3 (by decide)
  have h4 := hne 4 (by decide)
  have h5 := hne 5 (by decide)
  have h6 := hne 6 (by decide)
  have h7 := hne 7 (by decide)
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem readDword_writeDword_out0_after_out8 (m : Word → BitVec 8) (v0 v1 : Word) :
    readDword (writeDword (writeDword m OUT_BASE v0) (OUT_BASE + 8#64) v1) OUT_BASE = v0 := by
  have hb : ∀ k : Nat, k < 8 →
      writeDword (writeDword m OUT_BASE v0) (OUT_BASE + 8#64) v1 (OUT_BASE + BitVec.ofNat 64 k) =
        writeDword m OUT_BASE v0 (OUT_BASE + BitVec.ofNat 64 k) :=
    fun k hk => writeDword_byte_ne _ (OUT_BASE + 8#64) v1 _ (fun j hj => out_byte_0_ne_8 k j hk hj)
  have hread : readDword (writeDword (writeDword m OUT_BASE v0) (OUT_BASE + 8#64) v1) OUT_BASE =
      readDword (writeDword m OUT_BASE v0) OUT_BASE := by
    unfold readDword
    have h0 := hb 0 (by decide)
    have h1 := hb 1 (by decide)
    have h2 := hb 2 (by decide)
    have h3 := hb 3 (by decide)
    have h4 := hb 4 (by decide)
    have h5 := hb 5 (by decide)
    have h6 := hb 6 (by decide)
    have h7 := hb 7 (by decide)
    simp only [BitVec.add_zero] at h0
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  rw [hread]
  exact readDword_writeDword_same m OUT_BASE v0

private theorem encode_fixed_list (rs : List Int) :
    encodeExtVal [] [] (ExtType.array (ExtType.fixed 1000) 1 64)
      (ExtVal.arr (rs.map (ExtVal.fixed 1000))) =
      BitVec.ofNat 64 rs.length :: rs.map (BitVec.ofInt 64) := by
  unfold encodeExtVal EXT_TYPE_FUEL encodeExtValAux
  simp only [show (1 == 64) = false by decide, Bool.false_eq_true, ↓reduceIte,
             List.length_map, List.map_map]
  congr 1
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.map_cons, Function.comp_def, List.flatten_cons]
    have h1 : encodeExtValAux [] [] 31 (ExtType.fixed 1000) (ExtVal.fixed 1000 r) = [BitVec.ofInt 64 r] := by
      unfold encodeExtValAux; rw [i64_ofSignedInt_eq_ofInt]
    rw [h1, List.singleton_append]
    exact congrArg (BitVec.ofInt 64 r :: ·) ih

private theorem init_mem_feature_read (rs : List Int) (hmax : rs.length ≤ 64) (i : Nat) (hi : i < rs.length) :
    readDword (initMemWords IN_BASE (BitVec.ofNat 64 rs.length :: rs.map (BitVec.ofInt 64)))
      (IN_BASE + BitVec.ofNat 64 (8 * (i + 1))) = BitVec.ofInt 64 (rs[i]'hi) := by
  have hi' : i + 1 < (BitVec.ofNat 64 rs.length :: rs.map (BitVec.ofInt 64)).length := by simp; omega
  have hbound : 8 * (BitVec.ofNat 64 rs.length :: rs.map (BitVec.ofInt 64)).length ≤ 2 ^ 64 := by
    simp; omega
  have h := readDword_initMemWords IN_BASE (BitVec.ofNat 64 rs.length :: rs.map (BitVec.ofInt 64))
    (i + 1) hi' hbound
  simp only [List.getElem_cons_succ, List.getElem_map] at h
  exact h

/-! ## 6. RV64IM Symbolic Execution of the 26-Word Binary -/

private theorem mlScorer_loop_exec (rs : List Int) (hmax : rs.length ≤ 64)
    (hb : ∀ r ∈ rs, -10000 ≤ r ∧ r ≤ 10000)
    (rem : Nat) :
    ∀ (i : Nat) (acc : Int) (s : MachineState),
      i + rem + 1 = rs.length →
      -600000 * (i : Int) ≤ acc ∧ acc ≤ 600000 * (i : Int) →
      s.code = loadWords CODE_BASE candidateWords →
      s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6) →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (i + 1)) →
      s.getReg .x6 = BitVec.ofInt 64 acc →
      s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * (rs.length + 1)) →
      s.getReg .x16 = OUT_BASE →
      s.getReg .x29 = BitVec.ofInt 64 (weightAt i) →
      s.getReg .x30 = 20#64 →
      (∀ j (hj : j < rs.length), readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * (j + 1))) = BitVec.ofInt 64 (rs[j]'hj)) →
      ∃ s',
        stepN (6 * (rem + 1)) s = some s' ∧
        s'.code = s.code ∧
        s'.mem = s.mem ∧
        s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 12) ∧
        s'.getReg .x1 = HALT_ADDR ∧
        s'.getReg .x6 = BitVec.ofInt 64 (dotRange rs i acc) ∧
        s'.getReg .x16 = OUT_BASE ∧
        s'.cost = s.cost.add { alu := 3 * (rem + 1), mem := rem + 1, branch := rem + 1, mulDiv := rem + 1 } := by
  induction rem with
  | zero =>
    intro i acc s hlen hacc hcode hpc hx1 hx5 hx6 hx11 hx16 hx29 hx30 hmem
    have hi : i < rs.length := by omega
    have hriMem : rs[i]'hi ∈ rs := List.getElem_mem hi
    have hri := hb _ hriMem
    -- 6: LD x7, 0(x5)
    have hc6 : s.code s.pc = some (encode (.LD .x7 .x5 0#12)) := by
      rw [hpc]; exact code_at_idx s hcode 6 (by decide) _ rfl
    have ha6 : s.getReg .x5 + BitVec.signExtend 64 0#12 = IN_BASE + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [hx5]; simp
    have hv6 : isValidAlignedAddr (s.getReg .x5 + BitVec.signExtend 64 0#12) 8 = true := by
      rw [ha6]; exact in_dword_valid (i + 1) (by omega)
    obtain ⟨s1, hs1, ⟨hcd1⟩, ⟨hm1⟩, ⟨hp1⟩, ⟨hco1⟩, hr1, hr1d⟩ :=
      exec_alu_step s .x7 (readDword s.mem (s.getReg .x5 + BitVec.signExtend 64 0#12)) { mem := 1 }
        (step_LD s .x7 .x5 0#12 hc6 hv6)
    have hx7_1 : s1.getReg .x7 = BitVec.ofInt 64 (rs[i]'hi) := by
      rw [(hr1d (by decide)).1, ha6, hmem i hi]
    have hx1_1 : s1.getReg .x1 = HALT_ADDR := by rw [(hr1 .x1 (by decide) (by decide)).1, hx1]
    have hx5_1 : s1.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (i + 1)) := by rw [(hr1 .x5 (by decide) (by decide)).1, hx5]
    have hx6_1 : s1.getReg .x6 = BitVec.ofInt 64 acc := by rw [(hr1 .x6 (by decide) (by decide)).1, hx6]
    have hx11_1 : s1.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * (rs.length + 1)) := by rw [(hr1 .x11 (by decide) (by decide)).1, hx11]
    have hx16_1 : s1.getReg .x16 = OUT_BASE := by rw [(hr1 .x16 (by decide) (by decide)).1, hx16]
    have hx29_1 : s1.getReg .x29 = BitVec.ofInt 64 (weightAt i) := by rw [(hr1 .x29 (by decide) (by decide)).1, hx29]
    have hx30_1 : s1.getReg .x30 = 20#64 := by rw [(hr1 .x30 (by decide) (by decide)).1, hx30]
    have hpc1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by rw [hp1, hpc]; decide
    -- 7: MUL x7, x7, x29
    have hc7 : s1.code s1.pc = some (encode (.MUL .x7 .x7 .x29)) := by
      rw [hpc1]; exact code_at_idx s1 (hcd1.trans hcode) 7 (by decide) _ rfl
    obtain ⟨s2, hs2, ⟨hcd2⟩, ⟨hm2⟩, ⟨hp2⟩, ⟨hco2⟩, hr2, hr2d⟩ :=
      exec_alu_step s1 .x7 (s1.getReg .x7 * s1.getReg .x29) { mulDiv := 1 }
        (step_MUL s1 .x7 .x7 .x29 hc7)
    have hx7_2 : s2.getReg .x7 = BitVec.ofInt 64 ((rs[i]'hi) * weightAt i) := by
      rw [(hr2d (by decide)).1, hx7_1, hx29_1, bv64_ofInt_mul]
    have hx1_2 : s2.getReg .x1 = HALT_ADDR := by rw [(hr2 .x1 (by decide) (by decide)).1, hx1_1]
    have hx5_2 : s2.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (i + 1)) := by rw [(hr2 .x5 (by decide) (by decide)).1, hx5_1]
    have hx6_2 : s2.getReg .x6 = BitVec.ofInt 64 acc := by rw [(hr2 .x6 (by decide) (by decide)).1, hx6_1]
    have hx11_2 : s2.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * (rs.length + 1)) := by rw [(hr2 .x11 (by decide) (by decide)).1, hx11_1]
    have hx16_2 : s2.getReg .x16 = OUT_BASE := by rw [(hr2 .x16 (by decide) (by decide)).1, hx16_1]
    have hx29_2 : s2.getReg .x29 = BitVec.ofInt 64 (weightAt i) := by rw [(hr2 .x29 (by decide) (by decide)).1, hx29_1]
    have hx30_2 : s2.getReg .x30 = 20#64 := by rw [(hr2 .x30 (by decide) (by decide)).1, hx30_1]
    have hpc2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 8) := by rw [hp2, hpc1]; decide
    -- 8: ADD x6, x6, x7
    have hc8 : s2.code s2.pc = some (encode (.ADD .x6 .x6 .x7)) := by
      rw [hpc2]; exact code_at_idx s2 (hcd2.trans (hcd1.trans hcode)) 8 (by decide) _ rfl
    obtain ⟨s3, hs3, ⟨hcd3⟩, ⟨hm3⟩, ⟨hp3⟩, ⟨hco3⟩, hr3, hr3d⟩ :=
      exec_alu_step s2 .x6 (s2.getReg .x6 + s2.getReg .x7) { alu := 1 }
        (step_ADD s2 .x6 .x6 .x7 hc8)
    have hx6_3 : s3.getReg .x6 = BitVec.ofInt 64 (acc + (rs[i]'hi) * weightAt i) := by
      rw [(hr3d (by decide)).1, hx6_2, hx7_2, bv64_ofInt_add]
    have hx1_3 : s3.getReg .x1 = HALT_ADDR := by rw [(hr3 .x1 (by decide) (by decide)).1, hx1_2]
    have hx5_3 : s3.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (i + 1)) := by rw [(hr3 .x5 (by decide) (by decide)).1, hx5_2]
    have hx11_3 : s3.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * (rs.length + 1)) := by rw [(hr3 .x11 (by decide) (by decide)).1, hx11_2]
    have hx16_3 : s3.getReg .x16 = OUT_BASE := by rw [(hr3 .x16 (by decide) (by decide)).1, hx16_2]
    have hx29_3 : s3.getReg .x29 = BitVec.ofInt 64 (weightAt i) := by rw [(hr3 .x29 (by decide) (by decide)).1, hx29_2]
    have hx30_3 : s3.getReg .x30 = 20#64 := by rw [(hr3 .x30 (by decide) (by decide)).1, hx30_2]
    have hpc3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 9) := by rw [hp3, hpc2]; decide
    -- 9: SUB x29, x30, x29
    have hc9 : s3.code s3.pc = some (encode (.SUB .x29 .x30 .x29)) := by
      rw [hpc3]; exact code_at_idx s3 (hcd3.trans (hcd2.trans (hcd1.trans hcode))) 9 (by decide) _ rfl
    obtain ⟨s4, hs4, ⟨hcd4⟩, ⟨hm4⟩, ⟨hp4⟩, ⟨hco4⟩, hr4, _⟩ :=
      exec_alu_step s3 .x29 (s3.getReg .x30 - s3.getReg .x29) { alu := 1 }
        (step_SUB s3 .x29 .x30 .x29 hc9)
    have hx1_4 : s4.getReg .x1 = HALT_ADDR := by rw [(hr4 .x1 (by decide) (by decide)).1, hx1_3]
    have hx5_4 : s4.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (i + 1)) := by rw [(hr4 .x5 (by decide) (by decide)).1, hx5_3]
    have hx6_4 : s4.getReg .x6 = BitVec.ofInt 64 (acc + (rs[i]'hi) * weightAt i) := by rw [(hr4 .x6 (by decide) (by decide)).1, hx6_3]
    have hx11_4 : s4.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * (rs.length + 1)) := by rw [(hr4 .x11 (by decide) (by decide)).1, hx11_3]
    have hx16_4 : s4.getReg .x16 = OUT_BASE := by rw [(hr4 .x16 (by decide) (by decide)).1, hx16_3]
    have hpc4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 10) := by rw [hp4, hpc3]; decide
    -- 10: ADDI x5, x5, 8
    have hc10 : s4.code s4.pc = some (encode (.ADDI .x5 .x5 8#12)) := by
      rw [hpc4]; exact code_at_idx s4 (hcd4.trans (hcd3.trans (hcd2.trans (hcd1.trans hcode)))) 10 (by decide) _ rfl
    obtain ⟨s5, hs5, ⟨hcd5⟩, ⟨hm5⟩, ⟨hp5⟩, ⟨hco5⟩, hr5, hr5d⟩ :=
      exec_alu_step s4 .x5 (s4.getReg .x5 + BitVec.signExtend 64 8#12) { alu := 1 }
        (step_ADDI s4 .x5 .x5 8#12 hc10)
    have hx5_5 : s5.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (rs.length + 1)) := by
      rw [(hr5d (by decide)).1, hx5_4]
      have hse : BitVec.signExtend 64 8#12 = BitVec.ofNat 64 8 := by decide
      rw [hse, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; omega
    have hx1_5 : s5.getReg .x1 = HALT_ADDR := by rw [(hr5 .x1 (by decide) (by decide)).1, hx1_4]
    have hx6_5 : s5.getReg .x6 = BitVec.ofInt 64 (acc + (rs[i]'hi) * weightAt i) := by rw [(hr5 .x6 (by decide) (by decide)).1, hx6_4]
    have hx11_5 : s5.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * (rs.length + 1)) := by rw [(hr5 .x11 (by decide) (by decide)).1, hx11_4]
    have hx16_5 : s5.getReg .x16 = OUT_BASE := by rw [(hr5 .x16 (by decide) (by decide)).1, hx16_4]
    have hpc5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 11) := by rw [hp5, hpc4]; decide
    -- 11: BLTU x5, x11, -20 (NOT taken since x5 == x11!)
    have hc11 : s5.code s5.pc = some (encode (.BLTU .x5 .x11 (BitVec.ofNat 13 8172))) := by
      rw [hpc5]; exact code_at_idx s5 (hcd5.trans (hcd4.trans (hcd3.trans (hcd2.trans (hcd1.trans hcode))))) 11 (by decide) _ rfl
    have hbltu : BitVec.ult (s5.getReg .x5) (s5.getReg .x11) = false := by
      rw [hx5_5, hx11_5]; simp [BitVec.ult]
    have hstep11 : step s5 = some ((s5.setPC (s5.pc + 4#64)).addCost { branch := 1 }) := by
      have h := step_BLTU s5 .x5 .x11 (BitVec.ofNat 13 8172) hc11 (by decide)
        (fun htr => absurd htr (by simp [hbltu]))
      simpa [hbltu] using h
    obtain ⟨s6, hs6, ⟨hcd6⟩, ⟨hm6⟩, ⟨hp6⟩, ⟨hco6⟩, hr6⟩ := exec_branch_step s5 (s5.pc + 4#64) hstep11
    have hdotEq : dotRange rs i acc = acc + (rs[i]'hi) * weightAt i := by
      rw [dotRange_step rs i hi acc]
      have heq : i + 1 = rs.length := by omega
      rw [heq, dotRange_done]
    refine ⟨s6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show 6 * (0 + 1) = 6 by rfl]
      rw [stepN_cons 5 s s1 hs1, stepN_cons 4 s1 s2 hs2, stepN_cons 3 s2 s3 hs3,
          stepN_cons 2 s3 s4 hs4, stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6, stepN_zero]
    · rw [hcd6, hcd5, hcd4, hcd3, hcd2, hcd1]
    · rw [hm6, hm5, hm4, hm3, hm2, hm1]
    · rw [hp6, hpc5]; decide
    · rw [(hr6 .x1).1, hx1_5]
    · rw [(hr6 .x6).1, hx6_5, hdotEq]
    · rw [(hr6 .x16).1, hx16_5]
    · rw [hco6, hco5, hco4, hco3, hco2, hco1]
      simp [CostVec.add, Nat.add_comm, Nat.add_left_comm]
  | succ rem' ih =>
    intro i acc s hlen hacc hcode hpc hx1 hx5 hx6 hx11 hx16 hx29 hx30 hmem
    have hi : i < rs.length := by omega
    have hriMem : rs[i]'hi ∈ rs := List.getElem_mem hi
    have hri := hb _ hriMem
    -- 6: LD x7, 0(x5)
    have hc6 : s.code s.pc = some (encode (.LD .x7 .x5 0#12)) := by
      rw [hpc]; exact code_at_idx s hcode 6 (by decide) _ rfl
    have ha6 : s.getReg .x5 + BitVec.signExtend 64 0#12 = IN_BASE + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [hx5]; simp
    have hv6 : isValidAlignedAddr (s.getReg .x5 + BitVec.signExtend 64 0#12) 8 = true := by
      rw [ha6]; exact in_dword_valid (i + 1) (by omega)
    obtain ⟨s1, hs1, ⟨hcd1⟩, ⟨hm1⟩, ⟨hp1⟩, ⟨hco1⟩, hr1, hr1d⟩ :=
      exec_alu_step s .x7 (readDword s.mem (s.getReg .x5 + BitVec.signExtend 64 0#12)) { mem := 1 }
        (step_LD s .x7 .x5 0#12 hc6 hv6)
    have hx7_1 : s1.getReg .x7 = BitVec.ofInt 64 (rs[i]'hi) := by
      rw [(hr1d (by decide)).1, ha6, hmem i hi]
    have hx1_1 : s1.getReg .x1 = HALT_ADDR := by rw [(hr1 .x1 (by decide) (by decide)).1, hx1]
    have hx5_1 : s1.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (i + 1)) := by rw [(hr1 .x5 (by decide) (by decide)).1, hx5]
    have hx6_1 : s1.getReg .x6 = BitVec.ofInt 64 acc := by rw [(hr1 .x6 (by decide) (by decide)).1, hx6]
    have hx11_1 : s1.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * (rs.length + 1)) := by rw [(hr1 .x11 (by decide) (by decide)).1, hx11]
    have hx16_1 : s1.getReg .x16 = OUT_BASE := by rw [(hr1 .x16 (by decide) (by decide)).1, hx16]
    have hx29_1 : s1.getReg .x29 = BitVec.ofInt 64 (weightAt i) := by rw [(hr1 .x29 (by decide) (by decide)).1, hx29]
    have hx30_1 : s1.getReg .x30 = 20#64 := by rw [(hr1 .x30 (by decide) (by decide)).1, hx30]
    have hpc1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by rw [hp1, hpc]; decide
    -- 7: MUL x7, x7, x29
    have hc7 : s1.code s1.pc = some (encode (.MUL .x7 .x7 .x29)) := by
      rw [hpc1]; exact code_at_idx s1 (hcd1.trans hcode) 7 (by decide) _ rfl
    obtain ⟨s2, hs2, ⟨hcd2⟩, ⟨hm2⟩, ⟨hp2⟩, ⟨hco2⟩, hr2, hr2d⟩ :=
      exec_alu_step s1 .x7 (s1.getReg .x7 * s1.getReg .x29) { mulDiv := 1 }
        (step_MUL s1 .x7 .x7 .x29 hc7)
    have hx7_2 : s2.getReg .x7 = BitVec.ofInt 64 ((rs[i]'hi) * weightAt i) := by
      rw [(hr2d (by decide)).1, hx7_1, hx29_1, bv64_ofInt_mul]
    have hx1_2 : s2.getReg .x1 = HALT_ADDR := by rw [(hr2 .x1 (by decide) (by decide)).1, hx1_1]
    have hx5_2 : s2.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (i + 1)) := by rw [(hr2 .x5 (by decide) (by decide)).1, hx5_1]
    have hx6_2 : s2.getReg .x6 = BitVec.ofInt 64 acc := by rw [(hr2 .x6 (by decide) (by decide)).1, hx6_1]
    have hx11_2 : s2.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * (rs.length + 1)) := by rw [(hr2 .x11 (by decide) (by decide)).1, hx11_1]
    have hx16_2 : s2.getReg .x16 = OUT_BASE := by rw [(hr2 .x16 (by decide) (by decide)).1, hx16_1]
    have hx29_2 : s2.getReg .x29 = BitVec.ofInt 64 (weightAt i) := by rw [(hr2 .x29 (by decide) (by decide)).1, hx29_1]
    have hx30_2 : s2.getReg .x30 = 20#64 := by rw [(hr2 .x30 (by decide) (by decide)).1, hx30_1]
    have hpc2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 8) := by rw [hp2, hpc1]; decide
    -- 8: ADD x6, x6, x7
    have hc8 : s2.code s2.pc = some (encode (.ADD .x6 .x6 .x7)) := by
      rw [hpc2]; exact code_at_idx s2 (hcd2.trans (hcd1.trans hcode)) 8 (by decide) _ rfl
    obtain ⟨s3, hs3, ⟨hcd3⟩, ⟨hm3⟩, ⟨hp3⟩, ⟨hco3⟩, hr3, hr3d⟩ :=
      exec_alu_step s2 .x6 (s2.getReg .x6 + s2.getReg .x7) { alu := 1 }
        (step_ADD s2 .x6 .x6 .x7 hc8)
    have hx6_3 : s3.getReg .x6 = BitVec.ofInt 64 (acc + (rs[i]'hi) * weightAt i) := by
      rw [(hr3d (by decide)).1, hx6_2, hx7_2, bv64_ofInt_add]
    have hx1_3 : s3.getReg .x1 = HALT_ADDR := by rw [(hr3 .x1 (by decide) (by decide)).1, hx1_2]
    have hx5_3 : s3.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (i + 1)) := by rw [(hr3 .x5 (by decide) (by decide)).1, hx5_2]
    have hx11_3 : s3.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * (rs.length + 1)) := by rw [(hr3 .x11 (by decide) (by decide)).1, hx11_2]
    have hx16_3 : s3.getReg .x16 = OUT_BASE := by rw [(hr3 .x16 (by decide) (by decide)).1, hx16_2]
    have hx29_3 : s3.getReg .x29 = BitVec.ofInt 64 (weightAt i) := by rw [(hr3 .x29 (by decide) (by decide)).1, hx29_2]
    have hx30_3 : s3.getReg .x30 = 20#64 := by rw [(hr3 .x30 (by decide) (by decide)).1, hx30_2]
    have hpc3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 9) := by rw [hp3, hpc2]; decide
    -- 9: SUB x29, x30, x29
    have hc9 : s3.code s3.pc = some (encode (.SUB .x29 .x30 .x29)) := by
      rw [hpc3]; exact code_at_idx s3 (hcd3.trans (hcd2.trans (hcd1.trans hcode))) 9 (by decide) _ rfl
    obtain ⟨s4, hs4, ⟨hcd4⟩, ⟨hm4⟩, ⟨hp4⟩, ⟨hco4⟩, hr4, hr4d⟩ :=
      exec_alu_step s3 .x29 (s3.getReg .x30 - s3.getReg .x29) { alu := 1 }
        (step_SUB s3 .x29 .x30 .x29 hc9)
    have hx29_4 : s4.getReg .x29 = BitVec.ofInt 64 (weightAt (i + 1)) := by
      rw [(hr4d (by decide)).1, hx30_3, hx29_3]
      have h20 : (20#64 : Word) = BitVec.ofInt 64 20 := rfl
      rw [h20, bv64_ofInt_sub, weightAt_succ]
    have hx1_4 : s4.getReg .x1 = HALT_ADDR := by rw [(hr4 .x1 (by decide) (by decide)).1, hx1_3]
    have hx5_4 : s4.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (i + 1)) := by rw [(hr4 .x5 (by decide) (by decide)).1, hx5_3]
    have hx6_4 : s4.getReg .x6 = BitVec.ofInt 64 (acc + (rs[i]'hi) * weightAt i) := by rw [(hr4 .x6 (by decide) (by decide)).1, hx6_3]
    have hx11_4 : s4.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * (rs.length + 1)) := by rw [(hr4 .x11 (by decide) (by decide)).1, hx11_3]
    have hx16_4 : s4.getReg .x16 = OUT_BASE := by rw [(hr4 .x16 (by decide) (by decide)).1, hx16_3]
    have hx30_4 : s4.getReg .x30 = 20#64 := by rw [(hr4 .x30 (by decide) (by decide)).1, hx30_3]
    have hpc4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 10) := by rw [hp4, hpc3]; decide
    -- 10: ADDI x5, x5, 8
    have hc10 : s4.code s4.pc = some (encode (.ADDI .x5 .x5 8#12)) := by
      rw [hpc4]; exact code_at_idx s4 (hcd4.trans (hcd3.trans (hcd2.trans (hcd1.trans hcode)))) 10 (by decide) _ rfl
    obtain ⟨s5, hs5, ⟨hcd5⟩, ⟨hm5⟩, ⟨hp5⟩, ⟨hco5⟩, hr5, hr5d⟩ :=
      exec_alu_step s4 .x5 (s4.getReg .x5 + BitVec.signExtend 64 8#12) { alu := 1 }
        (step_ADDI s4 .x5 .x5 8#12 hc10)
    have hx5_5 : s5.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (i + 1 + 1)) := by
      rw [(hr5d (by decide)).1, hx5_4]
      have hse : BitVec.signExtend 64 8#12 = BitVec.ofNat 64 8 := by decide
      rw [hse, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i + 1) + 8 = 8 * (i + 1 + 1) by omega]
    have hx1_5 : s5.getReg .x1 = HALT_ADDR := by rw [(hr5 .x1 (by decide) (by decide)).1, hx1_4]
    have hx6_5 : s5.getReg .x6 = BitVec.ofInt 64 (acc + (rs[i]'hi) * weightAt i) := by rw [(hr5 .x6 (by decide) (by decide)).1, hx6_4]
    have hx11_5 : s5.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * (rs.length + 1)) := by rw [(hr5 .x11 (by decide) (by decide)).1, hx11_4]
    have hx16_5 : s5.getReg .x16 = OUT_BASE := by rw [(hr5 .x16 (by decide) (by decide)).1, hx16_4]
    have hx29_5 : s5.getReg .x29 = BitVec.ofInt 64 (weightAt (i + 1)) := by rw [(hr5 .x29 (by decide) (by decide)).1, hx29_4]
    have hx30_5 : s5.getReg .x30 = 20#64 := by rw [(hr5 .x30 (by decide) (by decide)).1, hx30_4]
    have hpc5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 11) := by rw [hp5, hpc4]; decide
    -- 11: BLTU x5, x11, -20 (TAKEN since i + 1 < rs.length!)
    have hc11 : s5.code s5.pc = some (encode (.BLTU .x5 .x11 (BitVec.ofNat 13 8172))) := by
      rw [hpc5]; exact code_at_idx s5 (hcd5.trans (hcd4.trans (hcd3.trans (hcd2.trans (hcd1.trans hcode))))) 11 (by decide) _ rfl
    have hbltu : BitVec.ult (s5.getReg .x5) (s5.getReg .x11) = true := by
      rw [hx5_5, hx11_5]
      unfold BitVec.ult
      have hIN : IN_BASE.toNat = 0x40000000 := by decide
      have hlt1 : 8 * (i + 1 + 1) < 2 ^ 64 := by omega
      have hlt2 : 8 * (rs.length + 1) < 2 ^ 64 := by omega
      have hlt3 : 0x40000000 + 8 * (i + 1 + 1) < 2 ^ 64 := by omega
      have hlt4 : 0x40000000 + 8 * (rs.length + 1) < 2 ^ 64 := by omega
      simp only [BitVec.toNat_add, hIN, BitVec.toNat_ofNat, decide_eq_true_eq]
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt3, Nat.mod_eq_of_lt hlt4]
      omega
    have htarg : s5.pc + BitVec.signExtend 64 (BitVec.ofNat 13 8172) = CODE_BASE + BitVec.ofNat 64 (4 * 6) := by
      rw [hpc5]; decide
    have hstep11 : step s5 = some ((s5.setPC (CODE_BASE + BitVec.ofNat 64 (4 * 6))).addCost { branch := 1 }) := by
      have h := step_BLTU s5 .x5 .x11 (BitVec.ofNat 13 8172) hc11 (by decide)
        (fun _ => by rw [htarg]; decide)
      rw [hbltu, htarg] at h
      exact h
    obtain ⟨s6, hs6, ⟨hcd6⟩, ⟨hm6⟩, ⟨hp6⟩, ⟨hco6⟩, hr6⟩ :=
      exec_branch_step s5 (CODE_BASE + BitVec.ofNat 64 (4 * 6)) hstep11
    have hacc' : -600000 * ((i + 1 : Nat) : Int) ≤ acc + (rs[i]'hi) * weightAt i ∧
        acc + (rs[i]'hi) * weightAt i ≤ 600000 * ((i + 1 : Nat) : Int) := by
      have hterm : -600000 ≤ (rs[i]'hi) * weightAt i ∧ (rs[i]'hi) * weightAt i ≤ 600000 := by
        unfold weightAt; split <;> omega
      omega
    have hmEq : s6.mem = s.mem := by rw [hm6, hm5, hm4, hm3, hm2, hm1]
    have hcdEq : s6.code = s.code := by rw [hcd6, hcd5, hcd4, hcd3, hcd2, hcd1]
    obtain ⟨sFin, hrunRec, hcdFin, hmFin, hpFin, hx1Fin, hx6Fin, hx16Fin, hcoFin⟩ :=
      ih (i + 1) (acc + (rs[i]'hi) * weightAt i) s6 (by omega) hacc'
        (hcdEq.trans hcode) hp6
        (by rw [(hr6 .x1).1, hx1_5])
        (by rw [(hr6 .x5).1, hx5_5])
        (by rw [(hr6 .x6).1, hx6_5])
        (by rw [(hr6 .x11).1, hx11_5])
        (by rw [(hr6 .x16).1, hx16_5])
        (by rw [(hr6 .x29).1, hx29_5])
        (by rw [(hr6 .x30).1, hx30_5])
        (by intro j hj; rw [hmEq]; exact hmem j hj)
    refine ⟨sFin, ?_, hcdFin.trans hcdEq, hmFin.trans hmEq, hpFin, hx1Fin, ?_, hx16Fin, ?_⟩
    · rw [show 6 * (rem' + 1 + 1) = 6 + 6 * (rem' + 1) by omega]
      rw [stepN_add 6 (6 * (rem' + 1)) s]
      have h6 : stepN 6 s = some s6 := by
        rw [stepN_cons 5 s s1 hs1, stepN_cons 4 s1 s2 hs2, stepN_cons 3 s2 s3 hs3,
            stepN_cons 2 s3 s4 hs4, stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6, stepN_zero]
      rw [h6]; exact hrunRec
    · rw [dotRange_step rs i hi acc]; exact hx6Fin
    · rw [hcoFin, hco6, hco5, hco4, hco3, hco2, hco1]
      simp only [CostVec.add]
      congr 1 <;> omega

private theorem mlScorer_epilogue_exec (rs : List Int) (hmax : rs.length ≤ 64)
    (hb : ∀ r ∈ rs, -10000 ≤ r ∧ r ≤ 10000) (s : MachineState)
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 12))
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx6 : s.getReg .x6 = BitVec.ofInt 64 (dotRange rs 0 0))
    (hx16 : s.getReg .x16 = OUT_BASE) :
    ∃ k s',
      stepN k s = some s' ∧
      s'.pc = HALT_ADDR ∧
      (s'.cost).le (s.cost.add { alu := 8, mem := 2, branch := 3, mulDiv := 1 }) ∧
      decodeExtPureOut targetPure s' = some [ExtVal.fixed 1000 (scoreOf rs), ExtVal.u64 (decisionOf rs)] := by
  have hdotB : -38400000 ≤ dotRange rs 0 0 ∧ dotRange rs 0 0 ≤ 38400000 := by
    have h := dotSuffix_abs_bound rs 0 0 hb
    unfold dotRange; simp only [List.drop_zero]
    omega
  -- 12: ADDI x7, x0, 1000
  have hc12 : s.code s.pc = some (encode (.ADDI .x7 .x0 1000#12)) := by
    rw [hpc]; exact code_at_idx s hcode 12 (by decide) _ rfl
  obtain ⟨s1, hs1, ⟨hcd1⟩, ⟨hm1⟩, ⟨hp1⟩, ⟨hco1⟩, hr1, hr1d⟩ :=
    exec_alu_step s .x7 (s.getReg .x0 + BitVec.signExtend 64 1000#12) { alu := 1 }
      (step_ADDI s .x7 .x0 1000#12 hc12)
  have hx7_1 : s1.getReg .x7 = 1000#64 := by
    rw [(hr1d (by decide)).1]
    have hx0 : s.getReg .x0 = 0#64 := rfl
    rw [hx0]; decide
  have hx1_1 : s1.getReg .x1 = HALT_ADDR := by rw [(hr1 .x1 (by decide) (by decide)).1, hx1]
  have hx6_1 : s1.getReg .x6 = BitVec.ofInt 64 (dotRange rs 0 0) := by rw [(hr1 .x6 (by decide) (by decide)).1, hx6]
  have hx16_1 : s1.getReg .x16 = OUT_BASE := by rw [(hr1 .x16 (by decide) (by decide)).1, hx16]
  have hpc1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 13) := by rw [hp1, hpc]; decide
  -- 13: DIV x6, x6, x7
  have hc13 : s1.code s1.pc = some (encode (.DIV .x6 .x6 .x7)) := by
    rw [hpc1]; exact code_at_idx s1 (hcd1.trans hcode) 13 (by decide) _ rfl
  obtain ⟨s2, hs2, ⟨hcd2⟩, ⟨hm2⟩, ⟨hp2⟩, ⟨hco2⟩, hr2, hr2d⟩ :=
    exec_alu_step s1 .x6 (rvDiv64 (s1.getReg .x6) (s1.getReg .x7)) { mulDiv := 1 }
      (step_DIV s1 .x6 .x6 .x7 hc13)
  have hx6_2 : s2.getReg .x6 = BitVec.ofInt 64 (Int.tdiv (dotRange rs 0 0) 1000) := by
    rw [(hr2d (by decide)).1, hx6_1, hx7_1]
    exact rvDiv64_1000 (dotRange rs 0 0) (by omega) (by omega)
  have hx1_2 : s2.getReg .x1 = HALT_ADDR := by rw [(hr2 .x1 (by decide) (by decide)).1, hx1_1]
  have hx7_2 : s2.getReg .x7 = 1000#64 := by rw [(hr2 .x7 (by decide) (by decide)).1, hx7_1]
  have hx16_2 : s2.getReg .x16 = OUT_BASE := by rw [(hr2 .x16 (by decide) (by decide)).1, hx16_1]
  have hpc2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 14) := by rw [hp2, hpc1]; decide
  -- 14: ADDI x6, x6, 500
  have hc14 : s2.code s2.pc = some (encode (.ADDI .x6 .x6 500#12)) := by
    rw [hpc2]; exact code_at_idx s2 (hcd2.trans (hcd1.trans hcode)) 14 (by decide) _ rfl
  obtain ⟨s3, hs3, ⟨hcd3⟩, ⟨hm3⟩, ⟨hp3⟩, ⟨hco3⟩, hr3, hr3d⟩ :=
    exec_alu_step s2 .x6 (s2.getReg .x6 + BitVec.signExtend 64 500#12) { alu := 1 }
      (step_ADDI s2 .x6 .x6 500#12 hc14)
  let raw : Int := 500 + Int.tdiv (dotRange rs 0 0) 1000
  have hrawB : -50000 ≤ raw ∧ raw ≤ 50000 := by
    have hr := tdiv_1000_rem_bound (dotRange rs 0 0)
    dsimp only [raw]; omega
  have hx6_3 : s3.getReg .x6 = BitVec.ofInt 64 raw := by
    rw [(hr3d (by decide)).1, hx6_2]
    have h500 : BitVec.signExtend 64 500#12 = BitVec.ofInt 64 500 := by decide
    rw [h500, bv64_ofInt_add]
    congr 1; dsimp only [raw]; omega
  have hx1_3 : s3.getReg .x1 = HALT_ADDR := by rw [(hr3 .x1 (by decide) (by decide)).1, hx1_2]
  have hx7_3 : s3.getReg .x7 = 1000#64 := by rw [(hr3 .x7 (by decide) (by decide)).1, hx7_2]
  have hx16_3 : s3.getReg .x16 = OUT_BASE := by rw [(hr3 .x16 (by decide) (by decide)).1, hx16_2]
  have hpc3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 15) := by rw [hp3, hpc2]; decide
  have hcd3' : s3.code = loadWords CODE_BASE candidateWords := hcd3.trans (hcd2.trans (hcd1.trans hcode))
  -- Clamp block 15..18: transitions from idx 15 to idx 19 with x6 = BitVec.ofInt 64 (clampScore raw)
  have hclamp : ∃ kc sC,
      stepN kc s3 = some sC ∧
      sC.code = loadWords CODE_BASE candidateWords ∧
      sC.pc = CODE_BASE + BitVec.ofNat 64 (4 * 19) ∧
      sC.getReg .x1 = HALT_ADDR ∧
      sC.getReg .x6 = BitVec.ofInt 64 (clampScore raw) ∧
      sC.getReg .x16 = OUT_BASE ∧
      (sC.cost).le (s3.cost.add { alu := 2, mem := 0, branch := 2, mulDiv := 0 }) := by
    -- 15: BGE x6, x0, 8
    have hc15 : s3.code s3.pc = some (encode (.BGE .x6 .x0 8#13)) := by
      rw [hpc3]; exact code_at_idx s3 hcd3' 15 (by decide) _ rfl
    have hx0_3 : s3.getReg .x0 = 0#64 := rfl
    have hslt0 : BitVec.slt (s3.getReg .x6) 0#64 = decide (raw < 0) := by
      rw [hx6_3]
      have h0 : (0#64 : Word) = BitVec.ofInt 64 0 := rfl
      rw [h0]; exact bv64_slt_ofInt raw 0 (by omega) (by omega) (by decide) (by decide)
    -- Step from idx 15 to idx 17 with x6 = BitVec.ofInt 64 (if raw < 0 then 0 else raw)
    have hmid : ∃ k1 sM,
        stepN k1 s3 = some sM ∧
        sM.code = loadWords CODE_BASE candidateWords ∧
        sM.pc = CODE_BASE + BitVec.ofNat 64 (4 * 17) ∧
        sM.getReg .x1 = HALT_ADDR ∧
        sM.getReg .x6 = BitVec.ofInt 64 (if raw < 0 then 0 else raw) ∧
        sM.getReg .x7 = 1000#64 ∧
        sM.getReg .x16 = OUT_BASE ∧
        (sM.cost).le (s3.cost.add { alu := 1, mem := 0, branch := 1, mulDiv := 0 }) := by
      by_cases hneg : raw < 0
      · have hsltT : BitVec.slt (s3.getReg .x6) 0#64 = true := by rw [hslt0]; simp [hneg]
        have hstep15 : step s3 = some ((s3.setPC (s3.pc + 4#64)).addCost { branch := 1 }) := by
          have h := step_BGE s3 .x6 .x0 8#13 hc15 (by decide)
            (fun hnt => by rw [hx0_3, hsltT] at hnt; exact Bool.noConfusion hnt)
          rw [hx0_3, hsltT] at h
          exact h
        obtain ⟨sA, hsA, ⟨hcdA⟩, _, ⟨hpA⟩, ⟨hcoA⟩, hrA⟩ := exec_branch_step s3 (s3.pc + 4#64) hstep15
        have hpcA : sA.pc = CODE_BASE + BitVec.ofNat 64 (4 * 16) := by rw [hpA, hpc3]; decide
        have hc16 : sA.code sA.pc = some (encode (.ADDI .x6 .x0 0#12)) := by
          rw [hpcA]; exact code_at_idx sA (hcdA.trans hcd3') 16 (by decide) _ rfl
        obtain ⟨sB, hsB, ⟨hcdB⟩, _, ⟨hpB⟩, ⟨hcoB⟩, hrB, hrBd⟩ :=
          exec_alu_step sA .x6 (sA.getReg .x0 + BitVec.signExtend 64 0#12) { alu := 1 }
            (step_ADDI sA .x6 .x0 0#12 hc16)
        refine ⟨2, sB, by rw [stepN_cons 1 s3 sA hsA, stepN_cons 0 sA sB hsB, stepN_zero],
          hcdB.trans (hcdA.trans hcd3'), by rw [hpB, hpcA]; decide,
          by rw [(hrB .x1 (by decide) (by decide)).1, (hrA .x1).1, hx1_3],
          by rw [(hrBd (by decide)).1]; simp [hneg, MachineState.getReg],
          by rw [(hrB .x7 (by decide) (by decide)).1, (hrA .x7).1, hx7_3],
          by rw [(hrB .x16 (by decide) (by decide)).1, (hrA .x16).1, hx16_3], ?_⟩
        rw [hcoB, hcoA]; simp [CostVec.le, CostVec.add]
      · have hsltF : BitVec.slt (s3.getReg .x6) 0#64 = false := by rw [hslt0]; simp [hneg]
        have ht15 : s3.pc + BitVec.signExtend 64 8#13 = CODE_BASE + BitVec.ofNat 64 (4 * 17) := by rw [hpc3]; decide
        have hstep15 : step s3 = some ((s3.setPC (CODE_BASE + BitVec.ofNat 64 (4 * 17))).addCost { branch := 1 }) := by
          have h := step_BGE s3 .x6 .x0 8#13 hc15 (by decide) (fun _ => by rw [ht15]; decide)
          rw [hx0_3, hsltF, ht15] at h
          exact h
        obtain ⟨sA, hsA, ⟨hcdA⟩, _, ⟨hpA⟩, ⟨hcoA⟩, hrA⟩ := exec_branch_step s3 _ hstep15
        refine ⟨1, sA, by rw [stepN_cons 0 s3 sA hsA, stepN_zero],
          hcdA.trans hcd3', hpA,
          by rw [(hrA .x1).1, hx1_3],
          by rw [(hrA .x6).1, hx6_3]; simp [hneg],
          by rw [(hrA .x7).1, hx7_3],
          by rw [(hrA .x16).1, hx16_3], ?_⟩
        rw [hcoA]; simp [CostVec.le, CostVec.add]
    obtain ⟨k1, sM, hrun1, hcdM, hpcM, hx1M, hx6M, hx7M, hx16M, hcoM⟩ := hmid
    let mval : Int := if raw < 0 then 0 else raw
    have hmvalB : 0 ≤ mval ∧ mval ≤ 50000 := by dsimp only [mval]; split <;> omega
    have hclampEq : clampScore raw = if 1000 < mval then 1000 else mval := by
      unfold clampScore; dsimp only [mval]; split <;> split <;> omega
    -- 17: BGE x7, x6, 8 (branches to 19 if 1000 >=s mval, i.e., ¬(1000 < mval))
    have hc17 : sM.code sM.pc = some (encode (.BGE .x7 .x6 8#13)) := by
      rw [hpcM]; exact code_at_idx sM hcdM 17 (by decide) _ rfl
    have hslt1000 : BitVec.slt (sM.getReg .x7) (sM.getReg .x6) = decide (1000 < mval) := by
      rw [hx7M, hx6M]
      have h1000 : (1000#64 : Word) = BitVec.ofInt 64 1000 := rfl
      rw [h1000]; exact bv64_slt_ofInt 1000 mval (by decide) (by decide) (by omega) (by omega)
    by_cases hhi : 1000 < mval
    · have hsltT : BitVec.slt (sM.getReg .x7) (sM.getReg .x6) = true := by rw [hslt1000]; simp [hhi]
      have hstep17 : step sM = some ((sM.setPC (sM.pc + 4#64)).addCost { branch := 1 }) := by
        have h := step_BGE sM .x7 .x6 8#13 hc17 (by decide) (fun hnt => absurd hnt (by simp [hsltT]))
        simpa [hsltT] using h
      obtain ⟨sA, hsA, ⟨hcdA⟩, _, ⟨hpA⟩, ⟨hcoA⟩, hrA⟩ := exec_branch_step sM (sM.pc + 4#64) hstep17
      have hpcA : sA.pc = CODE_BASE + BitVec.ofNat 64 (4 * 18) := by rw [hpA, hpcM]; decide
      have hc18 : sA.code sA.pc = some (encode (.ADDI .x6 .x7 0#12)) := by
        rw [hpcA]; exact code_at_idx sA (hcdA.trans hcdM) 18 (by decide) _ rfl
      obtain ⟨sB, hsB, ⟨hcdB⟩, _, ⟨hpB⟩, ⟨hcoB⟩, hrB, hrBd⟩ :=
        exec_alu_step sA .x6 (sA.getReg .x7 + BitVec.signExtend 64 0#12) { alu := 1 }
          (step_ADDI sA .x6 .x7 0#12 hc18)
      refine ⟨k1 + 2, sB, ?_, hcdB.trans (hcdA.trans hcdM), by rw [hpB, hpcA]; decide,
        by rw [(hrB .x1 (by decide) (by decide)).1, (hrA .x1).1, hx1M],
        by rw [(hrBd (by decide)).1, (hrA .x7).1, hx7M, hclampEq]; simp [hhi],
        by rw [(hrB .x16 (by decide) (by decide)).1, (hrA .x16).1, hx16M], ?_⟩
      · rw [stepN_add k1 2 s3, hrun1]; dsimp only [Option.bind]
        rw [stepN_cons 1 sM sA hsA, stepN_cons 0 sA sB hsB, stepN_zero]
      · simp only [CostVec.le, CostVec.add] at hcoM ⊢
        rw [hcoB, hcoA]; simp only [CostVec.add]; omega
    · have hsltF : BitVec.slt (sM.getReg .x7) (sM.getReg .x6) = false := by rw [hslt1000]; simp [hhi]
      have ht17 : sM.pc + BitVec.signExtend 64 8#13 = CODE_BASE + BitVec.ofNat 64 (4 * 19) := by rw [hpcM]; decide
      have hstep17 : step sM = some ((sM.setPC (CODE_BASE + BitVec.ofNat 64 (4 * 19))).addCost { branch := 1 }) := by
        have h := step_BGE sM .x7 .x6 8#13 hc17 (by decide) (fun _ => by rw [ht17]; decide)
        rw [hsltF, ht17] at h
        exact h
      obtain ⟨sA, hsA, ⟨hcdA⟩, _, ⟨hpA⟩, ⟨hcoA⟩, hrA⟩ := exec_branch_step sM _ hstep17
      refine ⟨k1 + 1, sA, ?_, hcdA.trans hcdM, hpA,
        by rw [(hrA .x1).1, hx1M],
        by rw [(hrA .x6).1, hx6M, hclampEq]; simp only [hhi, ↓reduceIte]; rfl,
        by rw [(hrA .x16).1, hx16M], ?_⟩
      · rw [stepN_add k1 1 s3, hrun1]; dsimp only [Option.bind]
        rw [stepN_cons 0 sM sA hsA, stepN_zero]
      · simp only [CostVec.le, CostVec.add] at hcoM ⊢
        rw [hcoA]; simp only [CostVec.add]; omega
  obtain ⟨kc, sC, hrunC, hcdC, hpcC, hx1C, hx6C, hx16C, hcoC⟩ := hclamp
  have hscEq : clampScore raw = scoreOf rs := rfl
  rw [hscEq] at hx6C
  have hscB := scoreOf_range rs
  -- 19: ADDI x28, x0, 500
  have hc19 : sC.code sC.pc = some (encode (.ADDI .x28 .x0 500#12)) := by
    rw [hpcC]; exact code_at_idx sC hcdC 19 (by decide) _ rfl
  obtain ⟨s4, hs4, ⟨hcd4⟩, _, ⟨hp4⟩, ⟨hco4⟩, hr4, hr4d⟩ :=
    exec_alu_step sC .x28 (sC.getReg .x0 + BitVec.signExtend 64 500#12) { alu := 1 }
      (step_ADDI sC .x28 .x0 500#12 hc19)
  have hx28_4 : s4.getReg .x28 = BitVec.ofInt 64 500 := by
    rw [(hr4d (by decide)).1]
    have hx0 : sC.getReg .x0 = 0#64 := rfl
    rw [hx0]; decide
  have hx1_4 : s4.getReg .x1 = HALT_ADDR := by rw [(hr4 .x1 (by decide) (by decide)).1, hx1C]
  have hx6_4 : s4.getReg .x6 = BitVec.ofInt 64 (scoreOf rs) := by rw [(hr4 .x6 (by decide) (by decide)).1, hx6C]
  have hx16_4 : s4.getReg .x16 = OUT_BASE := by rw [(hr4 .x16 (by decide) (by decide)).1, hx16C]
  have hpc4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 20) := by rw [hp4, hpcC]; decide
  -- 20: SLT x11, x6, x28
  have hc20 : s4.code s4.pc = some (encode (.SLT .x11 .x6 .x28)) := by
    rw [hpc4]; exact code_at_idx s4 (hcd4.trans hcdC) 20 (by decide) _ rfl
  obtain ⟨s5, hs5, ⟨hcd5⟩, _, ⟨hp5⟩, ⟨hco5⟩, hr5, hr5d⟩ :=
    exec_alu_step s4 .x11 (if BitVec.slt (s4.getReg .x6) (s4.getReg .x28) then 1#64 else 0#64) { alu := 1 }
      (step_SLT s4 .x11 .x6 .x28 hc20)
  have hx11_5 : s5.getReg .x11 = if scoreOf rs < 500 then 1#64 else 0#64 := by
    rw [(hr5d (by decide)).1, hx6_4, hx28_4,
        bv64_slt_ofInt (scoreOf rs) 500 (by omega) (by omega) (by decide) (by decide)]
    by_cases h : scoreOf rs < 500 <;> simp [h]
  have hx1_5 : s5.getReg .x1 = HALT_ADDR := by rw [(hr5 .x1 (by decide) (by decide)).1, hx1_4]
  have hx6_5 : s5.getReg .x6 = BitVec.ofInt 64 (scoreOf rs) := by rw [(hr5 .x6 (by decide) (by decide)).1, hx6_4]
  have hx16_5 : s5.getReg .x16 = OUT_BASE := by rw [(hr5 .x16 (by decide) (by decide)).1, hx16_4]
  have hpc5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 21) := by rw [hp5, hpc4]; decide
  -- 21: XORI x11, x11, 1
  have hc21 : s5.code s5.pc = some (encode (.XORI .x11 .x11 1#12)) := by
    rw [hpc5]; exact code_at_idx s5 (hcd5.trans (hcd4.trans hcdC)) 21 (by decide) _ rfl
  obtain ⟨s6, hs6, ⟨hcd6⟩, _, ⟨hp6⟩, ⟨hco6⟩, hr6, hr6d⟩ :=
    exec_alu_step s5 .x11 (s5.getReg .x11 ^^^ BitVec.signExtend 64 1#12) { alu := 1 }
      (step_XORI s5 .x11 .x11 1#12 hc21)
  have hx11_6 : s6.getReg .x11 = decisionOf rs := by
    rw [(hr6d (by decide)).1, hx11_5]
    unfold decisionOf
    by_cases h : 500 ≤ scoreOf rs
    · have hnot : ¬(scoreOf rs < 500) := by omega
      simp [h, hnot]
    · have hlt : scoreOf rs < 500 := by omega
      simp [h, hlt]
  have hx1_6 : s6.getReg .x1 = HALT_ADDR := by rw [(hr6 .x1 (by decide) (by decide)).1, hx1_5]
  have hx6_6 : s6.getReg .x6 = BitVec.ofInt 64 (scoreOf rs) := by rw [(hr6 .x6 (by decide) (by decide)).1, hx6_5]
  have hx16_6 : s6.getReg .x16 = OUT_BASE := by rw [(hr6 .x16 (by decide) (by decide)).1, hx16_5]
  have hpc6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 22) := by rw [hp6, hpc5]; decide
  -- 22: SD x16, x6, 0
  have hc22 : s6.code s6.pc = some (encode (.SD .x16 .x6 0#12)) := by
    rw [hpc6]; exact code_at_idx s6 (hcd6.trans (hcd5.trans (hcd4.trans hcdC))) 22 (by decide) _ rfl
  have ha22 : s6.getReg .x16 + BitVec.signExtend 64 0#12 = OUT_BASE := by rw [hx16_6]; decide
  have hv22 : isValidAlignedAddr (s6.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
    rw [ha22]; exact out_dword_valid 0 (by omega)
  obtain ⟨s7, hs7, ⟨hcd7⟩, ⟨hm7⟩, ⟨hp7⟩, ⟨hco7⟩, hr7⟩ :=
    exec_store_step s6 (writeDword s6.mem (s6.getReg .x16 + BitVec.signExtend 64 0#12) (s6.getReg .x6))
      (step_SD s6 .x16 .x6 0#12 hc22 hv22)
  have hm7' : s7.mem = writeDword s6.mem OUT_BASE (BitVec.ofInt 64 (scoreOf rs)) := by
    rw [hm7, ha22, hx6_6]
  have hx1_7 : s7.getReg .x1 = HALT_ADDR := by rw [(hr7 .x1).1, hx1_6]
  have hx6_7 : s7.getReg .x6 = BitVec.ofInt 64 (scoreOf rs) := by rw [(hr7 .x6).1, hx6_6]
  have hx11_7 : s7.getReg .x11 = decisionOf rs := by rw [(hr7 .x11).1, hx11_6]
  have hx16_7 : s7.getReg .x16 = OUT_BASE := by rw [(hr7 .x16).1, hx16_6]
  have hpc7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 23) := by rw [hp7, hpc6]; decide
  -- 23: SD x16, x11, 8
  have hc23 : s7.code s7.pc = some (encode (.SD .x16 .x11 8#12)) := by
    rw [hpc7]; exact code_at_idx s7 (hcd7.trans (hcd6.trans (hcd5.trans (hcd4.trans hcdC)))) 23 (by decide) _ rfl
  have ha23 : s7.getReg .x16 + BitVec.signExtend 64 8#12 = OUT_BASE + 8#64 := by rw [hx16_7]; decide
  have hv23 : isValidAlignedAddr (s7.getReg .x16 + BitVec.signExtend 64 8#12) 8 = true := by
    rw [ha23]; exact out_dword_valid 1 (by omega)
  obtain ⟨s8, hs8, ⟨hcd8⟩, ⟨hm8⟩, ⟨hp8⟩, ⟨hco8⟩, hr8⟩ :=
    exec_store_step s7 (writeDword s7.mem (s7.getReg .x16 + BitVec.signExtend 64 8#12) (s7.getReg .x11))
      (step_SD s7 .x16 .x11 8#12 hc23 hv23)
  have hm8' : s8.mem = writeDword (writeDword s6.mem OUT_BASE (BitVec.ofInt 64 (scoreOf rs))) (OUT_BASE + 8#64) (decisionOf rs) := by
    rw [hm8, hm7', ha23, hx11_7]
  have hx1_8 : s8.getReg .x1 = HALT_ADDR := by rw [(hr8 .x1).1, hx1_7]
  have hpc8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 24) := by rw [hp8, hpc7]; decide
  -- 24: ADDI x10, x6, 0
  have hc24 : s8.code s8.pc = some (encode (.ADDI .x10 .x6 0#12)) := by
    rw [hpc8]; exact code_at_idx s8 (hcd8.trans (hcd7.trans (hcd6.trans (hcd5.trans (hcd4.trans hcdC))))) 24 (by decide) _ rfl
  obtain ⟨s9, hs9, ⟨hcd9⟩, ⟨hm9⟩, ⟨hp9⟩, ⟨hco9⟩, hr9, _⟩ :=
    exec_alu_step s8 .x10 (s8.getReg .x6 + BitVec.signExtend 64 0#12) { alu := 1 }
      (step_ADDI s8 .x10 .x6 0#12 hc24)
  have hx1_9 : s9.getReg .x1 = HALT_ADDR := by rw [(hr9 .x1 (by decide) (by decide)).1, hx1_8]
  have hpc9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 25) := by rw [hp9, hpc8]; decide
  -- 25: JALR x0, x1, 0
  have hc25 : s9.code s9.pc = some (encode (.JALR .x0 .x1 0#12)) := by
    rw [hpc9]; exact code_at_idx s9 (hcd9.trans (hcd8.trans (hcd7.trans (hcd6.trans (hcd5.trans (hcd4.trans hcdC)))))) 25 (by decide) _ rfl
  have hret : (s9.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR := by
    rw [hx1_9]; decide
  have hstep25 : step s9 = some (((s9.setReg .x0 (s9.pc + 4#64)).setPC HALT_ADDR).addCost { branch := 1 }) := by
    have h := step_JALR s9 .x0 .x1 0#12 hc25 (by rw [hret]; decide)
    rw [hret] at h
    exact h
  obtain ⟨s10, hs10, _, ⟨hm10⟩, ⟨hp10⟩, ⟨hco10⟩⟩ := exec_jalr_x0_step s9 HALT_ADDR hstep25
  refine ⟨3 + kc + 7, s10, ?_, hp10, ?_, ?_⟩
  · rw [stepN_add (3 + kc) 7 s, stepN_add 3 kc s]
    have h3 : stepN 3 s = some s3 := by
      rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero]
    rw [h3]; dsimp only [Option.bind]; rw [hrunC]; dsimp only [Option.bind]
    rw [stepN_cons 6 sC s4 hs4, stepN_cons 5 s4 s5 hs5, stepN_cons 4 s5 s6 hs6,
        stepN_cons 3 s6 s7 hs7, stepN_cons 2 s7 s8 hs8, stepN_cons 1 s8 s9 hs9,
        stepN_cons 0 s9 s10 hs10, stepN_zero]
  · simp only [CostVec.le, CostVec.add] at hcoC ⊢
    rw [hco10, hco9, hco8, hco7, hco6, hco5, hco4]
    rw [hco3, hco2, hco1] at hcoC
    simp only [CostVec.add] at hcoC ⊢
    omega
  · -- Prove decodeExtPureOut targetPure s10 = some [.fixed 1000 (scoreOf rs), .u64 (decisionOf rs)]
    have hmFin : s10.mem = writeDword (writeDword s6.mem OUT_BASE (BitVec.ofInt 64 (scoreOf rs))) (OUT_BASE + 8#64) (decisionOf rs) := by
      rw [hm10, hm9, hm8']
    have hW0 : readDword s10.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = BitVec.ofInt 64 (scoreOf rs) := by
      rw [hmFin]
      have h0 : OUT_BASE + BitVec.ofNat 64 (8 * 0) = OUT_BASE := by decide
      rw [h0]
      exact readDword_writeDword_out0_after_out8 s6.mem _ _
    have hW1 : readDword s10.mem (OUT_BASE + BitVec.ofNat 64 (8 * 1)) = decisionOf rs := by
      rw [hmFin]
      have h8 : OUT_BASE + BitVec.ofNat 64 (8 * 1) = OUT_BASE + 8#64 := by decide
      rw [h8]
      exact readDword_writeDword_same _ (OUT_BASE + 8#64) (decisionOf rs)
    have hdec0 : decodeExtValFromMemAux [] [] OUT_BASE s10.mem EXT_OUT_MAX_WORDS EXT_TYPE_FUEL (ExtType.fixed 1000) 0 =
        some (ExtVal.fixed 1000 (scoreOf rs), 1) := by
      unfold EXT_TYPE_FUEL decodeExtValFromMemAux
      change (if (true && true && true) = true then
        some (ExtVal.fixed 1000 (I64.toSignedInt (readDword s10.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)))), 0 + 1)
        else none) = some (ExtVal.fixed 1000 (scoreOf rs), 1)
      simp only [hW0, Bool.and_self, ↓reduceIte,
                 i64_toSignedInt_eq_toInt, bv64_toInt_ofInt (scoreOf rs) (by omega) (by omega)]
    have hdec1 : decodeExtValFromMemAux [] [] OUT_BASE s10.mem EXT_OUT_MAX_WORDS EXT_TYPE_FUEL ExtType.u64 1 =
        some (ExtVal.u64 (decisionOf rs), 2) := by
      unfold EXT_TYPE_FUEL decodeExtValFromMemAux
      change (if (true && true) = true then
        some (ExtVal.u64 (readDword s10.mem (OUT_BASE + BitVec.ofNat 64 (8 * 1))), 1 + 1)
        else none) = some (ExtVal.u64 (decisionOf rs), 2)
      simp only [hW1, Bool.and_self, ↓reduceIte]
    change Option.map Prod.fst
      (match decodeExtValFromMemAux [] [] OUT_BASE s10.mem EXT_OUT_MAX_WORDS EXT_TYPE_FUEL (ExtType.fixed 1000) 0 with
       | none => none
       | some (v, cur') =>
         match decodeExtValFromMemAux [] [] OUT_BASE s10.mem EXT_OUT_MAX_WORDS EXT_TYPE_FUEL ExtType.u64 cur' with
         | none => none
         | some (v2, cur2) => some ([v, v2], cur2)) =
      some [ExtVal.fixed 1000 (scoreOf rs), ExtVal.u64 (decisionOf rs)]
    rw [hdec0]; dsimp only; rw [hdec1]; rfl

private theorem mlScorer_rv64_exec (rs : List Int) (hmin : 1 ≤ rs.length) (hmax : rs.length ≤ 64)
    (hb : ∀ r ∈ rs, -10000 ≤ r ∧ r ≤ 10000) :
    ∃ steps s',
      stepN steps (initExtPureState targetPure candidateWords [ExtVal.arr (rs.map (ExtVal.fixed 1000))] none) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval rs.length) ∧
      decodeExtPureOut targetPure s' = some [ExtVal.fixed 1000 (scoreOf rs), ExtVal.u64 (decisionOf rs)] := by
  let s0 := initExtPureState targetPure candidateWords [ExtVal.arr (rs.map (ExtVal.fixed 1000))] none
  have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
  have hpc0 : s0.pc = CODE_BASE := rfl
  have hx1_0 : s0.getReg .x1 = HALT_ADDR := rfl
  have hx10_0 : s0.getReg .x10 = IN_BASE := rfl
  have hx11_0 : s0.getReg .x11 = BitVec.ofNat 64 rs.length := by
    change (extPureEncodeInputs targetPure [ExtVal.arr (rs.map (ExtVal.fixed 1000))]).2.getD 0 0#64 = _
    simp [extPureEncodeInputs, extPureEncodeInputs.go, ExtType.unwrapGraded,
          isExtMemoryArgType, isExtSingleScalarType, EXT_TYPE_FUEL]
  have hx16_0 : s0.getReg .x16 = OUT_BASE := rfl
  have hmem0 : s0.mem = initMemWords IN_BASE (BitVec.ofNat 64 rs.length :: rs.map (BitVec.ofInt 64)) := by
    change initMemWords IN_BASE (extPureEncodeInputs targetPure [ExtVal.arr (rs.map (ExtVal.fixed 1000))]).1 = _
    simp only [extPureEncodeInputs, extPureEncodeInputs.go, isExtMemoryArgType, isExtSingleScalarType,
               EXT_TYPE_FUEL, Bool.not_false, ↓reduceIte, encode_fixed_list, List.append_nil]
  -- 0: ADDI x5, x10, 8
  have hc0 : s0.code s0.pc = some (encode (.ADDI .x5 .x10 8#12)) := by
    rw [hpc0]
    have h0 := code_at_idx s0 hcode0 0 (by decide) (encode (.ADDI .x5 .x10 8#12)) rfl
    simpa using h0
  obtain ⟨s1, hs1, ⟨hcd1⟩, ⟨hm1⟩, ⟨hp1⟩, ⟨hco1⟩, hr1, hr1d⟩ :=
    exec_alu_step s0 .x5 (s0.getReg .x10 + BitVec.signExtend 64 8#12) { alu := 1 }
      (step_ADDI s0 .x5 .x10 8#12 hc0)
  have hx5_1 : s1.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (0 + 1)) := by
    rw [(hr1d (by decide)).1, hx10_0]; decide
  have hx1_1 : s1.getReg .x1 = HALT_ADDR := by rw [(hr1 .x1 (by decide) (by decide)).1, hx1_0]
  have hx11_1 : s1.getReg .x11 = BitVec.ofNat 64 rs.length := by rw [(hr1 .x11 (by decide) (by decide)).1, hx11_0]
  have hx16_1 : s1.getReg .x16 = OUT_BASE := by rw [(hr1 .x16 (by decide) (by decide)).1, hx16_0]
  have hpc1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 1) := by rw [hp1, hpc0]
  -- 1: SLLI x11, x11, 3
  have hc1 : s1.code s1.pc = some (encode (.SLLI .x11 .x11 3#6)) := by
    rw [hpc1]; exact code_at_idx s1 (hcd1.trans hcode0) 1 (by decide) _ rfl
  obtain ⟨s2, hs2, ⟨hcd2⟩, ⟨hm2⟩, ⟨hp2⟩, ⟨hco2⟩, hr2, hr2d⟩ :=
    exec_alu_step s1 .x11 (s1.getReg .x11 <<< (3#6 : BitVec 6).toNat) { alu := 1 }
      (step_SLLI s1 .x11 .x11 3#6 hc1)
  have hx11_2 : s2.getReg .x11 = BitVec.ofNat 64 (8 * rs.length) := by
    rw [(hr2d (by decide)).1, hx11_1]
    apply BitVec.eq_of_toNat_eq
    have hsh : (3#6 : BitVec 6).toNat = 3 := rfl
    rw [hsh, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have h23 : 2 ^ 3 = 8 := by decide
    have hlt1 : rs.length < 2 ^ 64 := by omega
    have hlt2 : rs.length * 8 < 2 ^ 64 := by omega
    have hlt3 : 8 * rs.length < 2 ^ 64 := by omega
    rw [h23, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt3]
    exact Nat.mul_comm rs.length 8
  have hx1_2 : s2.getReg .x1 = HALT_ADDR := by rw [(hr2 .x1 (by decide) (by decide)).1, hx1_1]
  have hx5_2 : s2.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (0 + 1)) := by rw [(hr2 .x5 (by decide) (by decide)).1, hx5_1]
  have hx16_2 : s2.getReg .x16 = OUT_BASE := by rw [(hr2 .x16 (by decide) (by decide)).1, hx16_1]
  have hpc2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 2) := by rw [hp2, hpc1]; decide
  -- 2: ADD x11, x5, x11
  have hc2 : s2.code s2.pc = some (encode (.ADD .x11 .x5 .x11)) := by
    rw [hpc2]; exact code_at_idx s2 (hcd2.trans (hcd1.trans hcode0)) 2 (by decide) _ rfl
  obtain ⟨s3, hs3, ⟨hcd3⟩, ⟨hm3⟩, ⟨hp3⟩, ⟨hco3⟩, hr3, hr3d⟩ :=
    exec_alu_step s2 .x11 (s2.getReg .x5 + s2.getReg .x11) { alu := 1 }
      (step_ADD s2 .x11 .x5 .x11 hc2)
  have hx11_3 : s3.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * (rs.length + 1)) := by
    rw [(hr3d (by decide)).1, hx5_2, hx11_2, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; omega
  have hx1_3 : s3.getReg .x1 = HALT_ADDR := by rw [(hr3 .x1 (by decide) (by decide)).1, hx1_2]
  have hx5_3 : s3.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (0 + 1)) := by rw [(hr3 .x5 (by decide) (by decide)).1, hx5_2]
  have hx16_3 : s3.getReg .x16 = OUT_BASE := by rw [(hr3 .x16 (by decide) (by decide)).1, hx16_2]
  have hpc3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 3) := by rw [hp3, hpc2]; decide
  -- 3: ADDI x6, x0, 0
  have hc3 : s3.code s3.pc = some (encode (.ADDI .x6 .x0 0#12)) := by
    rw [hpc3]; exact code_at_idx s3 (hcd3.trans (hcd2.trans (hcd1.trans hcode0))) 3 (by decide) _ rfl
  obtain ⟨s4, hs4, ⟨hcd4⟩, ⟨hm4⟩, ⟨hp4⟩, ⟨hco4⟩, hr4, hr4d⟩ :=
    exec_alu_step s3 .x6 (s3.getReg .x0 + BitVec.signExtend 64 0#12) { alu := 1 }
      (step_ADDI s3 .x6 .x0 0#12 hc3)
  have hx6_4 : s4.getReg .x6 = BitVec.ofInt 64 0 := by rw [(hr4d (by decide)).1]; rfl
  have hx1_4 : s4.getReg .x1 = HALT_ADDR := by rw [(hr4 .x1 (by decide) (by decide)).1, hx1_3]
  have hx5_4 : s4.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (0 + 1)) := by rw [(hr4 .x5 (by decide) (by decide)).1, hx5_3]
  have hx11_4 : s4.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * (rs.length + 1)) := by rw [(hr4 .x11 (by decide) (by decide)).1, hx11_3]
  have hx16_4 : s4.getReg .x16 = OUT_BASE := by rw [(hr4 .x16 (by decide) (by decide)).1, hx16_3]
  have hpc4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 4) := by rw [hp4, hpc3]; decide
  -- 4: ADDI x29, x0, 60
  have hc4 : s4.code s4.pc = some (encode (.ADDI .x29 .x0 60#12)) := by
    rw [hpc4]; exact code_at_idx s4 (hcd4.trans (hcd3.trans (hcd2.trans (hcd1.trans hcode0)))) 4 (by decide) _ rfl
  obtain ⟨s5, hs5, ⟨hcd5⟩, ⟨hm5⟩, ⟨hp5⟩, ⟨hco5⟩, hr5, hr5d⟩ :=
    exec_alu_step s4 .x29 (s4.getReg .x0 + BitVec.signExtend 64 60#12) { alu := 1 }
      (step_ADDI s4 .x29 .x0 60#12 hc4)
  have hx29_5 : s5.getReg .x29 = BitVec.ofInt 64 (weightAt 0) := by
    rw [(hr5d (by decide)).1]
    have hx0 : s4.getReg .x0 = 0#64 := rfl
    rw [hx0]; decide
  have hx1_5 : s5.getReg .x1 = HALT_ADDR := by rw [(hr5 .x1 (by decide) (by decide)).1, hx1_4]
  have hx5_5 : s5.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (0 + 1)) := by rw [(hr5 .x5 (by decide) (by decide)).1, hx5_4]
  have hx6_5 : s5.getReg .x6 = BitVec.ofInt 64 0 := by rw [(hr5 .x6 (by decide) (by decide)).1, hx6_4]
  have hx11_5 : s5.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * (rs.length + 1)) := by rw [(hr5 .x11 (by decide) (by decide)).1, hx11_4]
  have hx16_5 : s5.getReg .x16 = OUT_BASE := by rw [(hr5 .x16 (by decide) (by decide)).1, hx16_4]
  have hpc5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 5) := by rw [hp5, hpc4]; decide
  -- 5: ADDI x30, x0, 20
  have hc5 : s5.code s5.pc = some (encode (.ADDI .x30 .x0 20#12)) := by
    rw [hpc5]; exact code_at_idx s5 (hcd5.trans (hcd4.trans (hcd3.trans (hcd2.trans (hcd1.trans hcode0))))) 5 (by decide) _ rfl
  obtain ⟨s6, hs6, ⟨hcd6⟩, ⟨hm6⟩, ⟨hp6⟩, ⟨hco6⟩, hr6, hr6d⟩ :=
    exec_alu_step s5 .x30 (s5.getReg .x0 + BitVec.signExtend 64 20#12) { alu := 1 }
      (step_ADDI s5 .x30 .x0 20#12 hc5)
  have hx30_6 : s6.getReg .x30 = 20#64 := by
    rw [(hr6d (by decide)).1]
    have hx0 : s5.getReg .x0 = 0#64 := rfl
    rw [hx0]; decide
  have hcd6' : s6.code = loadWords CODE_BASE candidateWords :=
    hcd6.trans (hcd5.trans (hcd4.trans (hcd3.trans (hcd2.trans (hcd1.trans hcode0)))))
  have hm6' : s6.mem = initMemWords IN_BASE (BitVec.ofNat 64 rs.length :: rs.map (BitVec.ofInt 64)) := by
    rw [hm6, hm5, hm4, hm3, hm2, hm1, hmem0]
  -- Loop execution
  obtain ⟨sL, hrunL, hcdL, _, hpL, hx1L, hx6L, hx16L, hcoL⟩ :=
    mlScorer_loop_exec rs hmax hb (rs.length - 1) 0 0 s6 (by omega) (by omega) hcd6'
      (by rw [hp6, hpc5]; decide)
      (by rw [(hr6 .x1 (by decide) (by decide)).1, hx1_5])
      (by rw [(hr6 .x5 (by decide) (by decide)).1, hx5_5])
      (by rw [(hr6 .x6 (by decide) (by decide)).1, hx6_5])
      (by rw [(hr6 .x11 (by decide) (by decide)).1, hx11_5])
      (by rw [(hr6 .x16 (by decide) (by decide)).1, hx16_5])
      (by rw [(hr6 .x29 (by decide) (by decide)).1, hx29_5])
      hx30_6
      (by intro j hj; rw [hm6']; exact init_mem_feature_read rs hmax j hj)
  -- Epilogue execution
  obtain ⟨ke, sE, hrunE, hpE, hcoE, hdecE⟩ :=
    mlScorer_epilogue_exec rs hmax hb sL (hcdL.trans hcd6') hpL hx1L hx6L hx16L
  refine ⟨6 + 6 * (rs.length - 1 + 1) + ke, sE, ?_, hpE, ?_, hdecE⟩
  · rw [stepN_add (6 + 6 * (rs.length - 1 + 1)) ke s0, stepN_add 6 (6 * (rs.length - 1 + 1)) s0]
    have h6 : stepN 6 s0 = some s6 := by
      rw [stepN_cons 5 s0 s1 hs1, stepN_cons 4 s1 s2 hs2, stepN_cons 3 s2 s3 hs3,
          stepN_cons 2 s3 s4 hs4, stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6, stepN_zero]
    rw [h6]; dsimp only [Option.bind]; rw [hrunL]; dsimp only [Option.bind]; exact hrunE
  · have h10 : (1 == 0) = false := rfl
    have hcost0 : s0.cost = CostVec.zero := rfl
    simp only [candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv, h10,
               Bool.false_eq_true, ↓reduceIte, CostVec.le, CostVec.add] at hcoE ⊢
    rw [hcoL, hco6, hco5, hco4, hco3, hco2, hco1, hcost0] at hcoE
    simp only [CostVec.add, CostVec.zero] at hcoE
    omega

/-! ## 7. Higher-Order `evalForallRangeAux` Eliminators & Domain Extraction -/

private theorem forallRange_ho_elim_iff
    (F : (Nat → ExtVal) → Nat → Nat → ExtVal)
    (h0 : ∀ f cur, F f 0 cur = .bool true)
    (hs : ∀ f k cur, F f (k + 1) cur =
      match f cur with
      | .bool true => F f k (cur + 1)
      | .bool false => .bool false
      | _ => .err)
    (f : Nat → ExtVal) (g : Nat → Bool) (count cur : Nat)
    (hbool : ∀ d, d < count → f (cur + d) = .bool (g (cur + d))) :
    F f count cur = .bool (decide (∀ d, d < count → g (cur + d) = true)) := by
  induction count generalizing cur with
  | zero =>
    rw [h0]; simp
  | succ k ih =>
    rw [hs]
    have hf0 := hbool 0 (by omega)
    simp only [Nat.add_zero] at hf0
    rw [hf0]
    cases hg0 : g cur with
    | false =>
      have hnot : ¬ (∀ d, d < k + 1 → g (cur + d) = true) := by
        intro hall
        have := hall 0 (by omega)
        simp [hg0] at this
      simp [hnot]
    | true =>
      dsimp only
      have hrec := ih (cur + 1) (fun d hd => by
        have := hbool (d + 1) (by omega)
        rwa [show cur + (d + 1) = (cur + 1) + d by omega] at this)
      rw [hrec]
      congr 1
      apply decide_eq_decide.mpr
      constructor
      · intro hall d hd
        cases d with
        | zero => simpa using hg0
        | succ d' =>
          have := hall d' (by omega)
          rwa [show (cur + 1) + d' = cur + (d' + 1) by omega] at this
      · intro hall d hd
        have := hall (d + 1) (by omega)
        rwa [show cur + (d + 1) = (cur + 1) + d by omega] at this

private theorem fixed_list_of_all_hasType (xs : List ExtVal)
    (hall : xs.all (fun v => ExtVal.hasTypeBool [] [] 31 v (ExtType.fixed 1000)) = true) :
    ∃ rs : List Int, xs = rs.map (ExtVal.fixed 1000) := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hhead := hall.1
    have htail := hall.2
    cases x with
    | fixed s r =>
      unfold ExtVal.hasTypeBool at hhead
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhead
      have hs : s = 1000 := hhead.1.2
      subst hs
      obtain ⟨rs, hrs⟩ := ih htail
      exact ⟨r :: rs, by simp [hrs]⟩
    | _ =>
      unfold ExtVal.hasTypeBool at hhead
      simp at hhead

private theorem extract_domain_features (inp : List ExtVal) (hdom : extPureDomain targetPure inp) :
    ∃ rs : List Int,
      inp = [ExtVal.arr (rs.map (ExtVal.fixed 1000))] ∧
      1 ≤ rs.length ∧ rs.length ≤ 64 ∧
      (∀ r ∈ rs, -10000 ≤ r ∧ r ≤ 10000) := by
  obtain ⟨_, _, ⟨hlen, hty⟩, hreqs⟩ := hdom
  match inp with
  | [v0] =>
    have hv0 : ExtVal.hasType [] [] v0 (ExtType.array (ExtType.fixed 1000) 1 64) :=
      hty 0 (by decide) (by simp)
    cases v0 with
    | arr xs =>
      unfold ExtVal.hasType EXT_TYPE_FUEL ExtVal.hasTypeBool at hv0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv0
      obtain ⟨⟨hmin, hmax⟩, hall⟩ := hv0
      obtain ⟨rs, rfl⟩ := fixed_list_of_all_hasType xs hall
      simp only [List.length_map] at hmin hmax
      have hreq := hreqs _ (List.Mem.head _)
      let env := extPureEnv targetPure [ExtVal.arr (rs.map (ExtVal.fixed 1000))] [] none
      have hloc : env.locals = [] := rfl
      have hvars : env.vars = [("features", ExtVal.arr (rs.map (ExtVal.fixed 1000)))] := rfl
      have hluF : env.lookup "features" = some (ExtVal.arr (rs.map (ExtVal.fixed 1000))) := by
        simp [ExtEnv.lookup, hloc, hvars, lookupStr]
      change evalExtExpr 256 env _ = ExtVal.bool true at hreq
      have hloEval : evalExtExpr 255 env (ExtExpr.u64Lit 0#64) = ExtVal.u64 0#64 := rfl
      have hlenEval : evalExtExpr 255 env (ExtExpr.len (ExtExpr.var "features")) =
          ExtVal.u64 (BitVec.ofNat 64 rs.length) := by
        simp [evalExtExpr, hluF]
      have hlenToNat : (BitVec.ofNat 64 rs.length).toNat = rs.length := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      unfold evalExtExpr at hreq
      rw [hloEval, hlenEval] at hreq
      simp only [extValToNat?, hlenToNat, show (0#64 : Word).toNat = 0 from rfl, Nat.sub_zero] at hreq
      have hbody : ∀ d, d < rs.length →
          evalExtExpr 255 (env.bind "i" (ExtVal.u64 (BitVec.ofNat 64 (0 + d))))
            (ExtExpr.binOp ExtBinOp.and
              (ExtExpr.binOp ExtBinOp.ge
                (ExtExpr.index (ExtExpr.var "features") (ExtExpr.var "i"))
                (ExtExpr.call "fixed_raw" [ExtExpr.i64Lit (-10000 : Int)]))
              (ExtExpr.binOp ExtBinOp.le
                (ExtExpr.index (ExtExpr.var "features") (ExtExpr.var "i"))
                (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 10000#64]))) =
          ExtVal.bool (decide (-10000 ≤ rs.getD (0 + d) 0) && decide (rs.getD (0 + d) 0 ≤ 10000)) := by
        intro d hd
        simp only [Nat.zero_add]
        have hdNat : (BitVec.ofNat 64 d).toNat = d := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hget : (rs.map (ExtVal.fixed 1000))[d]? = some (ExtVal.fixed 1000 (rs[d]'hd)) := by
          rw [List.getElem?_map, List.getElem?_eq_getElem hd]; rfl
        have hgetD : rs.getD d 0 = rs[d]'hd := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd]; rfl
        have hluI : (env.bind "i" (ExtVal.u64 (BitVec.ofNat 64 d))).lookup "i" = some (ExtVal.u64 (BitVec.ofNat 64 d)) := by
          simp [ExtEnv.lookup, ExtEnv.bind, lookupStr]
        have hluFD : (env.bind "i" (ExtVal.u64 (BitVec.ofNat 64 d))).lookup "features" =
            some (ExtVal.arr (rs.map (ExtVal.fixed 1000))) := by
          simpa [ExtEnv.lookup, ExtEnv.bind, lookupStr] using hluF
        have hloRaw : evalExtExpr 253 (env.bind "i" (ExtVal.u64 (BitVec.ofNat 64 d)))
            (ExtExpr.call "fixed_raw" [ExtExpr.i64Lit (-10000 : Int)]) = ExtVal.fixed 0 (-10000) := rfl
        have hhiRaw : evalExtExpr 253 (env.bind "i" (ExtVal.u64 (BitVec.ofNat 64 d)))
            (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 10000#64]) = ExtVal.fixed 0 10000 := rfl
        have hidx : evalExtExpr 253 (env.bind "i" (ExtVal.u64 (BitVec.ofNat 64 d)))
            (ExtExpr.index (ExtExpr.var "features") (ExtExpr.var "i")) =
            ExtVal.fixed 1000 (rs[d]'hd) := by
          simp only [evalExtExpr, hluI, hluFD, Option.getD_some, extValToNat?, hdNat, hget]
        have hgeE : evalExtExpr 254 (env.bind "i" (ExtVal.u64 (BitVec.ofNat 64 d)))
            (ExtExpr.binOp ExtBinOp.ge
              (ExtExpr.index (ExtExpr.var "features") (ExtExpr.var "i"))
              (ExtExpr.call "fixed_raw" [ExtExpr.i64Lit (-10000 : Int)])) =
            ExtVal.bool (decide (-10000 ≤ rs[d]'hd)) := by
          change extValOrd ExtBinOp.ge (evalExtExpr 253 _ _) (evalExtExpr 253 _ _) = _
          rw [hidx, hloRaw]; rfl
        have hleE : evalExtExpr 254 (env.bind "i" (ExtVal.u64 (BitVec.ofNat 64 d)))
            (ExtExpr.binOp ExtBinOp.le
              (ExtExpr.index (ExtExpr.var "features") (ExtExpr.var "i"))
              (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 10000#64])) =
            ExtVal.bool (decide (rs[d]'hd ≤ 10000)) := by
          change extValOrd ExtBinOp.le (evalExtExpr 253 _ _) (evalExtExpr 253 _ _) = _
          rw [hidx, hhiRaw]; rfl
        change (match evalExtExpr 254 _ _ with
          | ExtVal.bool false => ExtVal.bool false
          | ExtVal.bool true => match evalExtExpr 254 _ _ with | ExtVal.bool b => ExtVal.bool b | _ => ExtVal.err
          | _ => ExtVal.err) = _
        rw [hgeE, hleE, hgetD]
        cases decide (-10000 ≤ rs[d]'hd) <;> rfl
      have hreqBool : ExtVal.bool (decide (∀ d, d < rs.length →
          (decide (-10000 ≤ rs.getD (0 + d) 0) && decide (rs.getD (0 + d) 0 ≤ 10000)) = true)) =
          ExtVal.bool true := by
        rw [← hreq]
        exact (forallRange_ho_elim_iff _ (fun _ _ => rfl) (fun _ _ _ => rfl) _
          (fun j => decide (-10000 ≤ rs.getD j 0) && decide (rs.getD j 0 ≤ 10000))
          rs.length 0 hbody).symm
      simp only [ExtVal.bool.injEq, decide_eq_true_eq, Nat.zero_add, Bool.and_eq_true] at hreqBool
      refine ⟨rs, rfl, hmin, hmax, ?_⟩
      intro r hr
      obtain ⟨d, hd, rfl⟩ := List.getElem_of_mem hr
      have := hreqBool d hd
      have hgetD : rs.getD d 0 = rs[d]'hd := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd]; rfl
      rw [hgetD] at this
      exact this
    | _ => unfold ExtVal.hasType EXT_TYPE_FUEL ExtVal.hasTypeBool at hv0; simp at hv0
  | [] | _ :: _ :: _ => simp at hlen

private theorem req_eval_bool (rs : List Int) (hmax : rs.length ≤ 64) :
    evalExtExpr 256 (extPureEnv targetPure [ExtVal.arr (rs.map (ExtVal.fixed 1000))] [] none)
      (ExtExpr.forallRange "i" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.var "features"))
        (ExtExpr.binOp ExtBinOp.and
          (ExtExpr.binOp ExtBinOp.ge
            (ExtExpr.index (ExtExpr.var "features") (ExtExpr.var "i"))
            (ExtExpr.call "fixed_raw" [ExtExpr.i64Lit (-10000 : Int)]))
          (ExtExpr.binOp ExtBinOp.le
            (ExtExpr.index (ExtExpr.var "features") (ExtExpr.var "i"))
            (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 10000#64])))) =
    ExtVal.bool (decide (∀ d, d < rs.length →
      (decide (-10000 ≤ rs.getD (0 + d) 0) && decide (rs.getD (0 + d) 0 ≤ 10000)) = true)) := by
  let env := extPureEnv targetPure [ExtVal.arr (rs.map (ExtVal.fixed 1000))] [] none
  have hluF : env.lookup "features" = some (ExtVal.arr (rs.map (ExtVal.fixed 1000))) := by
    simp [env, extPureEnv, ExtEnv.lookup, lookupStr]
  have hloEval : evalExtExpr 255 env (ExtExpr.u64Lit 0#64) = ExtVal.u64 0#64 := rfl
  have hlenEval : evalExtExpr 255 env (ExtExpr.len (ExtExpr.var "features")) =
      ExtVal.u64 (BitVec.ofNat 64 rs.length) := by
    simp [evalExtExpr, hluF]
  have hlenToNat : (BitVec.ofNat 64 rs.length).toNat = rs.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  unfold evalExtExpr
  rw [hloEval, hlenEval]
  simp only [extValToNat?, hlenToNat, show (0#64 : Word).toNat = 0 from rfl, Nat.sub_zero]
  exact forallRange_ho_elim_iff _ (fun _ _ => rfl) (fun _ _ _ => rfl) _
    (fun j => decide (-10000 ≤ rs.getD j 0) && decide (rs.getD j 0 ≤ 10000))
    rs.length 0 (fun d hd => by
      simp only [Nat.zero_add]
      have hdNat : (BitVec.ofNat 64 d).toNat = d := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hget : (rs.map (ExtVal.fixed 1000))[d]? = some (ExtVal.fixed 1000 (rs[d]'hd)) := by
        rw [List.getElem?_map, List.getElem?_eq_getElem hd]; rfl
      have hgetD : rs.getD d 0 = rs[d]'hd := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd]; rfl
      have hluI : (env.bind "i" (ExtVal.u64 (BitVec.ofNat 64 d))).lookup "i" = some (ExtVal.u64 (BitVec.ofNat 64 d)) := by
        simp [ExtEnv.lookup, ExtEnv.bind, lookupStr]
      have hluFD : (env.bind "i" (ExtVal.u64 (BitVec.ofNat 64 d))).lookup "features" =
          some (ExtVal.arr (rs.map (ExtVal.fixed 1000))) := by
        simpa [ExtEnv.lookup, ExtEnv.bind, lookupStr] using hluF
      have hloRaw : evalExtExpr 253 (env.bind "i" (ExtVal.u64 (BitVec.ofNat 64 d)))
          (ExtExpr.call "fixed_raw" [ExtExpr.i64Lit (-10000 : Int)]) = ExtVal.fixed 0 (-10000) := rfl
      have hhiRaw : evalExtExpr 253 (env.bind "i" (ExtVal.u64 (BitVec.ofNat 64 d)))
          (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 10000#64]) = ExtVal.fixed 0 10000 := rfl
      have hidx : evalExtExpr 253 (env.bind "i" (ExtVal.u64 (BitVec.ofNat 64 d)))
          (ExtExpr.index (ExtExpr.var "features") (ExtExpr.var "i")) =
          ExtVal.fixed 1000 (rs[d]'hd) := by
        simp only [evalExtExpr, hluI, hluFD, Option.getD_some, extValToNat?, hdNat, hget]
      have hgeE : evalExtExpr 254 (env.bind "i" (ExtVal.u64 (BitVec.ofNat 64 d)))
          (ExtExpr.binOp ExtBinOp.ge
            (ExtExpr.index (ExtExpr.var "features") (ExtExpr.var "i"))
            (ExtExpr.call "fixed_raw" [ExtExpr.i64Lit (-10000 : Int)])) =
          ExtVal.bool (decide (-10000 ≤ rs[d]'hd)) := by
        change extValOrd ExtBinOp.ge (evalExtExpr 253 _ _) (evalExtExpr 253 _ _) = _
        rw [hidx, hloRaw]; rfl
      have hleE : evalExtExpr 254 (env.bind "i" (ExtVal.u64 (BitVec.ofNat 64 d)))
          (ExtExpr.binOp ExtBinOp.le
            (ExtExpr.index (ExtExpr.var "features") (ExtExpr.var "i"))
            (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 10000#64])) =
          ExtVal.bool (decide (rs[d]'hd ≤ 10000)) := by
        change extValOrd ExtBinOp.le (evalExtExpr 253 _ _) (evalExtExpr 253 _ _) = _
        rw [hidx, hhiRaw]; rfl
      change (match evalExtExpr 254 _ _ with
        | ExtVal.bool false => ExtVal.bool false
        | ExtVal.bool true => match evalExtExpr 254 _ _ with | ExtVal.bool b => ExtVal.bool b | _ => ExtVal.err
        | _ => ExtVal.err) = _
      rw [hgeE, hleE, hgetD]
      cases decide (-10000 ≤ rs[d]'hd) <;> rfl)

/-! ## 8. Postcondition & 2-Run Lipschitz Hyperproperty Proofs -/

private theorem mlScorer_ensures_hold (rs : List Int) :
    extPureEnsuresHolds targetPure [ExtVal.arr (rs.map (ExtVal.fixed 1000))]
      [ExtVal.fixed 1000 (scoreOf rs), ExtVal.u64 (decisionOf rs)] none := by
  have hsc := scoreOf_range rs
  refine ⟨⟨rfl, fun i hi _ => ?_⟩, ?_⟩
  · have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases hi2 with rfl | rfl
    · unfold ExtVal.hasType EXT_TYPE_FUEL ExtVal.hasTypeBool inI64RangeBool
      simp; omega
    · rfl
  · intro ens hens
    let env := extPureEnv targetPure [ExtVal.arr (rs.map (ExtVal.fixed 1000))]
      [ExtVal.fixed 1000 (scoreOf rs), ExtVal.u64 (decisionOf rs)] none
    have hloc : env.locals = [] := rfl
    have hvars : env.vars =
        [("score", ExtVal.fixed 1000 (scoreOf rs)),
         ("decision", ExtVal.u64 (decisionOf rs)),
         ("features", ExtVal.arr (rs.map (ExtVal.fixed 1000)))] := rfl
    have hscVar : ∀ f, evalExtExpr (f + 1) env (ExtExpr.var "score") = ExtVal.fixed 1000 (scoreOf rs) := by
      intro f; simp [evalExtExpr, ExtEnv.lookup, hloc, hvars, lookupStr]
    have hdecVar : ∀ f, evalExtExpr (f + 1) env (ExtExpr.var "decision") = ExtVal.u64 (decisionOf rs) := by
      intro f; simp [evalExtExpr, ExtEnv.lookup, hloc, hvars, lookupStr]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hens
    rcases hens with rfl | rfl | rfl
    · -- Ensure 1: score >= fixed_raw(0) && score <= fixed_raw(1000)
      change (match extValOrd ExtBinOp.ge (evalExtExpr 254 env (ExtExpr.var "score"))
                (evalExtExpr 254 env (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 0#64])) with
        | ExtVal.bool false => ExtVal.bool false
        | ExtVal.bool true =>
          match extValOrd ExtBinOp.le (evalExtExpr 254 env (ExtExpr.var "score"))
                  (evalExtExpr 254 env (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 1000#64])) with
          | ExtVal.bool b => ExtVal.bool b | _ => ExtVal.err
        | _ => ExtVal.err) = ExtVal.bool true
      have h0 : evalExtExpr 254 env (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 0#64]) = ExtVal.fixed 0 0 := rfl
      have h1000 : evalExtExpr 254 env (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 1000#64]) = ExtVal.fixed 0 1000 := rfl
      rw [hscVar 253, h0, h1000]
      simp [extValOrd, hsc.1, hsc.2]
    · -- Ensure 2: decision <= 1
      change extValOrd ExtBinOp.le (evalExtExpr 255 env (ExtExpr.var "decision"))
        (evalExtExpr 255 env (ExtExpr.u64Lit 1#64)) = ExtVal.bool true
      rw [hdecVar 254]
      unfold decisionOf
      by_cases h : 500 ≤ scoreOf rs <;> simp [h, evalExtExpr, extValOrd]
    · -- Ensure 3: (decision == 1) <-> (score >= fixed_raw(500))
      change (match (match extValEqAux 32 (evalExtExpr 254 env (ExtExpr.var "decision"))
                        (evalExtExpr 254 env (ExtExpr.u64Lit 1#64)) with
                      | some b => ExtVal.bool b | none => ExtVal.err),
                    extValOrd ExtBinOp.ge (evalExtExpr 254 env (ExtExpr.var "score"))
                      (evalExtExpr 254 env (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 500#64])) with
              | ExtVal.bool a, ExtVal.bool b => ExtVal.bool (a == b)
              | _, _ => ExtVal.err) = ExtVal.bool true
      have h500 : evalExtExpr 254 env (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 500#64]) = ExtVal.fixed 0 500 := rfl
      rw [hdecVar 253, hscVar 253, h500]
      unfold decisionOf
      by_cases h : 500 ≤ scoreOf rs <;> simp [h, evalExtExpr, extValEqAux, extValOrd]

private theorem eval_call_abs_fixed (fuel : Nat) (env : ExtEnv) (hdefs : env.defs = [])
    (e : ExtExpr) (s : Nat) (v : Int) (hv : evalExtExpr fuel env e = ExtVal.fixed s v) :
    evalExtExpr (fuel + 1) env (ExtExpr.call "abs" [e]) = ExtVal.fixed s (Int.ofNat v.natAbs) := by
  simp [evalExtExpr, hdefs]
  have h1 : ∀ (M : (ExtExpr → Option ExtVal) → List ExtExpr → Option (List ExtVal)),
      M (fun x => match evalExtExpr fuel env x with | .err => none | w => some w) [e] = some [ExtVal.fixed s v] →
      (match M (fun x => match evalExtExpr fuel env x with | .err => none | w => some w) [e] with
       | none => ExtVal.err
       | some argVals => (evalExtBuiltin env "abs" argVals).getD ExtVal.err) = ExtVal.fixed s (Int.ofNat v.natAbs) := by
    intro M hM; rw [hM]; rfl
  apply h1
  conv => lhs; whnf
  dsimp only
  rw [hv]
  rfl

private theorem isSeedWord_encode (i : Instr) (hv : i.validEncoding) :
    isSeedWord (encode i) = false := by
  unfold isSeedWord; rw [decode_encode i hv]

private theorem candidateWords_noSeed : ∀ w ∈ candidateWords, isSeedWord w = false := by
  intro w hw
  simp only [candidateWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (0x00850293#32 : BitVec 32) = encode (.ADDI .x5 .x10 8#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00359593#32 : BitVec 32) = encode (.SLLI .x11 .x11 3#6) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00b285b3#32 : BitVec 32) = encode (.ADD .x11 .x5 .x11) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00000313#32 : BitVec 32) = encode (.ADDI .x6 .x0 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x03c00e93#32 : BitVec 32) = encode (.ADDI .x29 .x0 60#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x01400f13#32 : BitVec 32) = encode (.ADDI .x30 .x0 20#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x0002b383#32 : BitVec 32) = encode (.LD .x7 .x5 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x03d383b3#32 : BitVec 32) = encode (.MUL .x7 .x7 .x29) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00730333#32 : BitVec 32) = encode (.ADD .x6 .x6 .x7) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x41df0eb3#32 : BitVec 32) = encode (.SUB .x29 .x30 .x29) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00828293#32 : BitVec 32) = encode (.ADDI .x5 .x5 8#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0xfeb2e6e3#32 : BitVec 32) = encode (.BLTU .x5 .x11 (BitVec.ofNat 13 8172)) by decide]; exact isSeedWord_encode _ (by unfold Instr.validEncoding; decide)
  · rw [show (0x3e800393#32 : BitVec 32) = encode (.ADDI .x7 .x0 1000#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x02734333#32 : BitVec 32) = encode (.DIV .x6 .x6 .x7) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x1f430313#32 : BitVec 32) = encode (.ADDI .x6 .x6 500#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00035463#32 : BitVec 32) = encode (.BGE .x6 .x0 8#13) by decide]; exact isSeedWord_encode _ (by unfold Instr.validEncoding; decide)
  · rw [show (0x00000313#32 : BitVec 32) = encode (.ADDI .x6 .x0 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x0063d463#32 : BitVec 32) = encode (.BGE .x7 .x6 8#13) by decide]; exact isSeedWord_encode _ (by unfold Instr.validEncoding; decide)
  · rw [show (0x00038313#32 : BitVec 32) = encode (.ADDI .x6 .x7 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x1f400e13#32 : BitVec 32) = encode (.ADDI .x28 .x0 500#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x01c325b3#32 : BitVec 32) = encode (.SLT .x11 .x6 .x28) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x0015c593#32 : BitVec 32) = encode (.XORI .x11 .x11 1#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00683023#32 : BitVec 32) = encode (.SD .x16 .x6 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00b83423#32 : BitVec 32) = encode (.SD .x16 .x11 8#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00030513#32 : BitVec 32) = encode (.ADDI .x10 .x6 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00008067#32 : BitVec 32) = encode (.JALR .x0 .x1 0#12) by decide]; exact isSeedWord_encode _ trivial

private theorem mlScorer_hyper_holds :
    extPureHyperObligation targetPure candidateWords := by
  refine extPureHyperObligation_of_noSeed candidateWords_noSeed trivial ?_
  intro hc hhc in1 in2 steps1 steps2 s1' s2' tr1 tr2 out1 out2 hdom1 hdom2 hr1 hr2 hpc1 hpc2 hdec1 hdec2
  simp only [List.mem_singleton] at hhc
  subst hhc
  obtain ⟨rs1, rfl, hmin1, hmax1, hb1⟩ := extract_domain_features in1 hdom1
  obtain ⟨rs2, rfl, hmin2, hmax2, hb2⟩ := extract_domain_features in2 hdom2
  -- Deterministically pin out1 and out2 via stepN_halt_unique
  have hcodeNone1 : (initExtPureState targetPure candidateWords [ExtVal.arr (rs1.map (ExtVal.fixed 1000))] none).code HALT_ADDR = none :=
    loadWords_haltAddr_none candidateWords (by decide)
  have hcodeNone2 : (initExtPureState targetPure candidateWords [ExtVal.arr (rs2.map (ExtVal.fixed 1000))] none).code HALT_ADDR = none :=
    loadWords_haltAddr_none candidateWords (by decide)
  obtain ⟨k1, s1e, he1, hpe1, _, hdece1⟩ := mlScorer_rv64_exec rs1 hmin1 hmax1 hb1
  obtain ⟨k2, s2e, he2, hpe2, _, hdece2⟩ := mlScorer_rv64_exec rs2 hmin2 hmax2 hb2
  have hr1' : stepN steps1 (initExtPureState targetPure candidateWords [ExtVal.arr (rs1.map (ExtVal.fixed 1000))] none) = some s1' := by
    have h := stepNWithObs_fst_eq_stepN steps1 (initExtPureState targetPure candidateWords [ExtVal.arr (rs1.map (ExtVal.fixed 1000))] none)
    rw [hr1] at h; exact h.symm
  have hr2' : stepN steps2 (initExtPureState targetPure candidateWords [ExtVal.arr (rs2.map (ExtVal.fixed 1000))] none) = some s2' := by
    have h := stepNWithObs_fst_eq_stepN steps2 (initExtPureState targetPure candidateWords [ExtVal.arr (rs2.map (ExtVal.fixed 1000))] none)
    rw [hr2] at h; exact h.symm
  have hs1Eq : s1' = s1e :=
    (stepN_halt_unique hcodeNone1 hr1' hpc1 he1 hpe1).2
  have hs2Eq : s2' = s2e :=
    (stepN_halt_unique hcodeNone2 hr2' hpc2 he2 hpe2).2
  rw [hs1Eq, hdece1, Option.some.injEq] at hdec1
  rw [hs2Eq, hdece2, Option.some.injEq] at hdec2
  subst hdec1; subst hdec2
  -- Now evaluate the 2-run Lipschitz hyperproperty in envH
  dsimp only
  let envH : ExtEnv :=
    { vars :=
        extHyperRunBindings "run1"
          (projectPublicDecls targetPure.structs targetPure.enums targetPure.inputs [ExtVal.arr (rs1.map (ExtVal.fixed 1000))]) []
          (projectPublicDecls targetPure.structs targetPure.enums targetPure.outputs [ExtVal.fixed 1000 (scoreOf rs1), ExtVal.u64 (decisionOf rs1)])
          (targetPure.inputs.zipWith (fun p v => (p.name, v)) [ExtVal.arr (rs1.map (ExtVal.fixed 1000))] ++
           targetPure.outputs.zipWith (fun p v => (p.name, v)) [ExtVal.fixed 1000 (scoreOf rs1), ExtVal.u64 (decisionOf rs1)] ++
           extEntropyBindings targetPure.entropies none)
          tr1 s1'.cost [] (extEntropyExogenousVal targetPure.entropies none) ++
        extHyperRunBindings "run2"
          (projectPublicDecls targetPure.structs targetPure.enums targetPure.inputs [ExtVal.arr (rs2.map (ExtVal.fixed 1000))]) []
          (projectPublicDecls targetPure.structs targetPure.enums targetPure.outputs [ExtVal.fixed 1000 (scoreOf rs2), ExtVal.u64 (decisionOf rs2)])
          (targetPure.inputs.zipWith (fun p v => (p.name, v)) [ExtVal.arr (rs2.map (ExtVal.fixed 1000))] ++
           targetPure.outputs.zipWith (fun p v => (p.name, v)) [ExtVal.fixed 1000 (scoreOf rs2), ExtVal.u64 (decisionOf rs2)] ++
           extEntropyBindings targetPure.entropies none)
          tr2 s2'.cost [] (extEntropyExogenousVal targetPure.entropies none) ++
        evalExtParams targetPure.structs targetPure.enums targetPure.defs targetPure.params
      defs := targetPure.defs
      structs := targetPure.structs
      enums := targetPure.enums }
  have hluF1 : envH.lookup "run1.features" = some (ExtVal.arr (rs1.map (ExtVal.fixed 1000))) := by
    simp [envH, extHyperRunBindings, extEntropyBindings, ExtEnv.lookup, lookupStr]
  have hluF2 : envH.lookup "run2.features" = some (ExtVal.arr (rs2.map (ExtVal.fixed 1000))) := by
    simp [envH, extHyperRunBindings, extEntropyBindings, ExtEnv.lookup, lookupStr]
  have hluS1 : envH.lookup "run1.score" = some (ExtVal.fixed 1000 (scoreOf rs1)) := by
    simp [envH, extHyperRunBindings, extEntropyBindings, ExtEnv.lookup, lookupStr]
  have hluS2 : envH.lookup "run2.score" = some (ExtVal.fixed 1000 (scoreOf rs2)) := by
    simp [envH, extHyperRunBindings, extEntropyBindings, ExtEnv.lookup, lookupStr]
  have hlenEqEval :
      evalExtExpr 254 envH
        (ExtExpr.binOp ExtBinOp.eq
          (ExtExpr.len (ExtExpr.hyperField "run1" "features"))
          (ExtExpr.len (ExtExpr.hyperField "run2" "features"))) =
        ExtVal.bool (BitVec.ofNat 64 rs1.length == BitVec.ofNat 64 rs2.length) := by
    simp [evalExtExpr, hluF1, hluF2, extValEqAux]
  change (match evalExtExpr 255 envH
        (ExtExpr.binOp ExtBinOp.and
          (ExtExpr.binOp ExtBinOp.eq (ExtExpr.len (ExtExpr.hyperField "run1" "features")) (ExtExpr.len (ExtExpr.hyperField "run2" "features")))
          (ExtExpr.forallRange "i" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.hyperField "run1" "features"))
            (ExtExpr.binOp ExtBinOp.le
              (ExtExpr.call "abs"
                [ExtExpr.binOp ExtBinOp.sub
                  (ExtExpr.index (ExtExpr.hyperField "run1" "features") (ExtExpr.var "i"))
                  (ExtExpr.index (ExtExpr.hyperField "run2" "features") (ExtExpr.var "i"))])
              (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 10#64])))) with
    | ExtVal.bool false => ExtVal.bool true
    | ExtVal.bool true =>
      match evalExtExpr 255 envH
        (ExtExpr.binOp ExtBinOp.le
          (ExtExpr.call "abs"
            [ExtExpr.binOp ExtBinOp.sub (ExtExpr.hyperField "run1" "score") (ExtExpr.hyperField "run2" "score")])
          (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 50#64])) with
      | ExtVal.bool b => ExtVal.bool b
      | _ => ExtVal.err
    | _ => ExtVal.err) = ExtVal.bool true
  have handEq : evalExtExpr 255 envH
        (ExtExpr.binOp ExtBinOp.and
          (ExtExpr.binOp ExtBinOp.eq (ExtExpr.len (ExtExpr.hyperField "run1" "features")) (ExtExpr.len (ExtExpr.hyperField "run2" "features")))
          (ExtExpr.forallRange "i" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.hyperField "run1" "features"))
            (ExtExpr.binOp ExtBinOp.le
              (ExtExpr.call "abs"
                [ExtExpr.binOp ExtBinOp.sub
                  (ExtExpr.index (ExtExpr.hyperField "run1" "features") (ExtExpr.var "i"))
                  (ExtExpr.index (ExtExpr.hyperField "run2" "features") (ExtExpr.var "i"))])
              (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 10#64])))) =
      match evalExtExpr 254 envH
        (ExtExpr.binOp ExtBinOp.eq (ExtExpr.len (ExtExpr.hyperField "run1" "features")) (ExtExpr.len (ExtExpr.hyperField "run2" "features"))) with
      | ExtVal.bool false => ExtVal.bool false
      | ExtVal.bool true =>
        match evalExtExpr 254 envH
          (ExtExpr.forallRange "i" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.hyperField "run1" "features"))
            (ExtExpr.binOp ExtBinOp.le
              (ExtExpr.call "abs"
                [ExtExpr.binOp ExtBinOp.sub
                  (ExtExpr.index (ExtExpr.hyperField "run1" "features") (ExtExpr.var "i"))
                  (ExtExpr.index (ExtExpr.hyperField "run2" "features") (ExtExpr.var "i"))])
              (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 10#64]))) with
        | ExtVal.bool b => ExtVal.bool b
        | _ => ExtVal.err
      | _ => ExtVal.err := rfl
  rw [handEq, hlenEqEval]
  by_cases hlenEq : rs1.length = rs2.length
  · have hbvEq : (BitVec.ofNat 64 rs1.length == BitVec.ofNat 64 rs2.length) = true := by
      simp [hlenEq]
    rw [hbvEq]
    -- Evaluate the forallRange in the antecedent
    have hlen1Eval : evalExtExpr 253 envH (ExtExpr.len (ExtExpr.hyperField "run1" "features")) =
        ExtVal.u64 (BitVec.ofNat 64 rs1.length) := by
      simp [evalExtExpr, hluF1]
    have hlen1Nat : (BitVec.ofNat 64 rs1.length).toNat = rs1.length := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hloEvalH : evalExtExpr 253 envH (ExtExpr.u64Lit 0#64) = ExtVal.u64 0#64 := rfl
    have hforEval :
        evalExtExpr 254 envH
          (ExtExpr.forallRange "i" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.hyperField "run1" "features"))
            (ExtExpr.binOp ExtBinOp.le
              (ExtExpr.call "abs"
                [ExtExpr.binOp ExtBinOp.sub
                  (ExtExpr.index (ExtExpr.hyperField "run1" "features") (ExtExpr.var "i"))
                  (ExtExpr.index (ExtExpr.hyperField "run2" "features") (ExtExpr.var "i"))])
              (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 10#64]))) =
          ExtVal.bool (decide (∀ d, d < rs1.length →
            Int.ofNat (rs1.getD d 0 - rs2.getD d 0).natAbs ≤ 10)) := by
      unfold evalExtExpr
      rw [hloEvalH, hlen1Eval]
      simp only [extValToNat?, hlen1Nat, show (0#64 : Word).toNat = 0 from rfl, Nat.sub_zero]
      have hbody : ∀ d, d < rs1.length →
          evalExtExpr 253 (envH.bind "i" (ExtVal.u64 (BitVec.ofNat 64 (0 + d))))
            (ExtExpr.binOp ExtBinOp.le
              (ExtExpr.call "abs"
                [ExtExpr.binOp ExtBinOp.sub
                  (ExtExpr.index (ExtExpr.hyperField "run1" "features") (ExtExpr.var "i"))
                  (ExtExpr.index (ExtExpr.hyperField "run2" "features") (ExtExpr.var "i"))])
              (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 10#64])) =
            ExtVal.bool (decide (Int.ofNat (rs1.getD (0 + d) 0 - rs2.getD (0 + d) 0).natAbs ≤ 10)) := by
        intro d hd
        simp only [Nat.zero_add]
        let envI := envH.bind "i" (ExtVal.u64 (BitVec.ofNat 64 d))
        have hd2 : d < rs2.length := by omega
        have hdNat : (BitVec.ofNat 64 d).toNat = d := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hg1 : (rs1.map (ExtVal.fixed 1000))[d]? = some (ExtVal.fixed 1000 (rs1[d]'hd)) := by
          rw [List.getElem?_map, List.getElem?_eq_getElem hd]; rfl
        have hg2 : (rs2.map (ExtVal.fixed 1000))[d]? = some (ExtVal.fixed 1000 (rs2[d]'hd2)) := by
          rw [List.getElem?_map, List.getElem?_eq_getElem hd2]; rfl
        have hd1 : rs1.getD d 0 = rs1[d]'hd := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd]; rfl
        have hd2' : rs2.getD d 0 = rs2[d]'hd2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd2]; rfl
        have hf1 : envI.lookup "run1.features" =
            some (ExtVal.arr (rs1.map (ExtVal.fixed 1000))) := by
          simpa [envI, ExtEnv.lookup, ExtEnv.bind, lookupStr] using hluF1
        have hf2 : envI.lookup "run2.features" =
            some (ExtVal.arr (rs2.map (ExtVal.fixed 1000))) := by
          simpa [envI, ExtEnv.lookup, ExtEnv.bind, lookupStr] using hluF2
        have hhf1 : evalExtExpr 249 envI (ExtExpr.hyperField "run1" "features") =
            ExtVal.arr (rs1.map (ExtVal.fixed 1000)) := by
          change (envI.lookup "run1.features").getD ExtVal.err = _; rw [hf1]; rfl
        have hhf2 : evalExtExpr 249 envI (ExtExpr.hyperField "run2" "features") =
            ExtVal.arr (rs2.map (ExtVal.fixed 1000)) := by
          change (envI.lookup "run2.features").getD ExtVal.err = _; rw [hf2]; rfl
        have hivar : evalExtExpr 249 envI (ExtExpr.var "i") = ExtVal.u64 (BitVec.ofNat 64 d) := by
          simp [evalExtExpr, envI, ExtEnv.lookup, ExtEnv.bind, lookupStr]
        have hidx1 : evalExtExpr 250 envI
            (ExtExpr.index (ExtExpr.hyperField "run1" "features") (ExtExpr.var "i")) =
            ExtVal.fixed 1000 (rs1[d]'hd) := by
          unfold evalExtExpr; rw [hhf1, hivar]; simp [extValToNat?, hdNat, hg1]
        have hidx2 : evalExtExpr 250 envI
            (ExtExpr.index (ExtExpr.hyperField "run2" "features") (ExtExpr.var "i")) =
            ExtVal.fixed 1000 (rs2[d]'hd2) := by
          unfold evalExtExpr; rw [hhf2, hivar]; simp [extValToNat?, hdNat, hg2]
        have hsub : evalExtExpr 251 envI
            (ExtExpr.binOp ExtBinOp.sub
              (ExtExpr.index (ExtExpr.hyperField "run1" "features") (ExtExpr.var "i"))
              (ExtExpr.index (ExtExpr.hyperField "run2" "features") (ExtExpr.var "i"))) =
            ExtVal.fixed 1000 (rs1[d]'hd - rs2[d]'hd2) := by
          change extEvalArithBit ExtBinOp.sub (evalExtExpr 250 envI _) (evalExtExpr 250 envI _) = _
          rw [hidx1, hidx2]; rfl
        have habs : evalExtExpr 252 envI
            (ExtExpr.call "abs"
              [ExtExpr.binOp ExtBinOp.sub
                (ExtExpr.index (ExtExpr.hyperField "run1" "features") (ExtExpr.var "i"))
                (ExtExpr.index (ExtExpr.hyperField "run2" "features") (ExtExpr.var "i"))]) =
            ExtVal.fixed 1000 (Int.ofNat (rs1[d]'hd - rs2[d]'hd2).natAbs) :=
          eval_call_abs_fixed 251 envI rfl _ 1000 _ hsub
        have hten : evalExtExpr 252 envI
            (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 10#64]) = ExtVal.fixed 0 10 := rfl
        change extValOrd ExtBinOp.le (evalExtExpr 252 envI _) (evalExtExpr 252 envI _) = _
        rw [habs, hten, hd1, hd2']; rfl
      apply Eq.trans (forallRange_ho_elim_iff _ (fun _ _ => rfl) (fun _ _ _ => rfl) _
        (fun j => decide (Int.ofNat (rs1.getD j 0 - rs2.getD j 0).natAbs ≤ 10))
        rs1.length 0 hbody)
      simp only [Nat.zero_add, decide_eq_true_eq]
    rw [hforEval]
    by_cases hpert : ∀ d, d < rs1.length → Int.ofNat (rs1.getD d 0 - rs2.getD d 0).natAbs ≤ 10
    · rw [decide_eq_true hpert]
      -- Evaluate consequent: abs(run1.score - run2.score) <= fixed_raw(50)
      have hdiff : ∀ (i : Nat) (h1 : i < rs1.length) (h2 : i < rs2.length),
          -10 ≤ rs1[i]'h1 - rs2[i]'h2 ∧ rs1[i]'h1 - rs2[i]'h2 ≤ 10 := by
        intro i h1 h2
        have h := hpert i h1
        have hd1 : rs1.getD i 0 = rs1[i]'h1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
        have hd2 : rs2.getD i 0 = rs2[i]'h2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
        rw [hd1, hd2] at h
        have hna : (rs1[i]'h1 - rs2[i]'h2).natAbs ≤ 10 := Int.ofNat_le.mp h
        omega
      have hlip := scoreOf_lipschitz rs1 rs2 hlenEq hmax1 hdiff
      have hna50 : (scoreOf rs1 - scoreOf rs2).natAbs ≤ 50 := by omega
      have hlipNat : Int.ofNat (scoreOf rs1 - scoreOf rs2).natAbs ≤ 50 := Int.ofNat_le.mpr hna50
      have hsubS : evalExtExpr 253 envH
          (ExtExpr.binOp ExtBinOp.sub (ExtExpr.hyperField "run1" "score") (ExtExpr.hyperField "run2" "score")) =
          ExtVal.fixed 1000 (scoreOf rs1 - scoreOf rs2) := by
        simp [evalExtExpr, hluS1, hluS2, extEvalArithBit]
      have habsS : evalExtExpr 254 envH
          (ExtExpr.call "abs"
            [ExtExpr.binOp ExtBinOp.sub (ExtExpr.hyperField "run1" "score") (ExtExpr.hyperField "run2" "score")]) =
          ExtVal.fixed 1000 (Int.ofNat (scoreOf rs1 - scoreOf rs2).natAbs) :=
        eval_call_abs_fixed 253 envH rfl _ 1000 _ hsubS
      have h50 : evalExtExpr 254 envH (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 50#64]) = ExtVal.fixed 0 50 := rfl
      have hconseq : evalExtExpr 255 envH
          (ExtExpr.binOp ExtBinOp.le
            (ExtExpr.call "abs"
              [ExtExpr.binOp ExtBinOp.sub (ExtExpr.hyperField "run1" "score") (ExtExpr.hyperField "run2" "score")])
            (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 50#64])) = ExtVal.bool true := by
        change extValOrd ExtBinOp.le (evalExtExpr 254 envH _) (evalExtExpr 254 envH _) = _
        rw [habsS, h50]
        unfold extValOrd
        simp only [show ((1000 == 0 || 1000 == 0 || 0 == 0) = true) by decide, ↓reduceIte]
        rw [decide_eq_true hlipNat]
      rw [hconseq]
    · rw [decide_eq_false hpert]
  · have hbvNe : (BitVec.ofNat 64 rs1.length == BitVec.ofNat 64 rs2.length) = false := by
      apply beq_false_of_ne
      intro h
      have ht := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at ht
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
      exact hlenEq ht
    rw [hbvNe]

/-! ## 9. Top-Level Helper Proofs -/

private theorem mlScorer_total_correct_aux :
    WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec targetSpec candidateWords candidateCostBound := by
  refine totalCorrectExtSpec_pure_of_noSeed (by decide) (by decide) rfl candidateWords_noSeed mlScorer_hyper_holds ?_
  intro inp hdom
  obtain ⟨rs, rfl, hmin, hmax, hb⟩ := extract_domain_features inp hdom
  have henc : extPureEncodeInputs targetPure [ExtVal.arr (rs.map (ExtVal.fixed 1000))] =
      (BitVec.ofNat 64 rs.length :: rs.map (BitVec.ofInt 64), [BitVec.ofNat 64 rs.length]) := by
    simp only [extPureEncodeInputs, extPureEncodeInputs.go, isExtMemoryArgType, isExtSingleScalarType,
               EXT_TYPE_FUEL, Bool.not_false, ↓reduceIte, ExtType.unwrapGraded, encode_fixed_list,
               List.length_map, List.append_nil]
  have hmemLen : (extPureEncodeInputs targetPure [ExtVal.arr (rs.map (ExtVal.fixed 1000))]).1.length ≤ EXT_IN_MAX_WORDS := by
    rw [henc]; unfold EXT_IN_MAX_WORDS; simp; omega
  have hmetaLen : (extPureEncodeInputs targetPure [ExtVal.arr (rs.map (ExtVal.fixed 1000))]).2.length ≤ 5 := by
    rw [henc]; simp
  refine ⟨hmemLen, hmetaLen, ?_⟩
  obtain ⟨steps, s', hrun, hpc, hcost, hdec⟩ := mlScorer_rv64_exec rs hmin hmax hb
  have hsz : extPureInputSize targetPure [ExtVal.arr (rs.map (ExtVal.fixed 1000))] = rs.length := by
    unfold extPureInputSize extPureInputSize.go
    simp [ExtType.unwrapGraded]
  refine ⟨steps, s', [ExtVal.fixed 1000 (scoreOf rs), ExtVal.u64 (decisionOf rs)], hrun, hpc, ?_, hdec, ?_⟩
  · rw [hsz]; exact hcost
  · exact mlScorer_ensures_hold rs

private theorem mlScorer_budget_ok_aux :
    WrelaCore.Constitution.ExtendedSpec.WithinBudgetExtSpec targetSpec targetDeploy candidateCostBound := by
  refine ⟨by decide, by decide, by decide, ?_, trivial, trivial, trivial, trivial, trivial, trivial⟩
  intro n hlo hhi
  have h10 : (1 == 0) = false := rfl
  simp only [candidateCostBound, CostBound.totalSteps, CostBound.eval, CostVec.total,
             AxisBound.eval, BudgetExpr.eval, ceilDiv, h10, Bool.false_eq_true, ↓reduceIte]
  omega

private theorem mlScorer_non_vacuous_aux :
    WrelaCore.Constitution.ExtendedSpec.NonVacuousExt targetSpec := by
  have hdom0 : extPureDomain targetPure [ExtVal.arr [ExtVal.fixed 1000 0]] := by
    constructor
    · decide
    constructor
    · intro _ h; nomatch h
    constructor
    · refine ⟨rfl, fun i hi _ => ?_⟩
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; rfl
    · intro req hreq
      simp only [List.mem_singleton] at hreq
      subst hreq
      change evalExtExpr 256 (extPureEnv targetPure [ExtVal.arr [ExtVal.fixed 1000 0]] [] none) _ = ExtVal.bool true
      rfl
  have htot : ∀ inp, extDeclsMatchVals targetPure.structs targetPure.enums targetPure.inputs inp →
      ∀ req ∈ targetPure.requires, evalExtPredTotal (extPureEnv targetPure inp [] none) req := by
    intro inp ⟨hlen, hty⟩ req hreq
    simp only [List.mem_singleton] at hreq; subst hreq
    match inp with
    | [v0] =>
      have hv0 := hty 0 (by decide) (by simp)
      cases v0 with
      | arr xs =>
        have hv0' : (decide (1 ≤ xs.length ∧ xs.length ≤ 64) &&
            xs.all (fun x => ExtVal.hasTypeBool [] [] 31 x (ExtType.fixed 1000))) = true := by
          simpa [ExtVal.hasType, EXT_TYPE_FUEL, ExtVal.hasTypeBool] using hv0
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hv0'
        obtain ⟨⟨_, hmax⟩, hall⟩ := hv0'
        obtain ⟨rs, rfl⟩ := fixed_list_of_all_hasType xs hall
        simp only [List.length_map] at hmax
        have hev := req_eval_bool rs hmax
        unfold evalExtPredTotal
        cases hb : decide (∀ d, d < rs.length →
            (decide (-10000 ≤ rs.getD (0 + d) 0) && decide (rs.getD (0 + d) 0 ≤ 10000)) = true) with
        | true =>
          apply Or.inl
          change evalExtExpr 256 _ _ = ExtVal.bool true
          rw [hev, hb]
        | false =>
          apply Or.inr
          change evalExtExpr 256 _ _ = ExtVal.bool false
          rw [hev, hb]
      | _ => unfold ExtVal.hasType EXT_TYPE_FUEL ExtVal.hasTypeBool at hv0; simp at hv0
    | [] | _ :: _ :: _ => simp at hlen
  refine ⟨by decide, by decide, htot, ?_, ?_⟩
  · exact ⟨[ExtVal.arr [ExtVal.fixed 1000 0]], none,
      [ExtVal.fixed 1000 (scoreOf [0]), ExtVal.u64 (decisionOf [0])],
      rfl, hdom0, mlScorer_ensures_hold [0]⟩
  · refine ⟨[ExtVal.arr [ExtVal.fixed 1000 0]], none,
      [ExtVal.fixed 1000 500, ExtVal.u64 0#64],
      rfl, hdom0, ⟨rfl, fun i hi _ => ?_⟩, ?_⟩
    · have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi2 with rfl | rfl <;> rfl
    · intro ⟨_, hens⟩
      have h3 := hens _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      let envB := extPureEnv targetPure [ExtVal.arr [ExtVal.fixed 1000 0]] [ExtVal.fixed 1000 500, ExtVal.u64 0#64] none
      have hdecV : evalExtExpr 254 envB (ExtExpr.var "decision") = ExtVal.u64 0#64 := rfl
      have hscV : evalExtExpr 254 envB (ExtExpr.var "score") = ExtVal.fixed 1000 500 := rfl
      have h500V : evalExtExpr 254 envB (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 500#64]) = ExtVal.fixed 0 500 := rfl
      change (match (match extValEqAux 32 (evalExtExpr 254 envB (ExtExpr.var "decision"))
                        (evalExtExpr 254 envB (ExtExpr.u64Lit 1#64)) with
                      | some b => ExtVal.bool b | none => ExtVal.err),
                    extValOrd ExtBinOp.ge (evalExtExpr 254 envB (ExtExpr.var "score"))
                      (evalExtExpr 254 envB (ExtExpr.call "fixed_raw" [ExtExpr.u64Lit 500#64])) with
              | ExtVal.bool a, ExtVal.bool b => ExtVal.bool (a == b)
              | _, _ => ExtVal.err) = ExtVal.bool true at h3
      rw [hdecV, hscV, h500V] at h3
      simp [evalExtExpr, extValEqAux, extValOrd] at h3

end MlScorerProof

theorem candidate_total_correct :
WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec (WrelaCore.Constitution.ExtendedSpec.ExtSpec.pure { name := "ml_scorer", params := [], structs := [], enums := [], defs := [], vocabs := [], inputs := [⟨"features", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 1000) 1 64)⟩], outputs := [⟨"score", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 1000)⟩, ⟨"decision", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩], entropies := [], requires := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "features")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "features") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.i64Lit (-10000 : Int))])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "features") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 10000#64)]))))], ensures := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "score") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "score") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1000#64)]))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "decision") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.iff (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "decision") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "score") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 500#64)])))], tie := WrelaCore.Semantics.TiePolicy.any, hypers := [{ run1 := "run1", run2 := "run2", body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "features")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "features"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "features")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "features") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "features") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 10#64)])))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "score") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "score"))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 50#64)]))) }] }) candidateWords candidateCostBound :=
  MlScorerProof.mlScorer_total_correct_aux

theorem candidate_budget_ok :
WrelaCore.Constitution.ExtendedSpec.WithinBudgetExtSpec (WrelaCore.Constitution.ExtendedSpec.ExtSpec.pure { name := "ml_scorer", params := [], structs := [], enums := [], defs := [], vocabs := [], inputs := [⟨"features", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 1000) 1 64)⟩], outputs := [⟨"score", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 1000)⟩, ⟨"decision", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩], entropies := [], requires := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "features")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "features") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.i64Lit (-10000 : Int))])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "features") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 10000#64)]))))], ensures := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "score") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "score") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1000#64)]))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "decision") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.iff (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "decision") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "score") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 500#64)])))], tie := WrelaCore.Semantics.TiePolicy.any, hypers := [{ run1 := "run1", run2 := "run2", body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "features")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "features"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "features")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "features") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "features") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 10#64)])))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "score") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "score"))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 50#64)]))) }] }) ({ stepBudget := { linNum := 32, linDen := 1, logMul := 0, quadMul := 0, constVal := 128 }, maxEffects := 0, streamWithinSteps := none, encodeStepBudget := none, decodeStepBudget := none, expectedStepsNum := none, expectedStepsDen := none, expectedStepBudget := none }) candidateCostBound :=
  MlScorerProof.mlScorer_budget_ok_aux

theorem spec_non_vacuous :
WrelaCore.Constitution.ExtendedSpec.NonVacuousExt (WrelaCore.Constitution.ExtendedSpec.ExtSpec.pure { name := "ml_scorer", params := [], structs := [], enums := [], defs := [], vocabs := [], inputs := [⟨"features", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 1000) 1 64)⟩], outputs := [⟨"score", (WrelaCore.Constitution.ExtendedSpec.ExtType.fixed 1000)⟩, ⟨"decision", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩], entropies := [], requires := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "features")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "features") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.i64Lit (-10000 : Int))])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "features") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 10000#64)]))))], ensures := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "score") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)])) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "score") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1000#64)]))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "decision") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.iff (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "decision") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "score") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 500#64)])))], tie := WrelaCore.Semantics.TiePolicy.any, hypers := [{ run1 := "run1", run2 := "run2", body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "features")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "features"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "features")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "features") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "features") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 10#64)])))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "score") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "score"))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "fixed_raw" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 50#64)]))) }] }) :=
  MlScorerProof.mlScorer_non_vacuous_aux
