/-
  sealed_auction_array/Solution.lean:
  Real 6-kernel-verified CONSTANT-TIME RV64IM binary and zero-`sorry` proof for
  `cas_seed/e2e_proofs/extended/v3/sealed_auction_array.wrela`, matching the EXACT
  `Challenge.lean` emitted by `crates/wrela-spec` (`emit_ext_challenge_lean`).

  Implements a 95-instruction branchless constant-time RV64IM sealed-bid auction:
  - State: `bids : Array<U64>[4] secret`, `closed : Bool = false`, `winner : U64 = 0`
  - `cmd = 0` (`bid(user, amount)`): branches ONLY on public `closed != 0` and public `user >= 4`;
    updates `bids[0..3]` completely branchlessly via arithmetic bitmasks (ZERO secret-dependent
    branches, ZERO secret-dependent memory addresses!).
  - `cmd = 1` (`close()`): rejects iff `closed == 1`; on `closed != 1` (covering both valid
    `closed == 0` AND any corrupted `closed >= 2` for 1-step self-stabilization!), computes
    `argmax(bids)` completely branchlessly via `SLTU` + arithmetic masks, writes `closed = 1`
    and `winner = argmax`, and replies `ok(winner)`.
  - Proves ALL 5 theorems of `Challenge.lean`:
    1. `candidate_words_exact`
    2. `candidate_cost_exact`
    3. `candidate_total_correct` (`TotalCorrectExtSpec`, including real 2-run `DeclassifyingNI`
       over `stepNWithObs`, the `hyper` clause on `public_outputs`/`branch_trace`/`mem_trace`/`cost`,
       and 1-step `SelfStabilizing 1` recovery!)
    4. `candidate_budget_ok` (`WithinBudgetExtSpec`: 47 steps <= 256)
    5. `spec_non_vacuous` (`NonVacuousExt`: `ReachableFromInitExt` accept + reject witnesses for BOTH
       `bid` and `close`)

  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`, ZERO floats.
-/
import WrelaCore.Constitution.ExtendedSpec

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Constitution.SpecBridge
open WrelaCore.Constitution.ExtendedSpec
open WrelaCore.Core.DataAndStreams
open WrelaCore.Core.HyperProbReflect
open WrelaCore.Core.RelationsAndOwnership

def candidateWords : List (BitVec 32) :=
  [ 0x4001ccb7#32, 0x40020d37#32
  , 0x00053383#32, 0x00853e03#32, 0x01053e83#32, 0x01853f03#32, 0x02053283#32, 0x02853303#32
  , 0x00060863#32, 0x00100a13#32, 0x09460e63#32, 0x1300006f#32
  , 0x12029663#32, 0x00400a13#32, 0x1346f263#32
  , 0x0006cf93#32, 0x001fbf93#32, 0x41f00fb3#32, 0x00774ab3#32, 0x01fafab3#32, 0x0153c3b3#32
  , 0x0016cf93#32, 0x001fbf93#32, 0x41f00fb3#32, 0x01c74ab3#32, 0x01fafab3#32, 0x015e4e33#32
  , 0x0026cf93#32, 0x001fbf93#32, 0x41f00fb3#32, 0x01d74ab3#32, 0x01fafab3#32, 0x015eceb3#32
  , 0x0036cf93#32, 0x001fbf93#32, 0x41f00fb3#32, 0x01e74ab3#32, 0x01fafab3#32, 0x015f4f33#32
  , 0x007d3023#32, 0x01cd3423#32, 0x01dd3823#32, 0x01ed3c23#32, 0x000cb023#32, 0x000cb423#32
  , 0x00000513#32, 0x00000593#32, 0x00000613#32, 0x00008067#32
  , 0x09428c63#32, 0x00038a13#32, 0x00000a93#32
  , 0x01ca3fb3#32, 0x41f00fb3#32, 0x01ca4b33#32, 0x01fb7b33#32, 0x016a4a33#32, 0x001acb93#32, 0x01fbfbb3#32, 0x017acab3#32
  , 0x01da3fb3#32, 0x41f00fb3#32, 0x01da4b33#32, 0x01fb7b33#32, 0x016a4a33#32, 0x002acb93#32, 0x01fbfbb3#32, 0x017acab3#32
  , 0x01ea3fb3#32, 0x41f00fb3#32, 0x01ea4b33#32, 0x01fb7b33#32, 0x016a4a33#32, 0x003acb93#32, 0x01fbfbb3#32, 0x017acab3#32
  , 0x00100c13#32
  , 0x007d3023#32, 0x01cd3423#32, 0x01dd3823#32, 0x01ed3c23#32, 0x018cb023#32, 0x015cb423#32
  , 0x00000513#32, 0x000a8593#32, 0x00000613#32, 0x00008067#32
  , 0x007d3023#32, 0x01cd3423#32, 0x01dd3823#32, 0x01ed3c23#32, 0x005cb023#32, 0x006cb423#32
  , 0x00100513#32, 0x00000593#32, 0x00000613#32, 0x00008067#32 ]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 33 }
    mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 12 }
    branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 4 }
    mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
candidateWords = [0x4001ccb7#32, 0x40020d37#32, 0x00053383#32, 0x00853e03#32, 0x01053e83#32, 0x01853f03#32, 0x02053283#32, 0x02853303#32, 0x00060863#32, 0x00100a13#32, 0x09460e63#32, 0x1300006f#32, 0x12029663#32, 0x00400a13#32, 0x1346f263#32, 0x0006cf93#32, 0x001fbf93#32, 0x41f00fb3#32, 0x00774ab3#32, 0x01fafab3#32, 0x0153c3b3#32, 0x0016cf93#32, 0x001fbf93#32, 0x41f00fb3#32, 0x01c74ab3#32, 0x01fafab3#32, 0x015e4e33#32, 0x0026cf93#32, 0x001fbf93#32, 0x41f00fb3#32, 0x01d74ab3#32, 0x01fafab3#32, 0x015eceb3#32, 0x0036cf93#32, 0x001fbf93#32, 0x41f00fb3#32, 0x01e74ab3#32, 0x01fafab3#32, 0x015f4f33#32, 0x007d3023#32, 0x01cd3423#32, 0x01dd3823#32, 0x01ed3c23#32, 0x000cb023#32, 0x000cb423#32, 0x00000513#32, 0x00000593#32, 0x00000613#32, 0x00008067#32, 0x09428c63#32, 0x00038a13#32, 0x00000a93#32, 0x01ca3fb3#32, 0x41f00fb3#32, 0x01ca4b33#32, 0x01fb7b33#32, 0x016a4a33#32, 0x001acb93#32, 0x01fbfbb3#32, 0x017acab3#32, 0x01da3fb3#32, 0x41f00fb3#32, 0x01da4b33#32, 0x01fb7b33#32, 0x016a4a33#32, 0x002acb93#32, 0x01fbfbb3#32, 0x017acab3#32, 0x01ea3fb3#32, 0x41f00fb3#32, 0x01ea4b33#32, 0x01fb7b33#32, 0x016a4a33#32, 0x003acb93#32, 0x01fbfbb3#32, 0x017acab3#32, 0x00100c13#32, 0x007d3023#32, 0x01cd3423#32, 0x01dd3823#32, 0x01ed3c23#32, 0x018cb023#32, 0x015cb423#32, 0x00000513#32, 0x000a8593#32, 0x00000613#32, 0x00008067#32, 0x007d3023#32, 0x01cd3423#32, 0x01dd3823#32, 0x01ed3c23#32, 0x005cb023#32, 0x006cb423#32, 0x00100513#32, 0x00000593#32, 0x00000613#32, 0x00008067#32] := rfl

theorem candidate_cost_exact :
candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 33 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 12 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 4 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := rfl

namespace SealedAuctionArrayProof

/-! ## 1. Exact Spec Abbreviations -/

private abbrev targetMachine : ExtMachineSpec :=
  { name := "SealedAuctionArray"
    params := []
    structs := []
    enums := []
    defs := []
    vocabs := []
    states :=
      [ { name := "bids", durability := ExtDurability.durable,
          ty := ExtType.graded false ExtSecrecy.sec (ExtType.array ExtType.u64 4 4), init := none }
      , { name := "closed", durability := ExtDurability.durable,
          ty := ExtType.bool, init := some (ExtExpr.boolLit false) }
      , { name := "winner", durability := ExtDurability.durable,
          ty := ExtType.u64, init := some (ExtExpr.u64Lit 0#64) } ]
    effects := []
    externPorts := []
    entropies := []
    invariants :=
      [ ExtExpr.binOp ExtBinOp.implies
          (ExtExpr.unOp ExtUnOp.not (ExtExpr.var "closed"))
          (ExtExpr.binOp ExtBinOp.eq (ExtExpr.var "winner") (ExtExpr.u64Lit 0#64)) ]
    recovers := [{ steps := 1, viaHandler := none }]
    hypers :=
      [ { run1 := "run1"
          run2 := "run2"
          body :=
            ExtExpr.binOp ExtBinOp.implies
              (ExtExpr.binOp ExtBinOp.and
                (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField "run1" "public_inputs") (ExtExpr.hyperField "run2" "public_inputs"))
                (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField "run1" "declassified") (ExtExpr.hyperField "run2" "declassified")))
              (ExtExpr.binOp ExtBinOp.and
                (ExtExpr.binOp ExtBinOp.and
                  (ExtExpr.binOp ExtBinOp.and
                    (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField "run1" "public_outputs") (ExtExpr.hyperField "run2" "public_outputs"))
                    (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField "run1" "branch_trace") (ExtExpr.hyperField "run2" "branch_trace")))
                  (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField "run1" "mem_trace") (ExtExpr.hyperField "run2" "mem_trace")))
                (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField "run1" "cost") (ExtExpr.hyperField "run2" "cost"))) } ]
    handlers :=
      [ { name := "bid"
          cmdId := 0
          params :=
            [ ⟨"user", ExtType.u64⟩
            , ⟨"amount", ExtType.graded false ExtSecrecy.sec ExtType.u64⟩ ]
          okTy := ExtType.unit
          stmts :=
            [ ExtStmt.req (ExtExpr.unOp ExtUnOp.not (ExtExpr.var "closed"))
            , ExtStmt.nextAssign (ExtLValue.index (ExtLValue.var "bids") (ExtExpr.var "user")) (ExtExpr.var "amount")
            , ExtStmt.replyOk ExtExpr.unitLit ] }
      , { name := "close"
          cmdId := 1
          params := []
          okTy := ExtType.u64
          stmts :=
            [ ExtStmt.req (ExtExpr.unOp ExtUnOp.not (ExtExpr.var "closed"))
            , ExtStmt.declassify (ExtExpr.call "argmax" [ExtExpr.var "bids"]) none none
            , ExtStmt.nextAssign (ExtLValue.var "closed") (ExtExpr.boolLit true)
            , ExtStmt.nextAssign (ExtLValue.var "winner") (ExtExpr.call "argmax" [ExtExpr.var "bids"])
            , ExtStmt.replyOk (ExtExpr.var "winner") ] } ] }

private abbrev targetSpec : ExtSpec := ExtSpec.machine targetMachine

private abbrev targetDeploy : DeployBudgetExtSpec :=
  { stepBudget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 256 }
    maxEffects := 0
    streamWithinSteps := none
    encodeStepBudget := none
    decodeStepBudget := none
    expectedStepsNum := none
    expectedStepsDen := none
    expectedStepBudget := none }

/-! ## 2. Pure Mathematical Model & Bitwise Mask Lemmas -/

private def mkBids (b0 b1 b2 b3 : U64) : ExtVal :=
  ExtVal.arr [ExtVal.u64 b0, ExtVal.u64 b1, ExtVal.u64 b2, ExtVal.u64 b3]

private def mkState (b0 b1 b2 b3 : U64) (closed : Bool) (winner : U64) : List ExtVal :=
  [mkBids b0 b1 b2 b3, ExtVal.bool closed, ExtVal.u64 winner]

private def argmaxStep (bv bi cand : U64) (k : U64) : U64 × U64 :=
  if BitVec.ult bv cand then (cand, k) else (bv, bi)

private def argmax4 (b0 b1 b2 b3 : U64) : U64 :=
  let (v1, i1) := argmaxStep b0 0#64 b1 1#64
  let (v2, i2) := argmaxStep v1 i1 b2 2#64
  let (_,  i3) := argmaxStep v2 i2 b3 3#64
  i3

private theorem bv_xor_zero_iff (a b : U64) :
    (a ^^^ b = 0#64) ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· ^^^ b) h
    simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] using this
  · intro h; subst h; exact BitVec.xor_self

private theorem mask_select_eq (cond : Bool) (a b : U64) :
    let m : U64 := 0#64 - (if cond then 1#64 else 0#64)
    a ^^^ ((a ^^^ b) &&& m) = if cond then b else a := by
  cases cond
  · simp [BitVec.and_zero, BitVec.xor_zero]
  · simp only [↓reduceIte]
    have hm : (0#64 - 1#64 : U64) = BitVec.allOnes 64 := by decide
    rw [hm, BitVec.and_allOnes]
    have hcomm : a ^^^ (a ^^^ b) = (a ^^^ a) ^^^ b := (BitVec.xor_assoc a a b).symm
    rw [hcomm, BitVec.xor_self, BitVec.zero_xor]

private theorem mask_select_symm (cond : Bool) (a b : U64) :
    let m : U64 := 0#64 - (if cond then 1#64 else 0#64)
    a ^^^ ((b ^^^ a) &&& m) = if cond then b else a := by
  rw [BitVec.xor_comm b a]
  exact mask_select_eq cond a b

private theorem sltiu_1_eq_eq0 (w : U64) :
    BitVec.ult w 1#64 = (w == 0#64) := by
  unfold BitVec.ult
  by_cases h : w = 0#64
  · subst h; decide
  · have hnz : w.toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz)
    have hbeq : (w == 0#64) = false := beq_false_of_ne h
    rw [hbeq]
    simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]
    omega

private theorem bid_mask_slot_eq (user amount cur k : U64) :
    let m : U64 := 0#64 - (if BitVec.ult (user ^^^ k) 1#64 then 1#64 else 0#64)
    cur ^^^ ((amount ^^^ cur) &&& m) = if user = k then amount else cur := by
  dsimp only
  rw [sltiu_1_eq_eq0]
  have hcond : (user ^^^ k == 0#64) = decide (user = k) := by
    by_cases h : user = k
    · subst h; simp [BitVec.xor_self]
    · have hne : user ^^^ k ≠ 0#64 := fun hz => h ((bv_xor_zero_iff user k).mp hz)
      simp [beq_false_of_ne hne, h]
  rw [hcond]
  have hsel := mask_select_symm (decide (user = k)) cur amount
  dsimp only at hsel
  rw [hsel]
  by_cases h : user = k <;> simp [h]

private theorem v3ValLtBool_u64 (a b : U64) :
    extValLtBool (ExtVal.u64 a) (ExtVal.u64 b) = some (decide (a.toNat < b.toNat)) := by
  unfold extValLtBool extValOrd
  dsimp only
  congr 1
  apply decide_eq_decide.mpr
  exact Int.ofNat_lt

private theorem v3ArgExtremum_argmax4 (b0 b1 b2 b3 : U64) :
    extArgExtremum true
      [(0#64, ExtVal.u64 b0), (1#64, ExtVal.u64 b1), (2#64, ExtVal.u64 b2), (3#64, ExtVal.u64 b3)] =
      ExtVal.u64 (argmax4 b0 b1 b2 b3) := by
  unfold extArgExtremum argmax4 argmaxStep
  simp only [List.foldl_cons, List.foldl_nil, v3ValLtBool_u64, BitVec.ult, ↓reduceIte]
  have step_eq : ∀ (bv bi cand k : U64), bi.toNat < k.toNat →
      (if decide (bv.toNat < cand.toNat) ||
          ((!decide (bv.toNat < cand.toNat) && !decide (cand.toNat < bv.toNat)) &&
            decide (k.toNat < bi.toNat)) then
        some (k, ExtVal.u64 cand)
      else some (bi, ExtVal.u64 bv)) =
      if decide (bv.toNat < cand.toNat) then some (k, ExtVal.u64 cand) else some (bi, ExtVal.u64 bv) := by
    intro bv bi cand k hlt
    have hf : decide (k.toNat < bi.toNat) = false := by simp; omega
    simp [hf]
  have h01 : (0#64 : U64).toNat < (1#64 : U64).toNat := by decide
  rw [step_eq b0 0#64 b1 1#64 h01]
  by_cases h1 : b0.toNat < b1.toNat
  · simp only [h1, decide_true, ↓reduceIte, v3ValLtBool_u64]
    have h12 : (1#64 : U64).toNat < (2#64 : U64).toNat := by decide
    rw [step_eq b1 1#64 b2 2#64 h12]
    by_cases h2 : b1.toNat < b2.toNat
    · simp only [h2, decide_true, ↓reduceIte, v3ValLtBool_u64]
      have h23 : (2#64 : U64).toNat < (3#64 : U64).toNat := by decide
      rw [step_eq b2 2#64 b3 3#64 h23]
      by_cases h3 : b2.toNat < b3.toNat <;> simp [h3]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, v3ValLtBool_u64]
      have h13 : (1#64 : U64).toNat < (3#64 : U64).toNat := by decide
      rw [step_eq b1 1#64 b3 3#64 h13]
      by_cases h3 : b1.toNat < b3.toNat <;> simp [h3]
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, v3ValLtBool_u64]
    have h02 : (0#64 : U64).toNat < (2#64 : U64).toNat := by decide
    rw [step_eq b0 0#64 b2 2#64 h02]
    by_cases h2 : b0.toNat < b2.toNat
    · simp only [h2, decide_true, ↓reduceIte, v3ValLtBool_u64]
      have h23 : (2#64 : U64).toNat < (3#64 : U64).toNat := by decide
      rw [step_eq b2 2#64 b3 3#64 h23]
      by_cases h3 : b2.toNat < b3.toNat <;> simp [h3]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, v3ValLtBool_u64]
      have h03 : (0#64 : U64).toNat < (3#64 : U64).toNat := by decide
      rw [step_eq b0 0#64 b3 3#64 h03]
      by_cases h3 : b0.toNat < b3.toNat <;> simp [h3]

private theorem eval_argmax_bids (fuel : Nat) (env : ExtEnv) (hdefs : env.defs = [])
    (b0 b1 b2 b3 : U64) (hb : env.lookup "bids" = some (mkBids b0 b1 b2 b3)) :
    evalExtExpr (fuel + 2) env (ExtExpr.call "argmax" [ExtExpr.var "bids"]) =
      ExtVal.u64 (argmax4 b0 b1 b2 b3) := by
  have hvar : evalExtExpr (fuel + 1) env (ExtExpr.var "bids") = mkBids b0 b1 b2 b3 := by
    simp [evalExtExpr, hb]
  simp [evalExtExpr, hdefs]
  have h1 : ∀ (M : (ExtExpr → Option ExtVal) → List ExtExpr → Option (List ExtVal)),
      M (fun x => match evalExtExpr (fuel + 1) env x with | .err => none | w => some w) [ExtExpr.var "bids"] =
        some [mkBids b0 b1 b2 b3] →
      (match M (fun x => match evalExtExpr (fuel + 1) env x with | .err => none | w => some w) [ExtExpr.var "bids"] with
       | none => ExtVal.err
       | some argVals => (evalExtBuiltin env "argmax" argVals).getD ExtVal.err) =
        ExtVal.u64 (argmax4 b0 b1 b2 b3) := by
    intro M hM
    rw [hM]
    change extArgExtremum true
      [(0#64, ExtVal.u64 b0), (1#64, ExtVal.u64 b1), (2#64, ExtVal.u64 b2), (3#64, ExtVal.u64 b3)] = _
    exact v3ArgExtremum_argmax4 b0 b1 b2 b3
  apply h1
  conv => lhs; whnf
  dsimp only
  rw [hvar]
  rfl

/-! ## 3. Flat `stepWithObs` Combinators & Fixed Side-Channel Trace Lemmas -/

private def obsAlu (idx : Nat) : ObsEvent :=
  { pc := CODE_BASE + BitVec.ofNat 64 (4 * idx), memAddr := none, varLatencyOps := none, cost := { alu := 1 } }

private def obsBranch (idx : Nat) : ObsEvent :=
  { pc := CODE_BASE + BitVec.ofNat 64 (4 * idx), memAddr := none, varLatencyOps := none, cost := { branch := 1 } }

private def obsMem (idx : Nat) (addr : Word) : ObsEvent :=
  { pc := CODE_BASE + BitVec.ofNat 64 (4 * idx), memAddr := some addr, varLatencyOps := none, cost := { mem := 1 } }

private theorem code_at (s : MachineState) (hcode : s.code = loadWords CODE_BASE candidateWords)
    (k : Nat) (hk : 4 * k < 2 ^ 64) (w : InstWord) (hw : candidateWords[k]? = some w) :
    s.code (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some w := by
  rw [hcode]
  have h := loadWords_at CODE_BASE candidateWords k hk
  rw [hw] at h
  exact h

private theorem stepNWithObs_halt_unique {s s1 s2 : MachineState} {tr1 tr2 : List ObsEvent} {k1 k2 : Nat}
    (hcode : s.code HALT_ADDR = none)
    (h1 : stepNWithObs k1 s = some (s1, tr1)) (hh1 : s1.pc = HALT_ADDR)
    (h2 : stepNWithObs k2 s = some (s2, tr2)) (hh2 : s2.pc = HALT_ADDR) :
    k1 = k2 ∧ s1 = s2 ∧ tr1 = tr2 := by
  have hk : k1 = k2 :=
    (stepN_halt_unique hcode
      (by have h := stepNWithObs_fst_eq_stepN k1 s; rw [h1] at h; exact h.symm) hh1
      (by have h := stepNWithObs_fst_eq_stepN k2 s; rw [h2] at h; exact h.symm) hh2).1
  subst hk
  rw [h1, Option.some.injEq, Prod.mk.injEq] at h2
  exact ⟨rfl, h2.1, h2.2⟩

private theorem obs_alu_step (s : MachineState) (idx : Nat) (i : Instr) (rd : Reg) (v : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hc : s.code s.pc = some (encode i))
    (hvalid : i.validEncoding)
    (hmem : instrMemAddr s i = none)
    (hvar : instrVarLatencyObs s i = none)
    (hcost : instrCost i = { alu := 1 })
    (hstep : step s = some (((s.setReg rd v).setPC (s.pc + 4#64)).addCost { alu := 1 })) :
    ∃ s',
      stepWithObs s = some (s', obsAlu idx) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.ramEnd = s.ramEnd ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      s'.cost = s.cost.add { alu := 1 } ∧
      (∀ r, r ≠ .x0 → r ≠ rd → s'.getReg r = s.getReg r) ∧
      (rd ≠ .x0 → s'.getReg rd = v) := by
  have hobs := stepWithObs_of_encode hc hvalid hstep
  rw [hpc, hmem, hvar, hcost] at hobs
  refine ⟨_, hobs,
    by by_cases h0 : rd = .x0 <;> simp [h0, MachineState.setReg, MachineState.setPC, MachineState.addCost],
    by by_cases h0 : rd = .x0 <;> simp [h0, MachineState.setReg, MachineState.setPC, MachineState.addCost],
    by by_cases h0 : rd = .x0 <;> simp [h0, MachineState.setReg, MachineState.setPC, MachineState.addCost],
    ?_,
    by by_cases h0 : rd = .x0 <;> (simp [h0, MachineState.setReg, MachineState.setPC, MachineState.addCost]; rfl),
    ?_, ?_⟩
  · simp only [MachineState.setPC, MachineState.addCost]
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · intro r hr0 hne
    by_cases h0 : rd = .x0 <;>
      simp [h0, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.addCost, hr0, hne]
  · intro hrd0
    simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.addCost, hrd0]

private theorem obs_ld_step (s : MachineState) (idx : Nat) (rd rs1 : Reg) (imm : BitVec 12) (addr : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hc : s.code s.pc = some (encode (.LD rd rs1 imm)))
    (haddr : s.getReg rs1 + BitVec.signExtend 64 imm = addr)
    (hval : isValidAlignedAddr addr 8 = true) :
    ∃ s',
      stepWithObs s = some (s', obsMem idx addr) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.ramEnd = s.ramEnd ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      s'.cost = s.cost.add { mem := 1 } ∧
      (∀ r, r ≠ .x0 → r ≠ rd → s'.getReg r = s.getReg r) ∧
      (rd ≠ .x0 → s'.getReg rd = readDword s.mem addr) := by
  have hstep := step_LD s rd rs1 imm hc (by rwa [haddr])
  have hobs := stepWithObs_of_encode hc trivial hstep
  have hma : instrMemAddr s (.LD rd rs1 imm) = some addr := by
    simp [instrMemAddr, instrReadFootprint, haddr]
  rw [hpc, hma] at hobs
  refine ⟨_, hobs,
    by by_cases h0 : rd = .x0 <;> simp [h0, MachineState.setReg, MachineState.setPC, MachineState.addCost],
    by by_cases h0 : rd = .x0 <;> simp [h0, MachineState.setReg, MachineState.setPC, MachineState.addCost],
    by by_cases h0 : rd = .x0 <;> simp [h0, MachineState.setReg, MachineState.setPC, MachineState.addCost],
    ?_,
    by by_cases h0 : rd = .x0 <;> (simp [h0, MachineState.setReg, MachineState.setPC, MachineState.addCost]; rfl),
    ?_, ?_⟩
  · simp only [MachineState.setPC, MachineState.addCost]
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · intro r hr0 hne
    by_cases h0 : rd = .x0 <;>
      simp [h0, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.addCost, hr0, hne]
  · intro hrd0
    have hget : (((s.setReg rd (readDword s.mem (s.getReg rs1 + BitVec.signExtend 64 imm))).setPC
        (CODE_BASE + BitVec.ofNat 64 (4 * idx) + 4#64)).addCost { mem := 1 }).getReg rd =
        readDword s.mem (s.getReg rs1 + BitVec.signExtend 64 imm) := by
      simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.addCost, hrd0]
    rw [hget, haddr]

private theorem obs_sd_step (s : MachineState) (idx : Nat) (rs1 rs2 : Reg) (imm : BitVec 12) (addr : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hc : s.code s.pc = some (encode (.SD rs1 rs2 imm)))
    (haddr : s.getReg rs1 + BitVec.signExtend 64 imm = addr)
    (hval : isValidAlignedAddrIn s.ramEnd addr 8 = true) :
    ∃ s',
      stepWithObs s = some (s', obsMem idx addr) ∧
      s'.code = s.code ∧ s'.mem = writeDword s.mem addr (s.getReg rs2) ∧ s'.ramEnd = s.ramEnd ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      s'.cost = s.cost.add { mem := 1 } ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  have hstep := step_SD_in s rs1 rs2 imm hc (by rwa [haddr])
  have hobs := stepWithObs_of_encode hc trivial hstep
  have hma : instrMemAddr s (.SD rs1 rs2 imm) = some addr := by
    simp [instrMemAddr, instrReadFootprint, instrWriteFootprint, haddr]
  rw [hpc, hma] at hobs
  refine ⟨_, hobs, rfl, by rw [← haddr]; rfl, rfl, ?_, rfl, fun _ => rfl⟩
  simp only [MachineState.setPC, MachineState.addCost]
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem obs_branch_step (s : MachineState) (idx : Nat) (i : Instr) (pc' : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hc : s.code s.pc = some (encode i))
    (hvalid : i.validEncoding)
    (hmem : instrMemAddr s i = none)
    (hvar : instrVarLatencyObs s i = none)
    (hcost : instrCost i = { branch := 1 })
    (hstep : step s = some ((s.setPC pc').addCost { branch := 1 })) :
    ∃ s',
      stepWithObs s = some (s', obsBranch idx) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.ramEnd = s.ramEnd ∧ s'.pc = pc' ∧
      s'.cost = s.cost.add { branch := 1 } ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  have hobs := stepWithObs_of_encode hc hvalid hstep
  rw [hpc, hmem, hvar, hcost] at hobs
  exact ⟨_, hobs, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem obs_jal_x0_step (s : MachineState) (idx : Nat) (imm : BitVec 21) (pc' : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hc : s.code s.pc = some (encode (.JAL .x0 imm)))
    (heven : imm.toNat % 2 = 0)
    (htarg : s.pc + BitVec.signExtend 64 imm = pc')
    (halign : isAlignedPC pc' = true) :
    ∃ s',
      stepWithObs s = some (s', obsBranch idx) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.ramEnd = s.ramEnd ∧ s'.pc = pc' ∧
      s'.cost = s.cost.add { branch := 1 } ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  have hstep := step_JAL s .x0 imm hc heven (by rw [htarg]; exact halign)
  rw [htarg] at hstep
  have hobs := stepWithObs_of_encode hc heven hstep
  rw [hpc] at hobs
  refine ⟨_, hobs, rfl, rfl, rfl, rfl, rfl, fun r => rfl⟩

private theorem obs_jalr_x0_step (s : MachineState) (idx : Nat)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hc : s.code s.pc = some (encode (.JALR .x0 .x1 0#12)))
    (hx1 : s.getReg .x1 = HALT_ADDR) :
    ∃ s',
      stepWithObs s = some (s', obsBranch idx) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.pc = HALT_ADDR ∧
      s'.cost = s.cost.add { branch := 1 } ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  have hret : (s.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR := by
    rw [hx1]; decide
  have hstep := step_JALR s .x0 .x1 0#12 hc (by rw [hret]; decide)
  rw [hret] at hstep
  have hobs := stepWithObs_of_encode hc trivial hstep
  rw [hpc] at hobs
  exact ⟨_, hobs, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-! ## 4. Memory Helper Lemmas for 6-Word State at `IN_BASE` and `OUT_BASE` -/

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

private theorem readDword_writeDword_disjoint (m : Word → BitVec 8) (a b v : Word)
    (ha : a.toNat + 8 < 2 ^ 64) (hb : b.toNat + 8 < 2 ^ 64)
    (hdisj : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    readDword (writeDword m b v) a = readDword m a := by
  have hbyte : ∀ k1 < 8, ∀ k2 < 8, a + BitVec.ofNat 64 k1 ≠ b + BitVec.ofNat 64 k2 := by
    intro k1 hk1 k2 hk2 heq
    have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hto
    omega
  have hb' : ∀ k : Nat, k < 8 → writeDword m b v (a + BitVec.ofNat 64 k) = m (a + BitVec.ofNat 64 k) :=
    fun k hk => writeDword_byte_ne m b v _ (fun k2 hk2 => hbyte k hk k2 hk2)
  unfold readDword
  have h0 := hb' 0 (by decide)
  have h1 := hb' 1 (by decide)
  have h2 := hb' 2 (by decide)
  have h3 := hb' 3 (by decide)
  have h4 := hb' 4 (by decide)
  have h5 := hb' 5 (by decide)
  have h6 := hb' 6 (by decide)
  have h7 := hb' 7 (by decide)
  simp only [BitVec.add_zero] at h0
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem write6_regions (m : Word → BitVec 8) (w0 w1 w2 w3 w4 w5 : Word) :
    let m1 := writeDword m  (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 0)) w0
    let m2 := writeDword m1 (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 1)) w1
    let m3 := writeDword m2 (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 2)) w2
    let m4 := writeDword m3 (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 3)) w3
    let m5 := writeDword m4 (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 0)) w4
    let m6 := writeDword m5 (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 1)) w5
    readDword m6 (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 0)) = w0 ∧
    readDword m6 (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 1)) = w1 ∧
    readDword m6 (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 2)) = w2 ∧
    readDword m6 (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 3)) = w3 ∧
    readDword m6 (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 0)) = w4 ∧
    readDword m6 (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 1)) = w5 := by
  intro m1 m2 m3 m4 m5 m6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readDword_writeDword_disjoint m5 _ _ w5 (by decide) (by decide) (by decide),
        readDword_writeDword_disjoint m4 _ _ w4 (by decide) (by decide) (by decide),
        readDword_writeDword_disjoint m3 _ _ w3 (by decide) (by decide) (by decide),
        readDword_writeDword_disjoint m2 _ _ w2 (by decide) (by decide) (by decide),
        readDword_writeDword_disjoint m1 _ _ w1 (by decide) (by decide) (by decide),
        readDword_writeDword_same]
  · rw [readDword_writeDword_disjoint m5 _ _ w5 (by decide) (by decide) (by decide),
        readDword_writeDword_disjoint m4 _ _ w4 (by decide) (by decide) (by decide),
        readDword_writeDword_disjoint m3 _ _ w3 (by decide) (by decide) (by decide),
        readDword_writeDword_disjoint m2 _ _ w2 (by decide) (by decide) (by decide),
        readDword_writeDword_same]
  · rw [readDword_writeDword_disjoint m5 _ _ w5 (by decide) (by decide) (by decide),
        readDword_writeDword_disjoint m4 _ _ w4 (by decide) (by decide) (by decide),
        readDword_writeDword_disjoint m3 _ _ w3 (by decide) (by decide) (by decide),
        readDword_writeDword_same]
  · rw [readDword_writeDword_disjoint m5 _ _ w5 (by decide) (by decide) (by decide),
        readDword_writeDword_disjoint m4 _ _ w4 (by decide) (by decide) (by decide),
        readDword_writeDword_same]
  · rw [readDword_writeDword_disjoint m5 _ _ w5 (by decide) (by decide) (by decide),
        readDword_writeDword_same]
  · exact readDword_writeDword_same m5 _ w5

private theorem decode_u64_pub_mem (m : Word → BitVec 8) (fuel off : Nat)
    (hoff : off < EXT_PUBLIC_OUT_MAX_WORDS) :
    decodeExtValFromMemAux [] [] PUBLIC_OUT_BASE m EXT_PUBLIC_OUT_MAX_WORDS (fuel + 1) ExtType.u64 off =
      some (ExtVal.u64 (readDword m (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * off))), off + 1) := by
  change (if (true && decide (off < EXT_PUBLIC_OUT_MAX_WORDS)) = true then _ else none) = _
  simp [hoff]

private theorem decode_bool_pub_mem (m : Word → BitVec 8) (fuel off : Nat)
    (hoff : off < EXT_PUBLIC_OUT_MAX_WORDS) :
    decodeExtValFromMemAux [] [] PUBLIC_OUT_BASE m EXT_PUBLIC_OUT_MAX_WORDS (fuel + 1) ExtType.bool off =
      let w := readDword m (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * off))
      if w == 0#64 then some (ExtVal.bool false, off + 1)
      else if w == 1#64 then some (ExtVal.bool true, off + 1)
      else none := by
  change (if (true && decide (off < EXT_PUBLIC_OUT_MAX_WORDS)) = true then _ else none) = _
  simp [hoff]

private theorem decode_graded_mem (base : Word) (maxW : Nat) (m : Word → BitVec 8) (fuel off : Nat)
    (isLin : Bool) (s_ : ExtSecrecy) (inner : ExtType) :
    decodeExtValFromMemAux [] [] base m maxW (fuel + 1) (ExtType.graded isLin s_ inner) off =
      decodeExtValFromMemAux [] [] base m maxW fuel inner off := rfl

private theorem decode_vals_cons_mem (base : Word) (maxW : Nat) (m : Word → BitVec 8)
    (ty : ExtType) (rest : List ExtType) (off : Nat) :
    decodeExtValsFromMem [] [] base m (ty :: rest) off maxW =
      match decodeExtValFromMemAux [] [] base m maxW EXT_TYPE_FUEL ty off with
      | none => none
      | some (v, off') =>
        match decodeExtValsFromMem [] [] base m rest off' maxW with
        | none => none
        | some (vs, fin) => some (v :: vs, fin) := rfl

private theorem decode_arr4_u64_sec_mem (m : Word → BitVec 8) (fuel : Nat) :
    decodeExtValFromMemAux [] [] SECRET_STATE_BASE m EXT_SECRET_STATE_MAX_WORDS (fuel + 2)
      (ExtType.array ExtType.u64 4 4) 0 =
      some (mkBids
        (readDword m (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 0)))
        (readDword m (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 1)))
        (readDword m (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 2)))
        (readDword m (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 3))), 4) := rfl

private theorem decode_vals_step_mem (base : Word) (maxW : Nat) (m : Word → BitVec 8)
    (ty : ExtType) (rest : List ExtType) (off off' fin : Nat) (v : ExtVal) (vs : List ExtVal)
    (h1 : decodeExtValFromMemAux [] [] base m maxW EXT_TYPE_FUEL ty off = some (v, off'))
    (h2 : decodeExtValsFromMem [] [] base m rest off' maxW = some (vs, fin)) :
    decodeExtValsFromMem [] [] base m (ty :: rest) off maxW = some (v :: vs, fin) := by
  rw [decode_vals_cons_mem, h1]; dsimp only; rw [h2]

private theorem decodeV3StatePub_2 (m : Word → BitVec 8) (winner : U64) (closed : Bool)
    (h4 : readDword m (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 0)) = if closed then 1#64 else 0#64)
    (h5 : readDword m (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 1)) = winner) :
    decodeExtStateFromMem targetMachine.structs targetMachine.enums
      (extMachinePublicStates targetMachine) PUBLIC_OUT_BASE m EXT_PUBLIC_OUT_MAX_WORDS =
      some ([ExtVal.bool closed, ExtVal.u64 winner], 2) := by
  have hd0 : decodeExtValFromMemAux [] [] PUBLIC_OUT_BASE m EXT_PUBLIC_OUT_MAX_WORDS EXT_TYPE_FUEL ExtType.bool 0 =
      some (ExtVal.bool closed, 1) := by
    rw [show EXT_TYPE_FUEL = 31 + 1 from rfl, decode_bool_pub_mem m 31 0 (by decide)]
    dsimp only; rw [h4]; cases closed <;> rfl
  have hd1 : decodeExtValFromMemAux [] [] PUBLIC_OUT_BASE m EXT_PUBLIC_OUT_MAX_WORDS EXT_TYPE_FUEL ExtType.u64 1 =
      some (ExtVal.u64 winner, 2) := by
    rw [show EXT_TYPE_FUEL = 31 + 1 from rfl, decode_u64_pub_mem m 31 1 (by decide), h5]
  have hnil : decodeExtValsFromMem [] [] PUBLIC_OUT_BASE m [] 2 EXT_PUBLIC_OUT_MAX_WORDS = some ([], 2) := rfl
  exact decode_vals_step_mem PUBLIC_OUT_BASE EXT_PUBLIC_OUT_MAX_WORDS m _ _ 0 1 2 _ _ hd0
    (decode_vals_step_mem PUBLIC_OUT_BASE EXT_PUBLIC_OUT_MAX_WORDS m _ _ 1 2 2 _ _ hd1 hnil)

private theorem decodeV3StateSec_4 (m : Word → BitVec 8) (b0 b1 b2 b3 : U64)
    (h0 : readDword m (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 0)) = b0)
    (h1 : readDword m (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 1)) = b1)
    (h2 : readDword m (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 2)) = b2)
    (h3 : readDword m (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 3)) = b3) :
    decodeExtStateFromMem targetMachine.structs targetMachine.enums
      (extMachineSecretStates targetMachine) SECRET_STATE_BASE m EXT_SECRET_STATE_MAX_WORDS =
      some ([mkBids b0 b1 b2 b3], 4) := by
  have hd0 : decodeExtValFromMemAux [] [] SECRET_STATE_BASE m EXT_SECRET_STATE_MAX_WORDS EXT_TYPE_FUEL
      (ExtType.graded false ExtSecrecy.sec (ExtType.array ExtType.u64 4 4)) 0 =
      some (mkBids b0 b1 b2 b3, 4) := by
    rw [show EXT_TYPE_FUEL = 31 + 1 from rfl, decode_graded_mem,
        show (31 : Nat) = 29 + 2 from rfl, decode_arr4_u64_sec_mem, h0, h1, h2, h3]
  have hnil : decodeExtValsFromMem [] [] SECRET_STATE_BASE m [] 4 EXT_SECRET_STATE_MAX_WORDS = some ([], 4) := rfl
  exact decode_vals_step_mem SECRET_STATE_BASE EXT_SECRET_STATE_MAX_WORDS m _ _ 0 4 4 _ _ hd0 hnil

private theorem readRegionOutWords_6 (m : Word → BitVec 8) (w0 w1 w2 w3 w4 w5 : Word)
    (h0 : readDword m (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 0)) = w0)
    (h1 : readDword m (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 1)) = w1)
    (h2 : readDword m (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 2)) = w2)
    (h3 : readDword m (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 3)) = w3)
    (h4 : readDword m (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 0)) = w4)
    (h5 : readDword m (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 1)) = w5) :
    readExtMachineRegionOutWords targetMachine m = [w0, w1, w2, w3, w4, w5] := by
  have ha0 : SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 0) + BitVec.ofNat 64 (8 * 0) =
      SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 0) := by decide
  have ha1 : SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 0) + BitVec.ofNat 64 (8 * 1) =
      SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 1) := by decide
  have ha2 : SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 0) + BitVec.ofNat 64 (8 * 2) =
      SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 2) := by decide
  have ha3 : SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 0) + BitVec.ofNat 64 (8 * 3) =
      SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 3) := by decide
  have ha4 : PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 0) + BitVec.ofNat 64 (8 * 0) =
      PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 0) := by decide
  have ha5 : PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 1) + BitVec.ofNat 64 (8 * 0) =
      PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 1) := by decide
  change
    [ readDword m (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 0) + BitVec.ofNat 64 (8 * 0))
    , readDword m (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 0) + BitVec.ofNat 64 (8 * 1))
    , readDword m (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 0) + BitVec.ofNat 64 (8 * 2))
    , readDword m (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 0) + BitVec.ofNat 64 (8 * 3))
    , readDword m (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 0) + BitVec.ofNat 64 (8 * 0))
    , readDword m (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 1) + BitVec.ofNat 64 (8 * 0)) ] =
    [w0, w1, w2, w3, w4, w5]
  rw [ha0, ha1, ha2, ha3, ha4, ha5, h0, h1, h2, h3, h4, h5]

/-! ## 5. Reusable Multi-Instruction `stepNWithObs` Block Lemmas -/

private def obsLoadState : List ObsEvent :=
  [ obsAlu 0, obsAlu 1
  , obsMem 2 (IN_BASE + BitVec.ofNat 64 (8 * 0))
  , obsMem 3 (IN_BASE + BitVec.ofNat 64 (8 * 1))
  , obsMem 4 (IN_BASE + BitVec.ofNat 64 (8 * 2))
  , obsMem 5 (IN_BASE + BitVec.ofNat 64 (8 * 3))
  , obsMem 6 (IN_BASE + BitVec.ofNat 64 (8 * 4))
  , obsMem 7 (IN_BASE + BitVec.ofNat 64 (8 * 5)) ]

private def obsMaskSlot (idx : Nat) : List ObsEvent :=
  [ obsAlu idx, obsAlu (idx + 1), obsAlu (idx + 2)
  , obsAlu (idx + 3), obsAlu (idx + 4), obsAlu (idx + 5) ]

private def obsArgmaxStep (idx : Nat) : List ObsEvent :=
  [ obsAlu idx, obsAlu (idx + 1), obsAlu (idx + 2), obsAlu (idx + 3)
  , obsAlu (idx + 4), obsAlu (idx + 5), obsAlu (idx + 6), obsAlu (idx + 7) ]

private def obsStoreRet (idx : Nat) : List ObsEvent :=
  [ obsMem idx       (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 0))
  , obsMem (idx + 1) (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 1))
  , obsMem (idx + 2) (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 2))
  , obsMem (idx + 3) (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 3))
  , obsMem (idx + 4) (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 0))
  , obsMem (idx + 5) (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 1))
  , obsAlu (idx + 6), obsAlu (idx + 7), obsAlu (idx + 8), obsBranch (idx + 9) ]

-- Exact fixed traces for each of the 6 public-control paths (ZERO secret dependence!)
private def traceBidAccept : List ObsEvent :=
  obsLoadState ++ [obsBranch 8, obsBranch 12, obsAlu 13, obsBranch 14] ++
  obsMaskSlot 15 ++ obsMaskSlot 21 ++ obsMaskSlot 27 ++ obsMaskSlot 33 ++
  obsStoreRet 39

private def traceBidClosedReject : List ObsEvent :=
  obsLoadState ++ [obsBranch 8, obsBranch 12] ++ obsStoreRet 87

private def traceBidOobReject : List ObsEvent :=
  obsLoadState ++ [obsBranch 8, obsBranch 12, obsAlu 13, obsBranch 14] ++ obsStoreRet 87

private def traceCloseAccept : List ObsEvent :=
  obsLoadState ++ [obsBranch 8, obsAlu 9, obsBranch 10, obsBranch 49, obsAlu 50, obsAlu 51] ++
  obsArgmaxStep 52 ++ obsArgmaxStep 60 ++ obsArgmaxStep 68 ++ [obsAlu 76] ++
  obsStoreRet 77

private def traceCloseReject : List ObsEvent :=
  obsLoadState ++ [obsBranch 8, obsAlu 9, obsBranch 10, obsBranch 49] ++ obsStoreRet 87

private def traceUnknownCmd : List ObsEvent :=
  obsLoadState ++ [obsBranch 8, obsAlu 9, obsBranch 10, obsBranch 11] ++ obsStoreRet 87

-- Block 1: Load PUBLIC_OUT_BASE (x25), SECRET_STATE_BASE (x26), and 6 state words (idx 0..7)
private theorem exec_load6 (s0 : MachineState) (w0 w1 w2 w3 w4 w5 : Word)
    (hcode : s0.code = loadWords CODE_BASE candidateWords)
    (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 0))
    (hx10 : s0.getReg .x10 = IN_BASE)
    (hm0 : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * 0)) = w0)
    (hm1 : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * 1)) = w1)
    (hm2 : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * 2)) = w2)
    (hm3 : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * 3)) = w3)
    (hm4 : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * 4)) = w4)
    (hm5 : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * 5)) = w5) :
    ∃ s8,
      stepNWithObs 8 s0 = some (s8, obsLoadState) ∧
      s8.code = s0.code ∧ s8.mem = s0.mem ∧ s8.ramEnd = s0.ramEnd ∧
      s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 8) ∧
      s8.cost = s0.cost.add { alu := 2, mem := 6 } ∧
      s8.getReg .x7 = w0 ∧ s8.getReg .x28 = w1 ∧ s8.getReg .x29 = w2 ∧
      s8.getReg .x30 = w3 ∧ s8.getReg .x5 = w4 ∧ s8.getReg .x6 = w5 ∧
      s8.getReg .x1 = s0.getReg .x1 ∧ s8.getReg .x12 = s0.getReg .x12 ∧
      s8.getReg .x13 = s0.getReg .x13 ∧ s8.getReg .x14 = s0.getReg .x14 ∧
      s8.getReg .x25 = PUBLIC_OUT_BASE ∧ s8.getReg .x26 = SECRET_STATE_BASE := by
  obtain ⟨sA, hsA, hcdA, hmA, hrmA, hpA, hcoA, hrA, hrAd⟩ :=
    obs_alu_step s0 0 (.LUI .x25 0x4001c#20) .x25 (immU64 0x4001c#20) hpc
      (by rw [hpc]; exact code_at s0 hcode 0 (by decide) _ rfl) trivial rfl rfl rfl
      (step_LUI s0 .x25 0x4001c#20 (by rw [hpc]; exact code_at s0 hcode 0 (by decide) _ rfl))
  obtain ⟨sB, hsB, hcdB, hmB, hrmB, hpB, hcoB, hrB, hrBd⟩ :=
    obs_alu_step sA 1 (.LUI .x26 0x40020#20) .x26 (immU64 0x40020#20) hpA
      (by rw [hpA]; exact code_at sA (hcdA.trans hcode) 1 (by decide) _ rfl) trivial rfl rfl rfl
      (step_LUI sA .x26 0x40020#20 (by rw [hpA]; exact code_at sA (hcdA.trans hcode) 1 (by decide) _ rfl))
  have hx10B : sB.getReg .x10 = IN_BASE := by rw [hrB .x10 (by decide) (by decide), hrA .x10 (by decide) (by decide), hx10]
  have hcdB' : sB.code = loadWords CODE_BASE candidateWords := hcdB.trans (hcdA.trans hcode)
  obtain ⟨s1, hs1, hcd1, hm1', hrm1, hp1, hco1, hr1, hr1d⟩ :=
    obs_ld_step sB 2 .x7 .x10 0#12 (IN_BASE + BitVec.ofNat 64 (8 * 0)) hpB
      (by rw [hpB]; exact code_at sB hcdB' 2 (by decide) _ rfl) (by rw [hx10B]; decide) (by decide)
  obtain ⟨s2, hs2, hcd2, hm2', hrm2, hp2, hco2, hr2, hr2d⟩ :=
    obs_ld_step s1 3 .x28 .x10 8#12 (IN_BASE + BitVec.ofNat 64 (8 * 1)) hp1
      (by rw [hp1]; exact code_at s1 (hcd1.trans hcdB') 3 (by decide) _ rfl)
      (by rw [hr1 .x10 (by decide) (by decide), hx10B]; decide) (by decide)
  obtain ⟨s3, hs3, hcd3, hm3', hrm3, hp3, hco3, hr3, hr3d⟩ :=
    obs_ld_step s2 4 .x29 .x10 16#12 (IN_BASE + BitVec.ofNat 64 (8 * 2)) hp2
      (by rw [hp2]; exact code_at s2 (hcd2.trans (hcd1.trans hcdB')) 4 (by decide) _ rfl)
      (by rw [hr2 .x10 (by decide) (by decide), hr1 .x10 (by decide) (by decide), hx10B]; decide) (by decide)
  obtain ⟨s4, hs4, hcd4, hm4', hrm4, hp4, hco4, hr4, hr4d⟩ :=
    obs_ld_step s3 5 .x30 .x10 24#12 (IN_BASE + BitVec.ofNat 64 (8 * 3)) hp3
      (by rw [hp3]; exact code_at s3 (hcd3.trans (hcd2.trans (hcd1.trans hcdB'))) 5 (by decide) _ rfl)
      (by rw [hr3 .x10 (by decide) (by decide), hr2 .x10 (by decide) (by decide), hr1 .x10 (by decide) (by decide), hx10B]; decide) (by decide)
  obtain ⟨s5, hs5, hcd5, hm5', hrm5, hp5, hco5, hr5, hr5d⟩ :=
    obs_ld_step s4 6 .x5 .x10 32#12 (IN_BASE + BitVec.ofNat 64 (8 * 4)) hp4
      (by rw [hp4]; exact code_at s4 (hcd4.trans (hcd3.trans (hcd2.trans (hcd1.trans hcdB')))) 6 (by decide) _ rfl)
      (by rw [hr4 .x10 (by decide) (by decide), hr3 .x10 (by decide) (by decide), hr2 .x10 (by decide) (by decide), hr1 .x10 (by decide) (by decide), hx10B]; decide) (by decide)
  obtain ⟨s6, hs6, hcd6, hm6', hrm6, hp6, hco6, hr6, hr6d⟩ :=
    obs_ld_step s5 7 .x6 .x10 40#12 (IN_BASE + BitVec.ofNat 64 (8 * 5)) hp5
      (by rw [hp5]; exact code_at s5 (hcd5.trans (hcd4.trans (hcd3.trans (hcd2.trans (hcd1.trans hcdB'))))) 7 (by decide) _ rfl)
      (by rw [hr5 .x10 (by decide) (by decide), hr4 .x10 (by decide) (by decide), hr3 .x10 (by decide) (by decide), hr2 .x10 (by decide) (by decide), hr1 .x10 (by decide) (by decide), hx10B]; decide) (by decide)
  have hmB0 : sB.mem = s0.mem := hmB.trans hmA
  refine ⟨s6, ?_, by rw [hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcdB, hcdA], by rw [hm6', hm5', hm4', hm3', hm2', hm1', hmB0],
    by rw [hrm6, hrm5, hrm4, hrm3, hrm2, hrm1, hrmB, hrmA],
    hp6, by rw [hco6, hco5, hco4, hco3, hco2, hco1, hcoB, hcoA]; simp [CostVec.add],
    by rw [hr6 .x7 (by decide) (by decide), hr5 .x7 (by decide) (by decide), hr4 .x7 (by decide) (by decide), hr3 .x7 (by decide) (by decide), hr2 .x7 (by decide) (by decide), hr1d (by decide), hmB0, hm0],
    by rw [hr6 .x28 (by decide) (by decide), hr5 .x28 (by decide) (by decide), hr4 .x28 (by decide) (by decide), hr3 .x28 (by decide) (by decide), hr2d (by decide), hm1', hmB0, hm1],
    by rw [hr6 .x29 (by decide) (by decide), hr5 .x29 (by decide) (by decide), hr4 .x29 (by decide) (by decide), hr3d (by decide), hm2', hm1', hmB0, hm2],
    by rw [hr6 .x30 (by decide) (by decide), hr5 .x30 (by decide) (by decide), hr4d (by decide), hm3', hm2', hm1', hmB0, hm3],
    by rw [hr6 .x5 (by decide) (by decide), hr5d (by decide), hm4', hm3', hm2', hm1', hmB0, hm4],
    by rw [hr6d (by decide), hm5', hm4', hm3', hm2', hm1', hmB0, hm5],
    by rw [hr6 .x1 (by decide) (by decide), hr5 .x1 (by decide) (by decide), hr4 .x1 (by decide) (by decide), hr3 .x1 (by decide) (by decide), hr2 .x1 (by decide) (by decide), hr1 .x1 (by decide) (by decide), hrB .x1 (by decide) (by decide), hrA .x1 (by decide) (by decide)],
    by rw [hr6 .x12 (by decide) (by decide), hr5 .x12 (by decide) (by decide), hr4 .x12 (by decide) (by decide), hr3 .x12 (by decide) (by decide), hr2 .x12 (by decide) (by decide), hr1 .x12 (by decide) (by decide), hrB .x12 (by decide) (by decide), hrA .x12 (by decide) (by decide)],
    by rw [hr6 .x13 (by decide) (by decide), hr5 .x13 (by decide) (by decide), hr4 .x13 (by decide) (by decide), hr3 .x13 (by decide) (by decide), hr2 .x13 (by decide) (by decide), hr1 .x13 (by decide) (by decide), hrB .x13 (by decide) (by decide), hrA .x13 (by decide) (by decide)],
    by rw [hr6 .x14 (by decide) (by decide), hr5 .x14 (by decide) (by decide), hr4 .x14 (by decide) (by decide), hr3 .x14 (by decide) (by decide), hr2 .x14 (by decide) (by decide), hr1 .x14 (by decide) (by decide), hrB .x14 (by decide) (by decide), hrA .x14 (by decide) (by decide)],
    by rw [hr6 .x25 (by decide) (by decide), hr5 .x25 (by decide) (by decide), hr4 .x25 (by decide) (by decide), hr3 .x25 (by decide) (by decide), hr2 .x25 (by decide) (by decide), hr1 .x25 (by decide) (by decide), hrB .x25 (by decide) (by decide), hrAd (by decide)]; decide,
    by rw [hr6 .x26 (by decide) (by decide), hr5 .x26 (by decide) (by decide), hr4 .x26 (by decide) (by decide), hr3 .x26 (by decide) (by decide), hr2 .x26 (by decide) (by decide), hr1 .x26 (by decide) (by decide), hrBd (by decide)]; decide⟩
  exact stepNWithObs_cons hsA (stepNWithObs_cons hsB (stepNWithObs_cons hs1 (stepNWithObs_cons hs2
    (stepNWithObs_cons hs3 (stepNWithObs_cons hs4 (stepNWithObs_cons hs5 (stepNWithObs_cons hs6 rfl)))))))

-- Block 2: Branchless 6-instruction slot update for `bid` (called 4 times: slots 0, 1, 2, 3!)
private theorem exec_mask_slot (s : MachineState) (idx : Nat) (k : BitVec 12) (reg : Reg)
    (hreg0 : reg ≠ .x0) (_hreg13 : reg ≠ .x13) (_hreg14 : reg ≠ .x14)
    (hreg21 : reg ≠ .x21) (hreg31 : reg ≠ .x31)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hc0 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * idx)) = some (encode (.XORI .x31 .x13 k)))
    (hc1 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1))) = some (encode (.SLTIU .x31 .x31 1#12)))
    (hc2 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2))) = some (encode (.SUB .x31 .x0 .x31)))
    (hc3 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 3))) = some (encode (.XOR .x21 .x14 reg)))
    (hc4 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 4))) = some (encode (.AND .x21 .x21 .x31)))
    (hc5 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 5))) = some (encode (.XOR reg reg .x21))) :
    ∃ s6,
      stepNWithObs 6 s = some (s6, obsMaskSlot idx) ∧
      s6.code = s.code ∧ s6.mem = s.mem ∧ s6.ramEnd = s.ramEnd ∧
      s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 6)) ∧
      s6.cost = s.cost.add { alu := 6 } ∧
      s6.getReg reg = (if s.getReg .x13 = BitVec.signExtend 64 k then s.getReg .x14 else s.getReg reg) ∧
      (∀ r, r ≠ .x0 → r ≠ reg → r ≠ .x21 → r ≠ .x31 → s6.getReg r = s.getReg r) := by
  obtain ⟨s1, hs1, hcd1, hm1, hrm1, hp1, hco1, hr1, hr1d⟩ :=
    obs_alu_step s idx (.XORI .x31 .x13 k) .x31 (s.getReg .x13 ^^^ BitVec.signExtend 64 k)
      hpc (by rw [hpc]; exact hc0) trivial rfl rfl rfl (step_XORI s .x31 .x13 k (by rw [hpc]; exact hc0))
  obtain ⟨s2, hs2, hcd2, hm2, hrm2, hp2, hco2, hr2, hr2d⟩ :=
    obs_alu_step s1 (idx + 1) (.SLTIU .x31 .x31 1#12) .x31
      (if BitVec.ult (s1.getReg .x31) (BitVec.signExtend 64 1#12) then 1#64 else 0#64)
      hp1 (by rw [hp1, hcd1]; exact hc1) trivial rfl rfl rfl (step_SLTIU s1 .x31 .x31 1#12 (by rw [hp1, hcd1]; exact hc1))
  obtain ⟨s3, hs3, hcd3, hm3, hrm3, hp3, hco3, hr3, hr3d⟩ :=
    obs_alu_step s2 (idx + 2) (.SUB .x31 .x0 .x31) .x31 (s2.getReg .x0 - s2.getReg .x31)
      hp2 (by rw [hp2, hcd2, hcd1]; exact hc2) trivial rfl rfl rfl (step_SUB s2 .x31 .x0 .x31 (by rw [hp2, hcd2, hcd1]; exact hc2))
  obtain ⟨s4, hs4, hcd4, hm4, hrm4, hp4, hco4, hr4, hr4d⟩ :=
    obs_alu_step s3 (idx + 3) (.XOR .x21 .x14 reg) .x21 (s3.getReg .x14 ^^^ s3.getReg reg)
      hp3 (by rw [hp3, hcd3, hcd2, hcd1]; exact hc3) trivial rfl rfl rfl (step_XOR s3 .x21 .x14 reg (by rw [hp3, hcd3, hcd2, hcd1]; exact hc3))
  obtain ⟨s5, hs5, hcd5, hm5, hrm5, hp5, hco5, hr5, hr5d⟩ :=
    obs_alu_step s4 (idx + 4) (.AND .x21 .x21 .x31) .x21 (s4.getReg .x21 &&& s4.getReg .x31)
      hp4 (by rw [hp4, hcd4, hcd3, hcd2, hcd1]; exact hc4) trivial rfl rfl rfl (step_AND s4 .x21 .x21 .x31 (by rw [hp4, hcd4, hcd3, hcd2, hcd1]; exact hc4))
  obtain ⟨s6, hs6, hcd6, hm6, hrm6, hp6, hco6, hr6, hr6d⟩ :=
    obs_alu_step s5 (idx + 5) (.XOR reg reg .x21) reg (s5.getReg reg ^^^ s5.getReg .x21)
      hp5 (by rw [hp5, hcd5, hcd4, hcd3, hcd2, hcd1]; exact hc5) trivial rfl rfl rfl (step_XOR s5 reg reg .x21 (by rw [hp5, hcd5, hcd4, hcd3, hcd2, hcd1]; exact hc5))
  refine ⟨s6, ?_, by rw [hcd6, hcd5, hcd4, hcd3, hcd2, hcd1], by rw [hm6, hm5, hm4, hm3, hm2, hm1],
    by rw [hrm6, hrm5, hrm4, hrm3, hrm2, hrm1],
    hp6, by rw [hco6, hco5, hco4, hco3, hco2, hco1]; simp [CostVec.add], ?_, ?_⟩
  · exact stepNWithObs_cons hs1 (stepNWithObs_cons hs2 (stepNWithObs_cons hs3
      (stepNWithObs_cons hs4 (stepNWithObs_cons hs5 (stepNWithObs_cons hs6 rfl)))))
  · have hreg5 : s5.getReg reg = s.getReg reg := by
      rw [hr5 reg hreg0 hreg21, hr4 reg hreg0 hreg21, hr3 reg hreg0 hreg31, hr2 reg hreg0 hreg31, hr1 reg hreg0 hreg31]
    have hx14_3 : s3.getReg .x14 = s.getReg .x14 := by
      rw [hr3 .x14 (by decide) (by decide), hr2 .x14 (by decide) (by decide), hr1 .x14 (by decide) (by decide)]
    have hreg3 : s3.getReg reg = s.getReg reg := by
      rw [hr3 reg hreg0 hreg31, hr2 reg hreg0 hreg31, hr1 reg hreg0 hreg31]
    have hx31_4 : s4.getReg .x31 = 0#64 - (if BitVec.ult (s.getReg .x13 ^^^ BitVec.signExtend 64 k) 1#64 then 1#64 else 0#64) := by
      rw [hr4 .x31 (by decide) (by decide), hr3d (by decide), hr2d (by decide), hr1d (by decide)]
      rfl
    rw [hr6d hreg0, hreg5, hr5d (by decide), hr4d (by decide), hx14_3, hreg3, hx31_4]
    exact bid_mask_slot_eq (s.getReg .x13) (s.getReg .x14) (s.getReg reg) (BitVec.signExtend 64 k)
  · intro r hr0 hnr hn21 hn31
    rw [hr6 r hr0 hnr, hr5 r hr0 hn21, hr4 r hr0 hn21, hr3 r hr0 hn31, hr2 r hr0 hn31, hr1 r hr0 hn31]

-- Block 3: Branchless 8-instruction argmax step for `close` (called 3 times: slots 1, 2, 3!)
private theorem exec_argmax_step (s : MachineState) (idx : Nat) (k : BitVec 12) (reg : Reg)
    (hreg0 : reg ≠ .x0) (_hreg20 : reg ≠ .x20) (_hreg21 : reg ≠ .x21)
    (_hreg22 : reg ≠ .x22) (_hreg23 : reg ≠ .x23) (hreg31 : reg ≠ .x31)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hc0 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * idx)) = some (encode (.SLTU .x31 .x20 reg)))
    (hc1 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1))) = some (encode (.SUB .x31 .x0 .x31)))
    (hc2 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2))) = some (encode (.XOR .x22 .x20 reg)))
    (hc3 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 3))) = some (encode (.AND .x22 .x22 .x31)))
    (hc4 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 4))) = some (encode (.XOR .x20 .x20 .x22)))
    (hc5 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 5))) = some (encode (.XORI .x23 .x21 k)))
    (hc6 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 6))) = some (encode (.AND .x23 .x23 .x31)))
    (hc7 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 7))) = some (encode (.XOR .x21 .x21 .x23))) :
    ∃ s8,
      stepNWithObs 8 s = some (s8, obsArgmaxStep idx) ∧
      s8.code = s.code ∧ s8.mem = s.mem ∧ s8.ramEnd = s.ramEnd ∧
      s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 8)) ∧
      s8.cost = s.cost.add { alu := 8 } ∧
      s8.getReg .x20 = (argmaxStep (s.getReg .x20) (s.getReg .x21) (s.getReg reg) (BitVec.signExtend 64 k)).1 ∧
      s8.getReg .x21 = (argmaxStep (s.getReg .x20) (s.getReg .x21) (s.getReg reg) (BitVec.signExtend 64 k)).2 ∧
      (∀ r, r ≠ .x0 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → r ≠ .x31 → s8.getReg r = s.getReg r) := by
  obtain ⟨s1, hs1, hcd1, hm1, hrm1, hp1, hco1, hr1, hr1d⟩ :=
    obs_alu_step s idx (.SLTU .x31 .x20 reg) .x31 (if BitVec.ult (s.getReg .x20) (s.getReg reg) then 1#64 else 0#64)
      hpc (by rw [hpc]; exact hc0) trivial rfl rfl rfl (step_SLTU s .x31 .x20 reg (by rw [hpc]; exact hc0))
  obtain ⟨s2, hs2, hcd2, hm2, hrm2, hp2, hco2, hr2, hr2d⟩ :=
    obs_alu_step s1 (idx + 1) (.SUB .x31 .x0 .x31) .x31 (s1.getReg .x0 - s1.getReg .x31)
      hp1 (by rw [hp1, hcd1]; exact hc1) trivial rfl rfl rfl (step_SUB s1 .x31 .x0 .x31 (by rw [hp1, hcd1]; exact hc1))
  obtain ⟨s3, hs3, hcd3, hm3, hrm3, hp3, hco3, hr3, hr3d⟩ :=
    obs_alu_step s2 (idx + 2) (.XOR .x22 .x20 reg) .x22 (s2.getReg .x20 ^^^ s2.getReg reg)
      hp2 (by rw [hp2, hcd2, hcd1]; exact hc2) trivial rfl rfl rfl (step_XOR s2 .x22 .x20 reg (by rw [hp2, hcd2, hcd1]; exact hc2))
  obtain ⟨s4, hs4, hcd4, hm4, hrm4, hp4, hco4, hr4, hr4d⟩ :=
    obs_alu_step s3 (idx + 3) (.AND .x22 .x22 .x31) .x22 (s3.getReg .x22 &&& s3.getReg .x31)
      hp3 (by rw [hp3, hcd3, hcd2, hcd1]; exact hc3) trivial rfl rfl rfl (step_AND s3 .x22 .x22 .x31 (by rw [hp3, hcd3, hcd2, hcd1]; exact hc3))
  obtain ⟨s5, hs5, hcd5, hm5, hrm5, hp5, hco5, hr5, hr5d⟩ :=
    obs_alu_step s4 (idx + 4) (.XOR .x20 .x20 .x22) .x20 (s4.getReg .x20 ^^^ s4.getReg .x22)
      hp4 (by rw [hp4, hcd4, hcd3, hcd2, hcd1]; exact hc4) trivial rfl rfl rfl (step_XOR s4 .x20 .x20 .x22 (by rw [hp4, hcd4, hcd3, hcd2, hcd1]; exact hc4))
  obtain ⟨s6, hs6, hcd6, hm6, hrm6, hp6, hco6, hr6, hr6d⟩ :=
    obs_alu_step s5 (idx + 5) (.XORI .x23 .x21 k) .x23 (s5.getReg .x21 ^^^ BitVec.signExtend 64 k)
      hp5 (by rw [hp5, hcd5, hcd4, hcd3, hcd2, hcd1]; exact hc5) trivial rfl rfl rfl (step_XORI s5 .x23 .x21 k (by rw [hp5, hcd5, hcd4, hcd3, hcd2, hcd1]; exact hc5))
  obtain ⟨s7, hs7, hcd7, hm7, hrm7, hp7, hco7, hr7, hr7d⟩ :=
    obs_alu_step s6 (idx + 6) (.AND .x23 .x23 .x31) .x23 (s6.getReg .x23 &&& s6.getReg .x31)
      hp6 (by rw [hp6, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1]; exact hc6) trivial rfl rfl rfl (step_AND s6 .x23 .x23 .x31 (by rw [hp6, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1]; exact hc6))
  obtain ⟨s8, hs8, hcd8, hm8, hrm8, hp8, hco8, hr8, hr8d⟩ :=
    obs_alu_step s7 (idx + 7) (.XOR .x21 .x21 .x23) .x21 (s7.getReg .x21 ^^^ s7.getReg .x23)
      hp7 (by rw [hp7, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1]; exact hc7) trivial rfl rfl rfl (step_XOR s7 .x21 .x21 .x23 (by rw [hp7, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1]; exact hc7))
  have hm31 : s2.getReg .x31 = 0#64 - (if BitVec.ult (s.getReg .x20) (s.getReg reg) then 1#64 else 0#64) := by
    rw [hr2d (by decide), hr1d (by decide)]; rfl
  refine ⟨s8, ?_, by rw [hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1],
    by rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1],
    by rw [hrm8, hrm7, hrm6, hrm5, hrm4, hrm3, hrm2, hrm1], hp8,
    by rw [hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]; simp [CostVec.add], ?_, ?_, ?_⟩
  · exact stepNWithObs_cons hs1 (stepNWithObs_cons hs2 (stepNWithObs_cons hs3 (stepNWithObs_cons hs4
      (stepNWithObs_cons hs5 (stepNWithObs_cons hs6 (stepNWithObs_cons hs7 (stepNWithObs_cons hs8 rfl)))))))
  · rw [hr8 .x20 (by decide) (by decide), hr7 .x20 (by decide) (by decide), hr6 .x20 (by decide) (by decide),
        hr5d (by decide), hr4 .x20 (by decide) (by decide), hr3 .x20 (by decide) (by decide),
        hr2 .x20 (by decide) (by decide), hr1 .x20 (by decide) (by decide),
        hr4d (by decide), hr3d (by decide), hr2 .x20 (by decide) (by decide), hr1 .x20 (by decide) (by decide),
        hr2 reg hreg0 hreg31, hr1 reg hreg0 hreg31, hr3 .x31 (by decide) (by decide), hm31]
    unfold argmaxStep
    have hsel := mask_select_eq (BitVec.ult (s.getReg .x20) (s.getReg reg)) (s.getReg .x20) (s.getReg reg)
    dsimp only at hsel
    rw [hsel]
    cases BitVec.ult (s.getReg .x20) (s.getReg reg) <;> rfl
  · have hx21_5 : s5.getReg .x21 = s.getReg .x21 := by
      rw [hr5 .x21 (by decide) (by decide), hr4 .x21 (by decide) (by decide), hr3 .x21 (by decide) (by decide),
          hr2 .x21 (by decide) (by decide), hr1 .x21 (by decide) (by decide)]
    have hx31_6 : s6.getReg .x31 = 0#64 - (if BitVec.ult (s.getReg .x20) (s.getReg reg) then 1#64 else 0#64) := by
      rw [hr6 .x31 (by decide) (by decide), hr5 .x31 (by decide) (by decide), hr4 .x31 (by decide) (by decide),
          hr3 .x31 (by decide) (by decide), hm31]
    rw [hr8d (by decide), hr7 .x21 (by decide) (by decide), hr6 .x21 (by decide) (by decide), hx21_5,
        hr7d (by decide), hr6d (by decide), hx21_5, hx31_6]
    unfold argmaxStep
    have hsel := mask_select_eq (BitVec.ult (s.getReg .x20) (s.getReg reg)) (s.getReg .x21) (BitVec.signExtend 64 k)
    dsimp only at hsel
    rw [hsel]
    cases BitVec.ult (s.getReg .x20) (s.getReg reg) <;> rfl
  · intro r hr0 h20 h21 h22 h23 h31
    rw [hr8 r hr0 h21, hr7 r hr0 h23, hr6 r hr0 h23, hr5 r hr0 h20, hr4 r hr0 h22, hr3 r hr0 h22, hr2 r hr0 h31, hr1 r hr0 h31]

-- Block 4: Store 4 secret words at SECRET_STATE_BASE + 2 public words at PUBLIC_OUT_BASE + return (10 instructions!)
private theorem exec_store_ret (s : MachineState) (idx : Nat)
    (r4 r5 : Reg) (statusImm : BitVec 12) (replyReg : Reg)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hram : s.ramEnd = 0x40030000#64)
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx25 : s.getReg .x25 = PUBLIC_OUT_BASE)
    (hx26 : s.getReg .x26 = SECRET_STATE_BASE)
    (hrep10 : replyReg ≠ .x10)
    (hc0 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * idx)) = some (encode (.SD .x26 .x7 0#12)))
    (hc1 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1))) = some (encode (.SD .x26 .x28 8#12)))
    (hc2 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2))) = some (encode (.SD .x26 .x29 16#12)))
    (hc3 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 3))) = some (encode (.SD .x26 .x30 24#12)))
    (hc4 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 4))) = some (encode (.SD .x25 r4 0#12)))
    (hc5 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 5))) = some (encode (.SD .x25 r5 8#12)))
    (hc6 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 6))) = some (encode (.ADDI .x10 .x0 statusImm)))
    (hc7 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 7))) = some (encode (.ADDI .x11 replyReg 0#12)))
    (hc8 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 8))) = some (encode (.ADDI .x12 .x0 0#12)))
    (hc9 : s.code (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 9))) = some (encode (.JALR .x0 .x1 0#12))) :
    ∃ sF,
      stepNWithObs 10 s = some (sF, obsStoreRet idx) ∧
      sF.pc = HALT_ADDR ∧
      sF.cost = s.cost.add { alu := 3, mem := 6, branch := 1 } ∧
      sF.getReg .x10 = BitVec.signExtend 64 statusImm ∧
      sF.getReg .x11 = s.getReg replyReg ∧
      sF.getReg .x12 = 0#64 ∧
      readDword sF.mem (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 0)) = s.getReg .x7 ∧
      readDword sF.mem (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 1)) = s.getReg .x28 ∧
      readDword sF.mem (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 2)) = s.getReg .x29 ∧
      readDword sF.mem (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 3)) = s.getReg .x30 ∧
      readDword sF.mem (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 0)) = s.getReg r4 ∧
      readDword sF.mem (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 1)) = s.getReg r5 := by
  obtain ⟨s1, hs1, hcd1, hm1, hrm1, hp1, hco1, hr1⟩ :=
    obs_sd_step s idx .x26 .x7 0#12 (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 0)) hpc
      (by rw [hpc]; exact hc0) (by rw [hx26]; decide) (by rw [hram]; decide)
  obtain ⟨s2, hs2, hcd2, hm2, hrm2, hp2, hco2, hr2⟩ :=
    obs_sd_step s1 (idx + 1) .x26 .x28 8#12 (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 1)) hp1
      (by rw [hp1, hcd1]; exact hc1) (by rw [hr1, hx26]; decide) (by rw [hrm1, hram]; decide)
  obtain ⟨s3, hs3, hcd3, hm3, hrm3, hp3, hco3, hr3⟩ :=
    obs_sd_step s2 (idx + 2) .x26 .x29 16#12 (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 2)) hp2
      (by rw [hp2, hcd2, hcd1]; exact hc2) (by rw [hr2, hr1, hx26]; decide) (by rw [hrm2, hrm1, hram]; decide)
  obtain ⟨s4, hs4, hcd4, hm4, hrm4, hp4, hco4, hr4⟩ :=
    obs_sd_step s3 (idx + 3) .x26 .x30 24#12 (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 3)) hp3
      (by rw [hp3, hcd3, hcd2, hcd1]; exact hc3) (by rw [hr3, hr2, hr1, hx26]; decide) (by rw [hrm3, hrm2, hrm1, hram]; decide)
  obtain ⟨s5, hs5, hcd5, hm5, hrm5, hp5, hco5, hr5⟩ :=
    obs_sd_step s4 (idx + 4) .x25 r4 0#12 (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 0)) hp4
      (by rw [hp4, hcd4, hcd3, hcd2, hcd1]; exact hc4) (by rw [hr4, hr3, hr2, hr1, hx25]; decide) (by rw [hrm4, hrm3, hrm2, hrm1, hram]; decide)
  obtain ⟨s6, hs6, hcd6, hm6, _, hp6, hco6, hr6⟩ :=
    obs_sd_step s5 (idx + 5) .x25 r5 8#12 (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 1)) hp5
      (by rw [hp5, hcd5, hcd4, hcd3, hcd2, hcd1]; exact hc5) (by rw [hr5, hr4, hr3, hr2, hr1, hx25]; decide) (by rw [hrm5, hrm4, hrm3, hrm2, hrm1, hram]; decide)
  obtain ⟨s7, hs7, hcd7, hm7, _, hp7, hco7, hr7, hr7d⟩ :=
    obs_alu_step s6 (idx + 6) (.ADDI .x10 .x0 statusImm) .x10 (s6.getReg .x0 + BitVec.signExtend 64 statusImm)
      hp6 (by rw [hp6, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1]; exact hc6) trivial rfl rfl rfl
      (step_ADDI s6 .x10 .x0 statusImm (by rw [hp6, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1]; exact hc6))
  obtain ⟨s8, hs8, hcd8, hm8, _, hp8, hco8, hr8, hr8d⟩ :=
    obs_alu_step s7 (idx + 7) (.ADDI .x11 replyReg 0#12) .x11 (s7.getReg replyReg + BitVec.signExtend 64 0#12)
      hp7 (by rw [hp7, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1]; exact hc7) trivial rfl rfl rfl
      (step_ADDI s7 .x11 replyReg 0#12 (by rw [hp7, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1]; exact hc7))
  obtain ⟨s9, hs9, hcd9, hm9, _, hp9, hco9, hr9, hr9d⟩ :=
    obs_alu_step s8 (idx + 8) (.ADDI .x12 .x0 0#12) .x12 (s8.getReg .x0 + BitVec.signExtend 64 0#12)
      hp8 (by rw [hp8, hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1]; exact hc8) trivial rfl rfl rfl
      (step_ADDI s8 .x12 .x0 0#12 (by rw [hp8, hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1]; exact hc8))
  obtain ⟨s10, hs10, _, hm10, hp10, hco10, hr10⟩ :=
    obs_jalr_x0_step s9 (idx + 9) hp9 (by rw [hp9, hcd9, hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1]; exact hc9)
      (by rw [hr9 .x1 (by decide) (by decide), hr8 .x1 (by decide) (by decide), hr7 .x1 (by decide) (by decide),
              hr6, hr5, hr4, hr3, hr2, hr1, hx1])
  have hmAll : s10.mem =
      writeDword (writeDword (writeDword (writeDword (writeDword (writeDword s.mem
        (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 0)) (s.getReg .x7))
        (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 1)) (s.getReg .x28))
        (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 2)) (s.getReg .x29))
        (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 3)) (s.getReg .x30))
        (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 0)) (s.getReg r4))
        (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 1)) (s.getReg r5) := by
    simp only [hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1,
        hr5, hr4, hr3, hr2, hr1]
  have hreads := write6_regions s.mem (s.getReg .x7) (s.getReg .x28) (s.getReg .x29)
    (s.getReg .x30) (s.getReg r4) (s.getReg r5)
  have hrepVal : s7.getReg replyReg = s.getReg replyReg := by
    by_cases h0 : replyReg = .x0
    · subst h0; rfl
    · rw [hr7 replyReg h0 hrep10, hr6, hr5, hr4, hr3, hr2, hr1]
  refine ⟨s10, ?_, hp10,
    by rw [hco10, hco9, hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]; simp [CostVec.add],
    by rw [hr10, hr9 .x10 (by decide) (by decide), hr8 .x10 (by decide) (by decide), hr7d (by decide)]
       have hx0 : s6.getReg .x0 = 0#64 := rfl
       rw [hx0, BitVec.zero_add],
    by rw [hr10, hr9 .x11 (by decide) (by decide), hr8d (by decide), hrepVal]
       have hse : BitVec.signExtend 64 0#12 = 0#64 := by decide
       rw [hse, BitVec.add_zero],
    by rw [hr10, hr9d (by decide)]
       have hx0 : s8.getReg .x0 = 0#64 := rfl
       rw [hx0]; decide,
    by rw [hmAll]; exact hreads.1,
    by rw [hmAll]; exact hreads.2.1,
    by rw [hmAll]; exact hreads.2.2.1,
    by rw [hmAll]; exact hreads.2.2.2.1,
    by rw [hmAll]; exact hreads.2.2.2.2.1,
    by rw [hmAll]; exact hreads.2.2.2.2.2⟩
  exact stepNWithObs_cons hs1 (stepNWithObs_cons hs2 (stepNWithObs_cons hs3
    (stepNWithObs_cons hs4 (stepNWithObs_cons hs5 (stepNWithObs_cons hs6
      (stepNWithObs_cons hs7 (stepNWithObs_cons hs8 (stepNWithObs_cons hs9
        (stepNWithObs_cons hs10 rfl)))))))))

/-! ## 6. Unified Exact `stepNWithObs` Execution Theorem Over Arbitrary 6-Word States -/

private def execResult (b0 b1 b2 b3 closedW winnerW cmd a0 a1 : Word) :
    Nat × List ObsEvent × CostVec × Word × Word × List Word :=
  if cmd = 0#64 then
    if closedW ≠ 0#64 then
      (20, traceBidClosedReject, { alu := 5, mem := 12, branch := 3 }, 1#64, 0#64,
       [b0, b1, b2, b3, closedW, winnerW])
    else if ¬ BitVec.ult a0 4#64 then
      (22, traceBidOobReject, { alu := 6, mem := 12, branch := 4 }, 1#64, 0#64,
       [b0, b1, b2, b3, closedW, winnerW])
    else
      (46, traceBidAccept, { alu := 30, mem := 12, branch := 4 }, 0#64, 0#64,
       [ if a0 = 0#64 then a1 else b0
       , if a0 = 1#64 then a1 else b1
       , if a0 = 2#64 then a1 else b2
       , if a0 = 3#64 then a1 else b3
       , 0#64, 0#64 ])
  else if cmd = 1#64 then
    if closedW = 1#64 then
      (22, traceCloseReject, { alu := 6, mem := 12, branch := 4 }, 1#64, 0#64,
       [b0, b1, b2, b3, closedW, winnerW])
    else
      let w := argmax4 b0 b1 b2 b3
      (49, traceCloseAccept, { alu := 33, mem := 12, branch := 4 }, 0#64, w,
       [b0, b1, b2, b3, 1#64, w])
  else
    (22, traceUnknownCmd, { alu := 6, mem := 12, branch := 4 }, 1#64, 0#64,
     [b0, b1, b2, b3, closedW, winnerW])

private theorem auction_rv64_obs_exec (b0 b1 b2 b3 closedW winnerW cmd a0 a1 a2 : Word) :
    let res := execResult b0 b1 b2 b3 closedW winnerW cmd a0 a1
    let steps := res.1
    let tr := res.2.1
    let cost := res.2.2.1
    let stOut := res.2.2.2.1
    let repOut := res.2.2.2.2.1
    let postWs := res.2.2.2.2.2
    ∃ sF,
      stepNWithObs steps { initMachineState candidateWords [b0, b1, b2, b3, closedW, winnerW] cmd a0 a1 a2 with ramEnd := 0x40030000#64 } =
        some (sF, tr) ∧
      sF.pc = HALT_ADDR ∧
      sF.cost = cost ∧
      sF.getReg .x10 = stOut ∧
      sF.getReg .x11 = repOut ∧
      sF.getReg .x12 = 0#64 ∧
      readExtMachineRegionOutWords targetMachine sF.mem = postWs ∧
      readDword sF.mem (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 0)) = postWs.getD 0 0#64 ∧
      readDword sF.mem (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 1)) = postWs.getD 1 0#64 ∧
      readDword sF.mem (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 2)) = postWs.getD 2 0#64 ∧
      readDword sF.mem (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * 3)) = postWs.getD 3 0#64 ∧
      readDword sF.mem (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 0)) = postWs.getD 4 0#64 ∧
      readDword sF.mem (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * 1)) = postWs.getD 5 0#64 := by
  let s0 := { initMachineState candidateWords [b0, b1, b2, b3, closedW, winnerW] cmd a0 a1 a2 with ramEnd := 0x40030000#64 }
  have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
  have hram0 : s0.ramEnd = 0x40030000#64 := rfl
  have hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 0) := by
    change CODE_BASE = CODE_BASE + BitVec.ofNat 64 (4 * 0); decide
  have hx1_0 : s0.getReg .x1 = HALT_ADDR := rfl
  have hx10_0 : s0.getReg .x10 = IN_BASE := rfl
  have hx12_0 : s0.getReg .x12 = cmd := rfl
  have hx13_0 : s0.getReg .x13 = a0 := rfl
  have hx14_0 : s0.getReg .x14 = a1 := rfl
  have hmem0 : s0.mem = initMemWords IN_BASE [b0, b1, b2, b3, closedW, winnerW] := rfl
  have hrd0 : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * 0)) = b0 :=
    readDword_initMemWords IN_BASE [b0, b1, b2, b3, closedW, winnerW] 0 (by simp) (by simp)
  have hrd1 : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * 1)) = b1 :=
    readDword_initMemWords IN_BASE [b0, b1, b2, b3, closedW, winnerW] 1 (by simp) (by simp)
  have hrd2 : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * 2)) = b2 :=
    readDword_initMemWords IN_BASE [b0, b1, b2, b3, closedW, winnerW] 2 (by simp) (by simp)
  have hrd3 : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * 3)) = b3 :=
    readDword_initMemWords IN_BASE [b0, b1, b2, b3, closedW, winnerW] 3 (by simp) (by simp)
  have hrd4 : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * 4)) = closedW :=
    readDword_initMemWords IN_BASE [b0, b1, b2, b3, closedW, winnerW] 4 (by simp) (by simp)
  have hrd5 : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * 5)) = winnerW :=
    readDword_initMemWords IN_BASE [b0, b1, b2, b3, closedW, winnerW] 5 (by simp) (by simp)
  obtain ⟨s6, hrun6, hcd6, _, hrm6, hp6, hco6, hx7_6, hx28_6, hx29_6, hx30_6, hx5_6, hx6_6,
          hx1_6, hx12_6, hx13_6, hx14_6, hx25_6, hx26_6⟩ :=
    exec_load6 s0 b0 b1 b2 b3 closedW winnerW hcode0 hpc0 hx10_0 hrd0 hrd1 hrd2 hrd3 hrd4 hrd5
  rw [hx1_0] at hx1_6; rw [hx12_0] at hx12_6; rw [hx13_0] at hx13_6; rw [hx14_0] at hx14_6
  rw [hram0] at hrm6
  have hcode6 : s6.code = loadWords CODE_BASE candidateWords := hcd6.trans hcode0
  have hcost0 : s0.cost = CostVec.zero := rfl
  rw [hcost0] at hco6
  -- 8: BEQ x12, x0, 16 (cmd == 0 -> idx 12)
  have hc6 : s6.code s6.pc = some (encode (.BEQ .x12 .x0 16#13)) := by
    rw [hp6]; exact code_at s6 hcode6 8 (by decide) _ rfl
  have hx0_6 : s6.getReg .x0 = 0#64 := rfl
  by_cases hcmd0 : cmd = 0#64
  · -- Branch cmd == 0 -> idx 12
    have hbeq6 : (s6.getReg .x12 == s6.getReg .x0) = true := by rw [hx12_6, hx0_6, hcmd0]; decide
    have ht6 : s6.pc + BitVec.signExtend 64 16#13 = CODE_BASE + BitVec.ofNat 64 (4 * 12) := by rw [hp6]; decide
    have hstep6 : step s6 = some ((s6.setPC (CODE_BASE + BitVec.ofNat 64 (4 * 12))).addCost { branch := 1 }) := by
      have h := step_BEQ s6 .x12 .x0 16#13 hc6 (by decide) (fun _ => by rw [ht6]; decide)
      rw [hbeq6, ht6] at h; exact h
    obtain ⟨s7, hs7, hcd7, _, hrm7, hp7, hco7, hr7⟩ :=
      obs_branch_step s6 8 (.BEQ .x12 .x0 16#13) _ hp6 hc6 (by unfold Instr.validEncoding; decide) rfl rfl rfl hstep6
    have hcode7 : s7.code = loadWords CODE_BASE candidateWords := hcd7.trans hcode6
    -- 12: BNE x5, x0, 300 (closedW != 0 -> idx 87)
    have hc10 : s7.code s7.pc = some (encode (.BNE .x5 .x0 300#13)) := by
      rw [hp7]; exact code_at s7 hcode7 12 (by decide) _ rfl
    have hx0_7 : s7.getReg .x0 = 0#64 := rfl
    by_cases hclNe : closedW ≠ 0#64
    · -- Path B: bid reject on closed != 0
      have hbne10 : (s7.getReg .x5 != s7.getReg .x0) = true := by
        rw [hr7, hx5_6, hx0_7]; exact bne_iff_ne.mpr hclNe
      have ht10 : s7.pc + BitVec.signExtend 64 300#13 = CODE_BASE + BitVec.ofNat 64 (4 * 87) := by rw [hp7]; decide
      have hstep10 : step s7 = some ((s7.setPC (CODE_BASE + BitVec.ofNat 64 (4 * 87))).addCost { branch := 1 }) := by
        have h := step_BNE s7 .x5 .x0 300#13 hc10 (by decide) (fun _ => by rw [ht10]; decide)
        rw [hbne10, ht10] at h; exact h
      obtain ⟨s8, hs8, hcd8, _, hrm8, hp8, hco8, hr8⟩ :=
        obs_branch_step s7 12 (.BNE .x5 .x0 300#13) _ hp7 hc10 (by unfold Instr.validEncoding; decide) rfl rfl rfl hstep10
      have hcode8 : s8.code = loadWords CODE_BASE candidateWords := hcd8.trans hcode7
      obtain ⟨sF, hrunF, hpF, hcoF, hx10F, hx11F, hx12F, hr0, hr1, hr2, hr3, hr4, hr5⟩ :=
        exec_store_ret s8 87 .x5 .x6 1#12 .x0 hp8 (by rw [hrm8, hrm7, hrm6])
          (by rw [hr8, hr7, hx1_6]) (by rw [hr8, hr7, hx25_6]) (by rw [hr8, hr7, hx26_6]) (by decide)
          (code_at s8 hcode8 87 (by decide) _ rfl) (code_at s8 hcode8 88 (by decide) _ rfl)
          (code_at s8 hcode8 89 (by decide) _ rfl) (code_at s8 hcode8 90 (by decide) _ rfl)
          (code_at s8 hcode8 91 (by decide) _ rfl) (code_at s8 hcode8 92 (by decide) _ rfl)
          (code_at s8 hcode8 93 (by decide) _ rfl) (code_at s8 hcode8 94 (by decide) _ rfl)
          (code_at s8 hcode8 95 (by decide) _ rfl) (code_at s8 hcode8 96 (by decide) _ rfl)
      have hresEq : execResult b0 b1 b2 b3 closedW winnerW cmd a0 a1 =
          (20, traceBidClosedReject, { alu := 5, mem := 12, branch := 3 }, 1#64, 0#64,
           [b0, b1, b2, b3, closedW, winnerW]) := by
        unfold execResult; simp [hcmd0, hclNe]
      dsimp only; rw [hresEq]
      rw [hr8, hr7, hx7_6] at hr0; rw [hr8, hr7, hx28_6] at hr1; rw [hr8, hr7, hx29_6] at hr2
      rw [hr8, hr7, hx30_6] at hr3; rw [hr8, hr7, hx5_6] at hr4; rw [hr8, hr7, hx6_6] at hr5
      refine ⟨sF, ?_, hpF, ?_, by rw [hx10F]; exact (by decide : BitVec.signExtend 64 1#12 = 1#64), hx11F, hx12F,
        readRegionOutWords_6 sF.mem _ _ _ _ _ _ hr0 hr1 hr2 hr3 hr4 hr5, hr0, hr1, hr2, hr3, hr4, hr5⟩
      · change stepNWithObs (8 + 12) s0 = _
        rw [stepNWithObs_add 8 12 s0, hrun6]; dsimp only [Option.bind, Option.map]
        have h12 : stepNWithObs 12 s6 = some (sF, [obsBranch 8, obsBranch 12] ++ obsStoreRet 87) :=
          stepNWithObs_cons hs7 (stepNWithObs_cons hs8 hrunF)
        rw [h12]; rfl
      · rw [hcoF, hco8, hco7, hco6]; rfl
    · -- closedW == 0
      have hcl0 : closedW = 0#64 := Classical.not_not.mp hclNe
      have hbne10 : (s7.getReg .x5 != s7.getReg .x0) = false := by
        rw [hr7, hx5_6, hx0_7, hcl0]; decide
      have hstep10 : step s7 = some ((s7.setPC (s7.pc + 4#64)).addCost { branch := 1 }) := by
        have h := step_BNE s7 .x5 .x0 300#13 hc10 (by decide) (fun htr => by rw [hbne10] at htr; exact Bool.noConfusion htr)
        rw [hbne10] at h; exact h
      obtain ⟨s8, hs8, hcd8, _, hrm8, hp8', hco8, hr8⟩ :=
        obs_branch_step s7 12 (.BNE .x5 .x0 300#13) _ hp7 hc10 (by unfold Instr.validEncoding; decide) rfl rfl rfl hstep10
      have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 13) := by rw [hp8', hp7]; decide
      have hcode8 : s8.code = loadWords CODE_BASE candidateWords := hcd8.trans hcode7
      -- 13: ADDI x20, x0, 4
      have hc11 : s8.code s8.pc = some (encode (.ADDI .x20 .x0 4#12)) := by
        rw [hp8]; exact code_at s8 hcode8 13 (by decide) _ rfl
      obtain ⟨s9, hs9, hcd9, _, hrm9, hp9, hco9, hr9, hr9d⟩ :=
        obs_alu_step s8 13 (.ADDI .x20 .x0 4#12) .x20 (s8.getReg .x0 + BitVec.signExtend 64 4#12)
          hp8 hc11 trivial rfl rfl rfl (step_ADDI s8 .x20 .x0 4#12 hc11)
      have hx20_9 : s9.getReg .x20 = 4#64 := by
        rw [hr9d (by decide)]; have hx0 : s8.getReg .x0 = 0#64 := rfl; rw [hx0]; decide
      have hx13_9 : s9.getReg .x13 = a0 := by rw [hr9 .x13 (by decide) (by decide), hr8, hr7, hx13_6]
      have hcode9 : s9.code = loadWords CODE_BASE candidateWords := hcd9.trans hcode8
      -- 14: BGEU x13, x20, 292 (a0 >= 4 -> idx 87)
      have hc12 : s9.code s9.pc = some (encode (.BGEU .x13 .x20 292#13)) := by
        rw [hp9]; exact code_at s9 hcode9 14 (by decide) _ rfl
      by_cases hlt4 : BitVec.ult a0 4#64
      · -- Path A: bid accept (cmd=0, closed=0, a0 < 4)
        have hultT : BitVec.ult (s9.getReg .x13) (s9.getReg .x20) = true := by rw [hx13_9, hx20_9]; exact hlt4
        have hstep12 : step s9 = some ((s9.setPC (s9.pc + 4#64)).addCost { branch := 1 }) := by
          have h := step_BGEU s9 .x13 .x20 292#13 hc12 (by decide)
            (fun hnt => by rw [hultT] at hnt; exact Bool.noConfusion hnt)
          rw [hultT] at h; exact h
        obtain ⟨s10, hs10, hcd10, _, hrm10, hp10', hco10, hr10⟩ :=
          obs_branch_step s9 14 (.BGEU .x13 .x20 292#13) _ hp9 hc12 (by unfold Instr.validEncoding; decide) rfl rfl rfl hstep12
        have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 15) := by rw [hp10', hp9]; decide
        have hcode10 : s10.code = loadWords CODE_BASE candidateWords := hcd10.trans hcode9
        -- 4 branchless mask blocks (indices 15..38)
        obtain ⟨sA, hrunA, hcdA, _, hrmA, hpA, hcoA, hAreg, hAoth⟩ :=
          exec_mask_slot s10 15 0#12 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) hp10
            (code_at s10 hcode10 15 (by decide) _ rfl) (code_at s10 hcode10 16 (by decide) _ rfl)
            (code_at s10 hcode10 17 (by decide) _ rfl) (code_at s10 hcode10 18 (by decide) _ rfl)
            (code_at s10 hcode10 19 (by decide) _ rfl) (code_at s10 hcode10 20 (by decide) _ rfl)
        have hcodeA : sA.code = loadWords CODE_BASE candidateWords := hcdA.trans hcode10
        obtain ⟨sB, hrunB, hcdB, _, hrmB, hpB, hcoB, hBreg, hBoth⟩ :=
          exec_mask_slot sA 21 1#12 .x28 (by decide) (by decide) (by decide) (by decide) (by decide) hpA
            (code_at sA hcodeA 21 (by decide) _ rfl) (code_at sA hcodeA 22 (by decide) _ rfl)
            (code_at sA hcodeA 23 (by decide) _ rfl) (code_at sA hcodeA 24 (by decide) _ rfl)
            (code_at sA hcodeA 25 (by decide) _ rfl) (code_at sA hcodeA 26 (by decide) _ rfl)
        have hcodeB : sB.code = loadWords CODE_BASE candidateWords := hcdB.trans hcodeA
        obtain ⟨sC, hrunC, hcdC, _, hrmC, hpC, hcoC, hCreg, hCoth⟩ :=
          exec_mask_slot sB 27 2#12 .x29 (by decide) (by decide) (by decide) (by decide) (by decide) hpB
            (code_at sB hcodeB 27 (by decide) _ rfl) (code_at sB hcodeB 28 (by decide) _ rfl)
            (code_at sB hcodeB 29 (by decide) _ rfl) (code_at sB hcodeB 30 (by decide) _ rfl)
            (code_at sB hcodeB 31 (by decide) _ rfl) (code_at sB hcodeB 32 (by decide) _ rfl)
        have hcodeC : sC.code = loadWords CODE_BASE candidateWords := hcdC.trans hcodeB
        obtain ⟨sD, hrunD, hcdD, _, hrmD, hpD, hcoD, hDreg, hDoth⟩ :=
          exec_mask_slot sC 33 3#12 .x30 (by decide) (by decide) (by decide) (by decide) (by decide) hpC
            (code_at sC hcodeC 33 (by decide) _ rfl) (code_at sC hcodeC 34 (by decide) _ rfl)
            (code_at sC hcodeC 35 (by decide) _ rfl) (code_at sC hcodeC 36 (by decide) _ rfl)
            (code_at sC hcodeC 37 (by decide) _ rfl) (code_at sC hcodeC 38 (by decide) _ rfl)
        have hcodeD : sD.code = loadWords CODE_BASE candidateWords := hcdD.trans hcodeC
        -- Register tracking into sD
        have hs10x13 : s10.getReg .x13 = a0 := by rw [hr10, hx13_9]
        have hs10x14 : s10.getReg .x14 = a1 := by rw [hr10, hr9 .x14 (by decide) (by decide), hr8, hr7, hx14_6]
        have hs10x7  : s10.getReg .x7  = b0 := by rw [hr10, hr9 .x7 (by decide) (by decide), hr8, hr7, hx7_6]
        have hs10x28 : s10.getReg .x28 = b1 := by rw [hr10, hr9 .x28 (by decide) (by decide), hr8, hr7, hx28_6]
        have hs10x29 : s10.getReg .x29 = b2 := by rw [hr10, hr9 .x29 (by decide) (by decide), hr8, hr7, hx29_6]
        have hs10x30 : s10.getReg .x30 = b3 := by rw [hr10, hr9 .x30 (by decide) (by decide), hr8, hr7, hx30_6]
        have hDx1  : sD.getReg .x1  = HALT_ADDR := by
          rw [hDoth .x1 (by decide) (by decide) (by decide) (by decide), hCoth .x1 (by decide) (by decide) (by decide) (by decide),
              hBoth .x1 (by decide) (by decide) (by decide) (by decide), hAoth .x1 (by decide) (by decide) (by decide) (by decide),
              hr10, hr9 .x1 (by decide) (by decide), hr8, hr7, hx1_6]
        have hDx25 : sD.getReg .x25 = PUBLIC_OUT_BASE := by
          rw [hDoth .x25 (by decide) (by decide) (by decide) (by decide), hCoth .x25 (by decide) (by decide) (by decide) (by decide),
              hBoth .x25 (by decide) (by decide) (by decide) (by decide), hAoth .x25 (by decide) (by decide) (by decide) (by decide),
              hr10, hr9 .x25 (by decide) (by decide), hr8, hr7, hx25_6]
        have hDx26 : sD.getReg .x26 = SECRET_STATE_BASE := by
          rw [hDoth .x26 (by decide) (by decide) (by decide) (by decide), hCoth .x26 (by decide) (by decide) (by decide) (by decide),
              hBoth .x26 (by decide) (by decide) (by decide) (by decide), hAoth .x26 (by decide) (by decide) (by decide) (by decide),
              hr10, hr9 .x26 (by decide) (by decide), hr8, hr7, hx26_6]
        have hDx7  : sD.getReg .x7  = if a0 = 0#64 then a1 else b0 := by
          rw [hDoth .x7 (by decide) (by decide) (by decide) (by decide), hCoth .x7 (by decide) (by decide) (by decide) (by decide),
              hBoth .x7 (by decide) (by decide) (by decide) (by decide), hAreg, hs10x13, hs10x14, hs10x7]; rfl
        have hDx28 : sD.getReg .x28 = if a0 = 1#64 then a1 else b1 := by
          rw [hDoth .x28 (by decide) (by decide) (by decide) (by decide), hCoth .x28 (by decide) (by decide) (by decide) (by decide),
              hBreg, hAoth .x13 (by decide) (by decide) (by decide) (by decide),
              hAoth .x14 (by decide) (by decide) (by decide) (by decide),
              hAoth .x28 (by decide) (by decide) (by decide) (by decide), hs10x13, hs10x14, hs10x28]; rfl
        have hDx29 : sD.getReg .x29 = if a0 = 2#64 then a1 else b2 := by
          rw [hDoth .x29 (by decide) (by decide) (by decide) (by decide), hCreg,
              hBoth .x13 (by decide) (by decide) (by decide) (by decide), hAoth .x13 (by decide) (by decide) (by decide) (by decide),
              hBoth .x14 (by decide) (by decide) (by decide) (by decide), hAoth .x14 (by decide) (by decide) (by decide) (by decide),
              hBoth .x29 (by decide) (by decide) (by decide) (by decide), hAoth .x29 (by decide) (by decide) (by decide) (by decide),
              hs10x13, hs10x14, hs10x29]; rfl
        have hDx30 : sD.getReg .x30 = if a0 = 3#64 then a1 else b3 := by
          rw [hDreg,
              hCoth .x13 (by decide) (by decide) (by decide) (by decide), hBoth .x13 (by decide) (by decide) (by decide) (by decide), hAoth .x13 (by decide) (by decide) (by decide) (by decide),
              hCoth .x14 (by decide) (by decide) (by decide) (by decide), hBoth .x14 (by decide) (by decide) (by decide) (by decide), hAoth .x14 (by decide) (by decide) (by decide) (by decide),
              hCoth .x30 (by decide) (by decide) (by decide) (by decide), hBoth .x30 (by decide) (by decide) (by decide) (by decide), hAoth .x30 (by decide) (by decide) (by decide) (by decide),
              hs10x13, hs10x14, hs10x30]; rfl
        -- Store 6 words + return (idx 39..48)
        obtain ⟨sF, hrunF, hpF, hcoF, hx10F, hx11F, hx12F, hr0, hr1, hr2, hr3, hr4, hr5⟩ :=
          exec_store_ret sD 39 .x0 .x0 0#12 .x0 hpD (by rw [hrmD, hrmC, hrmB, hrmA, hrm10, hrm9, hrm8, hrm7, hrm6])
            hDx1 hDx25 hDx26 (by decide)
            (code_at sD hcodeD 39 (by decide) _ rfl) (code_at sD hcodeD 40 (by decide) _ rfl)
            (code_at sD hcodeD 41 (by decide) _ rfl) (code_at sD hcodeD 42 (by decide) _ rfl)
            (code_at sD hcodeD 43 (by decide) _ rfl) (code_at sD hcodeD 44 (by decide) _ rfl)
            (code_at sD hcodeD 45 (by decide) _ rfl) (code_at sD hcodeD 46 (by decide) _ rfl)
            (code_at sD hcodeD 47 (by decide) _ rfl) (code_at sD hcodeD 48 (by decide) _ rfl)
        rw [hDx7] at hr0; rw [hDx28] at hr1; rw [hDx29] at hr2; rw [hDx30] at hr3
        have hresEq : execResult b0 b1 b2 b3 closedW winnerW cmd a0 a1 =
            (46, traceBidAccept, { alu := 30, mem := 12, branch := 4 }, 0#64, 0#64,
             [ if a0 = 0#64 then a1 else b0
             , if a0 = 1#64 then a1 else b1
             , if a0 = 2#64 then a1 else b2
             , if a0 = 3#64 then a1 else b3
             , 0#64, 0#64 ]) := by
          unfold execResult; simp [hcmd0, hcl0, hlt4]
        dsimp only; rw [hresEq]
        refine ⟨sF, ?_, hpF, ?_, by rw [hx10F]; exact (by decide : BitVec.signExtend 64 0#12 = 0#64), hx11F, hx12F,
          readRegionOutWords_6 sF.mem _ _ _ _ _ _ hr0 hr1 hr2 hr3 hr4 hr5, hr0, hr1, hr2, hr3, hr4, hr5⟩
        · have hmid : stepNWithObs 34 s10 = some (sF, obsMaskSlot 15 ++ obsMaskSlot 21 ++ obsMaskSlot 27 ++ obsMaskSlot 33 ++ obsStoreRet 39) := by
            rw [show (34 : Nat) = 6 + (6 + (6 + (6 + 10))) by decide]
            rw [stepNWithObs_add, hrunA]; dsimp only [Option.bind, Option.map]
            rw [stepNWithObs_add, hrunB]; dsimp only [Option.bind, Option.map]
            rw [stepNWithObs_add, hrunC]; dsimp only [Option.bind, Option.map]
            rw [stepNWithObs_add, hrunD]; dsimp only [Option.bind, Option.map]
            rw [hrunF]; simp [List.append_assoc]
          have hpre : stepNWithObs 38 s6 = some (sF, [obsBranch 8, obsBranch 12, obsAlu 13, obsBranch 14] ++
              (obsMaskSlot 15 ++ obsMaskSlot 21 ++ obsMaskSlot 27 ++ obsMaskSlot 33 ++ obsStoreRet 39)) :=
            stepNWithObs_cons hs7 (stepNWithObs_cons hs8 (stepNWithObs_cons hs9 (stepNWithObs_cons hs10 hmid)))
          rw [show (46 : Nat) = 8 + 38 by decide, stepNWithObs_add, hrun6]; dsimp only [Option.bind, Option.map]
          rw [hpre]; simp [traceBidAccept, List.append_assoc]
        · rw [hcoF, hcoD, hcoC, hcoB, hcoA, hco10, hco9, hco8, hco7, hco6]; rfl
      · -- Path C: bid reject on a0 >= 4
        have hultF : BitVec.ult (s9.getReg .x13) (s9.getReg .x20) = false := by
          rw [hx13_9, hx20_9]; exact Bool.eq_false_iff.mpr hlt4
        have ht12 : s9.pc + BitVec.signExtend 64 292#13 = CODE_BASE + BitVec.ofNat 64 (4 * 87) := by rw [hp9]; decide
        have hstep12 : step s9 = some ((s9.setPC (CODE_BASE + BitVec.ofNat 64 (4 * 87))).addCost { branch := 1 }) := by
          have h := step_BGEU s9 .x13 .x20 292#13 hc12 (by decide) (fun _ => by rw [ht12]; decide)
          rw [hultF, ht12] at h; exact h
        obtain ⟨s10, hs10, hcd10, _, hrm10, hp10, hco10, hr10⟩ :=
          obs_branch_step s9 14 (.BGEU .x13 .x20 292#13) _ hp9 hc12 (by unfold Instr.validEncoding; decide) rfl rfl rfl hstep12
        have hcode10 : s10.code = loadWords CODE_BASE candidateWords := hcd10.trans hcode9
        obtain ⟨sF, hrunF, hpF, hcoF, hx10F, hx11F, hx12F, hr0, hr1, hr2, hr3, hr4, hr5⟩ :=
          exec_store_ret s10 87 .x5 .x6 1#12 .x0 hp10 (by rw [hrm10, hrm9, hrm8, hrm7, hrm6])
            (by rw [hr10, hr9 .x1 (by decide) (by decide), hr8, hr7, hx1_6])
            (by rw [hr10, hr9 .x25 (by decide) (by decide), hr8, hr7, hx25_6])
            (by rw [hr10, hr9 .x26 (by decide) (by decide), hr8, hr7, hx26_6]) (by decide)
            (code_at s10 hcode10 87 (by decide) _ rfl) (code_at s10 hcode10 88 (by decide) _ rfl)
            (code_at s10 hcode10 89 (by decide) _ rfl) (code_at s10 hcode10 90 (by decide) _ rfl)
            (code_at s10 hcode10 91 (by decide) _ rfl) (code_at s10 hcode10 92 (by decide) _ rfl)
            (code_at s10 hcode10 93 (by decide) _ rfl) (code_at s10 hcode10 94 (by decide) _ rfl)
            (code_at s10 hcode10 95 (by decide) _ rfl) (code_at s10 hcode10 96 (by decide) _ rfl)
        rw [hr10, hr9 .x7 (by decide) (by decide), hr8, hr7, hx7_6] at hr0
        rw [hr10, hr9 .x28 (by decide) (by decide), hr8, hr7, hx28_6] at hr1
        rw [hr10, hr9 .x29 (by decide) (by decide), hr8, hr7, hx29_6] at hr2
        rw [hr10, hr9 .x30 (by decide) (by decide), hr8, hr7, hx30_6] at hr3
        rw [hr10, hr9 .x5 (by decide) (by decide), hr8, hr7, hx5_6] at hr4
        rw [hr10, hr9 .x6 (by decide) (by decide), hr8, hr7, hx6_6] at hr5
        have hresEq : execResult b0 b1 b2 b3 closedW winnerW cmd a0 a1 =
            (22, traceBidOobReject, { alu := 6, mem := 12, branch := 4 }, 1#64, 0#64,
             [b0, b1, b2, b3, closedW, winnerW]) := by
          unfold execResult; simp [hcmd0, hcl0, hlt4]
        dsimp only; rw [hresEq]
        refine ⟨sF, ?_, hpF, ?_, by rw [hx10F]; exact (by decide : BitVec.signExtend 64 1#12 = 1#64), hx11F, hx12F,
          readRegionOutWords_6 sF.mem _ _ _ _ _ _ hr0 hr1 hr2 hr3 hr4 hr5, hr0, hr1, hr2, hr3, hr4, hr5⟩
        · have h14 : stepNWithObs 14 s6 = some (sF, [obsBranch 8, obsBranch 12, obsAlu 13, obsBranch 14] ++ obsStoreRet 87) :=
            stepNWithObs_cons hs7 (stepNWithObs_cons hs8 (stepNWithObs_cons hs9 (stepNWithObs_cons hs10 hrunF)))
          rw [show (22 : Nat) = 8 + 14 by decide, stepNWithObs_add, hrun6]; dsimp only [Option.bind, Option.map]
          rw [h14]; rfl
        · rw [hcoF, hco10, hco9, hco8, hco7, hco6]; rfl
  · -- cmd != 0 -> fall through to idx 9
    have hbeq6 : (s6.getReg .x12 == s6.getReg .x0) = false := by
      rw [hx12_6, hx0_6]; exact beq_false_of_ne hcmd0
    have hstep6 : step s6 = some ((s6.setPC (s6.pc + 4#64)).addCost { branch := 1 }) := by
      have h := step_BEQ s6 .x12 .x0 16#13 hc6 (by decide) (fun htr => by rw [hbeq6] at htr; exact Bool.noConfusion htr)
      rw [hbeq6] at h; exact h
    obtain ⟨s7, hs7, hcd7, _, hrm7, hp7', hco7, hr7⟩ :=
      obs_branch_step s6 8 (.BEQ .x12 .x0 16#13) _ hp6 hc6 (by unfold Instr.validEncoding; decide) rfl rfl rfl hstep6
    have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 9) := by rw [hp7', hp6]; decide
    have hcode7 : s7.code = loadWords CODE_BASE candidateWords := hcd7.trans hcode6
    -- 9: ADDI x20, x0, 1
    have hc7 : s7.code s7.pc = some (encode (.ADDI .x20 .x0 1#12)) := by
      rw [hp7]; exact code_at s7 hcode7 9 (by decide) _ rfl
    obtain ⟨s8, hs8, hcd8, _, hrm8, hp8, hco8, hr8, hr8d⟩ :=
      obs_alu_step s7 9 (.ADDI .x20 .x0 1#12) .x20 (s7.getReg .x0 + BitVec.signExtend 64 1#12)
        hp7 hc7 trivial rfl rfl rfl (step_ADDI s7 .x20 .x0 1#12 hc7)
    have hx20_8 : s8.getReg .x20 = 1#64 := by
      rw [hr8d (by decide)]; have hx0 : s7.getReg .x0 = 0#64 := rfl; rw [hx0]; decide
    have hx12_8 : s8.getReg .x12 = cmd := by rw [hr8 .x12 (by decide) (by decide), hr7, hx12_6]
    have hcode8 : s8.code = loadWords CODE_BASE candidateWords := hcd8.trans hcode7
    -- 10: BEQ x12, x20, 156 (cmd == 1 -> idx 49)
    have hc8 : s8.code s8.pc = some (encode (.BEQ .x12 .x20 156#13)) := by
      rw [hp8]; exact code_at s8 hcode8 10 (by decide) _ rfl
    by_cases hcmd1 : cmd = 1#64
    · -- Branch cmd == 1 -> idx 49
      have hbeq8 : (s8.getReg .x12 == s8.getReg .x20) = true := by rw [hx12_8, hx20_8, hcmd1]; decide
      have ht8 : s8.pc + BitVec.signExtend 64 156#13 = CODE_BASE + BitVec.ofNat 64 (4 * 49) := by rw [hp8]; decide
      have hstep8 : step s8 = some ((s8.setPC (CODE_BASE + BitVec.ofNat 64 (4 * 49))).addCost { branch := 1 }) := by
        have h := step_BEQ s8 .x12 .x20 156#13 hc8 (by decide) (fun _ => by rw [ht8]; decide)
        rw [hbeq8, ht8] at h; exact h
      obtain ⟨s9, hs9, hcd9, _, hrm9, hp9, hco9, hr9⟩ :=
        obs_branch_step s8 10 (.BEQ .x12 .x20 156#13) _ hp8 hc8 (by unfold Instr.validEncoding; decide) rfl rfl rfl hstep8
      have hcode9 : s9.code = loadWords CODE_BASE candidateWords := hcd9.trans hcode8
      -- 49: BEQ x5, x20, 152 (closedW == 1 -> idx 87)
      have hc47 : s9.code s9.pc = some (encode (.BEQ .x5 .x20 152#13)) := by
        rw [hp9]; exact code_at s9 hcode9 49 (by decide) _ rfl
      have hx5_9 : s9.getReg .x5 = closedW := by rw [hr9, hr8 .x5 (by decide) (by decide), hr7, hx5_6]
      have hx20_9 : s9.getReg .x20 = 1#64 := by rw [hr9, hx20_8]
      by_cases hcl1 : closedW = 1#64
      · -- Path E: close reject on closedW == 1
        have hbeq47 : (s9.getReg .x5 == s9.getReg .x20) = true := by rw [hx5_9, hx20_9, hcl1]; decide
        have ht47 : s9.pc + BitVec.signExtend 64 152#13 = CODE_BASE + BitVec.ofNat 64 (4 * 87) := by rw [hp9]; decide
        have hstep47 : step s9 = some ((s9.setPC (CODE_BASE + BitVec.ofNat 64 (4 * 87))).addCost { branch := 1 }) := by
          have h := step_BEQ s9 .x5 .x20 152#13 hc47 (by decide) (fun _ => by rw [ht47]; decide)
          rw [hbeq47, ht47] at h; exact h
        obtain ⟨s10, hs10, hcd10, _, hrm10, hp10, hco10, hr10⟩ :=
          obs_branch_step s9 49 (.BEQ .x5 .x20 152#13) _ hp9 hc47 (by unfold Instr.validEncoding; decide) rfl rfl rfl hstep47
        have hcode10 : s10.code = loadWords CODE_BASE candidateWords := hcd10.trans hcode9
        obtain ⟨sF, hrunF, hpF, hcoF, hx10F, hx11F, hx12F, hr0, hr1, hr2, hr3, hr4, hr5⟩ :=
          exec_store_ret s10 87 .x5 .x6 1#12 .x0 hp10 (by rw [hrm10, hrm9, hrm8, hrm7, hrm6])
            (by rw [hr10, hr9, hr8 .x1 (by decide) (by decide), hr7, hx1_6])
            (by rw [hr10, hr9, hr8 .x25 (by decide) (by decide), hr7, hx25_6])
            (by rw [hr10, hr9, hr8 .x26 (by decide) (by decide), hr7, hx26_6]) (by decide)
            (code_at s10 hcode10 87 (by decide) _ rfl) (code_at s10 hcode10 88 (by decide) _ rfl)
            (code_at s10 hcode10 89 (by decide) _ rfl) (code_at s10 hcode10 90 (by decide) _ rfl)
            (code_at s10 hcode10 91 (by decide) _ rfl) (code_at s10 hcode10 92 (by decide) _ rfl)
            (code_at s10 hcode10 93 (by decide) _ rfl) (code_at s10 hcode10 94 (by decide) _ rfl)
            (code_at s10 hcode10 95 (by decide) _ rfl) (code_at s10 hcode10 96 (by decide) _ rfl)
        rw [hr10, hr9, hr8 .x7 (by decide) (by decide), hr7, hx7_6] at hr0
        rw [hr10, hr9, hr8 .x28 (by decide) (by decide), hr7, hx28_6] at hr1
        rw [hr10, hr9, hr8 .x29 (by decide) (by decide), hr7, hx29_6] at hr2
        rw [hr10, hr9, hr8 .x30 (by decide) (by decide), hr7, hx30_6] at hr3
        rw [hr10, hx5_9] at hr4
        rw [hr10, hr9, hr8 .x6 (by decide) (by decide), hr7, hx6_6] at hr5
        have hresEq : execResult b0 b1 b2 b3 closedW winnerW cmd a0 a1 =
            (22, traceCloseReject, { alu := 6, mem := 12, branch := 4 }, 1#64, 0#64,
             [b0, b1, b2, b3, closedW, winnerW]) := by
          unfold execResult; simp [hcmd1, hcl1]
        dsimp only; rw [hresEq]
        refine ⟨sF, ?_, hpF, ?_, by rw [hx10F]; exact (by decide : BitVec.signExtend 64 1#12 = 1#64), hx11F, hx12F,
          readRegionOutWords_6 sF.mem _ _ _ _ _ _ hr0 hr1 hr2 hr3 hr4 hr5, hr0, hr1, hr2, hr3, hr4, hr5⟩
        · have h14 : stepNWithObs 14 s6 = some (sF, [obsBranch 8, obsAlu 9, obsBranch 10, obsBranch 49] ++ obsStoreRet 87) :=
            stepNWithObs_cons hs7 (stepNWithObs_cons hs8 (stepNWithObs_cons hs9 (stepNWithObs_cons hs10 hrunF)))
          rw [show (22 : Nat) = 8 + 14 by decide, stepNWithObs_add, hrun6]; dsimp only [Option.bind, Option.map]
          rw [h14]; rfl
        · rw [hcoF, hco10, hco9, hco8, hco7, hco6]; rfl
      · -- Path D: close accept (closedW != 1 -> branchless argmax4 + store closed=1, winner=argmax4)
        have hbeq47 : (s9.getReg .x5 == s9.getReg .x20) = false := by
          rw [hx5_9, hx20_9]; exact beq_false_of_ne hcl1
        have hstep47 : step s9 = some ((s9.setPC (s9.pc + 4#64)).addCost { branch := 1 }) := by
          have h := step_BEQ s9 .x5 .x20 152#13 hc47 (by decide) (fun htr => by rw [hbeq47] at htr; exact Bool.noConfusion htr)
          rw [hbeq47] at h; exact h
        obtain ⟨s10, hs10, hcd10, _, hrm10, hp10', hco10, hr10⟩ :=
          obs_branch_step s9 49 (.BEQ .x5 .x20 152#13) _ hp9 hc47 (by unfold Instr.validEncoding; decide) rfl rfl rfl hstep47
        have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 50) := by rw [hp10', hp9]; decide
        have hcode10 : s10.code = loadWords CODE_BASE candidateWords := hcd10.trans hcode9
        -- 50: ADDI x20, x7, 0
        have hc48 : s10.code s10.pc = some (encode (.ADDI .x20 .x7 0#12)) := by
          rw [hp10]; exact code_at s10 hcode10 50 (by decide) _ rfl
        obtain ⟨s11, hs11, hcd11, _, hrm11, hp11, hco11, hr11, hr11d⟩ :=
          obs_alu_step s10 50 (.ADDI .x20 .x7 0#12) .x20 (s10.getReg .x7 + BitVec.signExtend 64 0#12)
            hp10 hc48 trivial rfl rfl rfl (step_ADDI s10 .x20 .x7 0#12 hc48)
        have hcode11 : s11.code = loadWords CODE_BASE candidateWords := hcd11.trans hcode10
        -- 51: ADDI x21, x0, 0
        have hc49 : s11.code s11.pc = some (encode (.ADDI .x21 .x0 0#12)) := by
          rw [hp11]; exact code_at s11 hcode11 51 (by decide) _ rfl
        obtain ⟨s12, hs12, hcd12, _, hrm12, hp12, hco12, hr12, hr12d⟩ :=
          obs_alu_step s11 51 (.ADDI .x21 .x0 0#12) .x21 (s11.getReg .x0 + BitVec.signExtend 64 0#12)
            hp11 hc49 trivial rfl rfl rfl (step_ADDI s11 .x21 .x0 0#12 hc49)
        have hcode12 : s12.code = loadWords CODE_BASE candidateWords := hcd12.trans hcode11
        have hx20_12 : s12.getReg .x20 = b0 := by
          rw [hr12 .x20 (by decide) (by decide), hr11d (by decide), hr10, hr9, hr8 .x7 (by decide) (by decide), hr7, hx7_6]
          have hse : BitVec.signExtend 64 0#12 = 0#64 := by decide
          rw [hse, BitVec.add_zero]
        have hx21_12 : s12.getReg .x21 = 0#64 := by
          rw [hr12d (by decide)]; have hx0 : s11.getReg .x0 = 0#64 := rfl; rw [hx0]; decide
        -- 3 branchless argmax steps (indices 52..75)
        obtain ⟨sA, hrunA, hcdA, _, hrmA, hpA, hcoA, hAv, hAi, hAoth⟩ :=
          exec_argmax_step s12 52 1#12 .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp12
            (code_at s12 hcode12 52 (by decide) _ rfl) (code_at s12 hcode12 53 (by decide) _ rfl)
            (code_at s12 hcode12 54 (by decide) _ rfl) (code_at s12 hcode12 55 (by decide) _ rfl)
            (code_at s12 hcode12 56 (by decide) _ rfl) (code_at s12 hcode12 57 (by decide) _ rfl)
            (code_at s12 hcode12 58 (by decide) _ rfl) (code_at s12 hcode12 59 (by decide) _ rfl)
        have hcodeA : sA.code = loadWords CODE_BASE candidateWords := hcdA.trans hcode12
        obtain ⟨sB, hrunB, hcdB, _, hrmB, hpB, hcoB, hBv, hBi, hBoth⟩ :=
          exec_argmax_step sA 60 2#12 .x29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpA
            (code_at sA hcodeA 60 (by decide) _ rfl) (code_at sA hcodeA 61 (by decide) _ rfl)
            (code_at sA hcodeA 62 (by decide) _ rfl) (code_at sA hcodeA 63 (by decide) _ rfl)
            (code_at sA hcodeA 64 (by decide) _ rfl) (code_at sA hcodeA 65 (by decide) _ rfl)
            (code_at sA hcodeA 66 (by decide) _ rfl) (code_at sA hcodeA 67 (by decide) _ rfl)
        have hcodeB : sB.code = loadWords CODE_BASE candidateWords := hcdB.trans hcodeA
        obtain ⟨sC, hrunC, hcdC, _, hrmC, hpC, hcoC, _, hCi, hCoth⟩ :=
          exec_argmax_step sB 68 3#12 .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpB
            (code_at sB hcodeB 68 (by decide) _ rfl) (code_at sB hcodeB 69 (by decide) _ rfl)
            (code_at sB hcodeB 70 (by decide) _ rfl) (code_at sB hcodeB 71 (by decide) _ rfl)
            (code_at sB hcodeB 72 (by decide) _ rfl) (code_at sB hcodeB 73 (by decide) _ rfl)
            (code_at sB hcodeB 74 (by decide) _ rfl) (code_at sB hcodeB 75 (by decide) _ rfl)
        have hcodeC : sC.code = loadWords CODE_BASE candidateWords := hcdC.trans hcodeB
        -- 76: ADDI x24, x0, 1
        have hc74 : sC.code sC.pc = some (encode (.ADDI .x24 .x0 1#12)) := by
          rw [hpC]; exact code_at sC hcodeC 76 (by decide) _ rfl
        obtain ⟨sD, hsD, hcdD, _, hrmD, hpD, hcoD, hrD, hrDd⟩ :=
          obs_alu_step sC 76 (.ADDI .x24 .x0 1#12) .x24 (sC.getReg .x0 + BitVec.signExtend 64 1#12)
            hpC hc74 trivial rfl rfl rfl (step_ADDI sC .x24 .x0 1#12 hc74)
        have hcodeD : sD.code = loadWords CODE_BASE candidateWords := hcdD.trans hcodeC
        -- Track registers cleanly
        have hs12x7  : s12.getReg .x7  = b0 := by rw [hr12 .x7 (by decide) (by decide), hr11 .x7 (by decide) (by decide), hr10, hr9, hr8 .x7 (by decide) (by decide), hr7, hx7_6]
        have hs12x28 : s12.getReg .x28 = b1 := by rw [hr12 .x28 (by decide) (by decide), hr11 .x28 (by decide) (by decide), hr10, hr9, hr8 .x28 (by decide) (by decide), hr7, hx28_6]
        have hs12x29 : s12.getReg .x29 = b2 := by rw [hr12 .x29 (by decide) (by decide), hr11 .x29 (by decide) (by decide), hr10, hr9, hr8 .x29 (by decide) (by decide), hr7, hx29_6]
        have hs12x30 : s12.getReg .x30 = b3 := by rw [hr12 .x30 (by decide) (by decide), hr11 .x30 (by decide) (by decide), hr10, hr9, hr8 .x30 (by decide) (by decide), hr7, hx30_6]
        have hCx21 : sC.getReg .x21 = argmax4 b0 b1 b2 b3 := by
          rw [hCi, hBv, hBi, hAv, hAi, hx20_12, hx21_12,
              hBoth .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hAoth .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hAoth .x29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hs12x28, hs12x29, hs12x30]
          rfl
        have hDx1 : sD.getReg .x1 = HALT_ADDR := by
          rw [hrD .x1 (by decide) (by decide), hCoth .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hBoth .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hAoth .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hr12 .x1 (by decide) (by decide), hr11 .x1 (by decide) (by decide), hr10, hr9, hr8 .x1 (by decide) (by decide), hr7, hx1_6]
        have hDx25 : sD.getReg .x25 = PUBLIC_OUT_BASE := by
          rw [hrD .x25 (by decide) (by decide), hCoth .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hBoth .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hAoth .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hr12 .x25 (by decide) (by decide), hr11 .x25 (by decide) (by decide), hr10, hr9, hr8 .x25 (by decide) (by decide), hr7, hx25_6]
        have hDx26 : sD.getReg .x26 = SECRET_STATE_BASE := by
          rw [hrD .x26 (by decide) (by decide), hCoth .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hBoth .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hAoth .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hr12 .x26 (by decide) (by decide), hr11 .x26 (by decide) (by decide), hr10, hr9, hr8 .x26 (by decide) (by decide), hr7, hx26_6]
        have hDx7 : sD.getReg .x7 = b0 := by
          rw [hrD .x7 (by decide) (by decide), hCoth .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hBoth .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hAoth .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs12x7]
        have hDx28 : sD.getReg .x28 = b1 := by
          rw [hrD .x28 (by decide) (by decide), hCoth .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hBoth .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hAoth .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs12x28]
        have hDx29 : sD.getReg .x29 = b2 := by
          rw [hrD .x29 (by decide) (by decide), hCoth .x29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hBoth .x29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hAoth .x29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs12x29]
        have hDx30 : sD.getReg .x30 = b3 := by
          rw [hrD .x30 (by decide) (by decide), hCoth .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hBoth .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hAoth .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs12x30]
        have hDx24 : sD.getReg .x24 = 1#64 := by
          rw [hrDd (by decide)]; have hx0 : sC.getReg .x0 = 0#64 := rfl; rw [hx0]; decide
        have hDx21 : sD.getReg .x21 = argmax4 b0 b1 b2 b3 := by
          rw [hrD .x21 (by decide) (by decide), hCx21]
        -- Store 6 words + return (idx 77..86)
        obtain ⟨sF, hrunF, hpF, hcoF, hx10F, hx11F, hx12F, hr0, hr1, hr2, hr3, hr4, hr5⟩ :=
          exec_store_ret sD 77 .x24 .x21 0#12 .x21 hpD (by rw [hrmD, hrmC, hrmB, hrmA, hrm12, hrm11, hrm10, hrm9, hrm8, hrm7, hrm6])
            hDx1 hDx25 hDx26 (by decide)
            (code_at sD hcodeD 77 (by decide) _ rfl) (code_at sD hcodeD 78 (by decide) _ rfl)
            (code_at sD hcodeD 79 (by decide) _ rfl) (code_at sD hcodeD 80 (by decide) _ rfl)
            (code_at sD hcodeD 81 (by decide) _ rfl) (code_at sD hcodeD 82 (by decide) _ rfl)
            (code_at sD hcodeD 83 (by decide) _ rfl) (code_at sD hcodeD 84 (by decide) _ rfl)
            (code_at sD hcodeD 85 (by decide) _ rfl) (code_at sD hcodeD 86 (by decide) _ rfl)
        rw [hDx7] at hr0; rw [hDx28] at hr1; rw [hDx29] at hr2; rw [hDx30] at hr3
        rw [hDx24] at hr4; rw [hDx21] at hr5; rw [hDx21] at hx11F
        have hresEq : execResult b0 b1 b2 b3 closedW winnerW cmd a0 a1 =
            (49, traceCloseAccept, { alu := 33, mem := 12, branch := 4 }, 0#64, argmax4 b0 b1 b2 b3,
             [b0, b1, b2, b3, 1#64, argmax4 b0 b1 b2 b3]) := by
          unfold execResult; simp [hcmd1, hcl1]
        dsimp only; rw [hresEq]
        refine ⟨sF, ?_, hpF, ?_, by rw [hx10F]; exact (by decide : BitVec.signExtend 64 0#12 = 0#64), hx11F, hx12F,
          readRegionOutWords_6 sF.mem _ _ _ _ _ _ hr0 hr1 hr2 hr3 hr4 hr5, hr0, hr1, hr2, hr3, hr4, hr5⟩
        · have hmid : stepNWithObs 35 s12 = some (sF, obsArgmaxStep 52 ++ obsArgmaxStep 60 ++ obsArgmaxStep 68 ++ [obsAlu 76] ++ obsStoreRet 77) := by
            rw [show (35 : Nat) = 8 + (8 + (8 + 11)) by decide]
            rw [stepNWithObs_add, hrunA]; dsimp only [Option.bind, Option.map]
            rw [stepNWithObs_add, hrunB]; dsimp only [Option.bind, Option.map]
            rw [stepNWithObs_add, hrunC]; dsimp only [Option.bind, Option.map]
            have h11 : stepNWithObs 11 sC = some (sF, obsAlu 76 :: obsStoreRet 77) := stepNWithObs_cons hsD hrunF
            rw [h11]; simp [List.append_assoc]
          have h41 : stepNWithObs 41 s6 = some (sF,
              [obsBranch 8, obsAlu 9, obsBranch 10, obsBranch 49, obsAlu 50, obsAlu 51] ++
              (obsArgmaxStep 52 ++ obsArgmaxStep 60 ++ obsArgmaxStep 68 ++ [obsAlu 76] ++ obsStoreRet 77)) :=
            stepNWithObs_cons hs7 (stepNWithObs_cons hs8 (stepNWithObs_cons hs9
              (stepNWithObs_cons hs10 (stepNWithObs_cons hs11 (stepNWithObs_cons hs12 hmid)))))
          rw [show (49 : Nat) = 8 + 41 by decide, stepNWithObs_add, hrun6]; dsimp only [Option.bind, Option.map]
          rw [h41]; simp [traceCloseAccept, List.append_assoc]
        · rw [hcoF, hcoD, hcoC, hcoB, hcoA, hco12, hco11, hco10, hco9, hco8, hco7, hco6]; rfl
    · -- Path F: unknown command (cmd != 0 ∧ cmd != 1 -> JAL x0, 304 -> idx 87)
      have hbeq8 : (s8.getReg .x12 == s8.getReg .x20) = false := by
        rw [hx12_8, hx20_8]; exact beq_false_of_ne hcmd1
      have hstep8 : step s8 = some ((s8.setPC (s8.pc + 4#64)).addCost { branch := 1 }) := by
        have h := step_BEQ s8 .x12 .x20 156#13 hc8 (by decide) (fun htr => by rw [hbeq8] at htr; exact Bool.noConfusion htr)
        rw [hbeq8] at h; exact h
      obtain ⟨s9, hs9, hcd9, _, hrm9, hp9', hco9, hr9⟩ :=
        obs_branch_step s8 10 (.BEQ .x12 .x20 156#13) _ hp8 hc8 (by unfold Instr.validEncoding; decide) rfl rfl rfl hstep8
      have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 11) := by rw [hp9', hp8]; decide
      have hcode9 : s9.code = loadWords CODE_BASE candidateWords := hcd9.trans hcode8
      -- 11: JAL x0, 304 -> idx 87
      have hc9 : s9.code s9.pc = some (encode (.JAL .x0 304#21)) := by
        rw [hp9]; exact code_at s9 hcode9 11 (by decide) _ rfl
      obtain ⟨s10, hs10, hcd10, _, hrm10, hp10, hco10, hr10⟩ :=
        obs_jal_x0_step s9 11 304#21 (CODE_BASE + BitVec.ofNat 64 (4 * 87)) hp9 hc9 (by decide)
          (by rw [hp9]; decide) (by decide)
      have hcode10 : s10.code = loadWords CODE_BASE candidateWords := hcd10.trans hcode9
      obtain ⟨sF, hrunF, hpF, hcoF, hx10F, hx11F, hx12F, hr0, hr1, hr2, hr3, hr4, hr5⟩ :=
        exec_store_ret s10 87 .x5 .x6 1#12 .x0 hp10 (by rw [hrm10, hrm9, hrm8, hrm7, hrm6])
          (by rw [hr10, hr9, hr8 .x1 (by decide) (by decide), hr7, hx1_6])
          (by rw [hr10, hr9, hr8 .x25 (by decide) (by decide), hr7, hx25_6])
          (by rw [hr10, hr9, hr8 .x26 (by decide) (by decide), hr7, hx26_6]) (by decide)
          (code_at s10 hcode10 87 (by decide) _ rfl) (code_at s10 hcode10 88 (by decide) _ rfl)
          (code_at s10 hcode10 89 (by decide) _ rfl) (code_at s10 hcode10 90 (by decide) _ rfl)
          (code_at s10 hcode10 91 (by decide) _ rfl) (code_at s10 hcode10 92 (by decide) _ rfl)
          (code_at s10 hcode10 93 (by decide) _ rfl) (code_at s10 hcode10 94 (by decide) _ rfl)
          (code_at s10 hcode10 95 (by decide) _ rfl) (code_at s10 hcode10 96 (by decide) _ rfl)
      rw [hr10, hr9, hr8 .x7 (by decide) (by decide), hr7, hx7_6] at hr0
      rw [hr10, hr9, hr8 .x28 (by decide) (by decide), hr7, hx28_6] at hr1
      rw [hr10, hr9, hr8 .x29 (by decide) (by decide), hr7, hx29_6] at hr2
      rw [hr10, hr9, hr8 .x30 (by decide) (by decide), hr7, hx30_6] at hr3
      rw [hr10, hr9, hr8 .x5 (by decide) (by decide), hr7, hx5_6] at hr4
      rw [hr10, hr9, hr8 .x6 (by decide) (by decide), hr7, hx6_6] at hr5
      have hresEq : execResult b0 b1 b2 b3 closedW winnerW cmd a0 a1 =
          (22, traceUnknownCmd, { alu := 6, mem := 12, branch := 4 }, 1#64, 0#64,
           [b0, b1, b2, b3, closedW, winnerW]) := by
        unfold execResult; simp [hcmd0, hcmd1]
      dsimp only; rw [hresEq]
      refine ⟨sF, ?_, hpF, ?_, by rw [hx10F]; exact (by decide : BitVec.signExtend 64 1#12 = 1#64), hx11F, hx12F,
        readRegionOutWords_6 sF.mem _ _ _ _ _ _ hr0 hr1 hr2 hr3 hr4 hr5, hr0, hr1, hr2, hr3, hr4, hr5⟩
      · have h14 : stepNWithObs 14 s6 = some (sF, [obsBranch 8, obsAlu 9, obsBranch 10, obsBranch 11] ++ obsStoreRet 87) :=
          stepNWithObs_cons hs7 (stepNWithObs_cons hs8 (stepNWithObs_cons hs9 (stepNWithObs_cons hs10 hrunF)))
        rw [show (22 : Nat) = 8 + 14 by decide, stepNWithObs_add, hrun6]; dsimp only [Option.bind, Option.map]
        rw [h14]; rfl
      · rw [hcoF, hco10, hco9, hco8, hco7, hco6]; rfl

/-! ## 7. Domain Extraction, Encoding, Declassification, and Transition Proofs -/

private theorem hasTypeBool_u64_30_extract (v : ExtVal)
    (h : ExtVal.hasTypeBool [] [] 30 v ExtType.u64 = true) :
    ∃ w : U64, v = ExtVal.u64 w := by
  cases v with
  | u64 w => exact ⟨w, rfl⟩
  | _ => cases h

private theorem hasTypeBool_u64_31_extract (v : ExtVal)
    (h : ExtVal.hasTypeBool [] [] 31 v ExtType.u64 = true) :
    ∃ w : U64, v = ExtVal.u64 w := by
  cases v with
  | u64 w => exact ⟨w, rfl⟩
  | _ => cases h

private theorem hasTypeBool_u64_32_extract (v : ExtVal)
    (h : ExtVal.hasTypeBool [] [] 32 v ExtType.u64 = true) :
    ∃ w : U64, v = ExtVal.u64 w := by
  cases v with
  | u64 w => exact ⟨w, rfl⟩
  | _ => cases h

private theorem hasTypeBool_bool_32_extract (v : ExtVal)
    (h : ExtVal.hasTypeBool [] [] 32 v ExtType.bool = true) :
    ∃ b : Bool, v = ExtVal.bool b := by
  cases v with
  | bool b => exact ⟨b, rfl⟩
  | _ => cases h

private theorem projectPublicState_mk (b0 b1 b2 b3 winner : U64) (closed : Bool) :
    projectPublicState targetMachine.structs targetMachine.enums targetMachine.states (mkState b0 b1 b2 b3 closed winner) =
      [ExtVal.bool closed, ExtVal.u64 winner] := rfl

private theorem projectPublicDecls_bid (u a : U64) :
    projectPublicDecls targetMachine.structs targetMachine.enums (targetMachine.handlers[0]'(by decide)).params [ExtVal.u64 u, ExtVal.u64 a] =
      [ExtVal.u64 u] := rfl

private theorem hasType_bids4_extract (v : ExtVal)
    (h : ExtVal.hasType [] [] v (ExtType.graded false ExtSecrecy.sec (ExtType.array ExtType.u64 4 4))) :
    ∃ b0 b1 b2 b3 : U64, v = mkBids b0 b1 b2 b3 := by
  cases v with
  | arr xs =>
    match xs with
    | [x0, x1, x2, x3] =>
      have h' : x0.hasTypeBool [] [] 30 .u64 = true ∧ x1.hasTypeBool [] [] 30 .u64 = true ∧
                x2.hasTypeBool [] [] 30 .u64 = true ∧ x3.hasTypeBool [] [] 30 .u64 = true := by
        simpa [ExtVal.hasType, EXT_TYPE_FUEL, ExtVal.hasTypeBool] using h
      obtain ⟨h0, h1, h2, h3⟩ := h'
      obtain ⟨b0, rfl⟩ := hasTypeBool_u64_30_extract x0 h0
      obtain ⟨b1, rfl⟩ := hasTypeBool_u64_30_extract x1 h1
      obtain ⟨b2, rfl⟩ := hasTypeBool_u64_30_extract x2 h2
      obtain ⟨b3, rfl⟩ := hasTypeBool_u64_30_extract x3 h3
      exact ⟨b0, b1, b2, b3, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases h
  | _ => cases h

private theorem hasType_sec_u64_extract (v : ExtVal)
    (h : ExtVal.hasType [] [] v (ExtType.graded false ExtSecrecy.sec ExtType.u64)) :
    ∃ w : U64, v = ExtVal.u64 w := by
  cases v with
  | u64 w => exact ⟨w, rfl⟩
  | _ => cases h

private theorem domain_extract (st : List ExtVal) (hdom : extMachineDomain targetMachine st) :
    ∃ b0 b1 b2 b3 winner : U64, ∃ closed : Bool,
      st = mkState b0 b1 b2 b3 closed winner ∧
      (closed = false → winner = 0#64) := by
  obtain ⟨_, ⟨hlen, hty⟩, hinvs⟩ := hdom
  match st with
  | [v0, v1, v2] =>
    have hv0 := hty 0 (by decide) (by simp)
    have hv1 := hty 1 (by decide) (by simp)
    have hv2 := hty 2 (by decide) (by simp)
    obtain ⟨b0, b1, b2, b3, rfl⟩ := hasType_bids4_extract v0 hv0
    obtain ⟨closed, rfl⟩ := hasTypeBool_bool_32_extract v1 hv1
    obtain ⟨winner, rfl⟩ := hasTypeBool_u64_32_extract v2 hv2
    have hinv := hinvs _ (List.Mem.head _)
    refine ⟨b0, b1, b2, b3, winner, closed, rfl, ?_⟩
    intro hclF
    subst hclF
    let envI := extMachineStateEnv targetMachine (mkState b0 b1 b2 b3 false winner)
    have hclV : evalExtExpr 254 envI (ExtExpr.var "closed") = ExtVal.bool false := rfl
    have hwinV : evalExtExpr 254 envI (ExtExpr.var "winner") = ExtVal.u64 winner := rfl
    change (match (match evalExtExpr 254 envI (ExtExpr.var "closed") with | ExtVal.bool b => ExtVal.bool !b | _ => ExtVal.err) with
      | ExtVal.bool false => ExtVal.bool true
      | ExtVal.bool true =>
        match (match extValEqAux 32 (evalExtExpr 254 envI (ExtExpr.var "winner")) (evalExtExpr 254 envI (ExtExpr.u64Lit 0#64)) with
               | some b => ExtVal.bool b | none => ExtVal.err) with
        | ExtVal.bool b => ExtVal.bool b | _ => ExtVal.err
      | _ => ExtVal.err) = ExtVal.bool true at hinv
    rw [hclV, hwinV] at hinv
    simp [evalExtExpr, extValEqAux] at hinv
    exact hinv
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hlen

private theorem mkState_domain_trace (b0 b1 b2 b3 winner : U64) (closed : Bool)
    (tr : List ExtEffectEvent)
    (hinv : closed = false → winner = 0#64) :
    extMachineDomainTrace targetMachine (mkState b0 b1 b2 b3 closed winner) tr := by
  refine ⟨(fun _ h => nomatch h), ⟨rfl, fun i hi _ => ?_⟩, fun inv hmem => ?_⟩
  · have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    rcases hi3 with rfl | rfl | rfl <;> rfl
  · simp only [List.mem_singleton] at hmem; subst hmem
    let envI := extMachineStateEnv targetMachine (mkState b0 b1 b2 b3 closed winner) tr
    have hclV : evalExtExpr 254 envI (ExtExpr.var "closed") = ExtVal.bool closed := rfl
    have hwinV : evalExtExpr 254 envI (ExtExpr.var "winner") = ExtVal.u64 winner := rfl
    change (match (match evalExtExpr 254 envI (ExtExpr.var "closed") with | ExtVal.bool b => ExtVal.bool !b | _ => ExtVal.err) with
      | ExtVal.bool false => ExtVal.bool true
      | ExtVal.bool true =>
        match (match extValEqAux 32 (evalExtExpr 254 envI (ExtExpr.var "winner")) (evalExtExpr 254 envI (ExtExpr.u64Lit 0#64)) with
               | some b => ExtVal.bool b | none => ExtVal.err) with
        | ExtVal.bool b => ExtVal.bool b | _ => ExtVal.err
      | _ => ExtVal.err) = ExtVal.bool true
    rw [hclV, hwinV]
    cases closed
    · have hw := hinv rfl; subst hw; simp [evalExtExpr, extValEqAux]
    · rfl

private theorem mkState_domain (b0 b1 b2 b3 winner : U64) (closed : Bool)
    (hinv : closed = false → winner = 0#64) :
    extMachineDomain targetMachine (mkState b0 b1 b2 b3 closed winner) :=
  mkState_domain_trace b0 b1 b2 b3 winner closed [] hinv

private theorem args_bid_extract (args : List ExtVal)
    (hargs : extCmdArgsValid targetMachine 0#64 args) :
    ∃ u a : U64, args = [ExtVal.u64 u, ExtVal.u64 a] := by
  unfold extCmdArgsValid lookupExtHandler at hargs
  simp only [show (0#64 : U64).toNat = 0 from rfl, List.find?_cons, beq_self_eq_true] at hargs
  obtain ⟨hlen, hty⟩ := hargs
  match args with
  | [v0, v1] =>
    have hv0 := hty 0 (by decide) (by simp)
    have hv1 := hty 1 (by decide) (by simp)
    obtain ⟨u, rfl⟩ := hasTypeBool_u64_32_extract v0 hv0
    obtain ⟨a, rfl⟩ := hasType_sec_u64_extract v1 hv1
    exact ⟨u, a, rfl⟩
  | [] | [_] | _ :: _ :: _ :: _ => simp at hlen

private theorem args_close_extract (args : List ExtVal)
    (hargs : extCmdArgsValid targetMachine 1#64 args) :
    args = [] := by
  unfold extCmdArgsValid lookupExtHandler at hargs
  simp only [show (1#64 : U64).toNat = 1 from rfl, List.find?_cons, show (0 == 1) = false by decide,
             beq_self_eq_true] at hargs
  cases args with
  | nil => rfl
  | cons _ _ => exact absurd hargs.1 (by simp)

private def extractArg0 (cmd : Word) (args : List ExtVal) : U64 :=
  if cmd = 0#64 then match args with | [ExtVal.u64 u, _] => u | _ => 0#64 else 0#64

private def extractArg1 (cmd : Word) (args : List ExtVal) : U64 :=
  if cmd = 0#64 then match args with | [_, ExtVal.u64 a] => a | _ => 0#64 else 0#64

private theorem initV3MachineState_eq (b0 b1 b2 b3 winner : U64) (closed : Bool)
    (cmd : Word) (args : List ExtVal)
    (hargs : extCmdArgsValid targetMachine cmd args) :
    initExtMachineState targetMachine candidateWords (mkState b0 b1 b2 b3 closed winner) cmd args none =
      { initMachineState candidateWords
        [b0, b1, b2, b3, if closed then 1#64 else 0#64, winner] cmd
        (extractArg0 cmd args) (extractArg1 cmd args) 0#64 with ramEnd := 0x40030000#64 } := by
  unfold initExtMachineState
  have hstEnc : encodeExtState targetMachine.structs targetMachine.enums targetMachine.states
      (mkState b0 b1 b2 b3 closed winner) = [b0, b1, b2, b3, if closed then 1#64 else 0#64, winner] := rfl
  rw [hstEnc]
  by_cases hc0 : cmd = 0#64
  · subst hc0
    obtain ⟨u, a, rfl⟩ := args_bid_extract args hargs
    rfl
  · by_cases hc1 : cmd = 1#64
    · subst hc1
      have ha := args_close_extract args hargs
      subst ha; rfl
    · have hlu : lookupExtHandler targetMachine.handlers cmd.toNat = none := by
        unfold lookupExtHandler
        have b0' : (0 == cmd.toNat) = false := beq_false_of_ne (fun h => hc0 (BitVec.eq_of_toNat_eq h.symm))
        have b1' : (1 == cmd.toNat) = false := beq_false_of_ne (fun h => hc1 (BitVec.eq_of_toNat_eq h.symm))
        simp [b0', b1']
      simp [hlu, hc0, extractArg0, extractArg1, encodeExtHandlerArgs]; rfl

private theorem evalDeclass_req (fuel : Nat) (env : ExtEnv) (cond : ExtExpr) (rest : List ExtStmt) :
    evalExtDeclassifiedAux (fuel + 1) env (ExtStmt.req cond :: rest) =
      match evalExtExpr EXT_EVAL_FUEL env cond with
      | ExtVal.bool true => evalExtDeclassifiedAux fuel env rest
      | _ => [] := rfl

private theorem evalDeclass_nextAssign (fuel : Nat) (env : ExtEnv) (lv : ExtLValue) (val : ExtExpr) (rest : List ExtStmt) :
    evalExtDeclassifiedAux (fuel + 1) env (ExtStmt.nextAssign lv val :: rest) =
      match applyExtLValueUpdate env lv (evalExtExpr EXT_EVAL_FUEL env val) with
      | some vars' => evalExtDeclassifiedAux fuel { env with vars := vars' } rest
      | none => [] := rfl

private theorem evalDeclass_declassify_none (fuel : Nat) (env : ExtEnv) (e : ExtExpr) (rest : List ExtStmt) :
    evalExtDeclassifiedAux (fuel + 1) env (ExtStmt.declassify e none none :: rest) =
      (match evalExtExpr EXT_EVAL_FUEL env e with | ExtVal.err => [] | v => [(none, v)]) ++
        evalExtDeclassifiedAux fuel env rest := rfl

private theorem evalDeclass_replyOk (fuel : Nat) (env : ExtEnv) (e : ExtExpr) (rest : List ExtStmt) :
    evalExtDeclassifiedAux (fuel + 1) env (ExtStmt.replyOk e :: rest) = [] := rfl

private theorem declassify_bid_eq (b0 b1 b2 b3 winner u a : U64) (closed : Bool) :
    extMachineDeclassify targetMachine
      { st := mkState b0 b1 b2 b3 closed winner, cmd := 0#64, args := [ExtVal.u64 u, ExtVal.u64 a] } none =
      evalExtDeclassifiedAux (127 + 1)
        { locals := [("user", ExtVal.u64 u), ("amount", ExtVal.u64 a)]
          vars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool closed), ("winner", ExtVal.u64 winner)]
          oldVars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool closed), ("winner", ExtVal.u64 winner)]
          defs := [], structs := [], enums := [] }
        [ ExtStmt.req (ExtExpr.unOp ExtUnOp.not (ExtExpr.var "closed"))
        , ExtStmt.nextAssign (ExtLValue.index (ExtLValue.var "bids") (ExtExpr.var "user")) (ExtExpr.var "amount")
        , ExtStmt.replyOk ExtExpr.unitLit ] := rfl

private theorem declassify_close_eq (b0 b1 b2 b3 winner : U64) (closed : Bool) :
    extMachineDeclassify targetMachine
      { st := mkState b0 b1 b2 b3 closed winner, cmd := 1#64, args := [] } none =
      evalExtDeclassifiedAux (127 + 1)
        { locals := []
          vars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool closed), ("winner", ExtVal.u64 winner)]
          oldVars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool closed), ("winner", ExtVal.u64 winner)]
          defs := [], structs := [], enums := [] }
        [ ExtStmt.req (ExtExpr.unOp ExtUnOp.not (ExtExpr.var "closed"))
        , ExtStmt.declassify (ExtExpr.call "argmax" [ExtExpr.var "bids"]) none none
        , ExtStmt.nextAssign (ExtLValue.var "closed") (ExtExpr.boolLit true)
        , ExtStmt.nextAssign (ExtLValue.var "winner") (ExtExpr.call "argmax" [ExtExpr.var "bids"])
        , ExtStmt.replyOk (ExtExpr.var "winner") ] := rfl

private theorem declassify_eq (b0 b1 b2 b3 winner : U64) (closed : Bool) (cmd : Word) (args : List ExtVal)
    (hargs : extCmdArgsValid targetMachine cmd args) :
    extMachineDeclassify targetMachine { st := mkState b0 b1 b2 b3 closed winner, cmd := cmd, args := args } none =
      if cmd = 1#64 ∧ closed = false then [(none, ExtVal.u64 (argmax4 b0 b1 b2 b3))] else [] := by
  by_cases hc0 : cmd = 0#64
  · subst hc0
    obtain ⟨u, a, rfl⟩ := args_bid_extract args hargs
    rw [declassify_bid_eq]
    cases closed
    · let env0 : ExtEnv :=
        { locals := [("user", ExtVal.u64 u), ("amount", ExtVal.u64 a)]
          vars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool false), ("winner", ExtVal.u64 winner)]
          oldVars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool false), ("winner", ExtVal.u64 winner)]
          defs := [], structs := [], enums := [] }
      have hcond : evalExtExpr EXT_EVAL_FUEL env0 (ExtExpr.unOp ExtUnOp.not (ExtExpr.var "closed")) = ExtVal.bool true := rfl
      rw [evalDeclass_req, hcond]; dsimp only
      change evalExtDeclassifiedAux (126 + 1) env0 _ = _
      rw [evalDeclass_nextAssign]
      cases applyExtLValueUpdate env0 _ _ with
      | none => rfl
      | some vars' =>
        change evalExtDeclassifiedAux (125 + 1) _ _ = _
        rw [evalDeclass_replyOk]; rfl
    · let env0 : ExtEnv :=
        { locals := [("user", ExtVal.u64 u), ("amount", ExtVal.u64 a)]
          vars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool true), ("winner", ExtVal.u64 winner)]
          oldVars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool true), ("winner", ExtVal.u64 winner)]
          defs := [], structs := [], enums := [] }
      have hcond : evalExtExpr EXT_EVAL_FUEL env0 (ExtExpr.unOp ExtUnOp.not (ExtExpr.var "closed")) = ExtVal.bool false := rfl
      rw [evalDeclass_req, hcond]; rfl
  · by_cases hc1 : cmd = 1#64
    · subst hc1
      have ha := args_close_extract args hargs
      subst ha
      rw [declassify_close_eq]
      cases closed
      · simp only [true_and, ↓reduceIte]
        let env0 : ExtEnv :=
          { locals := []
            vars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool false), ("winner", ExtVal.u64 winner)]
            oldVars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool false), ("winner", ExtVal.u64 winner)]
            defs := [], structs := [], enums := [] }
        let env1 : ExtEnv :=
          { env0 with vars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool true), ("winner", ExtVal.u64 winner)] }
        have hcond : evalExtExpr EXT_EVAL_FUEL env0 (ExtExpr.unOp ExtUnOp.not (ExtExpr.var "closed")) = ExtVal.bool true := rfl
        have harg0 : evalExtExpr EXT_EVAL_FUEL env0 (ExtExpr.call "argmax" [ExtExpr.var "bids"]) =
            ExtVal.u64 (argmax4 b0 b1 b2 b3) := eval_argmax_bids 254 env0 rfl b0 b1 b2 b3 rfl
        have harg1 : evalExtExpr EXT_EVAL_FUEL env1 (ExtExpr.call "argmax" [ExtExpr.var "bids"]) =
            ExtVal.u64 (argmax4 b0 b1 b2 b3) := eval_argmax_bids 254 env1 rfl b0 b1 b2 b3 rfl
        have hupd1 : applyExtLValueUpdate env0 (ExtLValue.var "closed")
            (evalExtExpr EXT_EVAL_FUEL env0 (ExtExpr.boolLit true)) = some env1.vars := rfl
        rw [evalDeclass_req, hcond]; dsimp only
        change evalExtDeclassifiedAux (126 + 1) env0 _ = _
        rw [evalDeclass_declassify_none, harg0]; dsimp only
        change [(none, ExtVal.u64 (argmax4 b0 b1 b2 b3))] ++ evalExtDeclassifiedAux (125 + 1) env0 _ = _
        rw [evalDeclass_nextAssign, hupd1]; dsimp only
        change [(none, ExtVal.u64 (argmax4 b0 b1 b2 b3))] ++ evalExtDeclassifiedAux (124 + 1) env1 _ = _
        rw [evalDeclass_nextAssign, harg1]
        have hupd2 : applyExtLValueUpdate env1 (ExtLValue.var "winner") (ExtVal.u64 (argmax4 b0 b1 b2 b3)) =
            some [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool true), ("winner", ExtVal.u64 (argmax4 b0 b1 b2 b3))] := rfl
        rw [hupd2]; dsimp only
        change [(none, ExtVal.u64 (argmax4 b0 b1 b2 b3))] ++ evalExtDeclassifiedAux (123 + 1) _ _ = _
        rw [evalDeclass_replyOk]; rfl
      · simp only [Bool.true_eq_false, and_false, ↓reduceIte]
        let env0 : ExtEnv :=
          { locals := []
            vars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool true), ("winner", ExtVal.u64 winner)]
            oldVars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool true), ("winner", ExtVal.u64 winner)]
            defs := [], structs := [], enums := [] }
        have hcond : evalExtExpr EXT_EVAL_FUEL env0 (ExtExpr.unOp ExtUnOp.not (ExtExpr.var "closed")) = ExtVal.bool false := rfl
        rw [evalDeclass_req, hcond]
    · unfold extMachineDeclassify
      have hlu : lookupExtHandler targetMachine.handlers cmd.toNat = none := by
        unfold lookupExtHandler
        have b0' : (0 == cmd.toNat) = false := beq_false_of_ne (fun h => hc0 (BitVec.eq_of_toNat_eq h.symm))
        have b1' : (1 == cmd.toNat) = false := beq_false_of_ne (fun h => hc1 (BitVec.eq_of_toNat_eq h.symm))
        simp [b0', b1']
      simp [hlu, hc1]

private theorem execStmts_req (fuel : Nat) (env : ExtEnv) (em : List ExtEffectEvent)
    (dec : List ExtVal) (pers : Bool) (cond : ExtExpr) (rest : List ExtStmt) (res : ExtStmtResult) :
    ExecExtStmtsAux (fuel + 1) env em dec pers (ExtStmt.req cond :: rest) res =
      ((evalExtPred env cond ∧ ExecExtStmtsAux fuel env em dec pers rest res) ∨
       (evalExtPredFalse env cond ∧ res = ExtStmtResult.reject dec true)) := rfl

private theorem execStmts_nextAssign (fuel : Nat) (env : ExtEnv) (em : List ExtEffectEvent)
    (dec : List ExtVal) (pers : Bool) (lv : ExtLValue) (val : ExtExpr) (rest : List ExtStmt) (res : ExtStmtResult) :
    ExecExtStmtsAux (fuel + 1) env em dec pers (ExtStmt.nextAssign lv val :: rest) res =
      (let v := evalExtExpr EXT_EVAL_FUEL env val
       v ≠ ExtVal.err ∧
       match applyExtLValueUpdate env lv v with
       | some vars' => ExecExtStmtsAux fuel { env with vars := vars' } em dec pers rest res
       | none => res = ExtStmtResult.reject dec false) := rfl

private theorem execStmts_declassify_none (fuel : Nat) (env : ExtEnv) (em : List ExtEffectEvent)
    (dec : List ExtVal) (pers : Bool) (e : ExtExpr) (rest : List ExtStmt) (res : ExtStmtResult) :
    ExecExtStmtsAux (fuel + 1) env em dec pers (ExtStmt.declassify e none none :: rest) res =
      (let v := evalExtExpr EXT_EVAL_FUEL env e
       v ≠ ExtVal.err ∧ ExecExtStmtsAux fuel env em (dec ++ [v]) pers rest res) := rfl

private theorem execStmts_replyOk (fuel : Nat) (env : ExtEnv) (em : List ExtEffectEvent)
    (dec : List ExtVal) (pers : Bool) (e : ExtExpr) (rest : List ExtStmt) (res : ExtStmtResult) :
    ExecExtStmtsAux (fuel + 1) env em dec pers (ExtStmt.replyOk e :: rest) res =
      (let v := evalExtExpr EXT_EVAL_FUEL env e
       v ≠ ExtVal.err ∧ res = ExtStmtResult.ok env v em dec pers) := rfl

private theorem denote_bid_accept (b0 b1 b2 b3 u a : U64) (hu : BitVec.ult u 4#64 = true) :
    let b0' := if u = 0#64 then a else b0
    let b1' := if u = 1#64 then a else b1
    let b2' := if u = 2#64 then a else b2
    let b3' := if u = 3#64 then a else b3
    denoteExtMachineValid targetMachine (mkState b0 b1 b2 b3 false 0#64) 0#64 [ExtVal.u64 u, ExtVal.u64 a]
      { status := 0#64, reply := some ExtVal.unit, postState := mkState b0' b1' b2' b3' false 0#64, effects := [] } none := by
  intro b0' b1' b2' b3'
  have hlu : lookupExtHandler targetMachine.handlers (0#64 : U64).toNat = some (targetMachine.handlers[0]'(by decide)) := rfl
  unfold denoteExtMachineValid; rw [hlu]
  dsimp only [extHandlerEnv0, evalExtParams, extEntropyBindings, List.zipWith, List.foldl, List.append]
  let env0 : ExtEnv :=
    { locals := [("user", ExtVal.u64 u), ("amount", ExtVal.u64 a)]
      vars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool false), ("winner", ExtVal.u64 0#64)]
      oldVars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool false), ("winner", ExtVal.u64 0#64)]
      defs := [], structs := [], enums := [] }
  let env1 : ExtEnv :=
    { env0 with vars := [("bids", mkBids b0' b1' b2' b3'), ("closed", ExtVal.bool false), ("winner", ExtVal.u64 0#64)] }
  have huNat : u.toNat < 4 := by
    unfold BitVec.ult at hu; simp only [BitVec.toNat_ofNat, decide_eq_true_eq] at hu; exact hu
  have hupd : applyExtLValueUpdate env0
      (ExtLValue.index (ExtLValue.var "bids") (ExtExpr.var "user")) (ExtVal.u64 a) = some env1.vars := by
    have hcases : u.toNat = 0 ∨ u.toNat = 1 ∨ u.toNat = 2 ∨ u.toNat = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · have hu0 : u = 0#64 := BitVec.eq_of_toNat_eq h0; subst hu0; rfl
    · have hu1 : u = 1#64 := BitVec.eq_of_toNat_eq h1; subst hu1; rfl
    · have hu2 : u = 2#64 := BitVec.eq_of_toNat_eq h2; subst hu2; rfl
    · have hu3 : u = 3#64 := BitVec.eq_of_toNat_eq h3; subst hu3; rfl
  refine ⟨rfl, ExtStmtResult.ok env1 ExtVal.unit [] [] false, ?_, rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩
  change ExecExtStmtsAux (127 + 1) env0 [] [] false
    [ ExtStmt.req (ExtExpr.unOp ExtUnOp.not (ExtExpr.var "closed"))
    , ExtStmt.nextAssign (ExtLValue.index (ExtLValue.var "bids") (ExtExpr.var "user")) (ExtExpr.var "amount")
    , ExtStmt.replyOk ExtExpr.unitLit ] _
  rw [execStmts_req]
  apply Or.inl
  refine ⟨by change evalExtExpr 256 env0 _ = ExtVal.bool true; rfl, ?_⟩
  change ExecExtStmtsAux (126 + 1) env0 [] [] false _ _
  rw [execStmts_nextAssign]; dsimp only
  have haEval : evalExtExpr EXT_EVAL_FUEL env0 (ExtExpr.var "amount") = ExtVal.u64 a := rfl
  rw [haEval, hupd]; dsimp only
  refine ⟨(by intro h; cases h), ?_⟩
  change ExecExtStmtsAux (125 + 1) env1 [] [] false _ _
  rw [execStmts_replyOk]; dsimp only
  have huEval : evalExtExpr EXT_EVAL_FUEL env1 ExtExpr.unitLit = ExtVal.unit := rfl
  rw [huEval]
  exact ⟨(by intro h; cases h), rfl⟩

private theorem denote_bid_reject_closed_exec (b0 b1 b2 b3 winner u a : U64) :
    ExecExtStmts (extHandlerEnv0 targetMachine (targetMachine.handlers[0]'(by decide))
        (mkState b0 b1 b2 b3 true winner) [ExtVal.u64 u, ExtVal.u64 a] none)
      (targetMachine.handlers[0]'(by decide)).stmts (ExtStmtResult.reject [] true) := by
  let env0 : ExtEnv :=
    { locals := [("user", ExtVal.u64 u), ("amount", ExtVal.u64 a)]
      vars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool true), ("winner", ExtVal.u64 winner)]
      oldVars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool true), ("winner", ExtVal.u64 winner)]
      defs := [], structs := [], enums := [] }
  change ExecExtStmtsAux (127 + 1) env0 [] [] false
    [ ExtStmt.req (ExtExpr.unOp ExtUnOp.not (ExtExpr.var "closed"))
    , ExtStmt.nextAssign (ExtLValue.index (ExtLValue.var "bids") (ExtExpr.var "user")) (ExtExpr.var "amount")
    , ExtStmt.replyOk ExtExpr.unitLit ] _
  rw [execStmts_req]
  apply Or.inr
  refine ⟨by change evalExtExpr 256 env0 _ = ExtVal.bool false; rfl, rfl⟩

private theorem denote_bid_reject_closed (b0 b1 b2 b3 winner u a : U64) :
    denoteExtMachineValid targetMachine (mkState b0 b1 b2 b3 true winner) 0#64 [ExtVal.u64 u, ExtVal.u64 a]
      { status := 1#64, reply := none, postState := mkState b0 b1 b2 b3 true winner, effects := [] } none := by
  have hlu : lookupExtHandler targetMachine.handlers (0#64 : U64).toNat = some (targetMachine.handlers[0]'(by decide)) := rfl
  unfold denoteExtMachineValid; rw [hlu]
  exact ⟨rfl, ExtStmtResult.reject [] true, denote_bid_reject_closed_exec b0 b1 b2 b3 winner u a, rfl, rfl, rfl, rfl⟩

private theorem denote_bid_reject_oob (b0 b1 b2 b3 u a : U64) (hu : BitVec.ult u 4#64 = false) :
    denoteExtMachineValid targetMachine (mkState b0 b1 b2 b3 false 0#64) 0#64 [ExtVal.u64 u, ExtVal.u64 a]
      { status := 1#64, reply := none, postState := mkState b0 b1 b2 b3 false 0#64, effects := [] } none := by
  have hlu : lookupExtHandler targetMachine.handlers (0#64 : U64).toNat = some (targetMachine.handlers[0]'(by decide)) := rfl
  unfold denoteExtMachineValid; rw [hlu]
  dsimp only [extHandlerEnv0, evalExtParams, extEntropyBindings, List.zipWith, List.foldl, List.append]
  let env0 : ExtEnv :=
    { locals := [("user", ExtVal.u64 u), ("amount", ExtVal.u64 a)]
      vars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool false), ("winner", ExtVal.u64 0#64)]
      oldVars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool false), ("winner", ExtVal.u64 0#64)]
      defs := [], structs := [], enums := [] }
  have huGe : ¬ (u.toNat < 4) := by
    unfold BitVec.ult at hu; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not] at hu; exact hu
  have hnone : applyExtLValueUpdate env0
      (ExtLValue.index (ExtLValue.var "bids") (ExtExpr.var "user")) (ExtVal.u64 a) = none := by
    unfold applyExtLValueUpdate
    have huEval : evalExtExpr EXT_EVAL_FUEL env0 (ExtExpr.var "user") = ExtVal.u64 u := rfl
    rw [huEval]
    change (match extValToNat? (ExtVal.u64 u) with
      | none => none
      | some idx => if idx < 4 then applyExtLValueUpdate env0 (ExtLValue.var "bids")
          (ExtVal.arr ([ExtVal.u64 b0, ExtVal.u64 b1, ExtVal.u64 b2, ExtVal.u64 b3].set idx (ExtVal.u64 a)))
        else none) = none
    simp only [extValToNat?, huGe, ↓reduceIte]
  refine ⟨rfl, ExtStmtResult.reject [] false, ?_, rfl, rfl, rfl, rfl⟩
  change ExecExtStmtsAux (127 + 1) env0 [] [] false
    [ ExtStmt.req (ExtExpr.unOp ExtUnOp.not (ExtExpr.var "closed"))
    , ExtStmt.nextAssign (ExtLValue.index (ExtLValue.var "bids") (ExtExpr.var "user")) (ExtExpr.var "amount")
    , ExtStmt.replyOk ExtExpr.unitLit ] _
  rw [execStmts_req]
  apply Or.inl
  refine ⟨by change evalExtExpr 256 env0 _ = ExtVal.bool true; rfl, ?_⟩
  change ExecExtStmtsAux (126 + 1) env0 [] [] false _ _
  rw [execStmts_nextAssign]; dsimp only
  have haEval : evalExtExpr EXT_EVAL_FUEL env0 (ExtExpr.var "amount") = ExtVal.u64 a := rfl
  rw [haEval, hnone]
  exact ⟨(by intro h; cases h), rfl⟩

private theorem denote_close_accept (b0 b1 b2 b3 : U64) :
    let w := argmax4 b0 b1 b2 b3
    denoteExtMachineValid targetMachine (mkState b0 b1 b2 b3 false 0#64) 1#64 []
      { status := 0#64, reply := some (ExtVal.u64 w), postState := mkState b0 b1 b2 b3 true w, effects := [] } none := by
  intro w
  have hlu : lookupExtHandler targetMachine.handlers (1#64 : U64).toNat = some (targetMachine.handlers[1]'(by decide)) := rfl
  unfold denoteExtMachineValid; rw [hlu]
  dsimp only [extHandlerEnv0, evalExtParams, extEntropyBindings, List.zipWith, List.foldl, List.append]
  let env0 : ExtEnv :=
    { locals := []
      vars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool false), ("winner", ExtVal.u64 0#64)]
      oldVars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool false), ("winner", ExtVal.u64 0#64)]
      defs := [], structs := [], enums := [] }
  let env1 : ExtEnv :=
    { env0 with vars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool true), ("winner", ExtVal.u64 0#64)] }
  let env2 : ExtEnv :=
    { env0 with vars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool true), ("winner", ExtVal.u64 w)] }
  have harg0 : evalExtExpr EXT_EVAL_FUEL env0 (ExtExpr.call "argmax" [ExtExpr.var "bids"]) = ExtVal.u64 w :=
    eval_argmax_bids 254 env0 rfl b0 b1 b2 b3 rfl
  have harg1 : evalExtExpr EXT_EVAL_FUEL env1 (ExtExpr.call "argmax" [ExtExpr.var "bids"]) = ExtVal.u64 w :=
    eval_argmax_bids 254 env1 rfl b0 b1 b2 b3 rfl
  refine ⟨rfl, ExtStmtResult.ok env2 (ExtVal.u64 w) [] [ExtVal.u64 w] false, ?_, rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩
  change ExecExtStmtsAux (127 + 1) env0 [] [] false
    [ ExtStmt.req (ExtExpr.unOp ExtUnOp.not (ExtExpr.var "closed"))
    , ExtStmt.declassify (ExtExpr.call "argmax" [ExtExpr.var "bids"]) none none
    , ExtStmt.nextAssign (ExtLValue.var "closed") (ExtExpr.boolLit true)
    , ExtStmt.nextAssign (ExtLValue.var "winner") (ExtExpr.call "argmax" [ExtExpr.var "bids"])
    , ExtStmt.replyOk (ExtExpr.var "winner") ] _
  rw [execStmts_req]
  apply Or.inl
  refine ⟨by change evalExtExpr 256 env0 _ = ExtVal.bool true; rfl, ?_⟩
  change ExecExtStmtsAux (126 + 1) env0 [] [] false _ _
  rw [execStmts_declassify_none]; dsimp only
  rw [harg0]
  refine ⟨(by intro h; cases h), ?_⟩
  change ExecExtStmtsAux (125 + 1) env0 [] [ExtVal.u64 w] false _ _
  rw [execStmts_nextAssign]; dsimp only
  have hclT : evalExtExpr EXT_EVAL_FUEL env0 (ExtExpr.boolLit true) = ExtVal.bool true := rfl
  have hu1 : applyExtLValueUpdate env0 (ExtLValue.var "closed") (ExtVal.bool true) = some env1.vars := rfl
  rw [hclT, hu1]; dsimp only
  refine ⟨(by intro h; cases h), ?_⟩
  change ExecExtStmtsAux (124 + 1) env1 [] [ExtVal.u64 w] false _ _
  rw [execStmts_nextAssign]; dsimp only
  have hu2 : applyExtLValueUpdate env1 (ExtLValue.var "winner") (ExtVal.u64 w) = some env2.vars := rfl
  rw [harg1, hu2]; dsimp only
  refine ⟨(by intro h; cases h), ?_⟩
  change ExecExtStmtsAux (123 + 1) env2 [] [ExtVal.u64 w] false _ _
  rw [execStmts_replyOk]; dsimp only
  have hwin2 : evalExtExpr EXT_EVAL_FUEL env2 (ExtExpr.var "winner") = ExtVal.u64 w := rfl
  rw [hwin2]
  exact ⟨(by intro h; cases h), rfl⟩

private theorem denote_close_reject_exec (b0 b1 b2 b3 winner : U64) :
    ExecExtStmts (extHandlerEnv0 targetMachine (targetMachine.handlers[1]'(by decide))
        (mkState b0 b1 b2 b3 true winner) [] none)
      (targetMachine.handlers[1]'(by decide)).stmts (ExtStmtResult.reject [] true) := by
  let env0 : ExtEnv :=
    { locals := []
      vars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool true), ("winner", ExtVal.u64 winner)]
      oldVars := [("bids", mkBids b0 b1 b2 b3), ("closed", ExtVal.bool true), ("winner", ExtVal.u64 winner)]
      defs := [], structs := [], enums := [] }
  change ExecExtStmtsAux (127 + 1) env0 [] [] false
    [ ExtStmt.req (ExtExpr.unOp ExtUnOp.not (ExtExpr.var "closed"))
    , ExtStmt.declassify (ExtExpr.call "argmax" [ExtExpr.var "bids"]) none none
    , ExtStmt.nextAssign (ExtLValue.var "closed") (ExtExpr.boolLit true)
    , ExtStmt.nextAssign (ExtLValue.var "winner") (ExtExpr.call "argmax" [ExtExpr.var "bids"])
    , ExtStmt.replyOk (ExtExpr.var "winner") ] _
  rw [execStmts_req]
  apply Or.inr
  refine ⟨by change evalExtExpr 256 env0 _ = ExtVal.bool false; rfl, rfl⟩

private theorem denote_close_reject (b0 b1 b2 b3 winner : U64) :
    denoteExtMachineValid targetMachine (mkState b0 b1 b2 b3 true winner) 1#64 []
      { status := 1#64, reply := none, postState := mkState b0 b1 b2 b3 true winner, effects := [] } none := by
  have hlu : lookupExtHandler targetMachine.handlers (1#64 : U64).toNat = some (targetMachine.handlers[1]'(by decide)) := rfl
  unfold denoteExtMachineValid; rw [hlu]
  exact ⟨rfl, ExtStmtResult.reject [] true, denote_close_reject_exec b0 b1 b2 b3 winner, rfl, rfl, rfl, rfl⟩

/-! ## 8. Real 2-Run `DeclassifyingNI` + `hypers` + `SelfStabilizing 1` + `TotalCorrectExtSpec` -/

private theorem auction_call_obs_summary (c : ExtMachineCall)
    (hdom : extMachineDomain targetMachine c.st) (hargs : extCmdArgsValid targetMachine c.cmd c.args) :
    ∃ b0 b1 b2 b3 winner : U64, ∃ closed : Bool, ∃ steps sF tr cost stOut repOut pubSt,
      c.st = mkState b0 b1 b2 b3 closed winner ∧
      (closed = false → winner = 0#64) ∧
      stepNWithObs steps (initExtMachineState targetMachine candidateWords c.st c.cmd c.args none) = some (sF, tr) ∧
      sF.pc = HALT_ADDR ∧
      sF.cost = cost ∧
      cost.le (candidateCostBound.eval (extMachineStateSize targetMachine)) ∧
      sF.getReg .x10 = stOut ∧
      sF.getReg .x11 = repOut ∧
      sF.getReg .x12 = 0#64 ∧
      decodeExtStateFromMem targetMachine.structs targetMachine.enums
        (extMachinePublicStates targetMachine) PUBLIC_OUT_BASE sF.mem EXT_PUBLIC_OUT_MAX_WORDS =
        some (pubSt, 2) ∧
      (let a0 := extractArg0 c.cmd c.args
       let res := execResult b0 b1 b2 b3 (if closed then 1#64 else 0#64) winner c.cmd a0 (extractArg1 c.cmd c.args)
       steps = res.1 ∧ tr = res.2.1 ∧ cost = res.2.2.1 ∧ stOut = res.2.2.2.1 ∧ repOut = res.2.2.2.2.1 ∧
       projectPublicState targetMachine.structs targetMachine.enums (extMachinePublicStates targetMachine) pubSt =
         (if c.cmd = 1#64 ∧ closed = false then [ExtVal.bool true, ExtVal.u64 (argmax4 b0 b1 b2 b3)]
          else [ExtVal.bool closed, ExtVal.u64 winner])) := by
  obtain ⟨b0, b1, b2, b3, winner, closed, hstEq, hinv⟩ := domain_extract c.st hdom
  let a0 := extractArg0 c.cmd c.args
  let a1 := extractArg1 c.cmd c.args
  have h01 : (0#64 : Word) ≠ 1#64 := by decide
  have hinit := initV3MachineState_eq b0 b1 b2 b3 winner closed c.cmd c.args hargs
  obtain ⟨sF, hrun, hpF, hcoF, hx10, hx11, hx12, _, _, _, _, _, hr4, hr5⟩ :=
    auction_rv64_obs_exec b0 b1 b2 b3 (if closed then 1#64 else 0#64) winner c.cmd a0 a1 0#64
  have hrun' : stepNWithObs (execResult b0 b1 b2 b3 (if closed then 1#64 else 0#64) winner c.cmd a0 a1).1
      (initExtMachineState targetMachine candidateWords c.st c.cmd c.args none) =
      some (sF, (execResult b0 b1 b2 b3 (if closed then 1#64 else 0#64) winner c.cmd a0 a1).2.1) := by
    rw [hstEq, hinit]; exact hrun
  -- Case split on the 6 paths to construct pubSt from PUBLIC_OUT_BASE & verify cost bound
  by_cases hc0 : c.cmd = 0#64
  · cases closed
    · have hw0 : winner = 0#64 := hinv rfl
      subst hw0
      by_cases hlt : BitVec.ult a0 4#64
      · -- bid accept
        have hres : execResult b0 b1 b2 b3 0#64 0#64 c.cmd a0 a1 =
            (46, traceBidAccept, { alu := 30, mem := 12, branch := 4 }, 0#64, 0#64,
             [if a0 = 0#64 then a1 else b0, if a0 = 1#64 then a1 else b1,
              if a0 = 2#64 then a1 else b2, if a0 = 3#64 then a1 else b3, 0#64, 0#64]) := by
          unfold execResult; simp [hc0, hlt]
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun' hcoF hx10 hx11 hr4 hr5
        rw [hres] at hrun' hcoF hx10 hx11 hr4 hr5
        dsimp only at hrun' hcoF hx10 hx11 hr4 hr5
        have hdec := decodeV3StatePub_2 sF.mem 0#64 false hr4 hr5
        refine ⟨b0, b1, b2, b3, 0#64, false, 46, sF, traceBidAccept, { alu := 30, mem := 12, branch := 4 },
          0#64, 0#64, _, hstEq, hinv, hrun', hpF, hcoF, by unfold CostVec.le; decide, hx10, hx11, hx12, hdec, ?_⟩
        dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hres]
        refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
        simp [hc0, h01]; rfl
      · -- bid oob reject
        have hres : execResult b0 b1 b2 b3 0#64 0#64 c.cmd a0 a1 =
            (22, traceBidOobReject, { alu := 6, mem := 12, branch := 4 }, 1#64, 0#64,
             [b0, b1, b2, b3, 0#64, 0#64]) := by
          unfold execResult; simp [hc0, hlt]
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun' hcoF hx10 hx11 hr4 hr5
        rw [hres] at hrun' hcoF hx10 hx11 hr4 hr5
        dsimp only at hrun' hcoF hx10 hx11 hr4 hr5
        have hdec := decodeV3StatePub_2 sF.mem 0#64 false hr4 hr5
        refine ⟨b0, b1, b2, b3, 0#64, false, 22, sF, traceBidOobReject, { alu := 6, mem := 12, branch := 4 },
          1#64, 0#64, _, hstEq, hinv, hrun', hpF, hcoF, by unfold CostVec.le; decide, hx10, hx11, hx12, hdec, ?_⟩
        dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hres]
        refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
        simp [hc0, h01]; rfl
    · -- bid closed reject
      have h1ne0 : (1#64 : Word) ≠ 0#64 := by decide
      have hres : execResult b0 b1 b2 b3 1#64 winner c.cmd a0 a1 =
          (20, traceBidClosedReject, { alu := 5, mem := 12, branch := 3 }, 1#64, 0#64,
           [b0, b1, b2, b3, 1#64, winner]) := by
        unfold execResult; simp [hc0, h1ne0]
      simp only [↓reduceIte] at hrun' hcoF hx10 hx11 hr4 hr5
      rw [hres] at hrun' hcoF hx10 hx11 hr4 hr5
      dsimp only at hrun' hcoF hx10 hx11 hr4 hr5
      have hdec := decodeV3StatePub_2 sF.mem winner true hr4 hr5
      refine ⟨b0, b1, b2, b3, winner, true, 20, sF, traceBidClosedReject, { alu := 5, mem := 12, branch := 3 },
        1#64, 0#64, _, hstEq, hinv, hrun', hpF, hcoF, by unfold CostVec.le; decide, hx10, hx11, hx12, hdec, ?_⟩
      dsimp only; simp only [↓reduceIte]; rw [hres]
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
      simp [hc0, h01]; rfl
  · by_cases hc1 : c.cmd = 1#64
    · cases closed
      · have hw0 : winner = 0#64 := hinv rfl
        subst hw0
        have h0ne1 : ¬ ((0#64 : Word) = 1#64) := by decide
        have hres : execResult b0 b1 b2 b3 0#64 0#64 c.cmd a0 a1 =
            (49, traceCloseAccept, { alu := 33, mem := 12, branch := 4 }, 0#64, argmax4 b0 b1 b2 b3,
             [b0, b1, b2, b3, 1#64, argmax4 b0 b1 b2 b3]) := by
          unfold execResult; simp [hc1, h0ne1]
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun' hcoF hx10 hx11 hr4 hr5
        rw [hres] at hrun' hcoF hx10 hx11 hr4 hr5
        dsimp only at hrun' hcoF hx10 hx11 hr4 hr5
        have hdec := decodeV3StatePub_2 sF.mem (argmax4 b0 b1 b2 b3) true hr4 hr5
        refine ⟨b0, b1, b2, b3, 0#64, false, 49, sF, traceCloseAccept, { alu := 33, mem := 12, branch := 4 },
          0#64, argmax4 b0 b1 b2 b3, _, hstEq, hinv, hrun', hpF, hcoF, by unfold CostVec.le; decide, hx10, hx11, hx12, hdec, ?_⟩
        dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hres]
        refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
        simp [hc1]; rfl
      · have hres : execResult b0 b1 b2 b3 1#64 winner c.cmd a0 a1 =
            (22, traceCloseReject, { alu := 6, mem := 12, branch := 4 }, 1#64, 0#64,
             [b0, b1, b2, b3, 1#64, winner]) := by
          unfold execResult; simp [hc1]
        simp only [↓reduceIte] at hrun' hcoF hx10 hx11 hr4 hr5
        rw [hres] at hrun' hcoF hx10 hx11 hr4 hr5
        dsimp only at hrun' hcoF hx10 hx11 hr4 hr5
        have hdec := decodeV3StatePub_2 sF.mem winner true hr4 hr5
        refine ⟨b0, b1, b2, b3, winner, true, 22, sF, traceCloseReject, { alu := 6, mem := 12, branch := 4 },
          1#64, 0#64, _, hstEq, hinv, hrun', hpF, hcoF, by unfold CostVec.le; decide, hx10, hx11, hx12, hdec, ?_⟩
        dsimp only; simp only [↓reduceIte]; rw [hres]
        refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
        simp; rfl
    · cases closed
      · have hw0 : winner = 0#64 := hinv rfl
        subst hw0
        have hres : execResult b0 b1 b2 b3 0#64 0#64 c.cmd a0 a1 =
            (22, traceUnknownCmd, { alu := 6, mem := 12, branch := 4 }, 1#64, 0#64,
             [b0, b1, b2, b3, 0#64, 0#64]) := by
          unfold execResult; simp [hc0, hc1]
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun' hcoF hx10 hx11 hr4 hr5
        rw [hres] at hrun' hcoF hx10 hx11 hr4 hr5
        dsimp only at hrun' hcoF hx10 hx11 hr4 hr5
        have hdec := decodeV3StatePub_2 sF.mem 0#64 false hr4 hr5
        refine ⟨b0, b1, b2, b3, 0#64, false, 22, sF, traceUnknownCmd, { alu := 6, mem := 12, branch := 4 },
          1#64, 0#64, _, hstEq, hinv, hrun', hpF, hcoF, by unfold CostVec.le; decide, hx10, hx11, hx12, hdec, ?_⟩
        dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hres]
        refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
        simp [hc1]; rfl
      · have hres : execResult b0 b1 b2 b3 1#64 winner c.cmd a0 a1 =
            (22, traceUnknownCmd, { alu := 6, mem := 12, branch := 4 }, 1#64, 0#64,
             [b0, b1, b2, b3, 1#64, winner]) := by
          unfold execResult; simp [hc0, hc1]
        simp only [↓reduceIte] at hrun' hcoF hx10 hx11 hr4 hr5
        rw [hres] at hrun' hcoF hx10 hx11 hr4 hr5
        dsimp only at hrun' hcoF hx10 hx11 hr4 hr5
        have hdec := decodeV3StatePub_2 sF.mem winner true hr4 hr5
        refine ⟨b0, b1, b2, b3, winner, true, 22, sF, traceUnknownCmd, { alu := 6, mem := 12, branch := 4 },
          1#64, 0#64, _, hstEq, hinv, hrun', hpF, hcoF, by unfold CostVec.le; decide, hx10, hx11, hx12, hdec, ?_⟩
        dsimp only; simp only [↓reduceIte]; rw [hres]
        refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
        simp; rfl

private theorem execResult_pub_eq (a0 a1 a2 a3 b0 b1 b2 b3 clW w cmd arg0 x1 x2 : Word)
    (harg : cmd = 1#64 → clW ≠ 1#64 → argmax4 a0 a1 a2 a3 = argmax4 b0 b1 b2 b3) :
    let r1 := execResult a0 a1 a2 a3 clW w cmd arg0 x1
    let r2 := execResult b0 b1 b2 b3 clW w cmd arg0 x2
    r1.2.1 = r2.2.1 ∧ r1.2.2.1 = r2.2.2.1 ∧ r1.2.2.2.1 = r2.2.2.2.1 ∧ r1.2.2.2.2.1 = r2.2.2.2.2.1 := by
  dsimp only; unfold execResult
  by_cases hc0 : cmd = 0#64
  · by_cases hcl0 : clW = 0#64
    · by_cases hlt : BitVec.ult arg0 4#64
      · simp only [hc0, hcl0, hlt, ne_eq, not_true_eq_false, ↓reduceIte, and_self]
      · simp only [hc0, hcl0, hlt, ne_eq, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, ↓reduceIte, and_self]
    · simp only [hc0, hcl0, ne_eq, not_false_eq_true, ↓reduceIte, and_self]
  · simp only [hc0, ↓reduceIte]
    by_cases hc1 : cmd = 1#64
    · by_cases hcl1 : clW = 1#64
      · simp only [hc1, hcl1, ↓reduceIte, and_self]
      · simp only [hc1, hcl1, ↓reduceIte, true_and]; exact harg hc1 hcl1
    · simp only [hc1, ↓reduceIte, and_self]

private theorem readEffects_zero (m : Word → BitVec 8) : readEffects m 0 = [] := rfl

private theorem v3CmdOkTy_scalar (cmd : Word) :
    isExtSingleScalarType targetMachine.structs targetMachine.enums EXT_TYPE_FUEL (extCmdOkTy targetMachine cmd) = true := by
  by_cases hc0 : cmd = 0#64
  · subst hc0; rfl
  · by_cases hc1 : cmd = 1#64
    · subst hc1; rfl
    · unfold extCmdOkTy lookupExtHandler
      have b0' : (0 == cmd.toNat) = false := beq_false_of_ne (fun h => hc0 (BitVec.eq_of_toNat_eq h.symm))
      have b1' : (1 == cmd.toNat) = false := beq_false_of_ne (fun h => hc1 (BitVec.eq_of_toNat_eq h.symm))
      simp [b0', b1']; rfl

private theorem v3MachineExtractPub_post (d : ExtMachineSpec) (okTy : ExtType) (s' : MachineState) (pubSt : List ExtVal) (n : Nat)
    (hhas : extMachineHasSecretState d = true)
    (hdec : decodeExtStateFromMem d.structs d.enums
      (extMachinePublicStates d) PUBLIC_OUT_BASE s'.mem EXT_PUBLIC_OUT_MAX_WORDS = some (pubSt, n)) :
    (extMachineExtractPub d okTy s').2.2.2.1 =
      some (projectPublicState d.structs d.enums (extMachinePublicStates d) pubSt) := by
  unfold extMachineExtractPub; dsimp only; rw [hhas]; simp only [↓reduceIte, hdec]; rfl

private theorem v3MachineExtractPub_reply_scalar (d : ExtMachineSpec) (okTy : ExtType) (s' : MachineState)
    (pubSt : List ExtVal) (n : Nat)
    (hhas : extMachineHasSecretState d = true)
    (hdec : decodeExtStateFromMem d.structs d.enums
      (extMachinePublicStates d) PUBLIC_OUT_BASE s'.mem EXT_PUBLIC_OUT_MAX_WORDS = some (pubSt, n))
    (hsc : isExtSingleScalarType d.structs d.enums EXT_TYPE_FUEL okTy = true) :
    (extMachineExtractPub d okTy s').2.1 =
      if (s'.getReg .x10 == 0#64) = true then
        ((decodeExtVal d.structs d.enums okTy [s'.getReg .x11]).map Prod.fst).map
          (projectPublicVal d.structs d.enums okTy)
      else none := by
  unfold extMachineExtractPub; dsimp only; rw [hhas]; simp only [↓reduceIte, hdec, hsc]

private theorem decodeV3Val_u64 (w : Word) :
    decodeExtVal [] [] ExtType.u64 [w] = some (ExtVal.u64 w, []) := rfl

private theorem projectPublicVal_u64 (w : Word) :
    projectPublicVal [] [] ExtType.u64 (ExtVal.u64 w) = ExtVal.u64 w := rfl

private theorem decodeV3Val_unit_cases (w : Word) :
    decodeExtVal [] [] ExtType.unit [w] = some (ExtVal.unit, []) ∨
    decodeExtVal [] [] ExtType.unit [w] = none := by
  change (if (w == 0#64) = true then some (ExtVal.unit, []) else none) = _ ∨
         (if (w == 0#64) = true then some (ExtVal.unit, []) else none) = _
  cases (w == 0#64)
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem projectPublicVal_unit :
    projectPublicVal [] [] ExtType.unit ExtVal.unit = ExtVal.unit := rfl

private theorem v3MachineExtractPub_eq_of_parts (d : ExtMachineSpec) (okTy : ExtType) (s1 s2 : MachineState)
    (pub1 pub2 : List ExtVal) (n1 n2 : Nat)
    (hhas : extMachineHasSecretState d = true)
    (hsc : isExtSingleScalarType d.structs d.enums EXT_TYPE_FUEL okTy = true)
    (h10 : s1.getReg .x10 = s2.getReg .x10)
    (h11 : s1.getReg .x11 = s2.getReg .x11)
    (h12_1 : s1.getReg .x12 = 0#64)
    (h12_2 : s2.getReg .x12 = 0#64)
    (hdec1 : decodeExtStateFromMem d.structs d.enums
      (extMachinePublicStates d) PUBLIC_OUT_BASE s1.mem EXT_PUBLIC_OUT_MAX_WORDS = some (pub1, n1))
    (hdec2 : decodeExtStateFromMem d.structs d.enums
      (extMachinePublicStates d) PUBLIC_OUT_BASE s2.mem EXT_PUBLIC_OUT_MAX_WORDS = some (pub2, n2))
    (hpub : projectPublicState d.structs d.enums (extMachinePublicStates d) pub1 =
            projectPublicState d.structs d.enums (extMachinePublicStates d) pub2) :
    extMachineExtractPub d okTy s1 = extMachineExtractPub d okTy s2 := by
  have h0 : (0#64 : U64).toNat = 0 := by decide
  unfold extMachineExtractPub
  dsimp only
  rw [hhas, h10, h11, h12_1, h12_2, h0]
  simp only [↓reduceIte, hdec1, hdec2, hsc, Option.map_some, hpub, readEffects_zero]

private theorem decodeV3MachineOut_ok_scalar (d : ExtMachineSpec) (okTy : ExtType) (s' : MachineState)
    (pubSt secSt postSt : List ExtVal) (pOff sOff : Nat) (repV : ExtVal)
    (hhas : extMachineHasSecretState d = true)
    (h10 : s'.getReg .x10 = 0#64)
    (h12 : s'.getReg .x12 = 0#64)
    (hpub : decodeExtStateFromMem d.structs d.enums
      (extMachinePublicStates d) PUBLIC_OUT_BASE s'.mem EXT_PUBLIC_OUT_MAX_WORDS = some (pubSt, pOff))
    (hsec : decodeExtStateFromMem d.structs d.enums
      (extMachineSecretStates d) SECRET_STATE_BASE s'.mem EXT_SECRET_STATE_MAX_WORDS = some (secSt, sOff))
    (hmerge : mergeExtStateRegions d.structs d.enums d.states pubSt secSt = some postSt)
    (hsc : isExtSingleScalarType d.structs d.enums EXT_TYPE_FUEL okTy = true)
    (hrep : (decodeExtVal d.structs d.enums okTy [s'.getReg .x11]).map Prod.fst = some repV) :
    decodeExtMachineOut d okTy s' =
      some { status := 0#64, reply := some repV, postState := postSt, effects := [] } := by
  have h0 : (0#64 : U64).toNat = 0 := by decide
  unfold decodeExtMachineOut
  dsimp only
  rw [h10, h12, h0, hhas]
  simp only [show (0 > MAX_EFFECTS) = false by decide, ↓reduceIte, hpub, hsec, hmerge,
             Option.map_some, readEffects_zero, beq_self_eq_true, hsc]
  change (match some ([] : List ExtEffectEvent) with
    | none => none
    | some effs =>
      match Option.map Prod.fst (decodeExtVal d.structs d.enums okTy [s'.getReg .x11]) with
      | none => none
      | some rV => some (ExtMachineOut.mk 0#64 (some rV) postSt effs)) = _
  rw [hrep]

private theorem decodeV3MachineOut_rej (d : ExtMachineSpec) (okTy : ExtType) (s' : MachineState)
    (pubSt secSt postSt : List ExtVal) (pOff sOff : Nat)
    (hhas : extMachineHasSecretState d = true)
    (h10 : s'.getReg .x10 = 1#64)
    (h12 : s'.getReg .x12 = 0#64)
    (hpub : decodeExtStateFromMem d.structs d.enums
      (extMachinePublicStates d) PUBLIC_OUT_BASE s'.mem EXT_PUBLIC_OUT_MAX_WORDS = some (pubSt, pOff))
    (hsec : decodeExtStateFromMem d.structs d.enums
      (extMachineSecretStates d) SECRET_STATE_BASE s'.mem EXT_SECRET_STATE_MAX_WORDS = some (secSt, sOff))
    (hmerge : mergeExtStateRegions d.structs d.enums d.states pubSt secSt = some postSt) :
    decodeExtMachineOut d okTy s' =
      some { status := 1#64, reply := none, postState := postSt, effects := [] } := by
  have h0 : (0#64 : U64).toNat = 0 := by decide
  unfold decodeExtMachineOut
  dsimp only
  rw [h10, h12, h0, hhas]
  simp only [show (0 > MAX_EFFECTS) = false by decide,
             show ((1#64 : U64) == 0#64) = false by decide,
             beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hpub, hsec, hmerge,
             Option.map_some, readEffects_zero]
  rfl

private theorem public_eq_same_obs (c1 c2 : ExtMachineCall)
    (hdom1 : extMachineDomain targetMachine c1.st) (hdom2 : extMachineDomain targetMachine c2.st)
    (hargs1 : extCmdArgsValid targetMachine c1.cmd c1.args) (hargs2 : extCmdArgsValid targetMachine c2.cmd c2.args)
    (hcmd : c1.cmd = c2.cmd)
    (hpubSt : projectPublicState targetMachine.structs targetMachine.enums targetMachine.states c1.st =
              projectPublicState targetMachine.structs targetMachine.enums targetMachine.states c2.st)
    (hpubArgs : match lookupExtHandler targetMachine.handlers c1.cmd.toNat with
      | some h => projectPublicDecls targetMachine.structs targetMachine.enums h.params c1.args =
                  projectPublicDecls targetMachine.structs targetMachine.enums h.params c2.args
      | none => True)
    (hdecl : (extMachineDeclassify targetMachine c1 none).map Prod.snd =
             (extMachineDeclassify targetMachine c2 none).map Prod.snd)
    (steps1 steps2 : Nat) (s1' s2' : MachineState) (tr1 tr2 : List ObsEvent)
    (hr1 : stepNWithObs steps1 (initExtMachineState targetMachine candidateWords c1.st c1.cmd c1.args none) = some (s1', tr1))
    (hr2 : stepNWithObs steps2 (initExtMachineState targetMachine candidateWords c2.st c2.cmd c2.args none) = some (s2', tr2))
    (hp1 : s1'.pc = HALT_ADDR) (hp2 : s2'.pc = HALT_ADDR) :
    extMachineExtractPub targetMachine (extCmdOkTy targetMachine c1.cmd) s1' =
      extMachineExtractPub targetMachine (extCmdOkTy targetMachine c2.cmd) s2' ∧
    tr1 = tr2 ∧ s1'.cost = s2'.cost ∧
    s1'.getReg .x10 = s2'.getReg .x10 ∧
    s1'.getReg .x11 = s2'.getReg .x11 ∧
    s1'.getReg .x12 = s2'.getReg .x12 ∧
    ((decodeExtStateFromMem targetMachine.structs targetMachine.enums (extMachinePublicStates targetMachine) PUBLIC_OUT_BASE s1'.mem EXT_PUBLIC_OUT_MAX_WORDS).map
      (fun p => projectPublicState targetMachine.structs targetMachine.enums (extMachinePublicStates targetMachine) p.1)) =
    ((decodeExtStateFromMem targetMachine.structs targetMachine.enums (extMachinePublicStates targetMachine) PUBLIC_OUT_BASE s2'.mem EXT_PUBLIC_OUT_MAX_WORDS).map
      (fun p => projectPublicState targetMachine.structs targetMachine.enums (extMachinePublicStates targetMachine) p.1)) := by
  obtain ⟨a0, a1, a2, a3, w1, cl1, k1, s1e, tr1e, co1, st1, rp1, pst1, hst1, _, hr1e, hp1e, hco1, _, hx10_1, hx11_1, hx12_1, hdec1, hsum1⟩ :=
    auction_call_obs_summary c1 hdom1 hargs1
  obtain ⟨b0, b1, b2, b3, w2, cl2, k2, s2e, tr2e, co2, st2, rp2, pst2, hst2, _, hr2e, hp2e, hco2, _, hx10_2, hx11_2, hx12_2, hdec2, hsum2⟩ :=
    auction_call_obs_summary c2 hdom2 hargs2
  have hcNone1 : (initExtMachineState targetMachine candidateWords c1.st c1.cmd c1.args none).code HALT_ADDR = none :=
    loadWords_haltAddr_none candidateWords (by decide)
  have hcNone2 : (initExtMachineState targetMachine candidateWords c2.st c2.cmd c2.args none).code HALT_ADDR = none :=
    loadWords_haltAddr_none candidateWords (by decide)
  obtain ⟨_, rfl, rfl⟩ := stepNWithObs_halt_unique hcNone1 hr1 hp1 hr1e hp1e
  obtain ⟨_, rfl, rfl⟩ := stepNWithObs_halt_unique hcNone2 hr2 hp2 hr2e hp2e
  -- Extract public state equality: cl1 = cl2 ∧ w1 = w2
  rw [hst1, hst2, projectPublicState_mk, projectPublicState_mk] at hpubSt
  simp only [List.cons.injEq, ExtVal.bool.injEq, ExtVal.u64.injEq, and_true] at hpubSt
  obtain ⟨hclEq, hwEq⟩ := hpubSt
  subst hclEq; subst hwEq
  -- Extract declassified winner equality when cmd = 1 ∧ cl1 = false
  have hdecl1 : (extMachineDeclassify targetMachine c1 none).map Prod.snd =
      if c1.cmd = 1#64 ∧ cl1 = false then [ExtVal.u64 (argmax4 a0 a1 a2 a3)] else [] := by
    have h := declassify_eq a0 a1 a2 a3 w1 cl1 c1.cmd c1.args hargs1
    rw [← hst1] at h; rw [h]; split <;> rfl
  have hdecl2 : (extMachineDeclassify targetMachine c2 none).map Prod.snd =
      if c2.cmd = 1#64 ∧ cl1 = false then [ExtVal.u64 (argmax4 b0 b1 b2 b3)] else [] := by
    have h := declassify_eq b0 b1 b2 b3 w1 cl1 c2.cmd c2.args hargs2
    rw [← hst2] at h; rw [h]; split <;> rfl
  rw [hdecl1, hdecl2, ← hcmd] at hdecl
  -- Extract public user equality when cmd = 0
  have harg0Eq : extractArg0 c1.cmd c1.args = extractArg0 c2.cmd c2.args := by
    by_cases hc0 : c1.cmd = 0#64
    · have hc02 : c2.cmd = 0#64 := hcmd.symm.trans hc0
      obtain ⟨u1, amt1, ha1⟩ := args_bid_extract c1.args (by rw [← hc0]; exact hargs1)
      obtain ⟨u2, amt2, ha2⟩ := args_bid_extract c2.args (by rw [← hc02]; exact hargs2)
      have hlu0 : lookupExtHandler targetMachine.handlers (0#64 : U64).toNat = some (targetMachine.handlers[0]'(by decide)) := rfl
      rw [hc0, hlu0, ha1, ha2] at hpubArgs
      dsimp only at hpubArgs
      rw [projectPublicDecls_bid, projectPublicDecls_bid] at hpubArgs
      simp only [List.cons.injEq, ExtVal.u64.injEq, and_true] at hpubArgs
      simp [extractArg0, hc0, hc02, ha1, ha2, hpubArgs]
    · have hc02 : c2.cmd ≠ 0#64 := fun h => hc0 (hcmd.trans h)
      simp [extractArg0, hc0, hc02]
  -- Compare all outputs, traces, and costs via execResult_pub_eq (instant, zero unfolding!)
  obtain ⟨_, htr1, hco1', hst1', hrp1', hpst1⟩ := hsum1
  obtain ⟨_, htr2, hco2', hst2', hrp2', hpst2⟩ := hsum2
  have hargEq : c1.cmd = 1#64 → (if cl1 then 1#64 else 0#64) ≠ 1#64 → argmax4 a0 a1 a2 a3 = argmax4 b0 b1 b2 b3 := by
    intro hc1 hclne
    cases cl1
    · simp only [hc1, and_self, ↓reduceIte, List.cons.injEq, ExtVal.u64.injEq, and_true] at hdecl
      exact hdecl
    · exact absurd rfl hclne
  have hpubAll := execResult_pub_eq a0 a1 a2 a3 b0 b1 b2 b3 (if cl1 then 1#64 else 0#64) w1
    c1.cmd (extractArg0 c1.cmd c1.args) (extractArg1 c1.cmd c1.args) (extractArg1 c1.cmd c2.args) hargEq
  have htrEq : tr1 = tr2 := by rw [htr1, htr2, ← harg0Eq, ← hcmd]; exact hpubAll.1
  have hcoEq : co1 = co2 := by rw [hco1', hco2', ← harg0Eq, ← hcmd]; exact hpubAll.2.1
  have hstOutEq : st1 = st2 := by rw [hst1', hst2', ← harg0Eq, ← hcmd]; exact hpubAll.2.2.1
  have hrpEq : rp1 = rp2 := by rw [hrp1', hrp2', ← harg0Eq, ← hcmd]; exact hpubAll.2.2.2
  have hpstEq : projectPublicState targetMachine.structs targetMachine.enums (extMachinePublicStates targetMachine) pst1 =
      projectPublicState targetMachine.structs targetMachine.enums (extMachinePublicStates targetMachine) pst2 := by
    rw [hpst1, hpst2, ← hcmd]
    by_cases h1f : c1.cmd = 1#64 ∧ cl1 = false
    · simp only [h1f, ↓reduceIte, List.cons.injEq, ExtVal.u64.injEq, and_true] at hdecl ⊢
      exact ⟨trivial, hdecl⟩
    · simp [h1f]
  have hpubPostEq :
      ((decodeExtStateFromMem targetMachine.structs targetMachine.enums (extMachinePublicStates targetMachine) PUBLIC_OUT_BASE s1'.mem EXT_PUBLIC_OUT_MAX_WORDS).map
        (fun p => projectPublicState targetMachine.structs targetMachine.enums (extMachinePublicStates targetMachine) p.1)) =
      ((decodeExtStateFromMem targetMachine.structs targetMachine.enums (extMachinePublicStates targetMachine) PUBLIC_OUT_BASE s2'.mem EXT_PUBLIC_OUT_MAX_WORDS).map
        (fun p => projectPublicState targetMachine.structs targetMachine.enums (extMachinePublicStates targetMachine) p.1)) := by
    rw [hdec1, hdec2]; simp only [Option.map_some, Option.some.injEq]; exact hpstEq
  refine ⟨(by rw [← hcmd]; exact v3MachineExtractPub_eq_of_parts targetMachine (extCmdOkTy targetMachine c1.cmd) s1' s2' pst1 pst2 2 2 rfl (v3CmdOkTy_scalar c1.cmd) (by rw [hx10_1, hx10_2, hstOutEq]) (by rw [hx11_1, hx11_2, hrpEq]) hx12_1 hx12_2 hdec1 hdec2 hpstEq),
    htrEq, by rw [hco1, hco2, hcoEq], by rw [hx10_1, hx10_2, hstOutEq],
    by rw [hx11_1, hx11_2, hrpEq], by rw [hx12_1, hx12_2], hpubPostEq⟩

private theorem v3ValEqAux_arr_cons (fuel : Nat) (x y : ExtVal) (xs ys : List ExtVal) :
    extValEqAux (fuel + 1) (ExtVal.arr (x :: xs)) (ExtVal.arr (y :: ys)) =
      match extValEqAux fuel x y with
      | none => none
      | some false => some false
      | some true => extValEqAux (fuel + 1) (ExtVal.arr xs) (ExtVal.arr ys) := by
  simp only [extValEqAux, extValEqAux.extValListEqAux]
  cases extValEqAux fuel x y with
  | none => rfl
  | some b => cases b <;> rfl

private theorem v3ValEqAux_arr_nil_nil (fuel : Nat) :
    extValEqAux (fuel + 1) (ExtVal.arr []) (ExtVal.arr []) = some true := by
  simp [extValEqAux, extValEqAux.extValListEqAux]

private theorem v3ValEqAux_arr_nil_cons (fuel : Nat) (y : ExtVal) (ys : List ExtVal) :
    extValEqAux (fuel + 1) (ExtVal.arr []) (ExtVal.arr (y :: ys)) = some false := by
  simp [extValEqAux, extValEqAux.extValListEqAux]

private theorem v3ValEqAux_arr_cons_nil (fuel : Nat) (x : ExtVal) (xs : List ExtVal) :
    extValEqAux (fuel + 1) (ExtVal.arr (x :: xs)) (ExtVal.arr []) = some false := by
  simp [extValEqAux, extValEqAux.extValListEqAux]

private theorem v3ValEqAux_arr_u64_refl (ws : List U64) :
    extValEqAux 32 (ExtVal.arr (ws.map ExtVal.u64)) (ExtVal.arr (ws.map ExtVal.u64)) = some true := by
  induction ws with
  | nil => exact v3ValEqAux_arr_nil_nil 31
  | cons x rest ih =>
    simp only [List.map_cons]
    rw [v3ValEqAux_arr_cons 31]
    have hx : extValEqAux 31 (ExtVal.u64 x) (ExtVal.u64 x) = some true := by simp [extValEqAux]
    rw [hx]; exact ih

private theorem v3ValEqAux_arr_refl_pubOut (s : U64) (rep : ExtVal) (hrep : extValEqAux 31 rep rep = some true)
    (e : U64) (cl : Bool) (w : U64) :
    extValEqAux 32
      (ExtVal.arr [ExtVal.u64 s, rep, ExtVal.u64 e, ExtVal.bool cl, ExtVal.u64 w])
      (ExtVal.arr [ExtVal.u64 s, rep, ExtVal.u64 e, ExtVal.bool cl, ExtVal.u64 w]) = some true := by
  rw [v3ValEqAux_arr_cons 31, show extValEqAux 31 (ExtVal.u64 s) (ExtVal.u64 s) = some true by simp [extValEqAux]]
  rw [v3ValEqAux_arr_cons 31, hrep]
  rw [v3ValEqAux_arr_cons 31, show extValEqAux 31 (ExtVal.u64 e) (ExtVal.u64 e) = some true by simp [extValEqAux]]
  rw [v3ValEqAux_arr_cons 31, show extValEqAux 31 (ExtVal.bool cl) (ExtVal.bool cl) = some true by simp [extValEqAux]]
  rw [v3ValEqAux_arr_cons 31, show extValEqAux 31 (ExtVal.u64 w) (ExtVal.u64 w) = some true by simp [extValEqAux]]
  exact v3ValEqAux_arr_nil_nil 31

private theorem v3ValEqAux_arr_u64_bool (xs ys : List U64) :
    ∃ b : Bool,
      extValEqAux 32 (ExtVal.arr (xs.map ExtVal.u64)) (ExtVal.arr (ys.map ExtVal.u64)) = some b ∧
      (b = true ↔ xs.map ExtVal.u64 = ys.map ExtVal.u64) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨true, v3ValEqAux_arr_nil_nil 31, by simp⟩
    | cons y rest => exact ⟨false, v3ValEqAux_arr_nil_cons 31 _ _, by simp⟩
  | cons a t1 ih =>
    cases ys with
    | nil => exact ⟨false, v3ValEqAux_arr_cons_nil 31 _ _, by simp⟩
    | cons b t2 =>
      simp only [List.map_cons]
      rw [v3ValEqAux_arr_cons 31]
      have hpair : extValEqAux 31 (ExtVal.u64 a) (ExtVal.u64 b) = some (a == b) := by simp [extValEqAux]
      rw [hpair]
      cases hEq : (a == b)
      · refine ⟨false, rfl, ?_⟩
        simp only [Bool.false_eq_true, false_iff, List.cons.injEq, ExtVal.u64.injEq]
        intro ⟨hab, _⟩; subst hab; simp at hEq
      · have hab : a = b := beq_iff_eq.mp hEq
        subst hab
        obtain ⟨b', hb', hiff'⟩ := ih t2
        exact ⟨b', hb', by simp [hiff']⟩

private theorem v3ValEqAux_arr_pubIn_bool (c1 c2 : U64) (cl1 cl2 : Bool) (w1 w2 : U64) (r1 r2 : List U64) :
    let xs := ExtVal.u64 c1 :: ExtVal.bool cl1 :: ExtVal.u64 w1 :: r1.map ExtVal.u64
    let ys := ExtVal.u64 c2 :: ExtVal.bool cl2 :: ExtVal.u64 w2 :: r2.map ExtVal.u64
    ∃ b : Bool, extValEqAux 32 (ExtVal.arr xs) (ExtVal.arr ys) = some b ∧ (b = true ↔ xs = ys) := by
  dsimp only
  rw [v3ValEqAux_arr_cons 31, show extValEqAux 31 (ExtVal.u64 c1) (ExtVal.u64 c2) = some (c1 == c2) by simp [extValEqAux]]
  cases h1 : (c1 == c2)
  · refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff, List.cons.injEq, ExtVal.u64.injEq]
    intro ⟨hc, _⟩; subst hc; simp at h1
  · have hc : c1 = c2 := beq_iff_eq.mp h1; subst hc
    rw [v3ValEqAux_arr_cons 31, show extValEqAux 31 (ExtVal.bool cl1) (ExtVal.bool cl2) = some (cl1 == cl2) by simp [extValEqAux]]
    cases h2 : (cl1 == cl2)
    · refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff, List.cons.injEq, ExtVal.bool.injEq]
      intro ⟨_, hcl, _⟩; subst hcl; simp at h2
    · have hcl : cl1 = cl2 := beq_iff_eq.mp h2; subst hcl
      rw [v3ValEqAux_arr_cons 31, show extValEqAux 31 (ExtVal.u64 w1) (ExtVal.u64 w2) = some (w1 == w2) by simp [extValEqAux]]
      cases h3 : (w1 == w2)
      · refine ⟨false, rfl, ?_⟩
        simp only [Bool.false_eq_true, false_iff, List.cons.injEq, ExtVal.u64.injEq]
        intro ⟨_, _, hw, _⟩; subst hw; simp at h3
      · have hw : w1 = w2 := beq_iff_eq.mp h3; subst hw
        obtain ⟨b', hb', hiff'⟩ := v3ValEqAux_arr_u64_bool r1 r2
        exact ⟨b', hb', by simp [hiff']⟩

private theorem lookupStr_append_left (xs ys : List (String × ExtVal)) (k : String) (v : ExtVal)
    (h : lookupStr xs k = some v) : lookupStr (xs ++ ys) k = some v := by
  induction xs with
  | nil => cases h
  | cons p rest ih =>
    simp only [List.cons_append, lookupStr, List.find?_cons] at h ⊢
    cases hEq : (p.1 == k)
    · simp only [hEq] at h ⊢; exact ih h
    · simp only [hEq] at h ⊢; exact h

private theorem lookupStr_append_right (xs ys : List (String × ExtVal)) (k : String)
    (hnone : lookupStr xs k = none) : lookupStr (xs ++ ys) k = lookupStr ys k := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.cons_append, lookupStr, List.find?_cons] at hnone ⊢
    cases hEq : (p.1 == k)
    · simp only [hEq] at hnone ⊢; exact ih hnone
    · simp only [hEq] at hnone; cases hnone

private theorem lookupStr_run1_none_run2 (pubIn decl pubOut : List ExtVal)
    (v0 v1 v2 : ExtVal) (tr : List ObsEvent) (co : CostVec)
    (pubSt : List ExtVal) (exo : ExtVal) (k : String)
    (hk0 : (k == "run1") = false)
    (hk1 : (k == "run1.public_inputs") = false)
    (hk2 : (k == "run1.declassified") = false)
    (hk3 : (k == "run1.public_outputs") = false)
    (hkPS : (k == "run1.public_state") = false)
    (hkEx : (k == "run1.exogenous") = false)
    (hk4 : (k == "run1.branch_trace") = false)
    (hkSP : (k == "run1.speculative_pc_trace") = false)
    (hk5 : (k == "run1.mem_trace") = false)
    (hkCL : (k == "run1.cache_line_trace") = false)
    (hk6 : (k == "run1.cost") = false)
    (hk7 : (k == "run1.cost_vec") = false)
    (hk8 : (k == "run1.bids") = false)
    (hk9 : (k == "run1.closed") = false)
    (hk10 : (k == "run1.winner") = false) :
    lookupStr (extHyperRunBindings "run1" pubIn decl pubOut
      [("bids", v0), ("closed", v1), ("winner", v2)] tr co pubSt exo) k = none := by
  have flip : ∀ a b : String, (b == a) = false → (a == b) = false := by
    intro a b h
    cases h' : (a == b)
    · rfl
    · have hab : a = b := beq_iff_eq.mp h'
      subst hab; simp at h
  unfold extHyperRunBindings
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, lookupStr,
             List.find?_cons, List.find?_nil, Option.map_none,
             show ("run1" == k) = false from flip _ _ hk0,
             show ("run1" ++ "." ++ "public_inputs" == k) = false from flip _ _ hk1,
             show ("run1" ++ "." ++ "declassified" == k) = false from flip _ _ hk2,
             show ("run1" ++ "." ++ "public_outputs" == k) = false from flip _ _ hk3,
             show ("run1" ++ "." ++ "public_state" == k) = false from flip _ _ hkPS,
             show ("run1" ++ "." ++ "exogenous" == k) = false from flip _ _ hkEx,
             show ("run1" ++ "." ++ "branch_trace" == k) = false from flip _ _ hk4,
             show ("run1" ++ "." ++ "speculative_pc_trace" == k) = false from flip _ _ hkSP,
             show ("run1" ++ "." ++ "mem_trace" == k) = false from flip _ _ hk5,
             show ("run1" ++ "." ++ "cache_line_trace" == k) = false from flip _ _ hkCL,
             show ("run1" ++ "." ++ "cost" == k) = false from flip _ _ hk6,
             show ("run1" ++ "." ++ "cost_vec" == k) = false from flip _ _ hk7,
             show ("run1" ++ "." ++ "bids" == k) = false from flip _ _ hk8,
             show ("run1" ++ "." ++ "closed" == k) = false from flip _ _ hk9,
             show ("run1" ++ "." ++ "winner" == k) = false from flip _ _ hk10]

private theorem lookupStr_v3HyperRunBindings_run1 (pubIn decl pubOut : List ExtVal)
    (named : List (String × ExtVal)) (tr : List ObsEvent) (co : CostVec)
    (pubSt : List ExtVal) (exo : ExtVal) :
    let bs := extHyperRunBindings "run1" pubIn decl pubOut named tr co pubSt exo
    lookupStr bs "run1.public_inputs" = some (ExtVal.arr pubIn) ∧
    lookupStr bs "run1.declassified" = some (ExtVal.arr decl) ∧
    lookupStr bs "run1.public_outputs" = some (ExtVal.arr pubOut) ∧
    lookupStr bs "run1.branch_trace" = some (obsBranchTraceVal tr) ∧
    lookupStr bs "run1.mem_trace" = some (obsMemTraceVal tr) ∧
    lookupStr bs "run1.cost" = some (costVecVal co) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lookupStr_v3HyperRunBindings_run2 (pubIn decl pubOut : List ExtVal)
    (named : List (String × ExtVal)) (tr : List ObsEvent) (co : CostVec)
    (pubSt : List ExtVal) (exo : ExtVal) :
    let bs := extHyperRunBindings "run2" pubIn decl pubOut named tr co pubSt exo
    lookupStr bs "run2.public_inputs" = some (ExtVal.arr pubIn) ∧
    lookupStr bs "run2.declassified" = some (ExtVal.arr decl) ∧
    lookupStr bs "run2.public_outputs" = some (ExtVal.arr pubOut) ∧
    lookupStr bs "run2.branch_trace" = some (obsBranchTraceVal tr) ∧
    lookupStr bs "run2.mem_trace" = some (obsMemTraceVal tr) ∧
    lookupStr bs "run2.cost" = some (costVecVal co) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_hyperField_eq (fuel : Nat) (env : ExtEnv) (r1 f1 r2 f2 : String) (v1 v2 : ExtVal)
    (h1 : env.lookup (r1 ++ "." ++ f1) = some v1)
    (h2 : env.lookup (r2 ++ "." ++ f2) = some v2) :
    evalExtExpr (fuel + 2) env
      (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField r1 f1) (ExtExpr.hyperField r2 f2)) =
      match extValEqAux 32 v1 v2 with | some b => ExtVal.bool b | none => ExtVal.err := by
  change (match extValEqAux 32 ((env.lookup (r1 ++ "." ++ f1)).getD ExtVal.err)
                              ((env.lookup (r2 ++ "." ++ f2)).getD ExtVal.err) with
    | some b => ExtVal.bool b | none => ExtVal.err) = _
  rw [h1, h2]; rfl

private theorem isSeedWord_of_op_safe (w : InstWord)
    (h57 : ((w.extractLsb' 0 7).toNat == 0x57) = false)
    (h07 : ((w.extractLsb' 0 7).toNat == 0x07) = false)
    (h27 : ((w.extractLsb' 0 7).toNat == 0x27) = false)
    (h2f : ((w.extractLsb' 0 7).toNat == 0x2f) = false)
    (h0f : ((w.extractLsb' 0 7).toNat == 0x0f) = false)
    (h73 : ((w.extractLsb' 0 7).toNat == 0x73) = false) :
    isSeedWord w = false := by
  have hnotSeed : ∀ rd, decodeExt w ≠ some (.seed rd) := by
    intro rd h
    unfold decodeExt at h; dsimp only at h
    simp only [h57, h07, h27, h2f, h0f, h73, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h13 : ((w.extractLsb' 0 7).toNat == 0x13) = true
    · simp only [h13, ↓reduceIte] at h
      by_cases hf3 : ((w.extractLsb' 12 3).toNat == 0x1) = true
      · simp only [hf3, ↓reduceIte] at h
        by_cases ha : ((w.extractLsb' 20 12).toNat == 0x600) = true
        · simp only [ha, ↓reduceIte] at h; cases h
        · simp only [ha] at h
          by_cases hb : ((w.extractLsb' 20 12).toNat == 0x601) = true
          · simp only [hb, ↓reduceIte] at h; cases h
          · simp only [hb] at h
            by_cases hc : ((w.extractLsb' 20 12).toNat == 0x602) = true
            · simp only [hc, ↓reduceIte] at h; cases h
            · simp only [hc] at h; cases h
      · simp only [hf3] at h; cases h
    · simp only [h13] at h
      by_cases h33 : ((w.extractLsb' 0 7).toNat == 0x33) = true
      · simp only [h33, ↓reduceIte] at h
        by_cases hf7 : ((w.extractLsb' 25 7).toNat == 0x05) = true
        · simp only [hf7, ↓reduceIte] at h
          by_cases ha : ((w.extractLsb' 12 3).toNat == 0x5) = true
          · simp only [ha, ↓reduceIte] at h; cases h
          · simp only [ha] at h
            by_cases hb : ((w.extractLsb' 12 3).toNat == 0x7) = true
            · simp only [hb, ↓reduceIte] at h; cases h
            · simp only [hb] at h; cases h
        · simp only [hf7] at h; cases h
      · simp only [h33] at h; cases h
  unfold isSeedWord
  cases decode w with
  | some _ => rfl
  | none =>
    cases h : decodeExt w with
    | none => rfl
    | some e => cases e with
      | seed rd => exact absurd h (hnotSeed rd)
      | _ => rfl

private theorem candidateWords_noSeed : ∀ w ∈ candidateWords, isSeedWord w = false := by
  have hall : candidateWords.all (fun w =>
      !((w.extractLsb' 0 7).toNat == 0x57) &&
      !((w.extractLsb' 0 7).toNat == 0x07) &&
      !((w.extractLsb' 0 7).toNat == 0x27) &&
      !((w.extractLsb' 0 7).toNat == 0x2f) &&
      !((w.extractLsb' 0 7).toNat == 0x0f) &&
      !((w.extractLsb' 0 7).toNat == 0x73)) = true := by decide
  intro w hw
  have h := List.all_eq_true.mp hall w hw
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact isSeedWord_of_op_safe w h.1.1.1.1.1 h.1.1.1.1.2 h.1.1.1.2 h.1.1.2 h.1.2 h.2

private theorem auction_hyper_holds :
    extMachineHyperObligation targetMachine candidateWords := by
  refine extMachineHyperObligation_of_noSeed candidateWords_noSeed ?_ ?_
  · -- Part 1: Real 2-run DeclassifyingNI over stepNWithObs!
    change ∀ cmd : Word, DeclassifyingNI _ _ _
    intro cmd
    constructor
    · -- Termination equivalence
      intro c1 c2 ⟨_, hpub⟩ _
      obtain ⟨hdom1, hdom2, hargs1, hargs2, _, _, _⟩ := hpub
      obtain ⟨_, _, _, _, _, _, k1, s1, tr1, _, _, _, _, _, _, hr1, hp1, _, _, _, _, _, _, _⟩ :=
        auction_call_obs_summary c1 hdom1 hargs1
      obtain ⟨_, _, _, _, _, _, k2, s2, tr2, _, _, _, _, _, _, hr2, hp2, _, _, _, _, _, _, _⟩ :=
        auction_call_obs_summary c2 hdom2 hargs2
      exact ⟨fun _ => ⟨⟨extMachineExtractPub targetMachine (extCmdOkTy targetMachine cmd) s2, tr2, s2.cost⟩, k2, s2, hr2, hp2, rfl, rfl⟩,
             fun _ => ⟨⟨extMachineExtractPub targetMachine (extCmdOkTy targetMachine cmd) s1, tr1, s1.cost⟩, k1, s1, hr1, hp1, rfl, rfl⟩⟩
    · -- Public output, full ObsEvent trace, and CostVec equality
      intro c1 c2 out1 out2 ⟨hcmd1, hpub⟩ hdecl ⟨k1, s1, hr1, hp1, hpo1, hco1⟩ ⟨k2, s2, hr2, hp2, hpo2, hco2⟩
      obtain ⟨hdom1, hdom2, hargs1, hargs2, hcmd, hpubSt, hpubArgs⟩ := hpub
      have hres := public_eq_same_obs c1 c2 hdom1 hdom2 hargs1 hargs2 hcmd hpubSt hpubArgs
        (congrArg (List.map Prod.snd) hdecl)
        k1 k2 s1 s2 out1.trace out2.trace hr1 hr2 hp1 hp2
      have hcmd2 : c2.cmd = cmd := hcmd.symm.trans hcmd1
      rw [hcmd1, hcmd2] at hres
      exact ⟨by rw [hpo1, hpo2]; exact hres.1, hres.2.1, by rw [hco1, hco2]; exact hres.2.2.1⟩
  · -- Part 2: Every hc ∈ targetMachine.hypers holds over all pairs of halted stepNWithObs runs!
    intro hc hhc
    simp only [List.mem_singleton] at hhc; subst hhc
    intro c1 c2 steps1 steps2 s1' s2' tr1 tr2 hdom1 hdom2 hargs1 hargs2 hr1 hr2 hp1 hp2
    dsimp only
    let pubSt1 := projectPublicState targetMachine.structs targetMachine.enums targetMachine.states c1.st
    let pubSt2 := projectPublicState targetMachine.structs targetMachine.enums targetMachine.states c2.st
    let pubIn1 := ExtVal.u64 c1.cmd :: pubSt1 ++
      ((lookupExtHandler targetMachine.handlers c1.cmd.toNat).map (fun h => projectPublicDecls targetMachine.structs targetMachine.enums h.params c1.args)).getD []
    let pubIn2 := ExtVal.u64 c2.cmd :: pubSt2 ++
      ((lookupExtHandler targetMachine.handlers c2.cmd.toNat).map (fun h => projectPublicDecls targetMachine.structs targetMachine.enums h.params c2.args)).getD []
    let decl1 := (extMachineDeclassify targetMachine c1 none).map Prod.snd
    let decl2 := (extMachineDeclassify targetMachine c2 none).map Prod.snd
    let ext1 := extMachineExtractPub targetMachine (extCmdOkTy targetMachine c1.cmd) s1'
    let ext2 := extMachineExtractPub targetMachine (extCmdOkTy targetMachine c2.cmd) s2'
    let pubOut1 := [ExtVal.u64 ext1.1, ext1.2.1.getD ExtVal.unit, ExtVal.u64 ext1.2.2.1] ++ ext1.2.2.2.1.getD []
    let pubOut2 := [ExtVal.u64 ext2.1, ext2.2.1.getD ExtVal.unit, ExtVal.u64 ext2.2.2.1] ++ ext2.2.2.2.1.getD []
    let envH : ExtEnv :=
      { vars :=
          extHyperRunBindings "run1" pubIn1 decl1 pubOut1
            (targetMachine.states.zipWith (fun sd v => (sd.name, v)) c1.st ++ extEntropyBindings targetMachine.entropies none)
            tr1 s1'.cost pubSt1 (extEntropyExogenousVal targetMachine.entropies none) ++
          extHyperRunBindings "run2" pubIn2 decl2 pubOut2
            (targetMachine.states.zipWith (fun sd v => (sd.name, v)) c2.st ++ extEntropyBindings targetMachine.entropies none)
            tr2 s2'.cost pubSt2 (extEntropyExogenousVal targetMachine.entropies none) ++
          evalExtParams targetMachine.structs targetMachine.enums targetMachine.defs targetMachine.params
        defs := targetMachine.defs
        structs := targetMachine.structs
        enums := targetMachine.enums }
    obtain ⟨a0, a1, a2, a3, w1, cl1, hst1, _⟩ := domain_extract c1.st hdom1
    obtain ⟨b0, b1, b2, b3, w2, cl2, hst2, _⟩ := domain_extract c2.st hdom2
    have hzip1 : targetMachine.states.zipWith (fun sd v => (sd.name, v)) c1.st ++ extEntropyBindings targetMachine.entropies none =
        [("bids", ExtVal.arr [ExtVal.u64 a0, ExtVal.u64 a1, ExtVal.u64 a2, ExtVal.u64 a3]),
         ("closed", ExtVal.bool cl1), ("winner", ExtVal.u64 w1)] := by
      rw [hst1]; rfl
    have hluRun1 : ∀ (k : String) (v : ExtVal),
        lookupStr (extHyperRunBindings "run1" pubIn1 decl1 pubOut1
          (targetMachine.states.zipWith (fun sd v => (sd.name, v)) c1.st ++ extEntropyBindings targetMachine.entropies none)
          tr1 s1'.cost pubSt1 (extEntropyExogenousVal targetMachine.entropies none)) k = some v →
        envH.lookup k = some v := by
      intro k v h
      change lookupStr envH.vars k = some v
      dsimp only [envH]; rw [List.append_assoc]
      exact lookupStr_append_left _ _ k v h
    have hluRun2 : ∀ (k : String) (v : ExtVal),
        (k == "run1") = false →
        (k == "run1.public_inputs") = false → (k == "run1.declassified") = false →
        (k == "run1.public_outputs") = false → (k == "run1.public_state") = false →
        (k == "run1.exogenous") = false → (k == "run1.branch_trace") = false →
        (k == "run1.speculative_pc_trace") = false → (k == "run1.mem_trace") = false →
        (k == "run1.cache_line_trace") = false → (k == "run1.cost") = false → (k == "run1.cost_vec") = false →
        (k == "run1.bids") = false → (k == "run1.closed") = false → (k == "run1.winner") = false →
        lookupStr (extHyperRunBindings "run2" pubIn2 decl2 pubOut2
          (targetMachine.states.zipWith (fun sd v => (sd.name, v)) c2.st ++ extEntropyBindings targetMachine.entropies none)
          tr2 s2'.cost pubSt2 (extEntropyExogenousVal targetMachine.entropies none)) k = some v →
        envH.lookup k = some v := by
      intro k v h0 h1 h2 h3 hps hex h4 hsp h5 hcl h6 h7 h8 h9 h10 hv
      change lookupStr envH.vars k = some v
      dsimp only [envH]; rw [List.append_assoc, hzip1]
      rw [lookupStr_append_right _ _ k (lookupStr_run1_none_run2 pubIn1 decl1 pubOut1 _ _ _ tr1 s1'.cost _ _ k h0 h1 h2 h3 hps hex h4 hsp h5 hcl h6 h7 h8 h9 h10)]
      exact lookupStr_append_left _ _ k v hv
    have hcore1 := lookupStr_v3HyperRunBindings_run1 pubIn1 decl1 pubOut1
      (targetMachine.states.zipWith (fun sd v => (sd.name, v)) c1.st ++ extEntropyBindings targetMachine.entropies none)
      tr1 s1'.cost pubSt1 (extEntropyExogenousVal targetMachine.entropies none)
    have hcore2 := lookupStr_v3HyperRunBindings_run2 pubIn2 decl2 pubOut2
      (targetMachine.states.zipWith (fun sd v => (sd.name, v)) c2.st ++ extEntropyBindings targetMachine.entropies none)
      tr2 s2'.cost pubSt2 (extEntropyExogenousVal targetMachine.entropies none)
    have hluPI1 : envH.lookup "run1.public_inputs" = some (ExtVal.arr pubIn1) :=
      hluRun1 _ _ hcore1.1
    have hluPI2 : envH.lookup "run2.public_inputs" = some (ExtVal.arr pubIn2) :=
      hluRun2 _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcore2.1
    have hluD1 : envH.lookup "run1.declassified" = some (ExtVal.arr decl1) :=
      hluRun1 _ _ hcore1.2.1
    have hluD2 : envH.lookup "run2.declassified" = some (ExtVal.arr decl2) :=
      hluRun2 _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcore2.2.1
    -- Extract typed shapes of pubIn1, pubIn2, decl1, decl2
    have hpubArgsForm : ∀ (cmd : U64) (args : List ExtVal), extCmdArgsValid targetMachine cmd args →
        ∃ r : List U64,
          ((lookupExtHandler targetMachine.handlers cmd.toNat).map (fun h => projectPublicDecls targetMachine.structs targetMachine.enums h.params args)).getD [] =
            r.map ExtVal.u64 := by
      intro cmd args hargs
      by_cases hc0 : cmd = 0#64
      · obtain ⟨u, amt, ha⟩ := args_bid_extract args (by rw [← hc0]; exact hargs)
        have hlu0 : lookupExtHandler targetMachine.handlers (0#64 : U64).toNat = some (targetMachine.handlers[0]'(by decide)) := rfl
        rw [hc0, hlu0, ha]; dsimp only [Option.map, Option.getD]; rw [projectPublicDecls_bid]
        exact ⟨[u], rfl⟩
      · by_cases hc1 : cmd = 1#64
        · have ha := args_close_extract args (by rw [← hc1]; exact hargs)
          have hlu1 : lookupExtHandler targetMachine.handlers (1#64 : U64).toNat = some (targetMachine.handlers[1]'(by decide)) := rfl
          rw [hc1, hlu1, ha]; exact ⟨[], rfl⟩
        · have hlu : lookupExtHandler targetMachine.handlers cmd.toNat = none := by
            unfold lookupExtHandler
            have b0' : (0 == cmd.toNat) = false := beq_false_of_ne (fun h => hc0 (BitVec.eq_of_toNat_eq h.symm))
            have b1' : (1 == cmd.toNat) = false := beq_false_of_ne (fun h => hc1 (BitVec.eq_of_toNat_eq h.symm))
            simp [b0', b1']
          rw [hlu]; exact ⟨[], rfl⟩
    obtain ⟨r1, hr1Form⟩ := hpubArgsForm c1.cmd c1.args hargs1
    obtain ⟨r2, hr2Form⟩ := hpubArgsForm c2.cmd c2.args hargs2
    have hpi1Form : pubIn1 = ExtVal.u64 c1.cmd :: ExtVal.bool cl1 :: ExtVal.u64 w1 :: r1.map ExtVal.u64 := by
      dsimp only [pubIn1, pubSt1]; rw [hst1, projectPublicState_mk, hr1Form]; rfl
    have hpi2Form : pubIn2 = ExtVal.u64 c2.cmd :: ExtVal.bool cl2 :: ExtVal.u64 w2 :: r2.map ExtVal.u64 := by
      dsimp only [pubIn2, pubSt2]; rw [hst2, projectPublicState_mk, hr2Form]; rfl
    have hd1Form : ∃ d1 : List U64, decl1 = d1.map ExtVal.u64 := by
      have h := declassify_eq a0 a1 a2 a3 w1 cl1 c1.cmd c1.args hargs1
      rw [← hst1] at h
      by_cases hc : c1.cmd = 1#64 ∧ cl1 = false
      · refine ⟨[argmax4 a0 a1 a2 a3], ?_⟩; dsimp only [decl1]; rw [h]; simp [hc]
      · refine ⟨[], ?_⟩; dsimp only [decl1]; rw [h]; simp [hc]
    have hd2Form : ∃ d2 : List U64, decl2 = d2.map ExtVal.u64 := by
      have h := declassify_eq b0 b1 b2 b3 w2 cl2 c2.cmd c2.args hargs2
      rw [← hst2] at h
      by_cases hc : c2.cmd = 1#64 ∧ cl2 = false
      · refine ⟨[argmax4 b0 b1 b2 b3], ?_⟩; dsimp only [decl2]; rw [h]; simp [hc]
      · refine ⟨[], ?_⟩; dsimp only [decl2]; rw [h]; simp [hc]
    obtain ⟨d1, hd1Eq⟩ := hd1Form
    obtain ⟨d2, hd2Eq⟩ := hd2Form
    obtain ⟨bPI, hbPI, hbPI_iff⟩ := by
      have := v3ValEqAux_arr_pubIn_bool c1.cmd c2.cmd cl1 cl2 w1 w2 r1 r2
      rwa [← hpi1Form, ← hpi2Form] at this
    obtain ⟨bD, hbD, hbD_iff⟩ := by
      have := v3ValEqAux_arr_u64_bool d1 d2
      rwa [← hd1Eq, ← hd2Eq] at this
    have heqPI : evalExtExpr 254 envH
        (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField "run1" "public_inputs") (ExtExpr.hyperField "run2" "public_inputs")) =
        ExtVal.bool bPI := by
      change (match extValEqAux 32 (evalExtExpr 253 envH _) (evalExtExpr 253 envH _) with
        | some b => ExtVal.bool b | none => ExtVal.err) = _
      have h1 : evalExtExpr 253 envH (ExtExpr.hyperField "run1" "public_inputs") = ExtVal.arr pubIn1 := by
        change (envH.lookup "run1.public_inputs").getD ExtVal.err = _; rw [hluPI1]; rfl
      have h2 : evalExtExpr 253 envH (ExtExpr.hyperField "run2" "public_inputs") = ExtVal.arr pubIn2 := by
        change (envH.lookup "run2.public_inputs").getD ExtVal.err = _; rw [hluPI2]; rfl
      rw [h1, h2, hbPI]
    have heqD : evalExtExpr 254 envH
        (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField "run1" "declassified") (ExtExpr.hyperField "run2" "declassified")) =
        ExtVal.bool bD := by
      change (match extValEqAux 32 (evalExtExpr 253 envH _) (evalExtExpr 253 envH _) with
        | some b => ExtVal.bool b | none => ExtVal.err) = _
      have h1 : evalExtExpr 253 envH (ExtExpr.hyperField "run1" "declassified") = ExtVal.arr decl1 := by
        change (envH.lookup "run1.declassified").getD ExtVal.err = _; rw [hluD1]; rfl
      have h2 : evalExtExpr 253 envH (ExtExpr.hyperField "run2" "declassified") = ExtVal.arr decl2 := by
        change (envH.lookup "run2.declassified").getD ExtVal.err = _; rw [hluD2]; rfl
      rw [h1, h2, hbD]
    change (match evalExtExpr 255 envH _ with
      | ExtVal.bool false => ExtVal.bool true
      | ExtVal.bool true => match evalExtExpr 255 envH _ with | ExtVal.bool b => ExtVal.bool b | _ => ExtVal.err
      | _ => ExtVal.err) = ExtVal.bool true
    have handEq : evalExtExpr 255 envH
        (ExtExpr.binOp ExtBinOp.and
          (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField "run1" "public_inputs") (ExtExpr.hyperField "run2" "public_inputs"))
          (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField "run1" "declassified") (ExtExpr.hyperField "run2" "declassified"))) =
        ExtVal.bool (bPI && bD) := by
      change (match evalExtExpr 254 envH _ with
        | ExtVal.bool false => ExtVal.bool false
        | ExtVal.bool true => match evalExtExpr 254 envH _ with | ExtVal.bool b => ExtVal.bool b | _ => ExtVal.err
        | _ => ExtVal.err) = _
      rw [heqPI, heqD]; cases bPI <;> rfl
    rw [handEq]
    cases bPI
    · rfl
    · cases bD
      · rfl
      · have hpi : pubIn1 = pubIn2 := hbPI_iff.mp rfl
        have hd : decl1 = decl2 := hbD_iff.mp rfl
        -- Extract c1.cmd = c2.cmd, projectPublicState equal, projectPublicDecls equal
        have hcmdEq : c1.cmd = c2.cmd := by
          have := congrArg List.head? hpi
          simp [pubIn1, pubIn2] at this
          exact this
        have htail : pubSt1 ++
              ((lookupExtHandler targetMachine.handlers c1.cmd.toNat).map (fun h => projectPublicDecls targetMachine.structs targetMachine.enums h.params c1.args)).getD [] =
            pubSt2 ++
              ((lookupExtHandler targetMachine.handlers c2.cmd.toNat).map (fun h => projectPublicDecls targetMachine.structs targetMachine.enums h.params c2.args)).getD [] := by
          have := congrArg List.tail hpi
          simpa [pubIn1, pubIn2] using this
        have hlenPub1 : pubSt1.length = 2 := by
          dsimp only [pubSt1]; rw [hst1]; rfl
        have hlenPub2 : pubSt2.length = 2 := by
          dsimp only [pubSt2]; rw [hst2]; rfl
        have hpubStEq : pubSt1 = pubSt2 := by
          have ht := congrArg (List.take 2) htail
          rw [List.take_left' hlenPub1, List.take_left' hlenPub2] at ht
          exact ht
        have hpubArgsEq : match lookupExtHandler targetMachine.handlers c1.cmd.toNat with
            | some h => projectPublicDecls targetMachine.structs targetMachine.enums h.params c1.args =
                        projectPublicDecls targetMachine.structs targetMachine.enums h.params c2.args
            | none => True := by
          rw [hpubStEq, hcmdEq] at htail
          have hdrop := List.append_cancel_left htail
          rw [← hcmdEq] at hdrop
          cases hlu : lookupExtHandler targetMachine.handlers c1.cmd.toNat with
          | none => trivial
          | some h => rw [hlu] at hdrop; simpa using hdrop
        have hres := public_eq_same_obs c1 c2 hdom1 hdom2 hargs1 hargs2 hcmdEq hpubStEq hpubArgsEq hd
          steps1 steps2 s1' s2' tr1 tr2 hr1 hr2 hp1 hp2
        obtain ⟨hextEq, htrEq, hcoEq, _, _, _, _⟩ := hres
        have hpubOutEq : pubOut1 = pubOut2 := by
          dsimp only [pubOut1, pubOut2]
          have h : ext1 = ext2 := hextEq
          rw [h]
        -- Extract concrete 5-element form of pubOut1 so v3ValEqAux_arr_refl_pubOut applies
        obtain ⟨_, _, _, _, _, _, k1, s1e, tr1e, _, _, _, pst1, _, _, hr1e, hp1e, _, _, _, _, _, hdec1, hsum1⟩ :=
          auction_call_obs_summary c1 hdom1 hargs1
        have hcNone1 : (initExtMachineState targetMachine candidateWords c1.st c1.cmd c1.args none).code HALT_ADDR = none :=
          loadWords_haltAddr_none candidateWords (by decide)
        obtain ⟨_, rfl, _⟩ := stepNWithObs_halt_unique hcNone1 hr1 hp1 hr1e hp1e
        have hrepRefl : extValEqAux 31 (ext1.2.1.getD ExtVal.unit) (ext1.2.1.getD ExtVal.unit) = some true := by
          have hrepEq := v3MachineExtractPub_reply_scalar targetMachine (extCmdOkTy targetMachine c1.cmd) s1' pst1 2 rfl hdec1 (v3CmdOkTy_scalar c1.cmd)
          change extValEqAux 31 ((extMachineExtractPub targetMachine (extCmdOkTy targetMachine c1.cmd) s1').2.1.getD ExtVal.unit)
                               ((extMachineExtractPub targetMachine (extCmdOkTy targetMachine c1.cmd) s1').2.1.getD ExtVal.unit) = some true
          rw [hrepEq]
          by_cases h0 : (s1'.getReg .x10 == 0#64) = true
          · simp only [h0, ↓reduceIte]
            by_cases hc1 : c1.cmd = 1#64
            · have hty1 : extCmdOkTy targetMachine c1.cmd = ExtType.u64 := by rw [hc1]; rfl
              rw [hty1]
              change extValEqAux 31
                ((((decodeExtVal [] [] ExtType.u64 [s1'.getReg .x11]).map Prod.fst).map (projectPublicVal [] [] ExtType.u64)).getD ExtVal.unit)
                ((((decodeExtVal [] [] ExtType.u64 [s1'.getReg .x11]).map Prod.fst).map (projectPublicVal [] [] ExtType.u64)).getD ExtVal.unit) = some true
              rw [decodeV3Val_u64, Option.map_some, Option.map_some, projectPublicVal_u64, Option.getD_some]
              simp [extValEqAux]
            · have hty0 : extCmdOkTy targetMachine c1.cmd = ExtType.unit := by
                by_cases hc0 : c1.cmd = 0#64
                · rw [hc0]; rfl
                · unfold extCmdOkTy lookupExtHandler
                  have b0' : (0 == c1.cmd.toNat) = false := beq_false_of_ne (fun h => hc0 (BitVec.eq_of_toNat_eq h.symm))
                  have b1' : (1 == c1.cmd.toNat) = false := beq_false_of_ne (fun h => hc1 (BitVec.eq_of_toNat_eq h.symm))
                  simp [b0', b1']
              rw [hty0]
              change extValEqAux 31
                ((((decodeExtVal [] [] ExtType.unit [s1'.getReg .x11]).map Prod.fst).map (projectPublicVal [] [] ExtType.unit)).getD ExtVal.unit)
                ((((decodeExtVal [] [] ExtType.unit [s1'.getReg .x11]).map Prod.fst).map (projectPublicVal [] [] ExtType.unit)).getD ExtVal.unit) = some true
              rcases decodeV3Val_unit_cases (s1'.getReg .x11) with hu | hu <;> rw [hu]
              · rw [Option.map_some, Option.map_some, projectPublicVal_unit, Option.getD_some]; simp [extValEqAux]
              · rw [Option.map_none, Option.map_none, Option.getD_none]; simp [extValEqAux]
          · simp only [h0]; simp [extValEqAux]
        have hpoForm : ∃ clP wP, pubOut1 = [ExtVal.u64 ext1.1, ext1.2.1.getD ExtVal.unit, ExtVal.u64 ext1.2.2.1, ExtVal.bool clP, ExtVal.u64 wP] := by
          have hpost : ext1.2.2.2.1 = some (projectPublicState targetMachine.structs targetMachine.enums (extMachinePublicStates targetMachine) pst1) :=
            v3MachineExtractPub_post targetMachine (extCmdOkTy targetMachine c1.cmd) s1' pst1 2 rfl hdec1
          have hpst : ∃ clP wP, projectPublicState targetMachine.structs targetMachine.enums (extMachinePublicStates targetMachine) pst1 =
              [ExtVal.bool clP, ExtVal.u64 wP] := by
            rw [hsum1.2.2.2.2.2]
            split <;> exact ⟨_, _, rfl⟩
          obtain ⟨clP, wP, hpstEq⟩ := hpst
          refine ⟨clP, wP, ?_⟩
          dsimp only [pubOut1]
          rw [hpost, Option.getD_some, hpstEq]
          rfl
        obtain ⟨clP, wP, hpo1⟩ := hpoForm
        -- Lookup all 8 consequent fields in envH (instant symbolic lookup!)
        have hluPO1 : envH.lookup "run1.public_outputs" = some (ExtVal.arr pubOut1) :=
          hluRun1 _ _ hcore1.2.2.1
        have hluPO2 : envH.lookup "run2.public_outputs" = some (ExtVal.arr pubOut2) :=
          hluRun2 _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcore2.2.2.1
        have hluBT1 : envH.lookup "run1.branch_trace" = some (obsBranchTraceVal tr1) :=
          hluRun1 _ _ hcore1.2.2.2.1
        have hluBT2 : envH.lookup "run2.branch_trace" = some (obsBranchTraceVal tr2) :=
          hluRun2 _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcore2.2.2.2.1
        have hluMT1 : envH.lookup "run1.mem_trace" = some (obsMemTraceVal tr1) :=
          hluRun1 _ _ hcore1.2.2.2.2.1
        have hluMT2 : envH.lookup "run2.mem_trace" = some (obsMemTraceVal tr2) :=
          hluRun2 _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcore2.2.2.2.2.1
        have hluC1 : envH.lookup "run1.cost" = some (costVecVal s1'.cost) :=
          hluRun1 _ _ hcore1.2.2.2.2.2
        have hluC2 : envH.lookup "run2.cost" = some (costVecVal s2'.cost) :=
          hluRun2 _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcore2.2.2.2.2.2
        have heqPO : evalExtExpr 252 envH
            (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField "run1" "public_outputs") (ExtExpr.hyperField "run2" "public_outputs")) =
            ExtVal.bool true := by
          rw [eval_hyperField_eq 250 envH "run1" "public_outputs" "run2" "public_outputs" _ _ hluPO1 hluPO2]
          rw [← hpubOutEq, hpo1, v3ValEqAux_arr_refl_pubOut _ _ hrepRefl]
        have heqBT : evalExtExpr 252 envH
            (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField "run1" "branch_trace") (ExtExpr.hyperField "run2" "branch_trace")) =
            ExtVal.bool true := by
          rw [eval_hyperField_eq 250 envH "run1" "branch_trace" "run2" "branch_trace" _ _ hluBT1 hluBT2]
          rw [htrEq]
          unfold obsBranchTraceVal
          have hmap : tr2.map (fun ev => ExtVal.u64 ev.pc) = (tr2.map (fun ev => ev.pc)).map ExtVal.u64 := by
            rw [List.map_map]; rfl
          rw [hmap, v3ValEqAux_arr_u64_refl]
        have heqMT : evalExtExpr 253 envH
            (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField "run1" "mem_trace") (ExtExpr.hyperField "run2" "mem_trace")) =
            ExtVal.bool true := by
          rw [eval_hyperField_eq 251 envH "run1" "mem_trace" "run2" "mem_trace" _ _ hluMT1 hluMT2]
          rw [htrEq]
          have hmap : obsMemTraceVal tr2 =
              ExtVal.arr ((tr2.map (fun ev => ev.memAddr.getD 0#64)).map ExtVal.u64) := by
            unfold obsMemTraceVal
            congr 1; rw [List.map_map]; congr 1; funext ev; cases h : ev.memAddr <;> simp [h]
          rw [hmap, v3ValEqAux_arr_u64_refl]
        have heqC : evalExtExpr 254 envH
            (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField "run1" "cost") (ExtExpr.hyperField "run2" "cost")) =
            ExtVal.bool true := by
          rw [eval_hyperField_eq 252 envH "run1" "cost" "run2" "cost" _ _ hluC1 hluC2]
          rw [hcoEq]
          unfold costVecVal
          exact congrArg (fun o => match o with | some b => ExtVal.bool b | none => ExtVal.err)
            (v3ValEqAux_arr_u64_refl [BitVec.ofNat 64 s2'.cost.alu, BitVec.ofNat 64 s2'.cost.mem,
              BitVec.ofNat 64 s2'.cost.branch, BitVec.ofNat 64 s2'.cost.mulDiv])
        have hconseq : evalExtExpr 255 envH
            (ExtExpr.binOp ExtBinOp.and
              (ExtExpr.binOp ExtBinOp.and
                (ExtExpr.binOp ExtBinOp.and
                  (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField "run1" "public_outputs") (ExtExpr.hyperField "run2" "public_outputs"))
                  (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField "run1" "branch_trace") (ExtExpr.hyperField "run2" "branch_trace")))
                (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField "run1" "mem_trace") (ExtExpr.hyperField "run2" "mem_trace")))
              (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField "run1" "cost") (ExtExpr.hyperField "run2" "cost"))) = ExtVal.bool true := by
          have ha1 : evalExtExpr 253 envH
              (ExtExpr.binOp ExtBinOp.and
                (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField "run1" "public_outputs") (ExtExpr.hyperField "run2" "public_outputs"))
                (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField "run1" "branch_trace") (ExtExpr.hyperField "run2" "branch_trace"))) =
              ExtVal.bool true := by
            change (match evalExtExpr 252 envH _ with
              | ExtVal.bool false => ExtVal.bool false
              | ExtVal.bool true => match evalExtExpr 252 envH _ with | ExtVal.bool b => ExtVal.bool b | _ => ExtVal.err
              | _ => ExtVal.err) = _
            rw [heqPO, heqBT]
          have ha2 : evalExtExpr 254 envH
              (ExtExpr.binOp ExtBinOp.and
                (ExtExpr.binOp ExtBinOp.and
                  (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField "run1" "public_outputs") (ExtExpr.hyperField "run2" "public_outputs"))
                  (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField "run1" "branch_trace") (ExtExpr.hyperField "run2" "branch_trace")))
                (ExtExpr.binOp ExtBinOp.eq (ExtExpr.hyperField "run1" "mem_trace") (ExtExpr.hyperField "run2" "mem_trace"))) =
              ExtVal.bool true := by
            change (match evalExtExpr 253 envH _ with
              | ExtVal.bool false => ExtVal.bool false
              | ExtVal.bool true => match evalExtExpr 253 envH _ with | ExtVal.bool b => ExtVal.bool b | _ => ExtVal.err
              | _ => ExtVal.err) = _
            rw [ha1, heqMT]
          change (match evalExtExpr 254 envH _ with
            | ExtVal.bool false => ExtVal.bool false
            | ExtVal.bool true => match evalExtExpr 254 envH _ with | ExtVal.bool b => ExtVal.bool b | _ => ExtVal.err
            | _ => ExtVal.err) = _
          rw [ha2, heqC]
        rw [hconseq]
        rfl

-- 1-step self-stabilization (`recover within 1 steps`) via `recoverCmd = 1#64` (`close()`)!
private def recoverStepFn (ws : List Word) : List Word :=
  match ws with
  | [b0, b1, b2, b3, closedW, winnerW] =>
    if closedW = 1#64 then [b0, b1, b2, b3, 1#64, winnerW]
    else [b0, b1, b2, b3, 1#64, argmax4 b0 b1 b2 b3]
  | _ => ws

private theorem auction_recover_holds :
    extMachineRecoverObligation targetMachine candidateWords candidateCostBound := by
  refine extMachineRecoverObligation_of_noSeed candidateWords_noSeed ?_
  intro rc hrc
  simp only [List.mem_singleton] at hrc; subst hrc
  refine ⟨1#64, recoverStepFn, ⟨targetMachine.handlers[1]'(by decide), by simp, rfl⟩, ?_, ?_, ?_⟩
  · -- SelfStabilizing 1 Inv recoverStepFn
    have hinvStep : ∀ ws : List Word,
        (recoverStepFn ws).length = extMachineStateWordLen targetMachine →
        ∃ st rem, decodeExtState targetMachine.structs targetMachine.enums targetMachine.states (recoverStepFn ws) = some (st, rem) ∧
              rem.all (· == 0#64) = true ∧
              extMachineDomain targetMachine st := by
      intro ws hlen
      have hwlen : extMachineStateWordLen targetMachine = 6 := rfl
      rw [hwlen] at hlen
      match ws with
      | [b0, b1, b2, b3, closedW, winnerW] =>
        dsimp only [recoverStepFn]
        by_cases h1 : closedW = 1#64
        · simp only [h1, ↓reduceIte]
          refine ⟨mkState b0 b1 b2 b3 true winnerW, [], rfl, rfl,
            mkState_domain b0 b1 b2 b3 winnerW true (by intro h; cases h)⟩
        · simp only [h1, ↓reduceIte]
          refine ⟨mkState b0 b1 b2 b3 true (argmax4 b0 b1 b2 b3), [], rfl, rfl,
            mkState_domain b0 b1 b2 b3 (argmax4 b0 b1 b2 b3) true (by intro h; cases h)⟩
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
        simp [recoverStepFn] at hlen
    exact selfStabilizing_of_entry_and_closed 1 _ recoverStepFn
      (fun ws => hinvStep ws)
      (fun ws _ => hinvStep ws)
  · -- Length preservation
    intro ws hlen
    have hwlen : extMachineStateWordLen targetMachine = 6 := rfl
    rw [hwlen] at hlen ⊢
    match ws with
    | [b0, b1, b2, b3, closedW, winnerW] =>
      dsimp only [recoverStepFn]; split <;> rfl
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hlen
  · -- RV64IM execution of recoverCmd = 1#64 matches recoverStepFn on ALL arbitrary 6-word states!
    intro ws hlen
    have hwlen : extMachineStateWordLen targetMachine = 6 := rfl
    rw [hwlen] at hlen ⊢
    match ws with
    | [b0, b1, b2, b3, closedW, winnerW] =>
      obtain ⟨sF, hrun, hpF, hcoF, _, _, _, hout, _, _, _, _, _, _⟩ :=
        auction_rv64_obs_exec b0 b1 b2 b3 closedW winnerW 1#64 0#64 0#64 0#64
      have hstep : stepN (execResult b0 b1 b2 b3 closedW winnerW 1#64 0#64 0#64).1
          (initExtRecoverState targetMachine candidateWords [b0, b1, b2, b3, closedW, winnerW] 1#64 none) = some sF := by
        have h := stepNWithObs_fst_eq_stepN (execResult b0 b1 b2 b3 closedW winnerW 1#64 0#64 0#64).1
          { initMachineState candidateWords [b0, b1, b2, b3, closedW, winnerW] 1#64 0#64 0#64 0#64 with ramEnd := 0x40030000#64 }
        rw [hrun] at h; exact h.symm
      have h10 : (1#64 : Word) ≠ 0#64 := by decide
      refine ⟨_, sF, hstep, hpF, ?_, ?_⟩
      · rw [hcoF]; unfold execResult
        by_cases h1 : closedW = 1#64 <;>
          simp only [h10, h1, ↓reduceIte] <;> (unfold CostVec.le; decide)
      · have hhas : extMachineHasSecretState targetMachine = true := rfl
        simp only [hhas, ↓reduceIte]; rw [hout]; unfold execResult recoverStepFn
        by_cases h1 : closedW = 1#64 <;>
          simp only [h10, h1, ↓reduceIte]
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hlen

private theorem auction_step_correct (st : List ExtVal) (cmd : Word) (args : List ExtVal)
    (hdom : extMachineDomain targetMachine st) (hargs : extCmdArgsValid targetMachine cmd args) :
    ∃ steps s' out,
      stepN steps (initExtMachineState targetMachine candidateWords st cmd args none) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval (extMachineStateSize targetMachine)) ∧
      (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
      decodeExtMachineOut targetMachine (extCmdOkTy targetMachine cmd) s' = some out ∧
      extMachineDomain targetMachine out.postState ∧
      denoteExtMachineValid targetMachine st cmd args out none := by
  obtain ⟨b0, b1, b2, b3, winner, closed, rfl, hinv⟩ := domain_extract st hdom
  let a0 := extractArg0 cmd args
  let a1 := extractArg1 cmd args
  have hinit := initV3MachineState_eq b0 b1 b2 b3 winner closed cmd args hargs
  obtain ⟨sF, hrun, hpF, hcoF, hx10, hx11, hx12, _, hr0, hr1, hr2, hr3, hr4, hr5⟩ :=
    auction_rv64_obs_exec b0 b1 b2 b3 (if closed then 1#64 else 0#64) winner cmd a0 a1 0#64
  have hstep : stepN (execResult b0 b1 b2 b3 (if closed then 1#64 else 0#64) winner cmd a0 a1).1
      (initExtMachineState targetMachine candidateWords (mkState b0 b1 b2 b3 closed winner) cmd args none) = some sF := by
    rw [hinit]
    have h := stepNWithObs_fst_eq_stepN (execResult b0 b1 b2 b3 (if closed then 1#64 else 0#64) winner cmd a0 a1).1
      { initMachineState candidateWords [b0, b1, b2, b3, if closed then 1#64 else 0#64, winner] cmd a0 a1 0#64 with ramEnd := 0x40030000#64 }
    rw [hrun] at h; exact h.symm
  have heff : (sF.getReg .x12).toNat ≤ MAX_EFFECTS := by rw [hx12]; decide
  by_cases hc0 : cmd = 0#64
  · subst hc0
    obtain ⟨u, a, rfl⟩ := args_bid_extract args hargs
    have ha0 : a0 = u := rfl
    have ha1 : a1 = a := rfl
    rw [ha0, ha1] at hstep hcoF hx10 hx11 hr0 hr1 hr2 hr3 hr4 hr5
    have hokTy : extCmdOkTy targetMachine 0#64 = ExtType.unit := rfl
    rw [hokTy]
    cases closed
    · have hw0 : winner = 0#64 := hinv rfl; subst hw0
      by_cases hlt : BitVec.ult u 4#64
      · -- bid accept
        have hres : execResult b0 b1 b2 b3 0#64 0#64 0#64 u a =
            (46, traceBidAccept, { alu := 30, mem := 12, branch := 4 }, 0#64, 0#64,
             [if u = 0#64 then a else b0, if u = 1#64 then a else b1,
              if u = 2#64 then a else b2, if u = 3#64 then a else b3, 0#64, 0#64]) := by
          unfold execResult; simp [hlt]
        simp only [Bool.false_eq_true, ↓reduceIte] at hstep hcoF hx10 hx11 hr0 hr1 hr2 hr3 hr4 hr5
        rw [hres] at hstep hcoF hx10 hx11 hr0 hr1 hr2 hr3 hr4 hr5
        dsimp only at hstep hcoF hx10 hx11 hr0 hr1 hr2 hr3 hr4 hr5
        let b0' := if u = 0#64 then a else b0
        let b1' := if u = 1#64 then a else b1
        let b2' := if u = 2#64 then a else b2
        let b3' := if u = 3#64 then a else b3
        have hpubDec := decodeV3StatePub_2 sF.mem 0#64 false hr4 hr5
        have hsecDec := decodeV3StateSec_4 sF.mem b0' b1' b2' b3' hr0 hr1 hr2 hr3
        refine ⟨46, sF, { status := 0#64, reply := some ExtVal.unit, postState := mkState b0' b1' b2' b3' false 0#64, effects := [] },
          hstep, hpF, by rw [hcoF]; unfold CostVec.le; decide, heff,
          decodeV3MachineOut_ok_scalar targetMachine ExtType.unit sF _ _ _ 2 4 ExtVal.unit rfl hx10 hx12 hpubDec hsecDec rfl rfl (by rw [hx11]; rfl),
          mkState_domain b0' b1' b2' b3' 0#64 false (fun _ => rfl),
          denote_bid_accept b0 b1 b2 b3 u a hlt⟩
      · -- bid oob reject
        have hres : execResult b0 b1 b2 b3 0#64 0#64 0#64 u a =
            (22, traceBidOobReject, { alu := 6, mem := 12, branch := 4 }, 1#64, 0#64,
             [b0, b1, b2, b3, 0#64, 0#64]) := by
          unfold execResult; simp [hlt]
        simp only [Bool.false_eq_true, ↓reduceIte] at hstep hcoF hx10 hx11 hr0 hr1 hr2 hr3 hr4 hr5
        rw [hres] at hstep hcoF hx10 hx11 hr0 hr1 hr2 hr3 hr4 hr5
        dsimp only at hstep hcoF hx10 hx11 hr0 hr1 hr2 hr3 hr4 hr5
        have hpubDec := decodeV3StatePub_2 sF.mem 0#64 false hr4 hr5
        have hsecDec := decodeV3StateSec_4 sF.mem b0 b1 b2 b3 hr0 hr1 hr2 hr3
        refine ⟨22, sF, { status := 1#64, reply := none, postState := mkState b0 b1 b2 b3 false 0#64, effects := [] },
          hstep, hpF, by rw [hcoF]; unfold CostVec.le; decide, heff,
          decodeV3MachineOut_rej targetMachine ExtType.unit sF _ _ _ 2 4 rfl hx10 hx12 hpubDec hsecDec rfl,
          mkState_domain b0 b1 b2 b3 0#64 false (fun _ => rfl),
          denote_bid_reject_oob b0 b1 b2 b3 u a (Bool.eq_false_iff.mpr hlt)⟩
    · -- bid closed reject
      have h1ne0 : (1#64 : Word) ≠ 0#64 := by decide
      have hres : execResult b0 b1 b2 b3 1#64 winner 0#64 u a =
          (20, traceBidClosedReject, { alu := 5, mem := 12, branch := 3 }, 1#64, 0#64,
           [b0, b1, b2, b3, 1#64, winner]) := by
        unfold execResult; simp [h1ne0]
      simp only [↓reduceIte] at hstep hcoF hx10 hx11 hr0 hr1 hr2 hr3 hr4 hr5
      rw [hres] at hstep hcoF hx10 hx11 hr0 hr1 hr2 hr3 hr4 hr5
      dsimp only at hstep hcoF hx10 hx11 hr0 hr1 hr2 hr3 hr4 hr5
      have hpubDec := decodeV3StatePub_2 sF.mem winner true hr4 hr5
      have hsecDec := decodeV3StateSec_4 sF.mem b0 b1 b2 b3 hr0 hr1 hr2 hr3
      refine ⟨20, sF, { status := 1#64, reply := none, postState := mkState b0 b1 b2 b3 true winner, effects := [] },
        hstep, hpF, by rw [hcoF]; unfold CostVec.le; decide, heff,
        decodeV3MachineOut_rej targetMachine ExtType.unit sF _ _ _ 2 4 rfl hx10 hx12 hpubDec hsecDec rfl,
        mkState_domain b0 b1 b2 b3 winner true (fun h => by cases h),
        denote_bid_reject_closed b0 b1 b2 b3 winner u a⟩
  · by_cases hc1 : cmd = 1#64
    · subst hc1
      have ha := args_close_extract args hargs; subst ha
      have hokTy : extCmdOkTy targetMachine 1#64 = ExtType.u64 := rfl
      rw [hokTy]
      cases closed
      · have hw0 : winner = 0#64 := hinv rfl; subst hw0
        have h0ne1 : ¬ ((0#64 : Word) = 1#64) := by decide
        have hres : execResult b0 b1 b2 b3 0#64 0#64 1#64 a0 a1 =
            (49, traceCloseAccept, { alu := 33, mem := 12, branch := 4 }, 0#64, argmax4 b0 b1 b2 b3,
             [b0, b1, b2, b3, 1#64, argmax4 b0 b1 b2 b3]) := by
          unfold execResult; simp [h0ne1]
        simp only [Bool.false_eq_true, ↓reduceIte] at hstep hcoF hx10 hx11 hr0 hr1 hr2 hr3 hr4 hr5
        rw [hres] at hstep hcoF hx10 hx11 hr0 hr1 hr2 hr3 hr4 hr5
        dsimp only at hstep hcoF hx10 hx11 hr0 hr1 hr2 hr3 hr4 hr5
        have hpubDec := decodeV3StatePub_2 sF.mem (argmax4 b0 b1 b2 b3) true hr4 hr5
        have hsecDec := decodeV3StateSec_4 sF.mem b0 b1 b2 b3 hr0 hr1 hr2 hr3
        refine ⟨49, sF, { status := 0#64, reply := some (ExtVal.u64 (argmax4 b0 b1 b2 b3)),
                          postState := mkState b0 b1 b2 b3 true (argmax4 b0 b1 b2 b3), effects := [] },
          hstep, hpF, by rw [hcoF]; unfold CostVec.le; decide, heff,
          decodeV3MachineOut_ok_scalar targetMachine ExtType.u64 sF _ _ _ 2 4 (ExtVal.u64 (argmax4 b0 b1 b2 b3)) rfl hx10 hx12 hpubDec hsecDec rfl rfl (by rw [hx11]; rfl),
          mkState_domain b0 b1 b2 b3 (argmax4 b0 b1 b2 b3) true (fun h => by cases h),
          denote_close_accept b0 b1 b2 b3⟩
      · have hres : execResult b0 b1 b2 b3 1#64 winner 1#64 a0 a1 =
            (22, traceCloseReject, { alu := 6, mem := 12, branch := 4 }, 1#64, 0#64,
             [b0, b1, b2, b3, 1#64, winner]) := by
          unfold execResult; simp
        simp only [↓reduceIte] at hstep hcoF hx10 hx11 hr0 hr1 hr2 hr3 hr4 hr5
        rw [hres] at hstep hcoF hx10 hx11 hr0 hr1 hr2 hr3 hr4 hr5
        dsimp only at hstep hcoF hx10 hx11 hr0 hr1 hr2 hr3 hr4 hr5
        have hpubDec := decodeV3StatePub_2 sF.mem winner true hr4 hr5
        have hsecDec := decodeV3StateSec_4 sF.mem b0 b1 b2 b3 hr0 hr1 hr2 hr3
        refine ⟨22, sF, { status := 1#64, reply := none, postState := mkState b0 b1 b2 b3 true winner, effects := [] },
          hstep, hpF, by rw [hcoF]; unfold CostVec.le; decide, heff,
          decodeV3MachineOut_rej targetMachine ExtType.u64 sF _ _ _ 2 4 rfl hx10 hx12 hpubDec hsecDec rfl,
          mkState_domain b0 b1 b2 b3 winner true (fun h => by cases h),
          denote_close_reject b0 b1 b2 b3 winner⟩
    · -- Unknown cmd -> atomic reject
      have hlu : lookupExtHandler targetMachine.handlers cmd.toNat = none := by
        unfold lookupExtHandler
        have b0' : (0 == cmd.toNat) = false := beq_false_of_ne (fun h => hc0 (BitVec.eq_of_toNat_eq h.symm))
        have b1' : (1 == cmd.toNat) = false := beq_false_of_ne (fun h => hc1 (BitVec.eq_of_toNat_eq h.symm))
        simp [b0', b1']
      have hres : execResult b0 b1 b2 b3 (if closed then 1#64 else 0#64) winner cmd a0 a1 =
          (22, traceUnknownCmd, { alu := 6, mem := 12, branch := 4 }, 1#64, 0#64,
           [b0, b1, b2, b3, if closed then 1#64 else 0#64, winner]) := by
        unfold execResult; simp [hc0, hc1]
      rw [hres] at hstep hcoF hx10 hx11 hr0 hr1 hr2 hr3 hr4 hr5
      dsimp only at hstep hcoF hx10 hx11 hr0 hr1 hr2 hr3 hr4 hr5
      have hpubDec := decodeV3StatePub_2 sF.mem winner closed hr4 hr5
      have hsecDec := decodeV3StateSec_4 sF.mem b0 b1 b2 b3 hr0 hr1 hr2 hr3
      refine ⟨22, sF, { status := 1#64, reply := none, postState := mkState b0 b1 b2 b3 closed winner, effects := [] },
        hstep, hpF, by rw [hcoF]; unfold CostVec.le; decide, heff,
        decodeV3MachineOut_rej targetMachine (extCmdOkTy targetMachine cmd) sF _ _ _ 2 4 rfl hx10 hx12 hpubDec hsecDec rfl,
        mkState_domain b0 b1 b2 b3 winner closed hinv, by unfold denoteExtMachineValid; rw [hlu]; exact ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem machineDomain_of_domainTrace (st : List ExtVal) (tr : List ExtEffectEvent)
    (h : extMachineDomainTrace targetMachine st tr) :
    extMachineDomain targetMachine st := by
  obtain ⟨_, ⟨hlen, hty⟩, hinvs⟩ := h
  match st with
  | [v0, v1, v2] =>
    have hv0 := hty 0 (by decide) (by simp)
    have hv1 := hty 1 (by decide) (by simp)
    have hv2 := hty 2 (by decide) (by simp)
    obtain ⟨b0, b1, b2, b3, rfl⟩ := hasType_bids4_extract v0 hv0
    obtain ⟨closed, rfl⟩ := hasTypeBool_bool_32_extract v1 hv1
    obtain ⟨winner, rfl⟩ := hasTypeBool_u64_32_extract v2 hv2
    have hinv := hinvs _ (List.Mem.head _)
    apply mkState_domain b0 b1 b2 b3 winner closed
    intro hcl; subst hcl
    let envI := extMachineStateEnv targetMachine (mkState b0 b1 b2 b3 false winner) tr
    have hclV : evalExtExpr 254 envI (ExtExpr.var "closed") = ExtVal.bool false := rfl
    have hwinV : evalExtExpr 254 envI (ExtExpr.var "winner") = ExtVal.u64 winner := rfl
    change (match (match evalExtExpr 254 envI (ExtExpr.var "closed") with | ExtVal.bool b => ExtVal.bool !b | _ => ExtVal.err) with
      | ExtVal.bool false => ExtVal.bool true
      | ExtVal.bool true =>
        match (match extValEqAux 32 (evalExtExpr 254 envI (ExtExpr.var "winner")) (evalExtExpr 254 envI (ExtExpr.u64Lit 0#64)) with
               | some b => ExtVal.bool b | none => ExtVal.err) with
        | ExtVal.bool b => ExtVal.bool b | _ => ExtVal.err
      | _ => ExtVal.err) = ExtVal.bool true at hinv
    rw [hclV, hwinV] at hinv
    simp [evalExtExpr, extValEqAux] at hinv
    exact hinv
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hlen

private theorem domain_to_domainTrace (st : List ExtVal) (tr : List ExtEffectEvent)
    (h : extMachineDomain targetMachine st) :
    extMachineDomainTrace targetMachine st tr := by
  obtain ⟨b0, b1, b2, b3, winner, closed, rfl, hinv⟩ := domain_extract st h
  exact mkState_domain_trace b0 b1 b2 b3 winner closed tr hinv

private theorem auction_total_correct_aux :
    WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec targetSpec candidateWords candidateCostBound := by
  refine totalCorrectExtMachine_of_noSeed (by decide) (by decide) rfl candidateWords_noSeed
    auction_hyper_holds auction_recover_holds (fun _ h => nomatch h) ?_ ?_
  · intro st tr cmd args steps s' out hreach hargs hrun hhalt hdec
    have hdomTr : extMachineDomainTrace targetMachine st tr := by
      cases hreach with
      | init _ hd => exact hd
      | step _ _ _ _ _ _ hd => exact hd
    have hdom : extMachineDomain targetMachine st := machineDomain_of_domainTrace st tr hdomTr
    obtain ⟨k, sE, outE, hrunE, hhaltE, _, _, hdecE, hpostDom, _⟩ :=
      auction_step_correct st cmd args hdom hargs
    have hcodeNone : (initExtMachineState targetMachine candidateWords st cmd args none).code HALT_ADDR = none :=
      loadWords_haltAddr_none candidateWords (by decide)
    have hsEq : s' = sE := (stepN_halt_unique hcodeNone hrun hhalt hrunE hhaltE).2
    rw [hsEq, hdecE, Option.some.injEq] at hdec
    subst hdec
    exact domain_to_domainTrace outE.postState (tr ++ outE.effects) hpostDom
  · intro st cmd args hdom hargs
    exact auction_step_correct st cmd args hdom hargs

private theorem execStmts_no_emit_em_nil :
    ∀ (stmts : List ExtStmt) (fuel : Nat) (env : ExtEnv) (dec : List ExtVal) (pers : Bool) (res : ExtStmtResult),
      (∀ s ∈ stmts, match s with | .emitEff _ _ _ => False | .ifElse _ _ _ => False | _ => True) →
      ExecExtStmtsAux fuel env [] dec pers stmts res →
      match res with
      | .ok _ _ em _ _ => em = []
      | .cont _ em _ _ => em = []
      | .reject _ _ => True := by
  intro stmts
  induction stmts with
  | nil =>
    intro fuel env dec pers res _ hex
    cases fuel with
    | zero => cases hex
    | succ f => subst hex; rfl
  | cons s rest ih =>
    intro fuel env dec pers res hno hex
    cases fuel with
    | zero => cases hex
    | succ f =>
      have hs0 := hno s (List.Mem.head _)
      have hrest : ∀ x ∈ rest, match x with | .emitEff _ _ _ => False | .ifElse _ _ _ => False | _ => True :=
        fun x hx => hno x (List.Mem.tail _ hx)
      cases s with
      | req cond =>
        rcases hex with ⟨_, hnext⟩ | ⟨_, rfl⟩
        · exact ih f env dec pers res hrest hnext
        · trivial
      | ens cond => exact ih f env dec pers res hrest hex.2
      | letBind nm val => exact ih f _ dec pers res hrest hex.2
      | pick vn lo hi p t =>
        rcases hex with ⟨_, _, hnext⟩ | ⟨_, _, _, _, _, rfl⟩
        · exact ih f _ dec pers res hrest hnext
        · trivial
      | nextAssign lv val =>
        have h2 := hex.2
        cases hup : applyExtLValueUpdate env lv (evalExtExpr EXT_EVAL_FUEL env val) with
        | none => rw [hup] at h2; subst h2; trivial
        | some vars' => rw [hup] at h2; exact ih f _ dec pers res hrest h2
      | emitEff _ _ _ => exact False.elim hs0
      | declassify e wc _ =>
        cases wc with
        | none => exact ih f env _ pers res hrest hex.2
        | some w =>
          rcases hex with ⟨_, _, hnext⟩ | ⟨_, hnext⟩
          · exact ih f env _ pers res hrest hnext
          · exact ih f env dec pers res hrest hnext
      | persistBarrier => exact ih f env dec true res hrest hex
      | ifElse _ _ _ => exact False.elim hs0
      | replyOk val =>
        have h2 := hex.2
        subst h2; rfl
      | replyReject => subst hex; trivial

private theorem auction_budget_ok_aux :
    WrelaCore.Constitution.ExtendedSpec.WithinBudgetExtSpec targetSpec targetDeploy candidateCostBound := by
  refine ⟨by decide, by decide, by decide, ?_, trivial, trivial, trivial, trivial, trivial, ?_⟩
  · intro n hlo hhi
    have h10 : (1 == 0) = false := rfl
    simp only [candidateCostBound, CostBound.totalSteps, CostBound.eval, CostVec.total,
               AxisBound.eval, BudgetExpr.eval, ceilDiv, h10, Bool.false_eq_true, ↓reduceIte]
    omega
  · intro st cmd args out _ _ hval
    unfold denoteExtMachineValid at hval
    cases hlu : lookupExtHandler targetMachine.handlers cmd.toNat with
    | none =>
      rw [hlu] at hval
      rw [hval.2.2.2]; decide
    | some h =>
      rw [hlu] at hval
      obtain ⟨_, res, hex, hres⟩ := hval
      have hmem : h ∈ targetMachine.handlers := List.mem_of_find?_eq_some hlu
      have hno : ∀ s ∈ h.stmts, match s with | .emitEff _ _ _ => False | .ifElse _ _ _ => False | _ => True := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> (intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl <;> trivial)
      have hem := execStmts_no_emit_em_nil h.stmts EXT_STMT_FUEL _ [] false res hno hex
      cases res with
      | ok env' repVal em dec pers =>
        dsimp only at hem hres
        rw [hres.2.2.2.2.1, hem]; decide
      | cont env' em dec pers =>
        dsimp only at hem hres
        rw [hres.2.2.2.2.1, hem]; decide
      | reject dec vg =>
        dsimp only at hres
        rw [hres.2.2.2]; decide

private theorem auction_non_vacuous_aux :
    WrelaCore.Constitution.ExtendedSpec.NonVacuousExt targetSpec := by
  have hinitSt : extMachineInitState targetMachine = some (mkState 0#64 0#64 0#64 0#64 false 0#64) := rfl
  have hdomInit : extMachineDomain targetMachine (mkState 0#64 0#64 0#64 0#64 false 0#64) :=
    mkState_domain 0#64 0#64 0#64 0#64 0#64 false (fun _ => rfl)
  have hreachInit : ReachableFromInitExt targetMachine (mkState 0#64 0#64 0#64 0#64 false 0#64) :=
    ReachableFromInitExt.init hinitSt hdomInit
  have hdomClosed : extMachineDomain targetMachine (mkState 0#64 0#64 0#64 0#64 true 0#64) :=
    mkState_domain 0#64 0#64 0#64 0#64 0#64 true (fun h => by cases h)
  have hcloseInit : denoteExtMachineValid targetMachine (mkState 0#64 0#64 0#64 0#64 false 0#64) 1#64 []
      { status := 0#64, reply := some (ExtVal.u64 0#64), postState := mkState 0#64 0#64 0#64 0#64 true 0#64, effects := [] } none :=
    denote_close_accept 0#64 0#64 0#64 0#64
  have hreachClosed : ReachableFromInitExt targetMachine (mkState 0#64 0#64 0#64 0#64 true 0#64) :=
    ReachableFromInitExt.step rfl hreachInit
      (by unfold extCmdArgsValid lookupExtHandler; exact ⟨rfl, fun i hi _ => by simp at hi⟩)
      hcloseInit rfl rfl hdomClosed
  have hinvTot : ∀ st, extStatesMatchVals targetMachine.structs targetMachine.enums targetMachine.states st →
      ∀ inv ∈ targetMachine.invariants, evalExtPredTotal (extMachineStateEnv targetMachine st) inv := by
    intro st ⟨hlen, hty⟩ inv hinv
    simp only [List.mem_singleton] at hinv; subst hinv
    match st with
    | [v0, v1, v2] =>
      have hv0 := hty 0 (by decide) (by simp)
      have hv1 := hty 1 (by decide) (by simp)
      have hv2 := hty 2 (by decide) (by simp)
      obtain ⟨b0, b1, b2, b3, rfl⟩ := hasType_bids4_extract v0 hv0
      obtain ⟨closed, rfl⟩ := hasTypeBool_bool_32_extract v1 hv1
      obtain ⟨winner, rfl⟩ := hasTypeBool_u64_32_extract v2 hv2
      let envI := extMachineStateEnv targetMachine (mkState b0 b1 b2 b3 closed winner)
      cases closed
      · cases hw : (winner == 0#64) with
        | true =>
          have hw0 : winner = 0#64 := beq_iff_eq.mp hw
          subst hw0
          apply Or.inl
          change evalExtExpr 256 envI _ = ExtVal.bool true
          simp [envI, extMachineStateEnv, mkState, mkBids, evalExtExpr, ExtEnv.lookup, lookupStr, extValEqAux]
        | false =>
          apply Or.inr
          change evalExtExpr 256 envI _ = ExtVal.bool false
          have hclV : evalExtExpr 254 envI (ExtExpr.var "closed") = ExtVal.bool false := rfl
          have hwinV : evalExtExpr 254 envI (ExtExpr.var "winner") = ExtVal.u64 winner := rfl
          change (match (match evalExtExpr 254 envI (ExtExpr.var "closed") with | ExtVal.bool b => ExtVal.bool !b | _ => ExtVal.err) with
            | ExtVal.bool false => ExtVal.bool true
            | ExtVal.bool true =>
              match (match extValEqAux 32 (evalExtExpr 254 envI (ExtExpr.var "winner")) (evalExtExpr 254 envI (ExtExpr.u64Lit 0#64)) with
                     | some b => ExtVal.bool b | none => ExtVal.err) with
              | ExtVal.bool b => ExtVal.bool b | _ => ExtVal.err
            | _ => ExtVal.err) = ExtVal.bool false
          rw [hclV, hwinV]
          simp [evalExtExpr, extValEqAux, hw]
      · apply Or.inl
        change evalExtExpr 256 envI _ = ExtVal.bool true
        rfl
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hlen
  refine ⟨by decide, hinvTot, ⟨mkState 0#64 0#64 0#64 0#64 false 0#64, hinitSt, hdomInit⟩, ?_⟩
  intro h hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl
  · -- Handler 0 (`bid`): accept from init with (0, 100), explicit guard-reject from reached closed state!
    have hargsOk : extDeclsMatchVals targetMachine.structs targetMachine.enums
        [⟨"user", ExtType.u64⟩, ⟨"amount", ExtType.graded false ExtSecrecy.sec ExtType.u64⟩]
        [ExtVal.u64 0#64, ExtVal.u64 100#64] :=
      ⟨rfl, fun i hi _ => by
        have h2 : i = 0 ∨ i = 1 := by simp only [List.length_cons, List.length_nil] at hi; omega
        rcases h2 with rfl | rfl <;> rfl⟩
    refine ⟨⟨mkState 0#64 0#64 0#64 0#64 false 0#64, [ExtVal.u64 0#64, ExtVal.u64 100#64], none,
        { status := 0#64, reply := some ExtVal.unit, postState := mkState 100#64 0#64 0#64 0#64 false 0#64, effects := [] },
        rfl, hreachInit, hargsOk, denote_bid_accept 0#64 0#64 0#64 0#64 0#64 100#64 (by decide), rfl,
        mkState_domain 100#64 0#64 0#64 0#64 0#64 false (fun _ => rfl)⟩,
      fun _ => ⟨⟨mkState 0#64 0#64 0#64 0#64 true 0#64, [ExtVal.u64 0#64, ExtVal.u64 100#64], none,
        rfl, hreachClosed, hargsOk, ⟨[], denote_bid_reject_closed_exec 0#64 0#64 0#64 0#64 0#64 0#64 100#64⟩⟩,
        by
          simp only [extStmtsGuardsNonDead]
          exact ⟨⟨mkState 0#64 0#64 0#64 0#64 true 0#64, [ExtVal.u64 0#64, ExtVal.u64 100#64], none,
            extHandlerEnv0 targetMachine (targetMachine.handlers[0]'(by decide)) (mkState 0#64 0#64 0#64 0#64 true 0#64) [ExtVal.u64 0#64, ExtVal.u64 100#64] none,
            [], [], false, rfl, hdomClosed.2.1, hargsOk, rfl,
            by change evalExtExpr 256 _ _ = ExtVal.bool false; rfl⟩, trivial⟩⟩⟩
  · -- Handler 1 (`close`): accept from init, explicit guard-reject from reached closed state!
    have hargsEmpty : extDeclsMatchVals targetMachine.structs targetMachine.enums [] [] :=
      ⟨rfl, fun i hi _ => by simp at hi⟩
    refine ⟨⟨mkState 0#64 0#64 0#64 0#64 false 0#64, [], none,
        { status := 0#64, reply := some (ExtVal.u64 0#64), postState := mkState 0#64 0#64 0#64 0#64 true 0#64, effects := [] },
        rfl, hreachInit, hargsEmpty, hcloseInit, rfl, hdomClosed⟩,
      fun _ => ⟨⟨mkState 0#64 0#64 0#64 0#64 true 0#64, [], none,
        rfl, hreachClosed, hargsEmpty, ⟨[], denote_close_reject_exec 0#64 0#64 0#64 0#64 0#64⟩⟩,
        by
          simp only [extStmtsGuardsNonDead]
          exact ⟨⟨mkState 0#64 0#64 0#64 0#64 true 0#64, [], none,
            extHandlerEnv0 targetMachine (targetMachine.handlers[1]'(by decide)) (mkState 0#64 0#64 0#64 0#64 true 0#64) [] none,
            [], [], false, rfl, hdomClosed.2.1, hargsEmpty, rfl,
            by change evalExtExpr 256 _ _ = ExtVal.bool false; rfl⟩, trivial⟩⟩⟩

end SealedAuctionArrayProof

theorem candidate_total_correct :
WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec (WrelaCore.Constitution.ExtendedSpec.ExtSpec.machine { name := "SealedAuctionArray", params := [], structs := [], enums := [], defs := [], vocabs := [], states := [{ name := "bids", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := (WrelaCore.Constitution.ExtendedSpec.ExtType.graded false WrelaCore.Constitution.ExtendedSpec.ExtSecrecy.sec (WrelaCore.Constitution.ExtendedSpec.ExtType.array WrelaCore.Constitution.ExtendedSpec.ExtType.u64 4 4)), init := none }, { name := "closed", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit false)) }, { name := "winner", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }], effects := [], externPorts := [], entropies := [], invariants := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "closed")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "winner") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)))], recovers := [{ steps := 1, viaHandler := none }], hypers := [{ run1 := "run1", run2 := "run2", body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "public_inputs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "public_inputs")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "declassified") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "declassified"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "public_outputs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "public_outputs")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "branch_trace") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "branch_trace"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "mem_trace") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "mem_trace"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "cost") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "cost")))) }], handlers := [{ name := "bid", cmdId := 0, params := [⟨"user", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"amount", (WrelaCore.Constitution.ExtendedSpec.ExtType.graded false WrelaCore.Constitution.ExtendedSpec.ExtSecrecy.sec WrelaCore.Constitution.ExtendedSpec.ExtType.u64)⟩], okTy := WrelaCore.Constitution.ExtendedSpec.ExtType.unit, stmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "closed"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.index (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "bids") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "user")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "amount")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk WrelaCore.Constitution.ExtendedSpec.ExtExpr.unitLit)] }, { name := "close", cmdId := 1, params := [], okTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, stmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "closed"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.declassify (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "argmax" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "bids")]) none none), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "closed") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit true)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "winner") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "argmax" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "bids")])), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "winner"))] }] }) candidateWords candidateCostBound :=
  SealedAuctionArrayProof.auction_total_correct_aux

theorem candidate_budget_ok :
WrelaCore.Constitution.ExtendedSpec.WithinBudgetExtSpec (WrelaCore.Constitution.ExtendedSpec.ExtSpec.machine { name := "SealedAuctionArray", params := [], structs := [], enums := [], defs := [], vocabs := [], states := [{ name := "bids", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := (WrelaCore.Constitution.ExtendedSpec.ExtType.graded false WrelaCore.Constitution.ExtendedSpec.ExtSecrecy.sec (WrelaCore.Constitution.ExtendedSpec.ExtType.array WrelaCore.Constitution.ExtendedSpec.ExtType.u64 4 4)), init := none }, { name := "closed", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit false)) }, { name := "winner", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }], effects := [], externPorts := [], entropies := [], invariants := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "closed")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "winner") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)))], recovers := [{ steps := 1, viaHandler := none }], hypers := [{ run1 := "run1", run2 := "run2", body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "public_inputs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "public_inputs")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "declassified") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "declassified"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "public_outputs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "public_outputs")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "branch_trace") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "branch_trace"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "mem_trace") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "mem_trace"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "cost") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "cost")))) }], handlers := [{ name := "bid", cmdId := 0, params := [⟨"user", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"amount", (WrelaCore.Constitution.ExtendedSpec.ExtType.graded false WrelaCore.Constitution.ExtendedSpec.ExtSecrecy.sec WrelaCore.Constitution.ExtendedSpec.ExtType.u64)⟩], okTy := WrelaCore.Constitution.ExtendedSpec.ExtType.unit, stmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "closed"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.index (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "bids") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "user")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "amount")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk WrelaCore.Constitution.ExtendedSpec.ExtExpr.unitLit)] }, { name := "close", cmdId := 1, params := [], okTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, stmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "closed"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.declassify (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "argmax" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "bids")]) none none), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "closed") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit true)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "winner") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "argmax" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "bids")])), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "winner"))] }] }) ({ stepBudget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 256 }, maxEffects := 0, streamWithinSteps := none, encodeStepBudget := none, decodeStepBudget := none, expectedStepsNum := none, expectedStepsDen := none, expectedStepBudget := none }) candidateCostBound :=
  SealedAuctionArrayProof.auction_budget_ok_aux

theorem spec_non_vacuous :
WrelaCore.Constitution.ExtendedSpec.NonVacuousExt (WrelaCore.Constitution.ExtendedSpec.ExtSpec.machine { name := "SealedAuctionArray", params := [], structs := [], enums := [], defs := [], vocabs := [], states := [{ name := "bids", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := (WrelaCore.Constitution.ExtendedSpec.ExtType.graded false WrelaCore.Constitution.ExtendedSpec.ExtSecrecy.sec (WrelaCore.Constitution.ExtendedSpec.ExtType.array WrelaCore.Constitution.ExtendedSpec.ExtType.u64 4 4)), init := none }, { name := "closed", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit false)) }, { name := "winner", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }], effects := [], externPorts := [], entropies := [], invariants := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "closed")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "winner") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)))], recovers := [{ steps := 1, viaHandler := none }], hypers := [{ run1 := "run1", run2 := "run2", body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "public_inputs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "public_inputs")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "declassified") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "declassified"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "public_outputs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "public_outputs")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "branch_trace") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "branch_trace"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "mem_trace") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "mem_trace"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "cost") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "cost")))) }], handlers := [{ name := "bid", cmdId := 0, params := [⟨"user", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"amount", (WrelaCore.Constitution.ExtendedSpec.ExtType.graded false WrelaCore.Constitution.ExtendedSpec.ExtSecrecy.sec WrelaCore.Constitution.ExtendedSpec.ExtType.u64)⟩], okTy := WrelaCore.Constitution.ExtendedSpec.ExtType.unit, stmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "closed"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.index (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "bids") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "user")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "amount")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk WrelaCore.Constitution.ExtendedSpec.ExtExpr.unitLit)] }, { name := "close", cmdId := 1, params := [], okTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, stmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "closed"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.declassify (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "argmax" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "bids")]) none none), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "closed") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit true)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "winner") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "argmax" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "bids")])), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "winner"))] }] }) :=
  SealedAuctionArrayProof.auction_non_vacuous_aux
