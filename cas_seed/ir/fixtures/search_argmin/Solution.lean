/-
  IR-backed 6-kernel RV64IM proof for `cas_seed/ir/fixtures/search_argmin/spec.wrela`.
  Imports `WrelaIR`, `WrelaIRSpecLib`, and `WrelaIRToRv64` from `.cas/heads/prooflib`
  and proves `TotalCorrectRv64`, `WithinBudgetRv64`, and `NonVacuous` with ZERO
  manual RV64 instruction stepping!

  Zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`, zero floats.
-/
import WrelaCore.Core.Canonical
import WrelaIR
import WrelaIRSpecLib
import WrelaIRToRv64

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical
open WrelaIR
open WrelaIRSpecLib
open WrelaIRToRv64

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.pure { name := "search_argmin", params := [{ name := "xs", ty := (WrelaCore.Core.Canonical.CanonType.seq WrelaCore.Core.Canonical.CanonType.u64 1 1024) }], retTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), accept := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "xs")])) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "j" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "xs")]) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "xs") (WrelaCore.Core.Canonical.CanonExpr.var "result")) (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "xs") (WrelaCore.Core.Canonical.CanonExpr.var "j")))) (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "j" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "xs") (WrelaCore.Core.Canonical.CanonExpr.var "result")) (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "xs") (WrelaCore.Core.Canonical.CanonExpr.var "j")))))), tie := WrelaCore.Core.Canonical.CanonTiePolicy.smallest }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 65536 }, maxEffects := 0, maxMemBytes := 16384, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

noncomputable def candidateWords : List (BitVec 32) :=
  WrelaIRToRv64.rv64CanonSearchArgminWords

noncomputable def candidateCostBound : WrelaCore.Constitution.CostBound :=
  WrelaIRToRv64.irRv64CanonCostBound WrelaIRSpecLib.searchArgminIR

theorem candidate_words_exact :
  candidateWords = [0x00050193#32, 0x00080213#32, 0x40006837#32, 0x00000893#32, 0x00058293#32, 0x00060313#32, 0x00068393#32, 0x00070413#32, 0x00078493#32, 0x400086b7#32, 0x00000913#32, 0x00000993#32, 0x00000a13#32, 0x00000a93#32, 0x00000b13#32, 0x00000b93#32, 0x00000c13#32, 0x00000c93#32, 0x00000d13#32, 0x00000d93#32, 0x00000793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c18e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00100b13#32, 0x005b3bb3#32, 0x040b8463#32, 0x003b1e13#32, 0x01c18e33#32, 0x000e3c03#32, 0x014c3cb3#32, 0x01903e33#32, 0x41c00e33#32, 0x014c4eb3#32, 0x01cefeb3#32, 0x01da4a33#32, 0x01903e33#32, 0x41c00e33#32, 0x015b4eb3#32, 0x01cefeb3#32, 0x01dacab3#32, 0x013b0b33#32, 0x005b3bb3#32, 0xfbdff06f#32, 0x000a8513#32, 0x00000593#32, 0x00008067#32, 0x00000513#32, 0x00100593#32, 0x00088613#32, 0x00008067#32] :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 15393 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1025 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2051 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section IRSearchArgminProof

private theorem eval_binOp_step (fuel : Nat) (oldE curE nextE : CanonEnv)
    (op : CanonBinOp) (a b : CanonExpr) (va vb : CanonVal)
    (ha : WrelaCore.Core.Canonical.evalExpr fuel oldE curE nextE a = some va)
    (hb : WrelaCore.Core.Canonical.evalExpr fuel oldE curE nextE b = some vb) :
    WrelaCore.Core.Canonical.evalExpr (fuel + 1) oldE curE nextE (.binOp op a b) =
      WrelaCore.Core.Canonical.evalBinOp op va vb := by
  simp only [WrelaCore.Core.Canonical.evalExpr, ha, hb]

private theorem eval_index_step (fuel : Nat) (oldE curE nextE : CanonEnv)
    (c i : CanonExpr) (vs : List CanonVal) (idx : Nat) (v : CanonVal)
    (hc : WrelaCore.Core.Canonical.evalExpr fuel oldE curE nextE c = some (.seq vs))
    (hi : WrelaCore.Core.Canonical.evalExpr fuel oldE curE nextE i = some (.u64 idx))
    (hv : vs[idx]? = some v) :
    WrelaCore.Core.Canonical.evalExpr (fuel + 1) oldE curE nextE (.index c i) = some v := by
  simp only [WrelaCore.Core.Canonical.evalExpr, hc, hi, hv]

private theorem eval_len_xs (fuel : Nat) (env : CanonEnv) (vals : List CanonVal)
    (hxs : envLookup env "xs" = some (.seq vals)) :
    WrelaCore.Core.Canonical.evalExpr (fuel + 2) [] env [] (.call "len" [.var "xs"]) =
      some (.u64 vals.length) := by
  simp [WrelaCore.Core.Canonical.evalExpr, List.mapM, List.mapM.loop, hxs, evalBuiltinCall]

private theorem eval_argmin_ensure (xs : List Word) (idx : Nat)
    (hLen : xs.length ≤ 1024) (hIdxLt : idx < xs.length)
    (hAllLe : ∀ j, j < xs.length → (xs.getD idx 0#64).toNat ≤ (xs.getD j 0#64).toNat)
    (hPrevLt : ∀ j, j < idx → (xs.getD idx 0#64).toNat < (xs.getD j 0#64).toNat) :
    let env := envBind [("xs", .seq (xs.map wordToCanonVal))] "result" (.u64 idx)
    evalProp [] env []
      (.binOp .and (.binOp .lt (.var "result") (.call "len" [.var "xs"]))
        (.binOp .and
          (.quant .forallQ "j" (.u64Lit 0) (.call "len" [.var "xs"])
            (.binOp .le (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j"))))
          (.quant .forallQ "j" (.u64Lit 0) (.var "result")
            (.binOp .lt (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j")))))) := by
  intro env
  let vals := xs.map wordToCanonVal
  have hValsLen : vals.length = xs.length := List.length_map _
  have hBestEq : xs[idx]? = some (xs.getD idx 0#64) := by
    rw [List.getElem?_eq_getElem hIdxLt, list_getD_eq_getElem xs 0#64 hIdxLt]
  have hValsIdx : vals[idx]? = some (.u64 (xs.getD idx 0#64).toNat) := by
    simp only [vals, List.getElem?_map, hBestEq, Option.map_some, wordToCanonVal]
  have hCapN : (decide (xs.length > CANON_MAX_LIST_LEN)) = false := by
    unfold CANON_MAX_LIST_LEN; exact decide_eq_false (by omega)
  have hCapI : (decide (idx > CANON_MAX_LIST_LEN)) = false := by
    unfold CANON_MAX_LIST_LEN; exact decide_eq_false (by omega)
  have hQ1 : WrelaCore.Core.Canonical.evalExpr 254 [] env []
      (.quant .forallQ "j" (.u64Lit 0) (.call "len" [.var "xs"])
        (.binOp .le (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j")))) =
      some (.bool true) := by
    have hLoE : WrelaCore.Core.Canonical.evalExpr 253 [] env [] (.u64Lit 0) = some (.u64 0) := rfl
    have hHiE : WrelaCore.Core.Canonical.evalExpr 253 [] env [] (.call "len" [.var "xs"]) = some (.u64 xs.length) := by
      rw [← hValsLen]; exact eval_len_xs 251 env vals rfl
    unfold WrelaCore.Core.Canonical.evalExpr; dsimp only
    rw [hLoE, hHiE]
    simp only [Nat.sub_zero, hCapN, Bool.false_eq_true, ↓reduceIte, Nat.not_lt_zero, decide_false, Bool.false_or]
    rw [show (List.range xs.length).map (fun d => 0 + d) = List.range xs.length from by simp [Nat.zero_add]]
    suffices hF : ∀ ks : List Nat, (∀ k ∈ ks, k < xs.length) →
        ks.foldlM (fun acc k =>
          if !acc then some false
          else match WrelaCore.Core.Canonical.evalExpr 253 [] (envBind env "j" (.u64 k)) []
              (.binOp .le (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j"))) with
            | some (.bool b) => some b
            | _ => none) true = some true by
      exact congrArg (Option.map CanonVal.bool) (hF (List.range xs.length) (fun k hk => List.mem_range.mp hk))
    intro ks hks
    induction ks with
    | nil => rfl
    | cons k rest ih =>
      have hk : k < xs.length := hks k (List.Mem.head _)
      have hGetK : xs[k]? = some (xs.getD k 0#64) := by
        rw [List.getElem?_eq_getElem hk, list_getD_eq_getElem xs 0#64 hk]
      have hVK : vals[k]? = some (.u64 (xs.getD k 0#64).toNat) := by
        simp only [vals, List.getElem?_map, hGetK, Option.map_some, wordToCanonVal]
      have hIdx1 : WrelaCore.Core.Canonical.evalExpr 252 [] (envBind env "j" (.u64 k)) []
          (.index (.var "xs") (.var "result")) = some (.u64 (xs.getD idx 0#64).toNat) :=
        eval_index_step 251 [] _ [] (.var "xs") (.var "result") vals idx (.u64 (xs.getD idx 0#64).toNat) rfl rfl hValsIdx
      have hIdx2 : WrelaCore.Core.Canonical.evalExpr 252 [] (envBind env "j" (.u64 k)) []
          (.index (.var "xs") (.var "j")) = some (.u64 (xs.getD k 0#64).toNat) :=
        eval_index_step 251 [] _ [] (.var "xs") (.var "j") vals k (.u64 (xs.getD k 0#64).toNat) rfl rfl hVK
      have hStep : WrelaCore.Core.Canonical.evalExpr 253 [] (envBind env "j" (.u64 k)) []
          (.binOp .le (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j"))) =
          some (.bool true) := by
        rw [eval_binOp_step 252 [] _ [] .le _ _ _ _ hIdx1 hIdx2]
        simp only [evalBinOp, decide_eq_true (hAllLe k hk)]
      simp only [List.foldlM_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hStep,
        Option.bind_eq_bind, Option.bind_some]
      exact ih (fun x hx => hks x (List.Mem.tail _ hx))
  have hQ2 : WrelaCore.Core.Canonical.evalExpr 254 [] env []
      (.quant .forallQ "j" (.u64Lit 0) (.var "result")
        (.binOp .lt (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j")))) =
      some (.bool true) := by
    have hLoE : WrelaCore.Core.Canonical.evalExpr 253 [] env [] (.u64Lit 0) = some (.u64 0) := rfl
    have hHiE : WrelaCore.Core.Canonical.evalExpr 253 [] env [] (.var "result") = some (.u64 idx) := rfl
    unfold WrelaCore.Core.Canonical.evalExpr; dsimp only
    rw [hLoE, hHiE]
    simp only [Nat.sub_zero, hCapI, Bool.false_eq_true, ↓reduceIte, Nat.not_lt_zero, decide_false, Bool.false_or]
    rw [show (List.range idx).map (fun d => 0 + d) = List.range idx from by simp [Nat.zero_add]]
    suffices hF : ∀ ks : List Nat, (∀ k ∈ ks, k < idx) →
        ks.foldlM (fun acc k =>
          if !acc then some false
          else match WrelaCore.Core.Canonical.evalExpr 253 [] (envBind env "j" (.u64 k)) []
              (.binOp .lt (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j"))) with
            | some (.bool b) => some b
            | _ => none) true = some true by
      exact congrArg (Option.map CanonVal.bool) (hF (List.range idx) (fun k hk => List.mem_range.mp hk))
    intro ks hks
    induction ks with
    | nil => rfl
    | cons k rest ih =>
      have hk : k < idx := hks k (List.Mem.head _)
      have hkLen : k < xs.length := by omega
      have hGetK : xs[k]? = some (xs.getD k 0#64) := by
        rw [List.getElem?_eq_getElem hkLen, list_getD_eq_getElem xs 0#64 hkLen]
      have hVK : vals[k]? = some (.u64 (xs.getD k 0#64).toNat) := by
        simp only [vals, List.getElem?_map, hGetK, Option.map_some, wordToCanonVal]
      have hIdx1 : WrelaCore.Core.Canonical.evalExpr 252 [] (envBind env "j" (.u64 k)) []
          (.index (.var "xs") (.var "result")) = some (.u64 (xs.getD idx 0#64).toNat) :=
        eval_index_step 251 [] _ [] (.var "xs") (.var "result") vals idx (.u64 (xs.getD idx 0#64).toNat) rfl rfl hValsIdx
      have hIdx2 : WrelaCore.Core.Canonical.evalExpr 252 [] (envBind env "j" (.u64 k)) []
          (.index (.var "xs") (.var "j")) = some (.u64 (xs.getD k 0#64).toNat) :=
        eval_index_step 251 [] _ [] (.var "xs") (.var "j") vals k (.u64 (xs.getD k 0#64).toNat) rfl rfl hVK
      have hStep : WrelaCore.Core.Canonical.evalExpr 253 [] (envBind env "j" (.u64 k)) []
          (.binOp .lt (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j"))) =
          some (.bool true) := by
        rw [eval_binOp_step 252 [] _ [] .lt _ _ _ _ hIdx1 hIdx2]
        simp only [evalBinOp, decide_eq_true (hPrevLt k hk)]
      simp only [List.foldlM_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hStep,
        Option.bind_eq_bind, Option.bind_some]
      exact ih (fun x hx => hks x (List.Mem.tail _ hx))
  have hAnd2 : WrelaCore.Core.Canonical.evalExpr 255 [] env []
      (.binOp .and
        (.quant .forallQ "j" (.u64Lit 0) (.call "len" [.var "xs"])
          (.binOp .le (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j"))))
        (.quant .forallQ "j" (.u64Lit 0) (.var "result")
          (.binOp .lt (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j"))))) =
      some (.bool true) := by
    rw [eval_binOp_step 254 [] env [] .and _ _ _ _ hQ1 hQ2]; rfl
  have hLtLen : WrelaCore.Core.Canonical.evalExpr 255 [] env []
      (.binOp .lt (.var "result") (.call "len" [.var "xs"])) = some (.bool true) := by
    have hLenE : WrelaCore.Core.Canonical.evalExpr 254 [] env [] (.call "len" [.var "xs"]) = some (.u64 xs.length) := by
      rw [← hValsLen]; exact eval_len_xs 252 env vals rfl
    rw [eval_binOp_step 254 [] env [] .lt (.var "result") _ (.u64 idx) (.u64 xs.length) rfl hLenE]
    simp [evalBinOp, hIdxLt]
  unfold evalProp
  rw [show CANON_EVAL_FUEL = 256 from rfl, eval_binOp_step 255 [] env [] .and _ _ _ _ hLtLen hAnd2]
  rfl

private theorem initPure_scalars_zero (words : List InstWord) (xs : List Word)
    (eTape : Nat → Word) (sTape : Nat → SeedOpst) :
    initPureStateAtFrame standardFrame words { arrays := [xs], scalars := [] } eTape sTape =
    initPureStateAtFrame standardFrame words { arrays := [xs], scalars := [0#64, 0#64, 0#64, 0#64] } eTape sTape := by
  unfold initPureStateAtFrame
  congr 1

theorem candidate_total_correct_aux :
    WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame
      canonicalBehavior candidateWords candidateCostBound := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩,
    Nat.le_trans rv64CanonSearchArgminWords_headroom (by decide), by decide, ?_, ?_⟩
  · intro p hp; simp only [List.mem_singleton] at hp; subst hp; rfl
  · intro inp argVals entropyTape seedOpstTape hArgs _ _
    rcases inp with ⟨arrs, scs⟩
    cases arrs with
    | nil => simp [pureInputToArgs] at hArgs
    | cons xs restArr =>
      cases restArr with
      | cons _ _ =>
        unfold pureInputToArgs at hArgs; dsimp only at hArgs
        split at hArgs <;> simp [pureInputToArgs] at hArgs
      | nil =>
        cases scs with
        | cons _ _ =>
          unfold pureInputToArgs at hArgs; dsimp only at hArgs
          split at hArgs <;> simp [pureInputToArgs] at hArgs
        | nil =>
          unfold pureInputToArgs at hArgs; dsimp only at hArgs
          by_cases hRange : 1 ≤ xs.length ∧ xs.length ≤ 1024
          · simp only [hRange.1, hRange.2, decide_true, Bool.and_self, ↓reduceIte, pureInputToArgs,
                       Option.map_some, Option.some.injEq] at hArgs
            subst hArgs
            -- Step 1: Reusable target-independent IR proof from `WrelaIRSpecLib`
            obtain ⟨res, heval, hst1, _, hidxLt, hAllLe, hPrevLt⟩ :=
              searchArgminIR_correct xs hRange.1 hRange.2
            -- Step 2: Reusable generic RV64IM lowering theorem from `WrelaIRToRv64`
            obtain ⟨steps, ms', _, _, _, _, hStepN, hPc, hReg, _, _, _, _, hCost⟩ :=
              compileIRToRv64Canon_simulates_unobs searchArgminIR searchArgminIR_wf
                (Nat.le_trans rv64CanonSearchArgminWords_headroom (by decide))
                (IRInput.ofPureArray xs) (by simp [IRInput.ofPureArray, MAX_ARRAY_LEN]; omega) rfl
                heval entropyTape seedOpstTape (pureInputSize [xs])
            have hInitEq :
                initPureStateAtFrame standardFrame candidateWords { arrays := [xs], scalars := [] } entropyTape seedOpstTape =
                initRv64ForIRCanon searchArgminIR (IRInput.ofPureArray xs) entropyTape seedOpstTape := by
              unfold initRv64ForIRCanon candidateWords rv64CanonSearchArgminWords IRInput.ofPureArray
              exact initPure_scalars_zero _ xs entropyTape seedOpstTape
            rw [← hInitEq] at hStepN
            refine ⟨steps, ms', hStepN, hPc, hCost, ?_⟩
            rcases hReg with ⟨hx10, hx11⟩
            rw [hst1] at hx11
            have hx11z : ms'.getReg .x11 = 0#64 := hx11
            have hIdxEq : (ms'.getReg .x10).toNat = res.reply.toNat := congrArg BitVec.toNat hx10
            refine ⟨rfl, rfl, rfl, [("xs", .seq (xs.map wordToCanonVal))], rfl, ?_⟩
            simp only [hx11z, beq_self_eq_true, ↓reduceIte, wordToCanonVal, hIdxEq]
            exact ⟨rfl, eval_argmin_ensure xs res.reply.toNat hRange.2 hidxLt
              (fun j hj => by
                rw [list_getD_eq_getElem xs 0#64 hidxLt, list_getD_eq_getElem xs 0#64 hj]
                exact hAllLe j hj)
              (fun j hj => by
                rw [list_getD_eq_getElem xs 0#64 hidxLt, list_getD_eq_getElem xs 0#64 (by omega)]
                exact hPrevLt j (by omega) hj)⟩
          · have hCond : (decide (1 ≤ xs.length) && decide (xs.length ≤ 1024)) = false := by
              by_cases h1 : 1 ≤ xs.length
              · have h2 : ¬ xs.length ≤ 1024 := fun h => hRange ⟨h1, h⟩; simp [h1, h2]
              · simp [h1]
            rw [hCond] at hArgs; simp at hArgs

theorem candidate_budget_ok_aux :
    WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy
      candidateWords candidateCostBound 1 1024 := by
  refine ⟨rfl, by decide, rfl, by decide, ⟨by decide, by decide, by decide, by decide⟩,
          by decide, by decide, by decide, by decide, by decide, trivial, ?_, ?_⟩
  · intro n _ _
    simp [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
          CanonStepBudget.toAxisBound, ceilDiv, canonicalDeploy, candidate_cost_exact]
  · intro kv hkv; cases hkv

theorem spec_non_vacuous_aux :
    WrelaCore.Core.Canonical.NonVacuous canonicalBehavior := by
  refine ⟨⟨[], rfl⟩,
          ⟨[], ("search_argmin", [.seq [.u64 42]]), [], .u64 0, [],
            ⟨[], rfl, ReachableFrom.refl []⟩,
            ⟨rfl, [("xs", .seq [.u64 42])], rfl, rfl⟩,
            ⟨rfl, [("xs", .seq [.u64 42])], rfl, rfl⟩,
            ⟨rfl, rfl, rfl, [("xs", .seq [.u64 42])], rfl, rfl,
              eval_argmin_ensure [42#64] 0 (by decide) (by decide)
                (fun j hj => by
                  have h0 : j = 0 := by simp at hj; omega
                  subst h0; exact Nat.le_refl _)
                (fun j hj => by omega)⟩⟩,
          ?_⟩
  rintro ⟨_, _, _, hdom, hna⟩
  rcases hdom with ⟨hnm, pEnv, hp, _⟩
  exact False.elim (hna ⟨hnm, pEnv, hp, rfl⟩)

end IRSearchArgminProof

theorem candidate_total_correct :
  WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound :=
  candidate_total_correct_aux

theorem candidate_budget_ok :
  WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 1 1024 :=
  candidate_budget_ok_aux

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior :=
  spec_non_vacuous_aux
