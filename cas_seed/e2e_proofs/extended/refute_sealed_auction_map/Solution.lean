/-
  refute_sealed_auction_map/Solution.lean:
  Exact 6-kernel v3 behavioral CAS refutation proof (`WrelaCore.Constitution.ExtendedSpec.SpecImpossibleExt`)
  for `cas_seed/e2e_proofs/extended/v3/impossible_sealed_auction_map.wrela`, matching the EXACT
  `emit_ext_refute_challenge_lean` output from `crates/wrela-spec`.

  Mathematical obstruction proved formally (under Audit-J1 C4 canonical 4-slot `Map` typing):
  In `V3Semantics.lean`, `ExtVal.hasTypeBool` for `.map .u64 .u64` enforces canonical 4-slot keys
  `[0#64, 1#64, 2#64, 3#64]`, so `initSt = [map [(0,0),(1,0),(2,0),(3,0)], false, 0]` satisfies
  `extMachineDomain` (both `(!closed) -> (winner == 0)` and `closed -> (winner >= 4)`).
  On `cmd = 1` (`close()`), `!closed` holds (`evalExtPredFalse` fails), so `ExecExtStmtsAux`
  MUST execute the accepting path: `argmax(bids)` returns `0#64`, setting `closed = true` and
  `winner = 0#64`, which violates the post-state invariant `closed -> (winner >= 4)`.
  Hence NO `ExtMachineOut` satisfies `denoteExtMachineValid ∧ extMachineDomain out.postState`,
  proving `SpecImpossibleExt`!

  (Note: after Audit-J1 C4 fixed empty-map typing in `V3Semantics.lean`, unmodified
  `specs/v3/sealed_auction.wrela` became satisfiable; this companion spec preserves the
  sealed-auction map refutation slot by contradicting the 4-slot canonical map key domain.)

  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`, ZERO floats.
-/
import WrelaCore.Constitution.ExtendedSpec

namespace RefuteSealedAuctionMapProof

open WrelaCore.Constitution.ExtendedSpec

private abbrev targetMachine : ExtMachineSpec :=
  { name := "ImpossibleSealedAuctionMap"
    params := []
    structs := []
    enums := []
    defs := []
    vocabs := []
    states :=
      [ { name := "bids", durability := ExtDurability.durable,
          ty := ExtType.graded false ExtSecrecy.sec (ExtType.map ExtType.u64 ExtType.u64), init := none }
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
          (ExtExpr.binOp ExtBinOp.eq (ExtExpr.var "winner") (ExtExpr.u64Lit 0#64))
      , ExtExpr.binOp ExtBinOp.implies
          (ExtExpr.var "closed")
          (ExtExpr.binOp ExtBinOp.ge (ExtExpr.var "winner") (ExtExpr.u64Lit 4#64)) ]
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

private def zeroBidsMap : ExtVal :=
  ExtVal.map [(0#64, ExtVal.u64 0#64), (1#64, ExtVal.u64 0#64), (2#64, ExtVal.u64 0#64), (3#64, ExtVal.u64 0#64)]

private def initSt : List ExtVal :=
  [zeroBidsMap, ExtVal.bool false, ExtVal.u64 0#64]

private theorem refute_aux : SpecImpossibleExt (ExtSpec.machine targetMachine) := by
  apply Or.inl
  refine ⟨initSt, 1#64, [], ?_, ?_, ?_⟩
  · -- 1. extMachineDomain targetMachine initSt
    constructor
    · intro _ h; nomatch h
    constructor
    · refine ⟨rfl, fun i hi _ => ?_⟩
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
      rcases hi3 with rfl | rfl | rfl <;> rfl
    · intro inv hinv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hinv
      rcases hinv with rfl | rfl
      · change evalExtExpr 256 (extMachineStateEnv targetMachine initSt) _ = ExtVal.bool true
        simp [evalExtExpr, extMachineStateEnv, initSt, zeroBidsMap, ExtEnv.lookup, lookupStr, extValEqAux]
      · change evalExtExpr 256 (extMachineStateEnv targetMachine initSt) _ = ExtVal.bool true
        simp [evalExtExpr, extMachineStateEnv, initSt, zeroBidsMap, ExtEnv.lookup, lookupStr, extValOrd]
  · -- 2. extCmdArgsValid targetMachine 1#64 []
    unfold extCmdArgsValid lookupExtHandler
    refine ⟨rfl, fun i hi _ => by simp at hi⟩
  · -- 3. No valid post-state exists for close() on initSt (winner = argmax = 0 violates winner >= 4)
    intro out ⟨hval, hpostDom⟩
    unfold denoteExtMachineValid lookupExtHandler at hval
    simp only [BitVec.toNat_ofNat, List.find?_cons, List.nil_append,
               List.zipWith_cons_cons, List.zipWith_nil_right, evalExtParams, List.foldl_nil,
               List.append_nil] at hval
    obtain ⟨_, res, hexec, hres⟩ := hval
    let env0 : ExtEnv :=
      { locals := []
        vars := [("bids", zeroBidsMap), ("closed", ExtVal.bool false), ("winner", ExtVal.u64 0#64)]
        oldVars := [("bids", zeroBidsMap), ("closed", ExtVal.bool false), ("winner", ExtVal.u64 0#64)]
        defs := [], structs := [], enums := [] }
    let env1 : ExtEnv :=
      { env0 with vars := [("bids", zeroBidsMap), ("closed", ExtVal.bool true), ("winner", ExtVal.u64 0#64)] }
    have hstep1 :
        (evalExtPred env0 (ExtExpr.unOp ExtUnOp.not (ExtExpr.var "closed")) ∧
          ExecExtStmtsAux 127 env0 [] [] false
            [ ExtStmt.declassify (ExtExpr.call "argmax" [ExtExpr.var "bids"]) none none
            , ExtStmt.nextAssign (ExtLValue.var "closed") (ExtExpr.boolLit true)
            , ExtStmt.nextAssign (ExtLValue.var "winner") (ExtExpr.call "argmax" [ExtExpr.var "bids"])
            , ExtStmt.replyOk (ExtExpr.var "winner") ] res) ∨
        (evalExtPredFalse env0 (ExtExpr.unOp ExtUnOp.not (ExtExpr.var "closed")) ∧ res = .reject [] true) :=
      hexec
    rcases hstep1 with ⟨_, hnext1⟩ | ⟨hfalse, _⟩
    · -- Step 2: declassify argmax(bids) = 0#64
      have harg0 : evalExtExpr EXT_EVAL_FUEL env0 (ExtExpr.call "argmax" [ExtExpr.var "bids"]) = ExtVal.u64 0#64 := rfl
      have hnext2 : ExecExtStmtsAux 126 env0 [] [ExtVal.u64 0#64] false
          [ ExtStmt.nextAssign (ExtLValue.var "closed") (ExtExpr.boolLit true)
          , ExtStmt.nextAssign (ExtLValue.var "winner") (ExtExpr.call "argmax" [ExtExpr.var "bids"])
          , ExtStmt.replyOk (ExtExpr.var "winner") ] res := by
        have h := hnext1.2
        rw [harg0] at h
        exact h
      -- Step 3: next closed = true -> env1
      have hupd1 : applyExtLValueUpdate env0 (ExtLValue.var "closed")
          (evalExtExpr EXT_EVAL_FUEL env0 (ExtExpr.boolLit true)) = some env1.vars := rfl
      have hnext3 : ExecExtStmtsAux 125 env1 [] [ExtVal.u64 0#64] false
          [ ExtStmt.nextAssign (ExtLValue.var "winner") (ExtExpr.call "argmax" [ExtExpr.var "bids"])
          , ExtStmt.replyOk (ExtExpr.var "winner") ] res := by
        have h := hnext2.2
        rw [hupd1] at h
        exact h
      -- Step 4: next winner = argmax(bids) = 0#64 -> env1
      have hupd2 : applyExtLValueUpdate env1 (ExtLValue.var "winner")
          (evalExtExpr EXT_EVAL_FUEL env1 (ExtExpr.call "argmax" [ExtExpr.var "bids"])) = some env1.vars := rfl
      have hnext4 : ExecExtStmtsAux 124 env1 [] [ExtVal.u64 0#64] false
          [ ExtStmt.replyOk (ExtExpr.var "winner") ] res := by
        have h := hnext3.2
        rw [hupd2] at h
        exact h
      -- Step 5: replyOk(winner) -> res = .ok env1 (0#64) [] [0#64] false
      have hresEq : res = ExtStmtResult.ok env1 (ExtVal.u64 0#64) [] [ExtVal.u64 0#64] false := hnext4.2
      subst hresEq
      dsimp only at hres
      have hext : extractExtStateVals targetMachine.structs targetMachine.enums targetMachine.states env1.vars =
          some [zeroBidsMap, ExtVal.bool true, ExtVal.u64 0#64] := rfl
      have hpostEq : out.postState = [zeroBidsMap, ExtVal.bool true, ExtVal.u64 0#64] := by
        have h := hres.2.2.2.1
        rw [hext, Option.some.injEq] at h
        exact h.symm
      -- Post-state violates invariant 2: closed -> (winner >= 4) evaluates to false!
      have hinv2 := hpostDom.2.2 _ (List.Mem.tail _ (List.Mem.head _))
      rw [hpostEq] at hinv2
      change evalExtExpr 256 (extMachineStateEnv targetMachine [zeroBidsMap, ExtVal.bool true, ExtVal.u64 0#64]) _ =
        ExtVal.bool true at hinv2
      have hbad : evalExtExpr 256 (extMachineStateEnv targetMachine [zeroBidsMap, ExtVal.bool true, ExtVal.u64 0#64])
          (ExtExpr.binOp ExtBinOp.implies (ExtExpr.var "closed")
            (ExtExpr.binOp ExtBinOp.ge (ExtExpr.var "winner") (ExtExpr.u64Lit 4#64))) = ExtVal.bool false := by
        simp [evalExtExpr, extMachineStateEnv, zeroBidsMap, ExtEnv.lookup, lookupStr, extValOrd]
      rw [hbad] at hinv2
      cases hinv2
    · -- Reject branch impossible because !false evaluates to true, not false!
      change evalExtExpr 256 env0 (ExtExpr.unOp ExtUnOp.not (ExtExpr.var "closed")) = ExtVal.bool false at hfalse
      have ht : evalExtExpr 256 env0 (ExtExpr.unOp ExtUnOp.not (ExtExpr.var "closed")) = ExtVal.bool true := rfl
      rw [ht] at hfalse
      cases hfalse

end RefuteSealedAuctionMapProof

theorem spec_impossible :
WrelaCore.Constitution.ExtendedSpec.SpecImpossibleExt (WrelaCore.Constitution.ExtendedSpec.ExtSpec.machine { name := "ImpossibleSealedAuctionMap", params := [], structs := [], enums := [], defs := [], vocabs := [], states := [{ name := "bids", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := (WrelaCore.Constitution.ExtendedSpec.ExtType.graded false WrelaCore.Constitution.ExtendedSpec.ExtSecrecy.sec (WrelaCore.Constitution.ExtendedSpec.ExtType.map WrelaCore.Constitution.ExtendedSpec.ExtType.u64 WrelaCore.Constitution.ExtendedSpec.ExtType.u64)), init := none }, { name := "closed", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit false)) }, { name := "winner", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }], effects := [], externPorts := [], entropies := [], invariants := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "closed")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "winner") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "closed") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "winner") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 4#64)))], recovers := [{ steps := 1, viaHandler := none }], hypers := [{ run1 := "run1", run2 := "run2", body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "public_inputs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "public_inputs")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "declassified") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "declassified"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "public_outputs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "public_outputs")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "branch_trace") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "branch_trace"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "mem_trace") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "mem_trace"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "cost") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "cost")))) }], handlers := [{ name := "bid", cmdId := 0, params := [⟨"user", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"amount", (WrelaCore.Constitution.ExtendedSpec.ExtType.graded false WrelaCore.Constitution.ExtendedSpec.ExtSecrecy.sec WrelaCore.Constitution.ExtendedSpec.ExtType.u64)⟩], okTy := WrelaCore.Constitution.ExtendedSpec.ExtType.unit, stmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "closed"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.index (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "bids") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "user")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "amount")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk WrelaCore.Constitution.ExtendedSpec.ExtExpr.unitLit)] }, { name := "close", cmdId := 1, params := [], okTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, stmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "closed"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.declassify (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "argmax" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "bids")]) none none), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "closed") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit true)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "winner") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "argmax" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "bids")])), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "winner"))] }] }) :=
  RefuteSealedAuctionMapProof.refute_aux
