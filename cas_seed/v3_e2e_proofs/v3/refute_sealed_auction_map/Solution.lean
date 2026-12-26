/-
  refute_sealed_auction_map/Solution.lean:
  Exact 6-kernel v3 behavioral CAS refutation proof (`Wrela.Constitution.V3Semantics.SpecImpossibleV3`)
  for `cas_seed/v3_e2e_proofs/v3/impossible_sealed_auction_map.wrela`, matching the EXACT
  `emit_v3_refute_challenge_lean` output from `crates/wrela-spec`.

  Mathematical obstruction proved formally (under Audit-J1 C4 canonical 4-slot `Map` typing):
  In `V3Semantics.lean`, `V3Val.hasTypeBool` for `.map .u64 .u64` enforces canonical 4-slot keys
  `[0#64, 1#64, 2#64, 3#64]`, so `initSt = [map [(0,0),(1,0),(2,0),(3,0)], false, 0]` satisfies
  `v3MachineDomain` (both `(!closed) -> (winner == 0)` and `closed -> (winner >= 4)`).
  On `cmd = 1` (`close()`), `!closed` holds (`evalV3PredFalse` fails), so `ExecV3StmtsAux`
  MUST execute the accepting path: `argmax(bids)` returns `0#64`, setting `closed = true` and
  `winner = 0#64`, which violates the post-state invariant `closed -> (winner >= 4)`.
  Hence NO `V3MachineOut` satisfies `denoteV3MachineValid ∧ v3MachineDomain out.postState`,
  proving `SpecImpossibleV3`!

  (Note: after Audit-J1 C4 fixed empty-map typing in `V3Semantics.lean`, unmodified
  `specs/v3/sealed_auction.wrela` became satisfiable; this companion spec preserves the
  sealed-auction map refutation slot by contradicting the 4-slot canonical map key domain.)

  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`, ZERO floats.
-/
import Wrela.Constitution.V3Semantics

namespace RefuteSealedAuctionMapProof

open Wrela.Constitution.V3Semantics

private abbrev targetMachine : V3MachineSpec :=
  { name := "ImpossibleSealedAuctionMap"
    params := []
    structs := []
    enums := []
    defs := []
    vocabs := []
    states :=
      [ { name := "bids", durability := V3Durability.durable,
          ty := V3Type.graded false V3Secrecy.sec (V3Type.map V3Type.u64 V3Type.u64), init := none }
      , { name := "closed", durability := V3Durability.durable,
          ty := V3Type.bool, init := some (V3Expr.boolLit false) }
      , { name := "winner", durability := V3Durability.durable,
          ty := V3Type.u64, init := some (V3Expr.u64Lit 0#64) } ]
    effects := []
    externPorts := []
    entropies := []
    invariants :=
      [ V3Expr.binOp V3BinOp.implies
          (V3Expr.unOp V3UnOp.not (V3Expr.var "closed"))
          (V3Expr.binOp V3BinOp.eq (V3Expr.var "winner") (V3Expr.u64Lit 0#64))
      , V3Expr.binOp V3BinOp.implies
          (V3Expr.var "closed")
          (V3Expr.binOp V3BinOp.ge (V3Expr.var "winner") (V3Expr.u64Lit 4#64)) ]
    recovers := [{ steps := 1, viaHandler := none }]
    hypers :=
      [ { run1 := "run1"
          run2 := "run2"
          body :=
            V3Expr.binOp V3BinOp.implies
              (V3Expr.binOp V3BinOp.and
                (V3Expr.binOp V3BinOp.eq (V3Expr.hyperField "run1" "public_inputs") (V3Expr.hyperField "run2" "public_inputs"))
                (V3Expr.binOp V3BinOp.eq (V3Expr.hyperField "run1" "declassified") (V3Expr.hyperField "run2" "declassified")))
              (V3Expr.binOp V3BinOp.and
                (V3Expr.binOp V3BinOp.and
                  (V3Expr.binOp V3BinOp.and
                    (V3Expr.binOp V3BinOp.eq (V3Expr.hyperField "run1" "public_outputs") (V3Expr.hyperField "run2" "public_outputs"))
                    (V3Expr.binOp V3BinOp.eq (V3Expr.hyperField "run1" "branch_trace") (V3Expr.hyperField "run2" "branch_trace")))
                  (V3Expr.binOp V3BinOp.eq (V3Expr.hyperField "run1" "mem_trace") (V3Expr.hyperField "run2" "mem_trace")))
                (V3Expr.binOp V3BinOp.eq (V3Expr.hyperField "run1" "cost") (V3Expr.hyperField "run2" "cost"))) } ]
    handlers :=
      [ { name := "bid"
          cmdId := 0
          params :=
            [ ⟨"user", V3Type.u64⟩
            , ⟨"amount", V3Type.graded false V3Secrecy.sec V3Type.u64⟩ ]
          okTy := V3Type.unit
          stmts :=
            [ V3Stmt.req (V3Expr.unOp V3UnOp.not (V3Expr.var "closed"))
            , V3Stmt.nextAssign (V3LValue.index (V3LValue.var "bids") (V3Expr.var "user")) (V3Expr.var "amount")
            , V3Stmt.replyOk V3Expr.unitLit ] }
      , { name := "close"
          cmdId := 1
          params := []
          okTy := V3Type.u64
          stmts :=
            [ V3Stmt.req (V3Expr.unOp V3UnOp.not (V3Expr.var "closed"))
            , V3Stmt.declassify (V3Expr.call "argmax" [V3Expr.var "bids"]) none none
            , V3Stmt.nextAssign (V3LValue.var "closed") (V3Expr.boolLit true)
            , V3Stmt.nextAssign (V3LValue.var "winner") (V3Expr.call "argmax" [V3Expr.var "bids"])
            , V3Stmt.replyOk (V3Expr.var "winner") ] } ] }

private def zeroBidsMap : V3Val :=
  V3Val.map [(0#64, V3Val.u64 0#64), (1#64, V3Val.u64 0#64), (2#64, V3Val.u64 0#64), (3#64, V3Val.u64 0#64)]

private def initSt : List V3Val :=
  [zeroBidsMap, V3Val.bool false, V3Val.u64 0#64]

private theorem refute_aux : SpecImpossibleV3 (V3Spec.machine targetMachine) := by
  apply Or.inl
  refine ⟨initSt, 1#64, [], ?_, ?_, ?_⟩
  · -- 1. v3MachineDomain targetMachine initSt
    constructor
    · intro _ h; nomatch h
    constructor
    · refine ⟨rfl, fun i hi _ => ?_⟩
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
      rcases hi3 with rfl | rfl | rfl <;> rfl
    · intro inv hinv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hinv
      rcases hinv with rfl | rfl
      · change evalV3Expr 256 (v3MachineStateEnv targetMachine initSt) _ = V3Val.bool true
        simp [evalV3Expr, v3MachineStateEnv, initSt, zeroBidsMap, V3Env.lookup, lookupStr, v3ValEqAux]
      · change evalV3Expr 256 (v3MachineStateEnv targetMachine initSt) _ = V3Val.bool true
        simp [evalV3Expr, v3MachineStateEnv, initSt, zeroBidsMap, V3Env.lookup, lookupStr, v3ValOrd]
  · -- 2. v3CmdArgsValid targetMachine 1#64 []
    unfold v3CmdArgsValid lookupV3Handler
    refine ⟨rfl, fun i hi _ => by simp at hi⟩
  · -- 3. No valid post-state exists for close() on initSt (winner = argmax = 0 violates winner >= 4)
    intro out ⟨hval, hpostDom⟩
    unfold denoteV3MachineValid lookupV3Handler at hval
    simp only [BitVec.toNat_ofNat, List.find?_cons, List.nil_append,
               List.zipWith_cons_cons, List.zipWith_nil_right, evalV3Params, List.foldl_nil,
               List.append_nil] at hval
    obtain ⟨res, hexec, hres⟩ := hval
    let env0 : V3Env :=
      { locals := []
        vars := [("bids", zeroBidsMap), ("closed", V3Val.bool false), ("winner", V3Val.u64 0#64)]
        oldVars := [("bids", zeroBidsMap), ("closed", V3Val.bool false), ("winner", V3Val.u64 0#64)]
        defs := [], structs := [], enums := [] }
    let env1 : V3Env :=
      { env0 with vars := [("bids", zeroBidsMap), ("closed", V3Val.bool true), ("winner", V3Val.u64 0#64)] }
    have hstep1 :
        (evalV3Pred env0 (V3Expr.unOp V3UnOp.not (V3Expr.var "closed")) ∧
          ExecV3StmtsAux 127 env0 [] [] false
            [ V3Stmt.declassify (V3Expr.call "argmax" [V3Expr.var "bids"]) none none
            , V3Stmt.nextAssign (V3LValue.var "closed") (V3Expr.boolLit true)
            , V3Stmt.nextAssign (V3LValue.var "winner") (V3Expr.call "argmax" [V3Expr.var "bids"])
            , V3Stmt.replyOk (V3Expr.var "winner") ] res) ∨
        (evalV3PredFalse env0 (V3Expr.unOp V3UnOp.not (V3Expr.var "closed")) ∧ res = .reject [] true) :=
      hexec
    rcases hstep1 with ⟨_, hnext1⟩ | ⟨hfalse, _⟩
    · -- Step 2: declassify argmax(bids) = 0#64
      have harg0 : evalV3Expr V3_EVAL_FUEL env0 (V3Expr.call "argmax" [V3Expr.var "bids"]) = V3Val.u64 0#64 := rfl
      have hnext2 : ExecV3StmtsAux 126 env0 [] [V3Val.u64 0#64] false
          [ V3Stmt.nextAssign (V3LValue.var "closed") (V3Expr.boolLit true)
          , V3Stmt.nextAssign (V3LValue.var "winner") (V3Expr.call "argmax" [V3Expr.var "bids"])
          , V3Stmt.replyOk (V3Expr.var "winner") ] res := by
        have h := hnext1.2
        rw [harg0] at h
        exact h
      -- Step 3: next closed = true -> env1
      have hupd1 : applyV3LValueUpdate env0 (V3LValue.var "closed")
          (evalV3Expr V3_EVAL_FUEL env0 (V3Expr.boolLit true)) = some env1.vars := rfl
      have hnext3 : ExecV3StmtsAux 125 env1 [] [V3Val.u64 0#64] false
          [ V3Stmt.nextAssign (V3LValue.var "winner") (V3Expr.call "argmax" [V3Expr.var "bids"])
          , V3Stmt.replyOk (V3Expr.var "winner") ] res := by
        have h := hnext2.2
        rw [hupd1] at h
        exact h
      -- Step 4: next winner = argmax(bids) = 0#64 -> env1
      have hupd2 : applyV3LValueUpdate env1 (V3LValue.var "winner")
          (evalV3Expr V3_EVAL_FUEL env1 (V3Expr.call "argmax" [V3Expr.var "bids"])) = some env1.vars := rfl
      have hnext4 : ExecV3StmtsAux 124 env1 [] [V3Val.u64 0#64] false
          [ V3Stmt.replyOk (V3Expr.var "winner") ] res := by
        have h := hnext3.2
        rw [hupd2] at h
        exact h
      -- Step 5: replyOk(winner) -> res = .ok env1 (0#64) [] [0#64] false
      have hresEq : res = V3StmtResult.ok env1 (V3Val.u64 0#64) [] [V3Val.u64 0#64] false := hnext4.2
      subst hresEq
      dsimp only at hres
      have hext : extractV3StateVals targetMachine.structs targetMachine.enums targetMachine.states env1.vars =
          some [zeroBidsMap, V3Val.bool true, V3Val.u64 0#64] := rfl
      have hpostEq : out.postState = [zeroBidsMap, V3Val.bool true, V3Val.u64 0#64] := by
        have h := hres.2.2.2.1
        rw [hext, Option.some.injEq] at h
        exact h.symm
      -- Post-state violates invariant 2: closed -> (winner >= 4) evaluates to false!
      have hinv2 := hpostDom.2.2 _ (List.Mem.tail _ (List.Mem.head _))
      rw [hpostEq] at hinv2
      change evalV3Expr 256 (v3MachineStateEnv targetMachine [zeroBidsMap, V3Val.bool true, V3Val.u64 0#64]) _ =
        V3Val.bool true at hinv2
      have hbad : evalV3Expr 256 (v3MachineStateEnv targetMachine [zeroBidsMap, V3Val.bool true, V3Val.u64 0#64])
          (V3Expr.binOp V3BinOp.implies (V3Expr.var "closed")
            (V3Expr.binOp V3BinOp.ge (V3Expr.var "winner") (V3Expr.u64Lit 4#64))) = V3Val.bool false := by
        simp [evalV3Expr, v3MachineStateEnv, zeroBidsMap, V3Env.lookup, lookupStr, v3ValOrd]
      rw [hbad] at hinv2
      cases hinv2
    · -- Reject branch impossible because !false evaluates to true, not false!
      change evalV3Expr 256 env0 (V3Expr.unOp V3UnOp.not (V3Expr.var "closed")) = V3Val.bool false at hfalse
      have ht : evalV3Expr 256 env0 (V3Expr.unOp V3UnOp.not (V3Expr.var "closed")) = V3Val.bool true := rfl
      rw [ht] at hfalse
      cases hfalse

end RefuteSealedAuctionMapProof

theorem spec_impossible :
Wrela.Constitution.V3Semantics.SpecImpossibleV3 (Wrela.Constitution.V3Semantics.V3Spec.machine { name := "ImpossibleSealedAuctionMap", params := [], structs := [], enums := [], defs := [], vocabs := [], states := [{ name := "bids", durability := Wrela.Constitution.V3Semantics.V3Durability.durable, ty := (Wrela.Constitution.V3Semantics.V3Type.graded false Wrela.Constitution.V3Semantics.V3Secrecy.sec (Wrela.Constitution.V3Semantics.V3Type.map Wrela.Constitution.V3Semantics.V3Type.u64 Wrela.Constitution.V3Semantics.V3Type.u64)), init := none }, { name := "closed", durability := Wrela.Constitution.V3Semantics.V3Durability.durable, ty := Wrela.Constitution.V3Semantics.V3Type.bool, init := (some (Wrela.Constitution.V3Semantics.V3Expr.boolLit false)) }, { name := "winner", durability := Wrela.Constitution.V3Semantics.V3Durability.durable, ty := Wrela.Constitution.V3Semantics.V3Type.u64, init := (some (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)) }], effects := [], externPorts := [], entropies := [], invariants := [(Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.implies (Wrela.Constitution.V3Semantics.V3Expr.unOp Wrela.Constitution.V3Semantics.V3UnOp.not (Wrela.Constitution.V3Semantics.V3Expr.var "closed")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.var "winner") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64))), (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.implies (Wrela.Constitution.V3Semantics.V3Expr.var "closed") (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.ge (Wrela.Constitution.V3Semantics.V3Expr.var "winner") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 4#64)))], recovers := [{ steps := 1, viaHandler := none }], hypers := [{ run1 := "run1", run2 := "run2", body := (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.implies (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "public_inputs") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "public_inputs")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "declassified") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "declassified"))) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "public_outputs") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "public_outputs")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "branch_trace") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "branch_trace"))) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "mem_trace") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "mem_trace"))) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "cost") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "cost")))) }], handlers := [{ name := "bid", cmdId := 0, params := [⟨"user", Wrela.Constitution.V3Semantics.V3Type.u64⟩, ⟨"amount", (Wrela.Constitution.V3Semantics.V3Type.graded false Wrela.Constitution.V3Semantics.V3Secrecy.sec Wrela.Constitution.V3Semantics.V3Type.u64)⟩], okTy := Wrela.Constitution.V3Semantics.V3Type.unit, stmts := [(Wrela.Constitution.V3Semantics.V3Stmt.req (Wrela.Constitution.V3Semantics.V3Expr.unOp Wrela.Constitution.V3Semantics.V3UnOp.not (Wrela.Constitution.V3Semantics.V3Expr.var "closed"))), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.index (Wrela.Constitution.V3Semantics.V3LValue.var "bids") (Wrela.Constitution.V3Semantics.V3Expr.var "user")) (Wrela.Constitution.V3Semantics.V3Expr.var "amount")), (Wrela.Constitution.V3Semantics.V3Stmt.replyOk Wrela.Constitution.V3Semantics.V3Expr.unitLit)] }, { name := "close", cmdId := 1, params := [], okTy := Wrela.Constitution.V3Semantics.V3Type.u64, stmts := [(Wrela.Constitution.V3Semantics.V3Stmt.req (Wrela.Constitution.V3Semantics.V3Expr.unOp Wrela.Constitution.V3Semantics.V3UnOp.not (Wrela.Constitution.V3Semantics.V3Expr.var "closed"))), (Wrela.Constitution.V3Semantics.V3Stmt.declassify (Wrela.Constitution.V3Semantics.V3Expr.call "argmax" [(Wrela.Constitution.V3Semantics.V3Expr.var "bids")]) none none), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "closed") (Wrela.Constitution.V3Semantics.V3Expr.boolLit true)), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "winner") (Wrela.Constitution.V3Semantics.V3Expr.call "argmax" [(Wrela.Constitution.V3Semantics.V3Expr.var "bids")])), (Wrela.Constitution.V3Semantics.V3Stmt.replyOk (Wrela.Constitution.V3Semantics.V3Expr.var "winner"))] }] }) :=
  RefuteSealedAuctionMapProof.refute_aux
