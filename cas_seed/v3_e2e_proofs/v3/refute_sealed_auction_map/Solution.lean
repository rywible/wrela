/-
  refute_sealed_auction_map/Solution.lean:
  Exact 6-kernel v3 behavioral CAS refutation proof (`Wrela.Constitution.V3Semantics.SpecImpossibleV3`)
  for unmodified `specs/v3/sealed_auction.wrela`, matching the EXACT
  `emit_v3_refute_challenge_lean` output from `crates/wrela-spec`.

  Mathematical obstruction proved formally:
  In `V3Semantics.lean`, `V3Val.hasTypeBool` for `.map keyTy valTy` checks `entries.all ...`,
  so the empty map `bids = .map []` satisfies `v3MachineDomain` alongside `closed = false` and
  `winner = 0`. On `cmd = 1` (`close()`), the precondition `!closed` holds (`True`), so the
  handler enters `.declassify (call "argmax" [var "bids"])`, where `v3ArgExtremum true [] = .err`.
  Because `ExecV3StmtsAux` requires `v ≠ .err`, NO `V3MachineOut` satisfies `denoteV3MachineValid`,
  making unmodified `specs/v3/sealed_auction.wrela` formally `SpecImpossibleV3`!

  See `cas_seed/v3_e2e_proofs/v3/sealed_auction_array.wrela` for the repaired fixed-size
  `Array<U64>[4] secret` formulation verified end-to-end with a constant-time RV64IM binary.

  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`, ZERO floats.
-/
import Wrela.Constitution.V3Semantics

namespace RefuteSealedAuctionMapProof

open Wrela.Constitution.V3Semantics

private abbrev targetMachine : V3MachineSpec :=
  { name := "SealedAuction"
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
          (V3Expr.binOp V3BinOp.eq (V3Expr.var "winner") (V3Expr.u64Lit 0#64)) ]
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

private theorem refute_aux : SpecImpossibleV3 (V3Spec.machine targetMachine) := by
  apply Or.inl
  refine ⟨[V3Val.map [], V3Val.bool false, V3Val.u64 0#64], 1#64, [], ?_, ?_, ?_⟩
  · -- 1. v3MachineDomain targetMachine [.map [], .bool false, .u64 0#64]
    constructor
    · intro _ h; nomatch h
    constructor
    · refine ⟨rfl, fun i hi _ => ?_⟩
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
      rcases hi3 with rfl | rfl | rfl <;> rfl
    · intro inv hinv
      simp only [List.mem_singleton] at hinv
      subst hinv
      unfold evalV3Pred V3_EVAL_FUEL evalV3PredAux
      simp [v3ExprHasTypedQuant, evalV3Expr, v3MachineStateEnv, lookupStr, v3ValEqAux]
  · -- 2. v3CmdArgsValid targetMachine 1#64 []
    unfold v3CmdArgsValid lookupV3Handler
    refine ⟨rfl, fun i hi _ => by simp at hi⟩
  · -- 3. No valid transition exists for close() on bids = .map []
    intro out ⟨hval, _⟩
    unfold denoteV3MachineValid lookupV3Handler at hval
    simp only [BitVec.toNat_ofNat, List.find?_cons, List.nil_append,
               List.zipWith_cons_cons, List.zipWith_nil_right, evalV3Params, List.foldl_nil,
               List.append_nil] at hval
    obtain ⟨res, hexec, _⟩ := hval
    let env0 : V3Env :=
      { vars := [("bids", V3Val.map []), ("closed", V3Val.bool false), ("winner", V3Val.u64 0#64)]
        oldVars := [("bids", V3Val.map []), ("closed", V3Val.bool false), ("winner", V3Val.u64 0#64)]
        defs := [], structs := [], enums := [] }
    have hnotClosed : evalV3Pred env0 (V3Expr.unOp V3UnOp.not (V3Expr.var "closed")) := by
      unfold evalV3Pred V3_EVAL_FUEL evalV3PredAux
      simp [env0, v3ExprHasTypedQuant, evalV3Expr, lookupStr]
    have hstep1 :
        (evalV3Pred env0 (V3Expr.unOp V3UnOp.not (V3Expr.var "closed")) ∧
          ExecV3StmtsAux 63 env0 [] [] false
            [ V3Stmt.declassify (V3Expr.call "argmax" [V3Expr.var "bids"]) none none
            , V3Stmt.nextAssign (V3LValue.var "closed") (V3Expr.boolLit true)
            , V3Stmt.nextAssign (V3LValue.var "winner") (V3Expr.call "argmax" [V3Expr.var "bids"])
            , V3Stmt.replyOk (V3Expr.var "winner") ] res) ∨
        (¬ evalV3Pred env0 (V3Expr.unOp V3UnOp.not (V3Expr.var "closed")) ∧ res = .reject []) :=
      hexec
    rcases hstep1 with ⟨_, hnext⟩ | ⟨hneg, _⟩
    · have hstep2 :
          evalV3Expr V3_EVAL_FUEL env0 (V3Expr.call "argmax" [V3Expr.var "bids"]) ≠ V3Val.err ∧
          ExecV3StmtsAux 62 env0 [] [evalV3Expr V3_EVAL_FUEL env0 (V3Expr.call "argmax" [V3Expr.var "bids"])] false
            [ V3Stmt.nextAssign (V3LValue.var "closed") (V3Expr.boolLit true)
            , V3Stmt.nextAssign (V3LValue.var "winner") (V3Expr.call "argmax" [V3Expr.var "bids"])
            , V3Stmt.replyOk (V3Expr.var "winner") ] res :=
        hnext
      have herr : evalV3Expr V3_EVAL_FUEL env0 (V3Expr.call "argmax" [V3Expr.var "bids"]) = V3Val.err := rfl
      exact hstep2.1 herr
    · exact hneg hnotClosed

end RefuteSealedAuctionMapProof

theorem spec_impossible :
Wrela.Constitution.V3Semantics.SpecImpossibleV3 (Wrela.Constitution.V3Semantics.V3Spec.machine { name := "SealedAuction", params := [], structs := [], enums := [], defs := [], vocabs := [], states := [{ name := "bids", durability := Wrela.Constitution.V3Semantics.V3Durability.durable, ty := (Wrela.Constitution.V3Semantics.V3Type.graded false Wrela.Constitution.V3Semantics.V3Secrecy.sec (Wrela.Constitution.V3Semantics.V3Type.map Wrela.Constitution.V3Semantics.V3Type.u64 Wrela.Constitution.V3Semantics.V3Type.u64)), init := none }, { name := "closed", durability := Wrela.Constitution.V3Semantics.V3Durability.durable, ty := Wrela.Constitution.V3Semantics.V3Type.bool, init := (some (Wrela.Constitution.V3Semantics.V3Expr.boolLit false)) }, { name := "winner", durability := Wrela.Constitution.V3Semantics.V3Durability.durable, ty := Wrela.Constitution.V3Semantics.V3Type.u64, init := (some (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)) }], effects := [], externPorts := [], entropies := [], invariants := [(Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.implies (Wrela.Constitution.V3Semantics.V3Expr.unOp Wrela.Constitution.V3Semantics.V3UnOp.not (Wrela.Constitution.V3Semantics.V3Expr.var "closed")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.var "winner") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)))], recovers := [{ steps := 1, viaHandler := none }], hypers := [{ run1 := "run1", run2 := "run2", body := (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.implies (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "public_inputs") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "public_inputs")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "declassified") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "declassified"))) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "public_outputs") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "public_outputs")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "branch_trace") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "branch_trace"))) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "mem_trace") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "mem_trace"))) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "cost") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "cost")))) }], handlers := [{ name := "bid", cmdId := 0, params := [⟨"user", Wrela.Constitution.V3Semantics.V3Type.u64⟩, ⟨"amount", (Wrela.Constitution.V3Semantics.V3Type.graded false Wrela.Constitution.V3Semantics.V3Secrecy.sec Wrela.Constitution.V3Semantics.V3Type.u64)⟩], okTy := Wrela.Constitution.V3Semantics.V3Type.unit, stmts := [(Wrela.Constitution.V3Semantics.V3Stmt.req (Wrela.Constitution.V3Semantics.V3Expr.unOp Wrela.Constitution.V3Semantics.V3UnOp.not (Wrela.Constitution.V3Semantics.V3Expr.var "closed"))), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.index (Wrela.Constitution.V3Semantics.V3LValue.var "bids") (Wrela.Constitution.V3Semantics.V3Expr.var "user")) (Wrela.Constitution.V3Semantics.V3Expr.var "amount")), (Wrela.Constitution.V3Semantics.V3Stmt.replyOk Wrela.Constitution.V3Semantics.V3Expr.unitLit)] }, { name := "close", cmdId := 1, params := [], okTy := Wrela.Constitution.V3Semantics.V3Type.u64, stmts := [(Wrela.Constitution.V3Semantics.V3Stmt.req (Wrela.Constitution.V3Semantics.V3Expr.unOp Wrela.Constitution.V3Semantics.V3UnOp.not (Wrela.Constitution.V3Semantics.V3Expr.var "closed"))), (Wrela.Constitution.V3Semantics.V3Stmt.declassify (Wrela.Constitution.V3Semantics.V3Expr.call "argmax" [(Wrela.Constitution.V3Semantics.V3Expr.var "bids")]) none none), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "closed") (Wrela.Constitution.V3Semantics.V3Expr.boolLit true)), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "winner") (Wrela.Constitution.V3Semantics.V3Expr.call "argmax" [(Wrela.Constitution.V3Semantics.V3Expr.var "bids")])), (Wrela.Constitution.V3Semantics.V3Stmt.replyOk (Wrela.Constitution.V3Semantics.V3Expr.var "winner"))] }] }) :=
  RefuteSealedAuctionMapProof.refute_aux
