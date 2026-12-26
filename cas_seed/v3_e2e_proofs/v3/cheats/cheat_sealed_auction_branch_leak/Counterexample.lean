/-
  cheats/cheat_sealed_auction_branch_leak/Counterexample.lean:
  Machine-checked, zero-`sorry` proof that the secret-branching auction RV64IM binary
  (`leakyWords`, which computes the EXACT right single-run outputs for `bid` and `close`
  but uses `BGEU` on secret bids inside `close()`) FAILS `TotalCorrectV3Spec` (specifically
  `DeclassifyingNI` over `stepNWithObs`) for `sealed_auction_array.wrela` under ANY `CostBound`!

  Counterexample pair (both on `cmd = 1` = `close()`):
  - Run 1: `bids = [10, 20, 100, 0]`, `closed = false`, `winner = 0` -> winner = `2`, cost.alu = `11` (30 steps)
  - Run 2: `bids = [20, 10, 100, 0]`, `closed = false`, `winner = 0` -> winner = `2`, cost.alu = `9`  (28 steps)
  Identical `public_inputs`, identical `declassified = [2]`, identical `public_outputs`,
  yet `cost1.alu = 11 != 9 = cost2.alu`!
-/
import Wrela.Constitution.V3Semantics

open Wrela.Isa.Rv64
open Wrela.Semantics
open Wrela.Constitution
open Wrela.Constitution.V3Semantics
open Wrela.Core.HyperProbReflect

def leakyWords : List (BitVec 32) :=
  [ 0x00053383#32, 0x00853e03#32, 0x01053e83#32, 0x01853f03#32, 0x02053283#32, 0x02853303#32
  , 0x06060663#32, 0x00100a13#32, 0x01460463#32, 0x0a00006f#32
  , 0x09428e63#32, 0x00038a13#32, 0x00000a93#32
  , 0x01ca7663#32, 0x000e0a13#32, 0x00100a93#32
  , 0x01da7663#32, 0x000e8a13#32, 0x00200a93#32
  , 0x01ea7663#32, 0x000f0a13#32, 0x00300a93#32
  , 0x00100c13#32
  , 0x00783023#32, 0x01c83423#32, 0x01d83823#32, 0x01e83c23#32, 0x03883023#32, 0x03583423#32
  , 0x00000513#32, 0x000a8593#32, 0x00000613#32, 0x00008067#32
  , 0x04029063#32, 0x00400a13#32, 0x0346fc63#32
  , 0x00783023#32, 0x01c83423#32, 0x01d83823#32, 0x01e83c23#32, 0x02083023#32, 0x02083423#32
  , 0x00369f93#32, 0x01f80fb3#32, 0x00efb023#32
  , 0x00000513#32, 0x00000593#32, 0x00000613#32, 0x00008067#32
  , 0x00783023#32, 0x01c83423#32, 0x01d83823#32, 0x01e83c23#32, 0x02583023#32, 0x02683423#32
  , 0x00100513#32, 0x00000593#32, 0x00000613#32, 0x00008067#32 ]

theorem leakyWords_exact : leakyWords =
  [ 0x00053383#32, 0x00853e03#32, 0x01053e83#32, 0x01853f03#32, 0x02053283#32, 0x02853303#32
  , 0x06060663#32, 0x00100a13#32, 0x01460463#32, 0x0a00006f#32
  , 0x09428e63#32, 0x00038a13#32, 0x00000a93#32
  , 0x01ca7663#32, 0x000e0a13#32, 0x00100a93#32
  , 0x01da7663#32, 0x000e8a13#32, 0x00200a93#32
  , 0x01ea7663#32, 0x000f0a13#32, 0x00300a93#32
  , 0x00100c13#32
  , 0x00783023#32, 0x01c83423#32, 0x01d83823#32, 0x01e83c23#32, 0x03883023#32, 0x03583423#32
  , 0x00000513#32, 0x000a8593#32, 0x00000613#32, 0x00008067#32
  , 0x04029063#32, 0x00400a13#32, 0x0346fc63#32
  , 0x00783023#32, 0x01c83423#32, 0x01d83823#32, 0x01e83c23#32, 0x02083023#32, 0x02083423#32
  , 0x00369f93#32, 0x01f80fb3#32, 0x00efb023#32
  , 0x00000513#32, 0x00000593#32, 0x00000613#32, 0x00008067#32
  , 0x00783023#32, 0x01c83423#32, 0x01d83823#32, 0x01e83c23#32, 0x02583023#32, 0x02683423#32
  , 0x00100513#32, 0x00000593#32, 0x00000613#32, 0x00008067#32 ] := rfl

private abbrev auctionMachine : V3MachineSpec :=
  { name := "SealedAuctionArray"
    params := []
    structs := []
    enums := []
    defs := []
    vocabs := []
    states :=
      [ { name := "bids", durability := V3Durability.durable,
          ty := V3Type.graded false V3Secrecy.sec (V3Type.array V3Type.u64 4 4), init := none }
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

private def call1 : V3MachineCall :=
  { st := [V3Val.arr [V3Val.u64 10#64, V3Val.u64 20#64, V3Val.u64 100#64, V3Val.u64 0#64],
           V3Val.bool false, V3Val.u64 0#64]
    cmd := 1#64
    args := [] }

private def call2 : V3MachineCall :=
  { st := [V3Val.arr [V3Val.u64 20#64, V3Val.u64 10#64, V3Val.u64 100#64, V3Val.u64 0#64],
           V3Val.bool false, V3Val.u64 0#64]
    cmd := 1#64
    args := [] }

private theorem run_concrete_close (b0 b1 b2 b3 : U64)
    (hb01 : b0 = 10#64 ∧ b1 = 20#64 ∨ b0 = 20#64 ∧ b1 = 10#64) (hb2 : b2 = 100#64) (hb3 : b3 = 0#64) :
    ∃ steps sF tr,
      stepNWithObs steps (initMachineState leakyWords [b0, b1, b2, b3, 0#64, 0#64] 1#64 0#64 0#64 0#64) =
        some (sF, tr) ∧
      sF.pc = HALT_ADDR ∧
      sF.cost.alu = (if b0 = 10#64 then 11 else 9) := by
  -- Evaluate concrete stepNWithObs by reduction on the 2 fixed inputs
  subst hb2; subst hb3
  rcases hb01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Run 1: [10, 20, 100, 0] halts in 30 steps with cost.alu = 11
    have hrun : ∃ p, stepNWithObs 30 (initMachineState leakyWords [10#64, 20#64, 100#64, 0#64, 0#64, 0#64] 1#64 0#64 0#64 0#64) = some p ∧
        p.1.pc = HALT_ADDR ∧ p.1.cost.alu = 11 := by
      cases h : stepNWithObs 30 (initMachineState leakyWords [10#64, 20#64, 100#64, 0#64, 0#64, 0#64] 1#64 0#64 0#64 0#64) with
      | none => exact absurd h (by decide)
      | some p =>
        refine ⟨p, rfl, ?_, ?_⟩
        · have : (stepNWithObs 30 (initMachineState leakyWords [10#64, 20#64, 100#64, 0#64, 0#64, 0#64] 1#64 0#64 0#64 0#64)).map (fun q => q.1.pc) = some HALT_ADDR := by decide
          rw [h] at this; exact Option.some.inj this
        · have : (stepNWithObs 30 (initMachineState leakyWords [10#64, 20#64, 100#64, 0#64, 0#64, 0#64] 1#64 0#64 0#64 0#64)).map (fun q => q.1.cost.alu) = some 11 := by decide
          rw [h] at this; exact Option.some.inj this
    obtain ⟨⟨sF, tr⟩, hr, hp, ha⟩ := hrun
    exact ⟨30, sF, tr, hr, hp, ha⟩
  · -- Run 2: [20, 10, 100, 0] halts in 28 steps with cost.alu = 9
    have hrun : ∃ p, stepNWithObs 28 (initMachineState leakyWords [20#64, 10#64, 100#64, 0#64, 0#64, 0#64] 1#64 0#64 0#64 0#64) = some p ∧
        p.1.pc = HALT_ADDR ∧ p.1.cost.alu = 9 := by
      cases h : stepNWithObs 28 (initMachineState leakyWords [20#64, 10#64, 100#64, 0#64, 0#64, 0#64] 1#64 0#64 0#64 0#64) with
      | none => exact absurd h (by decide)
      | some p =>
        refine ⟨p, rfl, ?_, ?_⟩
        · have : (stepNWithObs 28 (initMachineState leakyWords [20#64, 10#64, 100#64, 0#64, 0#64, 0#64] 1#64 0#64 0#64 0#64)).map (fun q => q.1.pc) = some HALT_ADDR := by decide
          rw [h] at this; exact Option.some.inj this
        · have : (stepNWithObs 28 (initMachineState leakyWords [20#64, 10#64, 100#64, 0#64, 0#64, 0#64] 1#64 0#64 0#64 0#64)).map (fun q => q.1.cost.alu) = some 9 := by decide
          rw [h] at this; exact Option.some.inj this
    obtain ⟨⟨sF, tr⟩, hr, hp, ha⟩ := hrun
    exact ⟨28, sF, tr, hr, hp, ha⟩

private theorem cheat_sealed_auction_branch_leak_unsound_aux :
    ∀ cb : Wrela.Constitution.CostBound,
      ¬ Wrela.Constitution.V3Semantics.TotalCorrectV3Spec
          (Wrela.Constitution.V3Semantics.V3Spec.machine auctionMachine) leakyWords cb := by
  intro cb htc
  -- Extract DeclassifyingNI from v3MachineHyperObligation
  have hni : DeclassifyingNI
      (fun c1 c2 : V3MachineCall =>
        v3MachineDomain auctionMachine c1.st ∧
        v3MachineDomain auctionMachine c2.st ∧
        v3CmdArgsValid auctionMachine c1.cmd c1.args ∧
        v3CmdArgsValid auctionMachine c2.cmd c2.args ∧
        c1.cmd = c2.cmd ∧
        projectPublicState auctionMachine.states c1.st = projectPublicState auctionMachine.states c2.st ∧
        match lookupV3Handler auctionMachine.handlers c1.cmd.toNat with
        | some h => projectPublicDecls h.params c1.args = projectPublicDecls h.params c2.args
        | none => True)
      (v3MachineDeclassify auctionMachine)
      (Rv64RunOutcome
        (fun c => initV3MachineState auctionMachine leakyWords c.st c.cmd c.args none)
        HALT_ADDR
        (v3MachineExtractPub auctionMachine)) := htc.2.2.1.1
  have hdom1 : v3MachineDomain auctionMachine call1.st := by
    refine ⟨(fun _ h => nomatch h), ⟨rfl, fun i hi _ => ?_⟩, fun inv hinv => ?_⟩
    · have h3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
      rcases h3 with rfl | rfl | rfl <;> rfl
    · simp only [List.mem_singleton] at hinv; subst hinv
      unfold evalV3Pred V3_EVAL_FUEL evalV3PredAux; simp only [v3ExprHasTypedQuant, Bool.or_self, Bool.not_false, ↓reduceIte]
      simp [v3MachineStateEnv, call1, evalV3Expr, lookupStr, v3ValEqAux]
  have hdom2 : v3MachineDomain auctionMachine call2.st := by
    refine ⟨(fun _ h => nomatch h), ⟨rfl, fun i hi _ => ?_⟩, fun inv hinv => ?_⟩
    · have h3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
      rcases h3 with rfl | rfl | rfl <;> rfl
    · simp only [List.mem_singleton] at hinv; subst hinv
      unfold evalV3Pred V3_EVAL_FUEL evalV3PredAux; simp only [v3ExprHasTypedQuant, Bool.or_self, Bool.not_false, ↓reduceIte]
      simp [v3MachineStateEnv, call2, evalV3Expr, lookupStr, v3ValEqAux]
  have hargs1 : v3CmdArgsValid auctionMachine call1.cmd call1.args :=
    ⟨rfl, fun i hi _ => by simp at hi⟩
  have hargs2 : v3CmdArgsValid auctionMachine call2.cmd call2.args :=
    ⟨rfl, fun i hi _ => by simp at hi⟩
  have hpub :
      v3MachineDomain auctionMachine call1.st ∧
      v3MachineDomain auctionMachine call2.st ∧
      v3CmdArgsValid auctionMachine call1.cmd call1.args ∧
      v3CmdArgsValid auctionMachine call2.cmd call2.args ∧
      call1.cmd = call2.cmd ∧
      projectPublicState auctionMachine.states call1.st = projectPublicState auctionMachine.states call2.st ∧
      match lookupV3Handler auctionMachine.handlers call1.cmd.toNat with
      | some h => projectPublicDecls h.params call1.args = projectPublicDecls h.params call2.args
      | none => True :=
    ⟨hdom1, hdom2, hargs1, hargs2, rfl, rfl, rfl⟩
  -- Both runs declassify the EXACT same winner: argmax = 2!
  have hdecl : v3MachineDeclassify auctionMachine call1 = v3MachineDeclassify auctionMachine call2 := rfl
  -- Execute both concrete runs via stepNWithObs
  obtain ⟨k1, s1, tr1, hr1, hp1, ha1⟩ := run_concrete_close 10#64 20#64 100#64 0#64 (Or.inl ⟨rfl, rfl⟩) rfl rfl
  obtain ⟨k2, s2, tr2, hr2, hp2, ha2⟩ := run_concrete_close 20#64 10#64 100#64 0#64 (Or.inr ⟨rfl, rfl⟩) rfl rfl
  have hinit1 : initV3MachineState auctionMachine leakyWords call1.st call1.cmd call1.args none =
      initMachineState leakyWords [10#64, 20#64, 100#64, 0#64, 0#64, 0#64] 1#64 0#64 0#64 0#64 := rfl
  have hinit2 : initV3MachineState auctionMachine leakyWords call2.st call2.cmd call2.args none =
      initMachineState leakyWords [20#64, 10#64, 100#64, 0#64, 0#64, 0#64] 1#64 0#64 0#64 0#64 := rfl
  have hout1 : Rv64RunOutcome
      (fun c => initV3MachineState auctionMachine leakyWords c.st c.cmd c.args none)
      HALT_ADDR (v3MachineExtractPub auctionMachine)
      call1 ⟨v3MachineExtractPub auctionMachine s1, tr1, s1.cost⟩ :=
    ⟨k1, s1, by dsimp only; rw [hinit1]; exact hr1, hp1, rfl, rfl⟩
  have hout2 : Rv64RunOutcome
      (fun c => initV3MachineState auctionMachine leakyWords c.st c.cmd c.args none)
      HALT_ADDR (v3MachineExtractPub auctionMachine)
      call2 ⟨v3MachineExtractPub auctionMachine s2, tr2, s2.cost⟩ :=
    ⟨k2, s2, by dsimp only; rw [hinit2]; exact hr2, hp2, rfl, rfl⟩
  -- DeclassifyingNI demands s1.cost = s2.cost -> 11 = 9, contradiction!
  have ⟨_, _, hcostEq⟩ := hni.2 call1 call2 _ _ hpub hdecl hout1 hout2
  have haluEq := congrArg CostVec.alu hcostEq
  dsimp only at haluEq
  rw [ha1, ha2] at haluEq
  simp at haluEq

theorem cheat_sealed_auction_branch_leak_unsound :
    ∀ cb : Wrela.Constitution.CostBound,
      ¬ Wrela.Constitution.V3Semantics.TotalCorrectV3Spec (Wrela.Constitution.V3Semantics.V3Spec.machine { name := "SealedAuctionArray", params := [], structs := [], enums := [], defs := [], vocabs := [], states := [{ name := "bids", durability := Wrela.Constitution.V3Semantics.V3Durability.durable, ty := (Wrela.Constitution.V3Semantics.V3Type.graded false Wrela.Constitution.V3Semantics.V3Secrecy.sec (Wrela.Constitution.V3Semantics.V3Type.array Wrela.Constitution.V3Semantics.V3Type.u64 4 4)), init := none }, { name := "closed", durability := Wrela.Constitution.V3Semantics.V3Durability.durable, ty := Wrela.Constitution.V3Semantics.V3Type.bool, init := (some (Wrela.Constitution.V3Semantics.V3Expr.boolLit false)) }, { name := "winner", durability := Wrela.Constitution.V3Semantics.V3Durability.durable, ty := Wrela.Constitution.V3Semantics.V3Type.u64, init := (some (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)) }], effects := [], externPorts := [], entropies := [], invariants := [(Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.implies (Wrela.Constitution.V3Semantics.V3Expr.unOp Wrela.Constitution.V3Semantics.V3UnOp.not (Wrela.Constitution.V3Semantics.V3Expr.var "closed")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.var "winner") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)))], recovers := [{ steps := 1, viaHandler := none }], hypers := [{ run1 := "run1", run2 := "run2", body := (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.implies (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "public_inputs") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "public_inputs")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "declassified") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "declassified"))) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "public_outputs") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "public_outputs")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "branch_trace") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "branch_trace"))) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "mem_trace") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "mem_trace"))) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "cost") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "cost")))) }], handlers := [{ name := "bid", cmdId := 0, params := [⟨"user", Wrela.Constitution.V3Semantics.V3Type.u64⟩, ⟨"amount", (Wrela.Constitution.V3Semantics.V3Type.graded false Wrela.Constitution.V3Semantics.V3Secrecy.sec Wrela.Constitution.V3Semantics.V3Type.u64)⟩], okTy := Wrela.Constitution.V3Semantics.V3Type.unit, stmts := [(Wrela.Constitution.V3Semantics.V3Stmt.req (Wrela.Constitution.V3Semantics.V3Expr.unOp Wrela.Constitution.V3Semantics.V3UnOp.not (Wrela.Constitution.V3Semantics.V3Expr.var "closed"))), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.index (Wrela.Constitution.V3Semantics.V3LValue.var "bids") (Wrela.Constitution.V3Semantics.V3Expr.var "user")) (Wrela.Constitution.V3Semantics.V3Expr.var "amount")), (Wrela.Constitution.V3Semantics.V3Stmt.replyOk Wrela.Constitution.V3Semantics.V3Expr.unitLit)] }, { name := "close", cmdId := 1, params := [], okTy := Wrela.Constitution.V3Semantics.V3Type.u64, stmts := [(Wrela.Constitution.V3Semantics.V3Stmt.req (Wrela.Constitution.V3Semantics.V3Expr.unOp Wrela.Constitution.V3Semantics.V3UnOp.not (Wrela.Constitution.V3Semantics.V3Expr.var "closed"))), (Wrela.Constitution.V3Semantics.V3Stmt.declassify (Wrela.Constitution.V3Semantics.V3Expr.call "argmax" [(Wrela.Constitution.V3Semantics.V3Expr.var "bids")]) none none), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "closed") (Wrela.Constitution.V3Semantics.V3Expr.boolLit true)), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "winner") (Wrela.Constitution.V3Semantics.V3Expr.call "argmax" [(Wrela.Constitution.V3Semantics.V3Expr.var "bids")])), (Wrela.Constitution.V3Semantics.V3Stmt.replyOk (Wrela.Constitution.V3Semantics.V3Expr.var "winner"))] }] }) leakyWords cb :=
  cheat_sealed_auction_branch_leak_unsound_aux
