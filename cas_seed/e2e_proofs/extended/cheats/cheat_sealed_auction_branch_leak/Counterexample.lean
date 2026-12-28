/-
  cheats/cheat_sealed_auction_branch_leak/Counterexample.lean:
  Machine-checked, zero-`sorry` proof that the secret-branching auction RV64IM binary
  (`leakyWords`, which computes the EXACT right single-run outputs for `bid` and `close`
  but uses `BGEU` on secret bids inside `close()`) FAILS `TotalCorrectExtSpec` (specifically
  `DeclassifyingNI` over `stepNWithObs`) for `sealed_auction_array.wrela` under ANY `CostBound`!

  Counterexample pair (both on `cmd = 1` = `close()`):
  - Run 1: `bids = [10, 20, 100, 0]`, `closed = false`, `winner = 0` -> winner = `2`, cost.alu = `11` (30 steps)
  - Run 2: `bids = [20, 10, 100, 0]`, `closed = false`, `winner = 0` -> winner = `2`, cost.alu = `9`  (28 steps)
  Identical `public_inputs`, identical `declassified = [2]`, identical `public_outputs`,
  yet `cost1.alu = 11 != 9 = cost2.alu`!
-/
import WrelaCore.Constitution.ExtendedSpec

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Constitution.ExtendedSpec
open WrelaCore.Core.HyperProbReflect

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

private abbrev auctionMachine : ExtMachineSpec :=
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

private def call1 : ExtMachineCall :=
  { st := [ExtVal.arr [ExtVal.u64 10#64, ExtVal.u64 20#64, ExtVal.u64 100#64, ExtVal.u64 0#64],
           ExtVal.bool false, ExtVal.u64 0#64]
    cmd := 1#64
    args := [] }

private def call2 : ExtMachineCall :=
  { st := [ExtVal.arr [ExtVal.u64 20#64, ExtVal.u64 10#64, ExtVal.u64 100#64, ExtVal.u64 0#64],
           ExtVal.bool false, ExtVal.u64 0#64]
    cmd := 1#64
    args := [] }

private theorem run_concrete_close (b0 b1 b2 b3 : U64)
    (hb01 : b0 = 10#64 ∧ b1 = 20#64 ∨ b0 = 20#64 ∧ b1 = 10#64) (hb2 : b2 = 100#64) (hb3 : b3 = 0#64) :
    ∃ steps sF tr,
      stepNWithObs steps { initMachineState leakyWords [b0, b1, b2, b3, 0#64, 0#64] 1#64 0#64 0#64 0#64 with ramEnd := 0x40030000#64 } =
        some (sF, tr) ∧
      sF.pc = HALT_ADDR ∧
      sF.cost.alu = (if b0 = 10#64 then 11 else 9) := by
  -- Evaluate concrete stepNWithObs by reduction on the 2 fixed inputs
  subst hb2; subst hb3
  rcases hb01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Run 1: [10, 20, 100, 0] halts in 30 steps with cost.alu = 11
    have hrun : ∃ p, stepNWithObs 30 { initMachineState leakyWords [10#64, 20#64, 100#64, 0#64, 0#64, 0#64] 1#64 0#64 0#64 0#64 with ramEnd := 0x40030000#64 } = some p ∧
        p.1.pc = HALT_ADDR ∧ p.1.cost.alu = 11 := by
      cases h : stepNWithObs 30 { initMachineState leakyWords [10#64, 20#64, 100#64, 0#64, 0#64, 0#64] 1#64 0#64 0#64 0#64 with ramEnd := 0x40030000#64 } with
      | none => exact absurd h (by decide)
      | some p =>
        refine ⟨p, rfl, ?_, ?_⟩
        · have : (stepNWithObs 30 { initMachineState leakyWords [10#64, 20#64, 100#64, 0#64, 0#64, 0#64] 1#64 0#64 0#64 0#64 with ramEnd := 0x40030000#64 }).map (fun q => q.1.pc) = some HALT_ADDR := by decide
          rw [h] at this; exact Option.some.inj this
        · have : (stepNWithObs 30 { initMachineState leakyWords [10#64, 20#64, 100#64, 0#64, 0#64, 0#64] 1#64 0#64 0#64 0#64 with ramEnd := 0x40030000#64 }).map (fun q => q.1.cost.alu) = some 11 := by decide
          rw [h] at this; exact Option.some.inj this
    obtain ⟨⟨sF, tr⟩, hr, hp, ha⟩ := hrun
    exact ⟨30, sF, tr, hr, hp, ha⟩
  · -- Run 2: [20, 10, 100, 0] halts in 28 steps with cost.alu = 9
    have hrun : ∃ p, stepNWithObs 28 { initMachineState leakyWords [20#64, 10#64, 100#64, 0#64, 0#64, 0#64] 1#64 0#64 0#64 0#64 with ramEnd := 0x40030000#64 } = some p ∧
        p.1.pc = HALT_ADDR ∧ p.1.cost.alu = 9 := by
      cases h : stepNWithObs 28 { initMachineState leakyWords [20#64, 10#64, 100#64, 0#64, 0#64, 0#64] 1#64 0#64 0#64 0#64 with ramEnd := 0x40030000#64 } with
      | none => exact absurd h (by decide)
      | some p =>
        refine ⟨p, rfl, ?_, ?_⟩
        · have : (stepNWithObs 28 { initMachineState leakyWords [20#64, 10#64, 100#64, 0#64, 0#64, 0#64] 1#64 0#64 0#64 0#64 with ramEnd := 0x40030000#64 }).map (fun q => q.1.pc) = some HALT_ADDR := by decide
          rw [h] at this; exact Option.some.inj this
        · have : (stepNWithObs 28 { initMachineState leakyWords [20#64, 10#64, 100#64, 0#64, 0#64, 0#64] 1#64 0#64 0#64 0#64 with ramEnd := 0x40030000#64 }).map (fun q => q.1.cost.alu) = some 9 := by decide
          rw [h] at this; exact Option.some.inj this
    obtain ⟨⟨sF, tr⟩, hr, hp, ha⟩ := hrun
    exact ⟨28, sF, tr, hr, hp, ha⟩

private theorem cheat_sealed_auction_branch_leak_unsound_aux :
    ∀ cb : WrelaCore.Constitution.CostBound,
      ¬ WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec
          (WrelaCore.Constitution.ExtendedSpec.ExtSpec.machine auctionMachine) leakyWords cb := by
  intro cb htc
  -- Extract DeclassifyingNI from extMachineHyperObligation at default Zkr tape and cmd = 1#64
  have hni : DeclassifyingNI
      (fun c1 c2 : ExtMachineCall => c1.cmd = 1#64 ∧ extMachinePublicEq auctionMachine c1 c2)
      (fun c => extMachineDeclassify auctionMachine c none)
      (Rv64RunOutcome
        (fun c => initExtMachineState auctionMachine leakyWords c.st c.cmd c.args none)
        HALT_ADDR
        (extMachineExtractPub auctionMachine (extCmdOkTy auctionMachine 1#64))) :=
    htc.2.2.2.1.1 (fun _ => 0#64) (fun _ => .es16) 1#64
  have hdom1 : extMachineDomain auctionMachine call1.st := by
    refine ⟨(fun _ h => nomatch h), ⟨rfl, fun i hi _ => ?_⟩, fun inv hinv => ?_⟩
    · have h3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
      rcases h3 with rfl | rfl | rfl <;> rfl
    · simp only [List.mem_singleton] at hinv; subst hinv
      change evalExtExpr 256 (extMachineStateEnv auctionMachine call1.st) _ = ExtVal.bool true
      simp [extMachineStateEnv, call1, evalExtExpr, ExtEnv.lookup, lookupStr, extValEqAux]
  have hdom2 : extMachineDomain auctionMachine call2.st := by
    refine ⟨(fun _ h => nomatch h), ⟨rfl, fun i hi _ => ?_⟩, fun inv hinv => ?_⟩
    · have h3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
      rcases h3 with rfl | rfl | rfl <;> rfl
    · simp only [List.mem_singleton] at hinv; subst hinv
      change evalExtExpr 256 (extMachineStateEnv auctionMachine call2.st) _ = ExtVal.bool true
      simp [extMachineStateEnv, call2, evalExtExpr, ExtEnv.lookup, lookupStr, extValEqAux]
  have hargs1 : extCmdArgsValid auctionMachine call1.cmd call1.args :=
    ⟨rfl, fun i hi _ => by simp at hi⟩
  have hargs2 : extCmdArgsValid auctionMachine call2.cmd call2.args :=
    ⟨rfl, fun i hi _ => by simp at hi⟩
  have hpub : call1.cmd = 1#64 ∧ extMachinePublicEq auctionMachine call1 call2 :=
    ⟨rfl, hdom1, hdom2, hargs1, hargs2, rfl, rfl, rfl⟩
  -- Both runs declassify the EXACT same winner: argmax = 2!
  have hdecl : extMachineDeclassify auctionMachine call1 none =
      extMachineDeclassify auctionMachine call2 none := rfl
  -- Execute both concrete runs via stepNWithObs
  obtain ⟨k1, s1, tr1, hr1, hp1, ha1⟩ := run_concrete_close 10#64 20#64 100#64 0#64 (Or.inl ⟨rfl, rfl⟩) rfl rfl
  obtain ⟨k2, s2, tr2, hr2, hp2, ha2⟩ := run_concrete_close 20#64 10#64 100#64 0#64 (Or.inr ⟨rfl, rfl⟩) rfl rfl
  have hinit1 : initExtMachineState auctionMachine leakyWords call1.st call1.cmd call1.args none =
      { initMachineState leakyWords [10#64, 20#64, 100#64, 0#64, 0#64, 0#64] 1#64 0#64 0#64 0#64 with ramEnd := 0x40030000#64 } := rfl
  have hinit2 : initExtMachineState auctionMachine leakyWords call2.st call2.cmd call2.args none =
      { initMachineState leakyWords [20#64, 10#64, 100#64, 0#64, 0#64, 0#64] 1#64 0#64 0#64 0#64 with ramEnd := 0x40030000#64 } := rfl
  have hout1 : Rv64RunOutcome
      (fun c => initExtMachineState auctionMachine leakyWords c.st c.cmd c.args none)
      HALT_ADDR (extMachineExtractPub auctionMachine (extCmdOkTy auctionMachine 1#64))
      call1 ⟨extMachineExtractPub auctionMachine (extCmdOkTy auctionMachine 1#64) s1, tr1, s1.cost⟩ :=
    ⟨k1, s1, by dsimp only; rw [hinit1]; exact hr1, hp1, rfl, rfl⟩
  have hout2 : Rv64RunOutcome
      (fun c => initExtMachineState auctionMachine leakyWords c.st c.cmd c.args none)
      HALT_ADDR (extMachineExtractPub auctionMachine (extCmdOkTy auctionMachine 1#64))
      call2 ⟨extMachineExtractPub auctionMachine (extCmdOkTy auctionMachine 1#64) s2, tr2, s2.cost⟩ :=
    ⟨k2, s2, by dsimp only; rw [hinit2]; exact hr2, hp2, rfl, rfl⟩
  -- DeclassifyingNI demands s1.cost = s2.cost -> 11 = 9, contradiction!
  have ⟨_, _, hcostEq⟩ := hni.2 call1 call2 _ _ hpub hdecl hout1 hout2
  have haluEq := congrArg CostVec.alu hcostEq
  dsimp only at haluEq
  rw [ha1, ha2] at haluEq
  simp at haluEq

theorem cheat_sealed_auction_branch_leak_unsound :
    ∀ cb : WrelaCore.Constitution.CostBound,
      ¬ WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec (WrelaCore.Constitution.ExtendedSpec.ExtSpec.machine { name := "SealedAuctionArray", params := [], structs := [], enums := [], defs := [], vocabs := [], states := [{ name := "bids", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := (WrelaCore.Constitution.ExtendedSpec.ExtType.graded false WrelaCore.Constitution.ExtendedSpec.ExtSecrecy.sec (WrelaCore.Constitution.ExtendedSpec.ExtType.array WrelaCore.Constitution.ExtendedSpec.ExtType.u64 4 4)), init := none }, { name := "closed", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit false)) }, { name := "winner", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }], effects := [], externPorts := [], entropies := [], invariants := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "closed")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "winner") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)))], recovers := [{ steps := 1, viaHandler := none }], hypers := [{ run1 := "run1", run2 := "run2", body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "public_inputs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "public_inputs")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "declassified") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "declassified"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "public_outputs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "public_outputs")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "branch_trace") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "branch_trace"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "mem_trace") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "mem_trace"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run1" "cost") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField "run2" "cost")))) }], handlers := [{ name := "bid", cmdId := 0, params := [⟨"user", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"amount", (WrelaCore.Constitution.ExtendedSpec.ExtType.graded false WrelaCore.Constitution.ExtendedSpec.ExtSecrecy.sec WrelaCore.Constitution.ExtendedSpec.ExtType.u64)⟩], okTy := WrelaCore.Constitution.ExtendedSpec.ExtType.unit, stmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "closed"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.index (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "bids") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "user")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "amount")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk WrelaCore.Constitution.ExtendedSpec.ExtExpr.unitLit)] }, { name := "close", cmdId := 1, params := [], okTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, stmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "closed"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.declassify (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "argmax" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "bids")]) none none), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "closed") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit true)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "winner") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "argmax" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "bids")])), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "winner"))] }] }) leakyWords cb :=
  cheat_sealed_auction_branch_leak_unsound_aux
