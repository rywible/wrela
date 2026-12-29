/-
  IR-backed 6-kernel RV64IM proof for `cas_seed/ir/fixtures/funded_ledger/spec.wrela`.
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
  WrelaCore.Core.Canonical.CanonBehavior.transition { name := "funded_ledger", states := [{ durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "bal0", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "bal1", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 500) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "bal2", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 250) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "bal3", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 100) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "bal4", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 50) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "bal5", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 50) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "bal6", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 25) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "bal7", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 25) }], handlers := [{ name := "transfer", params := [{ name := "src", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "dst", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "amt", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 8)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "dst") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 8)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ne (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.var "dst")) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.var "bal0")) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.var "bal1")) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.var "bal2")) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 3)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.var "bal3")) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.var "bal4")) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 5)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.var "bal5")) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 6)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.var "bal6")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.var "bal7")))))))))))), changes := ["bal0", "bal1", "bal2", "bal3", "bal4", "bal5", "bal6", "bal7"], emits := [{ name := "transferred", args := [(WrelaCore.Core.Canonical.CanonExpr.var "src"), (WrelaCore.Core.Canonical.CanonExpr.var "dst"), (WrelaCore.Core.Canonical.CanonExpr.var "amt")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "amt")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bal0") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.old "bal0") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "dst") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bal1") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.old "bal1") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "dst") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bal2") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.old "bal2") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "dst") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bal3") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.old "bal3") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 3)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "dst") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 3)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bal4") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.old "bal4") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "dst") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bal5") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.old "bal5") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 5)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "dst") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 5)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bal6") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.old "bal6") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 6)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "dst") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 6)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bal7") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.old "bal7") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 7)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "dst") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 7)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))))))))))) }], invariants := [(WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "bal0") (WrelaCore.Core.Canonical.CanonExpr.var "bal1")) (WrelaCore.Core.Canonical.CanonExpr.var "bal2")) (WrelaCore.Core.Canonical.CanonExpr.var "bal3")) (WrelaCore.Core.Canonical.CanonExpr.var "bal4")) (WrelaCore.Core.Canonical.CanonExpr.var "bal5")) (WrelaCore.Core.Canonical.CanonExpr.var "bal6")) (WrelaCore.Core.Canonical.CanonExpr.var "bal7")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2000))], conserves := [(WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "bal0") (WrelaCore.Core.Canonical.CanonExpr.var "bal1")) (WrelaCore.Core.Canonical.CanonExpr.var "bal2")) (WrelaCore.Core.Canonical.CanonExpr.var "bal3")) (WrelaCore.Core.Canonical.CanonExpr.var "bal4")) (WrelaCore.Core.Canonical.CanonExpr.var "bal5")) (WrelaCore.Core.Canonical.CanonExpr.var "bal6")) (WrelaCore.Core.Canonical.CanonExpr.var "bal7"))], releases := [] }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 4096 }, maxEffects := 1, maxMemBytes := 4096, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

noncomputable def candidateWords : List (BitVec 32) :=
  WrelaIRToRv64.rv64CanonFundedLedgerWords

noncomputable def candidateCostBound : WrelaCore.Constitution.CostBound :=
  WrelaIRToRv64.irRv64CanonCostBound WrelaIRToRv64.fundedLedgerCanonIR

theorem candidate_words_exact :
  candidateWords = [0x00050193#32, 0x00080213#32, 0x40006837#32, 0x00000893#32, 0x00058293#32, 0x00060313#32, 0x00068393#32, 0x00070413#32, 0x00078493#32, 0x400086b7#32, 0x00000913#32, 0x00000993#32, 0x00000a13#32, 0x00000a93#32, 0x00000b13#32, 0x00000b93#32, 0x00000c13#32, 0x00000c93#32, 0x00000d13#32, 0x00000d93#32, 0x00000793#32, 0x00000913#32, 0x00100993#32, 0x00800a13#32, 0x00000a93#32, 0x014abb33#32, 0x020b0463#32, 0x003a9e13#32, 0x01c18e33#32, 0x000e3b83#32, 0x003a9e13#32, 0x01c20e33#32, 0x017e3023#32, 0x013a8ab3#32, 0x014abb33#32, 0xfddff06f#32, 0x41230e33#32, 0x001e3d93#32, 0x0143b7b3#32, 0x00fdfdb3#32, 0x014437b3#32, 0x00fdfdb3#32, 0x40838e33#32, 0x01c037b3#32, 0x00fdfdb3#32, 0x080d8c63#32, 0x00339e13#32, 0x01c18e33#32, 0x000e3b83#32, 0x00341e13#32, 0x01c18e33#32, 0x000e3c03#32, 0x409b8cb3#32, 0x009c0d33#32, 0x009bbe33#32, 0x001e4d93#32, 0x018d3e33#32, 0x001e4793#32, 0x00fdfdb3#32, 0x040d8663#32, 0x00339e13#32, 0x01c20e33#32, 0x019e3023#32, 0x00341e13#32, 0x01c20e33#32, 0x01ae3023#32, 0x00589e13#32, 0x01c80e33#32, 0x012e3023#32, 0x007e3423#32, 0x008e3823#32, 0x009e3c23#32, 0x00188893#32, 0x00000513#32, 0x00048593#32, 0x00088613#32, 0x00008067#32, 0x0140006f#32, 0x00100513#32, 0x00098593#32, 0x00088613#32, 0x00008067#32, 0x0140006f#32, 0x00100513#32, 0x00098593#32, 0x00088613#32, 0x00008067#32, 0x00100513#32, 0x00000593#32, 0x00088613#32, 0x00008067#32] :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 107 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 24 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 23 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section IRFundedLedgerProof

private abbrev sumExpr8 : CanonExpr :=
  .binOp .add (.binOp .add (.binOp .add (.binOp .add (.binOp .add (.binOp .add (.binOp .add
    (.var "bal0") (.var "bal1")) (.var "bal2")) (.var "bal3")) (.var "bal4")) (.var "bal5")) (.var "bal6")) (.var "bal7")

private abbrev invExpr8 : CanonExpr := .binOp .eq sumExpr8 (.u64Lit 2000)

private abbrev transferHandler : CanonHandler :=
  { name := "transfer"
    params := [{ name := "src", ty := .u64 }, { name := "dst", ty := .u64 }, { name := "amt", ty := .u64 }]
    okTy := .u64, errTy := .u64
    dom := .boolLit true
    accept := .binOp .and (.binOp .lt (.var "src") (.u64Lit 8))
      (.binOp .and (.binOp .lt (.var "dst") (.u64Lit 8))
        (.binOp .and (.binOp .ne (.var "src") (.var "dst"))
          (.ifE (.binOp .eq (.var "src") (.u64Lit 0)) (.binOp .le (.var "amt") (.var "bal0"))
            (.ifE (.binOp .eq (.var "src") (.u64Lit 1)) (.binOp .le (.var "amt") (.var "bal1"))
              (.ifE (.binOp .eq (.var "src") (.u64Lit 2)) (.binOp .le (.var "amt") (.var "bal2"))
                (.ifE (.binOp .eq (.var "src") (.u64Lit 3)) (.binOp .le (.var "amt") (.var "bal3"))
                  (.ifE (.binOp .eq (.var "src") (.u64Lit 4)) (.binOp .le (.var "amt") (.var "bal4"))
                    (.ifE (.binOp .eq (.var "src") (.u64Lit 5)) (.binOp .le (.var "amt") (.var "bal5"))
                      (.ifE (.binOp .eq (.var "src") (.u64Lit 6)) (.binOp .le (.var "amt") (.var "bal6"))
                        (.binOp .le (.var "amt") (.var "bal7")))))))))))
    changes := ["bal0", "bal1", "bal2", "bal3", "bal4", "bal5", "bal6", "bal7"]
    emits := [{ name := "transferred", args := [.var "src", .var "dst", .var "amt"] }]
    ensure := .binOp .and (.binOp .eq (.var "result") (.var "amt"))
      (.binOp .and (.binOp .eq (.next "bal0") (.binOp .add (.binOp .sub (.old "bal0") (.ifE (.binOp .eq (.var "src") (.u64Lit 0)) (.var "amt") (.u64Lit 0))) (.ifE (.binOp .eq (.var "dst") (.u64Lit 0)) (.var "amt") (.u64Lit 0))))
        (.binOp .and (.binOp .eq (.next "bal1") (.binOp .add (.binOp .sub (.old "bal1") (.ifE (.binOp .eq (.var "src") (.u64Lit 1)) (.var "amt") (.u64Lit 0))) (.ifE (.binOp .eq (.var "dst") (.u64Lit 1)) (.var "amt") (.u64Lit 0))))
          (.binOp .and (.binOp .eq (.next "bal2") (.binOp .add (.binOp .sub (.old "bal2") (.ifE (.binOp .eq (.var "src") (.u64Lit 2)) (.var "amt") (.u64Lit 0))) (.ifE (.binOp .eq (.var "dst") (.u64Lit 2)) (.var "amt") (.u64Lit 0))))
            (.binOp .and (.binOp .eq (.next "bal3") (.binOp .add (.binOp .sub (.old "bal3") (.ifE (.binOp .eq (.var "src") (.u64Lit 3)) (.var "amt") (.u64Lit 0))) (.ifE (.binOp .eq (.var "dst") (.u64Lit 3)) (.var "amt") (.u64Lit 0))))
              (.binOp .and (.binOp .eq (.next "bal4") (.binOp .add (.binOp .sub (.old "bal4") (.ifE (.binOp .eq (.var "src") (.u64Lit 4)) (.var "amt") (.u64Lit 0))) (.ifE (.binOp .eq (.var "dst") (.u64Lit 4)) (.var "amt") (.u64Lit 0))))
                (.binOp .and (.binOp .eq (.next "bal5") (.binOp .add (.binOp .sub (.old "bal5") (.ifE (.binOp .eq (.var "src") (.u64Lit 5)) (.var "amt") (.u64Lit 0))) (.ifE (.binOp .eq (.var "dst") (.u64Lit 5)) (.var "amt") (.u64Lit 0))))
                  (.binOp .and (.binOp .eq (.next "bal6") (.binOp .add (.binOp .sub (.old "bal6") (.ifE (.binOp .eq (.var "src") (.u64Lit 6)) (.var "amt") (.u64Lit 0))) (.ifE (.binOp .eq (.var "dst") (.u64Lit 6)) (.var "amt") (.u64Lit 0))))
                    (.binOp .eq (.next "bal7") (.binOp .add (.binOp .sub (.old "bal7") (.ifE (.binOp .eq (.var "src") (.u64Lit 7)) (.var "amt") (.u64Lit 0))) (.ifE (.binOp .eq (.var "dst") (.u64Lit 7)) (.var "amt") (.u64Lit 0))))))))))) }

private def mkLedgerEnv (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : CanonEnv :=
  [("bal0", .u64 b0), ("bal1", .u64 b1), ("bal2", .u64 b2), ("bal3", .u64 b3),
   ("bal4", .u64 b4), ("bal5", .u64 b5), ("bal6", .u64 b6), ("bal7", .u64 b7)]

private theorem eval_sum8_gen (fuel : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (hSum : b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 = 2000) :
    let env := mkLedgerEnv b0 b1 b2 b3 b4 b5 b6 b7
    WrelaCore.Core.Canonical.evalExpr (fuel + 8) env env env sumExpr8 = some (.u64 2000) := by
  intro env
  have h1 : u64InRange (b0 + b1) = true := by unfold u64InRange; simp; omega
  have h2 : u64InRange (b0 + b1 + b2) = true := by unfold u64InRange; simp; omega
  have h3 : u64InRange (b0 + b1 + b2 + b3) = true := by unfold u64InRange; simp; omega
  have h4 : u64InRange (b0 + b1 + b2 + b3 + b4) = true := by unfold u64InRange; simp; omega
  have h5 : u64InRange (b0 + b1 + b2 + b3 + b4 + b5) = true := by unfold u64InRange; simp; omega
  have h6 : u64InRange (b0 + b1 + b2 + b3 + b4 + b5 + b6) = true := by unfold u64InRange; simp; omega
  have h2000 : u64InRange 2000 = true := by decide
  simp [env, mkLedgerEnv, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp,
        h1, h2, h3, h4, h5, h6, hSum, h2000]

private theorem inv8_iff (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) :
    let env := mkLedgerEnv b0 b1 b2 b3 b4 b5 b6 b7
    evalProp env env env invExpr8 ↔ b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 = 2000 := by
  intro env
  constructor
  · intro h
    unfold evalProp invExpr8 at h
    rw [show CANON_EVAL_FUEL = 256 from rfl] at h
    have h2000 : u64InRange 2000 = true := by decide
    have hL0 : envLookup env "bal0" = some (.u64 b0) := rfl
    have hL1 : envLookup env "bal1" = some (.u64 b1) := rfl
    have hL2 : envLookup env "bal2" = some (.u64 b2) := rfl
    have hL3 : envLookup env "bal3" = some (.u64 b3) := rfl
    have hL4 : envLookup env "bal4" = some (.u64 b4) := rfl
    have hL5 : envLookup env "bal5" = some (.u64 b5) := rfl
    have hL6 : envLookup env "bal6" = some (.u64 b6) := rfl
    have hL7 : envLookup env "bal7" = some (.u64 b7) := rfl
    simp only [WrelaCore.Core.Canonical.evalExpr, hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7,
               evalBinOp, h2000, ↓reduceIte] at h
    by_cases h1 : u64InRange (b0 + b1) = true
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : u64InRange (b0 + b1 + b2) = true
      · simp only [h2, ↓reduceIte] at h
        by_cases h3 : u64InRange (b0 + b1 + b2 + b3) = true
        · simp only [h3, ↓reduceIte] at h
          by_cases h4 : u64InRange (b0 + b1 + b2 + b3 + b4) = true
          · simp only [h4, ↓reduceIte] at h
            by_cases h5 : u64InRange (b0 + b1 + b2 + b3 + b4 + b5) = true
            · simp only [h5, ↓reduceIte] at h
              by_cases h6 : u64InRange (b0 + b1 + b2 + b3 + b4 + b5 + b6) = true
              · simp only [h6, ↓reduceIte] at h
                by_cases h7 : u64InRange (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7) = true
                · simp [h7, evalValEq] at h
                  exact h
                · simp only [h7, Bool.false_eq_true, ↓reduceIte] at h; cases h
              · simp only [h6, Bool.false_eq_true, ↓reduceIte] at h; cases h
            · simp only [h5, Bool.false_eq_true, ↓reduceIte] at h; cases h
          · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h; cases h
  · intro hSum
    unfold evalProp invExpr8
    rw [show CANON_EVAL_FUEL = 256 from rfl]
    have hs := eval_sum8_gen 247 b0 b1 b2 b3 b4 b5 b6 b7 hSum
    have hstep : WrelaCore.Core.Canonical.evalExpr 256 env env env (.binOp .eq sumExpr8 (.u64Lit 2000)) =
        match WrelaCore.Core.Canonical.evalExpr 255 env env env sumExpr8,
              WrelaCore.Core.Canonical.evalExpr 255 env env env (.u64Lit 2000) with
        | some lv, some rv => evalBinOp .eq lv rv
        | _, _ => none := rfl
    rw [hstep, hs]
    rfl

private theorem list_len8_cases (st : List Word) (h : st.length = 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, st = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  rcases st with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h
  cases rest with
  | nil => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  | cons _ _ => simp at h

private theorem bv64_sub_toNat (a b : Word) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  rw [BitVec.toNat_sub]
  have heq : 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_add_toNat (a b : Word) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem eval_bal_update_bounded (b_old b_new src dst amt k : Nat)
    (hBoldLt : b_old < 2 ^ 64) (hkLt : k < 8)
    (hNe : src ≠ dst)
    (hSubLe : src = k → amt ≤ b_old)
    (hAddLt : dst = k → b_old + amt < 2 ^ 64)
    (hNew : b_new = (b_old - if src = k then amt else 0) + if dst = k then amt else 0)
    (name : String) (oldE curE nextE : CanonEnv)
    (hOld : envLookup oldE name = some (.u64 b_old))
    (hNext : envLookup nextE name = some (.u64 b_new))
    (hSrc : envLookup curE "src" = some (.u64 src))
    (hDst : envLookup curE "dst" = some (.u64 dst))
    (hAmt : envLookup curE "amt" = some (.u64 amt))
    (fuel : Nat) :
    WrelaCore.Core.Canonical.evalExpr (fuel + 6) oldE curE nextE
      (.binOp .eq (.next name)
        (.binOp .add
          (.binOp .sub (.old name) (.ifE (.binOp .eq (.var "src") (.u64Lit k)) (.var "amt") (.u64Lit 0)))
          (.ifE (.binOp .eq (.var "dst") (.u64Lit k)) (.var "amt") (.u64Lit 0)))) =
    some (.bool true) := by
  have hkR : u64InRange k = true := by unfold u64InRange; simp; omega
  have h0R : u64InRange 0 = true := by decide
  simp only [WrelaCore.Core.Canonical.evalExpr, hOld, hNext, hSrc, hDst, hAmt, hkR, h0R]
  by_cases hs : src = k <;> by_cases hd : dst = k
  · exact absurd (hs.trans hd.symm) hNe
  · have hle := hSubLe hs
    have hBeqD : (dst == k) = false := beq_false_of_ne hd
    have hSubR : u64InRange (b_old - amt) = true := by unfold u64InRange; simp; omega
    simp [evalBinOp, evalValEq, hBeqD, hle, hSubR, hNew, hs, hd]
  · have hBeqS : (src == k) = false := beq_false_of_ne hs
    have hAddR : u64InRange (b_old + amt) = true := by unfold u64InRange; simp; have := hAddLt hd; omega
    simp [evalBinOp, evalValEq, hBeqS, hAddR, hNew, hs, hd]
  · have hBeqS : (src == k) = false := beq_false_of_ne hs
    have hBeqD : (dst == k) = false := beq_false_of_ne hd
    have hOldR : u64InRange b_old = true := by unfold u64InRange; simp; omega
    simp [evalBinOp, evalValEq, hBeqS, hBeqD, hOldR, hNew, hs, hd]

private theorem canon_accept_iff (b0 b1 b2 b3 b4 b5 b6 b7 src dst amt : Word)
    (hSum : b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat + b7.toNat = 2000) :
    let st := [b0, b1, b2, b3, b4, b5, b6, b7]
    let sEnv := mkLedgerEnv b0.toNat b1.toNat b2.toNat b3.toNat b4.toNat b5.toNat b6.toNat b7.toNat
    let pEnv := [("src", .u64 src.toNat), ("dst", .u64 dst.toNat), ("amt", .u64 amt.toNat)]
    evalProp sEnv (pEnv ++ sEnv) sEnv transferHandler.accept ↔ ledgerAccept st { src := src, dst := dst, amt := amt } := by
  intro st sEnv pEnv
  have hAcceptEq :
      evalProp sEnv (pEnv ++ sEnv) sEnv transferHandler.accept ↔
      (src.toNat < 8 ∧ dst.toNat < 8 ∧ src.toNat ≠ dst.toNat ∧
       amt.toNat ≤ (st.getD src.toNat 0#64).toNat) := by
    unfold evalProp transferHandler
    rw [show CANON_EVAL_FUEL = 256 from rfl]
    by_cases hsrc : src.toNat < 8
    · rcases (show src.toNat = 0 ∨ src.toNat = 1 ∨ src.toNat = 2 ∨ src.toNat = 3 ∨
                   src.toNat = 4 ∨ src.toNat = 5 ∨ src.toNat = 6 ∨ src.toNat = 7 by omega) with
        hs | hs | hs | hs | hs | hs | hs | hs <;>
      (simp [sEnv, pEnv, st, mkLedgerEnv, WrelaCore.Core.Canonical.evalExpr,
             envLookup, evalBinOp, evalValEq, u64InRange, hs]; try omega)
    · have hne0 : (src.toNat == 0) = false := beq_false_of_ne (by omega)
      have hne1 : (src.toNat == 1) = false := beq_false_of_ne (by omega)
      have hne2 : (src.toNat == 2) = false := beq_false_of_ne (by omega)
      have hne3 : (src.toNat == 3) = false := beq_false_of_ne (by omega)
      have hne4 : (src.toNat == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (src.toNat == 5) = false := beq_false_of_ne (by omega)
      have hne6 : (src.toNat == 6) = false := beq_false_of_ne (by omega)
      simp [sEnv, pEnv, st, mkLedgerEnv, WrelaCore.Core.Canonical.evalExpr,
            envLookup, evalBinOp, evalValEq, u64InRange, hsrc, hne0, hne1, hne2, hne3, hne4, hne5, hne6]
  rw [hAcceptEq]
  unfold ledgerAccept LEDGER_ACCOUNTS
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun heq => h3 (congrArg BitVec.toNat heq), h4, ?_⟩
    have hSrcLe : (st.getD src.toNat 0#64).toNat ≤ 2000 := by
      rcases (show src.toNat = 0 ∨ src.toNat = 1 ∨ src.toNat = 2 ∨ src.toNat = 3 ∨
                   src.toNat = 4 ∨ src.toNat = 5 ∨ src.toNat = 6 ∨ src.toNat = 7 by omega) with
        hs | hs | hs | hs | hs | hs | hs | hs <;> (rw [hs]; simp [st]; omega)
    have hDstLe : (st.getD dst.toNat 0#64).toNat ≤ 2000 := by
      rcases (show dst.toNat = 0 ∨ dst.toNat = 1 ∨ dst.toNat = 2 ∨ dst.toNat = 3 ∨
                   dst.toNat = 4 ∨ dst.toNat = 5 ∨ dst.toNat = 6 ∨ dst.toNat = 7 by omega) with
        hd | hd | hd | hd | hd | hd | hd | hd <;> (rw [hd]; simp [st]; omega)
    change (st.getD dst.toNat 0#64).toNat + amt.toNat < 2 ^ 64
    omega
  · rintro ⟨h1, h2, h3, h4, _⟩
    exact ⟨h1, h2, fun heq => h3 (BitVec.eq_of_toNat_eq heq), h4⟩

theorem candidate_total_correct_aux :
    WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame
      canonicalBehavior candidateWords candidateCostBound := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩,
    Nat.le_trans rv64CanonFundedLedgerWords_headroom (by decide),
    by decide, by decide, ?_, ?_⟩
  · intro h hh
    simp only [List.mem_singleton] at hh; subst hh
    refine ⟨by decide, fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl <;> rfl,
            fun ec hec => by simp at hec; subst hec; decide⟩
  · intro st hIdx hh a0 a1 a2 entropyTape seedOpstTape
    dsimp only
    intro hStLen hInv _
    have hh0 : hIdx = 0 := by simp at hh; omega
    subst hh0
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hStEq⟩ := list_len8_cases st hStLen
    subst hStEq
    have hSumPre : b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat + b7.toNat = 2000 := by
      have hi := hInv invExpr8 (by simp [invExpr8])
      exact (inv8_iff b0.toNat b1.toNat b2.toNat b3.toNat b4.toNat b5.toNat b6.toNat b7.toNat).mp hi
    let inp : LedgerInput := { src := a0, dst := a1, amt := a2 }
    -- Step 1: Reusable IR refinement from `WrelaIRToRv64.fundedLedgerCanonIR_eval_spec`
    obtain ⟨res, orig, hevalC, _, hStEqR, hRepEqR, hOutEqR, hEffEqR, hStepA⟩ :=
      fundedLedgerCanonIR_eval_spec [b0, b1, b2, b3, b4, b5, b6, b7] rfl inp
    -- Step 2: Reusable generic RV64IM lowering from `WrelaIRToRv64.compileIRToRv64Canon_simulates_unobs`
    obtain ⟨steps, ms', _, _, _, _, hStepN, hPc, ⟨hx10, hx11, hx12⟩, hOutW, hEffW, hEffBnd, _, hCost⟩ :=
      compileIRToRv64Canon_simulates_unobs fundedLedgerCanonIR fundedLedgerCanonIR_wf
        (Nat.le_trans rv64CanonFundedLedgerWords_headroom (by decide))
        (IRInput.ofMachine [b0, b1, b2, b3, b4, b5, b6, b7] 0#64 a0 a1 a2)
        (by unfold IRInput.ofMachine MAX_ARRAY_LEN; simp) rfl hevalC entropyTape seedOpstTape 8
    have hOutLen : orig.outWords.length = 8 := hStepA.1
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, hOutOrigEq⟩ := list_len8_cases orig.outWords hOutLen
    have hOutMem : readOutWordsAt standardFrame.outBase ms'.mem 8 = [v0, v1, v2, v3, v4, v5, v6, v7] := by
      change readOutWords ms'.mem fundedLedgerCanonIR.outWords = _
      rw [hOutW, hOutEqR, hOutOrigEq]
    have hx12Nat : (ms'.getReg .x12).toNat = res.effects.length := by
      rw [hx12, bv64_toNat_ofNat_lt (by unfold MAX_EFFECTS at hEffBnd; omega)]
    have hEffRead : readEffectsAt standardFrame.effectBase ms'.mem (ms'.getReg .x12).toNat = res.effects := by
      rw [hx12Nat]; exact hEffW
    rcases hStepA.2 with ⟨hAcc, hSrcUpd, hDstUpd, hOther, hDecOk, hOrigEff⟩ | ⟨hNotAcc, hStSame, hDecRej, hOrigEff⟩
    · -- Accepted transfer
      have hOrigSt1 : orig.status = 1#64 ∧ orig.reply = a2 := by
        unfold decodeLedgerOutcome at hDecOk
        by_cases h1 : orig.status = 1#64
        · simp [h1] at hDecOk; exact ⟨h1, hDecOk⟩
        · simp [h1] at hDecOk
      have hx10z : ms'.getReg .x10 = 0#64 := by rw [hx10, hStEqR, hOrigSt1.1]; rfl
      have hx11a : ms'.getReg .x11 = a2 := by rw [hx11, hRepEqR, hOrigSt1.2]
      have hResEff : res.effects = [{ tag := 0#64, arg0 := a0, arg1 := a1, arg2 := a2 }] := by
        rw [hEffEqR, hOrigEff]; rfl
      have hNeNat : a0.toNat ≠ a1.toNat := fun h => hAcc.2.2.1 (BitVec.eq_of_toNat_eq h)
      have hEach : ∀ k, k < 8 →
          ([v0, v1, v2, v3, v4, v5, v6, v7].getD k 0#64).toNat =
          (([b0, b1, b2, b3, b4, b5, b6, b7].getD k 0#64).toNat - if a0.toNat = k then a2.toNat else 0) +
          (if a1.toNat = k then a2.toNat else 0) := by
        intro k hk
        by_cases hs : a0.toNat = k
        · have hnd : a1.toNat ≠ k := fun hd => hNeNat (hs.trans hd.symm)
          simp only [hs, hnd, ↓reduceIte, Nat.add_zero]
          rw [← hs, ← hOutOrigEq, hSrcUpd, bv64_sub_toNat _ _ hAcc.2.2.2.1]
        · by_cases hd : a1.toNat = k
          · simp only [hs, hd, ↓reduceIte, Nat.sub_zero]
            rw [← hd, ← hOutOrigEq, hDstUpd, bv64_add_toNat _ _ hAcc.2.2.2.2]
          · simp only [hs, hd, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
            rw [← hOutOrigEq, hOther k hk (Ne.symm hs) (Ne.symm hd)]
      have hNewSum : v0.toNat + v1.toNat + v2.toNat + v3.toNat + v4.toNat + v5.toNat + v6.toNat + v7.toNat = 2000 := by
        have h0 := hEach 0 (by decide); have h1 := hEach 1 (by decide)
        have h2 := hEach 2 (by decide); have h3 := hEach 3 (by decide)
        have h4 := hEach 4 (by decide); have h5 := hEach 5 (by decide)
        have h6 := hEach 6 (by decide); have h7 := hEach 7 (by decide)
        simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at h0 h1 h2 h3 h4 h5 h6 h7
        have hSrcLt : a0.toNat < 8 := hAcc.1
        have hDstLt : a1.toNat < 8 := hAcc.2.1
        have hSrcOk : a2.toNat ≤ ([b0, b1, b2, b3, b4, b5, b6, b7].getD a0.toNat 0#64).toNat := hAcc.2.2.2.1
        rcases (show a0.toNat = 0 ∨ a0.toNat = 1 ∨ a0.toNat = 2 ∨ a0.toNat = 3 ∨
                     a0.toNat = 4 ∨ a0.toNat = 5 ∨ a0.toNat = 6 ∨ a0.toNat = 7 by omega) with
          hs | hs | hs | hs | hs | hs | hs | hs <;>
        (rw [hs] at hSrcOk; simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hSrcOk;
         rcases (show a1.toNat = 0 ∨ a1.toNat = 1 ∨ a1.toNat = 2 ∨ a1.toNat = 3 ∨
                      a1.toNat = 4 ∨ a1.toNat = 5 ∨ a1.toNat = 6 ∨ a1.toNat = 7 by omega) with
          hd | hd | hd | hd | hd | hd | hd | hd <;>
         (simp [hs, hd] at h0 h1 h2 h3 h4 h5 h6 h7 hNeNat ⊢; try omega))
      refine ⟨steps, ms', [("transferred", [.u64 a0.toNat, .u64 a1.toNat, .u64 a2.toNat])],
        hStepN, hPc, hCost, by rw [hx12Nat, hResEff]; simp [CANON_MAX_EFFECTS_PER_STEP],
        by rw [hEffRead, hResEff]; rfl, ?_, ?_⟩
      · intro invE hmem; simp only [List.mem_singleton] at hmem; subst hmem
        change evalProp _ _ _ invExpr8
        dsimp only [List.length]
        rw [hOutMem]
        exact (inv8_iff v0.toNat v1.toNat v2.toNat v3.toNat v4.toNat v5.toNat v6.toNat v7.toNat).mpr hNewSum
      · dsimp only [List.length]
        rw [hOutMem]
        simp only [hx10z, beq_self_eq_true, ↓reduceIte, hx11a, wordToCanonVal]
        refine ⟨transferHandler, by simp [transferHandler], rfl,
          [("src", .u64 a0.toNat), ("dst", .u64 a1.toNat), ("amt", .u64 a2.toNat)], rfl,
          fun f hf hnc => by simp at hf hnc; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hnc,
          (canon_accept_iff b0 b1 b2 b3 b4 b5 b6 b7 a0 a1 a2 hSumPre).mpr hAcc,
          rfl, ?_, ?_⟩
        · -- ensure
          unfold evalProp transferHandler; rw [show CANON_EVAL_FUEL = 256 from rfl]
          let oldE := mkLedgerEnv b0.toNat b1.toNat b2.toNat b3.toNat b4.toNat b5.toNat b6.toNat b7.toNat
          let nextE := mkLedgerEnv v0.toNat v1.toNat v2.toNat v3.toNat v4.toNat v5.toNat v6.toNat v7.toNat
          let curE := envBind ([("src", .u64 a0.toNat), ("dst", .u64 a1.toNat), ("amt", .u64 a2.toNat)] ++ oldE) "result" (.u64 a2.toNat)
          have hSubK : ∀ k, a0.toNat = k → a2.toNat ≤ ([b0, b1, b2, b3, b4, b5, b6, b7].getD k 0#64).toNat := by
            intro k hk; rw [← hk]; exact hAcc.2.2.2.1
          have hAddK : ∀ k, a1.toNat = k → ([b0, b1, b2, b3, b4, b5, b6, b7].getD k 0#64).toNat + a2.toNat < 2 ^ 64 := by
            intro k hk; rw [← hk]; exact hAcc.2.2.2.2
          have hu0 := eval_bal_update_bounded b0.toNat v0.toNat a0.toNat a1.toNat a2.toNat 0 b0.isLt (by decide) hNeNat (hSubK 0) (hAddK 0) (hEach 0 (by decide)) "bal0" oldE curE nextE rfl rfl rfl rfl rfl 248
          have hu1 := eval_bal_update_bounded b1.toNat v1.toNat a0.toNat a1.toNat a2.toNat 1 b1.isLt (by decide) hNeNat (hSubK 1) (hAddK 1) (hEach 1 (by decide)) "bal1" oldE curE nextE rfl rfl rfl rfl rfl 247
          have hu2 := eval_bal_update_bounded b2.toNat v2.toNat a0.toNat a1.toNat a2.toNat 2 b2.isLt (by decide) hNeNat (hSubK 2) (hAddK 2) (hEach 2 (by decide)) "bal2" oldE curE nextE rfl rfl rfl rfl rfl 246
          have hu3 := eval_bal_update_bounded b3.toNat v3.toNat a0.toNat a1.toNat a2.toNat 3 b3.isLt (by decide) hNeNat (hSubK 3) (hAddK 3) (hEach 3 (by decide)) "bal3" oldE curE nextE rfl rfl rfl rfl rfl 245
          have hu4 := eval_bal_update_bounded b4.toNat v4.toNat a0.toNat a1.toNat a2.toNat 4 b4.isLt (by decide) hNeNat (hSubK 4) (hAddK 4) (hEach 4 (by decide)) "bal4" oldE curE nextE rfl rfl rfl rfl rfl 244
          have hu5 := eval_bal_update_bounded b5.toNat v5.toNat a0.toNat a1.toNat a2.toNat 5 b5.isLt (by decide) hNeNat (hSubK 5) (hAddK 5) (hEach 5 (by decide)) "bal5" oldE curE nextE rfl rfl rfl rfl rfl 243
          have hu6 := eval_bal_update_bounded b6.toNat v6.toNat a0.toNat a1.toNat a2.toNat 6 b6.isLt (by decide) hNeNat (hSubK 6) (hAddK 6) (hEach 6 (by decide)) "bal6" oldE curE nextE rfl rfl rfl rfl rfl 242
          have hu7 := eval_bal_update_bounded b7.toNat v7.toNat a0.toNat a1.toNat a2.toNat 7 b7.isLt (by decide) hNeNat (hSubK 7) (hAddK 7) (hEach 7 (by decide)) "bal7" oldE curE nextE rfl rfl rfl rfl rfl 242
          have hStepAnd : ∀ (f : Nat) (e1 e2 : CanonExpr),
              WrelaCore.Core.Canonical.evalExpr f oldE curE nextE e1 = some (.bool true) →
              WrelaCore.Core.Canonical.evalExpr f oldE curE nextE e2 = some (.bool true) →
              WrelaCore.Core.Canonical.evalExpr (f + 1) oldE curE nextE (.binOp .and e1 e2) = some (.bool true) := by
            intro f e1 e2 h1 h2; simp only [WrelaCore.Core.Canonical.evalExpr, h1, h2, evalBinOp]; rfl
          have hResEq : WrelaCore.Core.Canonical.evalExpr 255 oldE curE nextE
              (.binOp .eq (.var "result") (.var "amt")) = some (.bool true) := by
            simp [curE, oldE, WrelaCore.Core.Canonical.evalExpr, envBind, envLookup, evalBinOp, evalValEq]
          exact hStepAnd 255 _ _ hResEq
            (hStepAnd 254 _ _ hu0
              (hStepAnd 253 _ _ hu1
                (hStepAnd 252 _ _ hu2
                  (hStepAnd 251 _ _ hu3
                    (hStepAnd 250 _ _ hu4
                      (hStepAnd 249 _ _ hu5
                        (hStepAnd 248 _ _ hu6 hu7)))))))
        · -- conserves
          intro ce hce; simp only [List.mem_singleton] at hce; subst hce
          exact ⟨.u64 2000,
            eval_sum8_gen 248 b0.toNat b1.toNat b2.toNat b3.toNat b4.toNat b5.toNat b6.toNat b7.toNat hSumPre,
            eval_sum8_gen 248 v0.toNat v1.toNat v2.toNat v3.toNat v4.toNat v5.toNat v6.toNat v7.toNat hNewSum⟩
    · -- Rejected transfer
      have hOrigSt0 : orig.status ≠ 1#64 := by
        unfold decodeLedgerOutcome at hDecRej
        intro h1; simp [h1] at hDecRej
      have hx10one : ms'.getReg .x10 = 1#64 := by
        rw [hx10, hStEqR, beq_false_of_ne hOrigSt0]; rfl
      have hResEff : res.effects = [] := by rw [hEffEqR, hOrigEff]; rfl
      have hOutSame : [v0, v1, v2, v3, v4, v5, v6, v7] = [b0, b1, b2, b3, b4, b5, b6, b7] :=
        hOutOrigEq.symm.trans hStSame
      refine ⟨steps, ms', [], hStepN, hPc, hCost, by rw [hx12Nat, hResEff]; decide,
        by rw [hEffRead, hResEff]; rfl, ?_, ?_⟩
      · dsimp only [List.length]; rw [hOutMem, hOutSame]; exact hInv
      · dsimp only [List.length]; rw [hOutMem, hOutSame]
        simp only [hx10one, show (1#64 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte, wordToCanonVal]
        refine ⟨transferHandler, by simp [transferHandler], rfl,
          [("src", .u64 a0.toNat), ("dst", .u64 a1.toNat), ("amt", .u64 a2.toNat)], rfl,
          fun _ _ _ => rfl,
          fun hA => hNotAcc ((canon_accept_iff b0 b1 b2 b3 b4 b5 b6 b7 a0 a1 a2 hSumPre).mp hA),
          rfl, rfl⟩

theorem candidate_budget_ok_aux :
    WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy
      candidateWords candidateCostBound 8 8 := by
  refine ⟨rfl, by decide, rfl, by decide, ⟨by decide, by decide, by decide, by decide⟩,
          by decide, by decide, by decide, by decide, by decide,
          fun h hh => by simp at hh; subst hh; decide, ?_, ?_⟩
  · intro n _ _
    simp [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
          CanonStepBudget.toAxisBound, ceilDiv, canonicalDeploy, candidate_cost_exact]
  · intro kv hkv; cases hkv

theorem spec_non_vacuous_aux :
    WrelaCore.Core.Canonical.NonVacuous canonicalBehavior := by
  let sInit := mkLedgerEnv 1000 500 250 100 50 50 25 25
  let sNext := mkLedgerEnv 900 600 250 100 50 50 25 25
  have hInit : (toTransitionContract canonicalBehavior).init sInit := by
    refine ⟨rfl, fun sf hsf => ?_⟩
    simp at hsf
    rcases hsf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  have hReach0 : Reachable (toTransitionContract canonicalBehavior) sInit :=
    ⟨sInit, hInit, ReachableFrom.refl sInit⟩
  have hDomOk : (toTransitionContract canonicalBehavior).dom sInit ("transfer", [.u64 0, .u64 1, .u64 100]) :=
    ⟨transferHandler, by simp [transferHandler], rfl, [("src", .u64 0), ("dst", .u64 1), ("amt", .u64 100)], rfl, rfl⟩
  have hAccOk : (toTransitionContract canonicalBehavior).accept sInit ("transfer", [.u64 0, .u64 1, .u64 100]) :=
    ⟨transferHandler, by simp [transferHandler], rfl, [("src", .u64 0), ("dst", .u64 1), ("amt", .u64 100)], rfl, rfl⟩
  have hStepOk : (toTransitionContract canonicalBehavior).step sInit ("transfer", [.u64 0, .u64 1, .u64 100])
      sNext (.ok (.u64 100)) [("transferred", [.u64 0, .u64 1, .u64 100])] :=
    ⟨transferHandler, by simp [transferHandler], rfl, [("src", .u64 0), ("dst", .u64 1), ("amt", .u64 100)], rfl,
      fun f hf hnc => by simp at hf hnc; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hnc,
      rfl, rfl, rfl,
      fun ce hce => by simp only [List.mem_singleton] at hce; subst hce; exact ⟨.u64 2000, rfl, rfl⟩⟩
  have hDomRej : (toTransitionContract canonicalBehavior).dom sInit ("transfer", [.u64 0, .u64 0, .u64 10]) :=
    ⟨transferHandler, by simp [transferHandler], rfl, [("src", .u64 0), ("dst", .u64 0), ("amt", .u64 10)], rfl, rfl⟩
  have hNotAccRej : ¬ (toTransitionContract canonicalBehavior).accept sInit ("transfer", [.u64 0, .u64 0, .u64 10]) := by
    rintro ⟨h', hh', _, pEnv, hp, hEv⟩
    simp at hh'; subst hh'
    have hpEq : pEnv = [("src", .u64 0), ("dst", .u64 0), ("amt", .u64 10)] := by
      simp [bindParams] at hp; exact hp.symm
    subst hpEq; cases hEv
  have hStepRej : (toTransitionContract canonicalBehavior).step sInit ("transfer", [.u64 0, .u64 0, .u64 10])
      sInit (.reject (.u64 1)) [] :=
    ⟨transferHandler, by simp [transferHandler], rfl, [("src", .u64 0), ("dst", .u64 0), ("amt", .u64 10)], rfl,
      fun _ _ _ => rfl, fun hE => (by cases hE), rfl, rfl⟩
  refine ⟨⟨sInit, hInit⟩,
    ⟨sInit, ("transfer", [.u64 0, .u64 1, .u64 100]), sNext, .u64 100,
      [("transferred", [.u64 0, .u64 1, .u64 100])], hReach0, hDomOk, hAccOk, hStepOk⟩,
    fun _ => ⟨sInit, ("transfer", [.u64 0, .u64 0, .u64 10]), sInit, .u64 1, [],
      hReach0, hDomRej, hNotAccRej, hStepRej⟩⟩

end IRFundedLedgerProof

theorem candidate_total_correct :
  WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound :=
  candidate_total_correct_aux

theorem candidate_budget_ok :
  WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 8 8 :=
  candidate_budget_ok_aux

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior :=
  spec_non_vacuous_aux
