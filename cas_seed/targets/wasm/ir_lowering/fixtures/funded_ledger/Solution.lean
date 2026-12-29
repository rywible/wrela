/-
  IR-backed 6-kernel `wasm_int` proof for `cas_seed/targets/wasm/ir_lowering/fixtures/funded_ledger/spec.wrela`.
  Imports `WrelaIR`, `WrelaIRSpecLib`, and `WrelaIRToWasm` from `.cas/heads/prooflib`
  and proves `TotalCorrectWasmCanon`, `WithinBudgetWasmCanon`, and `NonVacuous` against
  the EXACT SAME canonical `BehaviorId` as the RV64IM proof!

  Zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`, zero floats.
-/
import WrelaCore.Core.Canonical
import WrelaTargets.Isa.WasmTarget
import WrelaIR
import WrelaIRSpecLib
import WrelaIRToWasm

open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical
open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmTarget
open WrelaIR
open WrelaIRSpecLib
open WrelaIRToWasm

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.transition { name := "funded_ledger", states := [{ durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "bal0", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "bal1", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 500) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "bal2", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 250) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "bal3", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 100) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "bal4", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 50) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "bal5", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 50) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "bal6", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 25) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "bal7", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 25) }], handlers := [{ name := "transfer", params := [{ name := "src", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "dst", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "amt", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 8)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "dst") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 8)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ne (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.var "dst")) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.var "bal0")) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.var "bal1")) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.var "bal2")) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 3)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.var "bal3")) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.var "bal4")) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 5)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.var "bal5")) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 6)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.var "bal6")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.var "bal7")))))))))))), changes := ["bal0", "bal1", "bal2", "bal3", "bal4", "bal5", "bal6", "bal7"], emits := [{ name := "transferred", args := [(WrelaCore.Core.Canonical.CanonExpr.var "src"), (WrelaCore.Core.Canonical.CanonExpr.var "dst"), (WrelaCore.Core.Canonical.CanonExpr.var "amt")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "amt")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bal0") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.old "bal0") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "dst") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bal1") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.old "bal1") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "dst") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bal2") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.old "bal2") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "dst") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bal3") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.old "bal3") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 3)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "dst") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 3)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bal4") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.old "bal4") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "dst") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bal5") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.old "bal5") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 5)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "dst") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 5)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bal6") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.old "bal6") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 6)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "dst") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 6)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bal7") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.old "bal7") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 7)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "dst") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 7)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))))))))))) }], invariants := [(WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "bal0") (WrelaCore.Core.Canonical.CanonExpr.var "bal1")) (WrelaCore.Core.Canonical.CanonExpr.var "bal2")) (WrelaCore.Core.Canonical.CanonExpr.var "bal3")) (WrelaCore.Core.Canonical.CanonExpr.var "bal4")) (WrelaCore.Core.Canonical.CanonExpr.var "bal5")) (WrelaCore.Core.Canonical.CanonExpr.var "bal6")) (WrelaCore.Core.Canonical.CanonExpr.var "bal7")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2000))], conserves := [(WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "bal0") (WrelaCore.Core.Canonical.CanonExpr.var "bal1")) (WrelaCore.Core.Canonical.CanonExpr.var "bal2")) (WrelaCore.Core.Canonical.CanonExpr.var "bal3")) (WrelaCore.Core.Canonical.CanonExpr.var "bal4")) (WrelaCore.Core.Canonical.CanonExpr.var "bal5")) (WrelaCore.Core.Canonical.CanonExpr.var "bal6")) (WrelaCore.Core.Canonical.CanonExpr.var "bal7"))], releases := [] }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "wasm_int", stepBudget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 32768 }, maxEffects := 1, maxMemBytes := 2359296, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

def candidateContract : WrelaTargets.Isa.WasmTarget.WasmAppContract :=
  { profile        := .wasm_int_private
    layout         := WrelaTargets.Isa.WasmTarget.standardPrivateLayout
    entryName      := "handle_frame"
    entrySig       := .i32PairToI32
    expectedDigest := some
      [ 0x2f, 0x7c, 0x6a, 0xa1, 0x71, 0x73, 0xe0, 0xd9, 0x8e, 0xb6, 0xa8, 0x3e, 0x70, 0x5a, 0x13, 0xf0
      , 0xcb, 0xe5, 0xe5, 0x8e, 0xc5, 0x98, 0x66, 0xfe, 0x65, 0x74, 0xb8, 0x1d, 0x5f, 0x99, 0x63, 0x99 ]
    fuelLimit      := 19404
    costBound      := { alu := 13873, mem := 3150, branch := 2126, mulDiv := 0, call := 1 } }

def candidateBytes : List UInt8 :=
  List.append [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x10, 0x02, 0x60, 0x05, 0x7e, 0x7e, 0x7e
  , 0x7e, 0x7e, 0x01, 0x7e, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x03, 0x02, 0x00, 0x01, 0x05
  , 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02
  , 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01
  , 0x0a, 0x97, 0x06, 0x02 ]
  (List.append [ 0xb2, 0x03, 0x02, 0x0c, 0x7e, 0x01, 0x7f, 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x42
  , 0x08, 0x21, 0x07, 0x42, 0x00, 0x21, 0x08, 0x20, 0x08, 0x20, 0x07, 0x54, 0xad, 0x21, 0x09 ]
  (List.append [ 0x03, 0x40, 0x20, 0x09, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x08, 0xa7, 0x41, 0x03, 0x74, 0x29
  , 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x0a, 0x20, 0x08, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0a, 0x37
  , 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x08, 0x20, 0x06, 0x7c, 0x21, 0x08, 0x20, 0x08, 0x20, 0x07
  , 0x54, 0xad, 0x21, 0x09, 0x0c, 0x01, 0x0b, 0x0b ]
  (List.append [ 0x20, 0x01, 0x20, 0x05, 0x51, 0xad, 0x21, 0x0e, 0x20, 0x02, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0f
  , 0x20, 0x0e, 0x20, 0x0f, 0x83, 0x21, 0x0e, 0x20, 0x03, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0f, 0x20
  , 0x0e, 0x20, 0x0f, 0x83, 0x21, 0x0e, 0x20, 0x02, 0x20, 0x03, 0x52, 0xad, 0x21, 0x0f, 0x20, 0x0e
  , 0x20, 0x0f, 0x83, 0x21, 0x0e ]
  (List.append [ 0x20, 0x0e, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x02, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80
  , 0xc0, 0x84, 0x01, 0x21, 0x0a, 0x20, 0x03, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84
  , 0x01, 0x21, 0x0b, 0x20, 0x0a, 0x20, 0x04, 0x7d, 0x21, 0x0c, 0x20, 0x0b, 0x20, 0x04, 0x7c, 0x21
  , 0x0d, 0x20, 0x0a, 0x20, 0x04, 0x5a, 0xad, 0x21, 0x0e, 0x20, 0x0d, 0x20, 0x0b, 0x5a, 0xad, 0x21
  , 0x0f, 0x20, 0x0e, 0x20, 0x0f, 0x83, 0x21, 0x0e, 0x20, 0x0e, 0x42, 0x00, 0x52, 0x04, 0x40 ]
  (List.append [ 0x20, 0x02, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0c, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x03
  , 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0d, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01 ]
  (List.append [ 0x20, 0x10, 0xa7, 0x41, 0x05, 0x74, 0x22, 0x11, 0x20, 0x05, 0x37, 0x03, 0x80, 0xc0, 0x85, 0x01
  , 0x20, 0x11, 0x20, 0x02, 0x37, 0x03, 0x88, 0xc0, 0x85, 0x01, 0x20, 0x11, 0x20, 0x03, 0x37, 0x03
  , 0x90, 0xc0, 0x85, 0x01, 0x20, 0x11, 0x20, 0x04, 0x37, 0x03, 0x98, 0xc0, 0x85, 0x01, 0x20, 0x10
  , 0x42, 0x01, 0x7c, 0x21, 0x10, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41
  , 0x80, 0x80, 0x87, 0x01, 0x20, 0x04, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10
  , 0x37, 0x03, 0x10, 0x20, 0x04, 0x0f ]
  (List.append [ 0x05, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01
  , 0x20, 0x06, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20
  , 0x06, 0x0f, 0x0b, 0x05, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80
  , 0x80, 0x87, 0x01, 0x20, 0x06, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37
  , 0x03, 0x10, 0x20, 0x06, 0x0f, 0x0b ]
  (List.append [ 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42
  , 0x00, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x42, 0x00
  , 0x0b ]
  (List.append [ 0xe0, 0x02, 0x02, 0x02, 0x7f, 0x03, 0x7e, 0x20, 0x00, 0x41, 0x01, 0x49, 0x04, 0x40, 0x41, 0x7f
  , 0x0f, 0x0b, 0x20, 0x00, 0x41, 0x01, 0x4b, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x01, 0x41
  , 0x07, 0x71, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x20, 0x01, 0x41, 0x18, 0x4b
  , 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b ]
  (List.append [ 0x20, 0x01, 0x41, 0x08, 0x4f, 0x04, 0x40, 0x41, 0x00, 0x29, 0x03, 0x80, 0x40, 0x21, 0x04, 0x0b
  , 0x20, 0x01, 0x41, 0x10, 0x4f, 0x04, 0x40, 0x41, 0x08, 0x29, 0x03, 0x80, 0x40, 0x21, 0x05, 0x0b
  , 0x20, 0x01, 0x41, 0x18, 0x4f, 0x04, 0x40, 0x41, 0x10, 0x29, 0x03, 0x80, 0x40, 0x21, 0x06, 0x0b ]
  (List.append [ 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x49, 0x04, 0x40, 0x20
  , 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80
  , 0x80, 0x85, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0x80, 0x86, 0x01, 0x20, 0x02, 0x41
  , 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
  (List.append [ 0x41, 0xc0, 0x00, 0x21, 0x03, 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49
  , 0x04, 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03, 0x80, 0x20, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01
  , 0x20, 0x02, 0x41, 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
  (List.append [ 0x42, 0x08, 0x20, 0x00, 0x41, 0x01, 0x6b, 0xad, 0x20, 0x04, 0x20, 0x05, 0x20, 0x06, 0x10, 0x00
  , 0x1a, 0x41, 0x00, 0x29, 0x03, 0x80, 0x80, 0x87, 0x01, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b ]
  (List.append [ 0x41, 0xc0, 0x00, 0x21, 0x03, 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49
  , 0x04, 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x37, 0x03, 0x80, 0x20
  , 0x20, 0x02, 0x41, 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
  ([ 0x41, 0x00, 0x41, 0x00, 0x29, 0x03, 0x88, 0x80, 0x87, 0x01, 0x37, 0x03, 0x80, 0x80, 0x41, 0x41
  , 0x00, 0x29, 0x03, 0x90, 0x80, 0x87, 0x01, 0xa7, 0x41, 0x05, 0x74, 0x21, 0x03, 0x41, 0x00, 0x21
  , 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49, 0x04, 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03
  , 0x80, 0xc0, 0x85, 0x01, 0x37, 0x03, 0x80, 0xc0, 0x81, 0x01, 0x20, 0x02, 0x41, 0x08, 0x6a, 0x21
  , 0x02, 0x0c, 0x01, 0x0b, 0x0b, 0x20, 0x03, 0x41, 0x18, 0x74, 0x41, 0x08, 0x72, 0x0b ])))))))))))))))

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 13873 }
    mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 3150 }
    branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2127 }
    mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_bytes_exact :
  candidateBytes =
    List.append [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x10, 0x02, 0x60, 0x05, 0x7e, 0x7e, 0x7e
    , 0x7e, 0x7e, 0x01, 0x7e, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x03, 0x02, 0x00, 0x01, 0x05
    , 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02
    , 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01
    , 0x0a, 0x97, 0x06, 0x02 ]
    (List.append [ 0xb2, 0x03, 0x02, 0x0c, 0x7e, 0x01, 0x7f, 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x42
    , 0x08, 0x21, 0x07, 0x42, 0x00, 0x21, 0x08, 0x20, 0x08, 0x20, 0x07, 0x54, 0xad, 0x21, 0x09 ]
    (List.append [ 0x03, 0x40, 0x20, 0x09, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x08, 0xa7, 0x41, 0x03, 0x74, 0x29
    , 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x0a, 0x20, 0x08, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0a, 0x37
    , 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x08, 0x20, 0x06, 0x7c, 0x21, 0x08, 0x20, 0x08, 0x20, 0x07
    , 0x54, 0xad, 0x21, 0x09, 0x0c, 0x01, 0x0b, 0x0b ]
    (List.append [ 0x20, 0x01, 0x20, 0x05, 0x51, 0xad, 0x21, 0x0e, 0x20, 0x02, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0f
    , 0x20, 0x0e, 0x20, 0x0f, 0x83, 0x21, 0x0e, 0x20, 0x03, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0f, 0x20
    , 0x0e, 0x20, 0x0f, 0x83, 0x21, 0x0e, 0x20, 0x02, 0x20, 0x03, 0x52, 0xad, 0x21, 0x0f, 0x20, 0x0e
    , 0x20, 0x0f, 0x83, 0x21, 0x0e ]
    (List.append [ 0x20, 0x0e, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x02, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80
    , 0xc0, 0x84, 0x01, 0x21, 0x0a, 0x20, 0x03, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84
    , 0x01, 0x21, 0x0b, 0x20, 0x0a, 0x20, 0x04, 0x7d, 0x21, 0x0c, 0x20, 0x0b, 0x20, 0x04, 0x7c, 0x21
    , 0x0d, 0x20, 0x0a, 0x20, 0x04, 0x5a, 0xad, 0x21, 0x0e, 0x20, 0x0d, 0x20, 0x0b, 0x5a, 0xad, 0x21
    , 0x0f, 0x20, 0x0e, 0x20, 0x0f, 0x83, 0x21, 0x0e, 0x20, 0x0e, 0x42, 0x00, 0x52, 0x04, 0x40 ]
    (List.append [ 0x20, 0x02, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0c, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x03
    , 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0d, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01 ]
    (List.append [ 0x20, 0x10, 0xa7, 0x41, 0x05, 0x74, 0x22, 0x11, 0x20, 0x05, 0x37, 0x03, 0x80, 0xc0, 0x85, 0x01
    , 0x20, 0x11, 0x20, 0x02, 0x37, 0x03, 0x88, 0xc0, 0x85, 0x01, 0x20, 0x11, 0x20, 0x03, 0x37, 0x03
    , 0x90, 0xc0, 0x85, 0x01, 0x20, 0x11, 0x20, 0x04, 0x37, 0x03, 0x98, 0xc0, 0x85, 0x01, 0x20, 0x10
    , 0x42, 0x01, 0x7c, 0x21, 0x10, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41
    , 0x80, 0x80, 0x87, 0x01, 0x20, 0x04, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10
    , 0x37, 0x03, 0x10, 0x20, 0x04, 0x0f ]
    (List.append [ 0x05, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01
    , 0x20, 0x06, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20
    , 0x06, 0x0f, 0x0b, 0x05, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80
    , 0x80, 0x87, 0x01, 0x20, 0x06, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37
    , 0x03, 0x10, 0x20, 0x06, 0x0f, 0x0b ]
    (List.append [ 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42
    , 0x00, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x42, 0x00
    , 0x0b ]
    (List.append [ 0xe0, 0x02, 0x02, 0x02, 0x7f, 0x03, 0x7e, 0x20, 0x00, 0x41, 0x01, 0x49, 0x04, 0x40, 0x41, 0x7f
    , 0x0f, 0x0b, 0x20, 0x00, 0x41, 0x01, 0x4b, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x01, 0x41
    , 0x07, 0x71, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x20, 0x01, 0x41, 0x18, 0x4b
    , 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b ]
    (List.append [ 0x20, 0x01, 0x41, 0x08, 0x4f, 0x04, 0x40, 0x41, 0x00, 0x29, 0x03, 0x80, 0x40, 0x21, 0x04, 0x0b
    , 0x20, 0x01, 0x41, 0x10, 0x4f, 0x04, 0x40, 0x41, 0x08, 0x29, 0x03, 0x80, 0x40, 0x21, 0x05, 0x0b
    , 0x20, 0x01, 0x41, 0x18, 0x4f, 0x04, 0x40, 0x41, 0x10, 0x29, 0x03, 0x80, 0x40, 0x21, 0x06, 0x0b ]
    (List.append [ 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x49, 0x04, 0x40, 0x20
    , 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80
    , 0x80, 0x85, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0x80, 0x86, 0x01, 0x20, 0x02, 0x41
    , 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
    (List.append [ 0x41, 0xc0, 0x00, 0x21, 0x03, 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49
    , 0x04, 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03, 0x80, 0x20, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01
    , 0x20, 0x02, 0x41, 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
    (List.append [ 0x42, 0x08, 0x20, 0x00, 0x41, 0x01, 0x6b, 0xad, 0x20, 0x04, 0x20, 0x05, 0x20, 0x06, 0x10, 0x00
    , 0x1a, 0x41, 0x00, 0x29, 0x03, 0x80, 0x80, 0x87, 0x01, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b ]
    (List.append [ 0x41, 0xc0, 0x00, 0x21, 0x03, 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49
    , 0x04, 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x37, 0x03, 0x80, 0x20
    , 0x20, 0x02, 0x41, 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
    ([ 0x41, 0x00, 0x41, 0x00, 0x29, 0x03, 0x88, 0x80, 0x87, 0x01, 0x37, 0x03, 0x80, 0x80, 0x41, 0x41
    , 0x00, 0x29, 0x03, 0x90, 0x80, 0x87, 0x01, 0xa7, 0x41, 0x05, 0x74, 0x21, 0x03, 0x41, 0x00, 0x21
    , 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49, 0x04, 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03
    , 0x80, 0xc0, 0x85, 0x01, 0x37, 0x03, 0x80, 0xc0, 0x81, 0x01, 0x20, 0x02, 0x41, 0x08, 0x6a, 0x21
    , 0x02, 0x0c, 0x01, 0x0b, 0x0b, 0x20, 0x03, 0x41, 0x18, 0x74, 0x41, 0x08, 0x72, 0x0b ]))))))))))))))) :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 13873 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 3150 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2127 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section IRWasmFundedLedgerProof

private def expSha256 : List UInt8 :=
  [ 0x2f, 0x7c, 0x6a, 0xa1, 0x71, 0x73, 0xe0, 0xd9, 0x8e, 0xb6, 0xa8, 0x3e, 0x70, 0x5a, 0x13, 0xf0
      , 0xcb, 0xe5, 0xe5, 0x8e, 0xc5, 0x98, 0x66, 0xfe, 0x65, 0x74, 0xb8, 0x1d, 0x5f, 0x99, 0x63, 0x99 ]

private def bHdr : List UInt8 := [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x10, 0x02, 0x60, 0x05, 0x7e, 0x7e, 0x7e
  , 0x7e, 0x7e, 0x01, 0x7e, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x03, 0x02, 0x00, 0x01, 0x05
  , 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02
  , 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01
  , 0x0a, 0x97, 0x06, 0x02 ]
private def bF0_0 : List UInt8 := [ 0xb2, 0x03, 0x02, 0x0c, 0x7e, 0x01, 0x7f, 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x42
  , 0x08, 0x21, 0x07, 0x42, 0x00, 0x21, 0x08, 0x20, 0x08, 0x20, 0x07, 0x54, 0xad, 0x21, 0x09 ]
private def bF0_1 : List UInt8 := [ 0x03, 0x40, 0x20, 0x09, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x08, 0xa7, 0x41, 0x03, 0x74, 0x29
  , 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x0a, 0x20, 0x08, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0a, 0x37
  , 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x08, 0x20, 0x06, 0x7c, 0x21, 0x08, 0x20, 0x08, 0x20, 0x07
  , 0x54, 0xad, 0x21, 0x09, 0x0c, 0x01, 0x0b, 0x0b ]
private def bF0_2 : List UInt8 := [ 0x20, 0x01, 0x20, 0x05, 0x51, 0xad, 0x21, 0x0e, 0x20, 0x02, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0f
  , 0x20, 0x0e, 0x20, 0x0f, 0x83, 0x21, 0x0e, 0x20, 0x03, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0f, 0x20
  , 0x0e, 0x20, 0x0f, 0x83, 0x21, 0x0e, 0x20, 0x02, 0x20, 0x03, 0x52, 0xad, 0x21, 0x0f, 0x20, 0x0e
  , 0x20, 0x0f, 0x83, 0x21, 0x0e ]
private def bF0_3 : List UInt8 := [ 0x20, 0x0e, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x02, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80
  , 0xc0, 0x84, 0x01, 0x21, 0x0a, 0x20, 0x03, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84
  , 0x01, 0x21, 0x0b, 0x20, 0x0a, 0x20, 0x04, 0x7d, 0x21, 0x0c, 0x20, 0x0b, 0x20, 0x04, 0x7c, 0x21
  , 0x0d, 0x20, 0x0a, 0x20, 0x04, 0x5a, 0xad, 0x21, 0x0e, 0x20, 0x0d, 0x20, 0x0b, 0x5a, 0xad, 0x21
  , 0x0f, 0x20, 0x0e, 0x20, 0x0f, 0x83, 0x21, 0x0e, 0x20, 0x0e, 0x42, 0x00, 0x52, 0x04, 0x40 ]
private def bF0_4 : List UInt8 := [ 0x20, 0x02, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0c, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x03
  , 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0d, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01 ]
private def bF0_5 : List UInt8 := [ 0x20, 0x10, 0xa7, 0x41, 0x05, 0x74, 0x22, 0x11, 0x20, 0x05, 0x37, 0x03, 0x80, 0xc0, 0x85, 0x01
  , 0x20, 0x11, 0x20, 0x02, 0x37, 0x03, 0x88, 0xc0, 0x85, 0x01, 0x20, 0x11, 0x20, 0x03, 0x37, 0x03
  , 0x90, 0xc0, 0x85, 0x01, 0x20, 0x11, 0x20, 0x04, 0x37, 0x03, 0x98, 0xc0, 0x85, 0x01, 0x20, 0x10
  , 0x42, 0x01, 0x7c, 0x21, 0x10, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41
  , 0x80, 0x80, 0x87, 0x01, 0x20, 0x04, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10
  , 0x37, 0x03, 0x10, 0x20, 0x04, 0x0f ]
private def bF0_6 : List UInt8 := [ 0x05, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01
  , 0x20, 0x06, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20
  , 0x06, 0x0f, 0x0b, 0x05, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80
  , 0x80, 0x87, 0x01, 0x20, 0x06, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37
  , 0x03, 0x10, 0x20, 0x06, 0x0f, 0x0b ]
private def bF0_7 : List UInt8 := [ 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42
  , 0x00, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x42, 0x00
  , 0x0b ]
private def bF1_0 : List UInt8 := [ 0xe0, 0x02, 0x02, 0x02, 0x7f, 0x03, 0x7e, 0x20, 0x00, 0x41, 0x01, 0x49, 0x04, 0x40, 0x41, 0x7f
  , 0x0f, 0x0b, 0x20, 0x00, 0x41, 0x01, 0x4b, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x01, 0x41
  , 0x07, 0x71, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x20, 0x01, 0x41, 0x18, 0x4b
  , 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b ]
private def bF1_1 : List UInt8 := [ 0x20, 0x01, 0x41, 0x08, 0x4f, 0x04, 0x40, 0x41, 0x00, 0x29, 0x03, 0x80, 0x40, 0x21, 0x04, 0x0b
  , 0x20, 0x01, 0x41, 0x10, 0x4f, 0x04, 0x40, 0x41, 0x08, 0x29, 0x03, 0x80, 0x40, 0x21, 0x05, 0x0b
  , 0x20, 0x01, 0x41, 0x18, 0x4f, 0x04, 0x40, 0x41, 0x10, 0x29, 0x03, 0x80, 0x40, 0x21, 0x06, 0x0b ]
private def bF1_2 : List UInt8 := [ 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x49, 0x04, 0x40, 0x20
  , 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80
  , 0x80, 0x85, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0x80, 0x86, 0x01, 0x20, 0x02, 0x41
  , 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
private def bF1_3 : List UInt8 := [ 0x41, 0xc0, 0x00, 0x21, 0x03, 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49
  , 0x04, 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03, 0x80, 0x20, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01
  , 0x20, 0x02, 0x41, 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
private def bF1_4 : List UInt8 := [ 0x42, 0x08, 0x20, 0x00, 0x41, 0x01, 0x6b, 0xad, 0x20, 0x04, 0x20, 0x05, 0x20, 0x06, 0x10, 0x00
  , 0x1a, 0x41, 0x00, 0x29, 0x03, 0x80, 0x80, 0x87, 0x01, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b ]
private def bF1_5 : List UInt8 := [ 0x41, 0xc0, 0x00, 0x21, 0x03, 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49
  , 0x04, 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x37, 0x03, 0x80, 0x20
  , 0x20, 0x02, 0x41, 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
private def bF1_6 : List UInt8 := [ 0x41, 0x00, 0x41, 0x00, 0x29, 0x03, 0x88, 0x80, 0x87, 0x01, 0x37, 0x03, 0x80, 0x80, 0x41, 0x41
  , 0x00, 0x29, 0x03, 0x90, 0x80, 0x87, 0x01, 0xa7, 0x41, 0x05, 0x74, 0x21, 0x03, 0x41, 0x00, 0x21
  , 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49, 0x04, 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03
  , 0x80, 0xc0, 0x85, 0x01, 0x37, 0x03, 0x80, 0xc0, 0x81, 0x01, 0x20, 0x02, 0x41, 0x08, 0x6a, 0x21
  , 0x02, 0x0c, 0x01, 0x0b, 0x0b, 0x20, 0x03, 0x41, 0x18, 0x74, 0x41, 0x08, 0x72, 0x0b ]

private noncomputable def dropSeq : Nat → IRStmt → IRStmt
  | 0, s => s | n + 1, .seq _ t => dropSeq n t | _ + 1, s => s
private noncomputable def takeSeq : Nat → IRStmt → IRStmt
  | 0, _ => .nop | 1, .seq a _ => a | n + 1, .seq a b => .seq a (takeSeq n b) | _, s => s
private noncomputable def ifT : IRStmt → IRStmt | .ifThenElse _ t _ => t | s => s
private noncomputable def ifE : IRStmt → IRStmt | .ifThenElse _ _ e => e | s => s

private noncomputable def lS0 : IRStmt := takeSeq 5 fundedLedgerCanonIR.body
private noncomputable def lS1 : IRStmt := takeSeq 1 (dropSeq 5 fundedLedgerCanonIR.body)
private noncomputable def lS2 : IRStmt := takeSeq 7 (dropSeq 6 fundedLedgerCanonIR.body)
private noncomputable def lIf : IRStmt := dropSeq 13 fundedLedgerCanonIR.body
private noncomputable def lT  : IRStmt := ifT lIf
private noncomputable def lE  : IRStmt := ifE lIf
private noncomputable def lTpre : IRStmt := takeSeq 7 lT
private noncomputable def lTif  : IRStmt := dropSeq 7 lT
private noncomputable def lTT   : IRStmt := ifT lTif
private noncomputable def lTE   : IRStmt := ifE lTif
private noncomputable def lTTa  : IRStmt := takeSeq 2 lTT
private noncomputable def lTTb  : IRStmt := dropSeq 2 lTT

private theorem h_l0 : encodeU32Leb 434 ++ encodeVec encodeLocalDecl (compileFuncBody fundedLedgerCanonIR).locals ++
    encodeInstrs (compileStmt .machine lS0) = bF0_0 := by
  simp only [lS0, takeSeq, fundedLedgerCanonIR, fundedLedgerIR, remapEffectTag, IRStmt.seqList,
    compileStmt, compileBinOp, encodeInstrs_append_eq]
  rfl

private theorem h_l1 : encodeInstrs (compileStmt .machine lS1) = bF0_1 := by
  simp only [lS1, takeSeq, dropSeq, fundedLedgerCanonIR, fundedLedgerIR, remapEffectTag, IRStmt.seqList,
    compileStmt, compileBinOp]
  rfl

private theorem h_l2 : encodeInstrs (compileStmt .machine lS2) = bF0_2 := by
  simp only [lS2, takeSeq, dropSeq, fundedLedgerCanonIR, fundedLedgerIR, remapEffectTag, IRStmt.seqList,
    compileStmt, compileBinOp, encodeInstrs_append_eq]
  rfl

private theorem h_l3 :
    encodeInstrs [.local_get 14, .i64_const 0#64, .i64_ne] ++ [0x04, 0x40] ++
    encodeInstrs (compileStmt .machine lTpre) ++
    encodeInstrs [.local_get 14, .i64_const 0#64, .i64_ne] ++ [0x04, 0x40] = bF0_3 := by
  simp only [lTpre, lT, lIf, takeSeq, dropSeq, ifT, fundedLedgerCanonIR, fundedLedgerIR,
    remapEffectTag, IRStmt.seqList, compileStmt, compileBinOp, encodeInstrs_append_eq]
  rfl

private theorem h_l4 : encodeInstrs (compileStmt .machine lTTa) = bF0_4 := by
  simp only [lTTa, lTT, lTif, lT, lIf, takeSeq, dropSeq, ifT, fundedLedgerCanonIR, fundedLedgerIR,
    remapEffectTag, IRStmt.seqList, compileStmt, encodeInstrs_append_eq]
  rfl

private theorem h_l5 : encodeInstrs (compileStmt .machine lTTb) = bF0_5 := by
  simp only [lTTb, lTT, lTif, lT, lIf, dropSeq, ifT, fundedLedgerCanonIR, fundedLedgerIR,
    remapEffectTag, IRStmt.seqList, compileStmt, encodeInstrs_append_eq]
  rfl

private theorem h_l6 :
    [0x05] ++ encodeInstrs (compileStmt .machine lTE) ++ [0x0b, 0x05] ++
    encodeInstrs (compileStmt .machine lE) ++ [0x0b] = bF0_6 := by
  simp only [lTE, lE, lTif, lT, lIf, dropSeq, ifT, ifE, fundedLedgerCanonIR, fundedLedgerIR,
    remapEffectTag, IRStmt.seqList, compileStmt]
  rfl

private theorem h_l7 : encodeInstrs compileEpilogue ++ [0x0b] = bF0_7 := rfl

private theorem h_f0_bytes :
    encodeFuncBody (compileFuncBody fundedLedgerCanonIR) =
      bF0_0 ++ bF0_1 ++ bF0_2 ++ bF0_3 ++ bF0_4 ++ bF0_5 ++ bF0_6 ++ bF0_7 := by
  have hstmt : compileStmt .machine fundedLedgerCanonIR.body =
      compileStmt .machine lS0 ++ compileStmt .machine lS1 ++ compileStmt .machine lS2 ++
      [.local_get 14, .i64_const 0#64, .i64_ne,
       .if_ .empty
         (compileStmt .machine lTpre ++
          [.local_get 14, .i64_const 0#64, .i64_ne,
           .if_ .empty (compileStmt .machine lTTa ++ compileStmt .machine lTTb)
             (some (compileStmt .machine lTE))])
         (some (compileStmt .machine lE))] := by
    have hsplit : fundedLedgerCanonIR.body =
        .seq (.assignConst 5 0#64) (.seq (.assignConst 6 1#64) (.seq (.assignConst 7 8#64)
          (.seq (.assignConst 8 0#64) (.seq (.assignBinOp 9 .ult 8 7)
            (.seq lS1 (.seq (.assignBinOp 14 .eq 1 5) (.seq (.assignBinOp 15 .ult 2 7)
              (.seq (.assignBinOp 14 .bitAnd 14 15) (.seq (.assignBinOp 15 .ult 3 7)
                (.seq (.assignBinOp 14 .bitAnd 14 15) (.seq (.assignBinOp 15 .ne 2 3)
                  (.seq (.assignBinOp 14 .bitAnd 14 15) (.ifThenElse 14 lT lE))))))))))))) := rfl
    have hTsp : lT =
        .seq (.loadWord 10 .inBuf 2) (.seq (.loadWord 11 .inBuf 3)
          (.seq (.assignBinOp 12 .sub 10 4) (.seq (.assignBinOp 13 .add 11 4)
            (.seq (.assignBinOp 14 .uge 10 4) (.seq (.assignBinOp 15 .uge 13 11)
              (.seq (.assignBinOp 14 .bitAnd 14 15) (.ifThenElse 14 lTT lTE))))))) := rfl
    have hTTsp : lTT = .seq (.storeWord .outBuf 2 12) (.seq (.storeWord .outBuf 3 13) lTTb) := rfl
    have hS0sp : lS0 = .seq (.assignConst 5 0#64) (.seq (.assignConst 6 1#64) (.seq (.assignConst 7 8#64)
        (.seq (.assignConst 8 0#64) (.assignBinOp 9 .ult 8 7)))) := rfl
    have hS2sp : lS2 = .seq (.assignBinOp 14 .eq 1 5) (.seq (.assignBinOp 15 .ult 2 7)
        (.seq (.assignBinOp 14 .bitAnd 14 15) (.seq (.assignBinOp 15 .ult 3 7)
          (.seq (.assignBinOp 14 .bitAnd 14 15) (.seq (.assignBinOp 15 .ne 2 3)
            (.assignBinOp 14 .bitAnd 14 15)))))) := rfl
    have hTpreSp : lTpre = .seq (.loadWord 10 .inBuf 2) (.seq (.loadWord 11 .inBuf 3)
        (.seq (.assignBinOp 12 .sub 10 4) (.seq (.assignBinOp 13 .add 11 4)
          (.seq (.assignBinOp 14 .uge 10 4) (.seq (.assignBinOp 15 .uge 13 11)
            (.assignBinOp 14 .bitAnd 14 15)))))) := rfl
    have hTTaSp : lTTa = .seq (.storeWord .outBuf 2 12) (.storeWord .outBuf 3 13) := rfl
    rw [hsplit, hTsp, hTTsp, hS0sp, hS2sp, hTpreSp, hTTaSp]
    simp only [compileStmt, List.append_assoc]
  have hpay : encodeFuncBodyPayload (compileFuncBody fundedLedgerCanonIR) =
      encodeVec encodeLocalDecl (compileFuncBody fundedLedgerCanonIR).locals ++
        encodeInstrs (compileStmt .machine lS0) ++
        bF0_1 ++ bF0_2 ++ bF0_3 ++ bF0_4 ++ bF0_5 ++ bF0_6 ++ bF0_7 := by
    unfold encodeFuncBodyPayload compileFuncBody compileProgBody
    rw [show fundedLedgerCanonIR.mode = .machine from rfl, hstmt]
    simp only [encodeInstrs_append_eq]
    have hifEnc :
        encodeInstrs
          [.local_get 14, .i64_const 0#64, .i64_ne,
           .if_ .empty
             (compileStmt .machine lTpre ++
              [.local_get 14, .i64_const 0#64, .i64_ne,
               .if_ .empty (compileStmt .machine lTTa ++ compileStmt .machine lTTb)
                 (some (compileStmt .machine lTE))])
             (some (compileStmt .machine lE))] =
        bF0_3 ++ bF0_4 ++ bF0_5 ++ bF0_6 := by
      have hsplit1 :
          ([.local_get 14, .i64_const 0#64, .i64_ne,
           .if_ .empty
             (compileStmt .machine lTpre ++
              [.local_get 14, .i64_const 0#64, .i64_ne,
               .if_ .empty (compileStmt .machine lTTa ++ compileStmt .machine lTTb)
                 (some (compileStmt .machine lTE))])
             (some (compileStmt .machine lE))] : List Instr) =
          ([.local_get 14, .i64_const 0#64, .i64_ne] : List Instr) ++
          [.if_ .empty
             (compileStmt .machine lTpre ++
              (([.local_get 14, .i64_const 0#64, .i64_ne] : List Instr) ++
               [.if_ .empty (compileStmt .machine lTTa ++ compileStmt .machine lTTb)
                 (some (compileStmt .machine lTE))]))
             (some (compileStmt .machine lE))] := rfl
      rw [hsplit1]
      simp only [encodeInstrs_append_eq, encodeInstrs, encodeInstr, encodeBlockType, List.append_nil]
      simp only [h_l4, h_l5]
      rw [← h_l3, ← h_l6]
      simp only [encodeInstrs, encodeInstr, List.append_nil, List.cons_append, List.nil_append, List.append_assoc]
    rw [h_l1, h_l2, hifEnc]
    simp only [List.append_assoc, ← h_l7]
  have hlen : (encodeFuncBodyPayload (compileFuncBody fundedLedgerCanonIR)).length = 434 := by
    rw [hpay]
    have hl0 : (encodeVec encodeLocalDecl (compileFuncBody fundedLedgerCanonIR).locals ++
        encodeInstrs (compileStmt .machine lS0)).length = 29 := by
      simp only [lS0, takeSeq, fundedLedgerCanonIR, fundedLedgerIR, remapEffectTag, IRStmt.seqList,
        compileStmt, compileBinOp, encodeInstrs_append_eq, List.length_append]
      rfl
    simp only [List.length_append] at hl0 ⊢
    rw [show (encodeVec encodeLocalDecl (compileFuncBody fundedLedgerCanonIR).locals).length +
          (encodeInstrs (compileStmt .machine lS0)).length = 29 from hl0]
    rfl
  unfold encodeFuncBody; dsimp only
  rw [hlen, hpay]
  simp only [← List.append_assoc, h_l0]


private theorem h_f1_bytes :
    encodeFuncBody (compileMachineHandleFrame 8 1) =
      bF1_0 ++ bF1_1 ++ bF1_2 ++ bF1_3 ++ bF1_4 ++ bF1_5 ++ bF1_6 := by
  let p1 : List Instr :=
    [ .local_get 0, .i32_const 1#32, .i32_lt_u, .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
    , .local_get 0, .i32_const (BitVec.ofNat 32 1), .i32_gt_u, .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
    , .local_get 1, .i32_const 7#32, .i32_and, .i32_const 0#32, .i32_ne, .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
    , .local_get 1, .i32_const 24#32, .i32_gt_u, .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none ]
  let p2 : List Instr :=
    [ .local_get 1, .i32_const 8#32, .i32_ge_u, .if_ .empty [.i32_const 0#32, .i64_load (i64MemArg CANON_INPUT_BASE), .local_set 4] none
    , .local_get 1, .i32_const 16#32, .i32_ge_u, .if_ .empty [.i32_const 8#32, .i64_load (i64MemArg CANON_INPUT_BASE), .local_set 5] none
    , .local_get 1, .i32_const 24#32, .i32_ge_u, .if_ .empty [.i32_const 16#32, .i64_load (i64MemArg CANON_INPUT_BASE), .local_set 6] none ]
  let p4 : List Instr := [ .i32_const (BitVec.ofNat 32 (8 * 8)), .local_set 3 ] ++ copyWordsLoop CANON_STATE_BASE WASM_IN_BASE 3
  let p5 : List Instr :=
    [ .i64_const (BitVec.ofNat 64 8)
    , .local_get 0, .i32_const 1#32, .i32_sub, .i64_extend_i32_u
    , .local_get 4, .local_get 5, .local_get 6
    , .call 0, .drop
    , .i32_const 0#32, .i64_load (i64MemArg WASM_RET_BASE), .i64_eqz
    , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none ]
  let p6 : List Instr := [ .i32_const (BitVec.ofNat 32 (8 * 8)), .local_set 3 ] ++ copyWordsLoop WASM_OUT_BASE CANON_STATE_BASE 3
  let p7 : List Instr :=
    [ .i32_const 0#32, .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 8))
    , .i64_store (i64MemArg CANON_OUTPUT_BASE)
    , .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 16))
    , .i32_wrap_i64, .i32_const 5#32, .i32_shl, .local_set 3 ]
    ++ copyWordsLoop WASM_EFFECT_BASE CANON_EFFECT_BASE 3
    ++ [ .local_get 3, .i32_const 24#32, .i32_shl, .i32_const 8#32, .i32_or ]
  have h1 : encodeU32Leb 352 ++ encodeVec encodeLocalDecl (compileMachineHandleFrame 8 1).locals ++ encodeInstrs p1 = bF1_0 := rfl
  have h2 : encodeInstrs p2 = bF1_1 := rfl
  have h3 : encodeInstrs zeroIrScratchLoop = bF1_2 := rfl
  have h4 : encodeInstrs p4 = bF1_3 := rfl
  have h5 : encodeInstrs p5 = bF1_4 := rfl
  have h6 : encodeInstrs p6 = bF1_5 := rfl
  have h7 : encodeInstrs p7 ++ [0x0b] = bF1_6 := rfl
  have hbody : (compileMachineHandleFrame 8 1).body =
      p1 ++ p2 ++ zeroIrScratchLoop ++ p4 ++ p5 ++ p6 ++ p7 := by
    simp [compileMachineHandleFrame, p1, p2, p4, p5, p6, p7, List.append_assoc]
  have hpay : encodeFuncBodyPayload (compileMachineHandleFrame 8 1) =
      encodeVec encodeLocalDecl (compileMachineHandleFrame 8 1).locals ++
        encodeInstrs p1 ++ bF1_1 ++ bF1_2 ++ bF1_3 ++ bF1_4 ++ bF1_5 ++ bF1_6 := by
    unfold encodeFuncBodyPayload
    rw [hbody]
    simp only [encodeInstrs_append_eq, List.append_assoc, h2, h3, h4, h5, h6, h7]
  have hlen : (encodeFuncBodyPayload (compileMachineHandleFrame 8 1)).length = 352 := by
    rw [hpay]
    have hl1 : (encodeVec encodeLocalDecl (compileMachineHandleFrame 8 1).locals ++ encodeInstrs p1).length = 52 := rfl
    simp only [List.length_append] at hl1 ⊢
    rw [show (encodeVec encodeLocalDecl (compileMachineHandleFrame 8 1).locals).length + (encodeInstrs p1).length = 52 from hl1]
    rfl
  unfold encodeFuncBody; dsimp only
  rw [hlen, hpay]
  simp only [← List.append_assoc, h1]


private theorem candidateBytes_eq_compiled :
    candidateBytes = wasmCanonFundedLedgerBytes := by
  unfold wasmCanonFundedLedgerBytes encodeModule encodeCodeSec
  rw [encodeExportSec_canon wasmCanonFundedLedgerMod rfl]
  simp only [wasmCanonFundedLedgerMod, compileIRToWasmCanonMachine, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, encodeSection, encodeVec, List.length_cons, List.length_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, h_f0_bytes, h_f1_bytes]
  have hLenCode : (encodeU32Leb (0 + 1 + 1) ++
      (bF0_0 ++ bF0_1 ++ bF0_2 ++ bF0_3 ++ bF0_4 ++ bF0_5 ++ bF0_6 ++ bF0_7 ++
       (bF1_0 ++ bF1_1 ++ bF1_2 ++ bF1_3 ++ bF1_4 ++ bF1_5 ++ bF1_6))).length = 791 := by
    simp only [List.length_append]; rfl
  rw [hLenCode]
  have hHdrEq :
      WASM_MAGIC ++ WASM_VERSION ++
        encodeTypeSec { types := [wrelaEntryType, WrelaIRToWasm.handleFrameType], funcs := [0, 1],
                        memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
                        exports := [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }],
                        codes := [compileFuncBody fundedLedgerCanonIR, compileMachineHandleFrame 8 1] } ++
        encodeFuncSec { types := [wrelaEntryType, WrelaIRToWasm.handleFrameType], funcs := [0, 1],
                        memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
                        exports := [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }],
                        codes := [compileFuncBody fundedLedgerCanonIR, compileMachineHandleFrame 8 1] } ++
        encodeMemSec { types := [wrelaEntryType, WrelaIRToWasm.handleFrameType], funcs := [0, 1],
                       memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
                       exports := [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }],
                       codes := [compileFuncBody fundedLedgerCanonIR, compileMachineHandleFrame 8 1] } ++
        [0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00,
         0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01] ++
        ([0x0a] ++ encodeU32Leb 791 ++ encodeU32Leb (0 + 1 + 1)) = bHdr := rfl
  change List.append bHdr (List.append bF0_0 (List.append bF0_1 (List.append bF0_2 (List.append bF0_3 (List.append bF0_4 (List.append bF0_5 (List.append bF0_6 (List.append bF0_7 (List.append bF1_0 (List.append bF1_1 (List.append bF1_2 (List.append bF1_3 (List.append bF1_4 (List.append bF1_5 (bF1_6))))))))))))))) = _
  simp only [List.append_eq, ← List.append_assoc] at hHdrEq ⊢
  rw [hHdrEq]

private theorem h_fuel_eq : candidateContract.fuelLimit = canonMachineFuel fundedLedgerCanonIR 8 1 := rfl
private theorem h_cost_eq : candidateContract.costBound = canonMachineCostVec fundedLedgerCanonIR 8 1 := rfl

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

private theorem list_len8_cases (st : List U64) (h : st.length = 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, st = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  rcases st with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h
  cases rest with
  | nil => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  | cons _ _ => simp at h

private theorem bv64_sub_toNat (a b : U64) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  rw [BitVec.toNat_sub]
  have heq : 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_add_toNat (a b : U64) (h : a.toNat + b.toNat < 2 ^ 64) :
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

private theorem canon_accept_iff (b0 b1 b2 b3 b4 b5 b6 b7 src dst amt : U64)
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

private theorem evalWhileFuel_halted_status (f : IRState → IRStepResult)
    (hf : ∀ st r, f st = .halted r → r.status = 1#64 ∨ r.status = 0#64) :
    ∀ (n : Nat) (c : Slot) (st : IRState) (r : IRHalted),
      evalWhileFuel f n c st = .halted r → r.status = 1#64 ∨ r.status = 0#64
  | 0, c, st, r, h => by unfold evalWhileFuel at h; split at h <;> cases h
  | n + 1, c, st, r, h => by
      unfold evalWhileFuel at h
      split at h
      · cases hb : f st with
        | fault => simp [hb] at h
        | halted r0 => simp [hb] at h; subst h; exact hf st r0 hb
        | cont st1 => simp [hb] at h; exact evalWhileFuel_halted_status f hf n c st1 r h
      · cases h

private theorem evalIRStmt_halted_status (mode : IRMode) :
    ∀ (s : IRStmt) (st : IRState) (r : IRHalted),
      evalIRStmt mode s st = .halted r → r.status = 1#64 ∨ r.status = 0#64
  | .nop, _, _, h => by cases h
  | .seq a b, st, r, h => by
      unfold evalIRStmt at h
      cases ha : evalIRStmt mode a st with
      | fault => simp [ha] at h
      | halted r0 => simp [ha] at h; subst h; exact evalIRStmt_halted_status mode a st r0 ha
      | cont st1 => simp [ha] at h; exact evalIRStmt_halted_status mode b st1 r h
  | .assignConst _ _, _, _, h => by cases h
  | .assignMov _ _, _, _, h => by cases h
  | .assignBinOp _ _ _ _, _, _, h => by unfold evalIRStmt at h; split at h <;> cases h
  | .select _ _ _ _, _, _, h => by cases h
  | .loadWord _ _ _, _, _, h => by unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | .storeWord _ _ _, _, _, h => by unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | .emitEffect _ _ _ _, _, _, h => by unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | .ifThenElse _ t e, st, r, h => by
      unfold evalIRStmt at h; split at h
      · exact evalIRStmt_halted_status mode t st r h
      · exact evalIRStmt_halted_status mode e st r h
  | .whileLoop b c body, st, r, h =>
      evalWhileFuel_halted_status (evalIRStmt mode body) (evalIRStmt_halted_status mode body) b c st r h
  | .returnOk _, _, _, h => by cases mode <;> (cases h; exact Or.inl rfl)
  | .returnReject _, _, _, h => by cases mode <;> (cases h; exact Or.inr rfl)

private theorem evalIRProg_status_binary (prog : IRProg) (inp : IRInput) {res : IRResult}
    (h : evalIRProg prog inp = some res) : res.status = 1#64 ∨ res.status = 0#64 := by
  unfold evalIRProg at h
  cases hs : evalIRStmt prog.mode prog.body (initIRState inp) with
  | fault => simp [hs] at h
  | cont _ => simp [hs] at h; subst h; exact Or.inr rfl
  | halted r => simp [hs] at h; subst h; exact evalIRStmt_halted_status prog.mode prog.body (initIRState inp) r hs

private theorem validate_ok :
    validatePrivateApp candidateContract candidateBytes (some expSha256) =
      .ok ⟨wasmCanonFundedLedgerMod⟩ := by
  rw [candidateBytes_eq_compiled]
  exact wasmCanonFundedLedger_validatePrivateApp candidateContract expSha256 rfl rfl rfl rfl rfl

theorem candidate_total_correct_aux :
    TotalCorrectWasmCanon canonicalBehavior canonicalDeploy candidateContract
      candidateBytes candidateCostBound 8 8 (some expSha256) := by
  refine ⟨expSha256, rfl, by decide, rfl, ⟨wasmCanonFundedLedgerMod⟩, validate_ok,
          rfl, rfl, ⟨by decide, by decide, by decide, by decide⟩, by decide, ?_, ?_⟩
  · intro kv hkv; cases hkv
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro sf hsf; simp at hsf
    rcases hsf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro h hh; simp at hh; subst hh
    refine ⟨by decide, fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl <;> rfl,
            rfl, fun ec hec => by simp at hec; subst hec; decide⟩
  · intro stWords hIdx hh argWords entropyBytes initMem h hStLen hArgLen hPg hSz hEnt sEnv argVals hInv _
    have hh0 : hIdx = 0 := by simp at hh; omega
    subst hh0
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hStEq⟩ := list_len8_cases stWords hStLen
    subst hStEq
    rcases argWords with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, restA⟩⟩⟩ <;> simp [h] at hArgLen
    cases restA with
    | cons _ _ => simp at hArgLen
    | nil =>
      have hSumPre : b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat + b7.toNat = 2000 := by
        have hi := hInv invExpr8 (by simp [invExpr8])
        exact (inv8_iff b0.toNat b1.toNat b2.toNat b3.toNat b4.toNat b5.toNat b6.toNat b7.toNat).mp hi
      let inp : LedgerInput := { src := a0, dst := a1, amt := a2 }
      obtain ⟨res, orig, hevalC, _, hStEqR, hRepEqR, hOutEqR, hEffEqR, hStepA⟩ :=
        fundedLedgerCanonIR_eval_spec [b0, b1, b2, b3, b4, b5, b6, b7] rfl inp
      have hOutLen : orig.outWords.length = 8 := hStepA.1
      obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, hOutOrigEq⟩ := list_len8_cases orig.outWords hOutLen
      have hResEffLe : res.effects.length ≤ 1 := by
        rcases hStepA.2 with ⟨_, _, _, _, _, hOE⟩ | ⟨_, _, _, hOE⟩ <;> simp [hEffEqR, hOE]
      obtain ⟨finalMem, cost, hexec, _, hFSz, hCostLe, hSec, hRejPost, hAccPost⟩ :=
        compileIRToWasmCanonMachine_simulates fundedLedgerCanonIR fundedLedgerCanonIR_wf 8 1
          (by decide) rfl (by decide) (by decide)
          [b0, b1, b2, b3, b4, b5, b6, b7] rfl 0 (by decide)
          [a0, a1, a2] (Nat.le_refl 3) entropyBytes hEnt initMem hPg hSz
          (by simpa [inp] using hevalC) 1 (by decide) hResEffLe
      have hCostWithin : wasmCostWithinBound cost candidateCostBound 8 :=
        wasmCostWithinBound_of_le (h_cost_eq ▸ hCostLe) (by
          unfold wasmCostWithinBound wasmCostToCoreCostVec
          simp [candidateContract, candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv,
                WrelaCore.Isa.Rv64.CostVec.le])
      rcases hStepA.2 with ⟨hAcc, hSrcUpd, hDstUpd, hOther, hDecOk, hOrigEff⟩ | ⟨hNotAcc, hStSame, hDecRej, hOrigEff⟩
      · -- Accepted transfer
        have hOrigSt1 : orig.status = 1#64 ∧ orig.reply = a2 := by
          unfold decodeLedgerOutcome at hDecOk
          by_cases h1 : orig.status = 1#64
          · simp [h1] at hDecOk; exact ⟨h1, hDecOk⟩
          · simp [h1] at hDecOk
        have hResStNe0 : res.status ≠ 0#64 := by rw [hStEqR, hOrigSt1.1]; decide
        have hResRep : res.reply = a2 := hRepEqR.trans hOrigSt1.2
        have hResEff : res.effects = [{ tag := 0#64, arg0 := a0, arg1 := a1, arg2 := a2 }] := by
          rw [hEffEqR, hOrigEff]; rfl
        have hResEffLen : res.effects.length = 1 := by rw [hResEff]; rfl
        obtain ⟨hUnp, hStRead, hOutRead, hEffRead⟩ := hAccPost hResStNe0
        have hRetEq : (if res.status = 0#64 then 0xFFFFFFFF#32 else (BitVec.ofNat 32 (res.effects.length * 32) <<< 24) ||| 8#32) =
            ((BitVec.ofNat 32 (1 * 32) <<< 24) ||| 8#32) := by
          simp [hResStNe0, hResEffLen]
        have hNeNat : a0.toNat ≠ a1.toNat := fun hne => hAcc.2.2.1 (BitVec.eq_of_toNat_eq hne)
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
        refine ⟨(BitVec.ofNat 32 (1 * 32) <<< 24) ||| 8#32, finalMem, cost,
          .ok (wordToCanonVal a2), [v0, v1, v2, v3, v4, v5, v6, v7],
          [("transferred", [.u64 a0.toNat, .u64 a1.toNat, .u64 a2.toNat])],
          ?_, hFSz, h_cost_eq ▸ hCostLe, hCostWithin, by decide, by decide, by decide, by decide,
          ?_, ?_, ?_, ?_, ?_, hSec⟩
        · rw [h_fuel_eq]; rw [hRetEq] at hexec; simpa [candidateContract, wasmCanonFundedLedgerMod] using hexec
        · rw [show candidateContract.layout = standardPrivateLayout from rfl, hStRead, hOutEqR, hOutOrigEq]
          exact decodeWordsLE_encodeWordsLE [v0, v1, v2, v3, v4, v5, v6, v7]
        · change decodeWasmScalarOutcome _ (readBytes finalMem standardPrivateLayout.outputRegion.base 8) = _
          rw [hOutRead, hResRep]
          exact decodeWasmScalarOutcome_accept_eff 1 (by decide) a2
        · change decodeWasmEffects? h.emits (readBytes finalMem standardPrivateLayout.effectRegion.base 32) = _
          rw [show (32 : Nat) = res.effects.length * 32 from by rw [hResEffLen], hEffRead, hResEff]
          exact decodeWasmEffects_single_3 { name := "transferred", args := [.var "src", .var "dst", .var "amt"] } rfl a0 a1 a2
        · intro invE hmem; simp only [List.mem_singleton] at hmem; subst hmem
          exact (inv8_iff v0.toNat v1.toNat v2.toNat v3.toNat v4.toNat v5.toNat v6.toNat v7.toNat).mpr hNewSum
        · refine ⟨transferHandler, by simp [transferHandler], rfl,
            [("src", .u64 a0.toNat), ("dst", .u64 a1.toNat), ("amt", .u64 a2.toNat)], rfl,
            fun f hf hnc => by simp at hf hnc; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hnc,
            (canon_accept_iff b0 b1 b2 b3 b4 b5 b6 b7 a0 a1 a2 hSumPre).mpr hAcc,
            rfl, ?_, ?_⟩
          · unfold evalProp transferHandler; rw [show CANON_EVAL_FUEL = 256 from rfl]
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
              (hStepAnd 254 _ _ hu0 (hStepAnd 253 _ _ hu1 (hStepAnd 252 _ _ hu2
                (hStepAnd 251 _ _ hu3 (hStepAnd 250 _ _ hu4 (hStepAnd 249 _ _ hu5 (hStepAnd 248 _ _ hu6 hu7)))))))
          · intro ce hce; simp only [List.mem_singleton] at hce; subst hce
            exact ⟨.u64 2000,
              eval_sum8_gen 248 b0.toNat b1.toNat b2.toNat b3.toNat b4.toNat b5.toNat b6.toNat b7.toNat hSumPre,
              eval_sum8_gen 248 v0.toNat v1.toNat v2.toNat v3.toNat v4.toNat v5.toNat v6.toNat v7.toNat hNewSum⟩
      · -- Rejected transfer
        have hResSt0 : res.status = 0#64 := by
          unfold decodeLedgerOutcome at hDecRej
          have hne1 : orig.status ≠ 1#64 := fun h1 => by simp [h1] at hDecRej
          rcases evalIRProg_status_binary fundedLedgerCanonIR _ hevalC with h1 | h0
          · exact absurd (hStEqR.symm.trans h1) hne1
          · exact h0
        have hStRead := hRejPost hResSt0
        have hRetEq : (if res.status = 0#64 then 0xFFFFFFFF#32 else (BitVec.ofNat 32 (res.effects.length * 32) <<< 24) ||| 8#32) = 0xFFFFFFFF#32 := by
          simp [hResSt0]
        refine ⟨0xFFFFFFFF#32, finalMem, cost,
          .reject (wordToCanonVal (BitVec.ofNat 64 (0xFFFFFFFF#32 : BitVec 32).toNat)),
          [b0, b1, b2, b3, b4, b5, b6, b7], [],
          ?_, hFSz, h_cost_eq ▸ hCostLe, hCostWithin, by decide, by decide, by decide, by decide,
          ?_, ?_, ?_, hInv, ?_, hSec⟩
        · rw [h_fuel_eq]; rw [hRetEq] at hexec; simpa [candidateContract, wasmCanonFundedLedgerMod] using hexec
        · rw [show candidateContract.layout = standardPrivateLayout from rfl, hStRead]
          exact decodeWordsLE_encodeWordsLE [b0, b1, b2, b3, b4, b5, b6, b7]
        · exact decodeWasmScalarOutcome_reject _
        · exact decodeWasmEffects_empty _
        · refine ⟨transferHandler, by simp [transferHandler], rfl,
            [("src", .u64 a0.toNat), ("dst", .u64 a1.toNat), ("amt", .u64 a2.toNat)], rfl,
            fun _ _ _ => rfl,
            fun hA => hNotAcc ((canon_accept_iff b0 b1 b2 b3 b4 b5 b6 b7 a0 a1 a2 hSumPre).mp hA),
            rfl, rfl⟩
  · -- Unconditional Two-Run Secret Noninterference
    intro stWords hIdx hh argWords entropyBytes mem1 mem2 h hStLen hArgLen hPg1 hSz1 hPg2 hSz2 _ hEnt _ _ _ _ stateBytes inputBytes m1 m2 ret1 f1 c1 ret2 f2 c2 h1 h2
    have hh0 : hIdx = 0 := by simp at hh; omega
    subst hh0
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hStEq⟩ := list_len8_cases stWords hStLen
    subst hStEq
    rcases argWords with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, restA⟩⟩⟩ <;> simp [h] at hArgLen
    cases restA with
    | cons _ _ => simp at hArgLen
    | nil =>
      let inp : LedgerInput := { src := a0, dst := a1, amt := a2 }
      obtain ⟨res, _, hevalC, _, _, _, _, hEffEqR, hStepA⟩ :=
        fundedLedgerCanonIR_eval_spec [b0, b1, b2, b3, b4, b5, b6, b7] rfl inp
      have hResEffLe : res.effects.length ≤ 1 := by
        rcases hStepA.2 with ⟨_, _, _, _, _, hOE⟩ | ⟨_, _, _, hOE⟩ <;> simp [hEffEqR, hOE]
      dsimp only [stateBytes, inputBytes, m1, m2] at h1 h2
      rw [h_fuel_eq] at h1 h2
      exact compileIRToWasmCanonMachine_secret_ni fundedLedgerCanonIR fundedLedgerCanonIR_wf 8 1
        (by decide) rfl (by decide) (by decide)
        [b0, b1, b2, b3, b4, b5, b6, b7] rfl 0 (by decide)
        [a0, a1, a2] (Nat.le_refl 3) entropyBytes hEnt mem1 mem2 hPg1 hSz1 hPg2 hSz2
        (by simpa [inp] using hevalC) 1 (by decide) hResEffLe ret1 f1 c1 ret2 f2 c2
        (by simpa [candidateContract, wasmCanonFundedLedgerMod] using h1)
        (by simpa [candidateContract, wasmCanonFundedLedgerMod] using h2)

theorem candidate_budget_ok_aux :
    WithinBudgetWasmCanon canonicalBehavior canonicalDeploy candidateContract
      candidateCostBound 8 8 := by
  refine ⟨rfl, rfl, rfl, rfl, standardPrivateLayout_valid, by decide,
          ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide,
          fun h hh => by simp at hh; subst hh; decide, ?_, fun kv hkv => by cases hkv⟩
  intro n _ _
  refine ⟨?_, ?_⟩
  · unfold wasmCostWithinBound wasmCostToCoreCostVec
    simp [candidateContract, candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv,
          WrelaCore.Isa.Rv64.CostVec.le]
  · simp [CostBound.totalSteps, CostBound.eval, WrelaCore.Isa.Rv64.CostVec.total, AxisBound.eval,
          CanonStepBudget.toAxisBound, ceilDiv, canonicalDeploy, candidateCostBound]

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

end IRWasmFundedLedgerProof

theorem candidate_total_correct :
  WrelaTargets.Isa.WasmTarget.TotalCorrectWasmCanon canonicalBehavior canonicalDeploy candidateContract candidateBytes candidateCostBound 8 8 (some [ 0x2f, 0x7c, 0x6a, 0xa1, 0x71, 0x73, 0xe0, 0xd9, 0x8e, 0xb6, 0xa8, 0x3e, 0x70, 0x5a, 0x13, 0xf0
    , 0xcb, 0xe5, 0xe5, 0x8e, 0xc5, 0x98, 0x66, 0xfe, 0x65, 0x74, 0xb8, 0x1d, 0x5f, 0x99, 0x63, 0x99 ]) :=
  candidate_total_correct_aux

theorem candidate_budget_ok :
  WrelaTargets.Isa.WasmTarget.WithinBudgetWasmCanon canonicalBehavior canonicalDeploy candidateContract candidateCostBound 8 8 :=
  candidate_budget_ok_aux

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior :=
  spec_non_vacuous_aux
