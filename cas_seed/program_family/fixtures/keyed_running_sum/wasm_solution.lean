/-
  IR-backed 6-kernel `wasm_int` proof for `keyed_running_sum`.
  Imports shared target-independent spec libraries (`WrelaIR`, `FamilyIRSpecLib`,
  `FamilyCanonSpecLib`) and `WrelaIRToWasm` from `.cas/heads/prooflib`, proving
  `TotalCorrectWasmCanon`, `WithinBudgetWasmCanon`, and `NonVacuous` against the
  EXACT SAME canonical `BehaviorId` as the RV64IM proof.

  Zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`, zero floats.
-/
import WrelaCore.Core.Canonical
import WrelaTargets.Isa.WasmTarget
import WrelaIR
import FamilyIRSpecLib
import FamilyCanonSpecLib
import WrelaIRToWasm

set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical
open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmTarget
open WrelaIR
open FamilyIRSpecLib
open FamilyCanonSpecLib
open WrelaIRToWasm

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.transition { name := "keyed_running_sum", states := [{ durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "sum0", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "sum1", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "sum2", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "sum3", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "sum4", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "sum5", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "sum6", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "sum7", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }], handlers := [{ name := "apply_delta", params := [{ name := "key", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "delta", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "delta") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000)), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 8)) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "sum0") (WrelaCore.Core.Canonical.CanonExpr.var "delta")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000000)) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "sum1") (WrelaCore.Core.Canonical.CanonExpr.var "delta")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000000)) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "sum2") (WrelaCore.Core.Canonical.CanonExpr.var "delta")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000000)) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 3)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "sum3") (WrelaCore.Core.Canonical.CanonExpr.var "delta")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000000)) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "sum4") (WrelaCore.Core.Canonical.CanonExpr.var "delta")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000000)) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 5)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "sum5") (WrelaCore.Core.Canonical.CanonExpr.var "delta")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000000)) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 6)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "sum6") (WrelaCore.Core.Canonical.CanonExpr.var "delta")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000000)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "sum7") (WrelaCore.Core.Canonical.CanonExpr.var "delta")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000000)))))))))), changes := ["sum0", "sum1", "sum2", "sum3", "sum4", "sum5", "sum6", "sum7"], emits := [], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.next "sum0") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.next "sum1") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.next "sum2") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 3)) (WrelaCore.Core.Canonical.CanonExpr.next "sum3") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4)) (WrelaCore.Core.Canonical.CanonExpr.next "sum4") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 5)) (WrelaCore.Core.Canonical.CanonExpr.next "sum5") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 6)) (WrelaCore.Core.Canonical.CanonExpr.next "sum6") (WrelaCore.Core.Canonical.CanonExpr.next "sum7"))))))))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "sum0") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.old "sum0") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.var "delta") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "sum1") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.old "sum1") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.var "delta") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "sum2") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.old "sum2") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.var "delta") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "sum3") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.old "sum3") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 3)) (WrelaCore.Core.Canonical.CanonExpr.var "delta") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "sum4") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.old "sum4") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4)) (WrelaCore.Core.Canonical.CanonExpr.var "delta") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "sum5") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.old "sum5") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 5)) (WrelaCore.Core.Canonical.CanonExpr.var "delta") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "sum6") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.old "sum6") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 6)) (WrelaCore.Core.Canonical.CanonExpr.var "delta") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "sum7") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.old "sum7") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 7)) (WrelaCore.Core.Canonical.CanonExpr.var "delta") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))))))))))) }, { name := "query", params := [{ name := "key", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 8)), changes := [], emits := [], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.old "sum0") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.old "sum1") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.old "sum2") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 3)) (WrelaCore.Core.Canonical.CanonExpr.old "sum3") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4)) (WrelaCore.Core.Canonical.CanonExpr.old "sum4") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 5)) (WrelaCore.Core.Canonical.CanonExpr.old "sum5") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "key") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 6)) (WrelaCore.Core.Canonical.CanonExpr.old "sum6") (WrelaCore.Core.Canonical.CanonExpr.old "sum7"))))))))) }], invariants := [(WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "sum0") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000000)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "sum1") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000000)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "sum2") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000000)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "sum3") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000000)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "sum4") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000000)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "sum5") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000000)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "sum6") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000000)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "sum7") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000000)))))))))], conserves := [], releases := [] }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "wasm_int", stepBudget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 32768 }, maxEffects := 0, maxMemBytes := 2359296, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

def candidateContract : WrelaTargets.Isa.WasmTarget.WasmAppContract :=
  { profile        := .wasm_int_private
    layout         := WrelaTargets.Isa.WasmTarget.standardPrivateLayout
    entryName      := "handle_frame"
    entrySig       := .i32PairToI32
    expectedDigest := some
      [ 0x26, 0x5e, 0x94, 0x39, 0xa6, 0x2a, 0x9c, 0xc7, 0xf9, 0x38, 0xb6, 0x47, 0x26, 0xc4, 0x78, 0x0e
      , 0x3b, 0x8d, 0xe6, 0xd4, 0x33, 0x31, 0x0f, 0x7c, 0xef, 0x4c, 0x32, 0x01, 0x67, 0x53, 0xd9, 0x81 ]
    fuelLimit      := 19255
    costBound      := { alu := 13790, mem := 3136, branch := 2119, mulDiv := 0, call := 1 } }

def candidateBytes : List UInt8 :=
  List.append [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x10, 0x02, 0x60, 0x05, 0x7e, 0x7e, 0x7e
    , 0x7e, 0x7e, 0x01, 0x7e, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x03, 0x02, 0x00, 0x01, 0x05
    , 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02
    , 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01
    , 0x0a, 0xc3, 0x06, 0x02 ] (List.append [ 0xde, 0x03, 0x02, 0x0c, 0x7e, 0x01, 0x7f ] (List.append [ 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x42, 0x08, 0x21, 0x07, 0x42, 0x00, 0x21, 0x08
    , 0x20, 0x08, 0x20, 0x07, 0x54, 0xad, 0x21, 0x09, 0x03, 0x40, 0x20, 0x09, 0x42, 0x00, 0x52, 0x04
    , 0x40, 0x20, 0x08, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x0a, 0x20
    , 0x08, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0a, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x08, 0x20
    , 0x06, 0x7c, 0x21, 0x08, 0x20, 0x08, 0x20, 0x07, 0x54, 0xad, 0x21, 0x09, 0x0c, 0x01, 0x0b, 0x0b
    , 0x20, 0x01, 0x20, 0x05, 0x51, 0xad, 0x21, 0x0b ] (List.append [ 0x20, 0x0b, 0x42, 0x00, 0x52, 0x04, 0x40 ] (List.append [ 0x20, 0x02, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0c ] (List.append [ 0x20, 0x0c, 0x42, 0x00, 0x52, 0x04, 0x40 ] (List.append [ 0x20, 0x02, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x0a, 0x20, 0x0a
    , 0x20, 0x03, 0x7c, 0x21, 0x0d, 0x20, 0x0d, 0x20, 0x0a, 0x5a, 0xad, 0x21, 0x0e, 0x42, 0x80, 0xa0
    , 0x94, 0xa5, 0x8d, 0x1d, 0x21, 0x0f, 0x20, 0x0d, 0x20, 0x0f, 0x58, 0xad, 0x21, 0x0c, 0x20, 0x0e
    , 0x20, 0x0c, 0x83, 0x21, 0x0e ] (List.append [ 0x20, 0x0e, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x02, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0d, 0x37
    , 0x03, 0x80, 0x80, 0x85, 0x01, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41
    , 0x80, 0x80, 0x87, 0x01, 0x20, 0x0d, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10
    , 0x37, 0x03, 0x10, 0x20, 0x0d, 0x0f, 0x05, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03
    , 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x06, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01
    , 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x06, 0x0f, 0x0b ] (List.append [ 0x05 ] (List.append [ 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20
    , 0x06, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x06
    , 0x0f ] (List.append [ 0x0b ] (List.append [ 0x05 ] (List.append [ 0x20, 0x01, 0x20, 0x06, 0x51, 0xad, 0x21, 0x0b ] (List.append [ 0x20, 0x0b, 0x42, 0x00, 0x52, 0x04, 0x40 ] (List.append [ 0x20, 0x02, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0c ] (List.append [ 0x20, 0x0c, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x02, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80
    , 0xc0, 0x84, 0x01, 0x21, 0x0a, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41
    , 0x80, 0x80, 0x87, 0x01, 0x20, 0x0a, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10
    , 0x37, 0x03, 0x10, 0x20, 0x0a, 0x0f, 0x05, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03
    , 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x06, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01
    , 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x06, 0x0f, 0x0b ] (List.append [ 0x05 ] (List.append [ 0x42, 0x02, 0x21, 0x0c, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80
    , 0x80, 0x87, 0x01, 0x20, 0x0c, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37
    , 0x03, 0x10, 0x20, 0x0c, 0x0f ] (List.append [ 0x0b ] (List.append [ 0x0b ] (List.append [ 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42
    , 0x00, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x42, 0x00
    , 0x0b ] (List.append [ 0xe0, 0x02, 0x02, 0x02, 0x7f, 0x03, 0x7e, 0x20, 0x00, 0x41, 0x01, 0x49, 0x04, 0x40, 0x41, 0x7f
    , 0x0f, 0x0b, 0x20, 0x00, 0x41, 0x02, 0x4b, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x01, 0x41
    , 0x07, 0x71, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x20, 0x01, 0x41, 0x18, 0x4b
    , 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b ] (List.append [ 0x20, 0x01, 0x41, 0x08, 0x4f, 0x04, 0x40, 0x41, 0x00, 0x29, 0x03, 0x80, 0x40, 0x21, 0x04, 0x0b
    , 0x20, 0x01, 0x41, 0x10, 0x4f, 0x04, 0x40, 0x41, 0x08, 0x29, 0x03, 0x80, 0x40, 0x21, 0x05, 0x0b
    , 0x20, 0x01, 0x41, 0x18, 0x4f, 0x04, 0x40, 0x41, 0x10, 0x29, 0x03, 0x80, 0x40, 0x21, 0x06, 0x0b ] (List.append [ 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x49, 0x04, 0x40, 0x20
    , 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80
    , 0x80, 0x85, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0x80, 0x86, 0x01, 0x20, 0x02, 0x41
    , 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ] (List.append [ 0x41, 0xc0, 0x00, 0x21, 0x03, 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49
    , 0x04, 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03, 0x80, 0x20, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01
    , 0x20, 0x02, 0x41, 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ] (List.append [ 0x42, 0x08, 0x20, 0x00, 0x41, 0x01, 0x6b, 0xad, 0x20, 0x04, 0x20, 0x05, 0x20, 0x06, 0x10, 0x00
    , 0x1a, 0x41, 0x00, 0x29, 0x03, 0x80, 0x80, 0x87, 0x01, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b ] (List.append [ 0x41, 0xc0, 0x00, 0x21, 0x03, 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49
    , 0x04, 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x37, 0x03, 0x80, 0x20
    , 0x20, 0x02, 0x41, 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ] ([ 0x41, 0x00, 0x41, 0x00, 0x29, 0x03, 0x88, 0x80, 0x87, 0x01, 0x37, 0x03, 0x80, 0x80, 0x41, 0x41
    , 0x00, 0x29, 0x03, 0x90, 0x80, 0x87, 0x01, 0xa7, 0x41, 0x05, 0x74, 0x21, 0x03, 0x41, 0x00, 0x21
    , 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49, 0x04, 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03
    , 0x80, 0xc0, 0x85, 0x01, 0x37, 0x03, 0x80, 0xc0, 0x81, 0x01, 0x20, 0x02, 0x41, 0x08, 0x6a, 0x21
    , 0x02, 0x0c, 0x01, 0x0b, 0x0b, 0x20, 0x03, 0x41, 0x18, 0x74, 0x41, 0x08, 0x72, 0x0b ])))))))))))))))))))))))))))

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 13790 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 3136 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2120 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_bytes_exact :
  candidateBytes =
    List.append [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x10, 0x02, 0x60, 0x05, 0x7e, 0x7e, 0x7e
    , 0x7e, 0x7e, 0x01, 0x7e, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x03, 0x02, 0x00, 0x01, 0x05
    , 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02
    , 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01
    , 0x0a, 0xc3, 0x06, 0x02 ] (List.append [ 0xde, 0x03, 0x02, 0x0c, 0x7e, 0x01, 0x7f ] (List.append [ 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x42, 0x08, 0x21, 0x07, 0x42, 0x00, 0x21, 0x08
    , 0x20, 0x08, 0x20, 0x07, 0x54, 0xad, 0x21, 0x09, 0x03, 0x40, 0x20, 0x09, 0x42, 0x00, 0x52, 0x04
    , 0x40, 0x20, 0x08, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x0a, 0x20
    , 0x08, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0a, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x08, 0x20
    , 0x06, 0x7c, 0x21, 0x08, 0x20, 0x08, 0x20, 0x07, 0x54, 0xad, 0x21, 0x09, 0x0c, 0x01, 0x0b, 0x0b
    , 0x20, 0x01, 0x20, 0x05, 0x51, 0xad, 0x21, 0x0b ] (List.append [ 0x20, 0x0b, 0x42, 0x00, 0x52, 0x04, 0x40 ] (List.append [ 0x20, 0x02, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0c ] (List.append [ 0x20, 0x0c, 0x42, 0x00, 0x52, 0x04, 0x40 ] (List.append [ 0x20, 0x02, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x0a, 0x20, 0x0a
    , 0x20, 0x03, 0x7c, 0x21, 0x0d, 0x20, 0x0d, 0x20, 0x0a, 0x5a, 0xad, 0x21, 0x0e, 0x42, 0x80, 0xa0
    , 0x94, 0xa5, 0x8d, 0x1d, 0x21, 0x0f, 0x20, 0x0d, 0x20, 0x0f, 0x58, 0xad, 0x21, 0x0c, 0x20, 0x0e
    , 0x20, 0x0c, 0x83, 0x21, 0x0e ] (List.append [ 0x20, 0x0e, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x02, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0d, 0x37
    , 0x03, 0x80, 0x80, 0x85, 0x01, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41
    , 0x80, 0x80, 0x87, 0x01, 0x20, 0x0d, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10
    , 0x37, 0x03, 0x10, 0x20, 0x0d, 0x0f, 0x05, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03
    , 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x06, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01
    , 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x06, 0x0f, 0x0b ] (List.append [ 0x05 ] (List.append [ 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20
    , 0x06, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x06
    , 0x0f ] (List.append [ 0x0b ] (List.append [ 0x05 ] (List.append [ 0x20, 0x01, 0x20, 0x06, 0x51, 0xad, 0x21, 0x0b ] (List.append [ 0x20, 0x0b, 0x42, 0x00, 0x52, 0x04, 0x40 ] (List.append [ 0x20, 0x02, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0c ] (List.append [ 0x20, 0x0c, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x02, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80
    , 0xc0, 0x84, 0x01, 0x21, 0x0a, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41
    , 0x80, 0x80, 0x87, 0x01, 0x20, 0x0a, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10
    , 0x37, 0x03, 0x10, 0x20, 0x0a, 0x0f, 0x05, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03
    , 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x06, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01
    , 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x06, 0x0f, 0x0b ] (List.append [ 0x05 ] (List.append [ 0x42, 0x02, 0x21, 0x0c, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80
    , 0x80, 0x87, 0x01, 0x20, 0x0c, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37
    , 0x03, 0x10, 0x20, 0x0c, 0x0f ] (List.append [ 0x0b ] (List.append [ 0x0b ] (List.append [ 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42
    , 0x00, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x42, 0x00
    , 0x0b ] (List.append [ 0xe0, 0x02, 0x02, 0x02, 0x7f, 0x03, 0x7e, 0x20, 0x00, 0x41, 0x01, 0x49, 0x04, 0x40, 0x41, 0x7f
    , 0x0f, 0x0b, 0x20, 0x00, 0x41, 0x02, 0x4b, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x01, 0x41
    , 0x07, 0x71, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x20, 0x01, 0x41, 0x18, 0x4b
    , 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b ] (List.append [ 0x20, 0x01, 0x41, 0x08, 0x4f, 0x04, 0x40, 0x41, 0x00, 0x29, 0x03, 0x80, 0x40, 0x21, 0x04, 0x0b
    , 0x20, 0x01, 0x41, 0x10, 0x4f, 0x04, 0x40, 0x41, 0x08, 0x29, 0x03, 0x80, 0x40, 0x21, 0x05, 0x0b
    , 0x20, 0x01, 0x41, 0x18, 0x4f, 0x04, 0x40, 0x41, 0x10, 0x29, 0x03, 0x80, 0x40, 0x21, 0x06, 0x0b ] (List.append [ 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x49, 0x04, 0x40, 0x20
    , 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80
    , 0x80, 0x85, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0x80, 0x86, 0x01, 0x20, 0x02, 0x41
    , 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ] (List.append [ 0x41, 0xc0, 0x00, 0x21, 0x03, 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49
    , 0x04, 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03, 0x80, 0x20, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01
    , 0x20, 0x02, 0x41, 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ] (List.append [ 0x42, 0x08, 0x20, 0x00, 0x41, 0x01, 0x6b, 0xad, 0x20, 0x04, 0x20, 0x05, 0x20, 0x06, 0x10, 0x00
    , 0x1a, 0x41, 0x00, 0x29, 0x03, 0x80, 0x80, 0x87, 0x01, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b ] (List.append [ 0x41, 0xc0, 0x00, 0x21, 0x03, 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49
    , 0x04, 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x37, 0x03, 0x80, 0x20
    , 0x20, 0x02, 0x41, 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ] ([ 0x41, 0x00, 0x41, 0x00, 0x29, 0x03, 0x88, 0x80, 0x87, 0x01, 0x37, 0x03, 0x80, 0x80, 0x41, 0x41
    , 0x00, 0x29, 0x03, 0x90, 0x80, 0x87, 0x01, 0xa7, 0x41, 0x05, 0x74, 0x21, 0x03, 0x41, 0x00, 0x21
    , 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49, 0x04, 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03
    , 0x80, 0xc0, 0x85, 0x01, 0x37, 0x03, 0x80, 0xc0, 0x81, 0x01, 0x20, 0x02, 0x41, 0x08, 0x6a, 0x21
    , 0x02, 0x0c, 0x01, 0x0b, 0x0b, 0x20, 0x03, 0x41, 0x18, 0x74, 0x41, 0x08, 0x72, 0x0b ]))))))))))))))))))))))))))) :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 13790 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 3136 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2120 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section IRWasmProof

private def expSha256 : List UInt8 :=
  [ 0x26, 0x5e, 0x94, 0x39, 0xa6, 0x2a, 0x9c, 0xc7, 0xf9, 0x38, 0xb6, 0x47, 0x26, 0xc4, 0x78, 0x0e
      , 0x3b, 0x8d, 0xe6, 0xd4, 0x33, 0x31, 0x0f, 0x7c, 0xef, 0x4c, 0x32, 0x01, 0x67, 0x53, 0xd9, 0x81 ]

private noncomputable def wasmMod : WasmModule := compileIRToWasmCanonMachine FamilyCanonSpecLib.keyedRunningSumCanonIR 8 2
private noncomputable def wasmModBytes : List UInt8 := encodeModule wasmMod

private def bHdr : List UInt8 := [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x10, 0x02, 0x60, 0x05, 0x7e, 0x7e, 0x7e
  , 0x7e, 0x7e, 0x01, 0x7e, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x03, 0x02, 0x00, 0x01, 0x05
  , 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02
  , 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01
  , 0x0a, 0xc3, 0x06, 0x02 ]
private def bF0_pre : List UInt8 := [ 0xde, 0x03, 0x02, 0x0c, 0x7e, 0x01, 0x7f ]
private def bF0_epi : List UInt8 := [ 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42
  , 0x00, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x42, 0x00
  , 0x0b ]
private def sF0_0 : IRStmt := (.seq (.assignConst 5 (0#64)) (.seq (.assignConst 6 (1#64)) (.seq (.assignConst 7 (8#64)) (.seq (.assignConst 8 (0#64)) (.seq (.assignBinOp 9 .ult 8 7) (.seq (.whileLoop 8 9 (.seq (.loadWord 10 .inBuf 8) (.seq (.storeWord .outBuf 8 10) (.seq (.assignBinOp 8 .add 8 6) (.assignBinOp 9 .ult 8 7))))) (.assignBinOp 11 .eq 1 5)))))))
private def bF0_0 : List UInt8 := [ 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x42, 0x08, 0x21, 0x07, 0x42, 0x00, 0x21, 0x08
  , 0x20, 0x08, 0x20, 0x07, 0x54, 0xad, 0x21, 0x09, 0x03, 0x40, 0x20, 0x09, 0x42, 0x00, 0x52, 0x04
  , 0x40, 0x20, 0x08, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x0a, 0x20
  , 0x08, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0a, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x08, 0x20
  , 0x06, 0x7c, 0x21, 0x08, 0x20, 0x08, 0x20, 0x07, 0x54, 0xad, 0x21, 0x09, 0x0c, 0x01, 0x0b, 0x0b
  , 0x20, 0x01, 0x20, 0x05, 0x51, 0xad, 0x21, 0x0b ]
private def sF0_1 : IRStmt := (.assignBinOp 12 .ult 2 7)
private def bF0_1 : List UInt8 := [ 0x20, 0x02, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0c ]
private def sF0_2 : IRStmt := (.seq (.loadWord 10 .inBuf 2) (.seq (.assignBinOp 13 .add 10 3) (.seq (.assignBinOp 14 .uge 13 10) (.seq (.assignConst 15 (1000000000000#64)) (.seq (.assignBinOp 12 .ule 13 15) (.assignBinOp 14 .bitAnd 14 12))))))
private def bF0_2 : List UInt8 := [ 0x20, 0x02, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x0a, 0x20, 0x0a
  , 0x20, 0x03, 0x7c, 0x21, 0x0d, 0x20, 0x0d, 0x20, 0x0a, 0x5a, 0xad, 0x21, 0x0e, 0x42, 0x80, 0xa0
  , 0x94, 0xa5, 0x8d, 0x1d, 0x21, 0x0f, 0x20, 0x0d, 0x20, 0x0f, 0x58, 0xad, 0x21, 0x0c, 0x20, 0x0e
  , 0x20, 0x0c, 0x83, 0x21, 0x0e ]
private def sF0_3 : IRStmt := (.ifThenElse 14 (.seq (.storeWord .outBuf 2 13) (.returnOk 13)) (.returnReject 6))
private def bF0_3 : List UInt8 := [ 0x20, 0x0e, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x02, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0d, 0x37
  , 0x03, 0x80, 0x80, 0x85, 0x01, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41
  , 0x80, 0x80, 0x87, 0x01, 0x20, 0x0d, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10
  , 0x37, 0x03, 0x10, 0x20, 0x0d, 0x0f, 0x05, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03
  , 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x06, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01
  , 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x06, 0x0f, 0x0b ]
private def sF0_4 : IRStmt := (.returnReject 6)
private def bF0_4 : List UInt8 := [ 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20
  , 0x06, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x06
  , 0x0f ]
private def sF0_5 : IRStmt := (.assignBinOp 11 .eq 1 6)
private def bF0_5 : List UInt8 := [ 0x20, 0x01, 0x20, 0x06, 0x51, 0xad, 0x21, 0x0b ]
private def sF0_6 : IRStmt := (.assignBinOp 12 .ult 2 7)
private def bF0_6 : List UInt8 := [ 0x20, 0x02, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0c ]
private def sF0_7 : IRStmt := (.ifThenElse 12 (.seq (.loadWord 10 .inBuf 2) (.returnOk 10)) (.returnReject 6))
private def bF0_7 : List UInt8 := [ 0x20, 0x0c, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x02, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80
  , 0xc0, 0x84, 0x01, 0x21, 0x0a, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41
  , 0x80, 0x80, 0x87, 0x01, 0x20, 0x0a, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10
  , 0x37, 0x03, 0x10, 0x20, 0x0a, 0x0f, 0x05, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03
  , 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x06, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01
  , 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x06, 0x0f, 0x0b ]
private def sF0_8 : IRStmt := (.seq (.assignConst 12 (2#64)) (.returnReject 12))
private def bF0_8 : List UInt8 := [ 0x42, 0x02, 0x21, 0x0c, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80
  , 0x80, 0x87, 0x01, 0x20, 0x0c, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37
  , 0x03, 0x10, 0x20, 0x0c, 0x0f ]
private def bF1_0 : List UInt8 := [ 0xe0, 0x02, 0x02, 0x02, 0x7f, 0x03, 0x7e, 0x20, 0x00, 0x41, 0x01, 0x49, 0x04, 0x40, 0x41, 0x7f
  , 0x0f, 0x0b, 0x20, 0x00, 0x41, 0x02, 0x4b, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x01, 0x41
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

private noncomputable def appendSeq : IRStmt → IRStmt → IRStmt
  | .seq a b, c => .seq a (appendSeq b c)
  | a, c => .seq a c

private noncomputable def normSeq : IRStmt → IRStmt
  | .seq a b => appendSeq (normSeq a) (normSeq b)
  | .ifThenElse c t e => .ifThenElse c (normSeq t) (normSeq e)
  | .whileLoop b c body => .whileLoop b c (normSeq body)
  | s => s

private theorem compileStmt_appendSeq (m : IRMode) (a b : IRStmt) :
    compileStmt m (appendSeq a b) = compileStmt m a ++ compileStmt m b := by
  induction a with
  | seq x y _ ihy => simp only [appendSeq, compileStmt, ihy, List.append_assoc]
  | _ => rfl

private theorem compileStmt_normSeq (m : IRMode) (s : IRStmt) :
    compileStmt m (normSeq s) = compileStmt m s := by
  induction s with
  | seq a b iha ihb => simp only [normSeq, compileStmt_appendSeq, compileStmt, iha, ihb]
  | ifThenElse c t e iht ihe => simp only [normSeq, compileStmt, iht, ihe]
  | whileLoop b c body ih => simp only [normSeq, compileStmt, ih]
  | _ => rfl

private theorem compileStmt_seq_assoc (m : IRMode) (a b c : IRStmt) :
    compileStmt m (.seq (.seq a b) c) = compileStmt m (.seq a (.seq b c)) := by
  simp only [compileStmt, List.append_assoc]

private theorem enc_seq (m : IRMode) (a b : IRStmt) :
    encodeInstrs (compileStmt m (.seq a b)) =
      encodeInstrs (compileStmt m a) ++ encodeInstrs (compileStmt m b) := by
  simp only [compileStmt, encodeInstrs_append_eq]
private theorem enc_if_11 (m : IRMode) (t e : IRStmt) :
    encodeInstrs (compileStmt m (.ifThenElse 11 t e)) =
      [0x20, 0x0b, 0x42, 0x00, 0x52, 0x04, 0x40] ++
      encodeInstrs (compileStmt m t) ++ [0x05] ++ encodeInstrs (compileStmt m e) ++ [0x0b] := by
  have hleb : encodeU32Leb 11 = [0x0b] := rfl
  have h0 : encodeI64Leb 0#64 = [0x00] := rfl
  simp only [compileStmt, encodeInstrs, encodeInstr, encodeBlockType,
    hleb, h0, List.append_nil, List.cons_append, List.nil_append, List.append_assoc]
private theorem enc_if_12 (m : IRMode) (t e : IRStmt) :
    encodeInstrs (compileStmt m (.ifThenElse 12 t e)) =
      [0x20, 0x0c, 0x42, 0x00, 0x52, 0x04, 0x40] ++
      encodeInstrs (compileStmt m t) ++ [0x05] ++ encodeInstrs (compileStmt m e) ++ [0x0b] := by
  have hleb : encodeU32Leb 12 = [0x0c] := rfl
  have h0 : encodeI64Leb 0#64 = [0x00] := rfl
  simp only [compileStmt, encodeInstrs, encodeInstr, encodeBlockType,
    hleb, h0, List.append_nil, List.cons_append, List.nil_append, List.append_assoc]

private theorem h_f0_0 : encodeInstrs (compileStmt .machine sF0_0) = bF0_0 := by simp only [sF0_0, compileStmt, compileBinOp, encodeInstrs_append_eq]; rfl
private theorem h_f0_1 : encodeInstrs (compileStmt .machine sF0_1) = bF0_1 := by simp only [sF0_1, compileStmt, compileBinOp, encodeInstrs_append_eq]; rfl
private theorem h_f0_2 : encodeInstrs (compileStmt .machine sF0_2) = bF0_2 := by simp only [sF0_2, compileStmt, compileBinOp, encodeInstrs_append_eq]; rfl
private theorem h_f0_3 : encodeInstrs (compileStmt .machine sF0_3) = bF0_3 := by simp only [sF0_3, compileStmt, compileBinOp, encodeInstrs_append_eq]; rfl
private theorem h_f0_4 : encodeInstrs (compileStmt .machine sF0_4) = bF0_4 := by simp only [sF0_4, compileStmt, compileBinOp, encodeInstrs_append_eq]; rfl
private theorem h_f0_5 : encodeInstrs (compileStmt .machine sF0_5) = bF0_5 := by simp only [sF0_5, compileStmt, compileBinOp, encodeInstrs_append_eq]; rfl
private theorem h_f0_6 : encodeInstrs (compileStmt .machine sF0_6) = bF0_6 := by simp only [sF0_6, compileStmt, compileBinOp, encodeInstrs_append_eq]; rfl
private theorem h_f0_7 : encodeInstrs (compileStmt .machine sF0_7) = bF0_7 := by simp only [sF0_7, compileStmt, compileBinOp, encodeInstrs_append_eq]; rfl
private theorem h_f0_8 : encodeInstrs (compileStmt .machine sF0_8) = bF0_8 := by simp only [sF0_8, compileStmt, compileBinOp, encodeInstrs_append_eq]; rfl

private def f0TreeStmt : IRStmt :=
  (.seq sF0_0 (.ifThenElse 11 (.seq sF0_1 (.ifThenElse 12 (.seq sF0_2 sF0_3) sF0_4)) (.seq sF0_5 (.ifThenElse 11 (.seq sF0_6 sF0_7) sF0_8))))

private theorem h_norm_body_eq : normSeq (FamilyCanonSpecLib.keyedRunningSumCanonIR).body = normSeq f0TreeStmt := rfl

private theorem h_compile_body_eq :
    compileStmt .machine (FamilyCanonSpecLib.keyedRunningSumCanonIR).body = compileStmt .machine f0TreeStmt := by
  rw [← compileStmt_normSeq .machine (FamilyCanonSpecLib.keyedRunningSumCanonIR).body, h_norm_body_eq, compileStmt_normSeq]

private theorem h_f0_body_enc :
    encodeInstrs (compileStmt .machine (FamilyCanonSpecLib.keyedRunningSumCanonIR).body) = bF0_0 ++ [0x20, 0x0b, 0x42, 0x00, 0x52, 0x04, 0x40] ++ bF0_1 ++ [0x20, 0x0c, 0x42, 0x00, 0x52, 0x04, 0x40] ++ bF0_2 ++ bF0_3 ++ [0x05] ++ bF0_4 ++ [0x0b] ++ [0x05] ++ bF0_5 ++ [0x20, 0x0b, 0x42, 0x00, 0x52, 0x04, 0x40] ++ bF0_6 ++ bF0_7 ++ [0x05] ++ bF0_8 ++ [0x0b] ++ [0x0b] := by
  rw [h_compile_body_eq]
  unfold f0TreeStmt
  simp only [enc_seq, enc_if_11, enc_if_12, h_f0_0, h_f0_1, h_f0_2, h_f0_3, h_f0_4, h_f0_5, h_f0_6, h_f0_7, h_f0_8, List.append_assoc]

private theorem h_f0_epi_enc : encodeInstrs compileEpilogue ++ [0x0b] = bF0_epi := rfl

private theorem h_f0_pay :
    encodeFuncBodyPayload (compileFuncBody FamilyCanonSpecLib.keyedRunningSumCanonIR) =
      encodeVec encodeLocalDecl (compileFuncBody FamilyCanonSpecLib.keyedRunningSumCanonIR).locals ++ bF0_0 ++ [0x20, 0x0b, 0x42, 0x00, 0x52, 0x04, 0x40] ++ bF0_1 ++ [0x20, 0x0c, 0x42, 0x00, 0x52, 0x04, 0x40] ++ bF0_2 ++ bF0_3 ++ [0x05] ++ bF0_4 ++ [0x0b] ++ [0x05] ++ bF0_5 ++ [0x20, 0x0b, 0x42, 0x00, 0x52, 0x04, 0x40] ++ bF0_6 ++ bF0_7 ++ [0x05] ++ bF0_8 ++ [0x0b] ++ [0x0b] ++ bF0_epi := by
  unfold encodeFuncBodyPayload compileFuncBody compileProgBody
  rw [show (FamilyCanonSpecLib.keyedRunningSumCanonIR).mode = .machine from rfl]
  simp only [encodeInstrs_append_eq, h_f0_body_enc, List.append_assoc, ← h_f0_epi_enc]

private theorem h_f0_pay_len :
    (encodeFuncBodyPayload (compileFuncBody FamilyCanonSpecLib.keyedRunningSumCanonIR)).length = 478 := by
  rw [h_f0_pay]; simp only [List.length_append]; rfl

private theorem h_f0_bytes :
    encodeFuncBody (compileFuncBody FamilyCanonSpecLib.keyedRunningSumCanonIR) = bF0_pre ++ bF0_0 ++ [0x20, 0x0b, 0x42, 0x00, 0x52, 0x04, 0x40] ++ bF0_1 ++ [0x20, 0x0c, 0x42, 0x00, 0x52, 0x04, 0x40] ++ bF0_2 ++ bF0_3 ++ [0x05] ++ bF0_4 ++ [0x0b] ++ [0x05] ++ bF0_5 ++ [0x20, 0x0b, 0x42, 0x00, 0x52, 0x04, 0x40] ++ bF0_6 ++ bF0_7 ++ [0x05] ++ bF0_8 ++ [0x0b] ++ [0x0b] ++ bF0_epi := by
  have hpre : encodeU32Leb 478 ++ encodeVec encodeLocalDecl (compileFuncBody FamilyCanonSpecLib.keyedRunningSumCanonIR).locals = bF0_pre := rfl
  unfold encodeFuncBody; dsimp only; rw [h_f0_pay_len, h_f0_pay]
  simp only [← List.append_assoc, hpre]

private theorem h_f1_bytes :
    encodeFuncBody (compileMachineHandleFrame 8 2) = bF1_0 ++ bF1_1 ++ bF1_2 ++ bF1_3 ++ bF1_4 ++ bF1_5 ++ bF1_6 := by
  let p1 : List Instr :=
    [ .local_get 0, .i32_const 1#32, .i32_lt_u, .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
    , .local_get 0, .i32_const (BitVec.ofNat 32 2), .i32_gt_u, .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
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
  have hb0 : encodeU32Leb 352 ++ encodeVec encodeLocalDecl (compileMachineHandleFrame 8 2).locals ++ encodeInstrs p1 = bF1_0 := rfl
  have hb1 : encodeInstrs p2 = bF1_1 := rfl
  have hb2 : encodeInstrs zeroIrScratchLoop = bF1_2 := rfl
  have hb3 : encodeInstrs p4 = bF1_3 := rfl
  have hb4 : encodeInstrs p5 = bF1_4 := rfl
  have hb5 : encodeInstrs p6 = bF1_5 := rfl
  have hb6 : encodeInstrs p7 ++ [0x0b] = bF1_6 := rfl
  have hbody : (compileMachineHandleFrame 8 2).body =
      p1 ++ p2 ++ zeroIrScratchLoop ++ p4 ++ p5 ++ p6 ++ p7 := by
    simp [compileMachineHandleFrame, p1, p2, p4, p5, p6, p7, List.append_assoc]
  have hpay : encodeFuncBodyPayload (compileMachineHandleFrame 8 2) =
      encodeVec encodeLocalDecl (compileMachineHandleFrame 8 2).locals ++
        encodeInstrs p1 ++ bF1_1 ++ bF1_2 ++ bF1_3 ++ bF1_4 ++ bF1_5 ++ bF1_6 := by
    unfold encodeFuncBodyPayload; rw [hbody]
    simp only [encodeInstrs_append_eq, List.append_assoc, hb1, hb2, hb3, hb4, hb5, hb6]
  have hlen : (encodeFuncBodyPayload (compileMachineHandleFrame 8 2)).length = 352 := by
    rw [hpay]; simp only [List.length_append]; rfl
  unfold encodeFuncBody; dsimp only; rw [hlen, hpay]
  simp only [← List.append_assoc, hb0]

private theorem candidateBytes_eq_compiled :
    candidateBytes = wasmModBytes := by
  unfold wasmModBytes encodeModule encodeCodeSec
  rw [encodeExportSec_canon wasmMod rfl]
  simp only [wasmMod, compileIRToWasmCanonMachine, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, encodeSection, encodeVec, List.length_cons, List.length_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, h_f0_bytes, h_f1_bytes]
  have hLenCode : (encodeU32Leb (0 + 1 + 1) ++ ((bF0_pre ++ bF0_0 ++ [0x20, 0x0b, 0x42, 0x00, 0x52, 0x04, 0x40] ++ bF0_1 ++ [0x20, 0x0c, 0x42, 0x00, 0x52, 0x04, 0x40] ++ bF0_2 ++ bF0_3 ++ [0x05] ++ bF0_4 ++ [0x0b] ++ [0x05] ++ bF0_5 ++ [0x20, 0x0b, 0x42, 0x00, 0x52, 0x04, 0x40] ++ bF0_6 ++ bF0_7 ++ [0x05] ++ bF0_8 ++ [0x0b] ++ [0x0b] ++ bF0_epi) ++ (bF1_0 ++ bF1_1 ++ bF1_2 ++ bF1_3 ++ bF1_4 ++ bF1_5 ++ bF1_6))).length = 835 := by
    simp only [List.length_append]; rfl
  rw [hLenCode]
  have hHdrEq :
      WASM_MAGIC ++ WASM_VERSION ++
        encodeTypeSec { types := [wrelaEntryType, WrelaIRToWasm.handleFrameType], funcs := [0, 1],
                        memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
                        exports := [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }],
                        codes := [compileFuncBody FamilyCanonSpecLib.keyedRunningSumCanonIR, compileMachineHandleFrame 8 2] } ++
        encodeFuncSec { types := [wrelaEntryType, WrelaIRToWasm.handleFrameType], funcs := [0, 1],
                        memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
                        exports := [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }],
                        codes := [compileFuncBody FamilyCanonSpecLib.keyedRunningSumCanonIR, compileMachineHandleFrame 8 2] } ++
        encodeMemSec { types := [wrelaEntryType, WrelaIRToWasm.handleFrameType], funcs := [0, 1],
                       memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
                       exports := [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }],
                       codes := [compileFuncBody FamilyCanonSpecLib.keyedRunningSumCanonIR, compileMachineHandleFrame 8 2] } ++
        [0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00,
         0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01] ++
        ([0x0a] ++ encodeU32Leb 835 ++ encodeU32Leb (0 + 1 + 1)) = bHdr := rfl
  change List.append bHdr (List.append bF0_pre (List.append bF0_0 (List.append [0x20, 0x0b, 0x42, 0x00, 0x52, 0x04, 0x40] (List.append bF0_1 (List.append [0x20, 0x0c, 0x42, 0x00, 0x52, 0x04, 0x40] (List.append bF0_2 (List.append bF0_3 (List.append [0x05] (List.append bF0_4 (List.append [0x0b] (List.append [0x05] (List.append bF0_5 (List.append [0x20, 0x0b, 0x42, 0x00, 0x52, 0x04, 0x40] (List.append bF0_6 (List.append bF0_7 (List.append [0x05] (List.append bF0_8 (List.append [0x0b] (List.append [0x0b] (List.append bF0_epi (List.append bF1_0 (List.append bF1_1 (List.append bF1_2 (List.append bF1_3 (List.append bF1_4 (List.append bF1_5 (bF1_6))))))))))))))))))))))))))) = _
  simp only [List.append_eq, ← List.append_assoc] at hHdrEq ⊢
  rw [hHdrEq]

private theorem h_fuel_eq : candidateContract.fuelLimit = canonMachineFuel FamilyCanonSpecLib.keyedRunningSumCanonIR 8 0 := rfl

private theorem h_cost_eq : candidateContract.costBound = canonMachineCostVec FamilyCanonSpecLib.keyedRunningSumCanonIR 8 0 := rfl

private theorem validate_ok :
    validatePrivateApp candidateContract candidateBytes (some expSha256) =
      .ok ⟨wasmMod⟩ := by
  rw [candidateBytes_eq_compiled]
  exact compileIRToWasmCanonMachine_validatePrivateApp FamilyCanonSpecLib.keyedRunningSumCanonIR keyedRunningSumCanonIR_wf 8 2 (by rw [h_f0_pay_len]; decide) candidateContract expSha256 rfl rfl rfl rfl rfl

theorem candidate_total_correct_aux :
    TotalCorrectWasmCanon canonicalBehavior canonicalDeploy candidateContract
      candidateBytes candidateCostBound 8 8 (some expSha256) := by
  refine ⟨expSha256, rfl, by decide, rfl, ⟨wasmMod⟩, validate_ok,
          rfl, rfl, ⟨by decide, by decide, by decide, by decide⟩, by decide, ?_, ?_⟩
  · intro kv hkv; cases hkv
  · refine ⟨by decide, by decide, by decide, fun sf hsf => by simp at hsf; rcases hsf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl, fun h hh => by
        simp at hh
        rcases hh with rfl | rfl
        · exact ⟨by decide, fun p hp => by simp at hp; rcases hp with rfl | rfl <;> rfl, rfl, fun _ he => by cases he⟩
        · exact ⟨by decide, fun p hp => by simp at hp; subst hp; rfl, rfl, fun _ he => by cases he⟩, ?_, ?_⟩
    · intro stWords hIdx hh argWords entropyBytes initMem h hStLen hArgLen hPg hSz hEnt _ _ hInv hDom
      have hh' : hIdx < 2 := hh
      have hStLen' : stWords.length = 8 := hStLen
      have hArgsLe : argWords.length ≤ 3 := by
        rcases (show hIdx = 0 ∨ hIdx = 1 by omega) with rfl | rfl <;> (simp [h] at hArgLen; omega)
      have hTakeEq : ([argWords.getD 0 0#64, argWords.getD 1 0#64, argWords.getD 2 0#64].take
          (if hIdx = 0 then keyedApplyHandler else keyedQueryHandler).params.length) = argWords := by
        rcases (show hIdx = 0 ∨ hIdx = 1 by omega) with rfl | rfl
        · rcases argWords with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp [h] at hArgLen <;> rfl
        · rcases argWords with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp [h] at hArgLen <;> rfl
      have hDom' :
          (toTransitionContract keyedRunningSumCanonBehavior).dom
            (wordsToStateEnv (match keyedRunningSumCanonBehavior with | .transition t => t.states | _ => []) stWords)
            ((if hIdx = 0 then keyedApplyHandler else keyedQueryHandler).name,
             ([argWords.getD 0 0#64, argWords.getD 1 0#64, argWords.getD 2 0#64].take
                (if hIdx = 0 then keyedApplyHandler else keyedQueryHandler).params.length).map wordToCanonVal) := by
        rw [hTakeEq]
        rcases (show hIdx = 0 ∨ hIdx = 1 by omega) with rfl | rfl <;> exact hDom
      obtain ⟨res, hev, hOutLen, hEffNil, hBin, hAcc, hRej⟩ :=
        keyedRunningSumCanon_ir_refines_contract stWords hStLen' hIdx hh'
          (argWords.getD 0 0#64) (argWords.getD 1 0#64) (argWords.getD 2 0#64) hInv hDom'
      obtain ⟨finalMem, cost, hexec, _, hFSz, hCostLe, hSec, hRejPost, hAccPost⟩ :=
        compileIRToWasmCanonMachine_simulates keyedRunningSumCanonIR keyedRunningSumCanonIR_wf 8 2
          (by decide) rfl (by decide) (by decide)
          stWords hStLen' hIdx hh' argWords hArgsLe entropyBytes hEnt initMem hPg hSz hev 0 (by decide) (by rw [hEffNil]; decide)
      have hCostWithin : wasmCostWithinBound cost candidateCostBound 8 :=
        wasmCostWithinBound_of_le (h_cost_eq ▸ hCostLe) (by
          unfold wasmCostWithinBound wasmCostToCoreCostVec
          simp [candidateContract, candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv,
                WrelaCore.Isa.Rv64.CostVec.le])
      rcases hBin with hSt1 | hSt0
      · obtain ⟨hPostInv, hPostStep⟩ := hAcc hSt1
        have hNe0 : res.status ≠ 0#64 := by rw [hSt1]; decide
        obtain ⟨_, hStRead, hOutRead, _⟩ := hAccPost hNe0
        have hRetEq : (if res.status = 0#64 then (0xFFFFFFFF#32 : BitVec 32)
            else (BitVec.ofNat 32 (res.effects.length * 32) <<< 24) ||| 8#32) = 8#32 := by
          simp [hSt1, hEffNil]
        refine ⟨8#32, finalMem, cost, .ok (wordToCanonVal res.reply), res.outWords, [],
          ?_, hFSz, h_cost_eq ▸ hCostLe, hCostWithin, by decide, by decide, by decide, by decide,
          ?_, ?_, ?_, hPostInv, ?_, hSec⟩
        · rw [h_fuel_eq]; rw [hRetEq] at hexec; simpa [candidateContract, wasmMod] using hexec
        · change decodeWordsLE 8 (readBytes finalMem standardPrivateLayout.stateRegion.base (encodeWordsLE stWords).length) = _
          rw [hStRead, ← hOutLen]; exact decodeWordsLE_encodeWordsLE res.outWords
        · change decodeWasmScalarOutcome 8#32 (readBytes finalMem standardPrivateLayout.outputRegion.base 8) = _
          rw [hOutRead]; exact decodeWasmScalarOutcome_ok_8 res.reply
        · exact decodeWasmEffects_empty _
        · rw [hTakeEq] at hPostStep
          rcases (show hIdx = 0 ∨ hIdx = 1 by omega) with rfl | rfl <;> exact hPostStep
      · obtain ⟨hOutSame, hRejStep⟩ := hRej hSt0
        have hStRead := hRejPost hSt0
        have hRetEq : (if res.status = 0#64 then (0xFFFFFFFF#32 : BitVec 32)
            else (BitVec.ofNat 32 (res.effects.length * 32) <<< 24) ||| 8#32) = 0xFFFFFFFF#32 := by
          simp [hSt0]
        refine ⟨0xFFFFFFFF#32, finalMem, cost,
          .reject (wordToCanonVal (BitVec.ofNat 64 (0xFFFFFFFF#32 : BitVec 32).toNat)), stWords, [],
          ?_, hFSz, h_cost_eq ▸ hCostLe, hCostWithin, by decide, by decide, by decide, by decide,
          ?_, ?_, ?_, hInv, ?_, hSec⟩
        · rw [h_fuel_eq]; rw [hRetEq] at hexec; simpa [candidateContract, wasmMod] using hexec
        · change decodeWordsLE 8 (readBytes finalMem standardPrivateLayout.stateRegion.base (encodeWordsLE stWords).length) = _
          rw [hStRead, ← hStLen']; exact decodeWordsLE_encodeWordsLE stWords
        · exact decodeWasmScalarOutcome_reject _
        · exact decodeWasmEffects_empty _
        · have hRejStep' := hRejStep (BitVec.ofNat 64 (0xFFFFFFFF#32 : BitVec 32).toNat)
          rw [hTakeEq] at hRejStep'
          rcases (show hIdx = 0 ∨ hIdx = 1 by omega) with rfl | rfl <;> exact hRejStep'
    · intro stWords hIdx hh argWords entropyBytes mem1 mem2 h hStLen hArgLen hPg1 hSz1 hPg2 hSz2 _ hEnt _ _ hInv hDom stateBytes inputBytes m1 m2 ret1 f1 c1 ret2 f2 c2 h1 h2
      have hh' : hIdx < 2 := hh
      have hStLen' : stWords.length = 8 := hStLen
      have hArgsLe : argWords.length ≤ 3 := by
        rcases (show hIdx = 0 ∨ hIdx = 1 by omega) with rfl | rfl <;> (simp [h] at hArgLen; omega)
      have hTakeEq : ([argWords.getD 0 0#64, argWords.getD 1 0#64, argWords.getD 2 0#64].take
          (if hIdx = 0 then keyedApplyHandler else keyedQueryHandler).params.length) = argWords := by
        rcases (show hIdx = 0 ∨ hIdx = 1 by omega) with rfl | rfl
        · rcases argWords with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp [h] at hArgLen <;> rfl
        · rcases argWords with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp [h] at hArgLen <;> rfl
      have hDom' :
          (toTransitionContract keyedRunningSumCanonBehavior).dom
            (wordsToStateEnv (match keyedRunningSumCanonBehavior with | .transition t => t.states | _ => []) stWords)
            ((if hIdx = 0 then keyedApplyHandler else keyedQueryHandler).name,
             ([argWords.getD 0 0#64, argWords.getD 1 0#64, argWords.getD 2 0#64].take
                (if hIdx = 0 then keyedApplyHandler else keyedQueryHandler).params.length).map wordToCanonVal) := by
        rw [hTakeEq]
        rcases (show hIdx = 0 ∨ hIdx = 1 by omega) with rfl | rfl <;> exact hDom
      obtain ⟨res, hev, _, hEffNil, _⟩ :=
        keyedRunningSumCanon_ir_refines_contract stWords hStLen' hIdx hh'
          (argWords.getD 0 0#64) (argWords.getD 1 0#64) (argWords.getD 2 0#64) hInv hDom'
      dsimp only [stateBytes, inputBytes, m1, m2] at h1 h2
      rw [h_fuel_eq] at h1 h2
      exact compileIRToWasmCanonMachine_secret_ni keyedRunningSumCanonIR keyedRunningSumCanonIR_wf 8 2
        (by decide) rfl (by decide) (by decide)
        stWords hStLen' hIdx hh' argWords hArgsLe entropyBytes hEnt mem1 mem2 hPg1 hSz1 hPg2 hSz2
        hev 0 (by decide) (by rw [hEffNil]; decide) ret1 f1 c1 ret2 f2 c2
        (by simpa [candidateContract, wasmMod] using h1)
        (by simpa [candidateContract, wasmMod] using h2)

theorem candidate_budget_ok_aux :
    WithinBudgetWasmCanon canonicalBehavior canonicalDeploy candidateContract
      candidateCostBound 8 8 := by
  refine ⟨rfl, rfl, rfl, rfl, standardPrivateLayout_valid, by decide,
          ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide,
          fun h hh => by simp at hh; rcases hh with rfl | rfl <;> decide, ?_, fun kv hkv => by cases hkv⟩
  intro n _ _
  refine ⟨?_, ?_⟩
  · unfold wasmCostWithinBound wasmCostToCoreCostVec
    simp [candidateContract, candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv,
          WrelaCore.Isa.Rv64.CostVec.le]
  · simp [CostBound.totalSteps, CostBound.eval, WrelaCore.Isa.Rv64.CostVec.total, AxisBound.eval,
          CanonStepBudget.toAxisBound, ceilDiv, canonicalDeploy, candidateCostBound]

end IRWasmProof

theorem candidate_total_correct :
  WrelaTargets.Isa.WasmTarget.TotalCorrectWasmCanon canonicalBehavior canonicalDeploy candidateContract candidateBytes candidateCostBound 8 8 (some [ 0x26, 0x5e, 0x94, 0x39, 0xa6, 0x2a, 0x9c, 0xc7, 0xf9, 0x38, 0xb6, 0x47, 0x26, 0xc4, 0x78, 0x0e
    , 0x3b, 0x8d, 0xe6, 0xd4, 0x33, 0x31, 0x0f, 0x7c, 0xef, 0x4c, 0x32, 0x01, 0x67, 0x53, 0xd9, 0x81 ]) :=
  candidate_total_correct_aux

theorem candidate_budget_ok :
  WrelaTargets.Isa.WasmTarget.WithinBudgetWasmCanon canonicalBehavior canonicalDeploy candidateContract candidateCostBound 8 8 :=
  candidate_budget_ok_aux

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior :=
  keyedRunningSumCanon_nonVacuous
