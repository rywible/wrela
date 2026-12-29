/-
  Zero-sorry 6-kernel Wasm (`wasm_int`) `Solution.lean` for `specs/machines/lease_timer.wrela`.
  Proves `TotalCorrectWasmCanon`, `WithinBudgetWasmCanon`, and `NonVacuous` over the exact
  1,467-byte `wasm_int` lease service module (`lease_timer.wasm`), sharing the EXACT IDENTICAL
  `canonicalBehavior` (`BehaviorId`) as the RV64IM binary (`lease_timer_rv64.bin`).

  Soundness discipline:
    - ZERO `sorry`, ZERO custom `axiom` (strictly `{propext, Quot.sound, Classical.choice}`),
      ZERO `native_decide`, ZERO `bv_decide`, ZERO `unsafe`, ZERO `partial`, ZERO `Float`.
-/
import WrelaCore.Core.Canonical
import WrelaTargets.Isa.WasmTarget

open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical
open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmTarget

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.transition { name := "lease_timer", states := [{ durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "holder", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "lease_epoch", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "lease_expiry", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "last_epoch", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "last_authorized_epoch", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "max_observed_epoch", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "last_tick", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "authority_valid", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "expiry_notified", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }], handlers := [{ name := "acquire", params := [{ name := "holder_id", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "ttl", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "clock_epoch", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "holder_id") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "ttl") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "ttl") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))))), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "authority_valid") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "last_authorized_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "max_observed_epoch"))))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.or (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.or (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "holder") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "last_tick") (WrelaCore.Core.Canonical.CanonExpr.var "lease_expiry"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ne (WrelaCore.Core.Canonical.CanonExpr.var "lease_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch")))), changes := ["holder", "lease_epoch", "lease_expiry", "expiry_notified"], emits := [{ name := "acquired", args := [(WrelaCore.Core.Canonical.CanonExpr.var "holder_id"), (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch"), (WrelaCore.Core.Canonical.CanonExpr.var "ttl")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "holder") (WrelaCore.Core.Canonical.CanonExpr.var "holder_id")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "lease_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "lease_expiry") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.old "last_tick") (WrelaCore.Core.Canonical.CanonExpr.var "ttl"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "expiry_notified") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))))) }, { name := "authorize", params := [{ name := "holder_id", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "req_epoch", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "clock_tick", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "holder_id") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "req_epoch") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "clock_tick") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000)))), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "authority_valid") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "req_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "last_authorized_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "max_observed_epoch"))))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "clock_tick") (WrelaCore.Core.Canonical.CanonExpr.var "last_tick")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "holder") (WrelaCore.Core.Canonical.CanonExpr.var "holder_id")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "lease_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "req_epoch"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "clock_tick") (WrelaCore.Core.Canonical.CanonExpr.var "lease_expiry"))))), changes := ["last_tick"], emits := [], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "req_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "last_tick") (WrelaCore.Core.Canonical.CanonExpr.var "clock_tick"))) }, { name := "release", params := [{ name := "holder_id", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "req_epoch", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "holder_id") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "req_epoch") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "authority_valid") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "holder") (WrelaCore.Core.Canonical.CanonExpr.var "holder_id")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "last_authorized_epoch")))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "lease_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "req_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "req_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch")))), changes := ["holder", "lease_epoch", "lease_expiry", "expiry_notified"], emits := [{ name := "released", args := [(WrelaCore.Core.Canonical.CanonExpr.var "holder_id"), (WrelaCore.Core.Canonical.CanonExpr.var "req_epoch")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "req_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "holder") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "lease_epoch") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "lease_expiry") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "expiry_notified") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))))) }, { name := "tick_clock", params := [{ name := "clock_epoch", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "clock_tick", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "clock_tick") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000))), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "max_observed_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.or (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "clock_tick") (WrelaCore.Core.Canonical.CanonExpr.var "last_tick")))), changes := ["last_epoch", "max_observed_epoch", "last_tick", "authority_valid", "expiry_notified"], emits := [{ name := "lease_expired_scan", args := [(WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch"), (WrelaCore.Core.Canonical.CanonExpr.var "clock_tick")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "clock_tick")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "last_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "max_observed_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "last_tick") (WrelaCore.Core.Canonical.CanonExpr.var "clock_tick")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "authority_valid") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch") (WrelaCore.Core.Canonical.CanonExpr.old "last_epoch")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.old "authority_valid"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "expiry_notified") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch") (WrelaCore.Core.Canonical.CanonExpr.old "last_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.old "holder") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.old "lease_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "clock_tick") (WrelaCore.Core.Canonical.CanonExpr.old "lease_expiry"))))) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1) (WrelaCore.Core.Canonical.CanonExpr.old "expiry_notified")))))))) }, { name := "revalidate_epoch", params := [{ name := "new_epoch", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "new_tick", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "proof_flags", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "new_epoch") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "new_tick") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000))), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "authority_valid") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "new_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "new_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "last_authorized_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "new_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "max_observed_epoch"))))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "new_tick") (WrelaCore.Core.Canonical.CanonExpr.var "last_tick"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "proof_flags") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 7))), changes := ["holder", "lease_epoch", "lease_expiry", "last_authorized_epoch", "last_tick", "authority_valid", "expiry_notified"], emits := [{ name := "epoch_revalidated", args := [(WrelaCore.Core.Canonical.CanonExpr.var "new_epoch"), (WrelaCore.Core.Canonical.CanonExpr.var "new_tick")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "new_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "authority_valid") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "last_authorized_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "new_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "last_tick") (WrelaCore.Core.Canonical.CanonExpr.var "new_tick")))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "holder") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "lease_epoch") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "lease_expiry") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "expiry_notified") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))))) }], invariants := [(WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "max_observed_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "last_authorized_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "max_observed_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.or (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "authority_valid") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "authority_valid") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.imp (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "authority_valid") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "last_authorized_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "last_tick") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000))))))), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.imp (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "holder") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "lease_epoch") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "lease_expiry") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.imp (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "holder") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "lease_epoch") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "lease_expiry") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1001000000)))), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.or (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "expiry_notified") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "expiry_notified") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)))], conserves := [], releases := [] }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "wasm_int", stepBudget := { linNum := 8, linDen := 1, logMul := 0, quadMul := 0, constVal := 512 }, maxEffects := 1, maxMemBytes := 2359296, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [("audit_tier", "canonical")] }

def candidateContract : WrelaTargets.Isa.WasmTarget.WasmAppContract :=
  { profile := .wasm_int_private, layout := WrelaTargets.Isa.WasmTarget.standardPrivateLayout, entryName := "handle_frame", entrySig := .i32PairToI32, expectedDigest := some [0xc6, 0x0b, 0xc2, 0x54, 0x66, 0xb8, 0xca, 0x9e, 0xa6, 0xe0, 0x40, 0x6a, 0x93, 0xe4, 0x35, 0x97, 0x92, 0x5f, 0x7f, 0x46, 0x93, 0x41, 0x95, 0x36, 0x50, 0xe4, 0x16, 0x5a, 0xa8, 0x81, 0xb0, 0x13], fuelLimit := 512, costBound := { alu := 128, mem := 36, branch := 32, mulDiv := 0, call := 0 } }

def candidateBytes : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x02, 0x01, 0x00, 0x05, 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x00, 0x0a, 0x82, 0x0b, 0x01, 0xff, 0x0a, 0x01, 0x05, 0x7e, 0x20, 0x00, 0x41, 0x01, 0x46, 0x04, 0x40, 0x20, 0x01, 0x41, 0x20, 0x46, 0x04, 0x40, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x02, 0x41, 0x88, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x41, 0x90, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x04, 0x41, 0x98, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x05, 0x05, 0x20, 0x01, 0x41, 0x18, 0x46, 0x04, 0x40, 0x42, 0x00, 0x21, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x41, 0x88, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x04, 0x41, 0x90, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x05, 0x05, 0x41, 0x7f, 0x0f, 0x0b, 0x0b, 0x05, 0x20, 0x00, 0x41, 0x02, 0x46, 0x04, 0x40, 0x20, 0x01, 0x41, 0x18, 0x46, 0x04, 0x40, 0x42, 0x01, 0x21, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x41, 0x88, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x04, 0x41, 0x90, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x05, 0x05, 0x41, 0x7f, 0x0f, 0x0b, 0x05, 0x20, 0x00, 0x41, 0x03, 0x46, 0x04, 0x40, 0x20, 0x01, 0x41, 0x10, 0x46, 0x04, 0x40, 0x42, 0x02, 0x21, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x41, 0x88, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x04, 0x05, 0x41, 0x7f, 0x0f, 0x0b, 0x05, 0x20, 0x00, 0x41, 0x04, 0x46, 0x04, 0x40, 0x20, 0x01, 0x41, 0x10, 0x46, 0x04, 0x40, 0x42, 0x03, 0x21, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x41, 0x88, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x04, 0x05, 0x41, 0x7f, 0x0f, 0x0b, 0x05, 0x20, 0x00, 0x41, 0x05, 0x46, 0x04, 0x40, 0x20, 0x01, 0x41, 0x18, 0x46, 0x04, 0x40, 0x42, 0x04, 0x21, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x41, 0x88, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x04, 0x41, 0x90, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x05, 0x05, 0x41, 0x7f, 0x0f, 0x0b, 0x05, 0x41, 0x7f, 0x0f, 0x0b, 0x0b, 0x0b, 0x0b, 0x0b, 0x20, 0x02, 0x50, 0x04, 0x40, 0x20, 0x03, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x04, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x04, 0x42, 0xc0, 0x84, 0x3d, 0x56, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x05, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xb8, 0x20, 0x29, 0x03, 0x00, 0x42, 0x01, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x29, 0x03, 0x00, 0x20, 0x05, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x29, 0x03, 0x00, 0x41, 0xa0, 0x20, 0x29, 0x03, 0x00, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x29, 0x03, 0x00, 0x41, 0xa8, 0x20, 0x29, 0x03, 0x00, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x80, 0x20, 0x29, 0x03, 0x00, 0x42, 0x00, 0x52, 0x41, 0xb0, 0x20, 0x29, 0x03, 0x00, 0x41, 0x90, 0x20, 0x29, 0x03, 0x00, 0x54, 0x71, 0x41, 0x88, 0x20, 0x29, 0x03, 0x00, 0x20, 0x05, 0x51, 0x71, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xb0, 0x20, 0x29, 0x03, 0x00, 0x20, 0x04, 0x7c, 0x21, 0x06, 0x41, 0x80, 0x20, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x88, 0x20, 0x20, 0x05, 0x37, 0x03, 0x00, 0x41, 0x90, 0x20, 0x20, 0x06, 0x37, 0x03, 0x00, 0x41, 0xc0, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x05, 0x37, 0x03, 0x00, 0x41, 0x80, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0xc0, 0x81, 0x01, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x90, 0xc0, 0x81, 0x01, 0x20, 0x05, 0x37, 0x03, 0x00, 0x41, 0x98, 0xc0, 0x81, 0x01, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0x88, 0x80, 0x80, 0x80, 0x02, 0x0f, 0x0b, 0x20, 0x02, 0x42, 0x01, 0x51, 0x04, 0x40, 0x20, 0x03, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x04, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x05, 0x42, 0x80, 0x94, 0xeb, 0xdc, 0x03, 0x56, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xb8, 0x20, 0x29, 0x03, 0x00, 0x42, 0x01, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x29, 0x03, 0x00, 0x20, 0x04, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x29, 0x03, 0x00, 0x41, 0xa0, 0x20, 0x29, 0x03, 0x00, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x29, 0x03, 0x00, 0x41, 0xa8, 0x20, 0x29, 0x03, 0x00, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x05, 0x41, 0xb0, 0x20, 0x29, 0x03, 0x00, 0x54, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x80, 0x20, 0x29, 0x03, 0x00, 0x20, 0x03, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x88, 0x20, 0x29, 0x03, 0x00, 0x20, 0x04, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x05, 0x41, 0x90, 0x20, 0x29, 0x03, 0x00, 0x5a, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xb0, 0x20, 0x20, 0x05, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0x08, 0x0f, 0x0b, 0x20, 0x02, 0x42, 0x02, 0x51, 0x04, 0x40, 0x20, 0x03, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x04, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xb8, 0x20, 0x29, 0x03, 0x00, 0x42, 0x01, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x80, 0x20, 0x29, 0x03, 0x00, 0x20, 0x03, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x29, 0x03, 0x00, 0x41, 0xa0, 0x20, 0x29, 0x03, 0x00, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x88, 0x20, 0x29, 0x03, 0x00, 0x20, 0x04, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x29, 0x03, 0x00, 0x20, 0x04, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x80, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x90, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xc0, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0x80, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0xc0, 0x81, 0x01, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x90, 0xc0, 0x81, 0x01, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0x98, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0x80, 0x80, 0x80, 0x02, 0x0f, 0x0b, 0x20, 0x02, 0x42, 0x03, 0x51, 0x04, 0x40, 0x20, 0x03, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x04, 0x42, 0x80, 0x94, 0xeb, 0xdc, 0x03, 0x56, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x03, 0x41, 0xa8, 0x20, 0x29, 0x03, 0x00, 0x54, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x29, 0x03, 0x00, 0x21, 0x06, 0x20, 0x03, 0x20, 0x06, 0x54, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x03, 0x20, 0x06, 0x56, 0x04, 0x40, 0x41, 0x98, 0x20, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0xa8, 0x20, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0xb0, 0x20, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0xb8, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x05, 0x20, 0x04, 0x41, 0xb0, 0x20, 0x29, 0x03, 0x00, 0x54, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0xa8, 0x20, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0xb0, 0x20, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0x80, 0x20, 0x29, 0x03, 0x00, 0x42, 0x00, 0x56, 0x41, 0x88, 0x20, 0x29, 0x03, 0x00, 0x20, 0x03, 0x51, 0x71, 0x20, 0x04, 0x41, 0x90, 0x20, 0x29, 0x03, 0x00, 0x5a, 0x71, 0x04, 0x40, 0x41, 0xc0, 0x20, 0x42, 0x01, 0x37, 0x03, 0x00, 0x0b, 0x0b, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0x80, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0xc0, 0x81, 0x01, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x90, 0xc0, 0x81, 0x01, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0x98, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0x80, 0x80, 0x80, 0x02, 0x0f, 0x0b, 0x20, 0x02, 0x42, 0x04, 0x51, 0x04, 0x40, 0x20, 0x03, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x04, 0x42, 0x80, 0x94, 0xeb, 0xdc, 0x03, 0x56, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xb8, 0x20, 0x29, 0x03, 0x00, 0x42, 0x00, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x29, 0x03, 0x00, 0x20, 0x03, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x03, 0x41, 0xa0, 0x20, 0x29, 0x03, 0x00, 0x58, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xa8, 0x20, 0x29, 0x03, 0x00, 0x20, 0x03, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x04, 0x41, 0xb0, 0x20, 0x29, 0x03, 0x00, 0x54, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x05, 0x42, 0x07, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x80, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x90, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xa0, 0x20, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0xb0, 0x20, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0xb8, 0x20, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0xc0, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x80, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0xc0, 0x81, 0x01, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x90, 0xc0, 0x81, 0x01, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0x98, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0x80, 0x80, 0x80, 0x02, 0x0f, 0x0b, 0x41, 0x7f, 0x0b]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 128 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 36 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 32 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

set_option maxRecDepth 8192 in
theorem candidate_bytes_exact :
  candidateBytes = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x02, 0x01, 0x00, 0x05, 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x00, 0x0a, 0x82, 0x0b, 0x01, 0xff, 0x0a, 0x01, 0x05, 0x7e, 0x20, 0x00, 0x41, 0x01, 0x46, 0x04, 0x40, 0x20, 0x01, 0x41, 0x20, 0x46, 0x04, 0x40, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x02, 0x41, 0x88, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x41, 0x90, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x04, 0x41, 0x98, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x05, 0x05, 0x20, 0x01, 0x41, 0x18, 0x46, 0x04, 0x40, 0x42, 0x00, 0x21, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x41, 0x88, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x04, 0x41, 0x90, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x05, 0x05, 0x41, 0x7f, 0x0f, 0x0b, 0x0b, 0x05, 0x20, 0x00, 0x41, 0x02, 0x46, 0x04, 0x40, 0x20, 0x01, 0x41, 0x18, 0x46, 0x04, 0x40, 0x42, 0x01, 0x21, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x41, 0x88, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x04, 0x41, 0x90, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x05, 0x05, 0x41, 0x7f, 0x0f, 0x0b, 0x05, 0x20, 0x00, 0x41, 0x03, 0x46, 0x04, 0x40, 0x20, 0x01, 0x41, 0x10, 0x46, 0x04, 0x40, 0x42, 0x02, 0x21, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x41, 0x88, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x04, 0x05, 0x41, 0x7f, 0x0f, 0x0b, 0x05, 0x20, 0x00, 0x41, 0x04, 0x46, 0x04, 0x40, 0x20, 0x01, 0x41, 0x10, 0x46, 0x04, 0x40, 0x42, 0x03, 0x21, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x41, 0x88, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x04, 0x05, 0x41, 0x7f, 0x0f, 0x0b, 0x05, 0x20, 0x00, 0x41, 0x05, 0x46, 0x04, 0x40, 0x20, 0x01, 0x41, 0x18, 0x46, 0x04, 0x40, 0x42, 0x04, 0x21, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x41, 0x88, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x04, 0x41, 0x90, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x05, 0x05, 0x41, 0x7f, 0x0f, 0x0b, 0x05, 0x41, 0x7f, 0x0f, 0x0b, 0x0b, 0x0b, 0x0b, 0x0b, 0x20, 0x02, 0x50, 0x04, 0x40, 0x20, 0x03, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x04, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x04, 0x42, 0xc0, 0x84, 0x3d, 0x56, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x05, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xb8, 0x20, 0x29, 0x03, 0x00, 0x42, 0x01, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x29, 0x03, 0x00, 0x20, 0x05, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x29, 0x03, 0x00, 0x41, 0xa0, 0x20, 0x29, 0x03, 0x00, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x29, 0x03, 0x00, 0x41, 0xa8, 0x20, 0x29, 0x03, 0x00, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x80, 0x20, 0x29, 0x03, 0x00, 0x42, 0x00, 0x52, 0x41, 0xb0, 0x20, 0x29, 0x03, 0x00, 0x41, 0x90, 0x20, 0x29, 0x03, 0x00, 0x54, 0x71, 0x41, 0x88, 0x20, 0x29, 0x03, 0x00, 0x20, 0x05, 0x51, 0x71, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xb0, 0x20, 0x29, 0x03, 0x00, 0x20, 0x04, 0x7c, 0x21, 0x06, 0x41, 0x80, 0x20, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x88, 0x20, 0x20, 0x05, 0x37, 0x03, 0x00, 0x41, 0x90, 0x20, 0x20, 0x06, 0x37, 0x03, 0x00, 0x41, 0xc0, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x05, 0x37, 0x03, 0x00, 0x41, 0x80, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0xc0, 0x81, 0x01, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x90, 0xc0, 0x81, 0x01, 0x20, 0x05, 0x37, 0x03, 0x00, 0x41, 0x98, 0xc0, 0x81, 0x01, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0x88, 0x80, 0x80, 0x80, 0x02, 0x0f, 0x0b, 0x20, 0x02, 0x42, 0x01, 0x51, 0x04, 0x40, 0x20, 0x03, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x04, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x05, 0x42, 0x80, 0x94, 0xeb, 0xdc, 0x03, 0x56, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xb8, 0x20, 0x29, 0x03, 0x00, 0x42, 0x01, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x29, 0x03, 0x00, 0x20, 0x04, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x29, 0x03, 0x00, 0x41, 0xa0, 0x20, 0x29, 0x03, 0x00, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x29, 0x03, 0x00, 0x41, 0xa8, 0x20, 0x29, 0x03, 0x00, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x05, 0x41, 0xb0, 0x20, 0x29, 0x03, 0x00, 0x54, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x80, 0x20, 0x29, 0x03, 0x00, 0x20, 0x03, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x88, 0x20, 0x29, 0x03, 0x00, 0x20, 0x04, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x05, 0x41, 0x90, 0x20, 0x29, 0x03, 0x00, 0x5a, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xb0, 0x20, 0x20, 0x05, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0x08, 0x0f, 0x0b, 0x20, 0x02, 0x42, 0x02, 0x51, 0x04, 0x40, 0x20, 0x03, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x04, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xb8, 0x20, 0x29, 0x03, 0x00, 0x42, 0x01, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x80, 0x20, 0x29, 0x03, 0x00, 0x20, 0x03, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x29, 0x03, 0x00, 0x41, 0xa0, 0x20, 0x29, 0x03, 0x00, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x88, 0x20, 0x29, 0x03, 0x00, 0x20, 0x04, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x29, 0x03, 0x00, 0x20, 0x04, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x80, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x90, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xc0, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0x80, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0xc0, 0x81, 0x01, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x90, 0xc0, 0x81, 0x01, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0x98, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0x80, 0x80, 0x80, 0x02, 0x0f, 0x0b, 0x20, 0x02, 0x42, 0x03, 0x51, 0x04, 0x40, 0x20, 0x03, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x04, 0x42, 0x80, 0x94, 0xeb, 0xdc, 0x03, 0x56, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x03, 0x41, 0xa8, 0x20, 0x29, 0x03, 0x00, 0x54, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x29, 0x03, 0x00, 0x21, 0x06, 0x20, 0x03, 0x20, 0x06, 0x54, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x03, 0x20, 0x06, 0x56, 0x04, 0x40, 0x41, 0x98, 0x20, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0xa8, 0x20, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0xb0, 0x20, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0xb8, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x05, 0x20, 0x04, 0x41, 0xb0, 0x20, 0x29, 0x03, 0x00, 0x54, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0xa8, 0x20, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0xb0, 0x20, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0x80, 0x20, 0x29, 0x03, 0x00, 0x42, 0x00, 0x56, 0x41, 0x88, 0x20, 0x29, 0x03, 0x00, 0x20, 0x03, 0x51, 0x71, 0x20, 0x04, 0x41, 0x90, 0x20, 0x29, 0x03, 0x00, 0x5a, 0x71, 0x04, 0x40, 0x41, 0xc0, 0x20, 0x42, 0x01, 0x37, 0x03, 0x00, 0x0b, 0x0b, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0x80, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0xc0, 0x81, 0x01, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x90, 0xc0, 0x81, 0x01, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0x98, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0x80, 0x80, 0x80, 0x02, 0x0f, 0x0b, 0x20, 0x02, 0x42, 0x04, 0x51, 0x04, 0x40, 0x20, 0x03, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x04, 0x42, 0x80, 0x94, 0xeb, 0xdc, 0x03, 0x56, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xb8, 0x20, 0x29, 0x03, 0x00, 0x42, 0x00, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x29, 0x03, 0x00, 0x20, 0x03, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x03, 0x41, 0xa0, 0x20, 0x29, 0x03, 0x00, 0x58, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xa8, 0x20, 0x29, 0x03, 0x00, 0x20, 0x03, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x04, 0x41, 0xb0, 0x20, 0x29, 0x03, 0x00, 0x54, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x05, 0x42, 0x07, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x80, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x90, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xa0, 0x20, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0xb0, 0x20, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0xb8, 0x20, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0xc0, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x80, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0xc0, 0x81, 0x01, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x90, 0xc0, 0x81, 0x01, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0x98, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0x80, 0x80, 0x80, 0x02, 0x0f, 0x0b, 0x41, 0x7f, 0x0b] := rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 128 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 36 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 32 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := rfl

namespace LeaseTimerWasmProof

private def leaseSha256 : List UInt8 :=
  [0xc6, 0x0b, 0xc2, 0x54, 0x66, 0xb8, 0xca, 0x9e, 0xa6, 0xe0, 0x40, 0x6a, 0x93, 0xe4, 0x35, 0x97, 0x92, 0x5f, 0x7f, 0x46, 0x93, 0x41, 0x95, 0x36, 0x50, 0xe4, 0x16, 0x5a, 0xa8, 0x81, 0xb0, 0x13]

private def ma8 : MemArg := { align := 3, offset := 0 }
private def retNeg1 : List Instr := [.i32_const 0xFFFFFFFF#32, .return_]
private def ld64 (addr : BitVec 32) : List Instr := [.i32_const addr, .i64_load ma8]
private def st64Local (addr : BitVec 32) (loc : Nat) : List Instr :=
  [.i32_const addr, .local_get loc, .i64_store ma8]
private def st64Const (addr : BitVec 32) (v : BitVec 64) : List Instr :=
  [.i32_const addr, .i64_const v, .i64_store ma8]

private def h0Body : List Instr :=
  [.local_get 3, .i64_eqz, .if_ .empty retNeg1 none] ++
  [.local_get 4, .i64_eqz, .if_ .empty retNeg1 none] ++
  [.local_get 4, .i64_const 1000000#64, .i64_gt_u, .if_ .empty retNeg1 none] ++
  [.local_get 5, .i64_eqz, .if_ .empty retNeg1 none] ++
  ld64 0x001038#32 ++ [.i64_const 1#64, .i64_ne, .if_ .empty retNeg1 none] ++
  ld64 0x001018#32 ++ [.local_get 5, .i64_ne, .if_ .empty retNeg1 none] ++
  ld64 0x001018#32 ++ ld64 0x001020#32 ++ [.i64_ne, .if_ .empty retNeg1 none] ++
  ld64 0x001018#32 ++ ld64 0x001028#32 ++ [.i64_ne, .if_ .empty retNeg1 none] ++
  ld64 0x001000#32 ++ [.i64_const 0#64, .i64_ne] ++
  ld64 0x001030#32 ++ ld64 0x001010#32 ++ [.i64_lt_u, .i32_and] ++
  ld64 0x001008#32 ++ [.local_get 5, .i64_eq, .i32_and, .if_ .empty retNeg1 none] ++
  ld64 0x001030#32 ++ [.local_get 4, .i64_add, .local_set 6] ++
  st64Local 0x001000#32 3 ++
  st64Local 0x001008#32 5 ++
  st64Local 0x001010#32 6 ++
  st64Const 0x001040#32 0#64 ++
  st64Local 0x104000#32 5 ++
  st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++ st64Local 0x206010#32 5 ++ st64Local 0x206018#32 4 ++
  [.i32_const 0x20000008#32, .return_]

private def h1Body : List Instr :=
  [.local_get 3, .i64_eqz, .if_ .empty retNeg1 none] ++
  [.local_get 4, .i64_eqz, .if_ .empty retNeg1 none] ++
  [.local_get 5, .i64_const 1000000000#64, .i64_gt_u, .if_ .empty retNeg1 none] ++
  ld64 0x001038#32 ++ [.i64_const 1#64, .i64_ne, .if_ .empty retNeg1 none] ++
  ld64 0x001018#32 ++ [.local_get 4, .i64_ne, .if_ .empty retNeg1 none] ++
  ld64 0x001018#32 ++ ld64 0x001020#32 ++ [.i64_ne, .if_ .empty retNeg1 none] ++
  ld64 0x001018#32 ++ ld64 0x001028#32 ++ [.i64_ne, .if_ .empty retNeg1 none] ++
  [.local_get 5] ++ ld64 0x001030#32 ++ [.i64_lt_u, .if_ .empty retNeg1 none] ++
  ld64 0x001000#32 ++ [.local_get 3, .i64_ne, .if_ .empty retNeg1 none] ++
  ld64 0x001008#32 ++ [.local_get 4, .i64_ne, .if_ .empty retNeg1 none] ++
  [.local_get 5] ++ ld64 0x001010#32 ++ [.i64_ge_u, .if_ .empty retNeg1 none] ++
  st64Local 0x001030#32 5 ++
  st64Local 0x104000#32 4 ++
  [.i32_const 0x00000008#32, .return_]

private def h2Body : List Instr :=
  [.local_get 3, .i64_eqz, .if_ .empty retNeg1 none] ++
  [.local_get 4, .i64_eqz, .if_ .empty retNeg1 none] ++
  ld64 0x001038#32 ++ [.i64_const 1#64, .i64_ne, .if_ .empty retNeg1 none] ++
  ld64 0x001000#32 ++ [.local_get 3, .i64_ne, .if_ .empty retNeg1 none] ++
  ld64 0x001018#32 ++ ld64 0x001020#32 ++ [.i64_ne, .if_ .empty retNeg1 none] ++
  ld64 0x001008#32 ++ [.local_get 4, .i64_ne, .if_ .empty retNeg1 none] ++
  ld64 0x001018#32 ++ [.local_get 4, .i64_ne, .if_ .empty retNeg1 none] ++
  st64Const 0x001000#32 0#64 ++
  st64Const 0x001008#32 0#64 ++
  st64Const 0x001010#32 0#64 ++
  st64Const 0x001040#32 0#64 ++
  st64Local 0x104000#32 4 ++
  st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++ st64Local 0x206010#32 4 ++ st64Const 0x206018#32 0#64 ++
  [.i32_const 0x20000008#32, .return_]

private def h3Body : List Instr :=
  [.local_get 3, .i64_eqz, .if_ .empty retNeg1 none] ++
  [.local_get 4, .i64_const 1000000000#64, .i64_gt_u, .if_ .empty retNeg1 none] ++
  [.local_get 3] ++ ld64 0x001028#32 ++ [.i64_lt_u, .if_ .empty retNeg1 none] ++
  ld64 0x001018#32 ++ [.local_set 6] ++
  [.local_get 3, .local_get 6, .i64_lt_u, .if_ .empty retNeg1 none] ++
  [.local_get 3, .local_get 6, .i64_gt_u, .if_ .empty
    (st64Local 0x001018#32 3 ++
     st64Local 0x001028#32 3 ++
     st64Local 0x001030#32 4 ++
     st64Const 0x001038#32 0#64)
    (some
      ([.local_get 4] ++ ld64 0x001030#32 ++ [.i64_lt_u, .if_ .empty retNeg1 none] ++
       st64Local 0x001018#32 3 ++
       st64Local 0x001028#32 3 ++
       st64Local 0x001030#32 4 ++
       ld64 0x001000#32 ++ [.i64_const 0#64, .i64_gt_u] ++
       ld64 0x001008#32 ++ [.local_get 3, .i64_eq, .i32_and] ++
       [.local_get 4] ++ ld64 0x001010#32 ++ [.i64_ge_u, .i32_and,
       .if_ .empty (st64Const 0x001040#32 1#64) none]))] ++
  st64Local 0x104000#32 4 ++
  st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++ st64Local 0x206010#32 4 ++ st64Const 0x206018#32 0#64 ++
  [.i32_const 0x20000008#32, .return_]

private def h4Body : List Instr :=
  [.local_get 3, .i64_eqz, .if_ .empty retNeg1 none] ++
  [.local_get 4, .i64_const 1000000000#64, .i64_gt_u, .if_ .empty retNeg1 none] ++
  ld64 0x001038#32 ++ [.i64_const 0#64, .i64_ne, .if_ .empty retNeg1 none] ++
  ld64 0x001018#32 ++ [.local_get 3, .i64_ne, .if_ .empty retNeg1 none] ++
  [.local_get 3] ++ ld64 0x001020#32 ++ [.i64_le_u, .if_ .empty retNeg1 none] ++
  ld64 0x001028#32 ++ [.local_get 3, .i64_ne, .if_ .empty retNeg1 none] ++
  [.local_get 4] ++ ld64 0x001030#32 ++ [.i64_lt_u, .if_ .empty retNeg1 none] ++
  [.local_get 5, .i64_const 7#64, .i64_ne, .if_ .empty retNeg1 none] ++
  st64Const 0x001000#32 0#64 ++
  st64Const 0x001008#32 0#64 ++
  st64Const 0x001010#32 0#64 ++
  st64Local 0x001020#32 3 ++
  st64Local 0x001030#32 4 ++
  st64Const 0x001038#32 1#64 ++
  st64Const 0x001040#32 0#64 ++
  st64Local 0x104000#32 3 ++
  st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++ st64Local 0x206010#32 4 ++ st64Const 0x206018#32 0#64 ++
  [.i32_const 0x20000008#32, .return_]

private def postDispatchTail : List Instr :=
  [ .local_get 2, .i64_eqz, .if_ .empty h0Body none
  , .local_get 2, .i64_const 1#64, .i64_eq, .if_ .empty h1Body none
  , .local_get 2, .i64_const 2#64, .i64_eq, .if_ .empty h2Body none
  , .local_get 2, .i64_const 3#64, .i64_eq, .if_ .empty h3Body none
  , .local_get 2, .i64_const 4#64, .i64_eq, .if_ .empty h4Body none
  , .i32_const 0xFFFFFFFF#32 ]

private def leaseWasmBody : List Instr :=
  [ .local_get 0, .i32_const 1#32, .i32_eq
  , .if_ .empty
      ([ .local_get 1, .i32_const 32#32, .i32_eq
       , .if_ .empty
           (ld64 0x002000#32 ++ [.local_set 2] ++
            ld64 0x002008#32 ++ [.local_set 3] ++
            ld64 0x002010#32 ++ [.local_set 4] ++
            ld64 0x002018#32 ++ [.local_set 5])
           (some
             [ .local_get 1, .i32_const 24#32, .i32_eq
             , .if_ .empty
                 ([.i64_const 0#64, .local_set 2] ++
                  ld64 0x002000#32 ++ [.local_set 3] ++
                  ld64 0x002008#32 ++ [.local_set 4] ++
                  ld64 0x002010#32 ++ [.local_set 5])
                 (some retNeg1) ]) ])
      (some
        [ .local_get 0, .i32_const 2#32, .i32_eq
        , .if_ .empty
            [ .local_get 1, .i32_const 24#32, .i32_eq
            , .if_ .empty
                ([.i64_const 1#64, .local_set 2] ++
                 ld64 0x002000#32 ++ [.local_set 3] ++
                 ld64 0x002008#32 ++ [.local_set 4] ++
                 ld64 0x002010#32 ++ [.local_set 5])
                (some retNeg1) ]
            (some
              [ .local_get 0, .i32_const 3#32, .i32_eq
              , .if_ .empty
                  [ .local_get 1, .i32_const 16#32, .i32_eq
                  , .if_ .empty
                      ([.i64_const 2#64, .local_set 2] ++
                       ld64 0x002000#32 ++ [.local_set 3] ++
                       ld64 0x002008#32 ++ [.local_set 4])
                      (some retNeg1) ]
                  (some
                    [ .local_get 0, .i32_const 4#32, .i32_eq
                    , .if_ .empty
                        [ .local_get 1, .i32_const 16#32, .i32_eq
                        , .if_ .empty
                            ([.i64_const 3#64, .local_set 2] ++
                             ld64 0x002000#32 ++ [.local_set 3] ++
                             ld64 0x002008#32 ++ [.local_set 4])
                            (some retNeg1) ]
                        (some
                          [ .local_get 0, .i32_const 5#32, .i32_eq
                          , .if_ .empty
                              [ .local_get 1, .i32_const 24#32, .i32_eq
                              , .if_ .empty
                                  ([.i64_const 4#64, .local_set 2] ++
                                   ld64 0x002000#32 ++ [.local_set 3] ++
                                   ld64 0x002008#32 ++ [.local_set 4] ++
                                   ld64 0x002010#32 ++ [.local_set 5])
                                  (some retNeg1) ]
                              (some retNeg1) ]) ]) ]) ]) ] ++ postDispatchTail

private def leaseWasmMod : WasmModule :=
  { types := [{ params := [.i32, .i32], results := [.i32] }]
    funcs := [0]
    memory := some { minPages := 36, maxPages := 36 }
    exports :=
      [ { name := "memory", desc := .mem 0 }
      , { name := "handle_frame", desc := .func 0 } ]
    codes :=
      [ { locals := [{ count := 5, ty := .i64 }]
          body := leaseWasmBody } ] }

private theorem lease_bytes_eq_encode : candidateBytes = encodeModule leaseWasmMod := by
  decide +kernel

mutual
private def checkInstrEnc : Instr → Bool
  | .block _ body => checkInstrsEnc body
  | .loop _ body => checkInstrsEnc body
  | .if_ _ tb none => checkInstrsEnc tb
  | .if_ _ tb (some eb) => checkInstrsEnc tb && checkInstrsEnc eb
  | .br l | .br_if l | .call l | .local_get l | .local_set l | .local_tee l => decide (l < 2 ^ 32)
  | .i32_load m | .i64_load m
  | .i32_load8_s m | .i32_load8_u m | .i32_load16_s m | .i32_load16_u m
  | .i64_load8_s m | .i64_load8_u m | .i64_load16_s m | .i64_load16_u m
  | .i64_load32_s m | .i64_load32_u m
  | .i32_store m | .i64_store m
  | .i32_store8 m | .i32_store16 m
  | .i64_store8 m | .i64_store16 m | .i64_store32 m =>
      decide (m.align < 2 ^ 32) && decide (m.offset < 2 ^ 32)
  | _ => true

private def checkInstrsEnc : List Instr → Bool
  | [] => true
  | i :: rest => checkInstrEnc i && checkInstrsEnc rest
end

mutual
private theorem checkInstrEnc_sound (i : Instr) (h : checkInstrEnc i = true) : i.Encodable := by
  cases i with
  | block _ body => exact checkInstrsEnc_sound body h
  | loop _ body => exact checkInstrsEnc_sound body h
  | if_ _ tb eb =>
    cases eb with
    | none => exact checkInstrsEnc_sound tb h
    | some e =>
      simp only [checkInstrEnc, Bool.and_eq_true] at h
      exact ⟨checkInstrsEnc_sound tb h.1, checkInstrsEnc_sound e h.2⟩
  | br l | br_if l | call l | local_get l | local_set l | local_tee l =>
    simpa [checkInstrEnc, Instr.Encodable] using h
  | i32_load m | i64_load m
  | i32_load8_s m | i32_load8_u m | i32_load16_s m | i32_load16_u m
  | i64_load8_s m | i64_load8_u m | i64_load16_s m | i64_load16_u m
  | i64_load32_s m | i64_load32_u m
  | i32_store m | i64_store m
  | i32_store8 m | i32_store16 m
  | i64_store8 m | i64_store16 m | i64_store32 m =>
    simpa [checkInstrEnc, Instr.Encodable] using h
  | _ => trivial

private theorem checkInstrsEnc_sound (is : List Instr) (h : checkInstrsEnc is = true) : InstrsEncodable is := by
  cases is with
  | nil => trivial
  | cons i rest =>
    simp only [checkInstrsEnc, Bool.and_eq_true] at h
    exact ⟨checkInstrEnc_sound i h.1, checkInstrsEnc_sound rest h.2⟩
end

private theorem lease_mod_encodable : leaseWasmMod.Encodable := by
  refine ⟨by decide, ?_, by decide, by decide, ?_, by decide, ?_, by decide, ?_,
          by decide +kernel, by decide, ?_, by decide +kernel⟩
  · intro ft hft; simp [leaseWasmMod] at hft; subst hft; decide
  · intro f hf; simp [leaseWasmMod] at hf; subst hf; decide
  · intro lim hlim; simp [leaseWasmMod] at hlim; subst hlim; decide
  · intro e he
    simp [leaseWasmMod] at he
    rcases he with rfl | rfl <;> exact ⟨by decide +kernel, by decide, by decide +kernel⟩
  · intro fb hfb
    simp [leaseWasmMod] at hfb; subst hfb
    refine ⟨by decide, ?_, checkInstrsEnc_sound leaseWasmBody (by decide +kernel), by decide +kernel⟩
    intro d hd; simp at hd; subst hd; decide

private theorem lease_decode_ok : decodeModule candidateBytes = .ok leaseWasmMod := by
  rw [lease_bytes_eq_encode]
  exact decodeModule_encodeModule leaseWasmMod lease_mod_encodable

private theorem lease_validate_mod_ok :
    validateModule leaseWasmMod = .ok { mod := leaseWasmMod } := by
  have h : (validateFuncList leaseWasmMod leaseWasmMod.funcs leaseWasmMod.codes).isOk = true := by
    decide +kernel
  unfold validateModule
  cases hf : validateFuncList leaseWasmMod leaseWasmMod.funcs leaseWasmMod.codes with
  | error e => rw [hf] at h; cases h
  | ok u => cases u; rfl

private theorem lease_validate_private_ok :
    validatePrivateApp candidateContract candidateBytes (some leaseSha256) =
      .ok { mod := leaseWasmMod } := by
  unfold validatePrivateApp validatePrivateAppBody
  rw [lease_decode_ok]
  dsimp only
  rw [lease_validate_mod_ok]
  rfl

/-! ### 2. Lease Invariant & State Environment Helpers -/

private abbrev Word64 := BitVec 64

private theorem ofNat64_toNat_eq (w : Word64) : BitVec.ofNat 64 w.toNat = w :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt])

private theorem boolToI32_and (a b : Bool) :
    (match boolToI32 a, boolToI32 b with | .i32 x, .i32 y => Val.i32 (x &&& y) | _, _ => .i32 0#32) =
    boolToI32 (a && b) := by
  cases a <;> cases b <;> rfl

private def mkEnv (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word64) : CanonEnv :=
  [("holder", .u64 s0.toNat),
   ("lease_epoch", .u64 s1.toNat),
   ("lease_expiry", .u64 s2.toNat),
   ("last_epoch", .u64 s3.toNat),
   ("last_authorized_epoch", .u64 s4.toNat),
   ("max_observed_epoch", .u64 s5.toNat),
   ("last_tick", .u64 s6.toNat),
   ("authority_valid", .u64 s7.toNat),
   ("expiry_notified", .u64 s8.toNat)]

private structure LeaseInv (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word64) : Prop where
  ep_pos     : 0 < s3.toNat
  ep_max     : s3 = s5
  auth_le    : s4.toNat ≤ s5.toNat
  av_bin     : s7 = 0#64 ∨ s7 = 1#64
  av_auth    : s7 = 1#64 → s4 = s3
  tick_le    : s6.toNat ≤ 1000000000
  free_clean : s0 = 0#64 → s1 = 0#64 ∧ s2 = 0#64
  held_ok    : 0 < s0.toNat → 0 < s1.toNat ∧ s2.toNat ≤ 1001000000
  notif_bin  : s8 = 0#64 ∨ s8 = 1#64

private theorem inv_extract (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word64)
    (hInv : (toTransitionContract canonicalBehavior).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)) :
    LeaseInv s0 s1 s2 s3 s4 s5 s6 s7 s8 := by
  have hi0 := hInv _ (List.Mem.head _)
  unfold evalProp at hi0
  simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hi0
  rcases hi0 with ⟨hEpPos, hEpMax, hAuthLe, hAvBin, hAvAuth, hTickLe⟩
  have hEpMax' : s3 = s5 := BitVec.eq_of_toNat_eq hEpMax
  have hAvBin' : s7 = 0#64 ∨ s7 = 1#64 := by
    rcases hAvBin with h0 | h1
    · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using h0))
    · exact Or.inr (BitVec.eq_of_toNat_eq (by simpa using h1))
  have hAvAuth' : s7 = 1#64 → s4 = s3 := by
    intro hs7
    have h7n : s7.toNat = 1 := by rw [hs7]; rfl
    rcases hAvAuth with hne | heq
    · exact absurd h7n hne
    · exact BitVec.eq_of_toNat_eq heq
  have hFree : s0 = 0#64 → s1 = 0#64 ∧ s2 = 0#64 := by
    intro hs0
    have hi1 := hInv _ (List.Mem.tail _ (List.Mem.head _))
    unfold evalProp at hi1
    simp [hs0, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hi1
    exact ⟨BitVec.eq_of_toNat_eq (by simpa using hi1.1), BitVec.eq_of_toNat_eq (by simpa using hi1.2)⟩
  have hHeld : 0 < s0.toNat → 0 < s1.toNat ∧ s2.toNat ≤ 1001000000 := by
    intro hs0
    have hi2 := hInv _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    unfold evalProp at hi2
    simp [hs0, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, u64InRange] at hi2
    exact hi2
  have hNotif : s8 = 0#64 ∨ s8 = 1#64 := by
    have hi3 := hInv _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    unfold evalProp at hi3
    simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hi3
    rcases hi3 with h0 | h1
    · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using h0))
    · exact Or.inr (BitVec.eq_of_toNat_eq (by simpa using h1))
  exact ⟨hEpPos, hEpMax', hAuthLe, hAvBin', hAvAuth', hTickLe, hFree, hHeld, hNotif⟩

private theorem inv_make (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word64)
    (h : LeaseInv s0 s1 s2 s3 s4 s5 s6 s7 s8) :
    (toTransitionContract canonicalBehavior).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8) := by
  intro invE hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  have h5pos : 0 < s5.toNat := by rw [← h.ep_max]; exact h.ep_pos
  rcases hMem with rfl | rfl | rfl | rfl
  · unfold evalProp
    rcases h.av_bin with h7 | h7
    · simp [h5pos, h.ep_max, h.auth_le, h7, h.tick_le, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
    · have ha := h.av_auth h7
      simp [h5pos, h.ep_max, h7, ha, h.tick_le, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
  · unfold evalProp
    by_cases h0 : s0 = 0#64
    · have ⟨h1, h2⟩ := h.free_clean h0
      simp [h0, h1, h2, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
    · have h0n : s0.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz))
      simp [h0n, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
  · unfold evalProp
    by_cases h0 : 0 < s0.toNat
    · have ⟨h1, h2⟩ := h.held_ok h0
      simp [h0, h1, h2, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, u64InRange]
    · simp [h0, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, u64InRange]
  · unfold evalProp
    rcases h.notif_bin with h8 | h8
    · simp [h8, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
    · simp [h8, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]


/-! ### 3. Linear-Memory Slot & Region Helpers -/

private theorem readBytes_append (m : WasmMem) (base a b : Nat) :
    readBytes m base (a + b) = readBytes m base a ++ readBytes m (base + a) b := by
  induction a generalizing base with
  | zero => simp [readBytes]
  | succ n ih =>
    have h1 : n + 1 + b = (n + b) + 1 := by omega
    rw [h1]
    simp only [readBytes, List.cons_append]
    congr 1
    rw [ih (base + 1)]
    have h2 : base + 1 + n = base + (n + 1) := by omega
    rw [h2]

private theorem loadBytesNat_of_readBytes_u64 (m : WasmMem) (ea : Nat) (x : Word64)
    (hfit : ea + 8 ≤ m.bytes.size) (hr : readBytes m ea 8 = encodeU64LE x) :
    m.loadBytesNat ea 8 = .ok x.toNat := by
  rw [loadBytesNat_8 m ea hfit]
  simp only [readBytes, encodeU64LE, List.cons.injEq] at hr
  rcases hr with ⟨b0, b1, b2, b3, b4, b5, b6, b7, _⟩
  rw [b0, b1, b2, b3, b4, b5, b6, b7]
  have hmod : ∀ n : Nat, (UInt8.ofNat (n % 256)).toNat = n % 256 := fun n => by
    have : n % 256 < 256 := Nat.mod_lt _ (by decide)
    simp [Nat.mod_eq_of_lt this]
  simp only [hmod]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  apply congrArg Except.ok
  omega

private theorem readBytes_split_two (m : WasmMem) (base : Nat) (x y : Word64)
    (h : readBytes m base 16 = encodeU64LE x ++ encodeU64LE y) :
    readBytes m base 8 = encodeU64LE x ∧ readBytes m (base + 8) 8 = encodeU64LE y := by
  have hsp : readBytes m base 16 = readBytes m base 8 ++ readBytes m (base + 8) 8 :=
    readBytes_append m base 8 8
  rw [hsp] at h
  exact List.append_inj h (by simp [readBytes_length, encodeU64LE_length])

private structure StateSlots (m : WasmMem) (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word64) : Prop where
  sz : m.bytes.size = 2359296
  r0 : readBytes m 0x001000 8 = encodeU64LE s0
  r1 : readBytes m 0x001008 8 = encodeU64LE s1
  r2 : readBytes m 0x001010 8 = encodeU64LE s2
  r3 : readBytes m 0x001018 8 = encodeU64LE s3
  r4 : readBytes m 0x001020 8 = encodeU64LE s4
  r5 : readBytes m 0x001028 8 = encodeU64LE s5
  r6 : readBytes m 0x001030 8 = encodeU64LE s6
  r7 : readBytes m 0x001038 8 = encodeU64LE s7
  r8 : readBytes m 0x001040 8 = encodeU64LE s8

private theorem StateSlots.read72 {m : WasmMem} {s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word64}
    (h : StateSlots m s0 s1 s2 s3 s4 s5 s6 s7 s8) :
    readBytes m 0x001000 72 = encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8] := by
  have h1 : readBytes m 0x001000 72 =
      readBytes m 0x001000 8 ++ (readBytes m 0x001008 8 ++ (readBytes m 0x001010 8 ++
      (readBytes m 0x001018 8 ++ (readBytes m 0x001020 8 ++ (readBytes m 0x001028 8 ++
      (readBytes m 0x001030 8 ++ (readBytes m 0x001038 8 ++ readBytes m 0x001040 8))))))) := by
    rw [show (72 : Nat) = 8 + 64 by rfl, readBytes_append,
        show (64 : Nat) = 8 + 56 by rfl, readBytes_append,
        show (56 : Nat) = 8 + 48 by rfl, readBytes_append,
        show (48 : Nat) = 8 + 40 by rfl, readBytes_append,
        show (40 : Nat) = 8 + 32 by rfl, readBytes_append,
        show (32 : Nat) = 8 + 24 by rfl, readBytes_append,
        show (24 : Nat) = 8 + 16 by rfl, readBytes_append,
        show (16 : Nat) = 8 + 8 by rfl, readBytes_append]
  rw [h1, h.r0, h.r1, h.r2, h.r3, h.r4, h.r5, h.r6, h.r7, h.r8]
  simp [encodeWordsLE]

private theorem StateSlots.decode9 {m : WasmMem} {s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word64}
    (h : StateSlots m s0 s1 s2 s3 s4 s5 s6 s7 s8) :
    decodeWordsLE 9 (readBytes m 0x001000 72) = some [s0, s1, s2, s3, s4, s5, s6, s7, s8] := by
  rw [h.read72]
  exact decodeWordsLE_encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]

private theorem StateSlots.of_read72 {m : WasmMem} {s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word64}
    (hsz : m.bytes.size = 2359296)
    (h72 : readBytes m 0x001000 72 = encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]) :
    StateSlots m s0 s1 s2 s3 s4 s5 s6 s7 s8 := by
  have split1 : ∀ (base n : Nat) (x : Word64) (rest : List UInt8),
      readBytes m base (8 + n) = encodeU64LE x ++ rest →
      readBytes m base 8 = encodeU64LE x ∧ readBytes m (base + 8) n = rest := by
    intro base n x rest heq
    rw [readBytes_append] at heq
    exact List.append_inj heq (by simp [readBytes_length, encodeU64LE_length])
  simp only [encodeWordsLE, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h72
  have ⟨r0, h64⟩ := split1 0x001000 64 s0 _ h72
  have ⟨r1, h56⟩ := split1 0x001008 56 s1 _ h64
  have ⟨r2, h48⟩ := split1 0x001010 48 s2 _ h56
  have ⟨r3, h40⟩ := split1 0x001018 40 s3 _ h48
  have ⟨r4, h32⟩ := split1 0x001020 32 s4 _ h40
  have ⟨r5, h24⟩ := split1 0x001028 24 s5 _ h32
  have ⟨r6, h16⟩ := split1 0x001030 16 s6 _ h24
  have ⟨r7, r8⟩  := readBytes_split_two m 0x001038 s7 s8 h16
  exact ⟨hsz, r0, r1, r2, r3, r4, r5, r6, r7, r8⟩

private theorem prepared_state_slots (initMem : WasmMem)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word64) (inputBytes entropyBytes : List UInt8)
    (hsz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (_hin : inputBytes.length ≤ standardPrivateLayout.inputRegion.len) :
    let m0 := preparePrivateMem standardPrivateLayout initMem
      (encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]) inputBytes entropyBytes
    StateSlots m0 s0 s1 s2 s3 s4 s5 s6 s7 s8 := by
  intro m0
  have hmemEq : standardPrivateLayout.memBytes = 2359296 := rfl
  have hm0sz : m0.bytes.size = 2359296 := by
    rw [← hmemEq, ← hsz]
    exact preparePrivateMem_size standardPrivateLayout initMem
      (encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]) inputBytes entropyBytes
  apply StateSlots.of_read72 hm0sz
  dsimp only [m0, preparePrivateMem, standardPrivateLayout]
  rw [readBytes_writeBytes_disjoint _ 0x20A000 0x001000 72 entropyBytes (Or.inr (by decide)),
      readBytes_writeBytes_disjoint _ 0x002000 0x001000 72 inputBytes (Or.inr (by decide))]
  have hfit : 0x001000 + (encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]).length ≤ initMem.bytes.size := by
    rw [hsz, hmemEq, encodeWordsLE_length]; simp only [List.length_cons, List.length_nil]; decide
  have hex := readBytes_writeBytes_exact initMem 0x001000
    (encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]) hfit
  have hlen72 : (encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]).length = 72 := by
    rw [encodeWordsLE_length]; rfl
  rw [hlen72] at hex
  exact hex

private theorem prepared_input_2 (initMem : WasmMem) (stateBytes entropyBytes : List UInt8) (a0 a1 : Word64)
    (hsz : initMem.bytes.size = standardPrivateLayout.memBytes) :
    let m0 := preparePrivateMem standardPrivateLayout initMem stateBytes (encodeWordsLE [a0, a1]) entropyBytes
    m0.loadBytesNat 0x002000 8 = .ok a0.toNat ∧ m0.loadBytesNat 0x002008 8 = .ok a1.toNat := by
  intro m0
  have hmemEq : standardPrivateLayout.memBytes = 2359296 := rfl
  have hm0sz : m0.bytes.size = 2359296 := by
    rw [← hmemEq, ← hsz]
    exact preparePrivateMem_size standardPrivateLayout initMem stateBytes (encodeWordsLE [a0, a1]) entropyBytes
  have h16 : readBytes m0 0x002000 16 = encodeU64LE a0 ++ encodeU64LE a1 := by
    dsimp only [m0, preparePrivateMem, standardPrivateLayout]
    rw [readBytes_writeBytes_disjoint _ 0x20A000 0x002000 16 entropyBytes (Or.inr (by decide))]
    have hfit : 0x002000 + (encodeWordsLE [a0, a1]).length ≤ (writeBytes initMem 0x001000 stateBytes).bytes.size := by
      rw [writeBytes_size, hsz, hmemEq, encodeWordsLE_length]; simp only [List.length_cons, List.length_nil]; decide
    have hex := readBytes_writeBytes_exact (writeBytes initMem 0x001000 stateBytes) 0x002000 (encodeWordsLE [a0, a1]) hfit
    have hlen16 : (encodeWordsLE [a0, a1]).length = 16 := by rw [encodeWordsLE_length]; rfl
    rw [hlen16] at hex
    simpa [encodeWordsLE] using hex
  have ⟨r0, r1⟩ := readBytes_split_two m0 0x002000 a0 a1 h16
  exact ⟨loadBytesNat_of_readBytes_u64 m0 0x002000 a0 (by omega) r0,
         loadBytesNat_of_readBytes_u64 m0 0x002008 a1 (by omega) r1⟩

private theorem prepared_input_3 (initMem : WasmMem) (stateBytes entropyBytes : List UInt8) (a0 a1 a2 : Word64)
    (hsz : initMem.bytes.size = standardPrivateLayout.memBytes) :
    let m0 := preparePrivateMem standardPrivateLayout initMem stateBytes (encodeWordsLE [a0, a1, a2]) entropyBytes
    m0.loadBytesNat 0x002000 8 = .ok a0.toNat ∧
    m0.loadBytesNat 0x002008 8 = .ok a1.toNat ∧
    m0.loadBytesNat 0x002010 8 = .ok a2.toNat := by
  intro m0
  have hmemEq : standardPrivateLayout.memBytes = 2359296 := rfl
  have hm0sz : m0.bytes.size = 2359296 := by
    rw [← hmemEq, ← hsz]
    exact preparePrivateMem_size standardPrivateLayout initMem stateBytes (encodeWordsLE [a0, a1, a2]) entropyBytes
  have h24 : readBytes m0 0x002000 24 = encodeU64LE a0 ++ (encodeU64LE a1 ++ encodeU64LE a2) := by
    dsimp only [m0, preparePrivateMem, standardPrivateLayout]
    rw [readBytes_writeBytes_disjoint _ 0x20A000 0x002000 24 entropyBytes (Or.inr (by decide))]
    have hfit : 0x002000 + (encodeWordsLE [a0, a1, a2]).length ≤ (writeBytes initMem 0x001000 stateBytes).bytes.size := by
      rw [writeBytes_size, hsz, hmemEq, encodeWordsLE_length]; simp only [List.length_cons, List.length_nil]; decide
    have hex := readBytes_writeBytes_exact (writeBytes initMem 0x001000 stateBytes) 0x002000 (encodeWordsLE [a0, a1, a2]) hfit
    have hlen24 : (encodeWordsLE [a0, a1, a2]).length = 24 := by rw [encodeWordsLE_length]; rfl
    rw [hlen24] at hex
    simpa [encodeWordsLE] using hex
  rw [show (24 : Nat) = 8 + 16 by rfl, readBytes_append] at h24
  have ⟨r0, h16⟩ := List.append_inj h24 (by simp [readBytes_length, encodeU64LE_length])
  have ⟨r1, r2⟩ := readBytes_split_two m0 0x002008 a1 a2 h16
  exact ⟨loadBytesNat_of_readBytes_u64 m0 0x002000 a0 (by omega) r0,
         loadBytesNat_of_readBytes_u64 m0 0x002008 a1 (by omega) r1,
         loadBytesNat_of_readBytes_u64 m0 0x002010 a2 (by omega) r2⟩

private theorem StateSlots.store_outside {m m' : WasmMem} {s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word64}
    {ea v : Nat} (hs : StateSlots m s0 s1 s2 s3 s4 s5 s6 s7 s8)
    (hSt : m.storeBytesNat ea 8 v = .ok m') (hge : 0x001048 ≤ ea) :
    StateSlots m' s0 s1 s2 s3 s4 s5 s6 s7 s8 :=
  ⟨(storeBytesNat_size hSt).1.trans hs.sz,
   (storeBytesNat_readBytes_disjoint hSt (Or.inr (by omega))).trans hs.r0,
   (storeBytesNat_readBytes_disjoint hSt (Or.inr (by omega))).trans hs.r1,
   (storeBytesNat_readBytes_disjoint hSt (Or.inr (by omega))).trans hs.r2,
   (storeBytesNat_readBytes_disjoint hSt (Or.inr (by omega))).trans hs.r3,
   (storeBytesNat_readBytes_disjoint hSt (Or.inr (by omega))).trans hs.r4,
   (storeBytesNat_readBytes_disjoint hSt (Or.inr (by omega))).trans hs.r5,
   (storeBytesNat_readBytes_disjoint hSt (Or.inr (by omega))).trans hs.r6,
   (storeBytesNat_readBytes_disjoint hSt (Or.inr (by omega))).trans hs.r7,
   (storeBytesNat_readBytes_disjoint hSt (Or.inr (by omega))).trans hs.r8⟩

private theorem store_preserves_secret {m m' : WasmMem} {ea v : Nat}
    (hSt : m.storeBytesNat ea 8 v = .ok m') (hlt : ea + 8 ≤ 0x20E000) :
    readBytes m' standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
    readBytes m standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len :=
  storeBytesNat_readBytes_disjoint hSt (Or.inl hlt)

private theorem StateSlots.set_slot {m : WasmMem} {s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word64}
    (hs : StateSlots m s0 s1 s2 s3 s4 s5 s6 s7 s8) (idx : Nat) (v : Word64) (hidx : idx < 9) :
    ∃ m', m.storeBytesNat (0x001000 + 8 * idx) 8 v.toNat = .ok m' ∧
      m'.bytes.size = 2359296 ∧
      readBytes m' standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes m standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len ∧
      StateSlots m'
        (if idx = 0 then v else s0) (if idx = 1 then v else s1) (if idx = 2 then v else s2)
        (if idx = 3 then v else s3) (if idx = 4 then v else s4) (if idx = 5 then v else s5)
        (if idx = 6 then v else s6) (if idx = 7 then v else s7) (if idx = 8 then v else s8) := by
  have hfit : 0x001000 + 8 * idx + 8 ≤ m.bytes.size := by rw [hs.sz]; omega
  rcases storeBytesNat_8_u64_readBytes m (0x001000 + 8 * idx) v hfit with ⟨m', hSt, hSz, _, hRead, _⟩
  have hKeep : ∀ k : Nat, k < 9 → k ≠ idx →
      readBytes m' (0x001000 + 8 * k) 8 = readBytes m (0x001000 + 8 * k) 8 := by
    intro k _ hne
    exact storeBytesNat_readBytes_disjoint hSt (by omega)
  refine ⟨m', hSt, hSz.trans hs.sz, store_preserves_secret hSt (by omega), ?_⟩
  constructor
  · exact hSz.trans hs.sz
  · by_cases h : idx = 0
    · subst h; simpa using hRead
    · simpa [h] using (hKeep 0 (by decide) (Ne.symm h)).trans hs.r0
  · by_cases h : idx = 1
    · subst h; simpa using hRead
    · simpa [h] using (hKeep 1 (by decide) (Ne.symm h)).trans hs.r1
  · by_cases h : idx = 2
    · subst h; simpa using hRead
    · simpa [h] using (hKeep 2 (by decide) (Ne.symm h)).trans hs.r2
  · by_cases h : idx = 3
    · subst h; simpa using hRead
    · simpa [h] using (hKeep 3 (by decide) (Ne.symm h)).trans hs.r3
  · by_cases h : idx = 4
    · subst h; simpa using hRead
    · simpa [h] using (hKeep 4 (by decide) (Ne.symm h)).trans hs.r4
  · by_cases h : idx = 5
    · subst h; simpa using hRead
    · simpa [h] using (hKeep 5 (by decide) (Ne.symm h)).trans hs.r5
  · by_cases h : idx = 6
    · subst h; simpa using hRead
    · simpa [h] using (hKeep 6 (by decide) (Ne.symm h)).trans hs.r6
  · by_cases h : idx = 7
    · subst h; simpa using hRead
    · simpa [h] using (hKeep 7 (by decide) (Ne.symm h)).trans hs.r7
  · by_cases h : idx = 8
    · subst h; simpa using hRead
    · simpa [h] using (hKeep 8 (by decide) (Ne.symm h)).trans hs.r8

/-! ### 4. Symbolic Wasm Step Combinators -/

private def StepsTo (k : Nat) (s1 s2 : ExecState) : Prop :=
  ∀ fuel, k ≤ fuel →
    eraseObs (runWasmObsAux leaseWasmMod fuel s1 []) =
    eraseObs (runWasmObsAux leaseWasmMod (fuel - k) s2 [])

private def HaltsWith (k : Nat) (s1 : ExecState) (rv : BitVec 32) (fm : WasmMem) (c : WasmCostVec) : Prop :=
  ∀ fuel, k ≤ fuel →
    eraseObs (runWasmObsAux leaseWasmMod fuel s1 []) = .ok [.i32 rv] fm c

private theorem StepsTo.trans {k1 k2 : Nat} {s1 s2 s3 : ExecState}
    (h1 : StepsTo k1 s1 s2) (h2 : StepsTo k2 s2 s3) : StepsTo (k1 + k2) s1 s3 := by
  intro fuel hle
  rw [h1 fuel (by omega), h2 (fuel - k1) (by omega), Nat.sub_sub]

private theorem StepsTo.halt {k1 k2 : Nat} {s1 s2 : ExecState} {rv : BitVec 32} {fm : WasmMem} {c : WasmCostVec}
    (h1 : StepsTo k1 s1 s2) (h2 : HaltsWith k2 s2 rv fm c) : HaltsWith (k1 + k2) s1 rv fm c := by
  intro fuel hle
  rw [h1 fuel (by omega)]
  exact h2 (fuel - k1) (by omega)

private theorem StepsTo.step1 {s1 s2 : ExecState} {evs : List WasmObsEvent}
    (h : stepWasmObs leaseWasmMod s1 = .cont s2 evs) : StepsTo 1 s1 s2 := by
  intro fuel hle
  cases fuel with
  | zero => omega
  | succ f =>
    rw [show f + 1 - 1 = f by omega]
    conv => lhs; arg 1; unfold runWasmObsAux
    rw [h]
    dsimp only
    exact runWasmObsAux_obs_independent leaseWasmMod f s2 (evs.reverse ++ []) []

private theorem HaltsWith.step1 {s1 : ExecState} {rv : BitVec 32} {fm : WasmMem} {c : WasmCostVec}
    {evs : List WasmObsEvent}
    (h : stepWasmObs leaseWasmMod s1 = .halt [.i32 rv] fm c evs) : HaltsWith 1 s1 rv fm c := by
  intro fuel hle
  cases fuel with
  | zero => omega
  | succ f =>
    unfold runWasmObsAux
    rw [h]
    rfl

private def mkS (mem : WasmMem) (cost : WasmCostVec) (locs : Array Val) (labels : List LabelFrame) : ExecState :=
  { mem := mem, cost := cost, frames := [{ locals := locs, resultArity := 1, labels := labels }] }

private def mkTop (mem : WasmMem) (cost : WasmCostVec) (locs : Array Val) (vals : List Val) (rest : List Instr)
    (outer : List LabelFrame) : ExecState :=
  mkS mem cost locs ({ kind := .if_, arity := 0, resultArity := 0, vals := vals, rest := rest } :: outer)

private def mkFunc (mem : WasmMem) (cost : WasmCostVec) (locs : Array Val) (vals : List Val) (rest : List Instr) : ExecState :=
  mkS mem cost locs [{ kind := .func, arity := 1, resultArity := 1, vals := vals, rest := rest }]

private theorem step_ld64_top {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {vals : List Val} {rest : List Instr} {outer : List LabelFrame}
    (addr : BitVec 32) {v : Word64}
    (hLd : mem.loadBytesNat addr.toNat 8 = .ok v.toNat) :
    StepsTo 2 (mkTop mem cost locs vals (.i32_const addr :: .i64_load ma8 :: rest) outer)
              (mkTop mem (cost.add { alu := 1, mem := 1 }) locs (.i64 v :: vals) rest outer) := by
  have s1 : StepsTo 1 (mkTop mem cost locs vals (.i32_const addr :: .i64_load ma8 :: rest) outer)
      (mkTop mem (cost.add { alu := 1 }) locs (.i32 addr :: vals) (.i64_load ma8 :: rest) outer) :=
    StepsTo.step1 rfl
  have s2 : StepsTo 1 (mkTop mem (cost.add { alu := 1 }) locs (.i32 addr :: vals) (.i64_load ma8 :: rest) outer)
      (mkTop mem (cost.add { alu := 1, mem := 1 }) locs (.i64 v :: vals) rest outer) := by
    apply StepsTo.step1 (evs := [.memLoad addr.toNat 8])
    unfold stepWasmObs execLoad mkTop mkS ma8
    dsimp only
    rw [Nat.add_zero, hLd]
    dsimp only
    rw [ofNat64_toNat_eq]
    have hc : (cost.add { alu := 1 }).add { mem := 1 } = cost.add { alu := 1, mem := 1 } := by
      cases cost; simp [WasmCostVec.add]
    rw [hc]; rfl
  exact s1.trans s2

private theorem step_st64_top {mem mem' : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {vals : List Val} {rest : List Instr} {outer : List LabelFrame}
    (addr : BitVec 32) {v : Word64}
    (hSt : mem.storeBytesNat addr.toNat 8 v.toNat = .ok mem') :
    StepsTo 1 (mkTop mem cost locs (.i64 v :: .i32 addr :: vals) (.i64_store ma8 :: rest) outer)
              (mkTop mem' (cost.add { mem := 1 }) locs vals rest outer) := by
  apply StepsTo.step1 (evs := [.memStore addr.toNat 8])
  unfold stepWasmObs execStore64 mkTop mkS ma8
  dsimp only
  rw [Nat.add_zero, hSt]
  rfl

private theorem step_st64Const_top {mem mem' : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {vals : List Val} {rest : List Instr} {outer : List LabelFrame}
    (addr : BitVec 32) {v : Word64}
    (hSt : mem.storeBytesNat addr.toNat 8 v.toNat = .ok mem') :
    StepsTo 3 (mkTop mem cost locs vals (.i32_const addr :: .i64_const v :: .i64_store ma8 :: rest) outer)
              (mkTop mem' (cost.add { alu := 2, mem := 1 }) locs vals rest outer) := by
  have s1 : StepsTo 1 (mkTop mem cost locs vals (.i32_const addr :: .i64_const v :: .i64_store ma8 :: rest) outer)
      (mkTop mem (cost.add { alu := 1 }) locs (.i32 addr :: vals) (.i64_const v :: .i64_store ma8 :: rest) outer) :=
    StepsTo.step1 rfl
  have s2 : StepsTo 1 (mkTop mem (cost.add { alu := 1 }) locs (.i32 addr :: vals) (.i64_const v :: .i64_store ma8 :: rest) outer)
      (mkTop mem ((cost.add { alu := 1 }).add { alu := 1 }) locs (.i64 v :: .i32 addr :: vals) (.i64_store ma8 :: rest) outer) :=
    StepsTo.step1 rfl
  have s3 := step_st64_top (cost := (cost.add { alu := 1 }).add { alu := 1 }) (locs := locs) (vals := vals) (rest := rest) (outer := outer) addr hSt
  have hc : ((cost.add { alu := 1 }).add { alu := 1 }).add { mem := 1 } = cost.add { alu := 2, mem := 1 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s3
  exact (s1.trans s2).trans s3

private theorem step_st64Local_top {mem mem' : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {vals : List Val} {rest : List Instr} {outer : List LabelFrame}
    (addr : BitVec 32) {l : Nat} {v : Word64}
    (hLoc : locs[l]? = some (.i64 v))
    (hSt : mem.storeBytesNat addr.toNat 8 v.toNat = .ok mem') :
    StepsTo 3 (mkTop mem cost locs vals (.i32_const addr :: .local_get l :: .i64_store ma8 :: rest) outer)
              (mkTop mem' (cost.add { alu := 2, mem := 1 }) locs vals rest outer) := by
  have s1 : StepsTo 1 (mkTop mem cost locs vals (.i32_const addr :: .local_get l :: .i64_store ma8 :: rest) outer)
      (mkTop mem (cost.add { alu := 1 }) locs (.i32 addr :: vals) (.local_get l :: .i64_store ma8 :: rest) outer) :=
    StepsTo.step1 rfl
  have s2 : StepsTo 1 (mkTop mem (cost.add { alu := 1 }) locs (.i32 addr :: vals) (.local_get l :: .i64_store ma8 :: rest) outer)
      (mkTop mem ((cost.add { alu := 1 }).add { alu := 1 }) locs (.i64 v :: .i32 addr :: vals) (.i64_store ma8 :: rest) outer) := by
    apply StepsTo.step1 (evs := [])
    unfold stepWasmObs mkTop mkS; dsimp only; rw [hLoc]; rfl
  have s3 := step_st64_top (cost := (cost.add { alu := 1 }).add { alu := 1 }) (locs := locs) (vals := vals) (rest := rest) (outer := outer) addr hSt
  have hc : ((cost.add { alu := 1 }).add { alu := 1 }).add { mem := 1 } = cost.add { alu := 2, mem := 1 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s3
  exact (s1.trans s2).trans s3

private theorem step_if_skip_top {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {vals : List Val} {tb rest : List Instr} {outer : List LabelFrame} :
    StepsTo 2 (mkTop mem cost locs (.i32 0#32 :: vals) (.if_ .empty tb none :: rest) outer)
              (mkTop mem (cost.add { branch := 1 }) locs vals rest outer) :=
  (StepsTo.step1 (evs := [.branch false]) rfl).trans (StepsTo.step1 (evs := []) rfl)

private theorem step_if_enter_top {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {vals : List Val} {tb rest : List Instr} {eb : Option (List Instr)} {outer : List LabelFrame} :
    StepsTo 1 (mkTop mem cost locs (.i32 1#32 :: vals) (.if_ .empty tb eb :: rest) outer)
              (mkTop mem (cost.add { branch := 1 }) locs [] tb
                ({ kind := .if_, arity := 0, resultArity := 0, vals := vals, rest := rest } :: outer)) :=
  StepsTo.step1 (evs := [.branch true]) rfl

private theorem step_if_else_top {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {vals : List Val} {tb eb rest : List Instr} {outer : List LabelFrame} :
    StepsTo 1 (mkTop mem cost locs (.i32 0#32 :: vals) (.if_ .empty tb (some eb) :: rest) outer)
              (mkTop mem (cost.add { branch := 1 }) locs [] eb
                ({ kind := .if_, arity := 0, resultArity := 0, vals := vals, rest := rest } :: outer)) :=
  StepsTo.step1 (evs := [.branch false]) rfl

private theorem halt_if_retNeg1_top {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {vals : List Val} {rest : List Instr} {outer : List LabelFrame} :
    HaltsWith 3 (mkTop mem cost locs (.i32 1#32 :: vals) (.if_ .empty retNeg1 none :: rest) outer)
      0xFFFFFFFF#32 mem (cost.add { alu := 1, branch := 2 }) := by
  have s1 : StepsTo 1 (mkTop mem cost locs (.i32 1#32 :: vals) (.if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem (cost.add { branch := 1 }) locs [] retNeg1
        ({ kind := .if_, arity := 0, resultArity := 0, vals := vals, rest := rest } :: outer)) :=
    StepsTo.step1 (evs := [.branch true]) rfl
  have s2 : StepsTo 1 (mkTop mem (cost.add { branch := 1 }) locs [] retNeg1
        ({ kind := .if_, arity := 0, resultArity := 0, vals := vals, rest := rest } :: outer))
      (mkTop mem ((cost.add { branch := 1 }).add { alu := 1 }) locs [.i32 0xFFFFFFFF#32] [.return_]
        ({ kind := .if_, arity := 0, resultArity := 0, vals := vals, rest := rest } :: outer)) :=
    StepsTo.step1 rfl
  have s3 : HaltsWith 1 (mkTop mem ((cost.add { branch := 1 }).add { alu := 1 }) locs [.i32 0xFFFFFFFF#32] [.return_]
        ({ kind := .if_, arity := 0, resultArity := 0, vals := vals, rest := rest } :: outer))
      0xFFFFFFFF#32 mem (cost.add { alu := 1, branch := 2 }) := by
    have hc : ((cost.add { branch := 1 }).add { alu := 1 }).add { branch := 1 } = cost.add { alu := 1, branch := 2 } := by
      cases cost; simp [WasmCostVec.add]
    rw [← hc]
    exact HaltsWith.step1 (evs := [.ret, .halt (((cost.add { branch := 1 }).add { alu := 1 }).add { branch := 1 })])
      (by simp [stepWasmObs, finishCallFrame, mkTop, mkS])
  exact (s1.trans s2).halt s3

private theorem halt_ret_top {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {vals : List Val} {rest : List Instr} {outer : List LabelFrame} {rv : BitVec 32} :
    HaltsWith 2 (mkTop mem cost locs vals (.i32_const rv :: .return_ :: rest) outer)
      rv mem (cost.add { alu := 1, branch := 1 }) := by
  have s1 : StepsTo 1 (mkTop mem cost locs vals (.i32_const rv :: .return_ :: rest) outer)
      (mkTop mem (cost.add { alu := 1 }) locs (.i32 rv :: vals) (.return_ :: rest) outer) :=
    StepsTo.step1 rfl
  have s2 : HaltsWith 1 (mkTop mem (cost.add { alu := 1 }) locs (.i32 rv :: vals) (.return_ :: rest) outer)
      rv mem (cost.add { alu := 1, branch := 1 }) := by
    have hc : (cost.add { alu := 1 }).add { branch := 1 } = cost.add { alu := 1, branch := 1 } := by
      cases cost; simp [WasmCostVec.add]
    rw [← hc]
    exact HaltsWith.step1 (evs := [.ret, .halt ((cost.add { alu := 1 }).add { branch := 1 })])
      (by simp [stepWasmObs, finishCallFrame, mkTop, mkS])
  exact s1.halt s2

private theorem step_local_get_top {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {vals : List Val} {rest : List Instr} {outer : List LabelFrame} {l : Nat} {v : Val}
    (hLoc : locs[l]? = some v) :
    StepsTo 1 (mkTop mem cost locs vals (.local_get l :: rest) outer)
              (mkTop mem (cost.add { alu := 1 }) locs (v :: vals) rest outer) := by
  apply StepsTo.step1 (evs := [])
  unfold stepWasmObs mkTop mkS; dsimp only; rw [hLoc]; rfl

private theorem step_local_set_top {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {vals : List Val} {rest : List Instr} {outer : List LabelFrame} {l : Nat} {v : Val}
    (hLt : l < locs.size) :
    StepsTo 1 (mkTop mem cost locs (v :: vals) (.local_set l :: rest) outer)
              (mkTop mem (cost.add { alu := 1 }) (locs.set! l v) vals rest outer) := by
  apply StepsTo.step1 (evs := [])
  unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [hLt]

private theorem step_i64_const_top {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {vals : List Val} {rest : List Instr} {outer : List LabelFrame} (c : Word64) :
    StepsTo 1 (mkTop mem cost locs vals (.i64_const c :: rest) outer)
              (mkTop mem (cost.add { alu := 1 }) locs (.i64 c :: vals) rest outer) :=
  StepsTo.step1 rfl

private theorem step_i64_add_top {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {vals : List Val} {rest : List Instr} {outer : List LabelFrame} (a b : Word64) :
    StepsTo 1 (mkTop mem cost locs (.i64 b :: .i64 a :: vals) (.i64_add :: rest) outer)
              (mkTop mem (cost.add { alu := 1 }) locs (.i64 (a + b) :: vals) rest outer) :=
  StepsTo.step1 rfl

private theorem step_i64_gt_u_top_true {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {vals : List Val} {rest : List Instr} {outer : List LabelFrame} {a b : Word64}
    (h : b.toNat < a.toNat) :
    StepsTo 1 (mkTop mem cost locs (.i64 b :: .i64 a :: vals) (.i64_gt_u :: rest) outer)
              (mkTop mem (cost.add { alu := 1 }) locs (.i32 1#32 :: vals) rest outer) := by
  apply StepsTo.step1 (evs := [])
  have hb : decide (b.toNat < a.toNat) = true := decide_eq_true h
  unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [hb, boolToI32]

private theorem step_i64_gt_u_top_false {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {vals : List Val} {rest : List Instr} {outer : List LabelFrame} {a b : Word64}
    (h : ¬ (b.toNat < a.toNat)) :
    StepsTo 1 (mkTop mem cost locs (.i64 b :: .i64 a :: vals) (.i64_gt_u :: rest) outer)
              (mkTop mem (cost.add { alu := 1 }) locs (.i32 0#32 :: vals) rest outer) := by
  apply StepsTo.step1 (evs := [])
  have hb : decide (b.toNat < a.toNat) = false := decide_eq_false h
  unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [hb, boolToI32]

private theorem step_i32_and_top {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {vals : List Val} {rest : List Instr} {outer : List LabelFrame} (a b : BitVec 32) :
    StepsTo 1 (mkTop mem cost locs (.i32 b :: .i32 a :: vals) (.i32_and :: rest) outer)
              (mkTop mem (cost.add { alu := 1 }) locs (.i32 (a &&& b) :: vals) rest outer) :=
  StepsTo.step1 rfl

private theorem step_pop_empty_top {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {vals : List Val} {rest : List Instr} {more : List LabelFrame} :
    StepsTo 1 (mkTop mem cost locs [] [] ({ kind := .if_, arity := 0, resultArity := 0, vals := vals, rest := rest } :: more))
              (mkTop mem cost locs vals rest more) :=
  StepsTo.step1 (evs := []) rfl

/-! ### 4.5 Guard Combinators -/

private theorem step_g_eqz_pass {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {rest : List Instr} {outer : List LabelFrame} {l : Nat} {v : Word64}
    (hLoc : locs[l]? = some (.i64 v)) (hne : v ≠ 0#64) :
    StepsTo 4 (mkTop mem cost locs [] (.local_get l :: .i64_eqz :: .if_ .empty retNeg1 none :: rest) outer)
              (mkTop mem (cost.add { alu := 2, branch := 1 }) locs [] rest outer) := by
  have s1 := step_local_get_top (mem := mem) (cost := cost) (locs := locs) (vals := []) (rest := .i64_eqz :: .if_ .empty retNeg1 none :: rest) (outer := outer) hLoc
  have s2 : StepsTo 1 (mkTop mem (cost.add { alu := 1 }) locs [.i64 v] (.i64_eqz :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem ((cost.add { alu := 1 }).add { alu := 1 }) locs [.i32 0#32] (.if_ .empty retNeg1 none :: rest) outer) := by
    apply StepsTo.step1 (evs := [])
    have hb : (v == 0#64) = false := beq_false_of_ne hne
    unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [hb, boolToI32]
  have s3 := step_if_skip_top (mem := mem) (cost := (cost.add { alu := 1 }).add { alu := 1 }) (locs := locs) (vals := []) (tb := retNeg1) (rest := rest) (outer := outer)
  have hc : ((cost.add { alu := 1 }).add { alu := 1 }).add { branch := 1 } = cost.add { alu := 2, branch := 1 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s3
  exact (s1.trans s2).trans s3

private theorem step_g_loc_gt_const_pass {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {rest : List Instr} {outer : List LabelFrame} {l : Nat} {v c : Word64}
    (hLoc : locs[l]? = some (.i64 v)) (hle : v.toNat ≤ c.toNat) :
    StepsTo 5 (mkTop mem cost locs [] (.local_get l :: .i64_const c :: .i64_gt_u :: .if_ .empty retNeg1 none :: rest) outer)
              (mkTop mem (cost.add { alu := 3, branch := 1 }) locs [] rest outer) := by
  have s1 := step_local_get_top (mem := mem) (cost := cost) (locs := locs) (vals := []) (rest := .i64_const c :: .i64_gt_u :: .if_ .empty retNeg1 none :: rest) (outer := outer) hLoc
  have s2 := step_i64_const_top (mem := mem) (cost := cost.add { alu := 1 }) (locs := locs) (vals := [.i64 v]) (rest := .i64_gt_u :: .if_ .empty retNeg1 none :: rest) (outer := outer) c
  have s3 : StepsTo 1 (mkTop mem ((cost.add { alu := 1 }).add { alu := 1 }) locs [.i64 c, .i64 v] (.i64_gt_u :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem (((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }) locs [.i32 0#32] (.if_ .empty retNeg1 none :: rest) outer) := by
    apply StepsTo.step1 (evs := [])
    have hb : decide (c.toNat < v.toNat) = false := decide_eq_false (by omega)
    unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [hb, boolToI32]
  have s4 := step_if_skip_top (mem := mem) (cost := ((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }) (locs := locs) (vals := []) (tb := retNeg1) (rest := rest) (outer := outer)
  have hc : (((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 } = cost.add { alu := 3, branch := 1 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s4
  exact ((s1.trans s2).trans s3).trans s4

private theorem step_g_mem_ne_const_pass {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {rest : List Instr} {outer : List LabelFrame} (addr : BitVec 32) {v : Word64}
    (hLd : mem.loadBytesNat addr.toNat 8 = .ok v.toNat) :
    StepsTo 6 (mkTop mem cost locs [] (ld64 addr ++ [.i64_const v, .i64_ne, .if_ .empty retNeg1 none] ++ rest) outer)
              (mkTop mem (cost.add { alu := 3, mem := 1, branch := 1 }) locs [] rest outer) := by
  have s1 := step_ld64_top (cost := cost) (locs := locs) (vals := []) (rest := .i64_const v :: .i64_ne :: .if_ .empty retNeg1 none :: rest) (outer := outer) addr hLd
  have s2 := step_i64_const_top (mem := mem) (cost := cost.add { alu := 1, mem := 1 }) (locs := locs) (vals := [.i64 v]) (rest := .i64_ne :: .if_ .empty retNeg1 none :: rest) (outer := outer) v
  have s3 : StepsTo 1 (mkTop mem ((cost.add { alu := 1, mem := 1 }).add { alu := 1 }) locs [.i64 v, .i64 v] (.i64_ne :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem (((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }) locs [.i32 0#32] (.if_ .empty retNeg1 none :: rest) outer) := by
    apply StepsTo.step1 (evs := [])
    unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [boolToI32]
  have s4 := step_if_skip_top (mem := mem) (cost := ((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }) (locs := locs) (vals := []) (tb := retNeg1) (rest := rest) (outer := outer)
  have hc : (((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 } = cost.add { alu := 3, mem := 1, branch := 1 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s4
  exact ((s1.trans s2).trans s3).trans s4

private theorem halt_g_mem_ne_const_fail {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {rest : List Instr} {outer : List LabelFrame} (addr : BitVec 32) {v c : Word64}
    (hLd : mem.loadBytesNat addr.toNat 8 = .ok v.toNat) (hne : v ≠ c) :
    HaltsWith 7 (mkTop mem cost locs [] (ld64 addr ++ [.i64_const c, .i64_ne, .if_ .empty retNeg1 none] ++ rest) outer)
      0xFFFFFFFF#32 mem (cost.add { alu := 4, mem := 1, branch := 2 }) := by
  have s1 := step_ld64_top (cost := cost) (locs := locs) (vals := []) (rest := .i64_const c :: .i64_ne :: .if_ .empty retNeg1 none :: rest) (outer := outer) addr hLd
  have s2 := step_i64_const_top (mem := mem) (cost := cost.add { alu := 1, mem := 1 }) (locs := locs) (vals := [.i64 v]) (rest := .i64_ne :: .if_ .empty retNeg1 none :: rest) (outer := outer) c
  have s3 : StepsTo 1 (mkTop mem ((cost.add { alu := 1, mem := 1 }).add { alu := 1 }) locs [.i64 c, .i64 v] (.i64_ne :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem (((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }) locs [.i32 1#32] (.if_ .empty retNeg1 none :: rest) outer) := by
    apply StepsTo.step1 (evs := [])
    have hb : (v != c) = true := bne_iff_ne.mpr hne
    unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [hb, boolToI32]
  have s4 := halt_if_retNeg1_top (mem := mem) (cost := ((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }) (locs := locs) (vals := []) (rest := rest) (outer := outer)
  have hc : (((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1, branch := 2 } = cost.add { alu := 4, mem := 1, branch := 2 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s4
  exact ((s1.trans s2).trans s3).halt s4

private theorem step_g_mem_ne_loc_pass {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {rest : List Instr} {outer : List LabelFrame} (addr : BitVec 32) {l : Nat} {v : Word64}
    (hLd : mem.loadBytesNat addr.toNat 8 = .ok v.toNat) (hLoc : locs[l]? = some (.i64 v)) :
    StepsTo 6 (mkTop mem cost locs [] (ld64 addr ++ [.local_get l, .i64_ne, .if_ .empty retNeg1 none] ++ rest) outer)
              (mkTop mem (cost.add { alu := 3, mem := 1, branch := 1 }) locs [] rest outer) := by
  have s1 := step_ld64_top (cost := cost) (locs := locs) (vals := []) (rest := .local_get l :: .i64_ne :: .if_ .empty retNeg1 none :: rest) (outer := outer) addr hLd
  have s2 := step_local_get_top (mem := mem) (cost := cost.add { alu := 1, mem := 1 }) (locs := locs) (vals := [.i64 v]) (rest := .i64_ne :: .if_ .empty retNeg1 none :: rest) (outer := outer) hLoc
  have s3 : StepsTo 1 (mkTop mem ((cost.add { alu := 1, mem := 1 }).add { alu := 1 }) locs [.i64 v, .i64 v] (.i64_ne :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem (((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }) locs [.i32 0#32] (.if_ .empty retNeg1 none :: rest) outer) := by
    apply StepsTo.step1 (evs := [])
    unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [boolToI32]
  have s4 := step_if_skip_top (mem := mem) (cost := ((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }) (locs := locs) (vals := []) (tb := retNeg1) (rest := rest) (outer := outer)
  have hc : (((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 } = cost.add { alu := 3, mem := 1, branch := 1 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s4
  exact ((s1.trans s2).trans s3).trans s4

private theorem halt_g_mem_ne_loc_fail {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {rest : List Instr} {outer : List LabelFrame} (addr : BitVec 32) {l : Nat} {v lv : Word64}
    (hLd : mem.loadBytesNat addr.toNat 8 = .ok v.toNat) (hLoc : locs[l]? = some (.i64 lv)) (hne : v ≠ lv) :
    HaltsWith 7 (mkTop mem cost locs [] (ld64 addr ++ [.local_get l, .i64_ne, .if_ .empty retNeg1 none] ++ rest) outer)
      0xFFFFFFFF#32 mem (cost.add { alu := 4, mem := 1, branch := 2 }) := by
  have s1 := step_ld64_top (cost := cost) (locs := locs) (vals := []) (rest := .local_get l :: .i64_ne :: .if_ .empty retNeg1 none :: rest) (outer := outer) addr hLd
  have s2 := step_local_get_top (mem := mem) (cost := cost.add { alu := 1, mem := 1 }) (locs := locs) (vals := [.i64 v]) (rest := .i64_ne :: .if_ .empty retNeg1 none :: rest) (outer := outer) hLoc
  have s3 : StepsTo 1 (mkTop mem ((cost.add { alu := 1, mem := 1 }).add { alu := 1 }) locs [.i64 lv, .i64 v] (.i64_ne :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem (((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }) locs [.i32 1#32] (.if_ .empty retNeg1 none :: rest) outer) := by
    apply StepsTo.step1 (evs := [])
    have hb : (v != lv) = true := bne_iff_ne.mpr hne
    unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [hb, boolToI32]
  have s4 := halt_if_retNeg1_top (mem := mem) (cost := ((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }) (locs := locs) (vals := []) (rest := rest) (outer := outer)
  have hc : (((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1, branch := 2 } = cost.add { alu := 4, mem := 1, branch := 2 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s4
  exact ((s1.trans s2).trans s3).halt s4

private theorem step_g_mem_ne_mem_pass {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {rest : List Instr} {outer : List LabelFrame} (a1 a2 : BitVec 32) {v : Word64}
    (hLd1 : mem.loadBytesNat a1.toNat 8 = .ok v.toNat) (hLd2 : mem.loadBytesNat a2.toNat 8 = .ok v.toNat) :
    StepsTo 7 (mkTop mem cost locs [] (ld64 a1 ++ ld64 a2 ++ [.i64_ne, .if_ .empty retNeg1 none] ++ rest) outer)
              (mkTop mem (cost.add { alu := 3, mem := 2, branch := 1 }) locs [] rest outer) := by
  have s1 := step_ld64_top (cost := cost) (locs := locs) (vals := []) (rest := ld64 a2 ++ [.i64_ne, .if_ .empty retNeg1 none] ++ rest) (outer := outer) a1 hLd1
  have s2 := step_ld64_top (cost := cost.add { alu := 1, mem := 1 }) (locs := locs) (vals := [.i64 v]) (rest := .i64_ne :: .if_ .empty retNeg1 none :: rest) (outer := outer) a2 hLd2
  have s3 : StepsTo 1 (mkTop mem ((cost.add { alu := 1, mem := 1 }).add { alu := 1, mem := 1 }) locs [.i64 v, .i64 v] (.i64_ne :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem (((cost.add { alu := 1, mem := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }) locs [.i32 0#32] (.if_ .empty retNeg1 none :: rest) outer) := by
    apply StepsTo.step1 (evs := [])
    unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [boolToI32]
  have s4 := step_if_skip_top (mem := mem) (cost := ((cost.add { alu := 1, mem := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }) (locs := locs) (vals := []) (tb := retNeg1) (rest := rest) (outer := outer)
  have hc : (((cost.add { alu := 1, mem := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }).add { branch := 1 } = cost.add { alu := 3, mem := 2, branch := 1 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s4
  exact ((s1.trans s2).trans s3).trans s4

private theorem step_g_loc_lt_mem_pass {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {rest : List Instr} {outer : List LabelFrame} (addr : BitVec 32) {l : Nat} {lv mv : Word64}
    (hLoc : locs[l]? = some (.i64 lv)) (hLd : mem.loadBytesNat addr.toNat 8 = .ok mv.toNat) (hge : mv.toNat ≤ lv.toNat) :
    StepsTo 6 (mkTop mem cost locs [] ([.local_get l] ++ ld64 addr ++ [.i64_lt_u, .if_ .empty retNeg1 none] ++ rest) outer)
              (mkTop mem (cost.add { alu := 3, mem := 1, branch := 1 }) locs [] rest outer) := by
  have s1 := step_local_get_top (mem := mem) (cost := cost) (locs := locs) (vals := []) (rest := ld64 addr ++ [.i64_lt_u, .if_ .empty retNeg1 none] ++ rest) (outer := outer) hLoc
  have s2 := step_ld64_top (cost := cost.add { alu := 1 }) (locs := locs) (vals := [.i64 lv]) (rest := .i64_lt_u :: .if_ .empty retNeg1 none :: rest) (outer := outer) addr hLd
  have s3 : StepsTo 1 (mkTop mem ((cost.add { alu := 1 }).add { alu := 1, mem := 1 }) locs [.i64 mv, .i64 lv] (.i64_lt_u :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem (((cost.add { alu := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }) locs [.i32 0#32] (.if_ .empty retNeg1 none :: rest) outer) := by
    apply StepsTo.step1 (evs := [])
    have hb : decide (lv.toNat < mv.toNat) = false := decide_eq_false (by omega)
    unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [hb, boolToI32]
  have s4 := step_if_skip_top (mem := mem) (cost := ((cost.add { alu := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }) (locs := locs) (vals := []) (tb := retNeg1) (rest := rest) (outer := outer)
  have hc : (((cost.add { alu := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }).add { branch := 1 } = cost.add { alu := 3, mem := 1, branch := 1 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s4
  exact ((s1.trans s2).trans s3).trans s4

private theorem halt_g_loc_lt_mem_fail {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {rest : List Instr} {outer : List LabelFrame} (addr : BitVec 32) {l : Nat} {lv mv : Word64}
    (hLoc : locs[l]? = some (.i64 lv)) (hLd : mem.loadBytesNat addr.toNat 8 = .ok mv.toNat) (hlt : lv.toNat < mv.toNat) :
    HaltsWith 7 (mkTop mem cost locs [] ([.local_get l] ++ ld64 addr ++ [.i64_lt_u, .if_ .empty retNeg1 none] ++ rest) outer)
      0xFFFFFFFF#32 mem (cost.add { alu := 4, mem := 1, branch := 2 }) := by
  have s1 := step_local_get_top (mem := mem) (cost := cost) (locs := locs) (vals := []) (rest := ld64 addr ++ [.i64_lt_u, .if_ .empty retNeg1 none] ++ rest) (outer := outer) hLoc
  have s2 := step_ld64_top (cost := cost.add { alu := 1 }) (locs := locs) (vals := [.i64 lv]) (rest := .i64_lt_u :: .if_ .empty retNeg1 none :: rest) (outer := outer) addr hLd
  have s3 : StepsTo 1 (mkTop mem ((cost.add { alu := 1 }).add { alu := 1, mem := 1 }) locs [.i64 mv, .i64 lv] (.i64_lt_u :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem (((cost.add { alu := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }) locs [.i32 1#32] (.if_ .empty retNeg1 none :: rest) outer) := by
    apply StepsTo.step1 (evs := [])
    have hb : decide (lv.toNat < mv.toNat) = true := decide_eq_true hlt
    unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [hb, boolToI32]
  have s4 := halt_if_retNeg1_top (mem := mem) (cost := ((cost.add { alu := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }) (locs := locs) (vals := []) (rest := rest) (outer := outer)
  have hc : (((cost.add { alu := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1, branch := 2 } = cost.add { alu := 4, mem := 1, branch := 2 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s4
  exact ((s1.trans s2).trans s3).halt s4

private theorem step_g_loc_ge_mem_pass {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {rest : List Instr} {outer : List LabelFrame} (addr : BitVec 32) {l : Nat} {lv mv : Word64}
    (hLoc : locs[l]? = some (.i64 lv)) (hLd : mem.loadBytesNat addr.toNat 8 = .ok mv.toNat) (hlt : lv.toNat < mv.toNat) :
    StepsTo 6 (mkTop mem cost locs [] ([.local_get l] ++ ld64 addr ++ [.i64_ge_u, .if_ .empty retNeg1 none] ++ rest) outer)
              (mkTop mem (cost.add { alu := 3, mem := 1, branch := 1 }) locs [] rest outer) := by
  have s1 := step_local_get_top (mem := mem) (cost := cost) (locs := locs) (vals := []) (rest := ld64 addr ++ [.i64_ge_u, .if_ .empty retNeg1 none] ++ rest) (outer := outer) hLoc
  have s2 := step_ld64_top (cost := cost.add { alu := 1 }) (locs := locs) (vals := [.i64 lv]) (rest := .i64_ge_u :: .if_ .empty retNeg1 none :: rest) (outer := outer) addr hLd
  have s3 : StepsTo 1 (mkTop mem ((cost.add { alu := 1 }).add { alu := 1, mem := 1 }) locs [.i64 mv, .i64 lv] (.i64_ge_u :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem (((cost.add { alu := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }) locs [.i32 0#32] (.if_ .empty retNeg1 none :: rest) outer) := by
    apply StepsTo.step1 (evs := [])
    have hb : decide (mv.toNat ≤ lv.toNat) = false := decide_eq_false (by omega)
    unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [hb, boolToI32]
  have s4 := step_if_skip_top (mem := mem) (cost := ((cost.add { alu := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }) (locs := locs) (vals := []) (tb := retNeg1) (rest := rest) (outer := outer)
  have hc : (((cost.add { alu := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }).add { branch := 1 } = cost.add { alu := 3, mem := 1, branch := 1 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s4
  exact ((s1.trans s2).trans s3).trans s4

private theorem halt_g_loc_ge_mem_fail {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {rest : List Instr} {outer : List LabelFrame} (addr : BitVec 32) {l : Nat} {lv mv : Word64}
    (hLoc : locs[l]? = some (.i64 lv)) (hLd : mem.loadBytesNat addr.toNat 8 = .ok mv.toNat) (hge : mv.toNat ≤ lv.toNat) :
    HaltsWith 7 (mkTop mem cost locs [] ([.local_get l] ++ ld64 addr ++ [.i64_ge_u, .if_ .empty retNeg1 none] ++ rest) outer)
      0xFFFFFFFF#32 mem (cost.add { alu := 4, mem := 1, branch := 2 }) := by
  have s1 := step_local_get_top (mem := mem) (cost := cost) (locs := locs) (vals := []) (rest := ld64 addr ++ [.i64_ge_u, .if_ .empty retNeg1 none] ++ rest) (outer := outer) hLoc
  have s2 := step_ld64_top (cost := cost.add { alu := 1 }) (locs := locs) (vals := [.i64 lv]) (rest := .i64_ge_u :: .if_ .empty retNeg1 none :: rest) (outer := outer) addr hLd
  have s3 : StepsTo 1 (mkTop mem ((cost.add { alu := 1 }).add { alu := 1, mem := 1 }) locs [.i64 mv, .i64 lv] (.i64_ge_u :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem (((cost.add { alu := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }) locs [.i32 1#32] (.if_ .empty retNeg1 none :: rest) outer) := by
    apply StepsTo.step1 (evs := [])
    have hb : decide (mv.toNat ≤ lv.toNat) = true := decide_eq_true hge
    unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [hb, boolToI32]
  have s4 := halt_if_retNeg1_top (mem := mem) (cost := ((cost.add { alu := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }) (locs := locs) (vals := []) (rest := rest) (outer := outer)
  have hc : (((cost.add { alu := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1, branch := 2 } = cost.add { alu := 4, mem := 1, branch := 2 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s4
  exact ((s1.trans s2).trans s3).halt s4

private theorem step_g_loc_le_mem_pass {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {rest : List Instr} {outer : List LabelFrame} (addr : BitVec 32) {l : Nat} {lv mv : Word64}
    (hLoc : locs[l]? = some (.i64 lv)) (hLd : mem.loadBytesNat addr.toNat 8 = .ok mv.toNat) (hgt : mv.toNat < lv.toNat) :
    StepsTo 6 (mkTop mem cost locs [] ([.local_get l] ++ ld64 addr ++ [.i64_le_u, .if_ .empty retNeg1 none] ++ rest) outer)
              (mkTop mem (cost.add { alu := 3, mem := 1, branch := 1 }) locs [] rest outer) := by
  have s1 := step_local_get_top (mem := mem) (cost := cost) (locs := locs) (vals := []) (rest := ld64 addr ++ [.i64_le_u, .if_ .empty retNeg1 none] ++ rest) (outer := outer) hLoc
  have s2 := step_ld64_top (cost := cost.add { alu := 1 }) (locs := locs) (vals := [.i64 lv]) (rest := .i64_le_u :: .if_ .empty retNeg1 none :: rest) (outer := outer) addr hLd
  have s3 : StepsTo 1 (mkTop mem ((cost.add { alu := 1 }).add { alu := 1, mem := 1 }) locs [.i64 mv, .i64 lv] (.i64_le_u :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem (((cost.add { alu := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }) locs [.i32 0#32] (.if_ .empty retNeg1 none :: rest) outer) := by
    apply StepsTo.step1 (evs := [])
    have hb : decide (lv.toNat ≤ mv.toNat) = false := decide_eq_false (by omega)
    unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [hb, boolToI32]
  have s4 := step_if_skip_top (mem := mem) (cost := ((cost.add { alu := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }) (locs := locs) (vals := []) (tb := retNeg1) (rest := rest) (outer := outer)
  have hc : (((cost.add { alu := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }).add { branch := 1 } = cost.add { alu := 3, mem := 1, branch := 1 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s4
  exact ((s1.trans s2).trans s3).trans s4

private theorem halt_g_loc_le_mem_fail {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {rest : List Instr} {outer : List LabelFrame} (addr : BitVec 32) {l : Nat} {lv mv : Word64}
    (hLoc : locs[l]? = some (.i64 lv)) (hLd : mem.loadBytesNat addr.toNat 8 = .ok mv.toNat) (hle : lv.toNat ≤ mv.toNat) :
    HaltsWith 7 (mkTop mem cost locs [] ([.local_get l] ++ ld64 addr ++ [.i64_le_u, .if_ .empty retNeg1 none] ++ rest) outer)
      0xFFFFFFFF#32 mem (cost.add { alu := 4, mem := 1, branch := 2 }) := by
  have s1 := step_local_get_top (mem := mem) (cost := cost) (locs := locs) (vals := []) (rest := ld64 addr ++ [.i64_le_u, .if_ .empty retNeg1 none] ++ rest) (outer := outer) hLoc
  have s2 := step_ld64_top (cost := cost.add { alu := 1 }) (locs := locs) (vals := [.i64 lv]) (rest := .i64_le_u :: .if_ .empty retNeg1 none :: rest) (outer := outer) addr hLd
  have s3 : StepsTo 1 (mkTop mem ((cost.add { alu := 1 }).add { alu := 1, mem := 1 }) locs [.i64 mv, .i64 lv] (.i64_le_u :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem (((cost.add { alu := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }) locs [.i32 1#32] (.if_ .empty retNeg1 none :: rest) outer) := by
    apply StepsTo.step1 (evs := [])
    have hb : decide (lv.toNat ≤ mv.toNat) = true := decide_eq_true hle
    unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [hb, boolToI32]
  have s4 := halt_if_retNeg1_top (mem := mem) (cost := ((cost.add { alu := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }) (locs := locs) (vals := []) (rest := rest) (outer := outer)
  have hc : (((cost.add { alu := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1, branch := 2 } = cost.add { alu := 4, mem := 1, branch := 2 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s4
  exact ((s1.trans s2).trans s3).halt s4

private theorem step_g_loc_lt_loc_pass {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {rest : List Instr} {outer : List LabelFrame} {l1 l2 : Nat} {v1 v2 : Word64}
    (h1 : locs[l1]? = some (.i64 v1)) (h2 : locs[l2]? = some (.i64 v2)) (hge : v2.toNat ≤ v1.toNat) :
    StepsTo 5 (mkTop mem cost locs [] (.local_get l1 :: .local_get l2 :: .i64_lt_u :: .if_ .empty retNeg1 none :: rest) outer)
              (mkTop mem (cost.add { alu := 3, branch := 1 }) locs [] rest outer) := by
  have s1 := step_local_get_top (mem := mem) (cost := cost) (locs := locs) (vals := []) (rest := .local_get l2 :: .i64_lt_u :: .if_ .empty retNeg1 none :: rest) (outer := outer) h1
  have s2 := step_local_get_top (mem := mem) (cost := cost.add { alu := 1 }) (locs := locs) (vals := [.i64 v1]) (rest := .i64_lt_u :: .if_ .empty retNeg1 none :: rest) (outer := outer) h2
  have s3 : StepsTo 1 (mkTop mem ((cost.add { alu := 1 }).add { alu := 1 }) locs [.i64 v2, .i64 v1] (.i64_lt_u :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem (((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }) locs [.i32 0#32] (.if_ .empty retNeg1 none :: rest) outer) := by
    apply StepsTo.step1 (evs := [])
    have hb : decide (v1.toNat < v2.toNat) = false := decide_eq_false (by omega)
    unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [hb, boolToI32]
  have s4 := step_if_skip_top (mem := mem) (cost := ((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }) (locs := locs) (vals := []) (tb := retNeg1) (rest := rest) (outer := outer)
  have hc : (((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 } = cost.add { alu := 3, branch := 1 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s4
  exact ((s1.trans s2).trans s3).trans s4

private theorem step_g_loc_ne_const_pass {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {rest : List Instr} {outer : List LabelFrame} {l : Nat} {v : Word64}
    (hLoc : locs[l]? = some (.i64 v)) :
    StepsTo 5 (mkTop mem cost locs [] (.local_get l :: .i64_const v :: .i64_ne :: .if_ .empty retNeg1 none :: rest) outer)
              (mkTop mem (cost.add { alu := 3, branch := 1 }) locs [] rest outer) := by
  have s1 := step_local_get_top (mem := mem) (cost := cost) (locs := locs) (vals := []) (rest := .i64_const v :: .i64_ne :: .if_ .empty retNeg1 none :: rest) (outer := outer) hLoc
  have s2 := step_i64_const_top (mem := mem) (cost := cost.add { alu := 1 }) (locs := locs) (vals := [.i64 v]) (rest := .i64_ne :: .if_ .empty retNeg1 none :: rest) (outer := outer) v
  have s3 : StepsTo 1 (mkTop mem ((cost.add { alu := 1 }).add { alu := 1 }) locs [.i64 v, .i64 v] (.i64_ne :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem (((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }) locs [.i32 0#32] (.if_ .empty retNeg1 none :: rest) outer) := by
    apply StepsTo.step1 (evs := [])
    unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [boolToI32]
  have s4 := step_if_skip_top (mem := mem) (cost := ((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }) (locs := locs) (vals := []) (tb := retNeg1) (rest := rest) (outer := outer)
  have hc : (((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 } = cost.add { alu := 3, branch := 1 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s4
  exact ((s1.trans s2).trans s3).trans s4

private theorem halt_g_loc_ne_const_fail {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {rest : List Instr} {outer : List LabelFrame} {l : Nat} {v c : Word64}
    (hLoc : locs[l]? = some (.i64 v)) (hne : v ≠ c) :
    HaltsWith 6 (mkTop mem cost locs [] (.local_get l :: .i64_const c :: .i64_ne :: .if_ .empty retNeg1 none :: rest) outer)
      0xFFFFFFFF#32 mem (cost.add { alu := 4, branch := 2 }) := by
  have s1 := step_local_get_top (mem := mem) (cost := cost) (locs := locs) (vals := []) (rest := .i64_const c :: .i64_ne :: .if_ .empty retNeg1 none :: rest) (outer := outer) hLoc
  have s2 := step_i64_const_top (mem := mem) (cost := cost.add { alu := 1 }) (locs := locs) (vals := [.i64 v]) (rest := .i64_ne :: .if_ .empty retNeg1 none :: rest) (outer := outer) c
  have s3 : StepsTo 1 (mkTop mem ((cost.add { alu := 1 }).add { alu := 1 }) locs [.i64 c, .i64 v] (.i64_ne :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem (((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }) locs [.i32 1#32] (.if_ .empty retNeg1 none :: rest) outer) := by
    apply StepsTo.step1 (evs := [])
    have hb : (v != c) = true := bne_iff_ne.mpr hne
    unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [hb, boolToI32]
  have s4 := halt_if_retNeg1_top (mem := mem) (cost := ((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }) (locs := locs) (vals := []) (rest := rest) (outer := outer)
  have hc : (((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1, branch := 2 } = cost.add { alu := 4, branch := 2 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s4
  exact ((s1.trans s2).trans s3).halt s4

/-! ### 4.6 Output & Effect Epilogues -/

private theorem exec_out_eff0 {m : WasmMem} {s0 s1 s2 s3 s4 s5 s6 s7 s8 vOut : Word64}
    {cost : WasmCostVec} {locs : Array Val} {outer : List LabelFrame} {lOut : Nat}
    (hs : StateSlots m s0 s1 s2 s3 s4 s5 s6 s7 s8)
    (hLocOut : locs[lOut]? = some (.i64 vOut)) :
    ∃ fm,
      HaltsWith 5 (mkTop m cost locs [] (st64Local 0x104000#32 lOut ++ [.i32_const 0x00000008#32, .return_]) outer)
        0x00000008#32 fm (cost.add { alu := 3, mem := 1, branch := 1 }) ∧
      StateSlots fm s0 s1 s2 s3 s4 s5 s6 s7 s8 ∧
      readBytes fm 0x104000 8 = encodeU64LE vOut ∧
      readBytes fm standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes m standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
  rcases storeBytesNat_8_u64_readBytes m 0x104000 vOut (by rw [hs.sz]; decide) with ⟨m1, hS1, _, _, hOut1, _⟩
  have hs1 := hs.store_outside hS1 (by decide)
  have hc : (cost.add { alu := 2, mem := 1 }).add { alu := 1, branch := 1 } = cost.add { alu := 3, mem := 1, branch := 1 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  refine ⟨m1, ?_, hs1, hOut1, store_preserves_secret hS1 (by decide)⟩
  rw [← hc]
  exact (step_st64Local_top 0x104000#32 hLocOut hS1).halt halt_ret_top

private theorem exec_out_eff1_3 {m : WasmMem} {s0 s1 s2 s3 s4 s5 s6 s7 s8 vOut e0 e1 e2 : Word64}
    {cost : WasmCostVec} {locs : Array Val} {outer : List LabelFrame} {lOut l0 l1 l2 : Nat}
    (hs : StateSlots m s0 s1 s2 s3 s4 s5 s6 s7 s8)
    (hLocOut : locs[lOut]? = some (.i64 vOut))
    (hL0 : locs[l0]? = some (.i64 e0)) (hL1 : locs[l1]? = some (.i64 e1)) (hL2 : locs[l2]? = some (.i64 e2)) :
    ∃ fm,
      HaltsWith 17 (mkTop m cost locs []
        (st64Local 0x104000#32 lOut ++
         st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 l0 ++
         st64Local 0x206010#32 l1 ++ st64Local 0x206018#32 l2 ++
         [.i32_const 0x20000008#32, .return_]) outer)
        0x20000008#32 fm (cost.add { alu := 11, mem := 5, branch := 1 }) ∧
      StateSlots fm s0 s1 s2 s3 s4 s5 s6 s7 s8 ∧
      readBytes fm 0x104000 8 = encodeU64LE vOut ∧
      readBytes fm 0x206000 32 = encodeU64LE 0#64 ++ encodeU64LE e0 ++ encodeU64LE e1 ++ encodeU64LE e2 ∧
      readBytes fm standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes m standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
  rcases storeBytesNat_8_u64_readBytes m 0x104000 vOut (by rw [hs.sz]; decide) with ⟨m1, hS1, _, _, hOut1, _⟩
  have hs1 := hs.store_outside hS1 (by decide)
  rcases storeBytesNat_8_u64_readBytes m1 0x206000 0#64 (by rw [hs1.sz]; decide) with ⟨m2, hS2, _, _, hE0, _⟩
  have hs2 := hs1.store_outside hS2 (by decide)
  rcases storeBytesNat_8_u64_readBytes m2 0x206008 e0 (by rw [hs2.sz]; decide) with ⟨m3, hS3, _, _, hE1, _⟩
  have hs3 := hs2.store_outside hS3 (by decide)
  rcases storeBytesNat_8_u64_readBytes m3 0x206010 e1 (by rw [hs3.sz]; decide) with ⟨m4, hS4, _, _, hE2, _⟩
  have hs4 := hs3.store_outside hS4 (by decide)
  rcases storeBytesNat_8_u64_readBytes m4 0x206018 e2 (by rw [hs4.sz]; decide) with ⟨m5, hS5, _, _, hE3, _⟩
  have hs5 := hs4.store_outside hS5 (by decide)
  have hc : (((((cost.add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 1, branch := 1 } =
      cost.add { alu := 11, mem := 5, branch := 1 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  refine ⟨m5, ?_, hs5, ?_, ?_, ?_⟩
  · rw [← hc]
    exact ((((step_st64Local_top 0x104000#32 hLocOut hS1 |>.trans
      (step_st64Const_top 0x206000#32 hS2)).trans
      (step_st64Local_top 0x206008#32 hL0 hS3)).trans
      (step_st64Local_top 0x206010#32 hL1 hS4)).trans
      (step_st64Local_top 0x206018#32 hL2 hS5)).halt halt_ret_top
  · rw [storeBytesNat_readBytes_disjoint hS5 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS4 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS3 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS2 (Or.inr (by decide)), hOut1]
  · rw [show (32 : Nat) = 8 + 24 by rfl, readBytes_append,
        show (24 : Nat) = 8 + 16 by rfl, readBytes_append,
        show (16 : Nat) = 8 + 8 by rfl, readBytes_append]
    rw [storeBytesNat_readBytes_disjoint hS5 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS4 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS3 (Or.inr (by decide)), hE0,
        storeBytesNat_readBytes_disjoint hS5 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS4 (Or.inr (by decide)), hE1,
        storeBytesNat_readBytes_disjoint hS5 (Or.inr (by decide)), hE2, hE3]
    simp [List.append_assoc]
  · rw [store_preserves_secret hS5 (by decide), store_preserves_secret hS4 (by decide),
        store_preserves_secret hS3 (by decide), store_preserves_secret hS2 (by decide),
        store_preserves_secret hS1 (by decide)]

private theorem exec_out_eff1_2 {m : WasmMem} {s0 s1 s2 s3 s4 s5 s6 s7 s8 vOut e0 e1 : Word64}
    {cost : WasmCostVec} {locs : Array Val} {outer : List LabelFrame} {lOut l0 l1 : Nat}
    (hs : StateSlots m s0 s1 s2 s3 s4 s5 s6 s7 s8)
    (hLocOut : locs[lOut]? = some (.i64 vOut))
    (hL0 : locs[l0]? = some (.i64 e0)) (hL1 : locs[l1]? = some (.i64 e1)) :
    ∃ fm,
      HaltsWith 17 (mkTop m cost locs []
        (st64Local 0x104000#32 lOut ++
         st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 l0 ++
         st64Local 0x206010#32 l1 ++ st64Const 0x206018#32 0#64 ++
         [.i32_const 0x20000008#32, .return_]) outer)
        0x20000008#32 fm (cost.add { alu := 11, mem := 5, branch := 1 }) ∧
      StateSlots fm s0 s1 s2 s3 s4 s5 s6 s7 s8 ∧
      readBytes fm 0x104000 8 = encodeU64LE vOut ∧
      readBytes fm 0x206000 32 = encodeU64LE 0#64 ++ encodeU64LE e0 ++ encodeU64LE e1 ++ encodeU64LE 0#64 ∧
      readBytes fm standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes m standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
  rcases storeBytesNat_8_u64_readBytes m 0x104000 vOut (by rw [hs.sz]; decide) with ⟨m1, hS1, _, _, hOut1, _⟩
  have hs1 := hs.store_outside hS1 (by decide)
  rcases storeBytesNat_8_u64_readBytes m1 0x206000 0#64 (by rw [hs1.sz]; decide) with ⟨m2, hS2, _, _, hE0, _⟩
  have hs2 := hs1.store_outside hS2 (by decide)
  rcases storeBytesNat_8_u64_readBytes m2 0x206008 e0 (by rw [hs2.sz]; decide) with ⟨m3, hS3, _, _, hE1, _⟩
  have hs3 := hs2.store_outside hS3 (by decide)
  rcases storeBytesNat_8_u64_readBytes m3 0x206010 e1 (by rw [hs3.sz]; decide) with ⟨m4, hS4, _, _, hE2, _⟩
  have hs4 := hs3.store_outside hS4 (by decide)
  rcases storeBytesNat_8_u64_readBytes m4 0x206018 0#64 (by rw [hs4.sz]; decide) with ⟨m5, hS5, _, _, hE3, _⟩
  have hs5 := hs4.store_outside hS5 (by decide)
  have hc : (((((cost.add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 1, branch := 1 } =
      cost.add { alu := 11, mem := 5, branch := 1 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  refine ⟨m5, ?_, hs5, ?_, ?_, ?_⟩
  · rw [← hc]
    exact ((((step_st64Local_top 0x104000#32 hLocOut hS1 |>.trans
      (step_st64Const_top 0x206000#32 hS2)).trans
      (step_st64Local_top 0x206008#32 hL0 hS3)).trans
      (step_st64Local_top 0x206010#32 hL1 hS4)).trans
      (step_st64Const_top 0x206018#32 hS5)).halt halt_ret_top
  · rw [storeBytesNat_readBytes_disjoint hS5 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS4 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS3 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS2 (Or.inr (by decide)), hOut1]
  · rw [show (32 : Nat) = 8 + 24 by rfl, readBytes_append,
        show (24 : Nat) = 8 + 16 by rfl, readBytes_append,
        show (16 : Nat) = 8 + 8 by rfl, readBytes_append]
    rw [storeBytesNat_readBytes_disjoint hS5 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS4 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS3 (Or.inr (by decide)), hE0,
        storeBytesNat_readBytes_disjoint hS5 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS4 (Or.inr (by decide)), hE1,
        storeBytesNat_readBytes_disjoint hS5 (Or.inr (by decide)), hE2, hE3]
    simp [List.append_assoc]
  · rw [store_preserves_secret hS5 (by decide), store_preserves_secret hS4 (by decide),
        store_preserves_secret hS3 (by decide), store_preserves_secret hS2 (by decide),
        store_preserves_secret hS1 (by decide)]

/-! ### 5. Dispatch Preamble Lemmas for All 5 Canonical Handlers -/

private theorem exec_from_init {args : List Val} {m0 fm : WasmMem} {rv : BitVec 32} {c : WasmCostVec} {k : Nat}
    {st0 : ExecState}
    (hInit : initExecState leaseWasmMod 0 args m0 = some st0)
    (hHalt : HaltsWith k st0 rv fm c) (hle : k ≤ 512) :
    execModule leaseWasmMod "handle_frame" args m0 512 = .ok [.i32 rv] fm c := by
  unfold execModule execModuleObs
  have hFind : findExportedFunc leaseWasmMod "handle_frame" = some 0 := rfl
  rw [hFind]; dsimp only
  rw [hInit]; dsimp only
  exact hHalt 512 hle

private theorem exec_enter_h0 (m0 : WasmMem) (a0 a1 a2 : Word64)
    (h0 : m0.loadBytesNat 0x002000 8 = .ok a0.toNat)
    (h1 : m0.loadBytesNat 0x002008 8 = .ok a1.toNat)
    (h2 : m0.loadBytesNat 0x002010 8 = .ok a2.toNat) :
    let locs : Array Val := #[.i32 1#32, .i32 24#32, .i64 0#64, .i64 a0, .i64 a1, .i64 a2, .i64 0#64]
    let oF : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail.drop 3 }
    ∃ st0, initExecState leaseWasmMod 0 [.i32 1#32, .i32 24#32] m0 = some st0 ∧
      StepsTo 29 st0 (mkTop m0 { alu := 19, mem := 3, branch := 4, mulDiv := 0, call := 0 } locs [] h0Body [oF]) := by
  intro locs oF
  let st0 := mkFunc m0 WasmCostVec.zero #[.i32 1#32, .i32 24#32, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] [] leaseWasmBody
  refine ⟨st0, rfl, ?_⟩
  let o0 : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail }
  let o1 : LabelFrame := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] }
  have p1 : StepsTo 14 st0
      (mkTop m0 { alu := 11, mem := 0, branch := 3, mulDiv := 0, call := 0 }
        #[.i32 1#32, .i32 24#32, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] []
        (ld64 0x002000#32 ++ [.local_set 3] ++ ld64 0x002008#32 ++ [.local_set 4] ++ ld64 0x002010#32 ++ [.local_set 5])
        [o1, o1, o0]) := by
    intro fuel hle; match fuel with
    | f + 14 => exact runWasmObsAux_obs_independent leaseWasmMod f _ _ []
  have p2 := step_ld64_top (cost := { alu := 11, mem := 0, branch := 3, mulDiv := 0, call := 0 }) (locs := #[.i32 1#32, .i32 24#32, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64]) (vals := []) (rest := .local_set 3 :: ld64 0x002008#32 ++ [.local_set 4] ++ ld64 0x002010#32 ++ [.local_set 5]) (outer := [o1, o1, o0]) 0x002000#32 h0
  have p3 := step_local_set_top (mem := m0) (cost := { alu := 12, mem := 1, branch := 3, mulDiv := 0, call := 0 }) (locs := #[.i32 1#32, .i32 24#32, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64]) (vals := []) (rest := ld64 0x002008#32 ++ [.local_set 4] ++ ld64 0x002010#32 ++ [.local_set 5]) (outer := [o1, o1, o0]) (l := 3) (v := .i64 a0) (by decide)
  have p4 := step_ld64_top (cost := { alu := 13, mem := 1, branch := 3, mulDiv := 0, call := 0 }) (locs := #[.i32 1#32, .i32 24#32, .i64 0#64, .i64 a0, .i64 0#64, .i64 0#64, .i64 0#64]) (vals := []) (rest := .local_set 4 :: ld64 0x002010#32 ++ [.local_set 5]) (outer := [o1, o1, o0]) 0x002008#32 h1
  have p5 := step_local_set_top (mem := m0) (cost := { alu := 14, mem := 2, branch := 3, mulDiv := 0, call := 0 }) (locs := #[.i32 1#32, .i32 24#32, .i64 0#64, .i64 a0, .i64 0#64, .i64 0#64, .i64 0#64]) (vals := []) (rest := ld64 0x002010#32 ++ [.local_set 5]) (outer := [o1, o1, o0]) (l := 4) (v := .i64 a1) (by simp)
  have p6 := step_ld64_top (cost := { alu := 15, mem := 2, branch := 3, mulDiv := 0, call := 0 }) (locs := #[.i32 1#32, .i32 24#32, .i64 0#64, .i64 a0, .i64 a1, .i64 0#64, .i64 0#64]) (vals := []) (rest := [.local_set 5]) (outer := [o1, o1, o0]) 0x002010#32 h2
  have p7 := step_local_set_top (mem := m0) (cost := { alu := 16, mem := 3, branch := 3, mulDiv := 0, call := 0 }) (locs := #[.i32 1#32, .i32 24#32, .i64 0#64, .i64 a0, .i64 a1, .i64 0#64, .i64 0#64]) (vals := []) (rest := []) (outer := [o1, o1, o0]) (l := 5) (v := .i64 a2) (by simp)
  have p8 : StepsTo 6 (mkTop m0 { alu := 17, mem := 3, branch := 3, mulDiv := 0, call := 0 } locs [] [] [o1, o1, o0])
      (mkTop m0 { alu := 19, mem := 3, branch := 4, mulDiv := 0, call := 0 } locs [] h0Body [oF]) := by
    intro fuel hle; match fuel with
    | f + 6 => exact runWasmObsAux_obs_independent leaseWasmMod f _ _ []
  exact ((((((p1.trans p2).trans p3).trans p4).trans p5).trans p6).trans p7).trans p8

private theorem exec_enter_h1 (m0 : WasmMem) (a0 a1 a2 : Word64)
    (h0 : m0.loadBytesNat 0x002000 8 = .ok a0.toNat)
    (h1 : m0.loadBytesNat 0x002008 8 = .ok a1.toNat)
    (h2 : m0.loadBytesNat 0x002010 8 = .ok a2.toNat) :
    let locs : Array Val := #[.i32 2#32, .i32 24#32, .i64 1#64, .i64 a0, .i64 a1, .i64 a2, .i64 0#64]
    let oF : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail.drop 7 }
    ∃ st0, initExecState leaseWasmMod 0 [.i32 2#32, .i32 24#32] m0 = some st0 ∧
      StepsTo 34 st0 (mkTop m0 { alu := 22, mem := 3, branch := 5, mulDiv := 0, call := 0 } locs [] h1Body [oF]) := by
  intro locs oF
  let st0 := mkFunc m0 WasmCostVec.zero #[.i32 2#32, .i32 24#32, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] [] leaseWasmBody
  refine ⟨st0, rfl, ?_⟩
  let o0 : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail }
  let o1 : LabelFrame := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] }
  have p1 : StepsTo 14 st0
      (mkTop m0 { alu := 11, mem := 0, branch := 3, mulDiv := 0, call := 0 }
        #[.i32 2#32, .i32 24#32, .i64 1#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] []
        (ld64 0x002000#32 ++ [.local_set 3] ++ ld64 0x002008#32 ++ [.local_set 4] ++ ld64 0x002010#32 ++ [.local_set 5])
        [o1, o1, o0]) := by
    intro fuel hle; match fuel with
    | f + 14 => exact runWasmObsAux_obs_independent leaseWasmMod f _ _ []
  have p2 := step_ld64_top (cost := { alu := 11, mem := 0, branch := 3, mulDiv := 0, call := 0 }) (locs := #[.i32 2#32, .i32 24#32, .i64 1#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64]) (vals := []) (rest := .local_set 3 :: ld64 0x002008#32 ++ [.local_set 4] ++ ld64 0x002010#32 ++ [.local_set 5]) (outer := [o1, o1, o0]) 0x002000#32 h0
  have p3 := step_local_set_top (mem := m0) (cost := { alu := 12, mem := 1, branch := 3, mulDiv := 0, call := 0 }) (locs := #[.i32 2#32, .i32 24#32, .i64 1#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64]) (vals := []) (rest := ld64 0x002008#32 ++ [.local_set 4] ++ ld64 0x002010#32 ++ [.local_set 5]) (outer := [o1, o1, o0]) (l := 3) (v := .i64 a0) (by decide)
  have p4 := step_ld64_top (cost := { alu := 13, mem := 1, branch := 3, mulDiv := 0, call := 0 }) (locs := #[.i32 2#32, .i32 24#32, .i64 1#64, .i64 a0, .i64 0#64, .i64 0#64, .i64 0#64]) (vals := []) (rest := .local_set 4 :: ld64 0x002010#32 ++ [.local_set 5]) (outer := [o1, o1, o0]) 0x002008#32 h1
  have p5 := step_local_set_top (mem := m0) (cost := { alu := 14, mem := 2, branch := 3, mulDiv := 0, call := 0 }) (locs := #[.i32 2#32, .i32 24#32, .i64 1#64, .i64 a0, .i64 0#64, .i64 0#64, .i64 0#64]) (vals := []) (rest := ld64 0x002010#32 ++ [.local_set 5]) (outer := [o1, o1, o0]) (l := 4) (v := .i64 a1) (by simp)
  have p6 := step_ld64_top (cost := { alu := 15, mem := 2, branch := 3, mulDiv := 0, call := 0 }) (locs := #[.i32 2#32, .i32 24#32, .i64 1#64, .i64 a0, .i64 a1, .i64 0#64, .i64 0#64]) (vals := []) (rest := [.local_set 5]) (outer := [o1, o1, o0]) 0x002010#32 h2
  have p7 := step_local_set_top (mem := m0) (cost := { alu := 16, mem := 3, branch := 3, mulDiv := 0, call := 0 }) (locs := #[.i32 2#32, .i32 24#32, .i64 1#64, .i64 a0, .i64 a1, .i64 0#64, .i64 0#64]) (vals := []) (rest := []) (outer := [o1, o1, o0]) (l := 5) (v := .i64 a2) (by simp)
  have p8 : StepsTo 11 (mkTop m0 { alu := 17, mem := 3, branch := 3, mulDiv := 0, call := 0 } locs [] [] [o1, o1, o0])
      (mkTop m0 { alu := 22, mem := 3, branch := 5, mulDiv := 0, call := 0 } locs [] h1Body [oF]) := by
    intro fuel hle; match fuel with
    | f + 11 => exact runWasmObsAux_obs_independent leaseWasmMod f _ _ []
  exact ((((((p1.trans p2).trans p3).trans p4).trans p5).trans p6).trans p7).trans p8

private theorem exec_enter_h2 (m0 : WasmMem) (a0 a1 : Word64)
    (h0 : m0.loadBytesNat 0x002000 8 = .ok a0.toNat)
    (h1 : m0.loadBytesNat 0x002008 8 = .ok a1.toNat) :
    let locs : Array Val := #[.i32 3#32, .i32 16#32, .i64 2#64, .i64 a0, .i64 a1, .i64 0#64, .i64 0#64]
    let oF : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail.drop 11 }
    ∃ st0, initExecState leaseWasmMod 0 [.i32 3#32, .i32 16#32] m0 = some st0 ∧
      StepsTo 41 st0 (mkTop m0 { alu := 26, mem := 2, branch := 7, mulDiv := 0, call := 0 } locs [] h2Body [oF]) := by
  intro locs oF
  let st0 := mkFunc m0 WasmCostVec.zero #[.i32 3#32, .i32 16#32, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] [] leaseWasmBody
  refine ⟨st0, rfl, ?_⟩
  let o0 : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail }
  let o1 : LabelFrame := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] }
  have p1 : StepsTo 18 st0
      (mkTop m0 { alu := 14, mem := 0, branch := 4, mulDiv := 0, call := 0 }
        #[.i32 3#32, .i32 16#32, .i64 2#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] []
        (ld64 0x002000#32 ++ [.local_set 3] ++ ld64 0x002008#32 ++ [.local_set 4])
        [o1, o1, o1, o0]) := by
    intro fuel hle; match fuel with
    | f + 18 => exact runWasmObsAux_obs_independent leaseWasmMod f _ _ []
  have p2 := step_ld64_top (cost := { alu := 14, mem := 0, branch := 4, mulDiv := 0, call := 0 }) (locs := #[.i32 3#32, .i32 16#32, .i64 2#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64]) (vals := []) (rest := .local_set 3 :: ld64 0x002008#32 ++ [.local_set 4]) (outer := [o1, o1, o1, o0]) 0x002000#32 h0
  have p3 := step_local_set_top (mem := m0) (cost := { alu := 15, mem := 1, branch := 4, mulDiv := 0, call := 0 }) (locs := #[.i32 3#32, .i32 16#32, .i64 2#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64]) (vals := []) (rest := ld64 0x002008#32 ++ [.local_set 4]) (outer := [o1, o1, o1, o0]) (l := 3) (v := .i64 a0) (by decide)
  have p4 := step_ld64_top (cost := { alu := 16, mem := 1, branch := 4, mulDiv := 0, call := 0 }) (locs := #[.i32 3#32, .i32 16#32, .i64 2#64, .i64 a0, .i64 0#64, .i64 0#64, .i64 0#64]) (vals := []) (rest := [.local_set 4]) (outer := [o1, o1, o1, o0]) 0x002008#32 h1
  have p5 := step_local_set_top (mem := m0) (cost := { alu := 17, mem := 2, branch := 4, mulDiv := 0, call := 0 }) (locs := #[.i32 3#32, .i32 16#32, .i64 2#64, .i64 a0, .i64 0#64, .i64 0#64, .i64 0#64]) (vals := []) (rest := []) (outer := [o1, o1, o1, o0]) (l := 4) (v := .i64 a1) (by simp)
  have p6 : StepsTo 17 (mkTop m0 { alu := 18, mem := 2, branch := 4, mulDiv := 0, call := 0 } locs [] [] [o1, o1, o1, o0])
      (mkTop m0 { alu := 26, mem := 2, branch := 7, mulDiv := 0, call := 0 } locs [] h2Body [oF]) := by
    intro fuel hle; match fuel with
    | f + 17 => exact runWasmObsAux_obs_independent leaseWasmMod f _ _ []
  exact ((((p1.trans p2).trans p3).trans p4).trans p5).trans p6

private theorem exec_enter_h3 (m0 : WasmMem) (a0 a1 : Word64)
    (h0 : m0.loadBytesNat 0x002000 8 = .ok a0.toNat)
    (h1 : m0.loadBytesNat 0x002008 8 = .ok a1.toNat) :
    let locs : Array Val := #[.i32 4#32, .i32 16#32, .i64 3#64, .i64 a0, .i64 a1, .i64 0#64, .i64 0#64]
    let oF : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail.drop 15 }
    ∃ st0, initExecState leaseWasmMod 0 [.i32 4#32, .i32 16#32] m0 = some st0 ∧
      StepsTo 51 st0 (mkTop m0 { alu := 32, mem := 2, branch := 9, mulDiv := 0, call := 0 } locs [] h3Body [oF]) := by
  intro locs oF
  let st0 := mkFunc m0 WasmCostVec.zero #[.i32 4#32, .i32 16#32, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] [] leaseWasmBody
  refine ⟨st0, rfl, ?_⟩
  let o0 : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail }
  let o1 : LabelFrame := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] }
  have p1 : StepsTo 22 st0
      (mkTop m0 { alu := 17, mem := 0, branch := 5, mulDiv := 0, call := 0 }
        #[.i32 4#32, .i32 16#32, .i64 3#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] []
        (ld64 0x002000#32 ++ [.local_set 3] ++ ld64 0x002008#32 ++ [.local_set 4])
        [o1, o1, o1, o1, o0]) := by
    intro fuel hle; match fuel with
    | f + 22 => exact runWasmObsAux_obs_independent leaseWasmMod f _ _ []
  have p2 := step_ld64_top (cost := { alu := 17, mem := 0, branch := 5, mulDiv := 0, call := 0 }) (locs := #[.i32 4#32, .i32 16#32, .i64 3#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64]) (vals := []) (rest := .local_set 3 :: ld64 0x002008#32 ++ [.local_set 4]) (outer := [o1, o1, o1, o1, o0]) 0x002000#32 h0
  have p3 := step_local_set_top (mem := m0) (cost := { alu := 18, mem := 1, branch := 5, mulDiv := 0, call := 0 }) (locs := #[.i32 4#32, .i32 16#32, .i64 3#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64]) (vals := []) (rest := ld64 0x002008#32 ++ [.local_set 4]) (outer := [o1, o1, o1, o1, o0]) (l := 3) (v := .i64 a0) (by decide)
  have p4 := step_ld64_top (cost := { alu := 19, mem := 1, branch := 5, mulDiv := 0, call := 0 }) (locs := #[.i32 4#32, .i32 16#32, .i64 3#64, .i64 a0, .i64 0#64, .i64 0#64, .i64 0#64]) (vals := []) (rest := [.local_set 4]) (outer := [o1, o1, o1, o1, o0]) 0x002008#32 h1
  have p5 := step_local_set_top (mem := m0) (cost := { alu := 20, mem := 2, branch := 5, mulDiv := 0, call := 0 }) (locs := #[.i32 4#32, .i32 16#32, .i64 3#64, .i64 a0, .i64 0#64, .i64 0#64, .i64 0#64]) (vals := []) (rest := []) (outer := [o1, o1, o1, o1, o0]) (l := 4) (v := .i64 a1) (by simp)
  have p6 : StepsTo 23 (mkTop m0 { alu := 21, mem := 2, branch := 5, mulDiv := 0, call := 0 } locs [] [] [o1, o1, o1, o1, o0])
      (mkTop m0 { alu := 32, mem := 2, branch := 9, mulDiv := 0, call := 0 } locs [] h3Body [oF]) := by
    intro fuel hle; match fuel with
    | f + 23 => exact runWasmObsAux_obs_independent leaseWasmMod f _ _ []
  exact ((((p1.trans p2).trans p3).trans p4).trans p5).trans p6

private theorem exec_enter_h4 (m0 : WasmMem) (a0 a1 a2 : Word64)
    (h0 : m0.loadBytesNat 0x002000 8 = .ok a0.toNat)
    (h1 : m0.loadBytesNat 0x002008 8 = .ok a1.toNat)
    (h2 : m0.loadBytesNat 0x002010 8 = .ok a2.toNat) :
    let locs : Array Val := #[.i32 5#32, .i32 24#32, .i64 4#64, .i64 a0, .i64 a1, .i64 a2, .i64 0#64]
    let oF : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail.drop 19 }
    ∃ st0, initExecState leaseWasmMod 0 [.i32 5#32, .i32 24#32] m0 = some st0 ∧
      StepsTo 64 st0 (mkTop m0 { alu := 40, mem := 3, branch := 11, mulDiv := 0, call := 0 } locs [] h4Body [oF]) := by
  intro locs oF
  let st0 := mkFunc m0 WasmCostVec.zero #[.i32 5#32, .i32 24#32, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] [] leaseWasmBody
  refine ⟨st0, rfl, ?_⟩
  let o0 : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail }
  let o1 : LabelFrame := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] }
  have p1 : StepsTo 26 st0
      (mkTop m0 { alu := 20, mem := 0, branch := 6, mulDiv := 0, call := 0 }
        #[.i32 5#32, .i32 24#32, .i64 4#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] []
        (ld64 0x002000#32 ++ [.local_set 3] ++ ld64 0x002008#32 ++ [.local_set 4] ++ ld64 0x002010#32 ++ [.local_set 5])
        [o1, o1, o1, o1, o1, o0]) := by
    intro fuel hle; match fuel with
    | f + 26 => exact runWasmObsAux_obs_independent leaseWasmMod f _ _ []
  have p2 := step_ld64_top (cost := { alu := 20, mem := 0, branch := 6, mulDiv := 0, call := 0 }) (locs := #[.i32 5#32, .i32 24#32, .i64 4#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64]) (vals := []) (rest := .local_set 3 :: ld64 0x002008#32 ++ [.local_set 4] ++ ld64 0x002010#32 ++ [.local_set 5]) (outer := [o1, o1, o1, o1, o1, o0]) 0x002000#32 h0
  have p3 := step_local_set_top (mem := m0) (cost := { alu := 21, mem := 1, branch := 6, mulDiv := 0, call := 0 }) (locs := #[.i32 5#32, .i32 24#32, .i64 4#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64]) (vals := []) (rest := ld64 0x002008#32 ++ [.local_set 4] ++ ld64 0x002010#32 ++ [.local_set 5]) (outer := [o1, o1, o1, o1, o1, o0]) (l := 3) (v := .i64 a0) (by decide)
  have p4 := step_ld64_top (cost := { alu := 22, mem := 1, branch := 6, mulDiv := 0, call := 0 }) (locs := #[.i32 5#32, .i32 24#32, .i64 4#64, .i64 a0, .i64 0#64, .i64 0#64, .i64 0#64]) (vals := []) (rest := .local_set 4 :: ld64 0x002010#32 ++ [.local_set 5]) (outer := [o1, o1, o1, o1, o1, o0]) 0x002008#32 h1
  have p5 := step_local_set_top (mem := m0) (cost := { alu := 23, mem := 2, branch := 6, mulDiv := 0, call := 0 }) (locs := #[.i32 5#32, .i32 24#32, .i64 4#64, .i64 a0, .i64 0#64, .i64 0#64, .i64 0#64]) (vals := []) (rest := ld64 0x002010#32 ++ [.local_set 5]) (outer := [o1, o1, o1, o1, o1, o0]) (l := 4) (v := .i64 a1) (by simp)
  have p6 := step_ld64_top (cost := { alu := 24, mem := 2, branch := 6, mulDiv := 0, call := 0 }) (locs := #[.i32 5#32, .i32 24#32, .i64 4#64, .i64 a0, .i64 a1, .i64 0#64, .i64 0#64]) (vals := []) (rest := [.local_set 5]) (outer := [o1, o1, o1, o1, o1, o0]) 0x002010#32 h2
  have p7 := step_local_set_top (mem := m0) (cost := { alu := 25, mem := 3, branch := 6, mulDiv := 0, call := 0 }) (locs := #[.i32 5#32, .i32 24#32, .i64 4#64, .i64 a0, .i64 a1, .i64 0#64, .i64 0#64]) (vals := []) (rest := []) (outer := [o1, o1, o1, o1, o1, o0]) (l := 5) (v := .i64 a2) (by simp)
  have p8 : StepsTo 29 (mkTop m0 { alu := 26, mem := 3, branch := 6, mulDiv := 0, call := 0 } locs [] [] [o1, o1, o1, o1, o1, o0])
      (mkTop m0 { alu := 40, mem := 3, branch := 11, mulDiv := 0, call := 0 } locs [] h4Body [oF]) := by
    intro fuel hle; match fuel with
    | f + 29 => exact runWasmObsAux_obs_independent leaseWasmMod f _ _ []
  exact ((((((p1.trans p2).trans p3).trans p4).trans p5).trans p6).trans p7).trans p8

/-! ### 6. Handler Step Result & Common Decoders -/

private def leaseTrans : CanonTransition :=
  match canonicalBehavior with
  | .transition t => t
  | _ => { name := "", states := [], handlers := [], invariants := [], conserves := [], releases := [] }

private structure WasmStepResult (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word64)
    (hIdx : Nat) (hh : hIdx < leaseTrans.handlers.length) (argWords : List Word64)
    (entropyBytes : List UInt8) (initMem : WasmMem)
    (retVal : BitVec 32) (postWords : List Word64)
    (outBytes effBytes : List UInt8) : Prop where
  exec : ∃ finalMem cost out effs,
    let stateBytes := encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]
    let inputBytes := encodeWordsLE argWords
    let m0 := preparePrivateMem standardPrivateLayout initMem stateBytes inputBytes entropyBytes
    let h := leaseTrans.handlers[hIdx]'hh
    execModule leaseWasmMod "handle_frame"
      [.i32 (BitVec.ofNat 32 (hIdx + 1)), .i32 (BitVec.ofNat 32 inputBytes.length)]
      m0 512 = .ok [.i32 retVal] finalMem cost ∧
    finalMem.bytes.size = standardPrivateLayout.memBytes ∧
    cost.le candidateContract.costBound ∧
    wasmCostWithinBound cost candidateCostBound 9 ∧
    (unpackFrameRet retVal).2.1 ≤ standardPrivateLayout.outputRegion.len ∧
    (unpackFrameRet retVal).2.2 ≤ standardPrivateLayout.effectRegion.len ∧
    (unpackFrameRet retVal).2.2 / 32 ≤ 1 ∧
    (unpackFrameRet retVal).2.2 / 32 ≤ CANON_MAX_EFFECTS_PER_STEP ∧
    readBytes finalMem standardPrivateLayout.stateRegion.base 72 = encodeWordsLE postWords ∧
    readBytes finalMem standardPrivateLayout.outputRegion.base (unpackFrameRet retVal).2.1 = outBytes ∧
    readBytes finalMem standardPrivateLayout.effectRegion.base (unpackFrameRet retVal).2.2 = effBytes ∧
    decodeWordsLE 9 (readBytes finalMem standardPrivateLayout.stateRegion.base 72) = some postWords ∧
    decodeWasmScalarOutcome retVal
      (readBytes finalMem standardPrivateLayout.outputRegion.base (unpackFrameRet retVal).2.1) = some out ∧
    decodeWasmEffects? h.emits
      (readBytes finalMem standardPrivateLayout.effectRegion.base (unpackFrameRet retVal).2.2) = some effs ∧
    (toTransitionContract canonicalBehavior).inv (wordsToStateEnv leaseTrans.states postWords) ∧
    (toTransitionContract canonicalBehavior).step
      (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8) (h.name, argWords.map wordToCanonVal)
      (wordsToStateEnv leaseTrans.states postWords)
      out effs ∧
    readBytes finalMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
      readBytes initMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len

private theorem close_reject_wasm {s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word64}
    {hIdx : Nat} (hh : hIdx < leaseTrans.handlers.length) {argWords : List Word64}
    {entropyBytes : List UInt8} {initMem : WasmMem} {cost : WasmCostVec}
    (hArgLen : argWords.length = (leaseTrans.handlers[hIdx]'hh).params.length)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (hInLen : (encodeWordsLE argWords).length ≤ standardPrivateLayout.inputRegion.len)
    (hEnt : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len)
    (hInv : (toTransitionContract canonicalBehavior).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8))
    (hRun :
      let m0 := preparePrivateMem standardPrivateLayout initMem
        (encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]) (encodeWordsLE argWords) entropyBytes
      execModule leaseWasmMod "handle_frame"
        [.i32 (BitVec.ofNat 32 (hIdx + 1)), .i32 (BitVec.ofNat 32 (encodeWordsLE argWords).length)]
        m0 512 = .ok [.i32 0xFFFFFFFF#32] m0 cost)
    (hCost : cost.le candidateContract.costBound)
    (hBound : wasmCostWithinBound cost candidateCostBound 9)
    (hNotAcc :
      let h := leaseTrans.handlers[hIdx]'hh
      ∀ pEnv, bindParams h.params (argWords.map wordToCanonVal) = some pEnv →
        ¬ evalProp (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8) (pEnv ++ mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
          (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8) h.accept) :
    WasmStepResult s0 s1 s2 s3 s4 s5 s6 s7 s8 hIdx hh argWords entropyBytes initMem
      0xFFFFFFFF#32 [s0, s1, s2, s3, s4, s5, s6, s7, s8] [] [] := by
  let stateBytes := encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]
  let inputBytes := encodeWordsLE argWords
  let m0 := preparePrivateMem standardPrivateLayout initMem stateBytes inputBytes entropyBytes
  have hs0 := prepared_state_slots initMem s0 s1 s2 s3 s4 s5 s6 s7 s8 inputBytes entropyBytes hSz hInLen
  have hStLen72 : stateBytes.length ≤ standardPrivateLayout.stateRegion.len := by
    have : stateBytes.length = 72 := by rw [encodeWordsLE_length]; rfl
    rw [this]; decide
  have hSec := preparePrivateMem_preserves_secret standardPrivateLayout_valid initMem stateBytes inputBytes entropyBytes
    hStLen72 hInLen hEnt
  refine ⟨⟨m0, cost, .reject (wordToCanonVal (BitVec.ofNat 64 (0xFFFFFFFF#32 : BitVec 32).toNat)), [], hRun, hs0.sz, hCost, hBound, by decide, by decide, by decide, by decide,
    hs0.read72, rfl, rfl, hs0.decode9, ?_, ?_, hInv, ?_, hSec⟩⟩
  · unfold decodeWasmScalarOutcome
    simp only [show (0xFFFFFFFF#32 : BitVec 32).toInt < 0 by decide, ↓reduceIte]
  · change decodeWasmEffects? (leaseTrans.handlers[hIdx]'hh).emits [] = some []
    rfl
  · have hBind : ∃ pEnv, bindParams (leaseTrans.handlers[hIdx]'hh).params (argWords.map wordToCanonVal) = some pEnv :=
      ⟨((leaseTrans.handlers[hIdx]'hh).params.zip (argWords.map wordToCanonVal)).map
        (fun x => (x.1.name, x.2)), by simp [bindParams, hArgLen]⟩
    rcases hBind with ⟨pEnv, hpEnv⟩
    refine ⟨leaseTrans.handlers[hIdx]'hh, List.getElem_mem hh, rfl, pEnv, hpEnv, fun _ _ _ => rfl, hNotAcc pEnv hpEnv, rfl, rfl⟩

private theorem decodeWasmScalarOutcome_ok (rv : BitVec 32) (v : Word64) (bs : List UInt8)
    (hNonNeg : ¬ (rv.toInt < 0)) (hBs : bs = encodeU64LE v) :
    decodeWasmScalarOutcome rv bs = some (.ok (wordToCanonVal v)) := by
  unfold decodeWasmScalarOutcome
  simp only [hNonNeg, ↓reduceIte, hBs]
  have hd := decodeU64LE_encodeU64LE v []
  simp only [List.append_nil] at hd
  rw [hd]

private theorem decodeWasmEffects_1_3 (emits : List CanonEffectCall) (nm : String) (e0 e1 e2 : CanonExpr)
    (a0 a1 a2 : Word64) (hAt0 : emits[0]? = some { name := nm, args := [e0, e1, e2] }) :
    decodeWasmEffects? emits (encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE a1 ++ encodeU64LE a2) =
      some [(nm, [.u64 a0.toNat, .u64 a1.toNat, .u64 a2.toNat])] := by
  have hlen : (encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE a1 ++ encodeU64LE a2).length = 32 := by
    simp [encodeU64LE_length]
  unfold decodeWasmEffects?
  rw [hlen]
  simp only [show (32 % 32 != 0) = false by decide, Bool.false_eq_true, ↓reduceIte, show 32 / 32 = 1 by decide]
  unfold decodeWasmEffects?.go
  simp only [List.append_assoc]
  rw [decodeU64LE_encodeU64LE]; dsimp only
  rw [decodeU64LE_encodeU64LE]; dsimp only
  rw [decodeU64LE_encodeU64LE]; dsimp only
  have hd4 := decodeU64LE_encodeU64LE a2 []
  simp only [List.append_nil] at hd4
  rw [hd4]; dsimp only
  simp only [show (0#64 : BitVec 64).toNat = 0 by decide, hAt0]
  rfl

private theorem decodeWasmEffects_1_2 (emits : List CanonEffectCall) (nm : String) (e0 e1 : CanonExpr)
    (a0 a1 : Word64) (hAt0 : emits[0]? = some { name := nm, args := [e0, e1] }) :
    decodeWasmEffects? emits (encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE a1 ++ encodeU64LE 0#64) =
      some [(nm, [.u64 a0.toNat, .u64 a1.toNat])] := by
  have hlen : (encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE a1 ++ encodeU64LE 0#64).length = 32 := by
    simp [encodeU64LE_length]
  unfold decodeWasmEffects?
  rw [hlen]
  simp only [show (32 % 32 != 0) = false by decide, Bool.false_eq_true, ↓reduceIte, show 32 / 32 = 1 by decide]
  unfold decodeWasmEffects?.go
  simp only [List.append_assoc]
  rw [decodeU64LE_encodeU64LE]; dsimp only
  rw [decodeU64LE_encodeU64LE]; dsimp only
  rw [decodeU64LE_encodeU64LE]; dsimp only
  have hd4 := decodeU64LE_encodeU64LE 0#64 []
  simp only [List.append_nil] at hd4
  rw [hd4]; dsimp only
  simp only [show (0#64 : BitVec 64).toNat = 0 by decide, hAt0]
  rfl

/-! ### 7. Pure Expected Outcomes & Handler Proofs (`h0`..`h4`) -/

private def h0Expect (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 : Word64) :
    BitVec 32 × List Word64 × List UInt8 × List UInt8 :=
  if s7 == 1#64 && a2 == s3 && s3 == s4 && s3 == s5 &&
     (s0 == 0#64 || decide (s2.toNat ≤ s6.toNat) || s1 != a2) then
    (0x20000008#32, [a0, a2, s6 + a1, s3, s4, s5, s6, s7, 0#64], encodeU64LE a2,
      encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE a2 ++ encodeU64LE a1)
  else
    (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, s7, s8], [], [])

private def h1Expect (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 : Word64) :
    BitVec 32 × List Word64 × List UInt8 × List UInt8 :=
  if s7 == 1#64 && a1 == s3 && s3 == s4 && s3 == s5 &&
     decide (s6.toNat ≤ a2.toNat) && s0 == a0 && s1 == a1 && decide (a2.toNat < s2.toNat) then
    (0x00000008#32, [s0, s1, s2, s3, s4, s5, a2, s7, s8], encodeU64LE a1, [])
  else
    (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, s7, s8], [], [])

private def h2Expect (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 : Word64) :
    BitVec 32 × List Word64 × List UInt8 × List UInt8 :=
  if s7 == 1#64 && s0 == a0 && s3 == s4 && s1 == a1 && a1 == s3 then
    (0x20000008#32, [0#64, 0#64, 0#64, s3, s4, s5, s6, s7, 0#64], encodeU64LE a1,
      encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE a1 ++ encodeU64LE 0#64)
  else
    (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, s7, s8], [], [])

private def h3Expect (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 : Word64) :
    BitVec 32 × List Word64 × List UInt8 × List UInt8 :=
  if decide (s5.toNat ≤ a0.toNat) && decide (s3.toNat ≤ a0.toNat) &&
     (decide (s3.toNat < a0.toNat) || decide (s6.toNat ≤ a1.toNat)) then
    let newAv := if decide (s3.toNat < a0.toNat) then 0#64 else s7
    let newEn := if (a0 == s3 && decide (0 < s0.toNat) && s1 == a0 && decide (s2.toNat ≤ a1.toNat)) then 1#64 else s8
    (0x20000008#32, [s0, s1, s2, a0, s4, a0, a1, newAv, newEn], encodeU64LE a1,
      encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE a1 ++ encodeU64LE 0#64)
  else
    (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, s7, s8], [], [])

private def h4Expect (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 : Word64) :
    BitVec 32 × List Word64 × List UInt8 × List UInt8 :=
  if s7 == 0#64 && a0 == s3 && decide (s4.toNat < a0.toNat) && a0 == s5 &&
     decide (s6.toNat ≤ a1.toNat) && a2 == 7#64 then
    (0x20000008#32, [0#64, 0#64, 0#64, s3, a0, s5, a1, 1#64, 0#64], encodeU64LE a0,
      encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE a1 ++ encodeU64LE 0#64)
  else
    (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, s7, s8], [], [])

-- Compound boolean evaluator for `h0` slot-busy guard
private theorem step_h0_slot_cond {m : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {rest : List Instr} {outer : List LabelFrame} {s0 s1 s2 s6 a2 : Word64}
    (hLd0 : m.loadBytesNat 0x001000 8 = .ok s0.toNat)
    (hLd6 : m.loadBytesNat 0x001030 8 = .ok s6.toNat)
    (hLd2 : m.loadBytesNat 0x001010 8 = .ok s2.toNat)
    (hLd1 : m.loadBytesNat 0x001008 8 = .ok s1.toNat)
    (hLoc5 : locs[5]? = some (.i64 a2)) :
    let busy : Bool := (s0 != 0#64) && decide (s6.toNat < s2.toNat) && (s1 == a2)
    StepsTo 15
      (mkTop m cost locs []
        (ld64 0x001000#32 ++ [.i64_const 0#64, .i64_ne] ++
         ld64 0x001030#32 ++ ld64 0x001010#32 ++ [.i64_lt_u, .i32_and] ++
         ld64 0x001008#32 ++ [.local_get 5, .i64_eq, .i32_and] ++ rest) outer)
      (mkTop m (cost.add { alu := 11, mem := 4 }) locs [boolToI32 busy] rest outer) := by
  intro busy
  let r1 := [.i64_const 0#64, .i64_ne] ++ ld64 0x001030#32 ++ ld64 0x001010#32 ++ [.i64_lt_u, .i32_and] ++ ld64 0x001008#32 ++ [.local_get 5, .i64_eq, .i32_and] ++ rest
  let r2 := .i64_ne :: ld64 0x001030#32 ++ ld64 0x001010#32 ++ [.i64_lt_u, .i32_and] ++ ld64 0x001008#32 ++ [.local_get 5, .i64_eq, .i32_and] ++ rest
  let r3 := ld64 0x001030#32 ++ ld64 0x001010#32 ++ [.i64_lt_u, .i32_and] ++ ld64 0x001008#32 ++ [.local_get 5, .i64_eq, .i32_and] ++ rest
  let r4 := ld64 0x001010#32 ++ [.i64_lt_u, .i32_and] ++ ld64 0x001008#32 ++ [.local_get 5, .i64_eq, .i32_and] ++ rest
  let r5 := .i64_lt_u :: .i32_and :: ld64 0x001008#32 ++ [.local_get 5, .i64_eq, .i32_and] ++ rest
  let r6 := .i32_and :: ld64 0x001008#32 ++ [.local_get 5, .i64_eq, .i32_and] ++ rest
  let r7 := ld64 0x001008#32 ++ [.local_get 5, .i64_eq, .i32_and] ++ rest
  let r8 := .local_get 5 :: .i64_eq :: .i32_and :: rest
  let r9 := .i64_eq :: .i32_and :: rest
  let r10 := .i32_and :: rest
  have p4 := ((step_ld64_top (cost := cost) (locs := locs) (vals := []) (rest := r1) (outer := outer) 0x001000#32 hLd0).trans
    (step_i64_const_top 0#64)).trans
    (StepsTo.step1 (evs := []) (s2 := mkTop m (((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }) locs [boolToI32 (s0 != 0#64)] r3 outer) rfl)
  have p6 := (p4.trans (step_ld64_top 0x001030#32 hLd6)).trans (step_ld64_top 0x001010#32 hLd2)
  have p7 := p6.trans (StepsTo.step1 (evs := []) (s2 := mkTop m _ locs [boolToI32 (decide (s6.toNat < s2.toNat)), boolToI32 (s0 != 0#64)] r6 outer) rfl)
  have p8 := p7.trans (StepsTo.step1 (evs := []) (s2 := mkTop m _ locs [boolToI32 ((s0 != 0#64) && decide (s6.toNat < s2.toNat))] r7 outer)
    (by cases (s0 != 0#64) <;> cases (decide (s6.toNat < s2.toNat)) <;> rfl))
  have p10 := (p8.trans (step_ld64_top 0x001008#32 hLd1)).trans (step_local_get_top hLoc5)
  have p11 := p10.trans (StepsTo.step1 (evs := []) (s2 := mkTop m _ locs [boolToI32 (s1 == a2), boolToI32 ((s0 != 0#64) && decide (s6.toNat < s2.toNat))] r10 outer) rfl)
  have p12 := p11.trans (StepsTo.step1 (evs := []) (s2 := mkTop m _ locs [boolToI32 busy] rest outer)
    (by dsimp only [busy]; cases ((s0 != 0#64) && decide (s6.toNat < s2.toNat)) <;> cases (s1 == a2) <;> rfl))
  have hc : ((((((((((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1, mem := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 } =
      cost.add { alu := 11, mem := 4 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  simpa [hc, mkTop, mkS, ld64, r1] using p12

-- Compound boolean evaluator for `h3` expiry-notification check
private theorem step_h3_exp_cond {m : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {rest : List Instr} {outer : List LabelFrame} {s0 s1 s2 a0 a1 : Word64}
    (hLd0 : m.loadBytesNat 0x001000 8 = .ok s0.toNat)
    (hLd1 : m.loadBytesNat 0x001008 8 = .ok s1.toNat)
    (hLd2 : m.loadBytesNat 0x001010 8 = .ok s2.toNat)
    (hLoc3 : locs[3]? = some (.i64 a0))
    (hLoc4 : locs[4]? = some (.i64 a1)) :
    let expCond : Bool := decide (0 < s0.toNat) && (s1 == a0) && decide (s2.toNat ≤ a1.toNat)
    StepsTo 14
      (mkTop m cost locs []
        (ld64 0x001000#32 ++ [.i64_const 0#64, .i64_gt_u] ++
         ld64 0x001008#32 ++ [.local_get 3, .i64_eq, .i32_and] ++
         [.local_get 4] ++ ld64 0x001010#32 ++ [.i64_ge_u, .i32_and] ++ rest) outer)
      (mkTop m (cost.add { alu := 11, mem := 3 }) locs [boolToI32 expCond] rest outer) := by
  intro expCond
  let r1 := [.i64_const 0#64, .i64_gt_u] ++ ld64 0x001008#32 ++ [.local_get 3, .i64_eq, .i32_and, .local_get 4] ++ ld64 0x001010#32 ++ [.i64_ge_u, .i32_and] ++ rest
  let r2 := .i64_gt_u :: ld64 0x001008#32 ++ [.local_get 3, .i64_eq, .i32_and, .local_get 4] ++ ld64 0x001010#32 ++ [.i64_ge_u, .i32_and] ++ rest
  let r3 := ld64 0x001008#32 ++ [.local_get 3, .i64_eq, .i32_and, .local_get 4] ++ ld64 0x001010#32 ++ [.i64_ge_u, .i32_and] ++ rest
  let r4 := .local_get 3 :: .i64_eq :: .i32_and :: .local_get 4 :: ld64 0x001010#32 ++ [.i64_ge_u, .i32_and] ++ rest
  let r5 := .i64_eq :: .i32_and :: .local_get 4 :: ld64 0x001010#32 ++ [.i64_ge_u, .i32_and] ++ rest
  let r6 := .i32_and :: .local_get 4 :: ld64 0x001010#32 ++ [.i64_ge_u, .i32_and] ++ rest
  let r7 := .local_get 4 :: ld64 0x001010#32 ++ [.i64_ge_u, .i32_and] ++ rest
  let r8 := ld64 0x001010#32 ++ [.i64_ge_u, .i32_and] ++ rest
  let r9 := .i64_ge_u :: .i32_and :: rest
  let r10 := .i32_and :: rest
  have p4 := ((step_ld64_top (cost := cost) (locs := locs) (vals := []) (rest := r1) (outer := outer) 0x001000#32 hLd0).trans
    (step_i64_const_top 0#64)).trans
    (StepsTo.step1 (evs := []) (s2 := mkTop m (((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }) locs [boolToI32 (decide (0 < s0.toNat))] r3 outer) rfl)
  have p6 := (p4.trans (step_ld64_top 0x001008#32 hLd1)).trans (step_local_get_top hLoc3)
  have p7 := p6.trans (StepsTo.step1 (evs := []) (s2 := mkTop m _ locs [boolToI32 (s1 == a0), boolToI32 (decide (0 < s0.toNat))] r6 outer) rfl)
  have p8 := p7.trans (StepsTo.step1 (evs := []) (s2 := mkTop m _ locs [boolToI32 (decide (0 < s0.toNat) && (s1 == a0))] r7 outer)
    (by cases (decide (0 < s0.toNat)) <;> cases (s1 == a0) <;> rfl))
  have p10 := (p8.trans (step_local_get_top hLoc4)).trans (step_ld64_top 0x001010#32 hLd2)
  have p11 := p10.trans (StepsTo.step1 (evs := []) (s2 := mkTop m _ locs [boolToI32 (decide (s2.toNat ≤ a1.toNat)), boolToI32 (decide (0 < s0.toNat) && (s1 == a0))] r10 outer) rfl)
  have p12 := p11.trans (StepsTo.step1 (evs := []) (s2 := mkTop m _ locs [boolToI32 expCond] rest outer)
    (by dsimp only [expCond]; cases (decide (0 < s0.toNat) && (s1 == a0)) <;> cases (decide (s2.toNat ≤ a1.toNat)) <;> rfl))
  have hc : ((((((((((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 } =
      cost.add { alu := 11, mem := 3 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  simpa [hc, mkTop, mkS, ld64, r1] using p12

-- Handler 0: acquire(holder_id, ttl, clock_epoch)
private theorem exec_h0 (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 : Word64)
    (entropyBytes : List UInt8) (initMem : WasmMem)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (hEnt : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len)
    (hInv : (toTransitionContract canonicalBehavior).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8))
    (ha0Pos : 0 < a0.toNat) (ha1Pos : 0 < a1.toNat) (ha1Le : a1.toNat ≤ 1000000) (ha2Pos : 0 < a2.toNat) :
    let exp := h0Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2
    WasmStepResult s0 s1 s2 s3 s4 s5 s6 s7 s8 0 (by decide) [a0, a1, a2] entropyBytes initMem
      exp.1 exp.2.1 exp.2.2.1 exp.2.2.2 := by
  have hLInv := inv_extract s0 s1 s2 s3 s4 s5 s6 s7 s8 hInv
  have ha0Ne : a0 ≠ 0#64 := fun h => by subst h; simp at ha0Pos
  have ha1Ne : a1 ≠ 0#64 := fun h => by subst h; simp at ha1Pos
  have ha2Ne : a2 ≠ 0#64 := fun h => by subst h; simp at ha2Pos
  have hInLen : (encodeWordsLE [a0, a1, a2]).length = 24 := by rw [encodeWordsLE_length]; rfl
  let stateBytes := encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]
  let inputBytes := encodeWordsLE [a0, a1, a2]
  let m0 := preparePrivateMem standardPrivateLayout initMem stateBytes inputBytes entropyBytes
  have hs0 := prepared_state_slots initMem s0 s1 s2 s3 s4 s5 s6 s7 s8 inputBytes entropyBytes hSz (by rw [hInLen]; decide)
  have ⟨hIn0, hIn1, hIn2⟩ := prepared_input_3 initMem stateBytes entropyBytes a0 a1 a2 hSz
  have hStLen72 : stateBytes.length ≤ standardPrivateLayout.stateRegion.len := by
    have : stateBytes.length = 72 := by rw [encodeWordsLE_length]; rfl
    rw [this]; decide
  have hSec0 := preparePrivateMem_preserves_secret standardPrivateLayout_valid initMem stateBytes inputBytes entropyBytes
    hStLen72 (by rw [hInLen]; decide) hEnt
  rcases exec_enter_h0 m0 a0 a1 a2 hIn0 hIn1 hIn2 with ⟨st0, hInit, hEnter⟩
  let locs : Array Val := #[.i32 1#32, .i32 24#32, .i64 0#64, .i64 a0, .i64 a1, .i64 a2, .i64 0#64]
  let oF : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail.drop 3 }
  have hPreD :=
    (((hEnter.trans (step_g_eqz_pass (l := 3) (v := a0) rfl ha0Ne)).trans
      (step_g_eqz_pass (l := 4) (v := a1) rfl ha1Ne)).trans
      (step_g_loc_gt_const_pass (l := 4) (v := a1) (c := 1000000#64) rfl ha1Le)).trans
      (step_g_eqz_pass (l := 5) (v := a2) rfl ha2Ne)
  have hLd7 := loadBytesNat_of_readBytes_u64 m0 0x001038 s7 (by rw [hs0.sz]; decide) hs0.r7
  have hLd3 := loadBytesNat_of_readBytes_u64 m0 0x001018 s3 (by rw [hs0.sz]; decide) hs0.r3
  have hLd4 := loadBytesNat_of_readBytes_u64 m0 0x001020 s4 (by rw [hs0.sz]; decide) hs0.r4
  have hLd5 := loadBytesNat_of_readBytes_u64 m0 0x001028 s5 (by rw [hs0.sz]; decide) hs0.r5
  have hLd0 := loadBytesNat_of_readBytes_u64 m0 0x001000 s0 (by rw [hs0.sz]; decide) hs0.r0
  have hLd6 := loadBytesNat_of_readBytes_u64 m0 0x001030 s6 (by rw [hs0.sz]; decide) hs0.r6
  have hLd2 := loadBytesNat_of_readBytes_u64 m0 0x001010 s2 (by rw [hs0.sz]; decide) hs0.r2
  have hLd1 := loadBytesNat_of_readBytes_u64 m0 0x001008 s1 (by rw [hs0.sz]; decide) hs0.r1
  by_cases hAv : s7 = 1#64
  · subst hAv
    have hAuthEq : s4 = s3 := hLInv.av_auth rfl
    have hMaxEq : s5 = s3 := hLInv.ep_max.symm
    have hG1 := hPreD.trans (step_g_mem_ne_const_pass 0x001038#32 hLd7)
    by_cases hEp : s3 = a2
    · have hG2 := hG1.trans (step_g_mem_ne_loc_pass 0x001018#32 (v := s3) hLd3 (by rw [hEp]; rfl))
      have hG3 := hG2.trans (step_g_mem_ne_mem_pass 0x001018#32 0x001020#32 (v := s3) hLd3 (by rw [← hAuthEq]; exact hLd4))
      have hG4 := hG3.trans (step_g_mem_ne_mem_pass 0x001018#32 0x001028#32 (v := s3) hLd3 (by rw [← hMaxEq]; exact hLd5))
      have hG5 := hG4.trans (step_h0_slot_cond hLd0 hLd6 hLd2 hLd1 rfl)
      by_cases hBusy : ((s0 != 0#64) && decide (s6.toNat < s2.toNat) && (s1 == a2)) = true
      · have hExpEq : h0Expect s0 s1 s2 s3 s4 s5 s6 1#64 s8 a0 a1 a2 =
            (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, 1#64, s8], [], []) := by
          have hB := hBusy
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at hB
          rcases hB with ⟨⟨hs0n, hlt⟩, hs1e⟩
          unfold h0Expect
          have h1 : (s0 == 0#64) = false := beq_false_of_ne hs0n
          have h2 : decide (s2.toNat ≤ s6.toNat) = false := decide_eq_false (by omega)
          have h3 : (s1 != a2) = false := by simp [hs1e]
          simp [h1, h2, h3]
        simp only [hExpEq]
        rw [hBusy] at hG5
        have hHalt := hG5.halt halt_if_retNeg1_top
        have hRun := exec_from_init hInit hHalt (by decide)
        exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
          (by simpa [m0, stateBytes, inputBytes, hInLen] using hRun)
          ⟨by decide, by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
            simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero] at hpEnv hAcc
            simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at hBusy
            rcases hBusy with ⟨⟨hs0n, hlt⟩, hs1e⟩
            have hs0Nat : s0.toNat ≠ 0 := fun hz => hs0n (BitVec.eq_of_toNat_eq (by simpa using hz))
            unfold evalProp at hAcc
            simp [hs0Nat, hs1e, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc
            omega)
      · have hBusyF : ((s0 != 0#64) && decide (s6.toNat < s2.toNat) && (s1 == a2)) = false := by
          cases hb : ((s0 != 0#64) && decide (s6.toNat < s2.toNat) && (s1 == a2))
          · rfl
          · exact absurd hb hBusy
        have hSlotOk : s0 = 0#64 ∨ s2.toNat ≤ s6.toNat ∨ s1 ≠ a2 := by
          by_cases h0z : s0 = 0#64
          · exact Or.inl h0z
          · by_cases hle : s2.toNat ≤ s6.toNat
            · exact Or.inr (Or.inl hle)
            · by_cases hne : s1 ≠ a2
              · exact Or.inr (Or.inr hne)
              · have h1e : s1 = a2 := Classical.byContradiction hne
                have hlt : s6.toNat < s2.toNat := by omega
                simp [h0z, hlt, h1e] at hBusyF
        have hExpEq : h0Expect s0 s1 s2 s3 s4 s5 s6 1#64 s8 a0 a1 a2 =
            (0x20000008#32, [a0, a2, s6 + a1, s3, s4, s5, s6, 1#64, 0#64], encodeU64LE a2,
              encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE a2 ++ encodeU64LE a1) := by
          unfold h0Expect
          rcases hSlotOk with h0z | hle | hne
          · simp [hEp, hAuthEq, hMaxEq, h0z]
          · simp [hEp, hAuthEq, hMaxEq, hle]
          · have hneB : (s1 != a2) = true := bne_iff_ne.mpr hne
            simp [hEp, hAuthEq, hMaxEq, hneB]
        simp only [hExpEq]
        rw [hBusyF] at hG5
        have hSkip := hG5.trans step_if_skip_top
        have hAddLd := hSkip.trans (step_ld64_top 0x001030#32 hLd6)
        have hAddGet := hAddLd.trans (step_local_get_top (l := 4) (v := .i64 a1) rfl)
        have hAddOp := hAddGet.trans (step_i64_add_top s6 a1)
        have hAddSet := hAddOp.trans (step_local_set_top (l := 6) (v := .i64 (s6 + a1)) (by simp))
        let locs2 : Array Val := #[.i32 1#32, .i32 24#32, .i64 0#64, .i64 a0, .i64 a1, .i64 a2, .i64 (s6 + a1)]
        rcases hs0.set_slot 0 a0 (by decide) with ⟨m1, hSt0, _, hSec1, hs1⟩
        rcases hs1.set_slot 1 a2 (by decide) with ⟨m2, hSt1, _, hSec2, hs2⟩
        rcases hs2.set_slot 2 (s6 + a1) (by decide) with ⟨m3, hSt2, _, hSec3, hs3⟩
        rcases hs3.set_slot 8 0#64 (by decide) with ⟨m4, hSt3, _, hSec4, hs4⟩
        have hs4' : StateSlots m4 a0 a2 (s6 + a1) s3 s4 s5 s6 1#64 0#64 := by simpa using hs4
        have hU0 := hAddSet.trans (step_st64Local_top 0x001000#32 (locs := locs2) (l := 3) (v := a0) rfl hSt0)
        have hU1 := hU0.trans (step_st64Local_top 0x001008#32 (locs := locs2) (l := 5) (v := a2) rfl hSt1)
        have hU2 := hU1.trans (step_st64Local_top 0x001010#32 (locs := locs2) (l := 6) (v := s6 + a1) rfl hSt2)
        have hU3 := hU2.trans (step_st64Const_top 0x001040#32 (locs := locs2) (v := 0#64) hSt3)
        rcases exec_out_eff1_3 hs4' (locs := locs2) (lOut := 5) (l0 := 3) (l1 := 5) (l2 := 4) rfl rfl rfl rfl with
          ⟨fm, hOutHalt, hsF, hOutF, hEffF, hSecF⟩
        have hHalt := hU3.halt hOutHalt
        have hRun := exec_from_init hInit hHalt (by decide)
        have hAddNat : (s6 + a1).toNat = s6.toNat + a1.toNat := by
          have := hLInv.tick_le; rw [BitVec.toNat_add]; omega
        have hPostInv : LeaseInv a0 a2 (s6 + a1) s3 s4 s5 s6 1#64 0#64 :=
          ⟨hLInv.ep_pos, hLInv.ep_max, hLInv.auth_le, Or.inr rfl, fun _ => hAuthEq, hLInv.tick_le,
           fun hz => absurd hz ha0Ne, fun _ => ⟨ha2Pos, by have := hLInv.tick_le; omega⟩, Or.inl rfl⟩
        refine ⟨⟨fm, _, .ok (.u64 a2.toNat), [("acquired", [.u64 a0.toNat, .u64 a2.toNat, .u64 a1.toNat])],
          by simpa [m0, stateBytes, inputBytes, hInLen] using hRun,
          hsF.sz, ⟨by decide, by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide,
          hsF.read72, hOutF, hEffF, hsF.decode9,
          decodeWasmScalarOutcome_ok 0x20000008#32 a2 _ (by decide) hOutF,
          by dsimp only [standardPrivateLayout]; rw [show (unpackFrameRet 0x20000008#32).2.2 = 32 by rfl, hEffF]; exact decodeWasmEffects_1_3 _ _ _ _ _ a0 a2 a1 rfl,
          inv_make _ _ _ _ _ _ _ _ _ hPostInv, ?_,
          by rw [hSecF, hSec4, hSec3, hSec2, hSec1, hSec0]⟩⟩
        refine ⟨leaseTrans.handlers[0], List.Mem.head _, rfl,
          [("holder_id", .u64 a0.toNat), ("ttl", .u64 a1.toNat), ("clock_epoch", .u64 a2.toNat)], rfl, ?_, ?_, rfl, ?_, ?_⟩
        · intro sf' hsf' hNotC
          simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero] at hsf' hNotC
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf' hNotC
          rcases hsf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> simp at hNotC
        · simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero]; unfold evalProp
          rcases hSlotOk with h0z | hle | hne
          · simp [hEp, hAuthEq, hMaxEq, h0z, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
          · simp [hEp, hAuthEq, hMaxEq, hle, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
          · have hneNat : s1.toNat ≠ a2.toNat := fun he => hne (BitVec.eq_of_toNat_eq he)
            simp [hEp, hAuthEq, hMaxEq, hneNat, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
        · simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero]; unfold evalProp
          have hSumLt : s6.toNat + a1.toNat < 18446744073709551616 := by have := hLInv.tick_le; omega
          simp [hAddNat, hSumLt, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, mkEnv, envBind, envLookup, evalBinOp, evalValEq, u64InRange]
        · intro c hc; simp at hc
    · have hExpEq : h0Expect s0 s1 s2 s3 s4 s5 s6 1#64 s8 a0 a1 a2 =
          (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, 1#64, s8], [], []) := by
        unfold h0Expect; have hb : (a2 == s3) = false := beq_false_of_ne (Ne.symm hEp); simp [hb]
      simp only [hExpEq]
      have hHalt := hG1.halt (halt_g_mem_ne_loc_fail 0x001018#32 hLd3 rfl hEp)
      have hRun := exec_from_init hInit hHalt (by decide)
      have hNeNat : a2.toNat ≠ s3.toNat := fun he => hEp (BitVec.eq_of_toNat_eq he.symm)
      exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
        (by simpa [m0, stateBytes, inputBytes, hInLen] using hRun)
        ⟨by decide, by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
          simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero] at hpEnv hAcc
          simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
          unfold evalProp at hAcc
          simp [hNeNat, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
  · have hExpEq : h0Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 =
        (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, s7, s8], [], []) := by
      unfold h0Expect; have hb : (s7 == 1#64) = false := beq_false_of_ne hAv; simp [hb]
    simp only [hExpEq]
    have hHalt := hPreD.halt (halt_g_mem_ne_const_fail 0x001038#32 hLd7 hAv)
    have hRun := exec_from_init hInit hHalt (by decide)
    have hNeNat : s7.toNat ≠ 1 := fun he => hAv (BitVec.eq_of_toNat_eq (by simpa using he))
    exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
      (by simpa [m0, stateBytes, inputBytes, hInLen] using hRun)
      ⟨by decide, by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
        simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero] at hpEnv hAcc
        simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
        unfold evalProp at hAcc
        simp [hNeNat, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)

-- Handler 1: authorize(holder_id, req_epoch, clock_tick)
private theorem exec_h1 (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 : Word64)
    (entropyBytes : List UInt8) (initMem : WasmMem)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (hEnt : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len)
    (hInv : (toTransitionContract canonicalBehavior).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8))
    (ha0Pos : 0 < a0.toNat) (ha1Pos : 0 < a1.toNat) (ha2Le : a2.toNat ≤ 1000000000) :
    let exp := h1Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2
    WasmStepResult s0 s1 s2 s3 s4 s5 s6 s7 s8 1 (by decide) [a0, a1, a2] entropyBytes initMem
      exp.1 exp.2.1 exp.2.2.1 exp.2.2.2 := by
  have hLInv := inv_extract s0 s1 s2 s3 s4 s5 s6 s7 s8 hInv
  have ha0Ne : a0 ≠ 0#64 := fun h => by subst h; simp at ha0Pos
  have ha1Ne : a1 ≠ 0#64 := fun h => by subst h; simp at ha1Pos
  have hInLen : (encodeWordsLE [a0, a1, a2]).length = 24 := by rw [encodeWordsLE_length]; rfl
  let stateBytes := encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]
  let inputBytes := encodeWordsLE [a0, a1, a2]
  let m0 := preparePrivateMem standardPrivateLayout initMem stateBytes inputBytes entropyBytes
  have hs0 := prepared_state_slots initMem s0 s1 s2 s3 s4 s5 s6 s7 s8 inputBytes entropyBytes hSz (by rw [hInLen]; decide)
  have ⟨hIn0, hIn1, hIn2⟩ := prepared_input_3 initMem stateBytes entropyBytes a0 a1 a2 hSz
  have hStLen72 : stateBytes.length ≤ standardPrivateLayout.stateRegion.len := by
    have : stateBytes.length = 72 := by rw [encodeWordsLE_length]; rfl
    rw [this]; decide
  have hSec0 := preparePrivateMem_preserves_secret standardPrivateLayout_valid initMem stateBytes inputBytes entropyBytes
    hStLen72 (by rw [hInLen]; decide) hEnt
  rcases exec_enter_h1 m0 a0 a1 a2 hIn0 hIn1 hIn2 with ⟨st0, hInit, hEnter⟩
  let locs : Array Val := #[.i32 2#32, .i32 24#32, .i64 1#64, .i64 a0, .i64 a1, .i64 a2, .i64 0#64]
  let oF : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail.drop 7 }
  have hPreD :=
    ((hEnter.trans (step_g_eqz_pass (l := 3) (v := a0) rfl ha0Ne)).trans
      (step_g_eqz_pass (l := 4) (v := a1) rfl ha1Ne)).trans
      (step_g_loc_gt_const_pass (l := 5) (v := a2) (c := 1000000000#64) rfl ha2Le)
  have hLd7 := loadBytesNat_of_readBytes_u64 m0 0x001038 s7 (by rw [hs0.sz]; decide) hs0.r7
  have hLd3 := loadBytesNat_of_readBytes_u64 m0 0x001018 s3 (by rw [hs0.sz]; decide) hs0.r3
  have hLd4 := loadBytesNat_of_readBytes_u64 m0 0x001020 s4 (by rw [hs0.sz]; decide) hs0.r4
  have hLd5 := loadBytesNat_of_readBytes_u64 m0 0x001028 s5 (by rw [hs0.sz]; decide) hs0.r5
  have hLd6 := loadBytesNat_of_readBytes_u64 m0 0x001030 s6 (by rw [hs0.sz]; decide) hs0.r6
  have hLd0 := loadBytesNat_of_readBytes_u64 m0 0x001000 s0 (by rw [hs0.sz]; decide) hs0.r0
  have hLd1 := loadBytesNat_of_readBytes_u64 m0 0x001008 s1 (by rw [hs0.sz]; decide) hs0.r1
  have hLd2 := loadBytesNat_of_readBytes_u64 m0 0x001010 s2 (by rw [hs0.sz]; decide) hs0.r2
  by_cases hAv : s7 = 1#64
  · subst hAv
    have hAuthEq : s4 = s3 := hLInv.av_auth rfl
    have hMaxEq : s5 = s3 := hLInv.ep_max.symm
    have hG1 := hPreD.trans (step_g_mem_ne_const_pass 0x001038#32 hLd7)
    by_cases hEp : s3 = a1
    · have hG2 := hG1.trans (step_g_mem_ne_loc_pass 0x001018#32 (v := s3) hLd3 (by rw [hEp]; rfl))
      have hG3 := hG2.trans (step_g_mem_ne_mem_pass 0x001018#32 0x001020#32 (v := s3) hLd3 (by rw [← hAuthEq]; exact hLd4))
      have hG4 := hG3.trans (step_g_mem_ne_mem_pass 0x001018#32 0x001028#32 (v := s3) hLd3 (by rw [← hMaxEq]; exact hLd5))
      by_cases hTk : s6.toNat ≤ a2.toNat
      · have hG5 := hG4.trans (step_g_loc_lt_mem_pass 0x001030#32 rfl hLd6 hTk)
        by_cases hHld : s0 = a0
        · have hG6 := hG5.trans (step_g_mem_ne_loc_pass 0x001000#32 (v := s0) hLd0 (by rw [hHld]; rfl))
          by_cases hLep : s1 = a1
          · have hG7 := hG6.trans (step_g_mem_ne_loc_pass 0x001008#32 (v := s1) hLd1 (by rw [hLep]; rfl))
            by_cases hLtExp : a2.toNat < s2.toNat
            · have hExpEq : h1Expect s0 s1 s2 s3 s4 s5 s6 1#64 s8 a0 a1 a2 =
                  (0x00000008#32, [s0, s1, s2, s3, s4, s5, a2, 1#64, s8], encodeU64LE a1, []) := by
                unfold h1Expect; simp [hEp, hAuthEq, hMaxEq, hTk, hHld, hLep, hLtExp]
              simp only [hExpEq]
              have hG8 := hG7.trans (step_g_loc_ge_mem_pass 0x001010#32 rfl hLd2 hLtExp)
              rcases hs0.set_slot 6 a2 (by decide) with ⟨m1, hSt6, _, hSec1, hs1⟩
              have hs1' : StateSlots m1 s0 s1 s2 s3 s4 s5 a2 1#64 s8 := by simpa using hs1
              have hU0 := hG8.trans (step_st64Local_top 0x001030#32 (locs := locs) (l := 5) (v := a2) rfl hSt6)
              rcases exec_out_eff0 hs1' (locs := locs) (lOut := 4) rfl with ⟨fm, hOutHalt, hsF, hOutF, hSecF⟩
              have hHalt := hU0.halt hOutHalt
              have hRun := exec_from_init hInit hHalt (by decide)
              have hPostInv : LeaseInv s0 s1 s2 s3 s4 s5 a2 1#64 s8 :=
                ⟨hLInv.ep_pos, hLInv.ep_max, hLInv.auth_le, Or.inr rfl, fun _ => hAuthEq, ha2Le,
                 hLInv.free_clean, hLInv.held_ok, hLInv.notif_bin⟩
              refine ⟨⟨fm, _, .ok (.u64 a1.toNat), [],
                by simpa [m0, stateBytes, inputBytes, hInLen] using hRun,
                hsF.sz, ⟨by decide, by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide,
                hsF.read72, hOutF, rfl, hsF.decode9,
                decodeWasmScalarOutcome_ok 0x00000008#32 a1 _ (by decide) hOutF,
                by change decodeWasmEffects? leaseTrans.handlers[1].emits [] = some []; rfl,
                inv_make _ _ _ _ _ _ _ _ _ hPostInv, ?_,
                by rw [hSecF, hSec1, hSec0]⟩⟩
              refine ⟨leaseTrans.handlers[1], List.Mem.tail _ (List.Mem.head _), rfl,
                [("holder_id", .u64 a0.toNat), ("req_epoch", .u64 a1.toNat), ("clock_tick", .u64 a2.toNat)], rfl, ?_, ?_, rfl, ?_, ?_⟩
              · intro sf' hsf' hNotC
                simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hsf' hNotC
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf' hNotC
                rcases hsf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> simp at hNotC
              · simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ]; unfold evalProp
                simp [hEp, hAuthEq, hMaxEq, hTk, hHld, hLep, hLtExp, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
              · simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ]; unfold evalProp
                simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, mkEnv, envBind, envLookup, evalBinOp, evalValEq]
              · intro c hc; simp at hc
            · have hGe : s2.toNat ≤ a2.toNat := by omega
              have hExpEq : h1Expect s0 s1 s2 s3 s4 s5 s6 1#64 s8 a0 a1 a2 =
                  (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, 1#64, s8], [], []) := by
                unfold h1Expect; have hb : decide (a2.toNat < s2.toNat) = false := decide_eq_false (by omega); simp [hb]
              simp only [hExpEq]
              have hHalt := hG7.halt (halt_g_loc_ge_mem_fail 0x001010#32 rfl hLd2 hGe)
              have hRun := exec_from_init hInit hHalt (by decide)
              exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
                (by simpa [m0, stateBytes, inputBytes, hInLen] using hRun)
                ⟨by decide, by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
                  simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc
                  simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
                  unfold evalProp at hAcc
                  simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc
                  omega)
          · have hExpEq : h1Expect s0 s1 s2 s3 s4 s5 s6 1#64 s8 a0 a1 a2 =
                (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, 1#64, s8], [], []) := by
              unfold h1Expect; have hb : (s1 == a1) = false := beq_false_of_ne hLep; simp [hb]
            simp only [hExpEq]
            have hHalt := hG6.halt (halt_g_mem_ne_loc_fail 0x001008#32 hLd1 rfl hLep)
            have hRun := exec_from_init hInit hHalt (by decide)
            have hNeNat : s1.toNat ≠ a1.toNat := fun he => hLep (BitVec.eq_of_toNat_eq he)
            exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
              (by simpa [m0, stateBytes, inputBytes, hInLen] using hRun)
              ⟨by decide, by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
                simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc
                simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
                unfold evalProp at hAcc
                simp [hNeNat, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
        · have hExpEq : h1Expect s0 s1 s2 s3 s4 s5 s6 1#64 s8 a0 a1 a2 =
              (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, 1#64, s8], [], []) := by
            unfold h1Expect; have hb : (s0 == a0) = false := beq_false_of_ne hHld; simp [hb]
          simp only [hExpEq]
          have hHalt := hG5.halt (halt_g_mem_ne_loc_fail 0x001000#32 hLd0 rfl hHld)
          have hRun := exec_from_init hInit hHalt (by decide)
          have hNeNat : s0.toNat ≠ a0.toNat := fun he => hHld (BitVec.eq_of_toNat_eq he)
          exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
            (by simpa [m0, stateBytes, inputBytes, hInLen] using hRun)
            ⟨by decide, by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
              simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc
              simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
              unfold evalProp at hAcc
              simp [hNeNat, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
      · have hLt : a2.toNat < s6.toNat := by omega
        have hExpEq : h1Expect s0 s1 s2 s3 s4 s5 s6 1#64 s8 a0 a1 a2 =
            (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, 1#64, s8], [], []) := by
          unfold h1Expect; have hb : decide (s6.toNat ≤ a2.toNat) = false := decide_eq_false (by omega); simp [hb]
        simp only [hExpEq]
        have hHalt := hG4.halt (halt_g_loc_lt_mem_fail 0x001030#32 rfl hLd6 hLt)
        have hRun := exec_from_init hInit hHalt (by decide)
        exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
          (by simpa [m0, stateBytes, inputBytes, hInLen] using hRun)
          ⟨by decide, by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
            simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc
            simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
            unfold evalProp at hAcc
            simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc
            omega)
    · have hExpEq : h1Expect s0 s1 s2 s3 s4 s5 s6 1#64 s8 a0 a1 a2 =
          (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, 1#64, s8], [], []) := by
        unfold h1Expect; have hb : (a1 == s3) = false := beq_false_of_ne (Ne.symm hEp); simp [hb]
      simp only [hExpEq]
      have hHalt := hG1.halt (halt_g_mem_ne_loc_fail 0x001018#32 hLd3 rfl hEp)
      have hRun := exec_from_init hInit hHalt (by decide)
      have hNeNat : a1.toNat ≠ s3.toNat := fun he => hEp (BitVec.eq_of_toNat_eq he.symm)
      exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
        (by simpa [m0, stateBytes, inputBytes, hInLen] using hRun)
        ⟨by decide, by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
          simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc
          simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
          unfold evalProp at hAcc
          simp [hNeNat, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
  · have hExpEq : h1Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 =
        (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, s7, s8], [], []) := by
      unfold h1Expect; have hb : (s7 == 1#64) = false := beq_false_of_ne hAv; simp [hb]
    simp only [hExpEq]
    have hHalt := hPreD.halt (halt_g_mem_ne_const_fail 0x001038#32 hLd7 hAv)
    have hRun := exec_from_init hInit hHalt (by decide)
    have hNeNat : s7.toNat ≠ 1 := fun he => hAv (BitVec.eq_of_toNat_eq (by simpa using he))
    exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
      (by simpa [m0, stateBytes, inputBytes, hInLen] using hRun)
      ⟨by decide, by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
        simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc
        simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
        unfold evalProp at hAcc
        simp [hNeNat, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)

-- Handler 2: release(holder_id, req_epoch)
private theorem exec_h2 (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 : Word64)
    (entropyBytes : List UInt8) (initMem : WasmMem)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (hEnt : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len)
    (hInv : (toTransitionContract canonicalBehavior).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8))
    (ha0Pos : 0 < a0.toNat) (ha1Pos : 0 < a1.toNat) :
    let exp := h2Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1
    WasmStepResult s0 s1 s2 s3 s4 s5 s6 s7 s8 2 (by decide) [a0, a1] entropyBytes initMem
      exp.1 exp.2.1 exp.2.2.1 exp.2.2.2 := by
  have hLInv := inv_extract s0 s1 s2 s3 s4 s5 s6 s7 s8 hInv
  have ha0Ne : a0 ≠ 0#64 := fun h => by subst h; simp at ha0Pos
  have ha1Ne : a1 ≠ 0#64 := fun h => by subst h; simp at ha1Pos
  have hInLen : (encodeWordsLE [a0, a1]).length = 16 := by rw [encodeWordsLE_length]; rfl
  let stateBytes := encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]
  let inputBytes := encodeWordsLE [a0, a1]
  let m0 := preparePrivateMem standardPrivateLayout initMem stateBytes inputBytes entropyBytes
  have hs0 := prepared_state_slots initMem s0 s1 s2 s3 s4 s5 s6 s7 s8 inputBytes entropyBytes hSz (by rw [hInLen]; decide)
  have ⟨hIn0, hIn1⟩ := prepared_input_2 initMem stateBytes entropyBytes a0 a1 hSz
  have hStLen72 : stateBytes.length ≤ standardPrivateLayout.stateRegion.len := by
    have : stateBytes.length = 72 := by rw [encodeWordsLE_length]; rfl
    rw [this]; decide
  have hSec0 := preparePrivateMem_preserves_secret standardPrivateLayout_valid initMem stateBytes inputBytes entropyBytes
    hStLen72 (by rw [hInLen]; decide) hEnt
  rcases exec_enter_h2 m0 a0 a1 hIn0 hIn1 with ⟨st0, hInit, hEnter⟩
  let locs : Array Val := #[.i32 3#32, .i32 16#32, .i64 2#64, .i64 a0, .i64 a1, .i64 0#64, .i64 0#64]
  let oF : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail.drop 11 }
  have hPreD :=
    (hEnter.trans (step_g_eqz_pass (l := 3) (v := a0) rfl ha0Ne)).trans
      (step_g_eqz_pass (l := 4) (v := a1) rfl ha1Ne)
  have hLd7 := loadBytesNat_of_readBytes_u64 m0 0x001038 s7 (by rw [hs0.sz]; decide) hs0.r7
  have hLd0 := loadBytesNat_of_readBytes_u64 m0 0x001000 s0 (by rw [hs0.sz]; decide) hs0.r0
  have hLd3 := loadBytesNat_of_readBytes_u64 m0 0x001018 s3 (by rw [hs0.sz]; decide) hs0.r3
  have hLd4 := loadBytesNat_of_readBytes_u64 m0 0x001020 s4 (by rw [hs0.sz]; decide) hs0.r4
  have hLd1 := loadBytesNat_of_readBytes_u64 m0 0x001008 s1 (by rw [hs0.sz]; decide) hs0.r1
  by_cases hAv : s7 = 1#64
  · subst hAv
    have hAuthEq : s4 = s3 := hLInv.av_auth rfl
    have hG1 := hPreD.trans (step_g_mem_ne_const_pass 0x001038#32 hLd7)
    by_cases hHld : s0 = a0
    · have hG2 := hG1.trans (step_g_mem_ne_loc_pass 0x001000#32 (v := s0) hLd0 (by rw [hHld]; rfl))
      have hG3 := hG2.trans (step_g_mem_ne_mem_pass 0x001018#32 0x001020#32 (v := s3) hLd3 (by rw [← hAuthEq]; exact hLd4))
      by_cases hLep : s1 = a1
      · have hG4 := hG3.trans (step_g_mem_ne_loc_pass 0x001008#32 (v := s1) hLd1 (by rw [hLep]; rfl))
        by_cases hEp : s3 = a1
        · have hExpEq : h2Expect s0 s1 s2 s3 s4 s5 s6 1#64 s8 a0 a1 =
              (0x20000008#32, [0#64, 0#64, 0#64, s3, s4, s5, s6, 1#64, 0#64], encodeU64LE a1,
                encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE a1 ++ encodeU64LE 0#64) := by
            unfold h2Expect; simp [hHld, hAuthEq, hLep, hEp]
          simp only [hExpEq]
          have hG5 := hG4.trans (step_g_mem_ne_loc_pass 0x001018#32 (v := s3) hLd3 (by rw [hEp]; rfl))
          rcases hs0.set_slot 0 0#64 (by decide) with ⟨m1, hSt0, _, hSec1, hs1⟩
          rcases hs1.set_slot 1 0#64 (by decide) with ⟨m2, hSt1, _, hSec2, hs2⟩
          rcases hs2.set_slot 2 0#64 (by decide) with ⟨m3, hSt2, _, hSec3, hs3⟩
          rcases hs3.set_slot 8 0#64 (by decide) with ⟨m4, hSt3, _, hSec4, hs4⟩
          have hs4' : StateSlots m4 0#64 0#64 0#64 s3 s4 s5 s6 1#64 0#64 := by simpa using hs4
          have hU0 := hG5.trans (step_st64Const_top 0x001000#32 hSt0)
          have hU1 := hU0.trans (step_st64Const_top 0x001008#32 hSt1)
          have hU2 := hU1.trans (step_st64Const_top 0x001010#32 hSt2)
          have hU3 := hU2.trans (step_st64Const_top 0x001040#32 hSt3)
          rcases exec_out_eff1_2 hs4' (locs := locs) (lOut := 4) (l0 := 3) (l1 := 4) rfl rfl rfl with
            ⟨fm, hOutHalt, hsF, hOutF, hEffF, hSecF⟩
          have hHalt := hU3.halt hOutHalt
          have hRun := exec_from_init hInit hHalt (by decide)
          have hPostInv : LeaseInv 0#64 0#64 0#64 s3 s4 s5 s6 1#64 0#64 :=
            ⟨hLInv.ep_pos, hLInv.ep_max, hLInv.auth_le, Or.inr rfl, fun _ => hAuthEq, hLInv.tick_le,
             fun _ => ⟨rfl, rfl⟩, fun hz => by simp at hz, Or.inl rfl⟩
          refine ⟨⟨fm, _, .ok (.u64 a1.toNat), [("released", [.u64 a0.toNat, .u64 a1.toNat])],
            by simpa [m0, stateBytes, inputBytes, hInLen] using hRun,
            hsF.sz, ⟨by decide, by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide,
            hsF.read72, hOutF, hEffF, hsF.decode9,
            decodeWasmScalarOutcome_ok 0x20000008#32 a1 _ (by decide) hOutF,
            by dsimp only [standardPrivateLayout]; rw [show (unpackFrameRet 0x20000008#32).2.2 = 32 by rfl, hEffF]; exact decodeWasmEffects_1_2 _ _ _ _ a0 a1 rfl,
            inv_make _ _ _ _ _ _ _ _ _ hPostInv, ?_,
            by rw [hSecF, hSec4, hSec3, hSec2, hSec1, hSec0]⟩⟩
          refine ⟨leaseTrans.handlers[2], List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl,
            [("holder_id", .u64 a0.toNat), ("req_epoch", .u64 a1.toNat)], rfl, ?_, ?_, rfl, ?_, ?_⟩
          · intro sf' hsf' hNotC
            simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hsf' hNotC
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf' hNotC
            rcases hsf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> simp at hNotC
          · simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ]; unfold evalProp
            simp [hHld, hAuthEq, hLep, hEp, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
          · simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ]; unfold evalProp
            simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, mkEnv, envBind, envLookup, evalBinOp, evalValEq, u64InRange]
          · intro c hc; simp at hc
        · have hExpEq : h2Expect s0 s1 s2 s3 s4 s5 s6 1#64 s8 a0 a1 =
              (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, 1#64, s8], [], []) := by
            unfold h2Expect; have hb : (a1 == s3) = false := beq_false_of_ne (Ne.symm hEp); simp [hb]
          simp only [hExpEq]
          have hHalt := hG4.halt (halt_g_mem_ne_loc_fail 0x001018#32 hLd3 rfl hEp)
          have hRun := exec_from_init hInit hHalt (by decide)
          have hNeNat : a1.toNat ≠ s3.toNat := fun he => hEp (BitVec.eq_of_toNat_eq he.symm)
          exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
            (by simpa [m0, stateBytes, inputBytes, hInLen] using hRun)
            ⟨by decide, by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
              simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc
              simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
              unfold evalProp at hAcc
              simp [hNeNat, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
      · have hExpEq : h2Expect s0 s1 s2 s3 s4 s5 s6 1#64 s8 a0 a1 =
            (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, 1#64, s8], [], []) := by
          unfold h2Expect; have hb : (s1 == a1) = false := beq_false_of_ne hLep; simp [hb]
        simp only [hExpEq]
        have hHalt := hG3.halt (halt_g_mem_ne_loc_fail 0x001008#32 hLd1 rfl hLep)
        have hRun := exec_from_init hInit hHalt (by decide)
        have hNeNat : s1.toNat ≠ a1.toNat := fun he => hLep (BitVec.eq_of_toNat_eq he)
        exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
          (by simpa [m0, stateBytes, inputBytes, hInLen] using hRun)
          ⟨by decide, by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
            simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc
            simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
            unfold evalProp at hAcc
            simp [hNeNat, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
    · have hExpEq : h2Expect s0 s1 s2 s3 s4 s5 s6 1#64 s8 a0 a1 =
          (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, 1#64, s8], [], []) := by
        unfold h2Expect; have hb : (s0 == a0) = false := beq_false_of_ne hHld; simp [hb]
      simp only [hExpEq]
      have hHalt := hG1.halt (halt_g_mem_ne_loc_fail 0x001000#32 hLd0 rfl hHld)
      have hRun := exec_from_init hInit hHalt (by decide)
      have hNeNat : s0.toNat ≠ a0.toNat := fun he => hHld (BitVec.eq_of_toNat_eq he)
      exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
        (by simpa [m0, stateBytes, inputBytes, hInLen] using hRun)
        ⟨by decide, by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
          simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc
          simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
          unfold evalProp at hAcc
          simp [hNeNat, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
  · have hExpEq : h2Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 =
        (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, s7, s8], [], []) := by
      unfold h2Expect; have hb : (s7 == 1#64) = false := beq_false_of_ne hAv; simp [hb]
    simp only [hExpEq]
    have hHalt := hPreD.halt (halt_g_mem_ne_const_fail 0x001038#32 hLd7 hAv)
    have hRun := exec_from_init hInit hHalt (by decide)
    have hNeNat : s7.toNat ≠ 1 := fun he => hAv (BitVec.eq_of_toNat_eq (by simpa using he))
    exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
      (by simpa [m0, stateBytes, inputBytes, hInLen] using hRun)
      ⟨by decide, by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
        simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc
        simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
        unfold evalProp at hAcc
        simp [hNeNat, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)

-- Handler 3: tick_clock(clock_epoch, clock_tick)
private theorem exec_h3 (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 : Word64)
    (entropyBytes : List UInt8) (initMem : WasmMem)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (hEnt : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len)
    (hInv : (toTransitionContract canonicalBehavior).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8))
    (ha0Pos : 0 < a0.toNat) (ha1Le : a1.toNat ≤ 1000000000) :
    let exp := h3Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1
    WasmStepResult s0 s1 s2 s3 s4 s5 s6 s7 s8 3 (by decide) [a0, a1] entropyBytes initMem
      exp.1 exp.2.1 exp.2.2.1 exp.2.2.2 := by
  have hLInv := inv_extract s0 s1 s2 s3 s4 s5 s6 s7 s8 hInv
  have ha0Ne : a0 ≠ 0#64 := fun h => by subst h; simp at ha0Pos
  have hInLen : (encodeWordsLE [a0, a1]).length = 16 := by rw [encodeWordsLE_length]; rfl
  let stateBytes := encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]
  let inputBytes := encodeWordsLE [a0, a1]
  let m0 := preparePrivateMem standardPrivateLayout initMem stateBytes inputBytes entropyBytes
  have hs0 := prepared_state_slots initMem s0 s1 s2 s3 s4 s5 s6 s7 s8 inputBytes entropyBytes hSz (by rw [hInLen]; decide)
  have ⟨hIn0, hIn1⟩ := prepared_input_2 initMem stateBytes entropyBytes a0 a1 hSz
  have hStLen72 : stateBytes.length ≤ standardPrivateLayout.stateRegion.len := by
    have : stateBytes.length = 72 := by rw [encodeWordsLE_length]; rfl
    rw [this]; decide
  have hSec0 := preparePrivateMem_preserves_secret standardPrivateLayout_valid initMem stateBytes inputBytes entropyBytes
    hStLen72 (by rw [hInLen]; decide) hEnt
  rcases exec_enter_h3 m0 a0 a1 hIn0 hIn1 with ⟨st0, hInit, hEnter⟩
  let locs : Array Val := #[.i32 4#32, .i32 16#32, .i64 3#64, .i64 a0, .i64 a1, .i64 0#64, .i64 0#64]
  let oF : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail.drop 15 }
  have hPreD :=
    (hEnter.trans (step_g_eqz_pass (l := 3) (v := a0) rfl ha0Ne)).trans
      (step_g_loc_gt_const_pass (l := 4) (v := a1) (c := 1000000000#64) rfl ha1Le)
  have hLd5 := loadBytesNat_of_readBytes_u64 m0 0x001028 s5 (by rw [hs0.sz]; decide) hs0.r5
  have hLd3 := loadBytesNat_of_readBytes_u64 m0 0x001018 s3 (by rw [hs0.sz]; decide) hs0.r3
  have hLd6 := loadBytesNat_of_readBytes_u64 m0 0x001030 s6 (by rw [hs0.sz]; decide) hs0.r6
  by_cases hGeMax : s5.toNat ≤ a0.toNat
  · have hGeEp : s3.toNat ≤ a0.toNat := by rw [hLInv.ep_max]; exact hGeMax
    have hG1 := hPreD.trans (step_g_loc_lt_mem_pass 0x001028#32 rfl hLd5 hGeMax)
    have hLdS3 := hG1.trans (step_ld64_top 0x001018#32 hLd3)
    have hSet6 := hLdS3.trans (step_local_set_top (l := 6) (v := .i64 s3) (by simp))
    let locs2 : Array Val := #[.i32 4#32, .i32 16#32, .i64 3#64, .i64 a0, .i64 a1, .i64 0#64, .i64 s3]
    have hG2 := hSet6.trans (step_g_loc_lt_loc_pass (locs := locs2) (l1 := 3) (l2 := 6) rfl rfl hGeEp)
    have hCmp1 := hG2.trans (step_local_get_top (locs := locs2) (l := 3) (v := .i64 a0) rfl)
    have hCmp2 := hCmp1.trans (step_local_get_top (locs := locs2) (l := 6) (v := .i64 s3) rfl)
    by_cases hEpGt : s3.toNat < a0.toNat
    · have hExpEq : h3Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 =
          (0x20000008#32, [s0, s1, s2, a0, s4, a0, a1, 0#64, s8], encodeU64LE a1,
            encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE a1 ++ encodeU64LE 0#64) := by
        unfold h3Expect
        have hne : (a0 == s3) = false := beq_false_of_ne (fun h => by subst h; omega)
        simp [hGeMax, hGeEp, hEpGt, hne]
      simp only [hExpEq]
      have hEnterThen := (hCmp2.trans (step_i64_gt_u_top_true hEpGt)).trans step_if_enter_top
      rcases hs0.set_slot 3 a0 (by decide) with ⟨m1, hSt3, _, hSec1, hs1⟩
      rcases hs1.set_slot 5 a0 (by decide) with ⟨m2, hSt5, _, hSec2, hs2⟩
      rcases hs2.set_slot 6 a1 (by decide) with ⟨m3, hSt6, _, hSec3, hs3⟩
      rcases hs3.set_slot 7 0#64 (by decide) with ⟨m4, hSt7, _, hSec4, hs4⟩
      have hs4' : StateSlots m4 s0 s1 s2 a0 s4 a0 a1 0#64 s8 := by simpa using hs4
      have hU0 := hEnterThen.trans (step_st64Local_top 0x001018#32 (locs := locs2) (l := 3) (v := a0) rfl hSt3)
      have hU1 := hU0.trans (step_st64Local_top 0x001028#32 (locs := locs2) (l := 3) (v := a0) rfl hSt5)
      have hU2 := hU1.trans (step_st64Local_top 0x001030#32 (locs := locs2) (l := 4) (v := a1) rfl hSt6)
      have hU3 := hU2.trans (step_st64Const_top 0x001038#32 (locs := locs2) (v := 0#64) hSt7)
      have hPop := hU3.trans step_pop_empty_top
      rcases exec_out_eff1_2 hs4' (locs := locs2) (lOut := 4) (l0 := 3) (l1 := 4) rfl rfl rfl with
        ⟨fm, hOutHalt, hsF, hOutF, hEffF, hSecF⟩
      have hHalt := hPop.halt hOutHalt
      have hRun := exec_from_init hInit hHalt (by decide)
      have hPostInv : LeaseInv s0 s1 s2 a0 s4 a0 a1 0#64 s8 :=
        ⟨ha0Pos, rfl, by have := hLInv.auth_le; omega, Or.inl rfl, (fun h01 => by cases h01), ha1Le,
         hLInv.free_clean, hLInv.held_ok, hLInv.notif_bin⟩
      refine ⟨⟨fm, _, .ok (.u64 a1.toNat), [("lease_expired_scan", [.u64 a0.toNat, .u64 a1.toNat])],
        by simpa [m0, stateBytes, inputBytes, hInLen] using hRun,
        hsF.sz, ⟨by decide, by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide,
        hsF.read72, hOutF, hEffF, hsF.decode9,
        decodeWasmScalarOutcome_ok 0x20000008#32 a1 _ (by decide) hOutF,
        by dsimp only [standardPrivateLayout]; rw [show (unpackFrameRet 0x20000008#32).2.2 = 32 by rfl, hEffF]; exact decodeWasmEffects_1_2 _ _ _ _ a0 a1 rfl,
        inv_make _ _ _ _ _ _ _ _ _ hPostInv, ?_,
        by rw [hSecF, hSec4, hSec3, hSec2, hSec1, hSec0]⟩⟩
      refine ⟨leaseTrans.handlers[3], List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl,
        [("clock_epoch", .u64 a0.toNat), ("clock_tick", .u64 a1.toNat)], rfl, ?_, ?_, rfl, ?_, ?_⟩
      · intro sf' hsf' hNotC
        simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hsf' hNotC
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf' hNotC
        rcases hsf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> simp at hNotC
      · simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ]; unfold evalProp
        simp [hGeMax, hGeEp, hEpGt, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp]
      · simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ]; unfold evalProp
        have hNeNat : a0.toNat ≠ s3.toNat := by omega
        have hBeqF : (a0.toNat == s3.toNat) = false := beq_false_of_ne hNeNat
        simp [hEpGt, hBeqF, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, mkEnv, envBind, envLookup, evalBinOp, evalValEq, u64InRange]
      · intro c hc; simp at hc
    · have hEpEq : a0 = s3 := BitVec.eq_of_toNat_eq (by omega)
      have hEnterElse := (hCmp2.trans (step_i64_gt_u_top_false hEpGt)).trans step_if_else_top
      by_cases hTkGe : s6.toNat ≤ a1.toNat
      · have hG3 := hEnterElse.trans (step_g_loc_lt_mem_pass 0x001030#32 (locs := locs2) rfl hLd6 hTkGe)
        rcases hs0.set_slot 3 a0 (by decide) with ⟨m1, hSt3, _, hSec1, hs1⟩
        rcases hs1.set_slot 5 a0 (by decide) with ⟨m2, hSt5, _, hSec2, hs2⟩
        rcases hs2.set_slot 6 a1 (by decide) with ⟨m3, hSt6, _, hSec3, hs3⟩
        have hs3' : StateSlots m3 s0 s1 s2 a0 s4 a0 a1 s7 s8 := by simpa using hs3
        have hU0 := hG3.trans (step_st64Local_top 0x001018#32 (locs := locs2) (l := 3) (v := a0) rfl hSt3)
        have hU1 := hU0.trans (step_st64Local_top 0x001028#32 (locs := locs2) (l := 3) (v := a0) rfl hSt5)
        have hU2 := hU1.trans (step_st64Local_top 0x001030#32 (locs := locs2) (l := 4) (v := a1) rfl hSt6)
        have hLd0' := loadBytesNat_of_readBytes_u64 m3 0x001000 s0 (by rw [hs3'.sz]; decide) hs3'.r0
        have hLd1' := loadBytesNat_of_readBytes_u64 m3 0x001008 s1 (by rw [hs3'.sz]; decide) hs3'.r1
        have hLd2' := loadBytesNat_of_readBytes_u64 m3 0x001010 s2 (by rw [hs3'.sz]; decide) hs3'.r2
        have hExpEv := hU2.trans (step_h3_exp_cond (locs := locs2) hLd0' hLd1' hLd2' rfl rfl)
        by_cases hExpHit : (decide (0 < s0.toNat) && (s1 == a0) && decide (s2.toNat ≤ a1.toNat)) = true
        · have hExpEq : h3Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 =
              (0x20000008#32, [s0, s1, s2, a0, s4, a0, a1, s7, 1#64], encodeU64LE a1,
                encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE a1 ++ encodeU64LE 0#64) := by
            unfold h3Expect
            have hEH := hExpHit
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hEH
            simp [hEpEq, hLInv.ep_max, hTkGe, hEH.1.1, hEH.1.2, hEH.2]
          simp only [hExpEq]
          rw [hExpHit] at hExpEv
          have hEntIn := hExpEv.trans step_if_enter_top
          rcases hs3'.set_slot 8 1#64 (by decide) with ⟨m4, hSt8, _, hSec4, hs4⟩
          have hs4' : StateSlots m4 s0 s1 s2 a0 s4 a0 a1 s7 1#64 := by simpa using hs4
          have hU4 := hEntIn.trans (step_st64Const_top 0x001040#32 (locs := locs2) (v := 1#64) hSt8)
          have hPop1 := hU4.trans step_pop_empty_top
          have hPop2 := hPop1.trans step_pop_empty_top
          rcases exec_out_eff1_2 hs4' (locs := locs2) (lOut := 4) (l0 := 3) (l1 := 4) rfl rfl rfl with
            ⟨fm, hOutHalt, hsF, hOutF, hEffF, hSecF⟩
          have hHalt := hPop2.halt hOutHalt
          have hRun := exec_from_init hInit hHalt (by decide)
          have hPostInv : LeaseInv s0 s1 s2 a0 s4 a0 a1 s7 1#64 :=
            ⟨ha0Pos, rfl, by rw [hEpEq, hLInv.ep_max]; exact hLInv.auth_le, hLInv.av_bin,
             fun h7 => by rw [hEpEq]; exact hLInv.av_auth h7, ha1Le,
             hLInv.free_clean, hLInv.held_ok, Or.inr rfl⟩
          refine ⟨⟨fm, _, .ok (.u64 a1.toNat), [("lease_expired_scan", [.u64 a0.toNat, .u64 a1.toNat])],
            by simpa [m0, stateBytes, inputBytes, hInLen] using hRun,
            hsF.sz, ⟨by decide, by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide,
            hsF.read72, hOutF, hEffF, hsF.decode9,
            decodeWasmScalarOutcome_ok 0x20000008#32 a1 _ (by decide) hOutF,
            by dsimp only [standardPrivateLayout]; rw [show (unpackFrameRet 0x20000008#32).2.2 = 32 by rfl, hEffF]; exact decodeWasmEffects_1_2 _ _ _ _ a0 a1 rfl,
            inv_make _ _ _ _ _ _ _ _ _ hPostInv, ?_,
            by rw [hSecF, hSec4, hSec3, hSec2, hSec1, hSec0]⟩⟩
          refine ⟨leaseTrans.handlers[3], List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl,
            [("clock_epoch", .u64 a0.toNat), ("clock_tick", .u64 a1.toNat)], rfl, ?_, ?_, rfl, ?_, ?_⟩
          · intro sf' hsf' hNotC
            simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hsf' hNotC
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf' hNotC
            rcases hsf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> simp at hNotC
          · simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ]; unfold evalProp
            simp [hGeMax, hGeEp, hTkGe, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp]
          · simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ]; unfold evalProp
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hExpHit
            simp [hEpEq, hExpHit.1.1, hExpHit.1.2, hExpHit.2, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, mkEnv, envBind, envLookup, evalBinOp, evalValEq, u64InRange]
          · intro c hc; simp at hc
        · have hExpHitF : (decide (0 < s0.toNat) && (s1 == a0) && decide (s2.toNat ≤ a1.toNat)) = false := by
            cases hb : (decide (0 < s0.toNat) && (s1 == a0) && decide (s2.toNat ≤ a1.toNat))
            · rfl
            · exact absurd hb hExpHit
          have hExpEq : h3Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 =
              (0x20000008#32, [s0, s1, s2, a0, s4, a0, a1, s7, s8], encodeU64LE a1,
                encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE a1 ++ encodeU64LE 0#64) := by
            unfold h3Expect
            have hEF := hExpHitF
            rw [hEpEq, hLInv.ep_max] at hEF
            simp only [hEpEq, hLInv.ep_max, hTkGe, Nat.le_refl, decide_true, Nat.lt_irrefl,
              decide_false, Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              beq_self_eq_true, hEF]
          simp only [hExpEq]
          rw [hExpHitF] at hExpEv
          have hSkipIn := hExpEv.trans step_if_skip_top
          have hPop := hSkipIn.trans step_pop_empty_top
          rcases exec_out_eff1_2 hs3' (locs := locs2) (lOut := 4) (l0 := 3) (l1 := 4) rfl rfl rfl with
            ⟨fm, hOutHalt, hsF, hOutF, hEffF, hSecF⟩
          have hHalt := hPop.halt hOutHalt
          have hRun := exec_from_init hInit hHalt (by decide)
          have hPostInv : LeaseInv s0 s1 s2 a0 s4 a0 a1 s7 s8 :=
            ⟨ha0Pos, rfl, by rw [hEpEq, hLInv.ep_max]; exact hLInv.auth_le, hLInv.av_bin,
             fun h7 => by rw [hEpEq]; exact hLInv.av_auth h7, ha1Le,
             hLInv.free_clean, hLInv.held_ok, hLInv.notif_bin⟩
          refine ⟨⟨fm, _, .ok (.u64 a1.toNat), [("lease_expired_scan", [.u64 a0.toNat, .u64 a1.toNat])],
            by simpa [m0, stateBytes, inputBytes, hInLen] using hRun,
            hsF.sz, ⟨by decide, by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide,
            hsF.read72, hOutF, hEffF, hsF.decode9,
            decodeWasmScalarOutcome_ok 0x20000008#32 a1 _ (by decide) hOutF,
            by dsimp only [standardPrivateLayout]; rw [show (unpackFrameRet 0x20000008#32).2.2 = 32 by rfl, hEffF]; exact decodeWasmEffects_1_2 _ _ _ _ a0 a1 rfl,
            inv_make _ _ _ _ _ _ _ _ _ hPostInv, ?_,
            by rw [hSecF, hSec3, hSec2, hSec1, hSec0]⟩⟩
          refine ⟨leaseTrans.handlers[3], List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl,
            [("clock_epoch", .u64 a0.toNat), ("clock_tick", .u64 a1.toNat)], rfl, ?_, ?_, rfl, ?_, ?_⟩
          · intro sf' hsf' hNotC
            simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hsf' hNotC
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf' hNotC
            rcases hsf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> simp at hNotC
          · simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ]; unfold evalProp
            simp [hGeMax, hGeEp, hTkGe, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp]
          · simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ]; unfold evalProp
            have hDisj : s0.toNat = 0 ∨ s1.toNat ≠ a0.toNat ∨ a1.toNat < s2.toNat := by
              by_cases h0p : 0 < s0.toNat
              · by_cases h1e : s1 = a0
                · by_cases h2l : s2.toNat ≤ a1.toNat
                  · simp [h0p, h1e, h2l] at hExpHitF
                  · exact Or.inr (Or.inr (by omega))
                · exact Or.inr (Or.inl (fun he => h1e (BitVec.eq_of_toNat_eq he)))
              · exact Or.inl (by omega)
            rcases hDisj with h0z | h1ne | h2gt
            · simp [hEpEq, h0z, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, mkEnv, envBind, envLookup, evalBinOp, evalValEq, u64InRange]
            · have h1ne' : s1.toNat ≠ s3.toNat := by rw [← hEpEq]; exact h1ne
              have h1b : (s1.toNat == s3.toNat) = false := beq_false_of_ne h1ne'
              simp [hEpEq, h1b, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, mkEnv, envBind, envLookup, evalBinOp, evalValEq, u64InRange]
            · have hNotLe : ¬ (s2.toNat ≤ a1.toNat) := by omega
              simp [hEpEq, hNotLe, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, mkEnv, envBind, envLookup, evalBinOp, evalValEq, u64InRange]
          · intro c hc; simp at hc
      · have hLtTk : a1.toNat < s6.toNat := by omega
        have hExpEq : h3Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 =
            (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, s7, s8], [], []) := by
          unfold h3Expect
          have h1 : decide (s3.toNat < a0.toNat) = false := decide_eq_false hEpGt
          have h2 : decide (s6.toNat ≤ a1.toNat) = false := decide_eq_false hTkGe
          simp [h1, h2]
        simp only [hExpEq]
        have hHalt := hEnterElse.halt (halt_g_loc_lt_mem_fail 0x001030#32 (locs := locs2) rfl hLd6 hLtTk)
        have hRun := exec_from_init hInit hHalt (by decide)
        exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
          (by simpa [m0, stateBytes, inputBytes, hInLen] using hRun)
          ⟨by decide, by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
            simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc
            simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
            unfold evalProp at hAcc
            simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp] at hAcc
            omega)
  · have hLtMax : a0.toNat < s5.toNat := by omega
    have hExpEq : h3Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 =
        (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, s7, s8], [], []) := by
      unfold h3Expect; have hb : decide (s5.toNat ≤ a0.toNat) = false := decide_eq_false hGeMax; simp [hb]
    simp only [hExpEq]
    have hHalt := hPreD.halt (halt_g_loc_lt_mem_fail 0x001028#32 rfl hLd5 hLtMax)
    have hRun := exec_from_init hInit hHalt (by decide)
    exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
      (by simpa [m0, stateBytes, inputBytes, hInLen] using hRun)
      ⟨by decide, by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
        simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc
        simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
        unfold evalProp at hAcc
        simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp] at hAcc
        omega)

-- Handler 4: revalidate_epoch(new_epoch, new_tick, proof_flags)
private theorem exec_h4 (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 : Word64)
    (entropyBytes : List UInt8) (initMem : WasmMem)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (hEnt : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len)
    (hInv : (toTransitionContract canonicalBehavior).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8))
    (ha0Pos : 0 < a0.toNat) (ha1Le : a1.toNat ≤ 1000000000) :
    let exp := h4Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2
    WasmStepResult s0 s1 s2 s3 s4 s5 s6 s7 s8 4 (by decide) [a0, a1, a2] entropyBytes initMem
      exp.1 exp.2.1 exp.2.2.1 exp.2.2.2 := by
  have hLInv := inv_extract s0 s1 s2 s3 s4 s5 s6 s7 s8 hInv
  have ha0Ne : a0 ≠ 0#64 := fun h => by subst h; simp at ha0Pos
  have hInLen : (encodeWordsLE [a0, a1, a2]).length = 24 := by rw [encodeWordsLE_length]; rfl
  let stateBytes := encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]
  let inputBytes := encodeWordsLE [a0, a1, a2]
  let m0 := preparePrivateMem standardPrivateLayout initMem stateBytes inputBytes entropyBytes
  have hs0 := prepared_state_slots initMem s0 s1 s2 s3 s4 s5 s6 s7 s8 inputBytes entropyBytes hSz (by rw [hInLen]; decide)
  have ⟨hIn0, hIn1, hIn2⟩ := prepared_input_3 initMem stateBytes entropyBytes a0 a1 a2 hSz
  have hStLen72 : stateBytes.length ≤ standardPrivateLayout.stateRegion.len := by
    have : stateBytes.length = 72 := by rw [encodeWordsLE_length]; rfl
    rw [this]; decide
  have hSec0 := preparePrivateMem_preserves_secret standardPrivateLayout_valid initMem stateBytes inputBytes entropyBytes
    hStLen72 (by rw [hInLen]; decide) hEnt
  rcases exec_enter_h4 m0 a0 a1 a2 hIn0 hIn1 hIn2 with ⟨st0, hInit, hEnter⟩
  let locs : Array Val := #[.i32 5#32, .i32 24#32, .i64 4#64, .i64 a0, .i64 a1, .i64 a2, .i64 0#64]
  let oF : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail.drop 19 }
  have hPreD :=
    (hEnter.trans (step_g_eqz_pass (l := 3) (v := a0) rfl ha0Ne)).trans
      (step_g_loc_gt_const_pass (l := 4) (v := a1) (c := 1000000000#64) rfl ha1Le)
  have hLd7 := loadBytesNat_of_readBytes_u64 m0 0x001038 s7 (by rw [hs0.sz]; decide) hs0.r7
  have hLd3 := loadBytesNat_of_readBytes_u64 m0 0x001018 s3 (by rw [hs0.sz]; decide) hs0.r3
  have hLd4 := loadBytesNat_of_readBytes_u64 m0 0x001020 s4 (by rw [hs0.sz]; decide) hs0.r4
  have hLd5 := loadBytesNat_of_readBytes_u64 m0 0x001028 s5 (by rw [hs0.sz]; decide) hs0.r5
  have hLd6 := loadBytesNat_of_readBytes_u64 m0 0x001030 s6 (by rw [hs0.sz]; decide) hs0.r6
  by_cases hAv0 : s7 = 0#64
  · subst hAv0
    have hG1 := hPreD.trans (step_g_mem_ne_const_pass 0x001038#32 hLd7)
    by_cases hEp : s3 = a0
    · have hMaxEq : s5 = a0 := hLInv.ep_max.symm.trans hEp
      have hG2 := hG1.trans (step_g_mem_ne_loc_pass 0x001018#32 (v := s3) hLd3 (by rw [hEp]; rfl))
      by_cases hMono : s4.toNat < a0.toNat
      · have hG3 := hG2.trans (step_g_loc_le_mem_pass 0x001020#32 rfl hLd4 hMono)
        have hG4 := hG3.trans (step_g_mem_ne_loc_pass 0x001028#32 (v := s5) hLd5 (by rw [hMaxEq]; rfl))
        by_cases hTkGe : s6.toNat ≤ a1.toNat
        · have hG5 := hG4.trans (step_g_loc_lt_mem_pass 0x001030#32 rfl hLd6 hTkGe)
          by_cases hFlags : a2 = 7#64
          · have hExpEq : h4Expect s0 s1 s2 s3 s4 s5 s6 0#64 s8 a0 a1 a2 =
                (0x20000008#32, [0#64, 0#64, 0#64, s3, a0, s5, a1, 1#64, 0#64], encodeU64LE a0,
                  encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE a1 ++ encodeU64LE 0#64) := by
              unfold h4Expect; simp [hEp, hMono, hMaxEq, hTkGe, hFlags]
            simp only [hExpEq]
            have hG6 := hG5.trans (step_g_loc_ne_const_pass (locs := locs) (l := 5) (v := 7#64) (by rw [← hFlags]; rfl))
            rcases hs0.set_slot 0 0#64 (by decide) with ⟨m1, hSt0, _, hSec1, hs1⟩
            rcases hs1.set_slot 1 0#64 (by decide) with ⟨m2, hSt1, _, hSec2, hs2⟩
            rcases hs2.set_slot 2 0#64 (by decide) with ⟨m3, hSt2, _, hSec3, hs3⟩
            rcases hs3.set_slot 4 a0 (by decide) with ⟨m4, hSt4, _, hSec4, hs4⟩
            rcases hs4.set_slot 6 a1 (by decide) with ⟨m5, hSt6, _, hSec5, hs5⟩
            rcases hs5.set_slot 7 1#64 (by decide) with ⟨m6, hSt7, _, hSec6, hs6⟩
            rcases hs6.set_slot 8 0#64 (by decide) with ⟨m7, hSt8, _, hSec7, hs7⟩
            have hs7' : StateSlots m7 0#64 0#64 0#64 s3 a0 s5 a1 1#64 0#64 := by simpa using hs7
            have hU0 := hG6.trans (step_st64Const_top 0x001000#32 hSt0)
            have hU1 := hU0.trans (step_st64Const_top 0x001008#32 hSt1)
            have hU2 := hU1.trans (step_st64Const_top 0x001010#32 hSt2)
            have hU3 := hU2.trans (step_st64Local_top 0x001020#32 (locs := locs) (l := 3) (v := a0) rfl hSt4)
            have hU4 := hU3.trans (step_st64Local_top 0x001030#32 (locs := locs) (l := 4) (v := a1) rfl hSt6)
            have hU5 := hU4.trans (step_st64Const_top 0x001038#32 hSt7)
            have hU6 := hU5.trans (step_st64Const_top 0x001040#32 hSt8)
            rcases exec_out_eff1_2 hs7' (locs := locs) (lOut := 3) (l0 := 3) (l1 := 4) rfl rfl rfl with
              ⟨fm, hOutHalt, hsF, hOutF, hEffF, hSecF⟩
            have hHalt := hU6.halt hOutHalt
            have hRun := exec_from_init hInit hHalt (by decide)
            have hPostInv : LeaseInv 0#64 0#64 0#64 s3 a0 s5 a1 1#64 0#64 :=
              ⟨hLInv.ep_pos, hLInv.ep_max, by rw [hMaxEq]; exact Nat.le_refl _, Or.inr rfl, fun _ => hEp.symm, ha1Le,
               fun _ => ⟨rfl, rfl⟩, fun hz => by simp at hz, Or.inl rfl⟩
            refine ⟨⟨fm, _, .ok (.u64 a0.toNat), [("epoch_revalidated", [.u64 a0.toNat, .u64 a1.toNat])],
              by simpa [m0, stateBytes, inputBytes, hInLen] using hRun,
              hsF.sz, ⟨by decide, by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide,
              hsF.read72, hOutF, hEffF, hsF.decode9,
              decodeWasmScalarOutcome_ok 0x20000008#32 a0 _ (by decide) hOutF,
              by dsimp only [standardPrivateLayout]; rw [show (unpackFrameRet 0x20000008#32).2.2 = 32 by rfl, hEffF]; exact decodeWasmEffects_1_2 _ _ _ _ a0 a1 rfl,
              inv_make _ _ _ _ _ _ _ _ _ hPostInv, ?_,
              by rw [hSecF, hSec7, hSec6, hSec5, hSec4, hSec3, hSec2, hSec1, hSec0]⟩⟩
            refine ⟨leaseTrans.handlers[4], List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), rfl,
              [("new_epoch", .u64 a0.toNat), ("new_tick", .u64 a1.toNat), ("proof_flags", .u64 a2.toNat)], rfl, ?_, ?_, rfl, ?_, ?_⟩
            · intro sf' hsf' hNotC
              simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hsf' hNotC
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf' hNotC
              rcases hsf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> simp at hNotC
            · simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ]; unfold evalProp
              simp [hEp, hMono, hMaxEq, hTkGe, hFlags, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
            · simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ]; unfold evalProp
              simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, mkEnv, envBind, envLookup, evalBinOp, evalValEq, u64InRange]
            · intro c hc; simp at hc
          · have hExpEq : h4Expect s0 s1 s2 s3 s4 s5 s6 0#64 s8 a0 a1 a2 =
                (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, 0#64, s8], [], []) := by
              unfold h4Expect; have hb : (a2 == 7#64) = false := beq_false_of_ne hFlags; simp [hb]
            simp only [hExpEq]
            have hHalt := hG5.halt (halt_g_loc_ne_const_fail (locs := locs) (l := 5) (v := a2) (c := 7#64) rfl hFlags)
            have hRun := exec_from_init hInit hHalt (by decide)
            have hNeNat : a2.toNat ≠ 7 := fun he => hFlags (BitVec.eq_of_toNat_eq (by simpa using he))
            exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
              (by simpa [m0, stateBytes, inputBytes, hInLen] using hRun)
              ⟨by decide, by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
                simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc
                simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
                unfold evalProp at hAcc
                simp [hNeNat, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
        · have hLtTk : a1.toNat < s6.toNat := by omega
          have hExpEq : h4Expect s0 s1 s2 s3 s4 s5 s6 0#64 s8 a0 a1 a2 =
              (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, 0#64, s8], [], []) := by
            unfold h4Expect; have hb : decide (s6.toNat ≤ a1.toNat) = false := decide_eq_false hTkGe; simp [hb]
          simp only [hExpEq]
          have hHalt := hG4.halt (halt_g_loc_lt_mem_fail 0x001030#32 rfl hLd6 hLtTk)
          have hRun := exec_from_init hInit hHalt (by decide)
          exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
            (by simpa [m0, stateBytes, inputBytes, hInLen] using hRun)
            ⟨by decide, by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
              simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc
              simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
              unfold evalProp at hAcc
              simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc
              omega)
      · have hLe : a0.toNat ≤ s4.toNat := by omega
        have hExpEq : h4Expect s0 s1 s2 s3 s4 s5 s6 0#64 s8 a0 a1 a2 =
            (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, 0#64, s8], [], []) := by
          unfold h4Expect; have hb : decide (s4.toNat < a0.toNat) = false := decide_eq_false hMono; simp [hb]
        simp only [hExpEq]
        have hHalt := hG2.halt (halt_g_loc_le_mem_fail 0x001020#32 rfl hLd4 hLe)
        have hRun := exec_from_init hInit hHalt (by decide)
        exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
          (by simpa [m0, stateBytes, inputBytes, hInLen] using hRun)
          ⟨by decide, by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
            simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc
            simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
            unfold evalProp at hAcc
            simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc
            omega)
    · have hExpEq : h4Expect s0 s1 s2 s3 s4 s5 s6 0#64 s8 a0 a1 a2 =
          (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, 0#64, s8], [], []) := by
        unfold h4Expect; have hb : (a0 == s3) = false := beq_false_of_ne (Ne.symm hEp); simp [hb]
      simp only [hExpEq]
      have hHalt := hG1.halt (halt_g_mem_ne_loc_fail 0x001018#32 hLd3 rfl hEp)
      have hRun := exec_from_init hInit hHalt (by decide)
      have hNeNat : a0.toNat ≠ s3.toNat := fun he => hEp (BitVec.eq_of_toNat_eq he.symm)
      exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
        (by simpa [m0, stateBytes, inputBytes, hInLen] using hRun)
        ⟨by decide, by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
          simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc
          simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
          unfold evalProp at hAcc
          simp [hNeNat, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
  · have hExpEq : h4Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 =
        (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, s7, s8], [], []) := by
      unfold h4Expect; have hb : (s7 == 0#64) = false := beq_false_of_ne hAv0; simp [hb]
    simp only [hExpEq]
    have hHalt := hPreD.halt (halt_g_mem_ne_const_fail 0x001038#32 hLd7 hAv0)
    have hRun := exec_from_init hInit hHalt (by decide)
    have hNeNat : s7.toNat ≠ 0 := fun he => hAv0 (BitVec.eq_of_toNat_eq (by simpa using he))
    exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
      (by simpa [m0, stateBytes, inputBytes, hInLen] using hRun)
      ⟨by decide, by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
        simp only [leaseTrans, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc
        simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
        unfold evalProp at hAcc
        simp [hNeNat, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)

/-! ### 8. Unified Dispatcher, Noninterference & Top-Level Constitutional Theorems -/

private theorem dom_extract_h0 {s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 : Word64}
    (hDom : (toTransitionContract canonicalBehavior).dom (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
      ("acquire", [wordToCanonVal a0, wordToCanonVal a1, wordToCanonVal a2])) :
    0 < a0.toNat ∧ 0 < a1.toNat ∧ a1.toNat ≤ 1000000 ∧ 0 < a2.toNat := by
  rcases hDom with ⟨h', hh', hnm, pEnv, hpEnv, hEv⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'
  rcases hh' with rfl | rfl | rfl | rfl | rfl <;> (try simp at hnm)
  simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
  unfold evalProp at hEv
  simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, u64InRange] at hEv
  exact hEv

private theorem dom_extract_h1 {s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 : Word64}
    (hDom : (toTransitionContract canonicalBehavior).dom (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
      ("authorize", [wordToCanonVal a0, wordToCanonVal a1, wordToCanonVal a2])) :
    0 < a0.toNat ∧ 0 < a1.toNat ∧ a2.toNat ≤ 1000000000 := by
  rcases hDom with ⟨h', hh', hnm, pEnv, hpEnv, hEv⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'
  rcases hh' with rfl | rfl | rfl | rfl | rfl <;> (try simp at hnm)
  simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
  unfold evalProp at hEv
  simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, u64InRange] at hEv
  exact hEv

private theorem dom_extract_h2 {s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 : Word64}
    (hDom : (toTransitionContract canonicalBehavior).dom (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
      ("release", [wordToCanonVal a0, wordToCanonVal a1])) :
    0 < a0.toNat ∧ 0 < a1.toNat := by
  rcases hDom with ⟨h', hh', hnm, pEnv, hpEnv, hEv⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'
  rcases hh' with rfl | rfl | rfl | rfl | rfl <;> (try simp at hnm)
  simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
  unfold evalProp at hEv
  simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, u64InRange] at hEv
  exact hEv

private theorem dom_extract_h3 {s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 : Word64}
    (hDom : (toTransitionContract canonicalBehavior).dom (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
      ("tick_clock", [wordToCanonVal a0, wordToCanonVal a1])) :
    0 < a0.toNat ∧ a1.toNat ≤ 1000000000 := by
  rcases hDom with ⟨h', hh', hnm, pEnv, hpEnv, hEv⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'
  rcases hh' with rfl | rfl | rfl | rfl | rfl <;> (try simp at hnm)
  simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
  unfold evalProp at hEv
  simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, u64InRange] at hEv
  exact hEv

private theorem dom_extract_h4 {s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 : Word64}
    (hDom : (toTransitionContract canonicalBehavior).dom (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
      ("revalidate_epoch", [wordToCanonVal a0, wordToCanonVal a1, wordToCanonVal a2])) :
    0 < a0.toNat ∧ a1.toNat ≤ 1000000000 := by
  rcases hDom with ⟨h', hh', hnm, pEnv, hpEnv, hEv⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'
  rcases hh' with rfl | rfl | rfl | rfl | rfl <;> (try simp at hnm)
  simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
  unfold evalProp at hEv
  simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, u64InRange] at hEv
  exact hEv

private theorem step_wasm_both (stWords : List Word64) (hIdx : Nat) (hh : hIdx < leaseTrans.handlers.length)
    (argWords : List Word64) (entropyBytes : List UInt8) (initMem : WasmMem)
    (hStLen : stWords.length = leaseTrans.states.length)
    (hArgLen : argWords.length = (leaseTrans.handlers[hIdx]'hh).params.length)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (hEnt : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len)
    (hInv : (toTransitionContract canonicalBehavior).inv (wordsToStateEnv leaseTrans.states stWords))
    (hDom : (toTransitionContract canonicalBehavior).dom (wordsToStateEnv leaseTrans.states stWords)
      ((leaseTrans.handlers[hIdx]'hh).name, argWords.map wordToCanonVal)) :
    ∃ retVal postWords outBytes effBytes,
      (∀ s0 s1 s2 s3 s4 s5 s6 s7 s8, stWords = [s0, s1, s2, s3, s4, s5, s6, s7, s8] →
        WasmStepResult s0 s1 s2 s3 s4 s5 s6 s7 s8 hIdx hh argWords entropyBytes initMem retVal postWords outBytes effBytes) ∧
      (∀ (initMem2 : WasmMem), initMem2.bytes.size = standardPrivateLayout.memBytes →
        ∀ s0 s1 s2 s3 s4 s5 s6 s7 s8, stWords = [s0, s1, s2, s3, s4, s5, s6, s7, s8] →
          WasmStepResult s0 s1 s2 s3 s4 s5 s6 s7 s8 hIdx hh argWords entropyBytes initMem2 retVal postWords outBytes effBytes) := by
  rcases stWords with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, _ | ⟨s8, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp [leaseTrans, canonicalBehavior] at hStLen)
  have hEnvEq : wordsToStateEnv leaseTrans.states [s0, s1, s2, s3, s4, s5, s6, s7, s8] =
      mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8 := rfl
  rw [hEnvEq] at hInv hDom
  have hLen5 : leaseTrans.handlers.length = 5 := rfl
  have hIdxCases : hIdx = 0 ∨ hIdx = 1 ∨ hIdx = 2 ∨ hIdx = 3 ∨ hIdx = 4 := by omega
  rcases hIdxCases with rfl | rfl | rfl | rfl | rfl
  · rcases argWords with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨_, _⟩⟩⟩⟩ <;> try (simp [leaseTrans, canonicalBehavior] at hArgLen)
    have ⟨ha0, ha1, ha1le, ha2⟩ := dom_extract_h0 hDom
    let exp := h0Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2
    refine ⟨exp.1, exp.2.1, exp.2.2.1, exp.2.2.2, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ heq; injection heq with h0t h1t; injection h1t with h1t h2t; injection h2t with h2t h3t
      injection h3t with h3t h4t; injection h4t with h4t h5t; injection h5t with h5t h6t; injection h6t with h6t h7t; injection h7t with h7t h8t; injection h8t with h8t _
      subst h0t; subst h1t; subst h2t; subst h3t; subst h4t; subst h5t; subst h6t; subst h7t; subst h8t
      exact exec_h0 s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 entropyBytes initMem hSz hEnt hInv ha0 ha1 ha1le ha2
    · intro m2 hm2 _ _ _ _ _ _ _ _ _ heq; injection heq with h0t h1t; injection h1t with h1t h2t; injection h2t with h2t h3t
      injection h3t with h3t h4t; injection h4t with h4t h5t; injection h5t with h5t h6t; injection h6t with h6t h7t; injection h7t with h7t h8t; injection h8t with h8t _
      subst h0t; subst h1t; subst h2t; subst h3t; subst h4t; subst h5t; subst h6t; subst h7t; subst h8t
      exact exec_h0 s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 entropyBytes m2 hm2 hEnt hInv ha0 ha1 ha1le ha2
  · rcases argWords with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨_, _⟩⟩⟩⟩ <;> try (simp [leaseTrans, canonicalBehavior] at hArgLen)
    have ⟨ha0, ha1, ha2le⟩ := dom_extract_h1 hDom
    let exp := h1Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2
    refine ⟨exp.1, exp.2.1, exp.2.2.1, exp.2.2.2, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ heq; injection heq with h0t h1t; injection h1t with h1t h2t; injection h2t with h2t h3t
      injection h3t with h3t h4t; injection h4t with h4t h5t; injection h5t with h5t h6t; injection h6t with h6t h7t; injection h7t with h7t h8t; injection h8t with h8t _
      subst h0t; subst h1t; subst h2t; subst h3t; subst h4t; subst h5t; subst h6t; subst h7t; subst h8t
      exact exec_h1 s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 entropyBytes initMem hSz hEnt hInv ha0 ha1 ha2le
    · intro m2 hm2 _ _ _ _ _ _ _ _ _ heq; injection heq with h0t h1t; injection h1t with h1t h2t; injection h2t with h2t h3t
      injection h3t with h3t h4t; injection h4t with h4t h5t; injection h5t with h5t h6t; injection h6t with h6t h7t; injection h7t with h7t h8t; injection h8t with h8t _
      subst h0t; subst h1t; subst h2t; subst h3t; subst h4t; subst h5t; subst h6t; subst h7t; subst h8t
      exact exec_h1 s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 entropyBytes m2 hm2 hEnt hInv ha0 ha1 ha2le
  · rcases argWords with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> try (simp [leaseTrans, canonicalBehavior] at hArgLen)
    have ⟨ha0, ha1⟩ := dom_extract_h2 hDom
    let exp := h2Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1
    refine ⟨exp.1, exp.2.1, exp.2.2.1, exp.2.2.2, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ heq; injection heq with h0t h1t; injection h1t with h1t h2t; injection h2t with h2t h3t
      injection h3t with h3t h4t; injection h4t with h4t h5t; injection h5t with h5t h6t; injection h6t with h6t h7t; injection h7t with h7t h8t; injection h8t with h8t _
      subst h0t; subst h1t; subst h2t; subst h3t; subst h4t; subst h5t; subst h6t; subst h7t; subst h8t
      exact exec_h2 s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 entropyBytes initMem hSz hEnt hInv ha0 ha1
    · intro m2 hm2 _ _ _ _ _ _ _ _ _ heq; injection heq with h0t h1t; injection h1t with h1t h2t; injection h2t with h2t h3t
      injection h3t with h3t h4t; injection h4t with h4t h5t; injection h5t with h5t h6t; injection h6t with h6t h7t; injection h7t with h7t h8t; injection h8t with h8t _
      subst h0t; subst h1t; subst h2t; subst h3t; subst h4t; subst h5t; subst h6t; subst h7t; subst h8t
      exact exec_h2 s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 entropyBytes m2 hm2 hEnt hInv ha0 ha1
  · rcases argWords with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> try (simp [leaseTrans, canonicalBehavior] at hArgLen)
    have ⟨ha0, ha1le⟩ := dom_extract_h3 hDom
    let exp := h3Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1
    refine ⟨exp.1, exp.2.1, exp.2.2.1, exp.2.2.2, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ heq; injection heq with h0t h1t; injection h1t with h1t h2t; injection h2t with h2t h3t
      injection h3t with h3t h4t; injection h4t with h4t h5t; injection h5t with h5t h6t; injection h6t with h6t h7t; injection h7t with h7t h8t; injection h8t with h8t _
      subst h0t; subst h1t; subst h2t; subst h3t; subst h4t; subst h5t; subst h6t; subst h7t; subst h8t
      exact exec_h3 s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 entropyBytes initMem hSz hEnt hInv ha0 ha1le
    · intro m2 hm2 _ _ _ _ _ _ _ _ _ heq; injection heq with h0t h1t; injection h1t with h1t h2t; injection h2t with h2t h3t
      injection h3t with h3t h4t; injection h4t with h4t h5t; injection h5t with h5t h6t; injection h6t with h6t h7t; injection h7t with h7t h8t; injection h8t with h8t _
      subst h0t; subst h1t; subst h2t; subst h3t; subst h4t; subst h5t; subst h6t; subst h7t; subst h8t
      exact exec_h3 s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 entropyBytes m2 hm2 hEnt hInv ha0 ha1le
  · rcases argWords with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨_, _⟩⟩⟩⟩ <;> try (simp [leaseTrans, canonicalBehavior] at hArgLen)
    have ⟨ha0, ha1le⟩ := dom_extract_h4 hDom
    let exp := h4Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2
    refine ⟨exp.1, exp.2.1, exp.2.2.1, exp.2.2.2, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ heq; injection heq with h0t h1t; injection h1t with h1t h2t; injection h2t with h2t h3t
      injection h3t with h3t h4t; injection h4t with h4t h5t; injection h5t with h5t h6t; injection h6t with h6t h7t; injection h7t with h7t h8t; injection h8t with h8t _
      subst h0t; subst h1t; subst h2t; subst h3t; subst h4t; subst h5t; subst h6t; subst h7t; subst h8t
      exact exec_h4 s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 entropyBytes initMem hSz hEnt hInv ha0 ha1le
    · intro m2 hm2 _ _ _ _ _ _ _ _ _ heq; injection heq with h0t h1t; injection h1t with h1t h2t; injection h2t with h2t h3t
      injection h3t with h3t h4t; injection h4t with h4t h5t; injection h5t with h5t h6t; injection h6t with h6t h7t; injection h7t with h7t h8t; injection h8t with h8t _
      subst h0t; subst h1t; subst h2t; subst h3t; subst h4t; subst h5t; subst h6t; subst h7t; subst h8t
      exact exec_h4 s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 entropyBytes m2 hm2 hEnt hInv ha0 ha1le

end LeaseTimerWasmProof

open LeaseTimerWasmProof in
theorem candidate_total_correct :
  WrelaTargets.Isa.WasmTarget.TotalCorrectWasmCanon canonicalBehavior canonicalDeploy candidateContract candidateBytes candidateCostBound 9 9 (some [0xc6, 0x0b, 0xc2, 0x54, 0x66, 0xb8, 0xca, 0x9e, 0xa6, 0xe0, 0x40, 0x6a, 0x93, 0xe4, 0x35, 0x97, 0x92, 0x5f, 0x7f, 0x46, 0x93, 0x41, 0x95, 0x36, 0x50, 0xe4, 0x16, 0x5a, 0xa8, 0x81, 0xb0, 0x13]) := by
  refine ⟨leaseSha256, rfl, rfl, rfl, { mod := leaseWasmMod }, lease_validate_private_ok,
          rfl, rfl, ⟨by decide, by decide, by decide, by decide⟩, by decide, ?_,
          by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro kv hkv
    simp only [canonicalDeploy, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    trivial
  · intro sf hsf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf
    rcases hsf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_, rfl, ?_⟩
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> rfl
      · intro ec hec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hec; subst hec; decide
    · refine ⟨by decide, ?_, rfl, ?_⟩
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> rfl
      · intro ec hec; simp at hec
    · refine ⟨by decide, ?_, rfl, ?_⟩
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> rfl
      · intro ec hec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hec; subst hec; decide
    · refine ⟨by decide, ?_, rfl, ?_⟩
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> rfl
      · intro ec hec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hec; subst hec; decide
    · refine ⟨by decide, ?_, rfl, ?_⟩
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> rfl
      · intro ec hec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hec; subst hec; decide
  · intro stWords hIdx hh argWords entropyBytes initMem
    dsimp only
    intro hStLen hArgLen _ hSz hEnt hInv hDom
    rcases step_wasm_both stWords hIdx hh argWords entropyBytes initMem hStLen hArgLen hSz hEnt hInv hDom with
      ⟨retVal, postWords, outBytes, effBytes, hRes1, _⟩
    rcases stWords with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, _ | ⟨s8, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hStLen)
    rcases (hRes1 s0 s1 s2 s3 s4 s5 s6 s7 s8 rfl).exec with
      ⟨fm, c, out, effs, hExec, hFmSz, hCLe, hCBnd, hOutLen, hEffLen, hMaxEff, hCanonEff,
       _, _, _, hDecPost, hDecOut, hDecEff, hPostInv, hStep, hSec⟩
    have hStBytesLen : (encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]).length = 72 := by rw [encodeWordsLE_length]; rfl
    refine ⟨retVal, fm, c, out, postWords, effs, hExec, hFmSz, hCLe, hCBnd, hOutLen, hEffLen, hMaxEff, hCanonEff,
      by rw [hStBytesLen]; exact hDecPost, hDecOut, hDecEff, hPostInv, hStep, hSec⟩
  · intro stWords hIdx hh argWords entropyBytes mem1 mem2
    dsimp only
    intro hStLen hArgLen _ hSz1 _ hSz2 _ hEnt hInv hDom
    intro ret1 fm1 c1 ret2 fm2 c2 hrun1 hrun2
    rcases step_wasm_both stWords hIdx hh argWords entropyBytes mem1 hStLen hArgLen hSz1 hEnt hInv hDom with
      ⟨retVal, postWords, outBytes, effBytes, hRes1, hRes2⟩
    rcases stWords with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, _ | ⟨s8, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hStLen)
    rcases (hRes1 s0 s1 s2 s3 s4 s5 s6 s7 s8 rfl).exec with
      ⟨fm1', c1', _, _, hExec1, _, _, _, _, _, _, _, hSt1, hOut1, hEff1, _, _, _, _, _, _⟩
    rcases (hRes2 mem2 hSz2 s0 s1 s2 s3 s4 s5 s6 s7 s8 rfl).exec with
      ⟨fm2', c2', _, _, hExec2, _, _, _, _, _, _, _, hSt2, hOut2, hEff2, _, _, _, _, _, _⟩
    dsimp only [candidateContract] at hrun1 hrun2
    rw [hExec1] at hrun1
    rw [hExec2] at hrun2
    injection hrun1 with hr1 hf1 _
    injection hrun2 with hr2 hf2 _
    injection hr1 with hr1'
    injection hr2 with hr2'
    injection hr1' with hret1
    injection hr2' with hret2
    subst hret1; subst hret2; subst hf1; subst hf2
    refine ⟨rfl, ?_⟩
    have hStBytesLen : (encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]).length = 72 := by rw [encodeWordsLE_length]; rfl
    unfold extractPublicReplyMem
    dsimp only [candidateContract]
    rw [hStBytesLen, hSt1, hSt2, hOut1, hOut2, hEff1, hEff2]

theorem candidate_budget_ok :
  WrelaTargets.Isa.WasmTarget.WithinBudgetWasmCanon canonicalBehavior canonicalDeploy candidateContract candidateCostBound 9 9 := by
  refine ⟨rfl, rfl, rfl, rfl, standardPrivateLayout_valid, by decide,
          ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro n hn1 hn2
    have hn : n = 9 := by omega
    subst hn
    exact ⟨⟨by decide, by decide, by decide, by decide⟩, by decide⟩
  · intro kv hkv
    simp only [canonicalDeploy, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    trivial

open LeaseTimerWasmProof in
theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior := by
  let s0 := mkEnv 0#64 0#64 0#64 1#64 1#64 1#64 0#64 1#64 0#64
  let s1 := mkEnv 42#64 1#64 10#64 1#64 1#64 1#64 0#64 1#64 0#64
  have hInit0 : (toTransitionContract canonicalBehavior).init s0 := by
    refine ⟨rfl, ?_⟩
    intro sf hsf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf
    rcases hsf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨.u64 0, rfl, rfl⟩ | exact ⟨.u64 1, rfl, rfl⟩
  have hReach0 : Reachable (toTransitionContract canonicalBehavior) s0 :=
    ⟨s0, hInit0, ReachableFrom.refl s0⟩
  refine ⟨⟨s0, hInit0⟩, ⟨s0, ("acquire", [.u64 42, .u64 10, .u64 1]), s1, .u64 1,
      [("acquired", [.u64 42, .u64 1, .u64 10])],
      hReach0, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨_, List.Mem.head _, rfl, [("holder_id", .u64 42), ("ttl", .u64 10), ("clock_epoch", .u64 1)], rfl, rfl⟩
  · refine ⟨_, List.Mem.head _, rfl, [("holder_id", .u64 42), ("ttl", .u64 10), ("clock_epoch", .u64 1)], rfl, rfl⟩
  · refine ⟨_, List.Mem.head _, rfl, [("holder_id", .u64 42), ("ttl", .u64 10), ("clock_epoch", .u64 1)], rfl, ?_, rfl, rfl, rfl, ?_⟩
    · intro sf hsf hNotC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf hNotC
      rcases hsf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> simp at hNotC
    · intro c hc; simp at hc
  · intro _
    refine ⟨s0, ("authorize", [.u64 42, .u64 1, .u64 0]), s0, .u64 1, [], hReach0, ?_, ?_, ?_⟩
    · refine ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, [("holder_id", .u64 42), ("req_epoch", .u64 1), ("clock_tick", .u64 0)], rfl, rfl⟩
    · rintro ⟨h', hh', hnm, pEnv, hpEnv, hacc⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'
      rcases hh' with rfl | rfl | rfl | rfl | rfl <;> (try simp at hnm)
      simp [bindParams] at hpEnv; subst hpEnv
      unfold evalProp at hacc
      simp [s0, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hacc
    · refine ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, [("holder_id", .u64 42), ("req_epoch", .u64 1), ("clock_tick", .u64 0)], rfl, fun _ _ _ => rfl, ?_, rfl, rfl⟩
      intro hacc
      unfold evalProp at hacc
      simp [s0, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hacc
