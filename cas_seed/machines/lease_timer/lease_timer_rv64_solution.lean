/-
  Zero-sorry 6-kernel RV64IM `Solution.lean` for `specs/machines/lease_timer.wrela`.
  Proves `TotalCorrectRv64`, `WithinBudgetRv64`, and `NonVacuous` over the exact
  145-word RV64IM lease service binary (`lease_timer_rv64.bin`).

  Soundness discipline:
    - ZERO `sorry`, ZERO custom `axiom` (strictly `{propext, Quot.sound, Classical.choice}`),
      ZERO `native_decide`, ZERO `bv_decide`, ZERO `unsafe`, ZERO `partial`, ZERO `Float`.
-/
import WrelaCore.Core.Canonical

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.transition { name := "lease_timer", states := [{ durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "holder", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "lease_epoch", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "lease_expiry", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "last_epoch", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "last_authorized_epoch", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "max_observed_epoch", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "last_tick", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "authority_valid", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "expiry_notified", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }], handlers := [{ name := "acquire", params := [{ name := "holder_id", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "ttl", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "clock_epoch", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "holder_id") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "ttl") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "ttl") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))))), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "authority_valid") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "last_authorized_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "max_observed_epoch"))))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.or (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.or (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "holder") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "last_tick") (WrelaCore.Core.Canonical.CanonExpr.var "lease_expiry"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ne (WrelaCore.Core.Canonical.CanonExpr.var "lease_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch")))), changes := ["holder", "lease_epoch", "lease_expiry", "expiry_notified"], emits := [{ name := "acquired", args := [(WrelaCore.Core.Canonical.CanonExpr.var "holder_id"), (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch"), (WrelaCore.Core.Canonical.CanonExpr.var "ttl")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "holder") (WrelaCore.Core.Canonical.CanonExpr.var "holder_id")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "lease_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "lease_expiry") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.old "last_tick") (WrelaCore.Core.Canonical.CanonExpr.var "ttl"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "expiry_notified") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))))) }, { name := "authorize", params := [{ name := "holder_id", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "req_epoch", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "clock_tick", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "holder_id") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "req_epoch") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "clock_tick") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000)))), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "authority_valid") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "req_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "last_authorized_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "max_observed_epoch"))))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "clock_tick") (WrelaCore.Core.Canonical.CanonExpr.var "last_tick")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "holder") (WrelaCore.Core.Canonical.CanonExpr.var "holder_id")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "lease_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "req_epoch"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "clock_tick") (WrelaCore.Core.Canonical.CanonExpr.var "lease_expiry"))))), changes := ["last_tick"], emits := [], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "req_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "last_tick") (WrelaCore.Core.Canonical.CanonExpr.var "clock_tick"))) }, { name := "release", params := [{ name := "holder_id", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "req_epoch", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "holder_id") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "req_epoch") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "authority_valid") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "holder") (WrelaCore.Core.Canonical.CanonExpr.var "holder_id")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "last_authorized_epoch")))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "lease_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "req_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "req_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch")))), changes := ["holder", "lease_epoch", "lease_expiry", "expiry_notified"], emits := [{ name := "released", args := [(WrelaCore.Core.Canonical.CanonExpr.var "holder_id"), (WrelaCore.Core.Canonical.CanonExpr.var "req_epoch")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "req_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "holder") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "lease_epoch") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "lease_expiry") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "expiry_notified") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))))) }, { name := "tick_clock", params := [{ name := "clock_epoch", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "clock_tick", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "clock_tick") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000))), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "max_observed_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.or (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "clock_tick") (WrelaCore.Core.Canonical.CanonExpr.var "last_tick")))), changes := ["last_epoch", "max_observed_epoch", "last_tick", "authority_valid", "expiry_notified"], emits := [{ name := "lease_expired_scan", args := [(WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch"), (WrelaCore.Core.Canonical.CanonExpr.var "clock_tick")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "clock_tick")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "last_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "max_observed_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "last_tick") (WrelaCore.Core.Canonical.CanonExpr.var "clock_tick")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "authority_valid") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch") (WrelaCore.Core.Canonical.CanonExpr.old "last_epoch")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.old "authority_valid"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "expiry_notified") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch") (WrelaCore.Core.Canonical.CanonExpr.old "last_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.old "holder") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.old "lease_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "clock_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "clock_tick") (WrelaCore.Core.Canonical.CanonExpr.old "lease_expiry"))))) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1) (WrelaCore.Core.Canonical.CanonExpr.old "expiry_notified")))))))) }, { name := "revalidate_epoch", params := [{ name := "new_epoch", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "new_tick", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "proof_flags", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "new_epoch") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "new_tick") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000))), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "authority_valid") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "new_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "new_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "last_authorized_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "new_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "max_observed_epoch"))))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "new_tick") (WrelaCore.Core.Canonical.CanonExpr.var "last_tick"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "proof_flags") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 7))), changes := ["holder", "lease_epoch", "lease_expiry", "last_authorized_epoch", "last_tick", "authority_valid", "expiry_notified"], emits := [{ name := "epoch_revalidated", args := [(WrelaCore.Core.Canonical.CanonExpr.var "new_epoch"), (WrelaCore.Core.Canonical.CanonExpr.var "new_tick")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "new_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "authority_valid") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "last_authorized_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "new_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "last_tick") (WrelaCore.Core.Canonical.CanonExpr.var "new_tick")))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "holder") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "lease_epoch") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "lease_expiry") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "expiry_notified") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))))) }], invariants := [(WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "max_observed_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "last_authorized_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "max_observed_epoch")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.or (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "authority_valid") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "authority_valid") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.imp (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "authority_valid") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "last_authorized_epoch") (WrelaCore.Core.Canonical.CanonExpr.var "last_epoch"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "last_tick") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000))))))), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.imp (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "holder") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "lease_epoch") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "lease_expiry") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.imp (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "holder") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "lease_epoch") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "lease_expiry") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1001000000)))), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.or (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "expiry_notified") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "expiry_notified") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)))], conserves := [], releases := [] }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 8, linDen := 1, logMul := 0, quadMul := 0, constVal := 512 }, maxEffects := 1, maxMemBytes := 16384, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [("audit_tier", "canonical")] }

def candidateWords : List (BitVec 32) :=
  [0x00053903#32, 0x01283023#32, 0x00853983#32, 0x01383423#32, 0x01053a03#32, 0x01483823#32, 0x01853a83#32, 0x01583c23#32, 0x02053b03#32, 0x03683023#32, 0x02853b83#32, 0x03783423#32, 0x03053c03#32, 0x03883823#32, 0x03853c83#32, 0x03983c23#32, 0x04053d03#32, 0x05a83023#32, 0x00100e13#32, 0x00700e93#32, 0x000f4f37#32, 0x240f0f13#32, 0x3b9adfb7#32, 0xa00f8f93#32, 0x02060863#32, 0x09c60863#32, 0x00200293#32, 0x0c560463#32, 0x00300293#32, 0x10560663#32, 0x00400293#32, 0x16560663#32, 0x00100513#32, 0x00000593#32, 0x00000613#32, 0x00008067#32, 0xfe0688e3#32, 0xfe0706e3#32, 0xfeef64e3#32, 0xfe0782e3#32, 0xffcc90e3#32, 0xfd579ee3#32, 0xfd6a9ce3#32, 0xfd7a9ae3#32, 0x00090863#32, 0x014c7663#32, 0x00f99463#32, 0xfc0002e3#32, 0x00ec02b3#32, 0x00d83023#32, 0x00f83423#32, 0x00583823#32, 0x04083023#32, 0x0008b023#32, 0x00d8b423#32, 0x00f8b823#32, 0x00e8bc23#32, 0x00000513#32, 0x00078593#32, 0x00100613#32, 0x00008067#32, 0xf80686e3#32, 0xf80704e3#32, 0xf8ffe2e3#32, 0xf9cc90e3#32, 0xf7571ee3#32, 0xf76a9ce3#32, 0xf77a9ae3#32, 0xf787e8e3#32, 0xf6d916e3#32, 0xf6e994e3#32, 0xf747f2e3#32, 0x02f83823#32, 0x00000513#32, 0x00070593#32, 0x00000613#32, 0x00008067#32, 0xf40686e3#32, 0xf40704e3#32, 0xf5cc92e3#32, 0xf4d910e3#32, 0xf36a9ee3#32, 0xf2e99ce3#32, 0xf3571ae3#32, 0x00083023#32, 0x00083423#32, 0x00083823#32, 0x04083023#32, 0x0008b023#32, 0x00d8b423#32, 0x00e8b823#32, 0x0008bc23#32, 0x00000513#32, 0x00070593#32, 0x00100613#32, 0x00008067#32, 0xf00680e3#32, 0xeeefeee3#32, 0xef76ece3#32, 0xef56eae3#32, 0x02dae463#32, 0xef8766e3#32, 0x00d83c23#32, 0x02d83423#32, 0x02e83823#32, 0x02090263#32, 0x02d99063#32, 0x01476e63#32, 0x05c83023#32, 0x00000a63#32, 0x00d83c23#32, 0x02d83423#32, 0x02e83823#32, 0x02083c23#32, 0x0008b023#32, 0x00d8b423#32, 0x00e8b823#32, 0x0008bc23#32, 0x00000513#32, 0x00070593#32, 0x00100613#32, 0x00008067#32, 0xe8068ce3#32, 0xe8efeae3#32, 0xe80c98e3#32, 0xe95696e3#32, 0xe8db74e3#32, 0xe97692e3#32, 0xe98760e3#32, 0xe7d79ee3#32, 0x00083023#32, 0x00083423#32, 0x00083823#32, 0x02d83023#32, 0x02e83823#32, 0x03c83c23#32, 0x04083023#32, 0x0008b023#32, 0x00d8b423#32, 0x00e8b823#32, 0x0008bc23#32, 0x00000513#32, 0x00068593#32, 0x00100613#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 20 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 34 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 24 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
  candidateWords = [0x00053903#32, 0x01283023#32, 0x00853983#32, 0x01383423#32, 0x01053a03#32, 0x01483823#32, 0x01853a83#32, 0x01583c23#32, 0x02053b03#32, 0x03683023#32, 0x02853b83#32, 0x03783423#32, 0x03053c03#32, 0x03883823#32, 0x03853c83#32, 0x03983c23#32, 0x04053d03#32, 0x05a83023#32, 0x00100e13#32, 0x00700e93#32, 0x000f4f37#32, 0x240f0f13#32, 0x3b9adfb7#32, 0xa00f8f93#32, 0x02060863#32, 0x09c60863#32, 0x00200293#32, 0x0c560463#32, 0x00300293#32, 0x10560663#32, 0x00400293#32, 0x16560663#32, 0x00100513#32, 0x00000593#32, 0x00000613#32, 0x00008067#32, 0xfe0688e3#32, 0xfe0706e3#32, 0xfeef64e3#32, 0xfe0782e3#32, 0xffcc90e3#32, 0xfd579ee3#32, 0xfd6a9ce3#32, 0xfd7a9ae3#32, 0x00090863#32, 0x014c7663#32, 0x00f99463#32, 0xfc0002e3#32, 0x00ec02b3#32, 0x00d83023#32, 0x00f83423#32, 0x00583823#32, 0x04083023#32, 0x0008b023#32, 0x00d8b423#32, 0x00f8b823#32, 0x00e8bc23#32, 0x00000513#32, 0x00078593#32, 0x00100613#32, 0x00008067#32, 0xf80686e3#32, 0xf80704e3#32, 0xf8ffe2e3#32, 0xf9cc90e3#32, 0xf7571ee3#32, 0xf76a9ce3#32, 0xf77a9ae3#32, 0xf787e8e3#32, 0xf6d916e3#32, 0xf6e994e3#32, 0xf747f2e3#32, 0x02f83823#32, 0x00000513#32, 0x00070593#32, 0x00000613#32, 0x00008067#32, 0xf40686e3#32, 0xf40704e3#32, 0xf5cc92e3#32, 0xf4d910e3#32, 0xf36a9ee3#32, 0xf2e99ce3#32, 0xf3571ae3#32, 0x00083023#32, 0x00083423#32, 0x00083823#32, 0x04083023#32, 0x0008b023#32, 0x00d8b423#32, 0x00e8b823#32, 0x0008bc23#32, 0x00000513#32, 0x00070593#32, 0x00100613#32, 0x00008067#32, 0xf00680e3#32, 0xeeefeee3#32, 0xef76ece3#32, 0xef56eae3#32, 0x02dae463#32, 0xef8766e3#32, 0x00d83c23#32, 0x02d83423#32, 0x02e83823#32, 0x02090263#32, 0x02d99063#32, 0x01476e63#32, 0x05c83023#32, 0x00000a63#32, 0x00d83c23#32, 0x02d83423#32, 0x02e83823#32, 0x02083c23#32, 0x0008b023#32, 0x00d8b423#32, 0x00e8b823#32, 0x0008bc23#32, 0x00000513#32, 0x00070593#32, 0x00100613#32, 0x00008067#32, 0xe8068ce3#32, 0xe8efeae3#32, 0xe80c98e3#32, 0xe95696e3#32, 0xe8db74e3#32, 0xe97692e3#32, 0xe98760e3#32, 0xe7d79ee3#32, 0x00083023#32, 0x00083423#32, 0x00083823#32, 0x02d83023#32, 0x02e83823#32, 0x03c83c23#32, 0x04083023#32, 0x0008b023#32, 0x00d8b423#32, 0x00e8b823#32, 0x0008bc23#32, 0x00000513#32, 0x00068593#32, 0x00100613#32, 0x00008067#32] := rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 20 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 34 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 24 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := rfl

namespace LeaseTimerRv64Proof

private def mkEnv (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word) : CanonEnv :=
  [("holder", .u64 s0.toNat),
   ("lease_epoch", .u64 s1.toNat),
   ("lease_expiry", .u64 s2.toNat),
   ("last_epoch", .u64 s3.toNat),
   ("last_authorized_epoch", .u64 s4.toNat),
   ("max_observed_epoch", .u64 s5.toNat),
   ("last_tick", .u64 s6.toNat),
   ("authority_valid", .u64 s7.toNat),
   ("expiry_notified", .u64 s8.toNat)]

private structure LeaseInv (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word) : Prop where
  ep_pos     : 0 < s3.toNat
  ep_max     : s3 = s5
  auth_le    : s4.toNat ≤ s5.toNat
  av_bin     : s7 = 0#64 ∨ s7 = 1#64
  av_auth    : s7 = 1#64 → s4 = s3
  tick_le    : s6.toNat ≤ 1000000000
  free_clean : s0 = 0#64 → s1 = 0#64 ∧ s2 = 0#64
  held_ok    : 0 < s0.toNat → 0 < s1.toNat ∧ s2.toNat ≤ 1001000000
  notif_bin  : s8 = 0#64 ∨ s8 = 1#64

private theorem inv_extract (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word)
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

private theorem inv_make (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word)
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

/-! ### 2. Memory, Code Fetch & One-Line Instruction Steppers -/

private theorem code_base_toNat : CODE_BASE.toNat = 0x80000000 := by decide
private theorem in_base_toNat   : IN_BASE.toNat = 0x40000000 := by decide
private theorem out_base_toNat  : OUT_BASE.toNat = 0x40004000 := by decide
private theorem eff_base_toNat  : EFFECT_BASE.toNat = 0x40006000 := by decide
private theorem std_out_base_toNat : standardFrame.outBase.toNat = 0x40004000 := by decide

private theorem pc_inc (idx : Nat) (_h : 4 * (idx + 1) < 2 ^ 64) :
    (CODE_BASE + BitVec.ofNat 64 (4 * idx)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have hc := code_base_toNat
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem fetch_at (idx : Nat) (ins : Instr)
    (hI : candidateWords[idx]? = some (encode ins))
    (hb : 4 * idx < 2 ^ 64) :
    loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * idx)) = some (encode ins) := by
  rw [loadWords_at CODE_BASE candidateWords idx hb, hI]

private def OutSlots (m : Word → BitVec 8) (ws : List Word) : Prop :=
  readOutWordsAt standardFrame.outBase m 9 = ws

private theorem outSlots_set (m : Word → BitVec 8) (ws : List Word) (idx : Nat) (v : Word)
    (hidx : idx < 9) (h : OutSlots m ws) :
    OutSlots (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * idx)) v) (ws.set idx v) := by
  unfold OutSlots at *
  have hlen : ws.length = 9 := by rw [← h]; simp [readOutWordsAt]
  apply List.ext_getElem
  · simp [readOutWordsAt, hlen]
  · intro k hk1 _
    have hk9 : k < 9 := by simp [readOutWordsAt] at hk1; exact hk1
    simp only [readOutWordsAt, List.getElem_map, List.getElem_range]
    by_cases hkeq : k = idx
    · subst hkeq
      rw [List.getElem_set_self]
      exact readDword_writeDword_same _ _ _
    · rw [List.getElem_set_ne (Ne.symm hkeq)]
      have ho := out_base_toNat
      have hs := std_out_base_toNat
      have h1 : (OUT_BASE + BitVec.ofNat 64 (8 * idx)).toNat + 8 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have h2 : (standardFrame.outBase + BitVec.ofNat 64 (8 * k)).toNat + 8 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have h3 : (OUT_BASE + BitVec.ofNat 64 (8 * idx)).toNat + 8 ≤ (standardFrame.outBase + BitVec.ofNat 64 (8 * k)).toNat ∨
                (standardFrame.outBase + BitVec.ofNat 64 (8 * k)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * idx)).toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [readDword_writeDword_disjoint m _ _ v h1 h2 h3]
      have hg := congrArg (fun l => l[k]?) h
      simp only [readOutWordsAt, List.getElem?_map, List.getElem?_range hk9, Option.map_some,
                 List.getElem?_eq_getElem (show k < ws.length by omega)] at hg
      exact Option.some.inj hg

private theorem outSlots_write_eff (m : Word → BitVec 8) (ws : List Word) (off : Word) (v : Word)
    (hoff : off.toNat ≤ 88) (h : OutSlots m ws) :
    OutSlots (writeDword m (EFFECT_BASE + off) v) ws := by
  unfold OutSlots at *
  rw [← h]
  unfold readOutWordsAt
  apply List.map_congr_left
  intro k hk
  have hk9 : k < 9 := List.mem_range.mp hk
  have he := eff_base_toNat
  have hs := std_out_base_toNat
  have h1 : (EFFECT_BASE + off).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : (standardFrame.outBase + BitVec.ofNat 64 (8 * k)).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have h3 : (standardFrame.outBase + BitVec.ofNat 64 (8 * k)).toNat + 8 ≤ (EFFECT_BASE + off).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  exact readDword_writeDword_disjoint m (EFFECT_BASE + off) (standardFrame.outBase + BitVec.ofNat 64 (8 * k)) v h1 h2 (Or.inr h3)

private theorem readDword_writeDword_in_disj_out (m : Word → BitVec 8) (inOff outOff v : Word)
    (hIn : inOff.toNat ≤ 64) (hOut : outOff.toNat ≤ 64) :
    readDword (writeDword m (OUT_BASE + outOff) v) (IN_BASE + inOff) = readDword m (IN_BASE + inOff) := by
  have hi := in_base_toNat
  have ho := out_base_toNat
  have h1 : (OUT_BASE + outOff).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : (IN_BASE + inOff).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  have h3 : (IN_BASE + inOff).toNat + 8 ≤ (OUT_BASE + outOff).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  exact readDword_writeDword_disjoint m (OUT_BASE + outOff) (IN_BASE + inOff) v h1 h2 (Or.inr h3)

private theorem effSlot_read_write_disj (m : Word → BitVec 8) (a b v : Word)
    (ha : a.toNat ≤ 88) (hb : b.toNat ≤ 88) (hne : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    readDword (writeDword m (EFFECT_BASE + a) v) (EFFECT_BASE + b) = readDword m (EFFECT_BASE + b) := by
  have he := eff_base_toNat
  have h1 : (EFFECT_BASE + a).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : (EFFECT_BASE + b).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  have h3 : (EFFECT_BASE + a).toNat + 8 ≤ (EFFECT_BASE + b).toNat ∨
            (EFFECT_BASE + b).toNat + 8 ≤ (EFFECT_BASE + a).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  exact readDword_writeDword_disjoint m (EFFECT_BASE + a) (EFFECT_BASE + b) v h1 h2 h3

private theorem do_step_reg {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec}
    (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) (hrd : rd ≠ .x0) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = if r = rd then v else s.getReg r) :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem do_step_mem {s : MachineState} {m' : Word → BitVec 8} {pc' : Word} {c : CostVec}
    (hstep : step s = some (((s.setMem m').setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = m' ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem do_step_pc {s : MachineState} {pc' : Word} {c : CostVec}
    (hstep : step s = some ((s.setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem do_step_ret {s : MachineState} {pc' : Word}
    (hstep : step s = some (((s.setReg .x0 (s.pc + 4#64)).setPC pc').addCost { branch := 1 })) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + { branch := 1 } ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by simp⟩

private theorem exec_ADDI (s : MachineState) (idx : Nat) (rd rs1 : Reg) (imm : BitVec 12) (v : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hI : candidateWords[idx]? = some (encode (.ADDI rd rs1 imm)))
    (hrd : rd ≠ .x0) (hb : 4 * (idx + 1) < 2 ^ 64)
    (hv : s.getReg rs1 + BitVec.signExtend 64 imm = v) :
    ∃ s', stepN 1 s = some s' ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.cost = s.cost + { alu := 1 } ∧
      (∀ r, s'.getReg r = if r = rd then v else s.getReg r) := by
  obtain ⟨s', hs, h1, h2, h3, h4, h5⟩ := do_step_reg (by
    have hf : s.code s.pc = some (encode (.ADDI rd rs1 imm)) := by
      rw [hcode, hpc]; exact fetch_at idx (.ADDI rd rs1 imm) hI (by omega)
    have hst := step_ADDI s rd rs1 imm hf
    rw [hpc, pc_inc idx hb, hv] at hst; exact hst) hrd
  exact ⟨s', by rw [stepN_one]; exact hs, h1, h2, h3, h4, h5⟩

private theorem exec_LUI (s : MachineState) (idx : Nat) (rd : Reg) (imm : BitVec 20) (v : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hI : candidateWords[idx]? = some (encode (.LUI rd imm)))
    (hrd : rd ≠ .x0) (hb : 4 * (idx + 1) < 2 ^ 64)
    (hv : immU64 imm = v) :
    ∃ s', stepN 1 s = some s' ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.cost = s.cost + { alu := 1 } ∧
      (∀ r, s'.getReg r = if r = rd then v else s.getReg r) := by
  obtain ⟨s', hs, h1, h2, h3, h4, h5⟩ := do_step_reg (by
    have hf : s.code s.pc = some (encode (.LUI rd imm)) := by
      rw [hcode, hpc]; exact fetch_at idx (.LUI rd imm) hI (by omega)
    have hst := step_LUI s rd imm hf
    rw [hpc, pc_inc idx hb, hv] at hst; exact hst) hrd
  exact ⟨s', by rw [stepN_one]; exact hs, h1, h2, h3, h4, h5⟩

private theorem exec_ADD (s : MachineState) (idx : Nat) (rd rs1 rs2 : Reg) (v : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hI : candidateWords[idx]? = some (encode (.ADD rd rs1 rs2)))
    (hrd : rd ≠ .x0) (hb : 4 * (idx + 1) < 2 ^ 64)
    (hv : s.getReg rs1 + s.getReg rs2 = v) :
    ∃ s', stepN 1 s = some s' ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.cost = s.cost + { alu := 1 } ∧
      (∀ r, s'.getReg r = if r = rd then v else s.getReg r) := by
  obtain ⟨s', hs, h1, h2, h3, h4, h5⟩ := do_step_reg (by
    have hf : s.code s.pc = some (encode (.ADD rd rs1 rs2)) := by
      rw [hcode, hpc]; exact fetch_at idx (.ADD rd rs1 rs2) hI (by omega)
    have hst := step_ADD s rd rs1 rs2 hf
    rw [hpc, pc_inc idx hb, hv] at hst; exact hst) hrd
  exact ⟨s', by rw [stepN_one]; exact hs, h1, h2, h3, h4, h5⟩

private theorem exec_LD (s : MachineState) (idx : Nat) (rd : Reg) (imm : BitVec 12) (off v : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hx10 : s.getReg .x10 = IN_BASE)
    (hI : candidateWords[idx]? = some (encode (.LD rd .x10 imm)))
    (hrd : rd ≠ .x0) (hb : 4 * (idx + 1) < 2 ^ 64)
    (himm : BitVec.signExtend 64 imm = off)
    (hValid : isValidAlignedAddr (IN_BASE + off) 8 = true)
    (hv : readDword s.mem (IN_BASE + off) = v) :
    ∃ s', stepN 1 s = some s' ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.cost = s.cost + { mem := 1 } ∧
      (∀ r, s'.getReg r = if r = rd then v else s.getReg r) := by
  obtain ⟨s', hs, h1, h2, h3, h4, h5⟩ := do_step_reg (by
    have hf : s.code s.pc = some (encode (.LD rd .x10 imm)) := by
      rw [hcode, hpc]; exact fetch_at idx (.LD rd .x10 imm) hI (by omega)
    have hst := step_LD s rd .x10 imm hf (by rw [hx10, himm]; exact hValid)
    rw [hpc, pc_inc idx hb, hx10, himm, hv] at hst; exact hst) hrd
  exact ⟨s', by rw [stepN_one]; exact hs, h1, h2, h3, h4, h5⟩

private theorem exec_SD_out (s : MachineState) (idx : Nat) (rs2 : Reg) (imm : BitVec 12)
    (ws : List Word) (slot : Nat) (v : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hx16 : s.getReg .x16 = OUT_BASE)
    (hrs2 : s.getReg rs2 = v)
    (hI : candidateWords[idx]? = some (encode (.SD .x16 rs2 imm)))
    (hb : 4 * (idx + 1) < 2 ^ 64) (hslot : slot < 9)
    (himm : BitVec.signExtend 64 imm = BitVec.ofNat 64 (8 * slot))
    (hValid : isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 (8 * slot)) 8 = true)
    (hOut : OutSlots s.mem ws) :
    ∃ s', stepN 1 s = some s' ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      s'.code = s.code ∧
      s'.mem = writeDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * slot)) v ∧
      OutSlots s'.mem (ws.set slot v) ∧
      s'.cost = s.cost + { mem := 1 } ∧ (∀ r, s'.getReg r = s.getReg r) := by
  obtain ⟨s', hs, h1, h2, h3, h4, h5⟩ := do_step_mem (by
    have hf : s.code s.pc = some (encode (.SD .x16 rs2 imm)) := by
      rw [hcode, hpc]; exact fetch_at idx (.SD .x16 rs2 imm) hI (by omega)
    have hst := step_SD s .x16 rs2 imm hf (by rw [hx16, himm]; exact hValid)
    rw [hpc, pc_inc idx hb, hx16, hrs2, himm] at hst; exact hst)
  exact ⟨s', by rw [stepN_one]; exact hs, h1, h2, h3, by rw [h3]; exact outSlots_set s.mem ws slot v hslot hOut, h4, h5⟩

private theorem exec_SD_eff (s : MachineState) (idx : Nat) (rs2 : Reg) (imm : BitVec 12)
    (ws : List Word) (off v : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hx17 : s.getReg .x17 = EFFECT_BASE)
    (hrs2 : s.getReg rs2 = v)
    (hI : candidateWords[idx]? = some (encode (.SD .x17 rs2 imm)))
    (hb : 4 * (idx + 1) < 2 ^ 64)
    (himm : BitVec.signExtend 64 imm = off)
    (hoff : off.toNat ≤ 88)
    (hValid : isValidAlignedAddr (EFFECT_BASE + off) 8 = true)
    (hOut : OutSlots s.mem ws) :
    ∃ s', stepN 1 s = some s' ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      s'.code = s.code ∧
      s'.mem = writeDword s.mem (EFFECT_BASE + off) v ∧
      OutSlots s'.mem ws ∧
      s'.cost = s.cost + { mem := 1 } ∧ (∀ r, s'.getReg r = s.getReg r) := by
  obtain ⟨s', hs, h1, h2, h3, h4, h5⟩ := do_step_mem (by
    have hf : s.code s.pc = some (encode (.SD .x17 rs2 imm)) := by
      rw [hcode, hpc]; exact fetch_at idx (.SD .x17 rs2 imm) hI (by omega)
    have hst := step_SD s .x17 rs2 imm hf (by rw [hx17, himm]; exact hValid)
    rw [hpc, pc_inc idx hb, hx17, hrs2, himm] at hst; exact hst)
  exact ⟨s', by rw [stepN_one]; exact hs, h1, h2, h3, by rw [h3]; exact outSlots_write_eff s.mem ws off v hoff hOut, h4, h5⟩

private theorem exec_BEQ_taken (s : MachineState) (idx dst : Nat) (rs1 rs2 : Reg) (imm : BitVec 13)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hI : candidateWords[idx]? = some (encode (.BEQ rs1 rs2 imm)))
    (hev : imm.toNat % 2 = 0) (hb : 4 * idx < 2 ^ 64)
    (heq : s.getReg rs1 = s.getReg rs2)
    (hdst : (CODE_BASE + BitVec.ofNat 64 (4 * idx)) + BitVec.signExtend 64 imm = CODE_BASE + BitVec.ofNat 64 (4 * dst))
    (halign : isAlignedPC (CODE_BASE + BitVec.ofNat 64 (4 * dst)) = true) :
    ∃ s', stepN 1 s = some s' ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * dst) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.cost = s.cost + { branch := 1 } ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  obtain ⟨s', hs, h1, h2, h3, h4, h5⟩ := do_step_pc (by
    have hf : s.code s.pc = some (encode (.BEQ rs1 rs2 imm)) := by
      rw [hcode, hpc]; exact fetch_at idx (.BEQ rs1 rs2 imm) hI hb
    have hst := step_BEQ s rs1 rs2 imm hf hev (by intro _; rw [hpc, hdst]; exact halign)
    simp only [hpc, heq, beq_self_eq_true, ↓reduceIte, hdst] at hst; exact hst)
  exact ⟨s', by rw [stepN_one]; exact hs, h1, h2, h3, h4, h5⟩

private theorem exec_BEQ_not (s : MachineState) (idx : Nat) (rs1 rs2 : Reg) (imm : BitVec 13)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hI : candidateWords[idx]? = some (encode (.BEQ rs1 rs2 imm)))
    (hev : imm.toNat % 2 = 0) (hb : 4 * (idx + 1) < 2 ^ 64)
    (hne : s.getReg rs1 ≠ s.getReg rs2) :
    ∃ s', stepN 1 s = some s' ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.cost = s.cost + { branch := 1 } ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  have hbf : (s.getReg rs1 == s.getReg rs2) = false := beq_false_of_ne hne
  obtain ⟨s', hs, h1, h2, h3, h4, h5⟩ := do_step_pc (by
    have hf : s.code s.pc = some (encode (.BEQ rs1 rs2 imm)) := by
      rw [hcode, hpc]; exact fetch_at idx (.BEQ rs1 rs2 imm) hI (by omega)
    have hst := step_BEQ s rs1 rs2 imm hf hev (by intro ht; rw [hbf] at ht; contradiction)
    simp only [hpc, hbf, Bool.false_eq_true, ↓reduceIte, pc_inc idx hb] at hst; exact hst)
  exact ⟨s', by rw [stepN_one]; exact hs, h1, h2, h3, h4, h5⟩

private theorem exec_BNE_taken (s : MachineState) (idx dst : Nat) (rs1 rs2 : Reg) (imm : BitVec 13)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hI : candidateWords[idx]? = some (encode (.BNE rs1 rs2 imm)))
    (hev : imm.toNat % 2 = 0) (hb : 4 * idx < 2 ^ 64)
    (hne : s.getReg rs1 ≠ s.getReg rs2)
    (hdst : (CODE_BASE + BitVec.ofNat 64 (4 * idx)) + BitVec.signExtend 64 imm = CODE_BASE + BitVec.ofNat 64 (4 * dst))
    (halign : isAlignedPC (CODE_BASE + BitVec.ofNat 64 (4 * dst)) = true) :
    ∃ s', stepN 1 s = some s' ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * dst) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.cost = s.cost + { branch := 1 } ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  have hbt : (s.getReg rs1 != s.getReg rs2) = true := bne_iff_ne.mpr hne
  obtain ⟨s', hs, h1, h2, h3, h4, h5⟩ := do_step_pc (by
    have hf : s.code s.pc = some (encode (.BNE rs1 rs2 imm)) := by
      rw [hcode, hpc]; exact fetch_at idx (.BNE rs1 rs2 imm) hI hb
    have hst := step_BNE s rs1 rs2 imm hf hev (by intro _; rw [hpc, hdst]; exact halign)
    simp only [hpc, hbt, ↓reduceIte, hdst] at hst; exact hst)
  exact ⟨s', by rw [stepN_one]; exact hs, h1, h2, h3, h4, h5⟩

private theorem exec_BNE_not (s : MachineState) (idx : Nat) (rs1 rs2 : Reg) (imm : BitVec 13)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hI : candidateWords[idx]? = some (encode (.BNE rs1 rs2 imm)))
    (hev : imm.toNat % 2 = 0) (hb : 4 * (idx + 1) < 2 ^ 64)
    (heq : s.getReg rs1 = s.getReg rs2) :
    ∃ s', stepN 1 s = some s' ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.cost = s.cost + { branch := 1 } ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  have hbf : (s.getReg rs1 != s.getReg rs2) = false := by simp [heq]
  obtain ⟨s', hs, h1, h2, h3, h4, h5⟩ := do_step_pc (by
    have hf : s.code s.pc = some (encode (.BNE rs1 rs2 imm)) := by
      rw [hcode, hpc]; exact fetch_at idx (.BNE rs1 rs2 imm) hI (by omega)
    have hst := step_BNE s rs1 rs2 imm hf hev (by intro ht; rw [hbf] at ht; contradiction)
    simp only [hpc, hbf, Bool.false_eq_true, ↓reduceIte, pc_inc idx hb] at hst; exact hst)
  exact ⟨s', by rw [stepN_one]; exact hs, h1, h2, h3, h4, h5⟩

private theorem exec_BLTU_taken (s : MachineState) (idx dst : Nat) (rs1 rs2 : Reg) (imm : BitVec 13)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hI : candidateWords[idx]? = some (encode (.BLTU rs1 rs2 imm)))
    (hev : imm.toNat % 2 = 0) (hb : 4 * idx < 2 ^ 64)
    (hlt : (s.getReg rs1).toNat < (s.getReg rs2).toNat)
    (hdst : (CODE_BASE + BitVec.ofNat 64 (4 * idx)) + BitVec.signExtend 64 imm = CODE_BASE + BitVec.ofNat 64 (4 * dst))
    (halign : isAlignedPC (CODE_BASE + BitVec.ofNat 64 (4 * dst)) = true) :
    ∃ s', stepN 1 s = some s' ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * dst) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.cost = s.cost + { branch := 1 } ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  have hbt : BitVec.ult (s.getReg rs1) (s.getReg rs2) = true := by
    simpa [BitVec.ult] using decide_eq_true hlt
  obtain ⟨s', hs, h1, h2, h3, h4, h5⟩ := do_step_pc (by
    have hf : s.code s.pc = some (encode (.BLTU rs1 rs2 imm)) := by
      rw [hcode, hpc]; exact fetch_at idx (.BLTU rs1 rs2 imm) hI hb
    have hst := step_BLTU s rs1 rs2 imm hf hev (by intro _; rw [hpc, hdst]; exact halign)
    simp only [hpc, hbt, ↓reduceIte, hdst] at hst; exact hst)
  exact ⟨s', by rw [stepN_one]; exact hs, h1, h2, h3, h4, h5⟩

private theorem exec_BLTU_not (s : MachineState) (idx : Nat) (rs1 rs2 : Reg) (imm : BitVec 13)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hI : candidateWords[idx]? = some (encode (.BLTU rs1 rs2 imm)))
    (hev : imm.toNat % 2 = 0) (hb : 4 * (idx + 1) < 2 ^ 64)
    (hge : (s.getReg rs2).toNat ≤ (s.getReg rs1).toNat) :
    ∃ s', stepN 1 s = some s' ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.cost = s.cost + { branch := 1 } ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  have hbf : BitVec.ult (s.getReg rs1) (s.getReg rs2) = false := by
    simpa [BitVec.ult] using decide_eq_false (by omega : ¬ (s.getReg rs1).toNat < (s.getReg rs2).toNat)
  obtain ⟨s', hs, h1, h2, h3, h4, h5⟩ := do_step_pc (by
    have hf : s.code s.pc = some (encode (.BLTU rs1 rs2 imm)) := by
      rw [hcode, hpc]; exact fetch_at idx (.BLTU rs1 rs2 imm) hI (by omega)
    have hst := step_BLTU s rs1 rs2 imm hf hev (by intro ht; rw [hbf] at ht; contradiction)
    simp only [hpc, hbf, Bool.false_eq_true, ↓reduceIte, pc_inc idx hb] at hst; exact hst)
  exact ⟨s', by rw [stepN_one]; exact hs, h1, h2, h3, h4, h5⟩

private theorem exec_BGEU_taken (s : MachineState) (idx dst : Nat) (rs1 rs2 : Reg) (imm : BitVec 13)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hI : candidateWords[idx]? = some (encode (.BGEU rs1 rs2 imm)))
    (hev : imm.toNat % 2 = 0) (hb : 4 * idx < 2 ^ 64)
    (hge : (s.getReg rs2).toNat ≤ (s.getReg rs1).toNat)
    (hdst : (CODE_BASE + BitVec.ofNat 64 (4 * idx)) + BitVec.signExtend 64 imm = CODE_BASE + BitVec.ofNat 64 (4 * dst))
    (halign : isAlignedPC (CODE_BASE + BitVec.ofNat 64 (4 * dst)) = true) :
    ∃ s', stepN 1 s = some s' ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * dst) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.cost = s.cost + { branch := 1 } ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  have hbt : (!BitVec.ult (s.getReg rs1) (s.getReg rs2)) = true := by
    have hbf : BitVec.ult (s.getReg rs1) (s.getReg rs2) = false := by
      simpa [BitVec.ult] using decide_eq_false (by omega : ¬ (s.getReg rs1).toNat < (s.getReg rs2).toNat)
    simp [hbf]
  obtain ⟨s', hs, h1, h2, h3, h4, h5⟩ := do_step_pc (by
    have hf : s.code s.pc = some (encode (.BGEU rs1 rs2 imm)) := by
      rw [hcode, hpc]; exact fetch_at idx (.BGEU rs1 rs2 imm) hI hb
    have hst := step_BGEU s rs1 rs2 imm hf hev (by intro _; rw [hpc, hdst]; exact halign)
    simp only [hpc, hbt, ↓reduceIte, hdst] at hst; exact hst)
  exact ⟨s', by rw [stepN_one]; exact hs, h1, h2, h3, h4, h5⟩

private theorem exec_BGEU_not (s : MachineState) (idx : Nat) (rs1 rs2 : Reg) (imm : BitVec 13)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hI : candidateWords[idx]? = some (encode (.BGEU rs1 rs2 imm)))
    (hev : imm.toNat % 2 = 0) (hb : 4 * (idx + 1) < 2 ^ 64)
    (hlt : (s.getReg rs1).toNat < (s.getReg rs2).toNat) :
    ∃ s', stepN 1 s = some s' ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.cost = s.cost + { branch := 1 } ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  have hbf : (!BitVec.ult (s.getReg rs1) (s.getReg rs2)) = false := by
    have hbt : BitVec.ult (s.getReg rs1) (s.getReg rs2) = true := by
      simpa [BitVec.ult] using decide_eq_true hlt
    simp [hbt]
  obtain ⟨s', hs, h1, h2, h3, h4, h5⟩ := do_step_pc (by
    have hf : s.code s.pc = some (encode (.BGEU rs1 rs2 imm)) := by
      rw [hcode, hpc]; exact fetch_at idx (.BGEU rs1 rs2 imm) hI (by omega)
    have hst := step_BGEU s rs1 rs2 imm hf hev (by intro ht; rw [hbf] at ht; contradiction)
    simp only [hpc, hbf, Bool.false_eq_true, ↓reduceIte, pc_inc idx hb] at hst; exact hst)
  exact ⟨s', by rw [stepN_one]; exact hs, h1, h2, h3, h4, h5⟩

private theorem exec_RET (s : MachineState) (idx : Nat)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hI : candidateWords[idx]? = some (encode (.JALR .x0 .x1 0#12)))
    (hx1 : s.getReg .x1 = HALT_ADDR) (hb : 4 * idx < 2 ^ 64) :
    ∃ s', stepN 1 s = some s' ∧ s'.pc = HALT_ADDR ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.cost = s.cost + { branch := 1 } ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  have htg : (HALT_ADDR + BitVec.signExtend 64 0#12) &&& BitVec.ofNat 64 (2 ^ 64 - 2) = HALT_ADDR := by decide
  obtain ⟨s', hs, h1, h2, h3, h4, h5⟩ := do_step_ret (by
    have hf : s.code s.pc = some (encode (.JALR .x0 .x1 0#12)) := by
      rw [hcode, hpc]; exact fetch_at idx (.JALR .x0 .x1 0#12) hI hb
    have hst := step_JALR s .x0 .x1 0#12 hf (by rw [hx1, htg]; decide)
    rw [hx1, htg] at hst; exact hst)
  exact ⟨s', by rw [stepN_one]; exact hs, h1, h2, h3, h4, h5⟩

/-! ### 3. Prologue, Effect Writer & Epilogue Compound Steppers -/

private theorem step_prologue
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word) (cmd a0 a1 a2 : Word)
    (eTape : Nat → Word) (soTape : Nat → SeedOpst) :
    let m0 := initMachineStateAtFrame standardFrame candidateWords
      [s0, s1, s2, s3, s4, s5, s6, s7, s8] cmd a0 a1 a2 eTape soTape
    ∃ sp, stepN 24 m0 = some sp ∧
      sp.pc = CODE_BASE + BitVec.ofNat 64 (4 * 24) ∧
      sp.code = loadWords CODE_BASE candidateWords ∧
      OutSlots sp.mem [s0, s1, s2, s3, s4, s5, s6, s7, s8] ∧
      sp.cost = { alu := 6, mem := 18, branch := 0, mulDiv := 0 } ∧
      sp.getReg .x1 = HALT_ADDR ∧ sp.getReg .x12 = cmd ∧
      sp.getReg .x13 = a0 ∧ sp.getReg .x14 = a1 ∧ sp.getReg .x15 = a2 ∧
      sp.getReg .x16 = OUT_BASE ∧ sp.getReg .x17 = EFFECT_BASE ∧
      sp.getReg .x18 = s0 ∧ sp.getReg .x19 = s1 ∧ sp.getReg .x20 = s2 ∧
      sp.getReg .x21 = s3 ∧ sp.getReg .x22 = s4 ∧ sp.getReg .x23 = s5 ∧
      sp.getReg .x24 = s6 ∧ sp.getReg .x25 = s7 ∧ sp.getReg .x26 = s8 ∧
      sp.getReg .x28 = 1#64 ∧ sp.getReg .x29 = 7#64 ∧
      sp.getReg .x30 = 1000000#64 ∧ sp.getReg .x31 = 1000000000#64 := by
  intro m0
  let st := [s0, s1, s2, s3, s4, s5, s6, s7, s8]
  have hpc0 : m0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 0) := by change CODE_BASE = CODE_BASE + 0#64; simp
  have hcode0 : m0.code = loadWords CODE_BASE candidateWords := rfl
  have hcost0 : m0.cost = { alu := 0, mem := 0, branch := 0, mulDiv := 0 } := rfl
  have hm0mem : m0.mem = initMemWords IN_BASE st := rfl
  have hrIn : ∀ k (hk : k < 9), readDword m0.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = st[k]'hk := by
    intro k hk
    rw [hm0mem]
    exact readDword_initMemWords IN_BASE st k hk (by simp [st])
  have hOut0 : OutSlots m0.mem (readOutWordsAt standardFrame.outBase m0.mem 9) := rfl
  have hx10_0 : m0.getReg .x10 = IN_BASE := rfl
  have hx16_0 : m0.getReg .x16 = OUT_BASE := rfl
  obtain ⟨q0, hq0, hp0, hc0, hm0, hcs0, hr0⟩ :=
    exec_LD m0 0 .x18 0#12 0#64 s0 hpc0 hcode0 hx10_0 rfl (by decide) (by decide) (by decide) (by decide) (hrIn 0 (by decide))
  obtain ⟨p0, hp0s, hpp0, hcp0, hmp0, ho0, hcsp0, hrp0⟩ :=
    exec_SD_out q0 1 .x18 0#12 _ 0 s0 hp0 (by rw [hc0, hcode0])
      (by simp [hr0, hx16_0]) (by simp [hr0]) rfl (by decide) (by decide) (by decide) (by decide) (by rw [hm0]; exact hOut0)
  obtain ⟨q1, hq1, hp1, hc1, hm1, hcs1, hr1⟩ :=
    exec_LD p0 2 .x19 8#12 8#64 s1 hpp0 (by rw [hcp0, hc0, hcode0])
      (by simp [hrp0, hr0, hx10_0]) rfl (by decide) (by decide) (by decide) (by decide)
      (by rw [hmp0, hm0, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide)]; exact hrIn 1 (by decide))
  obtain ⟨p1, hp1s, hpp1, hcp1, hmp1, ho1, hcsp1, hrp1⟩ :=
    exec_SD_out q1 3 .x19 8#12 _ 1 s1 hp1 (by rw [hc1, hcp0, hc0, hcode0])
      (by simp [hr1, hrp0, hr0, hx16_0]) (by simp [hr1]) rfl (by decide) (by decide) (by decide) (by decide) (by rw [hm1]; exact ho0)
  obtain ⟨q2, hq2, hp2, hc2, hm2, hcs2, hr2⟩ :=
    exec_LD p1 4 .x20 16#12 16#64 s2 hpp1 (by rw [hcp1, hc1, hcp0, hc0, hcode0])
      (by simp [hrp1, hr1, hrp0, hr0, hx10_0]) rfl (by decide) (by decide) (by decide) (by decide)
      (by rw [hmp1, hm1, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp0, hm0, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide)]; exact hrIn 2 (by decide))
  obtain ⟨p2, hp2s, hpp2, hcp2, hmp2, ho2, hcsp2, hrp2⟩ :=
    exec_SD_out q2 5 .x20 16#12 _ 2 s2 hp2 (by rw [hc2, hcp1, hc1, hcp0, hc0, hcode0])
      (by simp [hr2, hrp1, hr1, hrp0, hr0, hx16_0]) (by simp [hr2]) rfl (by decide) (by decide) (by decide) (by decide) (by rw [hm2]; exact ho1)
  obtain ⟨q3, hq3, hp3, hc3, hm3, hcs3, hr3⟩ :=
    exec_LD p2 6 .x21 24#12 24#64 s3 hpp2 (by rw [hcp2, hc2, hcp1, hc1, hcp0, hc0, hcode0])
      (by simp [hrp2, hr2, hrp1, hr1, hrp0, hr0, hx10_0]) rfl (by decide) (by decide) (by decide) (by decide)
      (by rw [hmp2, hm2, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp1, hm1, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp0, hm0, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide)]; exact hrIn 3 (by decide))
  obtain ⟨p3, hp3s, hpp3, hcp3, hmp3, ho3, hcsp3, hrp3⟩ :=
    exec_SD_out q3 7 .x21 24#12 _ 3 s3 hp3 (by rw [hc3, hcp2, hc2, hcp1, hc1, hcp0, hc0, hcode0])
      (by simp [hr3, hrp2, hr2, hrp1, hr1, hrp0, hr0, hx16_0]) (by simp [hr3]) rfl (by decide) (by decide) (by decide) (by decide) (by rw [hm3]; exact ho2)
  obtain ⟨q4, hq4, hp4, hc4, hm4, hcs4, hr4⟩ :=
    exec_LD p3 8 .x22 32#12 32#64 s4 hpp3 (by rw [hcp3, hc3, hcp2, hc2, hcp1, hc1, hcp0, hc0, hcode0])
      (by simp [hrp3, hr3, hrp2, hr2, hrp1, hr1, hrp0, hr0, hx10_0]) rfl (by decide) (by decide) (by decide) (by decide)
      (by rw [hmp3, hm3, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp2, hm2, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp1, hm1, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp0, hm0, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide)]; exact hrIn 4 (by decide))
  obtain ⟨p4, hp4s, hpp4, hcp4, hmp4, ho4, hcsp4, hrp4⟩ :=
    exec_SD_out q4 9 .x22 32#12 _ 4 s4 hp4 (by rw [hc4, hcp3, hc3, hcp2, hc2, hcp1, hc1, hcp0, hc0, hcode0])
      (by simp [hr4, hrp3, hr3, hrp2, hr2, hrp1, hr1, hrp0, hr0, hx16_0]) (by simp [hr4]) rfl (by decide) (by decide) (by decide) (by decide) (by rw [hm4]; exact ho3)
  obtain ⟨q5, hq5, hp5, hc5, hm5, hcs5, hr5⟩ :=
    exec_LD p4 10 .x23 40#12 40#64 s5 hpp4 (by rw [hcp4, hc4, hcp3, hc3, hcp2, hc2, hcp1, hc1, hcp0, hc0, hcode0])
      (by simp [hrp4, hr4, hrp3, hr3, hrp2, hr2, hrp1, hr1, hrp0, hr0, hx10_0]) rfl (by decide) (by decide) (by decide) (by decide)
      (by rw [hmp4, hm4, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp3, hm3, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp2, hm2, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp1, hm1, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp0, hm0, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide)]; exact hrIn 5 (by decide))
  obtain ⟨p5, hp5s, hpp5, hcp5, hmp5, ho5, hcsp5, hrp5⟩ :=
    exec_SD_out q5 11 .x23 40#12 _ 5 s5 hp5 (by rw [hc5, hcp4, hc4, hcp3, hc3, hcp2, hc2, hcp1, hc1, hcp0, hc0, hcode0])
      (by simp [hr5, hrp4, hr4, hrp3, hr3, hrp2, hr2, hrp1, hr1, hrp0, hr0, hx16_0]) (by simp [hr5]) rfl (by decide) (by decide) (by decide) (by decide) (by rw [hm5]; exact ho4)
  obtain ⟨q6, hq6, hp6, hc6, hm6, hcs6, hr6⟩ :=
    exec_LD p5 12 .x24 48#12 48#64 s6 hpp5 (by rw [hcp5, hc5, hcp4, hc4, hcp3, hc3, hcp2, hc2, hcp1, hc1, hcp0, hc0, hcode0])
      (by simp [hrp5, hr5, hrp4, hr4, hrp3, hr3, hrp2, hr2, hrp1, hr1, hrp0, hr0, hx10_0]) rfl (by decide) (by decide) (by decide) (by decide)
      (by rw [hmp5, hm5, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp4, hm4, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp3, hm3, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp2, hm2, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp1, hm1, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp0, hm0, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide)]; exact hrIn 6 (by decide))
  obtain ⟨p6, hp6s, hpp6, hcp6, hmp6, ho6, hcsp6, hrp6⟩ :=
    exec_SD_out q6 13 .x24 48#12 _ 6 s6 hp6 (by rw [hc6, hcp5, hc5, hcp4, hc4, hcp3, hc3, hcp2, hc2, hcp1, hc1, hcp0, hc0, hcode0])
      (by simp [hr6, hrp5, hr5, hrp4, hr4, hrp3, hr3, hrp2, hr2, hrp1, hr1, hrp0, hr0, hx16_0]) (by simp [hr6]) rfl (by decide) (by decide) (by decide) (by decide) (by rw [hm6]; exact ho5)
  obtain ⟨q7, hq7, hp7, hc7, hm7, hcs7, hr7⟩ :=
    exec_LD p6 14 .x25 56#12 56#64 s7 hpp6 (by rw [hcp6, hc6, hcp5, hc5, hcp4, hc4, hcp3, hc3, hcp2, hc2, hcp1, hc1, hcp0, hc0, hcode0])
      (by simp [hrp6, hr6, hrp5, hr5, hrp4, hr4, hrp3, hr3, hrp2, hr2, hrp1, hr1, hrp0, hr0, hx10_0]) rfl (by decide) (by decide) (by decide) (by decide)
      (by rw [hmp6, hm6, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp5, hm5, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp4, hm4, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp3, hm3, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp2, hm2, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp1, hm1, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp0, hm0, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide)]; exact hrIn 7 (by decide))
  obtain ⟨p7, hp7s, hpp7, hcp7, hmp7, ho7, hcsp7, hrp7⟩ :=
    exec_SD_out q7 15 .x25 56#12 _ 7 s7 hp7 (by rw [hc7, hcp6, hc6, hcp5, hc5, hcp4, hc4, hcp3, hc3, hcp2, hc2, hcp1, hc1, hcp0, hc0, hcode0])
      (by simp [hr7, hrp6, hr6, hrp5, hr5, hrp4, hr4, hrp3, hr3, hrp2, hr2, hrp1, hr1, hrp0, hr0, hx16_0]) (by simp [hr7]) rfl (by decide) (by decide) (by decide) (by decide) (by rw [hm7]; exact ho6)
  obtain ⟨q8, hq8, hp8, hc8, hm8, hcs8, hr8⟩ :=
    exec_LD p7 16 .x26 64#12 64#64 s8 hpp7 (by rw [hcp7, hc7, hcp6, hc6, hcp5, hc5, hcp4, hc4, hcp3, hc3, hcp2, hc2, hcp1, hc1, hcp0, hc0, hcode0])
      (by simp [hrp7, hr7, hrp6, hr6, hrp5, hr5, hrp4, hr4, hrp3, hr3, hrp2, hr2, hrp1, hr1, hrp0, hr0, hx10_0]) rfl (by decide) (by decide) (by decide) (by decide)
      (by rw [hmp7, hm7, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp6, hm6, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp5, hm5, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp4, hm4, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp3, hm3, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp2, hm2, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp1, hm1, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide), hmp0, hm0, readDword_writeDword_in_disj_out _ _ _ _ (by decide) (by decide)]; exact hrIn 8 (by decide))
  obtain ⟨p8, hp8s, hpp8, hcp8, hmp8, ho8, hcsp8, hrp8⟩ :=
    exec_SD_out q8 17 .x26 64#12 _ 8 s8 hp8 (by rw [hc8, hcp7, hc7, hcp6, hc6, hcp5, hc5, hcp4, hc4, hcp3, hc3, hcp2, hc2, hcp1, hc1, hcp0, hc0, hcode0])
      (by simp [hr8, hrp7, hr7, hrp6, hr6, hrp5, hr5, hrp4, hr4, hrp3, hr3, hrp2, hr2, hrp1, hr1, hrp0, hr0, hx16_0]) (by simp [hr8]) rfl (by decide) (by decide) (by decide) (by decide) (by rw [hm8]; exact ho7)
  have ho8' : OutSlots p8.mem [s0, s1, s2, s3, s4, s5, s6, s7, s8] := by
    have hList : (((((((((readOutWordsAt standardFrame.outBase m0.mem 9).set 0 s0).set 1 s1).set 2 s2).set 3 s3).set 4 s4).set 5 s5).set 6 s6).set 7 s7).set 8 s8 = [s0, s1, s2, s3, s4, s5, s6, s7, s8] := by
      simp [readOutWordsAt, List.range, List.range.loop]
    rw [← hList]; exact ho8
  have hcodeP8 : p8.code = loadWords CODE_BASE candidateWords := by
    rw [hcp8, hc8, hcp7, hc7, hcp6, hc6, hcp5, hc5, hcp4, hc4, hcp3, hc3, hcp2, hc2, hcp1, hc1, hcp0, hc0, hcode0]
  obtain ⟨c0, hc0s, hpc0', hcd0', hm0', hcs0', hr0'⟩ :=
    exec_ADDI p8 18 .x28 .x0 1#12 1#64 hpp8 hcodeP8 rfl (by decide) (by decide) (by simp)
  obtain ⟨c1, hc1s, hpc1', hcd1', hm1', hcs1', hr1'⟩ :=
    exec_ADDI c0 19 .x29 .x0 7#12 7#64 hpc0' (by rw [hcd0', hcodeP8]) rfl (by decide) (by decide) (by simp)
  obtain ⟨c2, hc2s, hpc2', hcd2', hm2', hcs2', hr2'⟩ :=
    exec_LUI c1 20 .x30 (0x000f4#20) 0xf4000#64 hpc1' (by rw [hcd1', hcd0', hcodeP8]) rfl (by decide) (by decide) (by decide)
  obtain ⟨c3, hc3s, hpc3', hcd3', hm3', hcs3', hr3'⟩ :=
    exec_ADDI c2 21 .x30 .x30 (0x240#12) 1000000#64 hpc2' (by rw [hcd2', hcd1', hcd0', hcodeP8]) rfl (by decide) (by decide) (by rw [hr2']; simp only [↓reduceIte]; decide)
  obtain ⟨c4, hc4s, hpc4', hcd4', hm4', hcs4', hr4'⟩ :=
    exec_LUI c3 22 .x31 (0x3b9ad#20) 0x3b9ad000#64 hpc3' (by rw [hcd3', hcd2', hcd1', hcd0', hcodeP8]) rfl (by decide) (by decide) (by decide)
  obtain ⟨c5, hc5s, hpc5', hcd5', hm5', hcs5', hr5'⟩ :=
    exec_ADDI c4 23 .x31 .x31 (0xa00#12) 1000000000#64 hpc4' (by rw [hcd4', hcd3', hcd2', hcd1', hcd0', hcodeP8]) rfl (by decide) (by decide) (by rw [hr4']; simp only [↓reduceIte]; decide)
  have hStep : stepN 24 m0 = some c5 :=
    stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans
      (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans
      (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans
      (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hq0 hp0s)
      hq1) hp1s) hq2) hp2s) hq3) hp3s) hq4) hp4s) hq5) hp5s) hq6) hp6s) hq7) hp7s) hq8) hp8s)
      hc0s) hc1s) hc2s) hc3s) hc4s) hc5s
  have hC5 : c5.cost = { alu := 6, mem := 18, branch := 0, mulDiv := 0 } := by
    rw [hcs5', hcs4', hcs3', hcs2', hcs1', hcs0', hcsp8, hcs8, hcsp7, hcs7, hcsp6, hcs6, hcsp5, hcs5, hcsp4, hcs4, hcsp3, hcs3, hcsp2, hcs2, hcsp1, hcs1, hcsp0, hcs0, hcost0]; rfl
  have hrAll : ∀ r, c5.getReg r =
      if r = .x31 then 1000000000#64 else if r = .x30 then 1000000#64 else
      if r = .x29 then 7#64 else if r = .x28 then 1#64 else
      if r = .x26 then s8 else if r = .x25 then s7 else if r = .x24 then s6 else
      if r = .x23 then s5 else if r = .x22 then s4 else if r = .x21 then s3 else
      if r = .x20 then s2 else if r = .x19 then s1 else if r = .x18 then s0 else m0.getReg r := by
    intro r
    rw [hr5', hr4', hr3', hr2', hr1', hr0', hrp8, hr8, hrp7, hr7, hrp6, hr6, hrp5, hr5, hrp4, hr4, hrp3, hr3, hrp2, hr2, hrp1, hr1, hrp0, hr0]
    cases r <;> rfl
  refine ⟨c5, hStep, hpc5', by rw [hcd5', hcd4', hcd3', hcd2', hcd1', hcd0', hcodeP8],
    by rw [hm5', hm4', hm3', hm2', hm1', hm0']; exact ho8', hC5,
    by rw [hrAll]; rfl, by rw [hrAll]; rfl, by rw [hrAll]; rfl, by rw [hrAll]; rfl, by rw [hrAll]; rfl,
    by rw [hrAll]; rfl, by rw [hrAll]; rfl, by rw [hrAll]; rfl, by rw [hrAll]; rfl, by rw [hrAll]; rfl,
    by rw [hrAll]; rfl, by rw [hrAll]; rfl, by rw [hrAll]; rfl, by rw [hrAll]; rfl, by rw [hrAll]; rfl,
    by rw [hrAll]; rfl, by rw [hrAll]; rfl, by rw [hrAll]; rfl, by rw [hrAll]; rfl, by rw [hrAll]; rfl⟩

private theorem step_eff1 (s : MachineState) (idx : Nat) (ws : List Word)
    (r1 r2 r3 : Reg) (v1 v2 v3 : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hx17 : s.getReg .x17 = EFFECT_BASE)
    (hr1 : s.getReg r1 = v1) (hr2 : s.getReg r2 = v2) (hr3 : s.getReg r3 = v3)
    (hOut : OutSlots s.mem ws)
    (hI0 : candidateWords[idx]? = some (encode (.SD .x17 .x0 0#12)))
    (hI1 : candidateWords[idx + 1]? = some (encode (.SD .x17 r1 8#12)))
    (hI2 : candidateWords[idx + 2]? = some (encode (.SD .x17 r2 16#12)))
    (hI3 : candidateWords[idx + 3]? = some (encode (.SD .x17 r3 24#12)))
    (hb : 4 * (idx + 4) < 2 ^ 64) :
    ∃ s', stepN 4 s = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 4)) ∧
      s'.code = s.code ∧ OutSlots s'.mem ws ∧
      readEffectsAt standardFrame.effectBase s'.mem 1 = [⟨0#64, v1, v2, v3⟩] ∧
      s'.cost = s.cost + { mem := 4 } ∧ (∀ r, s'.getReg r = s.getReg r) := by
  obtain ⟨e1, he1, hp1, hc1, hm1, ho1, hcs1, hrg1⟩ :=
    exec_SD_eff s idx .x0 0#12 ws 0#64 0#64 hpc hcode hx17 (by simp) hI0 (by omega) (by decide) (by decide) (by decide) hOut
  obtain ⟨e2, he2, hp2, hc2, hm2, ho2, hcs2, hrg2⟩ :=
    exec_SD_eff e1 (idx + 1) r1 8#12 ws 8#64 v1 hp1 (by rw [hc1, hcode]) (by rw [hrg1, hx17]) (by rw [hrg1, hr1]) hI1 (by omega) (by decide) (by decide) (by decide) ho1
  obtain ⟨e3, he3, hp3, hc3, hm3, ho3, hcs3, hrg3⟩ :=
    exec_SD_eff e2 (idx + 2) r2 16#12 ws 16#64 v2 hp2 (by rw [hc2, hc1, hcode]) (by rw [hrg2, hrg1, hx17]) (by rw [hrg2, hrg1, hr2]) hI2 (by omega) (by decide) (by decide) (by decide) ho2
  obtain ⟨e4, he4, hp4, hc4, hm4, ho4, hcs4, hrg4⟩ :=
    exec_SD_eff e3 (idx + 3) r3 24#12 ws 24#64 v3 hp3 (by rw [hc3, hc2, hc1, hcode]) (by rw [hrg3, hrg2, hrg1, hx17]) (by rw [hrg3, hrg2, hrg1, hr3]) hI3 (by omega) (by decide) (by decide) (by decide) ho3
  have hEff : readEffectsAt standardFrame.effectBase e4.mem 1 = [⟨0#64, v1, v2, v3⟩] := by
    rw [hm4, hm3, hm2, hm1]
    have h0 : readDword (writeDword (writeDword (writeDword (writeDword s.mem (EFFECT_BASE + 0#64) 0#64) (EFFECT_BASE + 8#64) v1) (EFFECT_BASE + 16#64) v2) (EFFECT_BASE + 24#64) v3) (EFFECT_BASE + 0#64) = 0#64 := by
      rw [effSlot_read_write_disj _ 24#64 0#64 _ (by decide) (by decide) (by decide),
          effSlot_read_write_disj _ 16#64 0#64 _ (by decide) (by decide) (by decide),
          effSlot_read_write_disj _ 8#64 0#64 _ (by decide) (by decide) (by decide),
          readDword_writeDword_same _ _ _]
    have h1 : readDword (writeDword (writeDword (writeDword (writeDword s.mem (EFFECT_BASE + 0#64) 0#64) (EFFECT_BASE + 8#64) v1) (EFFECT_BASE + 16#64) v2) (EFFECT_BASE + 24#64) v3) (EFFECT_BASE + 8#64) = v1 := by
      rw [effSlot_read_write_disj _ 24#64 8#64 _ (by decide) (by decide) (by decide),
          effSlot_read_write_disj _ 16#64 8#64 _ (by decide) (by decide) (by decide),
          readDword_writeDword_same _ _ _]
    have h2 : readDword (writeDword (writeDword (writeDword (writeDword s.mem (EFFECT_BASE + 0#64) 0#64) (EFFECT_BASE + 8#64) v1) (EFFECT_BASE + 16#64) v2) (EFFECT_BASE + 24#64) v3) (EFFECT_BASE + 16#64) = v2 := by
      rw [effSlot_read_write_disj _ 24#64 16#64 _ (by decide) (by decide) (by decide),
          readDword_writeDword_same _ _ _]
    have h3 : readDword (writeDword (writeDword (writeDword (writeDword s.mem (EFFECT_BASE + 0#64) 0#64) (EFFECT_BASE + 8#64) v1) (EFFECT_BASE + 16#64) v2) (EFFECT_BASE + 24#64) v3) (EFFECT_BASE + 24#64) = v3 := by
      rw [readDword_writeDword_same _ _ _]
    have hEq0 : standardFrame.effectBase + BitVec.ofNat 64 (32 * 0) = EFFECT_BASE + 0#64 := by decide
    have hEq1 : EFFECT_BASE + 0#64 + 8#64 = EFFECT_BASE + 8#64 := by decide
    have hEq2 : EFFECT_BASE + 0#64 + 16#64 = EFFECT_BASE + 16#64 := by decide
    have hEq3 : EFFECT_BASE + 0#64 + 24#64 = EFFECT_BASE + 24#64 := by decide
    unfold readEffectsAt readEffectAt
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_singleton]
    rw [hEq0, hEq1, hEq2, hEq3, h0, h1, h2, h3]
  refine ⟨e4, stepN_trans (stepN_trans (stepN_trans he1 he2) he3) he4, hp4,
    by rw [hc4, hc3, hc2, hc1], ho4, hEff,
    by rw [hcs4, hcs3, hcs2, hcs1]; cases s.cost; rfl,
    fun r => by rw [hrg4, hrg3, hrg2, hrg1]⟩

private theorem step_ok_epilogue (s : MachineState) (idx : Nat) (rVal : Reg) (effCnt : BitVec 12) (retV : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hrVal : s.getReg rVal = retV)
    (hrValNe : rVal ≠ .x10)
    (hI0 : candidateWords[idx]? = some (encode (.ADDI .x10 .x0 0#12)))
    (hI1 : candidateWords[idx + 1]? = some (encode (.ADDI .x11 rVal 0#12)))
    (hI2 : candidateWords[idx + 2]? = some (encode (.ADDI .x12 .x0 effCnt)))
    (hI3 : candidateWords[idx + 3]? = some (encode (.JALR .x0 .x1 0#12)))
    (hb : 4 * (idx + 4) < 2 ^ 64) :
    ∃ sf, stepN 4 s = some sf ∧ sf.pc = HALT_ADDR ∧ sf.mem = s.mem ∧
      sf.cost = s.cost + { alu := 3, branch := 1 } ∧
      sf.getReg .x10 = 0#64 ∧ sf.getReg .x11 = retV ∧ sf.getReg .x12 = BitVec.signExtend 64 effCnt := by
  obtain ⟨e1, he1, hp1, hc1, hm1, hcs1, hrg1⟩ :=
    exec_ADDI s idx .x10 .x0 0#12 0#64 hpc hcode hI0 (by decide) (by omega) (by simp)
  obtain ⟨e2, he2, hp2, hc2, hm2, hcs2, hrg2⟩ :=
    exec_ADDI e1 (idx + 1) .x11 rVal 0#12 retV hp1 (by rw [hc1, hcode]) hI1 (by decide) (by omega)
      (by simp [hrg1, hrValNe, hrVal])
  obtain ⟨e3, he3, hp3, hc3, hm3, hcs3, hrg3⟩ :=
    exec_ADDI e2 (idx + 2) .x12 .x0 effCnt (BitVec.signExtend 64 effCnt) hp2 (by rw [hc2, hc1, hcode]) hI2 (by decide) (by omega)
      (by simp)
  obtain ⟨e4, he4, hp4, hc4, hm4, hcs4, hrg4⟩ :=
    exec_RET e3 (idx + 3) hp3 (by rw [hc3, hc2, hc1, hcode]) hI3 (by simp [hrg3, hrg2, hrg1, hx1]) (by omega)
  refine ⟨e4, stepN_trans (stepN_trans (stepN_trans he1 he2) he3) he4, hp4,
    by rw [hm4, hm3, hm2, hm1],
    by rw [hcs4, hcs3, hcs2, hcs1]; cases s.cost; rfl,
    by simp [hrg4, hrg3, hrg2, hrg1],
    by simp [hrg4, hrg3, hrg2],
    by simp [hrg4, hrg3]⟩

private theorem step_reject_epilogue (s : MachineState)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 32))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hx1 : s.getReg .x1 = HALT_ADDR) :
    ∃ sf, stepN 4 s = some sf ∧ sf.pc = HALT_ADDR ∧ sf.mem = s.mem ∧
      sf.cost = s.cost + { alu := 3, branch := 1 } ∧
      sf.getReg .x10 = 1#64 ∧ sf.getReg .x11 = 0#64 ∧ sf.getReg .x12 = 0#64 := by
  obtain ⟨e1, he1, hp1, hc1, hm1, hcs1, hrg1⟩ :=
    exec_ADDI s 32 .x10 .x0 1#12 1#64 hpc hcode rfl (by decide) (by decide) (by simp)
  obtain ⟨e2, he2, hp2, hc2, hm2, hcs2, hrg2⟩ :=
    exec_ADDI e1 33 .x11 .x0 0#12 0#64 hp1 (by rw [hc1, hcode]) rfl (by decide) (by decide) (by simp)
  obtain ⟨e3, he3, hp3, hc3, hm3, hcs3, hrg3⟩ :=
    exec_ADDI e2 34 .x12 .x0 0#12 0#64 hp2 (by rw [hc2, hc1, hcode]) rfl (by decide) (by decide) (by simp)
  obtain ⟨e4, he4, hp4, hc4, hm4, hcs4, hrg4⟩ :=
    exec_RET e3 35 hp3 (by rw [hc3, hc2, hc1, hcode]) rfl (by simp [hrg3, hrg2, hrg1, hx1]) (by decide)
  refine ⟨e4, stepN_trans (stepN_trans (stepN_trans he1 he2) he3) he4, hp4,
    by rw [hm4, hm3, hm2, hm1],
    by rw [hcs4, hcs3, hcs2, hcs1]; cases s.cost; rfl,
    by simp [hrg4, hrg3, hrg2, hrg1],
    by simp [hrg4, hrg3, hrg2],
    by simp [hrg4, hrg3]⟩

private theorem close_reject_goal
    (h : CanonHandler) (hIn : h ∈ (match canonicalBehavior with | .transition t => t.handlers | _ => []))
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 : Word)
    (m0 sRej : MachineState) (k : Nat)
    (hPre : stepN k m0 = some sRej)
    (hpc : sRej.pc = CODE_BASE + BitVec.ofNat 64 (4 * 32))
    (hcode : sRej.code = loadWords CODE_BASE candidateWords)
    (hx1 : sRej.getReg .x1 = HALT_ADDR)
    (hOut : OutSlots sRej.mem [s0, s1, s2, s3, s4, s5, s6, s7, s8])
    (hCost : (sRej.cost + { alu := 3, branch := 1 }).le (candidateCostBound.eval 9))
    (hInv : (toTransitionContract canonicalBehavior).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8))
    (hNotAcc : ∀ pEnv, bindParams h.params (([a0, a1, a2].take h.params.length).map wordToCanonVal) = some pEnv →
      ¬ evalProp (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8) (pEnv ++ mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8) (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8) h.accept) :
    ∃ steps sf effs,
      stepN steps m0 = some sf ∧
      sf.pc = standardFrame.haltAddr ∧
      sf.cost.le (candidateCostBound.eval 9) ∧
      (sf.getReg .x12).toNat ≤ CANON_MAX_EFFECTS_PER_STEP ∧
      rv64EffectsToCanon? h.emits (readEffectsAt standardFrame.effectBase sf.mem (sf.getReg .x12).toNat) = some effs ∧
      (toTransitionContract canonicalBehavior).inv (wordsToStateEnv (match canonicalBehavior with | .transition t => t.states | _ => []) (readOutWordsAt standardFrame.outBase sf.mem 9)) ∧
      (toTransitionContract canonicalBehavior).step (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
        (h.name, ([a0, a1, a2].take h.params.length).map wordToCanonVal)
        (wordsToStateEnv (match canonicalBehavior with | .transition t => t.states | _ => []) (readOutWordsAt standardFrame.outBase sf.mem 9))
        (if sf.getReg .x10 == 0#64 then .ok (wordToCanonVal (sf.getReg .x11)) else .reject (wordToCanonVal (sf.getReg .x11))) effs := by
  obtain ⟨sf, hsf, hpcF, hmF, hcF, hx10F, hx11F, hx12F⟩ := step_reject_epilogue sRej hpc hcode hx1
  have hPost : readOutWordsAt standardFrame.outBase sf.mem 9 = [s0, s1, s2, s3, s4, s5, s6, s7, s8] := by
    rw [hmF]; exact hOut
  have hEnvEq : wordsToStateEnv (match canonicalBehavior with | .transition t => t.states | _ => []) [s0, s1, s2, s3, s4, s5, s6, s7, s8] =
      mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8 := rfl
  have hBind : ∃ pEnv, bindParams h.params (([a0, a1, a2].take h.params.length).map wordToCanonVal) = some pEnv := by
    simp only [canonicalBehavior, List.mem_cons, List.not_mem_nil, or_false] at hIn
    rcases hIn with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨pEnv, hpEnv⟩ := hBind
  refine ⟨k + 4, sf, [], stepN_trans hPre hsf, hpcF, by rw [hcF]; exact hCost,
    by rw [hx12F]; decide,
    by have hx12z : (sf.getReg .x12).toNat = 0 := by rw [hx12F]; decide
       rw [hx12z]; rfl,
    by rw [hPost, hEnvEq]; exact hInv,
    ?_⟩
  rw [hPost, hEnvEq, hx10F, hx11F]
  refine ⟨h, hIn, rfl, pEnv, hpEnv, fun _ _ _ => rfl, hNotAcc pEnv hpEnv, rfl, rfl⟩

private theorem ne_zero_of_pos (w : Word) (h : 0 < w.toNat) : w ≠ 0#64 :=
  fun hz => by subst hz; simp at h

private theorem pos_of_ne_zero (w : Word) (h : w ≠ 0#64) : 0 < w.toNat := by
  cases Nat.eq_zero_or_pos w.toNat with
  | inl hz => exact absurd (BitVec.eq_of_toNat_eq (by simpa using hz)) h
  | inr hp => exact hp

private theorem add_toNat_no_overflow (a b : Word) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

/-! ### 4. Handler Proofs (`acquire`, `authorize`, `release`, `tick_clock`, `revalidate_epoch`) -/

private theorem prove_acquire
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 : Word)
    (eTape : Nat → Word) (soTape : Nat → SeedOpst)
    (hInv : (toTransitionContract canonicalBehavior).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8))
    (hDom : (toTransitionContract canonicalBehavior).dom (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
      ("acquire", [wordToCanonVal a0, wordToCanonVal a1, wordToCanonVal a2])) :
    let m0 := initMachineStateAtFrame standardFrame candidateWords
      [s0, s1, s2, s3, s4, s5, s6, s7, s8] (BitVec.ofNat 64 0) a0 a1 a2 eTape soTape
    let h := (match canonicalBehavior with | .transition t => t.handlers | _ => [])[0]'(by decide)
    ∃ steps sf effs,
      stepN steps m0 = some sf ∧
      sf.pc = standardFrame.haltAddr ∧
      sf.cost.le (candidateCostBound.eval 9) ∧
      (sf.getReg .x12).toNat ≤ CANON_MAX_EFFECTS_PER_STEP ∧
      rv64EffectsToCanon? h.emits (readEffectsAt standardFrame.effectBase sf.mem (sf.getReg .x12).toNat) = some effs ∧
      (toTransitionContract canonicalBehavior).inv (wordsToStateEnv (match canonicalBehavior with | .transition t => t.states | _ => []) (readOutWordsAt standardFrame.outBase sf.mem 9)) ∧
      (toTransitionContract canonicalBehavior).step (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
        ("acquire", [wordToCanonVal a0, wordToCanonVal a1, wordToCanonVal a2])
        (wordsToStateEnv (match canonicalBehavior with | .transition t => t.states | _ => []) (readOutWordsAt standardFrame.outBase sf.mem 9))
        (if sf.getReg .x10 == 0#64 then .ok (wordToCanonVal (sf.getReg .x11)) else .reject (wordToCanonVal (sf.getReg .x11))) effs := by
  intro m0 h
  have hLInv := inv_extract s0 s1 s2 s3 s4 s5 s6 s7 s8 hInv
  -- Extract domain facts: a0 > 0, a1 > 0, a1 <= 1_000_000, a2 > 0
  have ⟨ha0Pos, ha1Pos, ha1Le, ha2Pos⟩ : 0 < a0.toNat ∧ 0 < a1.toNat ∧ a1.toNat ≤ 1000000 ∧ 0 < a2.toNat := by
    rcases hDom with ⟨h', hh', hnm, pEnv, hpEnv, hdp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'
    rcases hh' with rfl | rfl | rfl | rfl | rfl <;> (try simp at hnm)
    simp [bindParams, wordToCanonVal] at hpEnv; subst hpEnv
    unfold evalProp at hdp
    simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, u64InRange] at hdp
    exact hdp
  have ha0Ne : a0 ≠ 0#64 := ne_zero_of_pos a0 ha0Pos
  have ha1Ne : a1 ≠ 0#64 := ne_zero_of_pos a1 ha1Pos
  have ha2Ne : a2 ≠ 0#64 := ne_zero_of_pos a2 ha2Pos
  obtain ⟨sp, hsp, hpcP, hcdP, hoP, hcsP, hx1P, hx12P, hx13P, hx14P, hx15P, hx16P, hx17P,
          hx18P, hx19P, hx20P, hx21P, hx22P, hx23P, hx24P, hx25P, hx26P, hx28P, hx29P, hx30P, hx31P⟩ :=
    step_prologue s0 s1 s2 s3 s4 s5 s6 s7 s8 (BitVec.ofNat 64 0) a0 a1 a2 eTape soTape
  -- Dispatch [24]: beq x12, x0, 36 (taken)
  obtain ⟨d0, hd0, hpc0, hcd0, hm0, hcs0, hr0⟩ :=
    exec_BEQ_taken sp 24 36 .x12 .x0 (BitVec.ofInt 13 48) hpcP hcdP rfl (by decide) (by decide) (by rw [hx12P]; simp [MachineState.getReg]) (by decide) (by decide)
  -- Domain guards [36..39]: all NOT taken
  obtain ⟨g0, hg0, hpc1, hcd1, hm1, hcs1, hr1⟩ :=
    exec_BEQ_not d0 36 .x13 .x0 (BitVec.ofInt 13 (-16)) hpc0 (by rw [hcd0, hcdP]) rfl (by decide) (by decide) (by rw [hr0, hx13P]; exact ha0Ne)
  obtain ⟨g1, hg1, hpc2, hcd2, hm2, hcs2, hr2⟩ :=
    exec_BEQ_not g0 37 .x14 .x0 (BitVec.ofInt 13 (-20)) hpc1 (by rw [hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by rw [hr1, hr0, hx14P]; exact ha1Ne)
  obtain ⟨g2, hg2, hpc3, hcd3, hm3, hcs3, hr3⟩ :=
    exec_BLTU_not g1 38 .x30 .x14 (BitVec.ofInt 13 (-24)) hpc2 (by rw [hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by simp [hr2, hr1, hr0, hx30P, hx14P]; exact ha1Le)
  obtain ⟨g3, hg3, hpc4, hcd4, hm4, hcs4, hr4⟩ :=
    exec_BEQ_not g2 39 .x15 .x0 (BitVec.ofInt 13 (-28)) hpc3 (by rw [hcd3, hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by rw [hr3, hr2, hr1, hr0, hx15P]; exact ha2Ne)
  have hPre4 : stepN 29 m0 = some g3 :=
    stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hsp hd0) hg0) hg1) hg2) hg3
  have hcdG3 : g3.code = loadWords CODE_BASE candidateWords := by rw [hcd4, hcd3, hcd2, hcd1, hcd0, hcdP]
  have hmG3 : g3.mem = sp.mem := by rw [hm4, hm3, hm2, hm1, hm0]
  have hrG3 : ∀ r, g3.getReg r = sp.getReg r := fun r => by rw [hr4, hr3, hr2, hr1, hr0]
  have hcsG3 : g3.cost = { alu := 6, mem := 18, branch := 5 } := by
    rw [hcs4, hcs3, hcs2, hcs1, hcs0, hcsP]; rfl
  -- Guard [40]: bne x25, x28, reject (authority_valid != 1)
  by_cases hAv : s7 = 1#64
  · obtain ⟨g4, hg4, hpc5, hcd5, hm5, hcs5, hr5⟩ :=
      exec_BNE_not g3 40 .x25 .x28 (BitVec.ofInt 13 (-32)) hpc4 hcdG3 rfl (by decide) (by decide) (by rw [hrG3, hrG3, hx25P, hx28P, hAv])
    -- Guard [41]: bne x15, x21, reject (clock_epoch != last_epoch)
    by_cases hEp : a2 = s3
    · obtain ⟨g5, hg5, hpc6, hcd6, hm6, hcs6, hr6⟩ :=
        exec_BNE_not g4 41 .x15 .x21 (BitVec.ofInt 13 (-36)) hpc5 (by rw [hcd5, hcdG3]) rfl (by decide) (by decide) (by rw [hr5, hr5, hrG3, hrG3, hx15P, hx21P, hEp])
      -- Guard [42]: bne x21, x22, reject (last_epoch != last_authorized_epoch) — holds by inv!
      have hAuthEq : s3 = s4 := (hLInv.av_auth hAv).symm
      obtain ⟨g6, hg6, hpc7, hcd7, hm7, hcs7, hr7⟩ :=
        exec_BNE_not g5 42 .x21 .x22 (BitVec.ofInt 13 (-40)) hpc6 (by rw [hcd6, hcd5, hcdG3]) rfl (by decide) (by decide) (by rw [hr6, hr6, hr5, hr5, hrG3, hrG3, hx21P, hx22P, hAuthEq])
      -- Guard [43]: bne x21, x23, reject (last_epoch != max_observed_epoch) — holds by inv!
      obtain ⟨g7, hg7, hpc8, hcd8, hm8, hcs8, hr8⟩ :=
        exec_BNE_not g6 43 .x21 .x23 (BitVec.ofInt 13 (-44)) hpc7 (by rw [hcd7, hcd6, hcd5, hcdG3]) rfl (by decide) (by decide) (by rw [hr7, hr7, hr6, hr6, hr5, hr5, hrG3, hrG3, hx21P, hx23P, hLInv.ep_max])
      have hPre8 : stepN 33 m0 = some g7 := stepN_trans (stepN_trans (stepN_trans (stepN_trans hPre4 hg4) hg5) hg6) hg7
      have hcdG7 : g7.code = loadWords CODE_BASE candidateWords := by rw [hcd8, hcd7, hcd6, hcd5, hcdG3]
      have hmG7 : g7.mem = sp.mem := by rw [hm8, hm7, hm6, hm5, hmG3]
      have hrG7 : ∀ r, g7.getReg r = sp.getReg r := fun r => by rw [hr8, hr7, hr6, hr5, hrG3]
      have hcsG7 : g7.cost = { alu := 6, mem := 18, branch := 9 } := by
        rw [hcs8, hcs7, hcs6, hcs5, hcsG3]; rfl
      -- Helper to finish acq_ok starting at pc = 48!
      have finish_acq : ∀ (sa : MachineState) (ka : Nat),
          stepN ka m0 = some sa →
          sa.pc = CODE_BASE + BitVec.ofNat 64 (4 * 48) →
          sa.code = loadWords CODE_BASE candidateWords →
          sa.mem = sp.mem →
          (∀ r, sa.getReg r = sp.getReg r) →
          (sa.cost + { alu := 4, mem := 8, branch := 1 }).le (candidateCostBound.eval 9) →
          (s0 = 0#64 ∨ s2.toNat ≤ s6.toNat ∨ s1 ≠ a2) →
          ∃ steps sf effs,
            stepN steps m0 = some sf ∧ sf.pc = standardFrame.haltAddr ∧
            sf.cost.le (candidateCostBound.eval 9) ∧
            (sf.getReg .x12).toNat ≤ CANON_MAX_EFFECTS_PER_STEP ∧
            rv64EffectsToCanon? h.emits (readEffectsAt standardFrame.effectBase sf.mem (sf.getReg .x12).toNat) = some effs ∧
            (toTransitionContract canonicalBehavior).inv (wordsToStateEnv (match canonicalBehavior with | .transition t => t.states | _ => []) (readOutWordsAt standardFrame.outBase sf.mem 9)) ∧
            (toTransitionContract canonicalBehavior).step (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
              ("acquire", [wordToCanonVal a0, wordToCanonVal a1, wordToCanonVal a2])
              (wordsToStateEnv (match canonicalBehavior with | .transition t => t.states | _ => []) (readOutWordsAt standardFrame.outBase sf.mem 9))
              (if sf.getReg .x10 == 0#64 then .ok (wordToCanonVal (sf.getReg .x11)) else .reject (wordToCanonVal (sf.getReg .x11))) effs := by
        intro sa ka hSa hpcA hcdA hmA hrA hcsA hSlotOk
        have hNoOv : s6.toNat + a1.toNat < 2 ^ 64 := by have := hLInv.tick_le; omega
        have hAddNat : (s6 + a1).toNat = s6.toNat + a1.toNat := add_toNat_no_overflow s6 a1 hNoOv
        obtain ⟨u0, hu0, hpU0, hcU0, hmU0, hcsU0, hrU0⟩ :=
          exec_ADD sa 48 .x5 .x24 .x14 (s6 + a1) hpcA hcdA rfl (by decide) (by decide) (by rw [hrA, hrA, hx24P, hx14P])
        obtain ⟨u1, hu1, hpU1, hcU1, hmU1, hoU1, hcsU1, hrU1⟩ :=
          exec_SD_out u0 49 .x13 0#12 [s0, s1, s2, s3, s4, s5, s6, s7, s8] 0 a0 hpU0 (by rw [hcU0, hcdA])
            (by simp [hrU0, hrA, hx16P]) (by simp [hrU0, hrA, hx13P]) rfl (by decide) (by decide) (by decide) (by decide) (by rw [hmU0, hmA]; exact hoP)
        obtain ⟨u2, hu2, hpU2, hcU2, hmU2, hoU2, hcsU2, hrU2⟩ :=
          exec_SD_out u1 50 .x15 8#12 _ 1 a2 hpU1 (by rw [hcU1, hcU0, hcdA])
            (by simp [hrU1, hrU0, hrA, hx16P]) (by simp [hrU1, hrU0, hrA, hx15P]) rfl (by decide) (by decide) (by decide) (by decide) hoU1
        obtain ⟨u3, hu3, hpU3, hcU3, hmU3, hoU3, hcsU3, hrU3⟩ :=
          exec_SD_out u2 51 .x5 16#12 _ 2 (s6 + a1) hpU2 (by rw [hcU2, hcU1, hcU0, hcdA])
            (by simp [hrU2, hrU1, hrU0, hrA, hx16P]) (by simp [hrU2, hrU1, hrU0]) rfl (by decide) (by decide) (by decide) (by decide) hoU2
        obtain ⟨u4, hu4, hpU4, hcU4, hmU4, hoU4, hcsU4, hrU4⟩ :=
          exec_SD_out u3 52 .x0 64#12 _ 8 0#64 hpU3 (by rw [hcU3, hcU2, hcU1, hcU0, hcdA])
            (by simp [hrU3, hrU2, hrU1, hrU0, hrA, hx16P]) (by simp) rfl (by decide) (by decide) (by decide) (by decide) hoU3
        have hoPost : OutSlots u4.mem [a0, a2, s6 + a1, s3, s4, s5, s6, s7, 0#64] := by simpa using hoU4
        obtain ⟨e0, he0, hpE0, hcE0, hoE0, hEff0, hcsE0, hrE0⟩ :=
          step_eff1 u4 53 [a0, a2, s6 + a1, s3, s4, s5, s6, s7, 0#64] .x13 .x15 .x14 a0 a2 a1
            hpU4 (by rw [hcU4, hcU3, hcU2, hcU1, hcU0, hcdA])
            (by simp [hrU4, hrU3, hrU2, hrU1, hrU0, hrA, hx17P])
            (by simp [hrU4, hrU3, hrU2, hrU1, hrU0, hrA, hx13P])
            (by simp [hrU4, hrU3, hrU2, hrU1, hrU0, hrA, hx15P])
            (by simp [hrU4, hrU3, hrU2, hrU1, hrU0, hrA, hx14P])
            hoPost rfl rfl rfl rfl (by decide)
        obtain ⟨sf, hsf, hpcF, hmF, hcsF, hx10F, hx11F, hx12F⟩ :=
          step_ok_epilogue e0 57 .x15 1#12 a2 hpE0 (by rw [hcE0, hcU4, hcU3, hcU2, hcU1, hcU0, hcdA])
            (by simp [hrE0, hrU4, hrU3, hrU2, hrU1, hrU0, hrA, hx1P])
            (by simp [hrE0, hrU4, hrU3, hrU2, hrU1, hrU0, hrA, hx15P])
            (by decide) rfl rfl rfl rfl (by decide)
        have hPostF : readOutWordsAt standardFrame.outBase sf.mem 9 = [a0, a2, s6 + a1, s3, s4, s5, s6, s7, 0#64] := by rw [hmF]; exact hoE0
        have hPostInv : LeaseInv a0 a2 (s6 + a1) s3 s4 s5 s6 s7 0#64 :=
          ⟨hLInv.ep_pos, hLInv.ep_max, hLInv.auth_le, hLInv.av_bin, hLInv.av_auth, hLInv.tick_le,
           fun hz => absurd hz ha0Ne,
           fun _ => ⟨ha2Pos, by rw [hAddNat]; have := hLInv.tick_le; omega⟩,
           Or.inl rfl⟩
        have hCostF : sf.cost.le (candidateCostBound.eval 9) := by
          have hEqC : sf.cost = sa.cost + { alu := 4, mem := 8, branch := 1 } := by
            rw [hcsF, hcsE0, hcsU4, hcsU3, hcsU2, hcsU1, hcsU0]
            cases sa.cost; rfl
          rw [hEqC]; exact hcsA
        refine ⟨_, sf, [("acquired", [.u64 a0.toNat, .u64 a2.toNat, .u64 a1.toNat])],
          stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hSa hu0) hu1) hu2) hu3) hu4) he0) hsf,
          hpcF, hCostF, by rw [hx12F]; decide,
          by have hx12v : (sf.getReg .x12).toNat = 1 := by rw [hx12F]; decide
             rw [hx12v, hmF, hEff0]; rfl,
          by rw [hPostF]; exact inv_make _ _ _ _ _ _ _ _ _ hPostInv,
          ?_⟩
        rw [hPostF, hx10F, hx11F]
        refine ⟨h, List.Mem.head _, rfl, [("holder_id", .u64 a0.toNat), ("ttl", .u64 a1.toNat), ("clock_epoch", .u64 a2.toNat)], rfl, ?_, ?_, ?_, ?_, ?_⟩
        · intro sf' hsf' hNotC; simp only [h, canonicalBehavior, List.getElem_cons_zero] at hsf' hNotC
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf' hNotC
          rcases hsf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> simp at hNotC
        · simp only [h, canonicalBehavior, List.getElem_cons_zero]; unfold evalProp
          rcases hSlotOk with hs0z | hExp | hEpNe
          · simp [hAv, hEp, hAuthEq, hs0z, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]; rw [← hAuthEq, hLInv.ep_max]
          · simp [hAv, hEp, hAuthEq, hExp, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]; rw [← hAuthEq, hLInv.ep_max]
          · have hEpNeNat : s1.toNat ≠ s4.toNat := fun he => hEpNe (BitVec.eq_of_toNat_eq (by rw [hEp, hAuthEq]; exact he))
            simp [hAv, hEp, hAuthEq, hEpNeNat, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]; rw [← hAuthEq, hLInv.ep_max]
        · rfl
        · simp only [h, canonicalBehavior, List.getElem_cons_zero]; unfold evalProp
          have hSumLt : s6.toNat + a1.toNat < 18446744073709551616 := by have := hLInv.tick_le; omega
          simp [hAddNat, hSumLt, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, mkEnv, envBind, envLookup, evalBinOp, evalValEq, u64InRange]
        · intro c hc; simp at hc
      -- Check slot availability [44..47]
      by_cases hs0z : s0 = 0#64
      · obtain ⟨g8, hg8, hpcA, hcdA, hmA, hcsA, hrA⟩ :=
          exec_BEQ_taken g7 44 48 .x18 .x0 (BitVec.ofInt 13 16) hpc8 hcdG7 rfl (by decide) (by decide) (by rw [hrG7, hx18P, hs0z]; rfl) (by decide) (by decide)
        exact finish_acq g8 34 (stepN_trans hPre8 hg8) hpcA (by rw [hcdA, hcdG7]) (by rw [hmA, hmG7]) (fun r => by rw [hrA, hrG7])
          (by rw [hcsA, hcsG7]; exact ⟨by decide, by decide, by decide, by decide⟩) (Or.inl hs0z)
      · obtain ⟨g8, hg8, hpc9, hcd9, hm9, hcs9, hr9⟩ :=
          exec_BEQ_not g7 44 .x18 .x0 (BitVec.ofInt 13 16) hpc8 hcdG7 rfl (by decide) (by decide) (by rw [hrG7, hx18P]; simpa [MachineState.getReg] using hs0z)
        by_cases hExp : s2.toNat ≤ s6.toNat
        · obtain ⟨g9, hg9, hpcA, hcdA, hmA, hcsA, hrA⟩ :=
            exec_BGEU_taken g8 45 48 .x24 .x20 (BitVec.ofInt 13 12) hpc9 (by rw [hcd9, hcdG7]) rfl (by decide) (by decide) (by rw [hr9, hr9, hrG7, hrG7, hx24P, hx20P]; exact hExp) (by decide) (by decide)
          exact finish_acq g9 35 (stepN_trans (stepN_trans hPre8 hg8) hg9) hpcA (by rw [hcdA, hcd9, hcdG7]) (by rw [hmA, hm9, hmG7]) (fun r => by rw [hrA, hr9, hrG7])
            (by rw [hcsA, hcs9, hcsG7]; exact ⟨by decide, by decide, by decide, by decide⟩) (Or.inr (Or.inl hExp))
        · obtain ⟨g9, hg9, hpc10, hcd10, hm10, hcs10, hr10⟩ :=
            exec_BGEU_not g8 45 .x24 .x20 (BitVec.ofInt 13 12) hpc9 (by rw [hcd9, hcdG7]) rfl (by decide) (by decide) (by rw [hr9, hr9, hrG7, hrG7, hx24P, hx20P]; omega)
          by_cases hEpNe : s1 ≠ a2
          · obtain ⟨g10, hg10, hpcA, hcdA, hmA, hcsA, hrA⟩ :=
              exec_BNE_taken g9 46 48 .x19 .x15 (BitVec.ofInt 13 8) hpc10 (by rw [hcd10, hcd9, hcdG7]) rfl (by decide) (by decide) (by rw [hr10, hr10, hr9, hr9, hrG7, hrG7, hx19P, hx15P]; exact hEpNe) (by decide) (by decide)
            exact finish_acq g10 36 (stepN_trans (stepN_trans (stepN_trans hPre8 hg8) hg9) hg10) hpcA (by rw [hcdA, hcd10, hcd9, hcdG7]) (by rw [hmA, hm10, hm9, hmG7]) (fun r => by rw [hrA, hr10, hr9, hrG7])
              (by rw [hcsA, hcs10, hcs9, hcsG7]; exact ⟨by decide, by decide, by decide, by decide⟩) (Or.inr (Or.inr hEpNe))
          · have hEpNe : s1 = a2 := Classical.byContradiction hEpNe
            obtain ⟨g10, hg10, hpc11, hcd11, hm11, hcs11, hr11⟩ :=
              exec_BNE_not g9 46 .x19 .x15 (BitVec.ofInt 13 8) hpc10 (by rw [hcd10, hcd9, hcdG7]) rfl (by decide) (by decide) (by rw [hr10, hr10, hr9, hr9, hrG7, hrG7, hx19P, hx15P, hEpNe])
            obtain ⟨gr, hgr, hpcR, hcdR, hmR, hcsR, hrR⟩ :=
              exec_BEQ_taken g10 47 32 .x0 .x0 (BitVec.ofInt 13 (-60)) hpc11 (by rw [hcd11, hcd10, hcd9, hcdG7]) rfl (by decide) (by decide) rfl (by decide) (by decide)
            have hs0NeNat : s0.toNat ≠ 0 := fun hz => hs0z (BitVec.eq_of_toNat_eq (by simpa using hz))
            exact close_reject_goal h (List.Mem.head _) s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 m0 gr _
              (stepN_trans (stepN_trans (stepN_trans (stepN_trans hPre8 hg8) hg9) hg10) hgr) hpcR
              (by rw [hcdR, hcd11, hcd10, hcd9, hcdG7]) (by rw [hrR, hr11, hr10, hr9, hrG7, hx1P])
              (by rw [hmR, hm11, hm10, hm9, hmG7]; exact hoP)
              (by rw [hcsR, hcs11, hcs10, hcs9, hcsG7]; exact ⟨by decide, by decide, by decide, by decide⟩)
              hInv (fun pEnv hpEnv hAcc => by
                simp only [h, canonicalBehavior, List.getElem_cons_zero] at hpEnv hAcc; simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.take, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
                unfold evalProp at hAcc
                simp [hs0NeNat, hEpNe, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc
                omega)
    · obtain ⟨gr, hgr, hpcR, hcdR, hmR, hcsR, hrR⟩ :=
        exec_BNE_taken g4 41 32 .x15 .x21 (BitVec.ofInt 13 (-36)) hpc5 (by rw [hcd5, hcdG3]) rfl (by decide) (by decide) (by rw [hr5, hr5, hrG3, hrG3, hx15P, hx21P]; exact hEp) (by decide) (by decide)
      have hEpNeNat : a2.toNat ≠ s3.toNat := fun he => hEp (BitVec.eq_of_toNat_eq he)
      exact close_reject_goal h (List.Mem.head _) s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 m0 gr _
        (stepN_trans (stepN_trans hPre4 hg4) hgr) hpcR (by rw [hcdR, hcd5, hcdG3]) (by rw [hrR, hr5, hrG3, hx1P])
        (by rw [hmR, hm5, hmG3]; exact hoP)
        (by rw [hcsR, hcs5, hcsG3]; exact ⟨by decide, by decide, by decide, by decide⟩)
        hInv (fun pEnv hpEnv hAcc => by
          simp only [h, canonicalBehavior, List.getElem_cons_zero] at hpEnv hAcc; simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.take, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
          unfold evalProp at hAcc
          simp [hEpNeNat, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
  · obtain ⟨gr, hgr, hpcR, hcdR, hmR, hcsR, hrR⟩ :=
      exec_BNE_taken g3 40 32 .x25 .x28 (BitVec.ofInt 13 (-32)) hpc4 hcdG3 rfl (by decide) (by decide) (by rw [hrG3, hrG3, hx25P, hx28P]; exact hAv) (by decide) (by decide)
    have hAvNeNat : s7.toNat ≠ 1 := fun he => hAv (BitVec.eq_of_toNat_eq (by simpa using he))
    exact close_reject_goal h (List.Mem.head _) s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 m0 gr _
      (stepN_trans hPre4 hgr) hpcR (by rw [hcdR, hcdG3]) (by rw [hrR, hrG3, hx1P])
      (by rw [hmR, hmG3]; exact hoP)
      (by rw [hcsR, hcsG3]; exact ⟨by decide, by decide, by decide, by decide⟩)
      hInv (fun pEnv hpEnv hAcc => by
        simp only [h, canonicalBehavior, List.getElem_cons_zero] at hpEnv hAcc; simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.take, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
        unfold evalProp at hAcc
        simp [hAvNeNat, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)

private theorem prove_authorize
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 : Word)
    (eTape : Nat → Word) (soTape : Nat → SeedOpst)
    (hInv : (toTransitionContract canonicalBehavior).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8))
    (hDom : (toTransitionContract canonicalBehavior).dom (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
      ("authorize", [wordToCanonVal a0, wordToCanonVal a1, wordToCanonVal a2])) :
    let m0 := initMachineStateAtFrame standardFrame candidateWords
      [s0, s1, s2, s3, s4, s5, s6, s7, s8] (BitVec.ofNat 64 1) a0 a1 a2 eTape soTape
    let h := (match canonicalBehavior with | .transition t => t.handlers | _ => [])[1]'(by decide)
    ∃ steps sf effs,
      stepN steps m0 = some sf ∧
      sf.pc = standardFrame.haltAddr ∧
      sf.cost.le (candidateCostBound.eval 9) ∧
      (sf.getReg .x12).toNat ≤ CANON_MAX_EFFECTS_PER_STEP ∧
      rv64EffectsToCanon? h.emits (readEffectsAt standardFrame.effectBase sf.mem (sf.getReg .x12).toNat) = some effs ∧
      (toTransitionContract canonicalBehavior).inv (wordsToStateEnv (match canonicalBehavior with | .transition t => t.states | _ => []) (readOutWordsAt standardFrame.outBase sf.mem 9)) ∧
      (toTransitionContract canonicalBehavior).step (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
        ("authorize", [wordToCanonVal a0, wordToCanonVal a1, wordToCanonVal a2])
        (wordsToStateEnv (match canonicalBehavior with | .transition t => t.states | _ => []) (readOutWordsAt standardFrame.outBase sf.mem 9))
        (if sf.getReg .x10 == 0#64 then .ok (wordToCanonVal (sf.getReg .x11)) else .reject (wordToCanonVal (sf.getReg .x11))) effs := by
  intro m0 h
  have hLInv := inv_extract s0 s1 s2 s3 s4 s5 s6 s7 s8 hInv
  have hIn : h ∈ (match canonicalBehavior with | .transition t => t.handlers | _ => []) := List.Mem.tail _ (List.Mem.head _)
  have ⟨ha0Pos, ha1Pos, ha2Le⟩ : 0 < a0.toNat ∧ 0 < a1.toNat ∧ a2.toNat ≤ 1000000000 := by
    rcases hDom with ⟨h', hh', hnm, pEnv, hpEnv, hdp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'
    rcases hh' with rfl | rfl | rfl | rfl | rfl <;> (try simp at hnm)
    simp [bindParams, wordToCanonVal] at hpEnv; subst hpEnv
    unfold evalProp at hdp
    simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, u64InRange] at hdp
    exact hdp
  have ha0Ne : a0 ≠ 0#64 := ne_zero_of_pos a0 ha0Pos
  have ha1Ne : a1 ≠ 0#64 := ne_zero_of_pos a1 ha1Pos
  obtain ⟨sp, hsp, hpcP, hcdP, hoP, hcsP, hx1P, hx12P, hx13P, hx14P, hx15P, hx16P, hx17P,
          hx18P, hx19P, hx20P, hx21P, hx22P, hx23P, hx24P, hx25P, hx26P, hx28P, hx29P, hx30P, hx31P⟩ :=
    step_prologue s0 s1 s2 s3 s4 s5 s6 s7 s8 (BitVec.ofNat 64 1) a0 a1 a2 eTape soTape
  -- Dispatch [24..25] -> 61
  obtain ⟨d0, hd0, hpc0, hcd0, hm0, hcs0, hr0⟩ :=
    exec_BEQ_not sp 24 .x12 .x0 (BitVec.ofInt 13 48) hpcP hcdP rfl (by decide) (by decide) (by rw [hx12P]; simp [MachineState.getReg])
  obtain ⟨d1, hd1, hpc1, hcd1, hm1, hcs1, hr1⟩ :=
    exec_BEQ_taken d0 25 61 .x12 .x28 (BitVec.ofInt 13 144) hpc0 (by rw [hcd0, hcdP]) rfl (by decide) (by decide) (by simp [hr0, hx12P, hx28P]) (by decide) (by decide)
  -- Domain guards [61..63]: not taken
  obtain ⟨g0, hg0, hpc2, hcd2, hm2, hcs2, hr2⟩ :=
    exec_BEQ_not d1 61 .x13 .x0 (BitVec.ofInt 13 (-116)) hpc1 (by rw [hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by rw [hr1, hr0, hx13P]; exact ha0Ne)
  obtain ⟨g1, hg1, hpc3, hcd3, hm3, hcs3, hr3⟩ :=
    exec_BEQ_not g0 62 .x14 .x0 (BitVec.ofInt 13 (-120)) hpc2 (by rw [hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by rw [hr2, hr1, hr0, hx14P]; exact ha1Ne)
  obtain ⟨g2, hg2, hpc4, hcd4, hm4, hcs4, hr4⟩ :=
    exec_BLTU_not g1 63 .x31 .x15 (BitVec.ofInt 13 (-124)) hpc3 (by rw [hcd3, hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by simp [hr3, hr2, hr1, hr0, hx31P, hx15P]; exact ha2Le)
  have hPre : stepN 29 m0 = some g2 := stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hsp hd0) hd1) hg0) hg1) hg2
  have hcdG : g2.code = loadWords CODE_BASE candidateWords := by rw [hcd4, hcd3, hcd2, hcd1, hcd0, hcdP]
  have hmG : g2.mem = sp.mem := by rw [hm4, hm3, hm2, hm1, hm0]
  have hrG : ∀ r, g2.getReg r = sp.getReg r := fun r => by rw [hr4, hr3, hr2, hr1, hr0]
  have hcsG : g2.cost = { alu := 6, mem := 18, branch := 5 } := by rw [hcs4, hcs3, hcs2, hcs1, hcs0, hcsP]; rfl
  by_cases hAv : s7 = 1#64
  · obtain ⟨g3, hg3, hpc5, hcd5, hm5, hcs5, hr5⟩ :=
      exec_BNE_not g2 64 .x25 .x28 (BitVec.ofInt 13 (-128)) hpc4 hcdG rfl (by decide) (by decide) (by rw [hrG, hrG, hx25P, hx28P, hAv])
    by_cases hEp : a1 = s3
    · obtain ⟨g4, hg4, hpc6, hcd6, hm6, hcs6, hr6⟩ :=
        exec_BNE_not g3 65 .x14 .x21 (BitVec.ofInt 13 (-132)) hpc5 (by rw [hcd5, hcdG]) rfl (by decide) (by decide) (by rw [hr5, hr5, hrG, hrG, hx14P, hx21P, hEp])
      have hAuthEq : s3 = s4 := (hLInv.av_auth hAv).symm
      obtain ⟨g5, hg5, hpc7, hcd7, hm7, hcs7, hr7⟩ :=
        exec_BNE_not g4 66 .x21 .x22 (BitVec.ofInt 13 (-136)) hpc6 (by rw [hcd6, hcd5, hcdG]) rfl (by decide) (by decide) (by rw [hr6, hr6, hr5, hr5, hrG, hrG, hx21P, hx22P, hAuthEq])
      obtain ⟨g6, hg6, hpc8, hcd8, hm8, hcs8, hr8⟩ :=
        exec_BNE_not g5 67 .x21 .x23 (BitVec.ofInt 13 (-140)) hpc7 (by rw [hcd7, hcd6, hcd5, hcdG]) rfl (by decide) (by decide) (by rw [hr7, hr7, hr6, hr6, hr5, hr5, hrG, hrG, hx21P, hx23P, hLInv.ep_max])
      have hPre8 : stepN 33 m0 = some g6 := stepN_trans (stepN_trans (stepN_trans (stepN_trans hPre hg3) hg4) hg5) hg6
      have hcd8' : g6.code = loadWords CODE_BASE candidateWords := by rw [hcd8, hcd7, hcd6, hcd5, hcdG]
      have hm8' : g6.mem = sp.mem := by rw [hm8, hm7, hm6, hm5, hmG]
      have hr8' : ∀ r, g6.getReg r = sp.getReg r := fun r => by rw [hr8, hr7, hr6, hr5, hrG]
      have hcs8' : g6.cost = { alu := 6, mem := 18, branch := 9 } := by rw [hcs8, hcs7, hcs6, hcs5, hcsG]; rfl
      by_cases hTkGe : s6.toNat ≤ a2.toNat
      · obtain ⟨g7, hg7, hpc9, hcd9, hm9, hcs9, hr9⟩ :=
          exec_BLTU_not g6 68 .x15 .x24 (BitVec.ofInt 13 (-144)) hpc8 hcd8' rfl (by decide) (by decide) (by rw [hr8', hr8', hx15P, hx24P]; exact hTkGe)
        by_cases hHld : s0 = a0
        · obtain ⟨g8, hg8, hpc10, hcd10, hm10, hcs10, hr10⟩ :=
            exec_BNE_not g7 69 .x18 .x13 (BitVec.ofInt 13 (-148)) hpc9 (by rw [hcd9, hcd8']) rfl (by decide) (by decide) (by rw [hr9, hr9, hr8', hr8', hx18P, hx13P, hHld])
          by_cases hLep : s1 = a1
          · obtain ⟨g9, hg9, hpc11, hcd11, hm11, hcs11, hr11⟩ :=
              exec_BNE_not g8 70 .x19 .x14 (BitVec.ofInt 13 (-152)) hpc10 (by rw [hcd10, hcd9, hcd8']) rfl (by decide) (by decide) (by rw [hr10, hr10, hr9, hr9, hr8', hr8', hx19P, hx14P, hLep])
            by_cases hLtExp : a2.toNat < s2.toNat
            · obtain ⟨g10, hg10, hpc12, hcd12, hm12, hcs12, hr12⟩ :=
                exec_BGEU_not g9 71 .x15 .x20 (BitVec.ofInt 13 (-156)) hpc11 (by rw [hcd11, hcd10, hcd9, hcd8']) rfl (by decide) (by decide) (by rw [hr11, hr11, hr10, hr10, hr9, hr9, hr8', hr8', hx15P, hx20P]; exact hLtExp)
              obtain ⟨u0, hu0, hpU0, hcU0, hmU0, hoU0, hcsU0, hrU0⟩ :=
                exec_SD_out g10 72 .x15 48#12 [s0, s1, s2, s3, s4, s5, s6, s7, s8] 6 a2 hpc12 (by rw [hcd12, hcd11, hcd10, hcd9, hcd8'])
                  (by rw [hr12, hr11, hr10, hr9, hr8', hx16P]) (by rw [hr12, hr11, hr10, hr9, hr8', hx15P]) rfl (by decide) (by decide) (by decide) (by decide)
                  (by rw [hm12, hm11, hm10, hm9, hm8']; exact hoP)
              obtain ⟨sf, hsf, hpcF, hmF, hcsF, hx10F, hx11F, hx12F⟩ :=
                step_ok_epilogue u0 73 .x14 0#12 a1 hpU0 (by rw [hcU0, hcd12, hcd11, hcd10, hcd9, hcd8'])
                  (by rw [hrU0, hr12, hr11, hr10, hr9, hr8', hx1P])
                  (by rw [hrU0, hr12, hr11, hr10, hr9, hr8', hx14P])
                  (by decide) rfl rfl rfl rfl (by decide)
              have hPostF : readOutWordsAt standardFrame.outBase sf.mem 9 = [s0, s1, s2, s3, s4, s5, a2, s7, s8] := by rw [hmF]; simpa [OutSlots] using hoU0
              have hPostInv : LeaseInv s0 s1 s2 s3 s4 s5 a2 s7 s8 :=
                ⟨hLInv.ep_pos, hLInv.ep_max, hLInv.auth_le, hLInv.av_bin, hLInv.av_auth, ha2Le, hLInv.free_clean, hLInv.held_ok, hLInv.notif_bin⟩
              refine ⟨_, sf, [], stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hPre8 hg7) hg8) hg9) hg10) hu0) hsf,
                hpcF,
                by rw [hcsF, hcsU0, hcs12, hcs11, hcs10, hcs9, hcs8']; exact ⟨by decide, by decide, by decide, by decide⟩,
                by rw [hx12F]; decide,
                by have hx12v : (sf.getReg .x12).toNat = 0 := by rw [hx12F]; decide
                   rw [hx12v]; rfl,
                by rw [hPostF]; exact inv_make _ _ _ _ _ _ _ _ _ hPostInv,
                ?_⟩
              rw [hPostF, hx10F, hx11F]
              refine ⟨h, hIn, rfl, [("holder_id", .u64 a0.toNat), ("req_epoch", .u64 a1.toNat), ("clock_tick", .u64 a2.toNat)], rfl, ?_, ?_, rfl, ?_, ?_⟩
              · intro sf' hsf' hNotC; simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hsf' hNotC
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf' hNotC
                rcases hsf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> simp at hNotC
              · simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ]; unfold evalProp
                simp [hAv, hEp, hAuthEq, hTkGe, hHld, hLep, hLtExp, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]; rw [← hAuthEq, hLInv.ep_max]
              · simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ]; unfold evalProp
                simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, mkEnv, envBind, envLookup, evalBinOp, evalValEq]
              · intro c hc; simp at hc
            · obtain ⟨gr, hgr, hpcR, hcdR, hmR, hcsR, hrR⟩ :=
                exec_BGEU_taken g9 71 32 .x15 .x20 (BitVec.ofInt 13 (-156)) hpc11 (by rw [hcd11, hcd10, hcd9, hcd8']) rfl (by decide) (by decide) (by rw [hr11, hr11, hr10, hr10, hr9, hr9, hr8', hr8', hx15P, hx20P]; omega) (by decide) (by decide)
              exact close_reject_goal h hIn s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 m0 gr _
                (stepN_trans (stepN_trans (stepN_trans (stepN_trans hPre8 hg7) hg8) hg9) hgr) hpcR (by rw [hcdR, hcd11, hcd10, hcd9, hcd8'])
                (by rw [hrR, hr11, hr10, hr9, hr8', hx1P]) (by rw [hmR, hm11, hm10, hm9, hm8']; exact hoP)
                (by rw [hcsR, hcs11, hcs10, hcs9, hcs8']; exact ⟨by decide, by decide, by decide, by decide⟩)
                hInv (fun pEnv hpEnv hAcc => by
                  simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc; simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.take, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
                  unfold evalProp at hAcc
                  simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc
                  omega)
          · obtain ⟨gr, hgr, hpcR, hcdR, hmR, hcsR, hrR⟩ :=
              exec_BNE_taken g8 70 32 .x19 .x14 (BitVec.ofInt 13 (-152)) hpc10 (by rw [hcd10, hcd9, hcd8']) rfl (by decide) (by decide) (by rw [hr10, hr10, hr9, hr9, hr8', hr8', hx19P, hx14P]; exact hLep) (by decide) (by decide)
            have hNe : s1.toNat ≠ a1.toNat := fun he => hLep (BitVec.eq_of_toNat_eq he)
            exact close_reject_goal h hIn s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 m0 gr _
              (stepN_trans (stepN_trans (stepN_trans hPre8 hg7) hg8) hgr) hpcR (by rw [hcdR, hcd10, hcd9, hcd8'])
              (by rw [hrR, hr10, hr9, hr8', hx1P]) (by rw [hmR, hm10, hm9, hm8']; exact hoP)
              (by rw [hcsR, hcs10, hcs9, hcs8']; exact ⟨by decide, by decide, by decide, by decide⟩)
              hInv (fun pEnv hpEnv hAcc => by
                simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc; simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.take, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
                unfold evalProp at hAcc
                simp [hNe, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
        · obtain ⟨gr, hgr, hpcR, hcdR, hmR, hcsR, hrR⟩ :=
            exec_BNE_taken g7 69 32 .x18 .x13 (BitVec.ofInt 13 (-148)) hpc9 (by rw [hcd9, hcd8']) rfl (by decide) (by decide) (by rw [hr9, hr9, hr8', hr8', hx18P, hx13P]; exact hHld) (by decide) (by decide)
          have hNe : s0.toNat ≠ a0.toNat := fun he => hHld (BitVec.eq_of_toNat_eq he)
          exact close_reject_goal h hIn s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 m0 gr _
            (stepN_trans (stepN_trans hPre8 hg7) hgr) hpcR (by rw [hcdR, hcd9, hcd8'])
            (by rw [hrR, hr9, hr8', hx1P]) (by rw [hmR, hm9, hm8']; exact hoP)
            (by rw [hcsR, hcs9, hcs8']; exact ⟨by decide, by decide, by decide, by decide⟩)
            hInv (fun pEnv hpEnv hAcc => by
              simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc; simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.take, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
              unfold evalProp at hAcc
              simp [hNe, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
      · obtain ⟨gr, hgr, hpcR, hcdR, hmR, hcsR, hrR⟩ :=
          exec_BLTU_taken g6 68 32 .x15 .x24 (BitVec.ofInt 13 (-144)) hpc8 hcd8' rfl (by decide) (by decide) (by rw [hr8', hr8', hx15P, hx24P]; omega) (by decide) (by decide)
        exact close_reject_goal h hIn s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 m0 gr _
          (stepN_trans hPre8 hgr) hpcR (by rw [hcdR, hcd8'])
          (by rw [hrR, hr8', hx1P]) (by rw [hmR, hm8']; exact hoP)
          (by rw [hcsR, hcs8']; exact ⟨by decide, by decide, by decide, by decide⟩)
          hInv (fun pEnv hpEnv hAcc => by
            simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc; simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.take, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
            unfold evalProp at hAcc
            simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc
            omega)
    · obtain ⟨gr, hgr, hpcR, hcdR, hmR, hcsR, hrR⟩ :=
        exec_BNE_taken g3 65 32 .x14 .x21 (BitVec.ofInt 13 (-132)) hpc5 (by rw [hcd5, hcdG]) rfl (by decide) (by decide) (by rw [hr5, hr5, hrG, hrG, hx14P, hx21P]; exact hEp) (by decide) (by decide)
      have hNe : a1.toNat ≠ s3.toNat := fun he => hEp (BitVec.eq_of_toNat_eq he)
      exact close_reject_goal h hIn s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 m0 gr _
        (stepN_trans (stepN_trans hPre hg3) hgr) hpcR (by rw [hcdR, hcd5, hcdG])
        (by rw [hrR, hr5, hrG, hx1P]) (by rw [hmR, hm5, hmG]; exact hoP)
        (by rw [hcsR, hcs5, hcsG]; exact ⟨by decide, by decide, by decide, by decide⟩)
        hInv (fun pEnv hpEnv hAcc => by
          simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc; simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.take, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
          unfold evalProp at hAcc
          simp [hNe, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
  · obtain ⟨gr, hgr, hpcR, hcdR, hmR, hcsR, hrR⟩ :=
      exec_BNE_taken g2 64 32 .x25 .x28 (BitVec.ofInt 13 (-128)) hpc4 hcdG rfl (by decide) (by decide) (by rw [hrG, hrG, hx25P, hx28P]; exact hAv) (by decide) (by decide)
    have hNe : s7.toNat ≠ 1 := fun he => hAv (BitVec.eq_of_toNat_eq (by simpa using he))
    exact close_reject_goal h hIn s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 m0 gr _
      (stepN_trans hPre hgr) hpcR (by rw [hcdR, hcdG])
      (by rw [hrR, hrG, hx1P]) (by rw [hmR, hmG]; exact hoP)
      (by rw [hcsR, hcsG]; exact ⟨by decide, by decide, by decide, by decide⟩)
      hInv (fun pEnv hpEnv hAcc => by
        simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc; simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.take, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
        unfold evalProp at hAcc
        simp [hNe, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)

private theorem prove_release
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 : Word)
    (eTape : Nat → Word) (soTape : Nat → SeedOpst)
    (hInv : (toTransitionContract canonicalBehavior).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8))
    (hDom : (toTransitionContract canonicalBehavior).dom (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
      ("release", [wordToCanonVal a0, wordToCanonVal a1])) :
    let m0 := initMachineStateAtFrame standardFrame candidateWords
      [s0, s1, s2, s3, s4, s5, s6, s7, s8] (BitVec.ofNat 64 2) a0 a1 a2 eTape soTape
    let h := (match canonicalBehavior with | .transition t => t.handlers | _ => [])[2]'(by decide)
    ∃ steps sf effs,
      stepN steps m0 = some sf ∧
      sf.pc = standardFrame.haltAddr ∧
      sf.cost.le (candidateCostBound.eval 9) ∧
      (sf.getReg .x12).toNat ≤ CANON_MAX_EFFECTS_PER_STEP ∧
      rv64EffectsToCanon? h.emits (readEffectsAt standardFrame.effectBase sf.mem (sf.getReg .x12).toNat) = some effs ∧
      (toTransitionContract canonicalBehavior).inv (wordsToStateEnv (match canonicalBehavior with | .transition t => t.states | _ => []) (readOutWordsAt standardFrame.outBase sf.mem 9)) ∧
      (toTransitionContract canonicalBehavior).step (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
        ("release", [wordToCanonVal a0, wordToCanonVal a1])
        (wordsToStateEnv (match canonicalBehavior with | .transition t => t.states | _ => []) (readOutWordsAt standardFrame.outBase sf.mem 9))
        (if sf.getReg .x10 == 0#64 then .ok (wordToCanonVal (sf.getReg .x11)) else .reject (wordToCanonVal (sf.getReg .x11))) effs := by
  intro m0 h
  have hLInv := inv_extract s0 s1 s2 s3 s4 s5 s6 s7 s8 hInv
  have hIn : h ∈ (match canonicalBehavior with | .transition t => t.handlers | _ => []) :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  have ⟨ha0Pos, ha1Pos⟩ : 0 < a0.toNat ∧ 0 < a1.toNat := by
    rcases hDom with ⟨h', hh', hnm, pEnv, hpEnv, hdp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'
    rcases hh' with rfl | rfl | rfl | rfl | rfl <;> (try simp at hnm)
    simp [bindParams, wordToCanonVal] at hpEnv; subst hpEnv
    unfold evalProp at hdp
    simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, u64InRange] at hdp
    exact hdp
  have ha0Ne : a0 ≠ 0#64 := ne_zero_of_pos a0 ha0Pos
  have ha1Ne : a1 ≠ 0#64 := ne_zero_of_pos a1 ha1Pos
  obtain ⟨sp, hsp, hpcP, hcdP, hoP, hcsP, hx1P, hx12P, hx13P, hx14P, hx15P, hx16P, hx17P,
          hx18P, hx19P, hx20P, hx21P, hx22P, hx23P, hx24P, hx25P, hx26P, hx28P, hx29P, hx30P, hx31P⟩ :=
    step_prologue s0 s1 s2 s3 s4 s5 s6 s7 s8 (BitVec.ofNat 64 2) a0 a1 a2 eTape soTape
  -- Dispatch [24..27] -> 77
  obtain ⟨d0, hd0, hpc0, hcd0, hm0, hcs0, hr0⟩ :=
    exec_BEQ_not sp 24 .x12 .x0 (BitVec.ofInt 13 48) hpcP hcdP rfl (by decide) (by decide) (by rw [hx12P]; simp [MachineState.getReg])
  obtain ⟨d1, hd1, hpc1, hcd1, hm1, hcs1, hr1⟩ :=
    exec_BEQ_not d0 25 .x12 .x28 (BitVec.ofInt 13 144) hpc0 (by rw [hcd0, hcdP]) rfl (by decide) (by decide) (by simp [hr0, hx12P, hx28P])
  obtain ⟨d2, hd2, hpc2, hcd2, hm2, hcs2, hr2⟩ :=
    exec_ADDI d1 26 .x5 .x0 2#12 2#64 hpc1 (by rw [hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by simp)
  obtain ⟨d3, hd3, hpc3, hcd3, hm3, hcs3, hr3⟩ :=
    exec_BEQ_taken d2 27 77 .x12 .x5 (BitVec.ofInt 13 200) hpc2 (by rw [hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by simp [hr2, hr1, hr0, hx12P]) (by decide) (by decide)
  -- Domain guards [77..78]
  obtain ⟨g0, hg0, hpc4, hcd4, hm4, hcs4, hr4⟩ :=
    exec_BEQ_not d3 77 .x13 .x0 (BitVec.ofInt 13 (-180)) hpc3 (by rw [hcd3, hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by simp [hr3, hr2, hr1, hr0, hx13P]; exact ha0Ne)
  obtain ⟨g1, hg1, hpc5, hcd5, hm5, hcs5, hr5⟩ :=
    exec_BEQ_not g0 78 .x14 .x0 (BitVec.ofInt 13 (-184)) hpc4 (by rw [hcd4, hcd3, hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by simp [hr4, hr3, hr2, hr1, hr0, hx14P]; exact ha1Ne)
  have hPre : stepN 30 m0 = some g1 := stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hsp hd0) hd1) hd2) hd3) hg0) hg1
  have hcdG : g1.code = loadWords CODE_BASE candidateWords := by rw [hcd5, hcd4, hcd3, hcd2, hcd1, hcd0, hcdP]
  have hmG : g1.mem = sp.mem := by rw [hm5, hm4, hm3, hm2, hm1, hm0]
  have hrG : ∀ r, r ≠ .x5 → g1.getReg r = sp.getReg r := fun r hr5ne => by simp [hr5, hr4, hr3, hr2, hr1, hr0, hr5ne]
  have hcsG : g1.cost = { alu := 7, mem := 18, branch := 5 } := by rw [hcs5, hcs4, hcs3, hcs2, hcs1, hcs0, hcsP]; rfl
  by_cases hAv : s7 = 1#64
  · obtain ⟨g2, hg2, hpc6, hcd6, hm6, hcs6, hr6⟩ :=
      exec_BNE_not g1 79 .x25 .x28 (BitVec.ofInt 13 (-188)) hpc5 hcdG rfl (by decide) (by decide)
        (by rw [hrG .x25 (by decide), hrG .x28 (by decide), hx25P, hx28P, hAv])
    by_cases hHld : s0 = a0
    · obtain ⟨g3, hg3, hpc7, hcd7, hm7, hcs7, hr7⟩ :=
        exec_BNE_not g2 80 .x18 .x13 (BitVec.ofInt 13 (-192)) hpc6 (by rw [hcd6, hcdG]) rfl (by decide) (by decide)
          (by rw [hr6, hr6, hrG .x18 (by decide), hrG .x13 (by decide), hx18P, hx13P, hHld])
      have hAuthEq : s3 = s4 := (hLInv.av_auth hAv).symm
      obtain ⟨g4, hg4, hpc8, hcd8, hm8, hcs8, hr8⟩ :=
        exec_BNE_not g3 81 .x21 .x22 (BitVec.ofInt 13 (-196)) hpc7 (by rw [hcd7, hcd6, hcdG]) rfl (by decide) (by decide)
          (by rw [hr7, hr7, hr6, hr6, hrG .x21 (by decide), hrG .x22 (by decide), hx21P, hx22P, hAuthEq])
      by_cases hLep : s1 = a1
      · obtain ⟨g5, hg5, hpc9, hcd9, hm9, hcs9, hr9⟩ :=
          exec_BNE_not g4 82 .x19 .x14 (BitVec.ofInt 13 (-200)) hpc8 (by rw [hcd8, hcd7, hcd6, hcdG]) rfl (by decide) (by decide)
            (by rw [hr8, hr8, hr7, hr7, hr6, hr6, hrG .x19 (by decide), hrG .x14 (by decide), hx19P, hx14P, hLep])
        by_cases hEp : a1 = s3
        · obtain ⟨g6, hg6, hpc10, hcd10, hm10, hcs10, hr10⟩ :=
            exec_BNE_not g5 83 .x14 .x21 (BitVec.ofInt 13 (-204)) hpc9 (by rw [hcd9, hcd8, hcd7, hcd6, hcdG]) rfl (by decide) (by decide)
              (by rw [hr9, hr9, hr8, hr8, hr7, hr7, hr6, hr6, hrG .x14 (by decide), hrG .x21 (by decide), hx14P, hx21P, hEp])
          have hPre10 : stepN 35 m0 = some g6 := stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hPre hg2) hg3) hg4) hg5) hg6
          have hcd10' : g6.code = loadWords CODE_BASE candidateWords := by rw [hcd10, hcd9, hcd8, hcd7, hcd6, hcdG]
          have hr10' : ∀ r, r ≠ .x5 → g6.getReg r = sp.getReg r := fun r hne => by rw [hr10, hr9, hr8, hr7, hr6, hrG r hne]
          obtain ⟨u0, hu0, hpU0, hcU0, hmU0, hoU0, hcsU0, hrU0⟩ :=
            exec_SD_out g6 84 .x0 0#12 [s0, s1, s2, s3, s4, s5, s6, s7, s8] 0 0#64 hpc10 hcd10'
              (by rw [hr10' .x16 (by decide), hx16P]) (by simp) rfl (by decide) (by decide) (by decide) (by decide)
              (by rw [hm10, hm9, hm8, hm7, hm6, hmG]; exact hoP)
          obtain ⟨u1, hu1, hpU1, hcU1, hmU1, hoU1, hcsU1, hrU1⟩ :=
            exec_SD_out u0 85 .x0 8#12 _ 1 0#64 hpU0 (by rw [hcU0, hcd10'])
              (by rw [hrU0, hr10' .x16 (by decide), hx16P]) (by simp) rfl (by decide) (by decide) (by decide) (by decide) hoU0
          obtain ⟨u2, hu2, hpU2, hcU2, hmU2, hoU2, hcsU2, hrU2⟩ :=
            exec_SD_out u1 86 .x0 16#12 _ 2 0#64 hpU1 (by rw [hcU1, hcU0, hcd10'])
              (by rw [hrU1, hrU0, hr10' .x16 (by decide), hx16P]) (by simp) rfl (by decide) (by decide) (by decide) (by decide) hoU1
          obtain ⟨u3, hu3, hpU3, hcU3, hmU3, hoU3, hcsU3, hrU3⟩ :=
            exec_SD_out u2 87 .x0 64#12 _ 8 0#64 hpU2 (by rw [hcU2, hcU1, hcU0, hcd10'])
              (by rw [hrU2, hrU1, hrU0, hr10' .x16 (by decide), hx16P]) (by simp) rfl (by decide) (by decide) (by decide) (by decide) hoU2
          have hoPost : OutSlots u3.mem [0#64, 0#64, 0#64, s3, s4, s5, s6, s7, 0#64] := by simpa using hoU3
          obtain ⟨e0, he0, hpE0, hcE0, hoE0, hEff0, hcsE0, hrE0⟩ :=
            step_eff1 u3 88 [0#64, 0#64, 0#64, s3, s4, s5, s6, s7, 0#64] .x13 .x14 .x0 a0 a1 0#64
              hpU3 (by rw [hcU3, hcU2, hcU1, hcU0, hcd10'])
              (by rw [hrU3, hrU2, hrU1, hrU0, hr10' .x17 (by decide), hx17P])
              (by rw [hrU3, hrU2, hrU1, hrU0, hr10' .x13 (by decide), hx13P])
              (by rw [hrU3, hrU2, hrU1, hrU0, hr10' .x14 (by decide), hx14P])
              (by simp)
              hoPost rfl rfl rfl rfl (by decide)
          obtain ⟨sf, hsf, hpcF, hmF, hcsF, hx10F, hx11F, hx12F⟩ :=
            step_ok_epilogue e0 92 .x14 1#12 a1 hpE0 (by rw [hcE0, hcU3, hcU2, hcU1, hcU0, hcd10'])
              (by rw [hrE0, hrU3, hrU2, hrU1, hrU0, hr10' .x1 (by decide), hx1P])
              (by rw [hrE0, hrU3, hrU2, hrU1, hrU0, hr10' .x14 (by decide), hx14P])
              (by decide) rfl rfl rfl rfl (by decide)
          have hPostF : readOutWordsAt standardFrame.outBase sf.mem 9 = [0#64, 0#64, 0#64, s3, s4, s5, s6, s7, 0#64] := by rw [hmF]; exact hoE0
          have hPostInv : LeaseInv 0#64 0#64 0#64 s3 s4 s5 s6 s7 0#64 :=
            ⟨hLInv.ep_pos, hLInv.ep_max, hLInv.auth_le, hLInv.av_bin, hLInv.av_auth, hLInv.tick_le,
             fun _ => ⟨rfl, rfl⟩, fun hz => by simp at hz, Or.inl rfl⟩
          refine ⟨_, sf, [("released", [.u64 a0.toNat, .u64 a1.toNat])],
            stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hPre10 hu0) hu1) hu2) hu3) he0) hsf,
            hpcF,
            by rw [hcsF, hcsE0, hcsU3, hcsU2, hcsU1, hcsU0, hcs10, hcs9, hcs8, hcs7, hcs6, hcsG]; exact ⟨by decide, by decide, by decide, by decide⟩,
            by rw [hx12F]; decide,
            by have hx12v : (sf.getReg .x12).toNat = 1 := by rw [hx12F]; decide
               rw [hx12v, hmF, hEff0]; rfl,
            by rw [hPostF]; exact inv_make _ _ _ _ _ _ _ _ _ hPostInv,
            ?_⟩
          rw [hPostF, hx10F, hx11F]
          refine ⟨h, hIn, rfl, [("holder_id", .u64 a0.toNat), ("req_epoch", .u64 a1.toNat)], rfl, ?_, ?_, rfl, ?_, ?_⟩
          · intro sf' hsf' hNotC; simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hsf' hNotC
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf' hNotC
            rcases hsf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> simp at hNotC
          · simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ]; unfold evalProp
            simp [hAv, hHld, hAuthEq, hLep, hEp, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
          · simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ]; unfold evalProp
            simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, mkEnv, envBind, envLookup, evalBinOp, evalValEq, u64InRange]
          · intro c hc; simp at hc
        · obtain ⟨gr, hgr, hpcR, hcdR, hmR, hcsR, hrR⟩ :=
            exec_BNE_taken g5 83 32 .x14 .x21 (BitVec.ofInt 13 (-204)) hpc9 (by rw [hcd9, hcd8, hcd7, hcd6, hcdG]) rfl (by decide) (by decide)
              (by rw [hr9, hr9, hr8, hr8, hr7, hr7, hr6, hr6, hrG .x14 (by decide), hrG .x21 (by decide), hx14P, hx21P]; exact hEp) (by decide) (by decide)
          have hNe : a1.toNat ≠ s3.toNat := fun he => hEp (BitVec.eq_of_toNat_eq he)
          exact close_reject_goal h hIn s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 m0 gr _
            (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hPre hg2) hg3) hg4) hg5) hgr) hpcR (by rw [hcdR, hcd9, hcd8, hcd7, hcd6, hcdG])
            (by rw [hrR, hr9, hr8, hr7, hr6, hrG .x1 (by decide), hx1P]) (by rw [hmR, hm9, hm8, hm7, hm6, hmG]; exact hoP)
            (by rw [hcsR, hcs9, hcs8, hcs7, hcs6, hcsG]; exact ⟨by decide, by decide, by decide, by decide⟩)
            hInv (fun pEnv hpEnv hAcc => by
              simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc; simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.take, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
              unfold evalProp at hAcc
              simp [hNe, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
      · obtain ⟨gr, hgr, hpcR, hcdR, hmR, hcsR, hrR⟩ :=
          exec_BNE_taken g4 82 32 .x19 .x14 (BitVec.ofInt 13 (-200)) hpc8 (by rw [hcd8, hcd7, hcd6, hcdG]) rfl (by decide) (by decide)
            (by rw [hr8, hr8, hr7, hr7, hr6, hr6, hrG .x19 (by decide), hrG .x14 (by decide), hx19P, hx14P]; exact hLep) (by decide) (by decide)
        have hNe : s1.toNat ≠ a1.toNat := fun he => hLep (BitVec.eq_of_toNat_eq he)
        exact close_reject_goal h hIn s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 m0 gr _
          (stepN_trans (stepN_trans (stepN_trans (stepN_trans hPre hg2) hg3) hg4) hgr) hpcR (by rw [hcdR, hcd8, hcd7, hcd6, hcdG])
          (by rw [hrR, hr8, hr7, hr6, hrG .x1 (by decide), hx1P]) (by rw [hmR, hm8, hm7, hm6, hmG]; exact hoP)
          (by rw [hcsR, hcs8, hcs7, hcs6, hcsG]; exact ⟨by decide, by decide, by decide, by decide⟩)
          hInv (fun pEnv hpEnv hAcc => by
            simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc; simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.take, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
            unfold evalProp at hAcc
            simp [hNe, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
    · obtain ⟨gr, hgr, hpcR, hcdR, hmR, hcsR, hrR⟩ :=
        exec_BNE_taken g2 80 32 .x18 .x13 (BitVec.ofInt 13 (-192)) hpc6 (by rw [hcd6, hcdG]) rfl (by decide) (by decide)
          (by rw [hr6, hr6, hrG .x18 (by decide), hrG .x13 (by decide), hx18P, hx13P]; exact hHld) (by decide) (by decide)
      have hNe : s0.toNat ≠ a0.toNat := fun he => hHld (BitVec.eq_of_toNat_eq he)
      exact close_reject_goal h hIn s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 m0 gr _
        (stepN_trans (stepN_trans hPre hg2) hgr) hpcR (by rw [hcdR, hcd6, hcdG])
        (by rw [hrR, hr6, hrG .x1 (by decide), hx1P]) (by rw [hmR, hm6, hmG]; exact hoP)
        (by rw [hcsR, hcs6, hcsG]; exact ⟨by decide, by decide, by decide, by decide⟩)
        hInv (fun pEnv hpEnv hAcc => by
          simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc; simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.take, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
          unfold evalProp at hAcc
          simp [hNe, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
  · obtain ⟨gr, hgr, hpcR, hcdR, hmR, hcsR, hrR⟩ :=
      exec_BNE_taken g1 79 32 .x25 .x28 (BitVec.ofInt 13 (-188)) hpc5 hcdG rfl (by decide) (by decide)
        (by rw [hrG .x25 (by decide), hrG .x28 (by decide), hx25P, hx28P]; exact hAv) (by decide) (by decide)
    have hNe : s7.toNat ≠ 1 := fun he => hAv (BitVec.eq_of_toNat_eq (by simpa using he))
    exact close_reject_goal h hIn s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 m0 gr _
      (stepN_trans hPre hgr) hpcR (by rw [hcdR, hcdG])
      (by rw [hrR, hrG .x1 (by decide), hx1P]) (by rw [hmR, hmG]; exact hoP)
      (by rw [hcsR, hcsG]; exact ⟨by decide, by decide, by decide, by decide⟩)
      hInv (fun pEnv hpEnv hAcc => by
        simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc; simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.take, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
        unfold evalProp at hAcc
        simp [hNe, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)

private theorem prove_tick_clock
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 : Word)
    (eTape : Nat → Word) (soTape : Nat → SeedOpst)
    (hInv : (toTransitionContract canonicalBehavior).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8))
    (hDom : (toTransitionContract canonicalBehavior).dom (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
      ("tick_clock", [wordToCanonVal a0, wordToCanonVal a1])) :
    let m0 := initMachineStateAtFrame standardFrame candidateWords
      [s0, s1, s2, s3, s4, s5, s6, s7, s8] (BitVec.ofNat 64 3) a0 a1 a2 eTape soTape
    let h := (match canonicalBehavior with | .transition t => t.handlers | _ => [])[3]'(by decide)
    ∃ steps sf effs,
      stepN steps m0 = some sf ∧
      sf.pc = standardFrame.haltAddr ∧
      sf.cost.le (candidateCostBound.eval 9) ∧
      (sf.getReg .x12).toNat ≤ CANON_MAX_EFFECTS_PER_STEP ∧
      rv64EffectsToCanon? h.emits (readEffectsAt standardFrame.effectBase sf.mem (sf.getReg .x12).toNat) = some effs ∧
      (toTransitionContract canonicalBehavior).inv (wordsToStateEnv (match canonicalBehavior with | .transition t => t.states | _ => []) (readOutWordsAt standardFrame.outBase sf.mem 9)) ∧
      (toTransitionContract canonicalBehavior).step (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
        ("tick_clock", [wordToCanonVal a0, wordToCanonVal a1])
        (wordsToStateEnv (match canonicalBehavior with | .transition t => t.states | _ => []) (readOutWordsAt standardFrame.outBase sf.mem 9))
        (if sf.getReg .x10 == 0#64 then .ok (wordToCanonVal (sf.getReg .x11)) else .reject (wordToCanonVal (sf.getReg .x11))) effs := by
  intro m0 h
  have hLInv := inv_extract s0 s1 s2 s3 s4 s5 s6 s7 s8 hInv
  have hIn : h ∈ (match canonicalBehavior with | .transition t => t.handlers | _ => []) :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have ⟨ha0Pos, ha1Le⟩ : 0 < a0.toNat ∧ a1.toNat ≤ 1000000000 := by
    rcases hDom with ⟨h', hh', hnm, pEnv, hpEnv, hdp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'
    rcases hh' with rfl | rfl | rfl | rfl | rfl <;> (try simp at hnm)
    simp [bindParams, wordToCanonVal] at hpEnv; subst hpEnv
    unfold evalProp at hdp
    simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, u64InRange] at hdp
    exact hdp
  have ha0Ne : a0 ≠ 0#64 := ne_zero_of_pos a0 ha0Pos
  obtain ⟨sp, hsp, hpcP, hcdP, hoP, hcsP, hx1P, hx12P, hx13P, hx14P, hx15P, hx16P, hx17P,
          hx18P, hx19P, hx20P, hx21P, hx22P, hx23P, hx24P, hx25P, hx26P, hx28P, hx29P, hx30P, hx31P⟩ :=
    step_prologue s0 s1 s2 s3 s4 s5 s6 s7 s8 (BitVec.ofNat 64 3) a0 a1 a2 eTape soTape
  -- Dispatch [24..29] -> 96
  obtain ⟨d0, hd0, hpc0, hcd0, hm0, hcs0, hr0⟩ :=
    exec_BEQ_not sp 24 .x12 .x0 (BitVec.ofInt 13 48) hpcP hcdP rfl (by decide) (by decide) (by rw [hx12P]; simp [MachineState.getReg])
  obtain ⟨d1, hd1, hpc1, hcd1, hm1, hcs1, hr1⟩ :=
    exec_BEQ_not d0 25 .x12 .x28 (BitVec.ofInt 13 144) hpc0 (by rw [hcd0, hcdP]) rfl (by decide) (by decide) (by simp [hr0, hx12P, hx28P])
  obtain ⟨d2, hd2, hpc2, hcd2, hm2, hcs2, hr2⟩ :=
    exec_ADDI d1 26 .x5 .x0 2#12 2#64 hpc1 (by rw [hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by simp)
  obtain ⟨d3, hd3, hpc3, hcd3, hm3, hcs3, hr3⟩ :=
    exec_BEQ_not d2 27 .x12 .x5 (BitVec.ofInt 13 200) hpc2 (by rw [hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by simp [hr2, hr1, hr0, hx12P])
  obtain ⟨d4, hd4, hpc4, hcd4, hm4, hcs4, hr4⟩ :=
    exec_ADDI d3 28 .x5 .x0 3#12 3#64 hpc3 (by rw [hcd3, hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by simp)
  obtain ⟨d5, hd5, hpc5, hcd5, hm5, hcs5, hr5⟩ :=
    exec_BEQ_taken d4 29 96 .x12 .x5 (BitVec.ofInt 13 268) hpc4 (by rw [hcd4, hcd3, hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by simp [hr4, hr3, hr2, hr1, hr0, hx12P]) (by decide) (by decide)
  -- Domain guards [96..97]
  obtain ⟨g0, hg0, hpc6, hcd6, hm6, hcs6, hr6⟩ :=
    exec_BEQ_not d5 96 .x13 .x0 (BitVec.ofInt 13 (-256)) hpc5 (by rw [hcd5, hcd4, hcd3, hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by simp [hr5, hr4, hr3, hr2, hr1, hr0, hx13P]; exact ha0Ne)
  obtain ⟨g1, hg1, hpc7, hcd7, hm7, hcs7, hr7⟩ :=
    exec_BLTU_not g0 97 .x31 .x14 (BitVec.ofInt 13 (-260)) hpc6 (by rw [hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx31P, hx14P]; exact ha1Le)
  have hPre : stepN 32 m0 = some g1 :=
    stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hsp hd0) hd1) hd2) hd3) hd4) hd5) hg0) hg1
  have hcdG : g1.code = loadWords CODE_BASE candidateWords := by rw [hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcd0, hcdP]
  have hmG : g1.mem = sp.mem := by rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0]
  have hrG : ∀ r, r ≠ .x5 → g1.getReg r = sp.getReg r := fun r hne => by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hne]
  have hcsG : g1.cost = { alu := 8, mem := 18, branch := 6 } := by rw [hcs7, hcs6, hcs5, hcs4, hcs3, hcs2, hcs1, hcs0, hcsP]; rfl
  -- Helper for tick_emit [114..121]
  have finish_tick : ∀ (st : MachineState) (kt : Nat) (av' en' : Word),
      stepN kt m0 = some st →
      st.pc = CODE_BASE + BitVec.ofNat 64 (4 * 114) →
      st.code = loadWords CODE_BASE candidateWords →
      OutSlots st.mem [s0, s1, s2, a0, s4, a0, a1, av', en'] →
      (∀ r, r ≠ .x5 → st.getReg r = sp.getReg r) →
      (st.cost + { alu := 3, mem := 4, branch := 1 }).le (candidateCostBound.eval 9) →
      LeaseInv s0 s1 s2 a0 s4 a0 a1 av' en' →
      (s5.toNat ≤ a0.toNat ∧ s3.toNat ≤ a0.toNat ∧ (s3.toNat < a0.toNat ∨ s6.toNat ≤ a1.toNat)) →
      av'.toNat = (if s3.toNat < a0.toNat then 0 else s7.toNat) →
      en'.toNat = (if a0.toNat = s3.toNat ∧ 0 < s0.toNat ∧ s1.toNat = a0.toNat ∧ s2.toNat ≤ a1.toNat then 1 else s8.toNat) →
      ∃ steps sf effs,
        stepN steps m0 = some sf ∧ sf.pc = standardFrame.haltAddr ∧
        sf.cost.le (candidateCostBound.eval 9) ∧
        (sf.getReg .x12).toNat ≤ CANON_MAX_EFFECTS_PER_STEP ∧
        rv64EffectsToCanon? h.emits (readEffectsAt standardFrame.effectBase sf.mem (sf.getReg .x12).toNat) = some effs ∧
        (toTransitionContract canonicalBehavior).inv (wordsToStateEnv (match canonicalBehavior with | .transition t => t.states | _ => []) (readOutWordsAt standardFrame.outBase sf.mem 9)) ∧
        (toTransitionContract canonicalBehavior).step (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
          ("tick_clock", [wordToCanonVal a0, wordToCanonVal a1])
          (wordsToStateEnv (match canonicalBehavior with | .transition t => t.states | _ => []) (readOutWordsAt standardFrame.outBase sf.mem 9))
          (if sf.getReg .x10 == 0#64 then .ok (wordToCanonVal (sf.getReg .x11)) else .reject (wordToCanonVal (sf.getReg .x11))) effs := by
    intro st kt av' en' hSt hpcT hcdT hoT hrT hcsT hPostInv hAccCond hAvEq hEnEq
    obtain ⟨e0, he0, hpE0, hcE0, hoE0, hEff0, hcsE0, hrE0⟩ :=
      step_eff1 st 114 [s0, s1, s2, a0, s4, a0, a1, av', en'] .x13 .x14 .x0 a0 a1 0#64
        hpcT hcdT (by rw [hrT .x17 (by decide), hx17P]) (by rw [hrT .x13 (by decide), hx13P])
        (by rw [hrT .x14 (by decide), hx14P]) (by simp) hoT rfl rfl rfl rfl (by decide)
    obtain ⟨sf, hsf, hpcF, hmF, hcsF, hx10F, hx11F, hx12F⟩ :=
      step_ok_epilogue e0 118 .x14 1#12 a1 hpE0 (by rw [hcE0, hcdT])
        (by rw [hrE0, hrT .x1 (by decide), hx1P]) (by rw [hrE0, hrT .x14 (by decide), hx14P])
        (by decide) rfl rfl rfl rfl (by decide)
    have hPostF : readOutWordsAt standardFrame.outBase sf.mem 9 = [s0, s1, s2, a0, s4, a0, a1, av', en'] := by rw [hmF]; exact hoE0
    have hCostF : sf.cost.le (candidateCostBound.eval 9) := by
      have hEqC : sf.cost = st.cost + { alu := 3, mem := 4, branch := 1 } := by
        rw [hcsF, hcsE0]; cases st.cost; rfl
      rw [hEqC]; exact hcsT
    refine ⟨_, sf, [("lease_expired_scan", [.u64 a0.toNat, .u64 a1.toNat])],
      stepN_trans (stepN_trans hSt he0) hsf, hpcF, hCostF, by rw [hx12F]; decide,
      by have hx12v : (sf.getReg .x12).toNat = 1 := by rw [hx12F]; decide
         rw [hx12v, hmF, hEff0]; rfl,
      by rw [hPostF]; exact inv_make _ _ _ _ _ _ _ _ _ hPostInv,
      ?_⟩
    rw [hPostF, hx10F, hx11F]
    refine ⟨h, hIn, rfl, [("clock_epoch", .u64 a0.toNat), ("clock_tick", .u64 a1.toNat)], rfl, ?_, ?_, rfl, ?_, ?_⟩
    · intro sf' hsf' hNotC; simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hsf' hNotC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf' hNotC
      rcases hsf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> simp at hNotC
    · simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ]; unfold evalProp
      rcases hAccCond with ⟨hGe5, hGe3, hOr⟩
      rcases hOr with hGt | hGeT
      · simp [hGe5, hGe3, hGt, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp]
      · simp [hGe5, hGe3, hGeT, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp]
    · simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ]; unfold evalProp
      by_cases hGt : s3.toNat < a0.toNat
      · have hNe : a0.toNat ≠ s3.toNat := by omega
        have hBeqF : (a0.toNat == s3.toNat) = false := beq_false_of_ne hNe
        have hAv0 : av'.toNat = 0 := by simpa [hGt] using hAvEq
        have hEn0 : en'.toNat = s8.toNat := by simpa [hNe] using hEnEq
        simp [hGt, hBeqF, hAv0, hEn0, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, mkEnv, envBind, envLookup, evalBinOp, evalValEq, u64InRange]
      · by_cases hNotifC : a0.toNat = s3.toNat ∧ 0 < s0.toNat ∧ s1.toNat = a0.toNat ∧ s2.toNat ≤ a1.toNat
        · have hAv1 : av'.toNat = s7.toNat := by simpa [hGt] using hAvEq
          have hEn1 : en'.toNat = 1 := by simpa [hNotifC] using hEnEq
          simp [hNotifC.1, hNotifC.2.1, hNotifC.2.2.1, hNotifC.2.2.2, hAv1, hEn1, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, mkEnv, envBind, envLookup, evalBinOp, evalValEq, u64InRange]
        · have hAv1 : av'.toNat = s7.toNat := by simpa [hGt] using hAvEq
          have hEn1 : en'.toNat = s8.toNat := by simpa [hNotifC] using hEnEq
          have hCondFalse : ((a0.toNat == s3.toNat) && (decide (s0.toNat > 0) && ((s1.toNat == a0.toNat) && decide (a1.toNat ≥ s2.toNat)))) = false := by
            cases hc : ((a0.toNat == s3.toNat) && (decide (s0.toNat > 0) && ((s1.toNat == a0.toNat) && decide (a1.toNat ≥ s2.toNat))))
            · rfl
            · exfalso; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc; exact hNotifC ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
          simp [hGt, hAv1, hEn1, hCondFalse, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, mkEnv, envBind, envLookup, evalBinOp, evalValEq, u64InRange]
    · intro c hc; simp at hc
  -- Guards [98..100]
  by_cases hGe5 : s5.toNat ≤ a0.toNat
  · obtain ⟨g2, hg2, hpc8, hcd8, hm8, hcs8, hr8⟩ :=
      exec_BLTU_not g1 98 .x13 .x23 (BitVec.ofInt 13 (-264)) hpc7 hcdG rfl (by decide) (by decide) (by rw [hrG .x13 (by decide), hrG .x23 (by decide), hx13P, hx23P]; exact hGe5)
    have hGe3 : s3.toNat ≤ a0.toNat := by rw [hLInv.ep_max]; exact hGe5
    obtain ⟨g3, hg3, hpc9, hcd9, hm9, hcs9, hr9⟩ :=
      exec_BLTU_not g2 99 .x13 .x21 (BitVec.ofInt 13 (-268)) hpc8 (by rw [hcd8, hcdG]) rfl (by decide) (by decide) (by rw [hr8, hr8, hrG .x13 (by decide), hrG .x21 (by decide), hx13P, hx21P]; exact hGe3)
    by_cases hGt3 : s3.toNat < a0.toNat
    · -- Forward epoch jump [100 -> 110..113 -> 114]
      obtain ⟨g4, hg4, hpc10, hcd10, hm10, hcs10, hr10⟩ :=
        exec_BLTU_taken g3 100 110 .x21 .x13 (BitVec.ofInt 13 40) hpc9 (by rw [hcd9, hcd8, hcdG]) rfl (by decide) (by decide) (by rw [hr9, hr9, hr8, hr8, hrG .x21 (by decide), hrG .x13 (by decide), hx21P, hx13P]; exact hGt3) (by decide) (by decide)
      obtain ⟨u0, hu0, hpU0, hcU0, hmU0, hoU0, hcsU0, hrU0⟩ :=
        exec_SD_out g4 110 .x13 24#12 [s0, s1, s2, s3, s4, s5, s6, s7, s8] 3 a0 hpc10 (by rw [hcd10, hcd9, hcd8, hcdG])
          (by rw [hr10, hr9, hr8, hrG .x16 (by decide), hx16P]) (by rw [hr10, hr9, hr8, hrG .x13 (by decide), hx13P]) rfl (by decide) (by decide) (by decide) (by decide) (by rw [hm10, hm9, hm8, hmG]; exact hoP)
      obtain ⟨u1, hu1, hpU1, hcU1, hmU1, hoU1, hcsU1, hrU1⟩ :=
        exec_SD_out u0 111 .x13 40#12 _ 5 a0 hpU0 (by rw [hcU0, hcd10, hcd9, hcd8, hcdG])
          (by rw [hrU0, hr10, hr9, hr8, hrG .x16 (by decide), hx16P]) (by rw [hrU0, hr10, hr9, hr8, hrG .x13 (by decide), hx13P]) rfl (by decide) (by decide) (by decide) (by decide) hoU0
      obtain ⟨u2, hu2, hpU2, hcU2, hmU2, hoU2, hcsU2, hrU2⟩ :=
        exec_SD_out u1 112 .x14 48#12 _ 6 a1 hpU1 (by rw [hcU1, hcU0, hcd10, hcd9, hcd8, hcdG])
          (by rw [hrU1, hrU0, hr10, hr9, hr8, hrG .x16 (by decide), hx16P]) (by rw [hrU1, hrU0, hr10, hr9, hr8, hrG .x14 (by decide), hx14P]) rfl (by decide) (by decide) (by decide) (by decide) hoU1
      obtain ⟨u3, hu3, hpU3, hcU3, hmU3, hoU3, hcsU3, hrU3⟩ :=
        exec_SD_out u2 113 .x0 56#12 _ 7 0#64 hpU2 (by rw [hcU2, hcU1, hcU0, hcd10, hcd9, hcd8, hcdG])
          (by rw [hrU2, hrU1, hrU0, hr10, hr9, hr8, hrG .x16 (by decide), hx16P]) (by simp) rfl (by decide) (by decide) (by decide) (by decide) hoU2
      have hPostInv : LeaseInv s0 s1 s2 a0 s4 a0 a1 0#64 s8 :=
        ⟨ha0Pos, rfl, by have := hLInv.auth_le; omega, Or.inl rfl, fun h01 => by contradiction, ha1Le, hLInv.free_clean, hLInv.held_ok, hLInv.notif_bin⟩
      exact finish_tick u3 _ 0#64 s8
        (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hPre hg2) hg3) hg4) hu0) hu1) hu2) hu3)
        hpU3 (by rw [hcU3, hcU2, hcU1, hcU0, hcd10, hcd9, hcd8, hcdG]) (by simpa using hoU3)
        (fun r hne => by rw [hrU3, hrU2, hrU1, hrU0, hr10, hr9, hr8, hrG r hne])
        (by rw [hcsU3, hcsU2, hcsU1, hcsU0, hcs10, hcs9, hcs8, hcsG]; exact ⟨by decide, by decide, by decide, by decide⟩)
        hPostInv ⟨hGe5, hGe3, Or.inl hGt3⟩ (by simp [hGt3]) (by simp [show a0.toNat ≠ s3.toNat by omega])
    · -- Same epoch: a0 = s3
      have hEpEq : a0 = s3 := BitVec.eq_of_toNat_eq (by omega)
      obtain ⟨g4, hg4, hpc10, hcd10, hm10, hcs10, hr10⟩ :=
        exec_BLTU_not g3 100 .x21 .x13 (BitVec.ofInt 13 40) hpc9 (by rw [hcd9, hcd8, hcdG]) rfl (by decide) (by decide) (by rw [hr9, hr9, hr8, hr8, hrG .x21 (by decide), hrG .x13 (by decide), hx21P, hx13P]; omega)
      by_cases hTkGe : s6.toNat ≤ a1.toNat
      · obtain ⟨g5, hg5, hpc11, hcd11, hm11, hcs11, hr11⟩ :=
          exec_BLTU_not g4 101 .x14 .x24 (BitVec.ofInt 13 (-276)) hpc10 (by rw [hcd10, hcd9, hcd8, hcdG]) rfl (by decide) (by decide) (by rw [hr10, hr10, hr9, hr9, hr8, hr8, hrG .x14 (by decide), hrG .x24 (by decide), hx14P, hx24P]; exact hTkGe)
        obtain ⟨u0, hu0, hpU0, hcU0, hmU0, hoU0, hcsU0, hrU0⟩ :=
          exec_SD_out g5 102 .x13 24#12 [s0, s1, s2, s3, s4, s5, s6, s7, s8] 3 a0 hpc11 (by rw [hcd11, hcd10, hcd9, hcd8, hcdG])
            (by rw [hr11, hr10, hr9, hr8, hrG .x16 (by decide), hx16P]) (by rw [hr11, hr10, hr9, hr8, hrG .x13 (by decide), hx13P]) rfl (by decide) (by decide) (by decide) (by decide) (by rw [hm11, hm10, hm9, hm8, hmG]; exact hoP)
        obtain ⟨u1, hu1, hpU1, hcU1, hmU1, hoU1, hcsU1, hrU1⟩ :=
          exec_SD_out u0 103 .x13 40#12 _ 5 a0 hpU0 (by rw [hcU0, hcd11, hcd10, hcd9, hcd8, hcdG])
            (by rw [hrU0, hr11, hr10, hr9, hr8, hrG .x16 (by decide), hx16P]) (by rw [hrU0, hr11, hr10, hr9, hr8, hrG .x13 (by decide), hx13P]) rfl (by decide) (by decide) (by decide) (by decide) hoU0
        obtain ⟨u2, hu2, hpU2, hcU2, hmU2, hoU2, hcsU2, hrU2⟩ :=
          exec_SD_out u1 104 .x14 48#12 _ 6 a1 hpU1 (by rw [hcU1, hcU0, hcd11, hcd10, hcd9, hcd8, hcdG])
            (by rw [hrU1, hrU0, hr11, hr10, hr9, hr8, hrG .x16 (by decide), hx16P]) (by rw [hrU1, hrU0, hr11, hr10, hr9, hr8, hrG .x14 (by decide), hx14P]) rfl (by decide) (by decide) (by decide) (by decide) hoU1
        have hPreU2 : stepN 39 m0 = some u2 :=
          stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hPre hg2) hg3) hg4) hg5) hu0) hu1) hu2
        have hcdU2 : u2.code = loadWords CODE_BASE candidateWords := by rw [hcU2, hcU1, hcU0, hcd11, hcd10, hcd9, hcd8, hcdG]
        have hrU2' : ∀ r, r ≠ .x5 → u2.getReg r = sp.getReg r := fun r hne => by rw [hrU2, hrU1, hrU0, hr11, hr10, hr9, hr8, hrG r hne]
        have hcsU2' : u2.cost = { alu := 8, mem := 21, branch := 10 } := by rw [hcsU2, hcsU1, hcsU0, hcs11, hcs10, hcs9, hcs8, hcsG]; rfl
        have hoU2' : OutSlots u2.mem [s0, s1, s2, a0, s4, a0, a1, s7, s8] := by simpa using hoU2
        have hBaseInv : ∀ en', (en' = 0#64 ∨ en' = 1#64) → LeaseInv s0 s1 s2 a0 s4 a0 a1 s7 en' := fun en' hEnB =>
          ⟨ha0Pos, rfl, by rw [hEpEq, hLInv.ep_max]; exact hLInv.auth_le, hLInv.av_bin,
           fun h71 => by rw [hEpEq]; exact hLInv.av_auth h71, ha1Le, hLInv.free_clean, hLInv.held_ok, hEnB⟩
        -- Check expiry notification [105..109]
        by_cases hs0z : s0 = 0#64
        · obtain ⟨n0, hn0, hpT, hcT, hmT, hcsT, hrT⟩ :=
            exec_BEQ_taken u2 105 114 .x18 .x0 (BitVec.ofInt 13 36) hpU2 hcdU2 rfl (by decide) (by decide) (by rw [hrU2' .x18 (by decide), hx18P, hs0z]; rfl) (by decide) (by decide)
          exact finish_tick n0 _ s7 s8 (stepN_trans hPreU2 hn0) hpT (by rw [hcT, hcdU2]) (by rw [hmT]; exact hoU2')
            (fun r hne => by rw [hrT, hrU2' r hne]) (by rw [hcsT, hcsU2']; exact ⟨by decide, by decide, by decide, by decide⟩)
            (hBaseInv s8 hLInv.notif_bin) ⟨hGe5, hGe3, Or.inr hTkGe⟩ (by simp [hGt3]) (by simp [show s0.toNat = 0 by rw [hs0z]; rfl])
        · obtain ⟨n0, hn0, hpN0, hcN0, hmN0, hcsN0, hrN0⟩ :=
            exec_BEQ_not u2 105 .x18 .x0 (BitVec.ofInt 13 36) hpU2 hcdU2 rfl (by decide) (by decide) (by rw [hrU2' .x18 (by decide), hx18P]; simpa [MachineState.getReg] using hs0z)
          by_cases hLep : s1 = a0
          · obtain ⟨n1, hn1, hpN1, hcN1, hmN1, hcsN1, hrN1⟩ :=
              exec_BNE_not n0 106 .x19 .x13 (BitVec.ofInt 13 32) hpN0 (by rw [hcN0, hcdU2]) rfl (by decide) (by decide) (by rw [hrN0, hrN0, hrU2' .x19 (by decide), hrU2' .x13 (by decide), hx19P, hx13P, hLep])
            by_cases hExp : s2.toNat ≤ a1.toNat
            · obtain ⟨n2, hn2, hpN2, hcN2, hmN2, hcsN2, hrN2⟩ :=
                exec_BLTU_not n1 107 .x14 .x20 (BitVec.ofInt 13 28) hpN1 (by rw [hcN1, hcN0, hcdU2]) rfl (by decide) (by decide) (by rw [hrN1, hrN1, hrN0, hrN0, hrU2' .x14 (by decide), hrU2' .x20 (by decide), hx14P, hx20P]; exact hExp)
              obtain ⟨n3, hn3, hpN3, hcN3, hmN3, hoN3, hcsN3, hrN3⟩ :=
                exec_SD_out n2 108 .x28 64#12 [s0, s1, s2, a0, s4, a0, a1, s7, s8] 8 1#64 hpN2 (by rw [hcN2, hcN1, hcN0, hcdU2])
                  (by rw [hrN2, hrN1, hrN0, hrU2' .x16 (by decide), hx16P]) (by rw [hrN2, hrN1, hrN0, hrU2' .x28 (by decide), hx28P]) rfl (by decide) (by decide) (by decide) (by decide)
                  (by rw [hmN2, hmN1, hmN0]; exact hoU2')
              obtain ⟨n4, hn4, hpT, hcT, hmT, hcsT, hrT⟩ :=
                exec_BEQ_taken n3 109 114 .x0 .x0 (BitVec.ofInt 13 20) hpN3 (by rw [hcN3, hcN2, hcN1, hcN0, hcdU2]) rfl (by decide) (by decide) rfl (by decide) (by decide)
              have hs0Pos : 0 < s0.toNat := pos_of_ne_zero s0 hs0z
              exact finish_tick n4 _ s7 1#64 (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hPreU2 hn0) hn1) hn2) hn3) hn4)
                hpT (by rw [hcT, hcN3, hcN2, hcN1, hcN0, hcdU2]) (by rw [hmT]; simpa using hoN3)
                (fun r hne => by rw [hrT, hrN3, hrN2, hrN1, hrN0, hrU2' r hne])
                (by rw [hcsT, hcsN3, hcsN2, hcsN1, hcsN0, hcsU2']; exact ⟨by decide, by decide, by decide, by decide⟩)
                (hBaseInv 1#64 (Or.inr rfl)) ⟨hGe5, hGe3, Or.inr hTkGe⟩ (by simp [hGt3])
                (by simp [hEpEq, hs0Pos, hLep, hExp])
            · obtain ⟨n2, hn2, hpT, hcT, hmT, hcsT, hrT⟩ :=
                exec_BLTU_taken n1 107 114 .x14 .x20 (BitVec.ofInt 13 28) hpN1 (by rw [hcN1, hcN0, hcdU2]) rfl (by decide) (by decide) (by rw [hrN1, hrN1, hrN0, hrN0, hrU2' .x14 (by decide), hrU2' .x20 (by decide), hx14P, hx20P]; omega) (by decide) (by decide)
              exact finish_tick n2 _ s7 s8 (stepN_trans (stepN_trans (stepN_trans hPreU2 hn0) hn1) hn2)
                hpT (by rw [hcT, hcN1, hcN0, hcdU2]) (by rw [hmT, hmN1, hmN0]; exact hoU2')
                (fun r hne => by rw [hrT, hrN1, hrN0, hrU2' r hne])
                (by rw [hcsT, hcsN1, hcsN0, hcsU2']; exact ⟨by decide, by decide, by decide, by decide⟩)
                (hBaseInv s8 hLInv.notif_bin) ⟨hGe5, hGe3, Or.inr hTkGe⟩ (by simp [hGt3]) (by simp [hExp])
          · obtain ⟨n1, hn1, hpT, hcT, hmT, hcsT, hrT⟩ :=
              exec_BNE_taken n0 106 114 .x19 .x13 (BitVec.ofInt 13 32) hpN0 (by rw [hcN0, hcdU2]) rfl (by decide) (by decide) (by rw [hrN0, hrN0, hrU2' .x19 (by decide), hrU2' .x13 (by decide), hx19P, hx13P]; exact hLep) (by decide) (by decide)
            have hLepNe : s1.toNat ≠ a0.toNat := fun he => hLep (BitVec.eq_of_toNat_eq he)
            exact finish_tick n1 _ s7 s8 (stepN_trans (stepN_trans hPreU2 hn0) hn1)
              hpT (by rw [hcT, hcN0, hcdU2]) (by rw [hmT, hmN0]; exact hoU2')
              (fun r hne => by rw [hrT, hrN0, hrU2' r hne])
              (by rw [hcsT, hcsN0, hcsU2']; exact ⟨by decide, by decide, by decide, by decide⟩)
              (hBaseInv s8 hLInv.notif_bin) ⟨hGe5, hGe3, Or.inr hTkGe⟩ (by simp [hGt3]) (by simp [hLepNe])
      · obtain ⟨gr, hgr, hpcR, hcdR, hmR, hcsR, hrR⟩ :=
          exec_BLTU_taken g4 101 32 .x14 .x24 (BitVec.ofInt 13 (-276)) hpc10 (by rw [hcd10, hcd9, hcd8, hcdG]) rfl (by decide) (by decide)
            (by rw [hr10, hr10, hr9, hr9, hr8, hr8, hrG .x14 (by decide), hrG .x24 (by decide), hx14P, hx24P]; omega) (by decide) (by decide)
        exact close_reject_goal h hIn s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 m0 gr _
          (stepN_trans (stepN_trans (stepN_trans (stepN_trans hPre hg2) hg3) hg4) hgr) hpcR (by rw [hcdR, hcd10, hcd9, hcd8, hcdG])
          (by rw [hrR, hr10, hr9, hr8, hrG .x1 (by decide), hx1P]) (by rw [hmR, hm10, hm9, hm8, hmG]; exact hoP)
          (by rw [hcsR, hcs10, hcs9, hcs8, hcsG]; exact ⟨by decide, by decide, by decide, by decide⟩)
          hInv (fun pEnv hpEnv hAcc => by
            simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc; simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.take, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
            unfold evalProp at hAcc
            simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp] at hAcc
            omega)
  · obtain ⟨gr, hgr, hpcR, hcdR, hmR, hcsR, hrR⟩ :=
      exec_BLTU_taken g1 98 32 .x13 .x23 (BitVec.ofInt 13 (-264)) hpc7 hcdG rfl (by decide) (by decide)
        (by rw [hrG .x13 (by decide), hrG .x23 (by decide), hx13P, hx23P]; omega) (by decide) (by decide)
    exact close_reject_goal h hIn s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 m0 gr _
      (stepN_trans hPre hgr) hpcR (by rw [hcdR, hcdG])
      (by rw [hrR, hrG .x1 (by decide), hx1P]) (by rw [hmR, hmG]; exact hoP)
      (by rw [hcsR, hcsG]; exact ⟨by decide, by decide, by decide, by decide⟩)
      hInv (fun pEnv hpEnv hAcc => by
        simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc; simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.take, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
        unfold evalProp at hAcc
        simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp] at hAcc
        omega)

private theorem prove_revalidate
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 : Word)
    (eTape : Nat → Word) (soTape : Nat → SeedOpst)
    (hInv : (toTransitionContract canonicalBehavior).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8))
    (hDom : (toTransitionContract canonicalBehavior).dom (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
      ("revalidate_epoch", [wordToCanonVal a0, wordToCanonVal a1, wordToCanonVal a2])) :
    let m0 := initMachineStateAtFrame standardFrame candidateWords
      [s0, s1, s2, s3, s4, s5, s6, s7, s8] (BitVec.ofNat 64 4) a0 a1 a2 eTape soTape
    let h := (match canonicalBehavior with | .transition t => t.handlers | _ => [])[4]'(by decide)
    ∃ steps sf effs,
      stepN steps m0 = some sf ∧
      sf.pc = standardFrame.haltAddr ∧
      sf.cost.le (candidateCostBound.eval 9) ∧
      (sf.getReg .x12).toNat ≤ CANON_MAX_EFFECTS_PER_STEP ∧
      rv64EffectsToCanon? h.emits (readEffectsAt standardFrame.effectBase sf.mem (sf.getReg .x12).toNat) = some effs ∧
      (toTransitionContract canonicalBehavior).inv (wordsToStateEnv (match canonicalBehavior with | .transition t => t.states | _ => []) (readOutWordsAt standardFrame.outBase sf.mem 9)) ∧
      (toTransitionContract canonicalBehavior).step (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
        ("revalidate_epoch", [wordToCanonVal a0, wordToCanonVal a1, wordToCanonVal a2])
        (wordsToStateEnv (match canonicalBehavior with | .transition t => t.states | _ => []) (readOutWordsAt standardFrame.outBase sf.mem 9))
        (if sf.getReg .x10 == 0#64 then .ok (wordToCanonVal (sf.getReg .x11)) else .reject (wordToCanonVal (sf.getReg .x11))) effs := by
  intro m0 h
  have hLInv := inv_extract s0 s1 s2 s3 s4 s5 s6 s7 s8 hInv
  have hIn : h ∈ (match canonicalBehavior with | .transition t => t.handlers | _ => []) :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have ⟨ha0Pos, ha1Le⟩ : 0 < a0.toNat ∧ a1.toNat ≤ 1000000000 := by
    rcases hDom with ⟨h', hh', hnm, pEnv, hpEnv, hdp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'
    rcases hh' with rfl | rfl | rfl | rfl | rfl <;> (try simp at hnm)
    simp [bindParams, wordToCanonVal] at hpEnv; subst hpEnv
    unfold evalProp at hdp
    simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, u64InRange] at hdp
    exact hdp
  have ha0Ne : a0 ≠ 0#64 := ne_zero_of_pos a0 ha0Pos
  obtain ⟨sp, hsp, hpcP, hcdP, hoP, hcsP, hx1P, hx12P, hx13P, hx14P, hx15P, hx16P, hx17P,
          hx18P, hx19P, hx20P, hx21P, hx22P, hx23P, hx24P, hx25P, hx26P, hx28P, hx29P, hx30P, hx31P⟩ :=
    step_prologue s0 s1 s2 s3 s4 s5 s6 s7 s8 (BitVec.ofNat 64 4) a0 a1 a2 eTape soTape
  -- Dispatch [24..31] -> 122
  obtain ⟨d0, hd0, hpc0, hcd0, hm0, hcs0, hr0⟩ :=
    exec_BEQ_not sp 24 .x12 .x0 (BitVec.ofInt 13 48) hpcP hcdP rfl (by decide) (by decide) (by rw [hx12P]; simp [MachineState.getReg])
  obtain ⟨d1, hd1, hpc1, hcd1, hm1, hcs1, hr1⟩ :=
    exec_BEQ_not d0 25 .x12 .x28 (BitVec.ofInt 13 144) hpc0 (by rw [hcd0, hcdP]) rfl (by decide) (by decide) (by simp [hr0, hx12P, hx28P])
  obtain ⟨d2, hd2, hpc2, hcd2, hm2, hcs2, hr2⟩ :=
    exec_ADDI d1 26 .x5 .x0 2#12 2#64 hpc1 (by rw [hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by simp)
  obtain ⟨d3, hd3, hpc3, hcd3, hm3, hcs3, hr3⟩ :=
    exec_BEQ_not d2 27 .x12 .x5 (BitVec.ofInt 13 200) hpc2 (by rw [hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by simp [hr2, hr1, hr0, hx12P])
  obtain ⟨d4, hd4, hpc4, hcd4, hm4, hcs4, hr4⟩ :=
    exec_ADDI d3 28 .x5 .x0 3#12 3#64 hpc3 (by rw [hcd3, hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by simp)
  obtain ⟨d5, hd5, hpc5, hcd5, hm5, hcs5, hr5⟩ :=
    exec_BEQ_not d4 29 .x12 .x5 (BitVec.ofInt 13 268) hpc4 (by rw [hcd4, hcd3, hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by simp [hr4, hr3, hr2, hr1, hr0, hx12P])
  obtain ⟨d6, hd6, hpc6, hcd6, hm6, hcs6, hr6⟩ :=
    exec_ADDI d5 30 .x5 .x0 4#12 4#64 hpc5 (by rw [hcd5, hcd4, hcd3, hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by simp)
  obtain ⟨d7, hd7, hpc7, hcd7, hm7, hcs7, hr7⟩ :=
    exec_BEQ_taken d6 31 122 .x12 .x5 (BitVec.ofInt 13 364) hpc6 (by rw [hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx12P]) (by decide) (by decide)
  -- Domain guards [122..123]
  obtain ⟨g0, hg0, hpc8, hcd8, hm8, hcs8, hr8⟩ :=
    exec_BEQ_not d7 122 .x13 .x0 (BitVec.ofInt 13 (-360)) hpc7 (by rw [hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx13P]; exact ha0Ne)
  obtain ⟨g1, hg1, hpc9, hcd9, hm9, hcs9, hr9⟩ :=
    exec_BLTU_not g0 123 .x31 .x14 (BitVec.ofInt 13 (-364)) hpc8 (by rw [hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by simp [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx31P, hx14P]; exact ha1Le)
  have hPre : stepN 34 m0 = some g1 :=
    stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hsp hd0) hd1) hd2) hd3) hd4) hd5) hd6) hd7) hg0) hg1
  have hcdG : g1.code = loadWords CODE_BASE candidateWords := by rw [hcd9, hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcd0, hcdP]
  have hmG : g1.mem = sp.mem := by rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0]
  have hrG : ∀ r, r ≠ .x5 → g1.getReg r = sp.getReg r := fun r hne => by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hne]
  have hcsG : g1.cost = { alu := 9, mem := 18, branch := 7 } := by rw [hcs9, hcs8, hcs7, hcs6, hcs5, hcs4, hcs3, hcs2, hcs1, hcs0, hcsP]; rfl
  -- Guards [124..129]
  by_cases hAv0 : s7 = 0#64
  · obtain ⟨g2, hg2, hpc10, hcd10, hm10, hcs10, hr10⟩ :=
      exec_BNE_not g1 124 .x25 .x0 (BitVec.ofInt 13 (-368)) hpc9 hcdG rfl (by decide) (by decide) (by rw [hrG .x25 (by decide), hx25P, hAv0]; rfl)
    by_cases hEp : a0 = s3
    · obtain ⟨g3, hg3, hpc11, hcd11, hm11, hcs11, hr11⟩ :=
        exec_BNE_not g2 125 .x13 .x21 (BitVec.ofInt 13 (-372)) hpc10 (by rw [hcd10, hcdG]) rfl (by decide) (by decide)
          (by rw [hr10, hr10, hrG .x13 (by decide), hrG .x21 (by decide), hx13P, hx21P, hEp])
      by_cases hMono : s4.toNat < a0.toNat
      · obtain ⟨g4, hg4, hpc12, hcd12, hm12, hcs12, hr12⟩ :=
          exec_BGEU_not g3 126 .x22 .x13 (BitVec.ofInt 13 (-376)) hpc11 (by rw [hcd11, hcd10, hcdG]) rfl (by decide) (by decide)
            (by rw [hr11, hr11, hr10, hr10, hrG .x22 (by decide), hrG .x13 (by decide), hx22P, hx13P]; exact hMono)
        have hEqMax : a0 = s5 := by rw [hEp, hLInv.ep_max]
        obtain ⟨g5, hg5, hpc13, hcd13, hm13, hcs13, hr13⟩ :=
          exec_BNE_not g4 127 .x13 .x23 (BitVec.ofInt 13 (-380)) hpc12 (by rw [hcd12, hcd11, hcd10, hcdG]) rfl (by decide) (by decide)
            (by rw [hr12, hr12, hr11, hr11, hr10, hr10, hrG .x13 (by decide), hrG .x23 (by decide), hx13P, hx23P, hEqMax])
        by_cases hTkGe : s6.toNat ≤ a1.toNat
        · obtain ⟨g6, hg6, hpc14, hcd14, hm14, hcs14, hr14⟩ :=
            exec_BLTU_not g5 128 .x14 .x24 (BitVec.ofInt 13 (-384)) hpc13 (by rw [hcd13, hcd12, hcd11, hcd10, hcdG]) rfl (by decide) (by decide)
              (by rw [hr13, hr13, hr12, hr12, hr11, hr11, hr10, hr10, hrG .x14 (by decide), hrG .x24 (by decide), hx14P, hx24P]; exact hTkGe)
          by_cases hFlags : a2 = 7#64
          · obtain ⟨g7, hg7, hpc15, hcd15, hm15, hcs15, hr15⟩ :=
              exec_BNE_not g6 129 .x15 .x29 (BitVec.ofInt 13 (-388)) hpc14 (by rw [hcd14, hcd13, hcd12, hcd11, hcd10, hcdG]) rfl (by decide) (by decide)
                (by rw [hr14, hr14, hr13, hr13, hr12, hr12, hr11, hr11, hr10, hr10, hrG .x15 (by decide), hrG .x29 (by decide), hx15P, hx29P, hFlags])
            have hPre15 : stepN 40 m0 = some g7 := stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hPre hg2) hg3) hg4) hg5) hg6) hg7
            have hcd15' : g7.code = loadWords CODE_BASE candidateWords := by rw [hcd15, hcd14, hcd13, hcd12, hcd11, hcd10, hcdG]
            have hr15' : ∀ r, r ≠ .x5 → g7.getReg r = sp.getReg r := fun r hne => by rw [hr15, hr14, hr13, hr12, hr11, hr10, hrG r hne]
            obtain ⟨u0, hu0, hpU0, hcU0, hmU0, hoU0, hcsU0, hrU0⟩ :=
              exec_SD_out g7 130 .x0 0#12 [s0, s1, s2, s3, s4, s5, s6, s7, s8] 0 0#64 hpc15 hcd15'
                (by rw [hr15' .x16 (by decide), hx16P]) (by simp) rfl (by decide) (by decide) (by decide) (by decide)
                (by rw [hm15, hm14, hm13, hm12, hm11, hm10, hmG]; exact hoP)
            obtain ⟨u1, hu1, hpU1, hcU1, hmU1, hoU1, hcsU1, hrU1⟩ :=
              exec_SD_out u0 131 .x0 8#12 _ 1 0#64 hpU0 (by rw [hcU0, hcd15'])
                (by rw [hrU0, hr15' .x16 (by decide), hx16P]) (by simp) rfl (by decide) (by decide) (by decide) (by decide) hoU0
            obtain ⟨u2, hu2, hpU2, hcU2, hmU2, hoU2, hcsU2, hrU2⟩ :=
              exec_SD_out u1 132 .x0 16#12 _ 2 0#64 hpU1 (by rw [hcU1, hcU0, hcd15'])
                (by rw [hrU1, hrU0, hr15' .x16 (by decide), hx16P]) (by simp) rfl (by decide) (by decide) (by decide) (by decide) hoU1
            obtain ⟨u3, hu3, hpU3, hcU3, hmU3, hoU3, hcsU3, hrU3⟩ :=
              exec_SD_out u2 133 .x13 32#12 _ 4 a0 hpU2 (by rw [hcU2, hcU1, hcU0, hcd15'])
                (by rw [hrU2, hrU1, hrU0, hr15' .x16 (by decide), hx16P]) (by rw [hrU2, hrU1, hrU0, hr15' .x13 (by decide), hx13P]) rfl (by decide) (by decide) (by decide) (by decide) hoU2
            obtain ⟨u4, hu4, hpU4, hcU4, hmU4, hoU4, hcsU4, hrU4⟩ :=
              exec_SD_out u3 134 .x14 48#12 _ 6 a1 hpU3 (by rw [hcU3, hcU2, hcU1, hcU0, hcd15'])
                (by rw [hrU3, hrU2, hrU1, hrU0, hr15' .x16 (by decide), hx16P]) (by rw [hrU3, hrU2, hrU1, hrU0, hr15' .x14 (by decide), hx14P]) rfl (by decide) (by decide) (by decide) (by decide) hoU3
            obtain ⟨u5, hu5, hpU5, hcU5, hmU5, hoU5, hcsU5, hrU5⟩ :=
              exec_SD_out u4 135 .x28 56#12 _ 7 1#64 hpU4 (by rw [hcU4, hcU3, hcU2, hcU1, hcU0, hcd15'])
                (by rw [hrU4, hrU3, hrU2, hrU1, hrU0, hr15' .x16 (by decide), hx16P]) (by rw [hrU4, hrU3, hrU2, hrU1, hrU0, hr15' .x28 (by decide), hx28P]) rfl (by decide) (by decide) (by decide) (by decide) hoU4
            obtain ⟨u6, hu6, hpU6, hcU6, hmU6, hoU6, hcsU6, hrU6⟩ :=
              exec_SD_out u5 136 .x0 64#12 _ 8 0#64 hpU5 (by rw [hcU5, hcU4, hcU3, hcU2, hcU1, hcU0, hcd15'])
                (by rw [hrU5, hrU4, hrU3, hrU2, hrU1, hrU0, hr15' .x16 (by decide), hx16P]) (by simp) rfl (by decide) (by decide) (by decide) (by decide) hoU5
            have hoPost : OutSlots u6.mem [0#64, 0#64, 0#64, s3, a0, s5, a1, 1#64, 0#64] := by simpa using hoU6
            obtain ⟨e0, he0, hpE0, hcE0, hoE0, hEff0, hcsE0, hrE0⟩ :=
              step_eff1 u6 137 [0#64, 0#64, 0#64, s3, a0, s5, a1, 1#64, 0#64] .x13 .x14 .x0 a0 a1 0#64
                hpU6 (by rw [hcU6, hcU5, hcU4, hcU3, hcU2, hcU1, hcU0, hcd15'])
                (by rw [hrU6, hrU5, hrU4, hrU3, hrU2, hrU1, hrU0, hr15' .x17 (by decide), hx17P])
                (by rw [hrU6, hrU5, hrU4, hrU3, hrU2, hrU1, hrU0, hr15' .x13 (by decide), hx13P])
                (by rw [hrU6, hrU5, hrU4, hrU3, hrU2, hrU1, hrU0, hr15' .x14 (by decide), hx14P])
                (by simp) hoPost rfl rfl rfl rfl (by decide)
            obtain ⟨sf, hsf, hpcF, hmF, hcsF, hx10F, hx11F, hx12F⟩ :=
              step_ok_epilogue e0 141 .x13 1#12 a0 hpE0 (by rw [hcE0, hcU6, hcU5, hcU4, hcU3, hcU2, hcU1, hcU0, hcd15'])
                (by rw [hrE0, hrU6, hrU5, hrU4, hrU3, hrU2, hrU1, hrU0, hr15' .x1 (by decide), hx1P])
                (by rw [hrE0, hrU6, hrU5, hrU4, hrU3, hrU2, hrU1, hrU0, hr15' .x13 (by decide), hx13P])
                (by decide) rfl rfl rfl rfl (by decide)
            have hPostF : readOutWordsAt standardFrame.outBase sf.mem 9 = [0#64, 0#64, 0#64, s3, a0, s5, a1, 1#64, 0#64] := by rw [hmF]; exact hoE0
            have hPostInv : LeaseInv 0#64 0#64 0#64 s3 a0 s5 a1 1#64 0#64 :=
              ⟨hLInv.ep_pos, hLInv.ep_max, by rw [hEqMax]; exact Nat.le_refl _, Or.inr rfl, fun _ => hEp, ha1Le,
               fun _ => ⟨rfl, rfl⟩, fun hz => by simp at hz, Or.inl rfl⟩
            refine ⟨_, sf, [("epoch_revalidated", [.u64 a0.toNat, .u64 a1.toNat])],
              stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hPre15 hu0) hu1) hu2) hu3) hu4) hu5) hu6) he0) hsf,
              hpcF,
              by rw [hcsF, hcsE0, hcsU6, hcsU5, hcsU4, hcsU3, hcsU2, hcsU1, hcsU0, hcs15, hcs14, hcs13, hcs12, hcs11, hcs10, hcsG]; exact ⟨by decide, by decide, by decide, by decide⟩,
              by rw [hx12F]; decide,
              by have hx12v : (sf.getReg .x12).toNat = 1 := by rw [hx12F]; decide
                 rw [hx12v, hmF, hEff0]; rfl,
              by rw [hPostF]; exact inv_make _ _ _ _ _ _ _ _ _ hPostInv,
              ?_⟩
            rw [hPostF, hx10F, hx11F]
            refine ⟨h, hIn, rfl, [("new_epoch", .u64 a0.toNat), ("new_tick", .u64 a1.toNat), ("proof_flags", .u64 a2.toNat)], rfl, ?_, ?_, rfl, ?_, ?_⟩
            · intro sf' hsf' hNotC; simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hsf' hNotC
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf' hNotC
              rcases hsf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> simp at hNotC
            · simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ]; unfold evalProp
              simp [hAv0, hEp, hTkGe, hFlags, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]; exact ⟨by rw [← hEp]; exact hMono, by rw [hLInv.ep_max]⟩
            · simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ]; unfold evalProp
              simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, mkEnv, envBind, envLookup, evalBinOp, evalValEq, u64InRange]
            · intro c hc; simp at hc
          · obtain ⟨gr, hgr, hpcR, hcdR, hmR, hcsR, hrR⟩ :=
              exec_BNE_taken g6 129 32 .x15 .x29 (BitVec.ofInt 13 (-388)) hpc14 (by rw [hcd14, hcd13, hcd12, hcd11, hcd10, hcdG]) rfl (by decide) (by decide)
                (by rw [hr14, hr14, hr13, hr13, hr12, hr12, hr11, hr11, hr10, hr10, hrG .x15 (by decide), hrG .x29 (by decide), hx15P, hx29P]; exact hFlags) (by decide) (by decide)
            have hNe : a2.toNat ≠ 7 := fun he => hFlags (BitVec.eq_of_toNat_eq (by simpa using he))
            exact close_reject_goal h hIn s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 m0 gr _
              (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hPre hg2) hg3) hg4) hg5) hg6) hgr) hpcR (by rw [hcdR, hcd14, hcd13, hcd12, hcd11, hcd10, hcdG])
              (by rw [hrR, hr14, hr13, hr12, hr11, hr10, hrG .x1 (by decide), hx1P]) (by rw [hmR, hm14, hm13, hm12, hm11, hm10, hmG]; exact hoP)
              (by rw [hcsR, hcs14, hcs13, hcs12, hcs11, hcs10, hcsG]; exact ⟨by decide, by decide, by decide, by decide⟩)
              hInv (fun pEnv hpEnv hAcc => by
                simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc; simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.take, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
                unfold evalProp at hAcc
                simp [hNe, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
        · obtain ⟨gr, hgr, hpcR, hcdR, hmR, hcsR, hrR⟩ :=
            exec_BLTU_taken g5 128 32 .x14 .x24 (BitVec.ofInt 13 (-384)) hpc13 (by rw [hcd13, hcd12, hcd11, hcd10, hcdG]) rfl (by decide) (by decide)
              (by rw [hr13, hr13, hr12, hr12, hr11, hr11, hr10, hr10, hrG .x14 (by decide), hrG .x24 (by decide), hx14P, hx24P]; omega) (by decide) (by decide)
          exact close_reject_goal h hIn s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 m0 gr _
            (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hPre hg2) hg3) hg4) hg5) hgr) hpcR (by rw [hcdR, hcd13, hcd12, hcd11, hcd10, hcdG])
            (by rw [hrR, hr13, hr12, hr11, hr10, hrG .x1 (by decide), hx1P]) (by rw [hmR, hm13, hm12, hm11, hm10, hmG]; exact hoP)
            (by rw [hcsR, hcs13, hcs12, hcs11, hcs10, hcsG]; exact ⟨by decide, by decide, by decide, by decide⟩)
            hInv (fun pEnv hpEnv hAcc => by
              simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc; simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.take, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
              unfold evalProp at hAcc
              simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc
              omega)
      · obtain ⟨gr, hgr, hpcR, hcdR, hmR, hcsR, hrR⟩ :=
          exec_BGEU_taken g3 126 32 .x22 .x13 (BitVec.ofInt 13 (-376)) hpc11 (by rw [hcd11, hcd10, hcdG]) rfl (by decide) (by decide)
            (by rw [hr11, hr11, hr10, hr10, hrG .x22 (by decide), hrG .x13 (by decide), hx22P, hx13P]; omega) (by decide) (by decide)
        exact close_reject_goal h hIn s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 m0 gr _
          (stepN_trans (stepN_trans (stepN_trans hPre hg2) hg3) hgr) hpcR (by rw [hcdR, hcd11, hcd10, hcdG])
          (by rw [hrR, hr11, hr10, hrG .x1 (by decide), hx1P]) (by rw [hmR, hm11, hm10, hmG]; exact hoP)
          (by rw [hcsR, hcs11, hcs10, hcsG]; exact ⟨by decide, by decide, by decide, by decide⟩)
          hInv (fun pEnv hpEnv hAcc => by
            simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc; simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.take, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
            unfold evalProp at hAcc
            simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc
            omega)
    · obtain ⟨gr, hgr, hpcR, hcdR, hmR, hcsR, hrR⟩ :=
        exec_BNE_taken g2 125 32 .x13 .x21 (BitVec.ofInt 13 (-372)) hpc10 (by rw [hcd10, hcdG]) rfl (by decide) (by decide)
          (by rw [hr10, hr10, hrG .x13 (by decide), hrG .x21 (by decide), hx13P, hx21P]; exact hEp) (by decide) (by decide)
      have hNe : a0.toNat ≠ s3.toNat := fun he => hEp (BitVec.eq_of_toNat_eq he)
      exact close_reject_goal h hIn s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 m0 gr _
        (stepN_trans (stepN_trans hPre hg2) hgr) hpcR (by rw [hcdR, hcd10, hcdG])
        (by rw [hrR, hr10, hrG .x1 (by decide), hx1P]) (by rw [hmR, hm10, hmG]; exact hoP)
        (by rw [hcsR, hcs10, hcsG]; exact ⟨by decide, by decide, by decide, by decide⟩)
        hInv (fun pEnv hpEnv hAcc => by
          simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc; simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.take, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
          unfold evalProp at hAcc
          simp [hNe, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
  · obtain ⟨gr, hgr, hpcR, hcdR, hmR, hcsR, hrR⟩ :=
      exec_BNE_taken g1 124 32 .x25 .x0 (BitVec.ofInt 13 (-368)) hpc9 hcdG rfl (by decide) (by decide)
        (by rw [hrG .x25 (by decide), hx25P]; simpa [MachineState.getReg] using hAv0) (by decide) (by decide)
    have hNe : s7.toNat ≠ 0 := fun he => hAv0 (BitVec.eq_of_toNat_eq (by simpa using he))
    exact close_reject_goal h hIn s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 m0 gr _
      (stepN_trans hPre hgr) hpcR (by rw [hcdR, hcdG])
      (by rw [hrR, hrG .x1 (by decide), hx1P]) (by rw [hmR, hmG]; exact hoP)
      (by rw [hcsR, hcsG]; exact ⟨by decide, by decide, by decide, by decide⟩)
      hInv (fun pEnv hpEnv hAcc => by
        simp only [h, canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hpEnv hAcc; simp only [bindParams, wordToCanonVal, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.take, List.map, List.zip, List.zipWith, Option.some.injEq, ↓reduceIte] at hpEnv; subst hpEnv
        unfold evalProp at hAcc
        simp [hNe, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)

end LeaseTimerRv64Proof

private theorem candidateWords_len : candidateWords.length = 145 := by decide +kernel

theorem candidate_total_correct :
  WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by rw [candidateWords_len]; decide, by decide, by decide, ?_, ?_⟩
  · intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide,
             fun ec hec => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hec; try (rcases hec with rfl; decide)⟩
  · intro st hIdx hh a0 a1 a2 eTape soTape
    dsimp only
    intro hStLen hInv hDom
    have hLen9 : st.length = 9 := hStLen
    have hIdx5 : hIdx < 5 := hh
    rcases st with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, _ | ⟨s8, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try (simp at hLen9)
    match hIdx, hIdx5 with
    | 0, _ => exact LeaseTimerRv64Proof.prove_acquire s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 eTape soTape hInv hDom
    | 1, _ => exact LeaseTimerRv64Proof.prove_authorize s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 eTape soTape hInv hDom
    | 2, _ => exact LeaseTimerRv64Proof.prove_release s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 eTape soTape hInv hDom
    | 3, _ => exact LeaseTimerRv64Proof.prove_tick_clock s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 eTape soTape hInv hDom
    | 4, _ => exact LeaseTimerRv64Proof.prove_revalidate s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 eTape soTape hInv hDom

theorem candidate_budget_ok :
  WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 9 9 := by
  refine ⟨rfl, by decide, rfl, by decide, ⟨by decide, by decide, by decide, by decide⟩,
          by rw [candidateWords_len]; decide, by decide, by decide, by rw [candidateWords_len]; decide, by decide, ?_, ?_, ?_⟩
  · intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro n hn1 hn2
    have hn : n = 9 := by omega
    subst hn
    decide
  · intro kv hkv
    simp only [canonicalDeploy, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    trivial

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior := by
  let s0 := LeaseTimerRv64Proof.mkEnv 0#64 0#64 0#64 1#64 1#64 1#64 0#64 1#64 0#64
  let s1 := LeaseTimerRv64Proof.mkEnv 101#64 1#64 10#64 1#64 1#64 1#64 0#64 1#64 0#64
  have hInit0 : (toTransitionContract canonicalBehavior).init s0 := by
    refine ⟨rfl, ?_⟩
    intro sf hsf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf
    rcases hsf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  have hReach0 : Reachable (toTransitionContract canonicalBehavior) s0 :=
    ⟨s0, hInit0, ReachableFrom.refl s0⟩
  refine ⟨⟨s0, hInit0⟩, ⟨s0, ("acquire", [.u64 101, .u64 10, .u64 1]), s1, .u64 1,
      [("acquired", [.u64 101, .u64 1, .u64 10])], hReach0, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨_, List.Mem.head _, rfl, [("holder_id", .u64 101), ("ttl", .u64 10), ("clock_epoch", .u64 1)], rfl, rfl⟩
  · refine ⟨_, List.Mem.head _, rfl, [("holder_id", .u64 101), ("ttl", .u64 10), ("clock_epoch", .u64 1)], rfl, rfl⟩
  · refine ⟨_, List.Mem.head _, rfl, [("holder_id", .u64 101), ("ttl", .u64 10), ("clock_epoch", .u64 1)], rfl, ?_, rfl, rfl, rfl, ?_⟩
    · intro sf hsf hNotC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf hNotC
      rcases hsf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> simp at hNotC
    · intro c hc; simp at hc
  · intro _
    refine ⟨s0, ("authorize", [.u64 101, .u64 1, .u64 0]), s0, .u64 0, [], hReach0, ?_, ?_, ?_⟩
    · refine ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, [("holder_id", .u64 101), ("req_epoch", .u64 1), ("clock_tick", .u64 0)], rfl, rfl⟩
    · rintro ⟨h', hh', hnm, pEnv, hpEnv, hacc⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'
      rcases hh' with rfl | rfl | rfl | rfl | rfl <;> (try simp at hnm)
      simp [bindParams] at hpEnv; subst hpEnv
      unfold evalProp at hacc
      have hEval : WrelaCore.Core.Canonical.evalExpr CANON_EVAL_FUEL s0
          ([("holder_id", .u64 101), ("req_epoch", .u64 1), ("clock_tick", .u64 0)] ++ s0) s0
          ((match canonicalBehavior with | .transition t => t.handlers | _ => [])[1]'(by decide)).accept = some (.bool false) := rfl
      simp only [canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hEval; rw [hEval] at hacc
      simp at hacc
    · refine ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, [("holder_id", .u64 101), ("req_epoch", .u64 1), ("clock_tick", .u64 0)], rfl, fun _ _ _ => rfl, ?_, rfl, rfl⟩
      intro hacc
      unfold evalProp at hacc
      have hEval : WrelaCore.Core.Canonical.evalExpr CANON_EVAL_FUEL s0
          ([("holder_id", .u64 101), ("req_epoch", .u64 1), ("clock_tick", .u64 0)] ++ s0) s0
          ((match canonicalBehavior with | .transition t => t.handlers | _ => [])[1]'(by decide)).accept = some (.bool false) := rfl
      simp only [canonicalBehavior, List.getElem_cons_zero, List.getElem_cons_succ] at hEval; rw [hEval] at hacc
      simp at hacc
