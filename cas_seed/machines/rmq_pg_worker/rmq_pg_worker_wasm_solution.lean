/-
  Zero-sorry 6-kernel Wasm (`wasm_int`) `Solution.lean` for `specs/machines/rmq_pg_worker.wrela`.
  Proves `TotalCorrectWasmCanon`, `WithinBudgetWasmCanon`, and `NonVacuous` over the exact
  1,130-byte `wasm_int` worker module (`rmq_pg_worker.wasm`), sharing the EXACT IDENTICAL
  `canonicalBehavior` (`BehaviorId`) as the RV64IM worker binary (`rmq_pg_worker_rv64.bin`).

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
  WrelaCore.Core.Canonical.CanonBehavior.transition { name := "rmq_pg_worker", states := [{ durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "processed_mask", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "committed_count", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "has_pending_ack", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "pending_ack_tag", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "pending_ack_msg", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.ephemeral, name := "has_inflight", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.ephemeral, name := "inflight_tag", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.ephemeral, name := "inflight_msg", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.ephemeral, name := "inflight_payload", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }], handlers := [{ name := "rmq_deliver", params := [{ name := "delivery_tag", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "msg_id", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "payload", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "delivery_tag") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "msg_id") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 64))), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_pending_ack") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shr (WrelaCore.Core.Canonical.CanonExpr.var "processed_mask") (WrelaCore.Core.Canonical.CanonExpr.var "msg_id")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))), changes := ["has_inflight", "inflight_tag", "inflight_msg", "inflight_payload"], emits := [{ name := "pg_begin", args := [(WrelaCore.Core.Canonical.CanonExpr.var "delivery_tag")] }, { name := "pg_upsert_if_absent", args := [(WrelaCore.Core.Canonical.CanonExpr.var "delivery_tag"), (WrelaCore.Core.Canonical.CanonExpr.var "msg_id"), (WrelaCore.Core.Canonical.CanonExpr.var "payload")] }, { name := "pg_commit", args := [(WrelaCore.Core.Canonical.CanonExpr.var "delivery_tag")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_tag") (WrelaCore.Core.Canonical.CanonExpr.var "delivery_tag"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_msg") (WrelaCore.Core.Canonical.CanonExpr.var "msg_id"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_payload") (WrelaCore.Core.Canonical.CanonExpr.var "payload"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "delivery_tag"))) }, { name := "ack_duplicate", params := [{ name := "delivery_tag", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "msg_id", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "delivery_tag") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "msg_id") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 64))), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shr (WrelaCore.Core.Canonical.CanonExpr.var "processed_mask") (WrelaCore.Core.Canonical.CanonExpr.var "msg_id")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)), changes := [], emits := [{ name := "rmq_ack", args := [(WrelaCore.Core.Canonical.CanonExpr.var "delivery_tag")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "delivery_tag")) }, { name := "pg_commit_committed", params := [{ name := "tx_id", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "tx_id") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "tx_id") (WrelaCore.Core.Canonical.CanonExpr.var "inflight_tag"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_pending_ack") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))), changes := ["processed_mask", "committed_count", "has_pending_ack", "pending_ack_tag", "pending_ack_msg", "has_inflight", "inflight_tag", "inflight_msg", "inflight_payload"], emits := [], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "processed_mask") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitOr (WrelaCore.Core.Canonical.CanonExpr.old "processed_mask") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shl (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1) (WrelaCore.Core.Canonical.CanonExpr.old "inflight_msg")))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "committed_count") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.old "committed_count") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "has_pending_ack") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "pending_ack_tag") (WrelaCore.Core.Canonical.CanonExpr.var "tx_id"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "pending_ack_msg") (WrelaCore.Core.Canonical.CanonExpr.old "inflight_msg"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_tag") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_msg") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_payload") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "tx_id"))) }, { name := "drain_outbox_ack", params := [{ name := "tag", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "tag") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_pending_ack") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "tag") (WrelaCore.Core.Canonical.CanonExpr.var "pending_ack_tag"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shr (WrelaCore.Core.Canonical.CanonExpr.var "processed_mask") (WrelaCore.Core.Canonical.CanonExpr.var "pending_ack_msg")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))), changes := ["has_pending_ack", "pending_ack_tag", "pending_ack_msg"], emits := [{ name := "rmq_ack", args := [(WrelaCore.Core.Canonical.CanonExpr.var "tag")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "has_pending_ack") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "pending_ack_tag") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "pending_ack_msg") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "tag"))) }, { name := "pg_commit_deadlocked", params := [{ name := "tx_id", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "tx_id") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "tx_id") (WrelaCore.Core.Canonical.CanonExpr.var "inflight_tag"))), changes := ["has_inflight", "inflight_tag", "inflight_msg", "inflight_payload"], emits := [{ name := "pg_rollback", args := [(WrelaCore.Core.Canonical.CanonExpr.var "tx_id")] }, { name := "rmq_nack_requeue", args := [(WrelaCore.Core.Canonical.CanonExpr.var "tx_id")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_tag") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_msg") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_payload") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "tx_id"))) }, { name := "pg_commit_timeout_ambiguous", params := [{ name := "tx_id", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "tx_id") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "tx_id") (WrelaCore.Core.Canonical.CanonExpr.var "inflight_tag"))), changes := ["has_inflight", "inflight_tag", "inflight_msg", "inflight_payload"], emits := [{ name := "pg_rollback", args := [(WrelaCore.Core.Canonical.CanonExpr.var "tx_id")] }, { name := "rmq_nack_requeue", args := [(WrelaCore.Core.Canonical.CanonExpr.var "tx_id")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_tag") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_msg") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_payload") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "tx_id"))) }], invariants := [(WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "committed_count") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 64)), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "committed_count") (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.countQ "m" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 64) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shr (WrelaCore.Core.Canonical.CanonExpr.var "processed_mask") (WrelaCore.Core.Canonical.CanonExpr.var "m")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)))), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "inflight_msg") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 64)), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "pending_ack_msg") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 64)), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.or (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_pending_ack") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_pending_ack") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.or (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.imp (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "inflight_tag") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.imp (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "inflight_tag") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shr (WrelaCore.Core.Canonical.CanonExpr.var "processed_mask") (WrelaCore.Core.Canonical.CanonExpr.var "inflight_msg")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.imp (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_pending_ack") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "pending_ack_tag") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.imp (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_pending_ack") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "pending_ack_tag") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shr (WrelaCore.Core.Canonical.CanonExpr.var "processed_mask") (WrelaCore.Core.Canonical.CanonExpr.var "pending_ack_msg")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))))], conserves := [], releases := [] }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "wasm_int", stepBudget := { linNum := 8, linDen := 1, logMul := 0, quadMul := 0, constVal := 512 }, maxEffects := 4, maxMemBytes := 2359296, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [("audit_tier", "canonical")] }

def candidateContract : WrelaTargets.Isa.WasmTarget.WasmAppContract :=
  { profile := .wasm_int_private, layout := WrelaTargets.Isa.WasmTarget.standardPrivateLayout, entryName := "handle_frame", entrySig := .i32PairToI32, expectedDigest := some [0x35, 0x7c, 0x96, 0x23, 0x8f, 0x63, 0x93, 0xa5, 0xdc, 0xb8, 0xa2, 0xc1, 0x89, 0x15, 0x26, 0x2f, 0x0b, 0xea, 0x72, 0x90, 0xa9, 0x99, 0x47, 0x27, 0xa5, 0x3c, 0xb0, 0x9f, 0x8b, 0x28, 0x19, 0x65], fuelLimit := 512, costBound := { alu := 96, mem := 28, branch := 20, mulDiv := 0, call := 0 } }

set_option maxRecDepth 8192 in
def candidateBytes : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x02, 0x01, 0x00, 0x05, 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x00, 0x0a, 0xb1, 0x08, 0x01, 0xae, 0x08, 0x01, 0x05, 0x7e, 0x20, 0x00, 0x41, 0x01, 0x46, 0x04, 0x40, 0x20, 0x01, 0x41, 0x20, 0x46, 0x04, 0x40, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x02, 0x41, 0x88, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x41, 0x90, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x04, 0x41, 0x98, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x05, 0x05, 0x20, 0x01, 0x41, 0x18, 0x46, 0x04, 0x40, 0x42, 0x00, 0x21, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x41, 0x88, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x04, 0x41, 0x90, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x05, 0x05, 0x41, 0x7f, 0x0f, 0x0b, 0x0b, 0x05, 0x20, 0x00, 0x41, 0x02, 0x46, 0x04, 0x40, 0x20, 0x01, 0x41, 0x10, 0x46, 0x04, 0x40, 0x42, 0x01, 0x21, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x41, 0x88, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x04, 0x05, 0x41, 0x7f, 0x0f, 0x0b, 0x05, 0x20, 0x01, 0x41, 0x08, 0x46, 0x04, 0x40, 0x20, 0x00, 0x41, 0x03, 0x46, 0x04, 0x40, 0x42, 0x02, 0x21, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x05, 0x20, 0x00, 0x41, 0x04, 0x46, 0x04, 0x40, 0x42, 0x03, 0x21, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x05, 0x20, 0x00, 0x41, 0x05, 0x46, 0x04, 0x40, 0x42, 0x04, 0x21, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x05, 0x20, 0x00, 0x41, 0x06, 0x46, 0x04, 0x40, 0x42, 0x05, 0x21, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x05, 0x41, 0x7f, 0x0f, 0x0b, 0x0b, 0x0b, 0x0b, 0x05, 0x41, 0x7f, 0x0f, 0x0b, 0x0b, 0x0b, 0x20, 0x03, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x02, 0x50, 0x04, 0x40, 0x20, 0x04, 0x42, 0xc0, 0x00, 0x5a, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xa8, 0x20, 0x29, 0x03, 0x00, 0x42, 0x00, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x90, 0x20, 0x29, 0x03, 0x00, 0x42, 0x00, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x80, 0x20, 0x29, 0x03, 0x00, 0x20, 0x04, 0x88, 0x42, 0x01, 0x83, 0x42, 0x00, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xa8, 0x20, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0xb0, 0x20, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0xb8, 0x20, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0xc0, 0x20, 0x20, 0x05, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x80, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0xc0, 0x81, 0x01, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x90, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x98, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xa0, 0xc0, 0x81, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0xa8, 0xc0, 0x81, 0x01, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0xb0, 0xc0, 0x81, 0x01, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0xb8, 0xc0, 0x81, 0x01, 0x20, 0x05, 0x37, 0x03, 0x00, 0x41, 0xc0, 0xc0, 0x81, 0x01, 0x42, 0x02, 0x37, 0x03, 0x00, 0x41, 0xc8, 0xc0, 0x81, 0x01, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0xd0, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xd8, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0x80, 0x80, 0x80, 0x06, 0x0f, 0x0b, 0x20, 0x02, 0x42, 0x01, 0x51, 0x04, 0x40, 0x20, 0x04, 0x42, 0xc0, 0x00, 0x5a, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x80, 0x20, 0x29, 0x03, 0x00, 0x20, 0x04, 0x88, 0x42, 0x01, 0x83, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x80, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0xc0, 0x81, 0x01, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x90, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x98, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0x80, 0x80, 0x80, 0x02, 0x0f, 0x0b, 0x20, 0x02, 0x42, 0x02, 0x51, 0x04, 0x40, 0x41, 0xa8, 0x20, 0x29, 0x03, 0x00, 0x42, 0x01, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xb0, 0x20, 0x29, 0x03, 0x00, 0x20, 0x03, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x90, 0x20, 0x29, 0x03, 0x00, 0x42, 0x00, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xb8, 0x20, 0x29, 0x03, 0x00, 0x21, 0x06, 0x41, 0x80, 0x20, 0x41, 0x80, 0x20, 0x29, 0x03, 0x00, 0x42, 0x01, 0x20, 0x06, 0x86, 0x84, 0x37, 0x03, 0x00, 0x41, 0x88, 0x20, 0x41, 0x88, 0x20, 0x29, 0x03, 0x00, 0x42, 0x01, 0x7c, 0x37, 0x03, 0x00, 0x41, 0x90, 0x20, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0x98, 0x20, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0xa0, 0x20, 0x20, 0x06, 0x37, 0x03, 0x00, 0x41, 0xa8, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xb0, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xb8, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xc0, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x08, 0x0f, 0x0b, 0x20, 0x02, 0x42, 0x03, 0x51, 0x04, 0x40, 0x41, 0x90, 0x20, 0x29, 0x03, 0x00, 0x42, 0x01, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x29, 0x03, 0x00, 0x20, 0x03, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x80, 0x20, 0x29, 0x03, 0x00, 0x41, 0xa0, 0x20, 0x29, 0x03, 0x00, 0x88, 0x42, 0x01, 0x83, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x90, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x98, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xa0, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x80, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0xc0, 0x81, 0x01, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x90, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x98, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0x80, 0x80, 0x80, 0x02, 0x0f, 0x0b, 0x20, 0x02, 0x42, 0x04, 0x51, 0x20, 0x02, 0x42, 0x05, 0x51, 0x72, 0x04, 0x40, 0x41, 0xa8, 0x20, 0x29, 0x03, 0x00, 0x42, 0x01, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xb0, 0x20, 0x29, 0x03, 0x00, 0x20, 0x03, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xa8, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xb0, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xb8, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xc0, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x80, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0xc0, 0x81, 0x01, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x90, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x98, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xa0, 0xc0, 0x81, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0xa8, 0xc0, 0x81, 0x01, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0xb0, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xb8, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0x80, 0x80, 0x80, 0x04, 0x0f, 0x0b, 0x41, 0x7f, 0x0b]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 96 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 28 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 20 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

set_option maxRecDepth 8192 in
theorem candidate_bytes_exact :
  candidateBytes = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x02, 0x01, 0x00, 0x05, 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x00, 0x0a, 0xb1, 0x08, 0x01, 0xae, 0x08, 0x01, 0x05, 0x7e, 0x20, 0x00, 0x41, 0x01, 0x46, 0x04, 0x40, 0x20, 0x01, 0x41, 0x20, 0x46, 0x04, 0x40, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x02, 0x41, 0x88, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x41, 0x90, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x04, 0x41, 0x98, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x05, 0x05, 0x20, 0x01, 0x41, 0x18, 0x46, 0x04, 0x40, 0x42, 0x00, 0x21, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x41, 0x88, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x04, 0x41, 0x90, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x05, 0x05, 0x41, 0x7f, 0x0f, 0x0b, 0x0b, 0x05, 0x20, 0x00, 0x41, 0x02, 0x46, 0x04, 0x40, 0x20, 0x01, 0x41, 0x10, 0x46, 0x04, 0x40, 0x42, 0x01, 0x21, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x41, 0x88, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x04, 0x05, 0x41, 0x7f, 0x0f, 0x0b, 0x05, 0x20, 0x01, 0x41, 0x08, 0x46, 0x04, 0x40, 0x20, 0x00, 0x41, 0x03, 0x46, 0x04, 0x40, 0x42, 0x02, 0x21, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x05, 0x20, 0x00, 0x41, 0x04, 0x46, 0x04, 0x40, 0x42, 0x03, 0x21, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x05, 0x20, 0x00, 0x41, 0x05, 0x46, 0x04, 0x40, 0x42, 0x04, 0x21, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x05, 0x20, 0x00, 0x41, 0x06, 0x46, 0x04, 0x40, 0x42, 0x05, 0x21, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00, 0x21, 0x03, 0x05, 0x41, 0x7f, 0x0f, 0x0b, 0x0b, 0x0b, 0x0b, 0x05, 0x41, 0x7f, 0x0f, 0x0b, 0x0b, 0x0b, 0x20, 0x03, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x02, 0x50, 0x04, 0x40, 0x20, 0x04, 0x42, 0xc0, 0x00, 0x5a, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xa8, 0x20, 0x29, 0x03, 0x00, 0x42, 0x00, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x90, 0x20, 0x29, 0x03, 0x00, 0x42, 0x00, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x80, 0x20, 0x29, 0x03, 0x00, 0x20, 0x04, 0x88, 0x42, 0x01, 0x83, 0x42, 0x00, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xa8, 0x20, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0xb0, 0x20, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0xb8, 0x20, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0xc0, 0x20, 0x20, 0x05, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x80, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0xc0, 0x81, 0x01, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x90, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x98, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xa0, 0xc0, 0x81, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0xa8, 0xc0, 0x81, 0x01, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0xb0, 0xc0, 0x81, 0x01, 0x20, 0x04, 0x37, 0x03, 0x00, 0x41, 0xb8, 0xc0, 0x81, 0x01, 0x20, 0x05, 0x37, 0x03, 0x00, 0x41, 0xc0, 0xc0, 0x81, 0x01, 0x42, 0x02, 0x37, 0x03, 0x00, 0x41, 0xc8, 0xc0, 0x81, 0x01, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0xd0, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xd8, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0x80, 0x80, 0x80, 0x06, 0x0f, 0x0b, 0x20, 0x02, 0x42, 0x01, 0x51, 0x04, 0x40, 0x20, 0x04, 0x42, 0xc0, 0x00, 0x5a, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x80, 0x20, 0x29, 0x03, 0x00, 0x20, 0x04, 0x88, 0x42, 0x01, 0x83, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x80, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0xc0, 0x81, 0x01, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x90, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x98, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0x80, 0x80, 0x80, 0x02, 0x0f, 0x0b, 0x20, 0x02, 0x42, 0x02, 0x51, 0x04, 0x40, 0x41, 0xa8, 0x20, 0x29, 0x03, 0x00, 0x42, 0x01, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xb0, 0x20, 0x29, 0x03, 0x00, 0x20, 0x03, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x90, 0x20, 0x29, 0x03, 0x00, 0x42, 0x00, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xb8, 0x20, 0x29, 0x03, 0x00, 0x21, 0x06, 0x41, 0x80, 0x20, 0x41, 0x80, 0x20, 0x29, 0x03, 0x00, 0x42, 0x01, 0x20, 0x06, 0x86, 0x84, 0x37, 0x03, 0x00, 0x41, 0x88, 0x20, 0x41, 0x88, 0x20, 0x29, 0x03, 0x00, 0x42, 0x01, 0x7c, 0x37, 0x03, 0x00, 0x41, 0x90, 0x20, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0x98, 0x20, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0xa0, 0x20, 0x20, 0x06, 0x37, 0x03, 0x00, 0x41, 0xa8, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xb0, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xb8, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xc0, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x08, 0x0f, 0x0b, 0x20, 0x02, 0x42, 0x03, 0x51, 0x04, 0x40, 0x41, 0x90, 0x20, 0x29, 0x03, 0x00, 0x42, 0x01, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x98, 0x20, 0x29, 0x03, 0x00, 0x20, 0x03, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x80, 0x20, 0x29, 0x03, 0x00, 0x41, 0xa0, 0x20, 0x29, 0x03, 0x00, 0x88, 0x42, 0x01, 0x83, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x90, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x98, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xa0, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x80, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0xc0, 0x81, 0x01, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x90, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x98, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0x80, 0x80, 0x80, 0x02, 0x0f, 0x0b, 0x20, 0x02, 0x42, 0x04, 0x51, 0x20, 0x02, 0x42, 0x05, 0x51, 0x72, 0x04, 0x40, 0x41, 0xa8, 0x20, 0x29, 0x03, 0x00, 0x42, 0x01, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xb0, 0x20, 0x29, 0x03, 0x00, 0x20, 0x03, 0x52, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xa8, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xb0, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xb8, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xc0, 0x20, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x80, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0xc0, 0x81, 0x01, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0x90, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x98, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xa0, 0xc0, 0x81, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0xa8, 0xc0, 0x81, 0x01, 0x20, 0x03, 0x37, 0x03, 0x00, 0x41, 0xb0, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0xb8, 0xc0, 0x81, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x88, 0x80, 0x80, 0x80, 0x04, 0x0f, 0x0b, 0x41, 0x7f, 0x0b] := rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 96 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 28 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 20 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := rfl

section RmqPgWorkerWasmProof

/-! ### 1. Exact Wasm Module AST, Encoding Roundtrip & Validation -/

private def workerSha256 : List UInt8 :=
  [0x35, 0x7c, 0x96, 0x23, 0x8f, 0x63, 0x93, 0xa5, 0xdc, 0xb8, 0xa2, 0xc1, 0x89, 0x15, 0x26, 0x2f,
   0x0b, 0xea, 0x72, 0x90, 0xa9, 0x99, 0x47, 0x27, 0xa5, 0x3c, 0xb0, 0x9f, 0x8b, 0x28, 0x19, 0x65]

private def ma8 : MemArg := { align := 3, offset := 0 }
private def ld64 (addr : BitVec 32) : List Instr := [.i32_const addr, .i64_load ma8]
private def st64Const (addr : BitVec 32) (v : BitVec 64) : List Instr := [.i32_const addr, .i64_const v, .i64_store ma8]
private def st64Local (addr : BitVec 32) (l : Nat) : List Instr := [.i32_const addr, .local_get l, .i64_store ma8]
private def retNeg1 : List Instr := [.i32_const 0xFFFFFFFF#32, .return_]

private def h0Body : List Instr :=
  [ .local_get 4, .i64_const 64#64, .i64_ge_u, .if_ .empty retNeg1 none ] ++
  ld64 0x001028#32 ++ [.i64_const 0#64, .i64_ne, .if_ .empty retNeg1 none] ++
  ld64 0x001010#32 ++ [.i64_const 0#64, .i64_ne, .if_ .empty retNeg1 none] ++
  ld64 0x001000#32 ++ [.local_get 4, .i64_shr_u, .i64_const 1#64, .i64_and, .i64_const 0#64, .i64_ne, .if_ .empty retNeg1 none] ++
  st64Const 0x001028#32 1#64 ++
  st64Local 0x001030#32 3 ++
  st64Local 0x001038#32 4 ++
  st64Local 0x001040#32 5 ++
  st64Local 0x104000#32 3 ++
  st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++ st64Const 0x206010#32 0#64 ++ st64Const 0x206018#32 0#64 ++
  st64Const 0x206020#32 1#64 ++ st64Local 0x206028#32 3 ++ st64Local 0x206030#32 4 ++ st64Local 0x206038#32 5 ++
  st64Const 0x206040#32 2#64 ++ st64Local 0x206048#32 3 ++ st64Const 0x206050#32 0#64 ++ st64Const 0x206058#32 0#64 ++
  [.i32_const 0x60000008#32, .return_]

private def h1Body : List Instr :=
  [ .local_get 4, .i64_const 64#64, .i64_ge_u, .if_ .empty retNeg1 none ] ++
  ld64 0x001000#32 ++ [.local_get 4, .i64_shr_u, .i64_const 1#64, .i64_and, .i64_eqz, .if_ .empty retNeg1 none] ++
  st64Local 0x104000#32 3 ++
  st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++ st64Const 0x206010#32 0#64 ++ st64Const 0x206018#32 0#64 ++
  [.i32_const 0x20000008#32, .return_]

private def h2Body : List Instr :=
  ld64 0x001028#32 ++ [.i64_const 1#64, .i64_ne, .if_ .empty retNeg1 none] ++
  ld64 0x001030#32 ++ [.local_get 3, .i64_ne, .if_ .empty retNeg1 none] ++
  ld64 0x001010#32 ++ [.i64_const 0#64, .i64_ne, .if_ .empty retNeg1 none] ++
  ld64 0x001038#32 ++ [.local_set 6] ++
  [.i32_const 0x001000#32] ++ ld64 0x001000#32 ++ [.i64_const 1#64, .local_get 6, .i64_shl, .i64_or, .i64_store ma8] ++
  [.i32_const 0x001008#32] ++ ld64 0x001008#32 ++ [.i64_const 1#64, .i64_add, .i64_store ma8] ++
  st64Const 0x001010#32 1#64 ++
  st64Local 0x001018#32 3 ++
  st64Local 0x001020#32 6 ++
  st64Const 0x001028#32 0#64 ++
  st64Const 0x001030#32 0#64 ++
  st64Const 0x001038#32 0#64 ++
  st64Const 0x001040#32 0#64 ++
  st64Local 0x104000#32 3 ++
  [.i32_const 0x00000008#32, .return_]

private def h3Body : List Instr :=
  ld64 0x001010#32 ++ [.i64_const 1#64, .i64_ne, .if_ .empty retNeg1 none] ++
  ld64 0x001018#32 ++ [.local_get 3, .i64_ne, .if_ .empty retNeg1 none] ++
  ld64 0x001000#32 ++ ld64 0x001020#32 ++ [.i64_shr_u, .i64_const 1#64, .i64_and, .i64_eqz, .if_ .empty retNeg1 none] ++
  st64Const 0x001010#32 0#64 ++
  st64Const 0x001018#32 0#64 ++
  st64Const 0x001020#32 0#64 ++
  st64Local 0x104000#32 3 ++
  st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++ st64Const 0x206010#32 0#64 ++ st64Const 0x206018#32 0#64 ++
  [.i32_const 0x20000008#32, .return_]

private def h45Body : List Instr :=
  ld64 0x001028#32 ++ [.i64_const 1#64, .i64_ne, .if_ .empty retNeg1 none] ++
  ld64 0x001030#32 ++ [.local_get 3, .i64_ne, .if_ .empty retNeg1 none] ++
  st64Const 0x001028#32 0#64 ++
  st64Const 0x001030#32 0#64 ++
  st64Const 0x001038#32 0#64 ++
  st64Const 0x001040#32 0#64 ++
  st64Local 0x104000#32 3 ++
  st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++ st64Const 0x206010#32 0#64 ++ st64Const 0x206018#32 0#64 ++
  st64Const 0x206020#32 1#64 ++ st64Local 0x206028#32 3 ++ st64Const 0x206030#32 0#64 ++ st64Const 0x206038#32 0#64 ++
  [.i32_const 0x40000008#32, .return_]

private def postDispatchTail : List Instr :=
  [ .local_get 3, .i64_eqz, .if_ .empty retNeg1 none
  , .local_get 2, .i64_eqz, .if_ .empty h0Body none
  , .local_get 2, .i64_const 1#64, .i64_eq, .if_ .empty h1Body none
  , .local_get 2, .i64_const 2#64, .i64_eq, .if_ .empty h2Body none
  , .local_get 2, .i64_const 3#64, .i64_eq, .if_ .empty h3Body none
  , .local_get 2, .i64_const 4#64, .i64_eq
  , .local_get 2, .i64_const 5#64, .i64_eq
  , .i32_or
  , .if_ .empty h45Body none
  , .i32_const 0xFFFFFFFF#32 ]

private def workerWasmBody : List Instr :=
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
            [ .local_get 1, .i32_const 16#32, .i32_eq
            , .if_ .empty
                ([.i64_const 1#64, .local_set 2] ++
                 ld64 0x002000#32 ++ [.local_set 3] ++
                 ld64 0x002008#32 ++ [.local_set 4])
                (some retNeg1) ]
            (some
              [ .local_get 1, .i32_const 8#32, .i32_eq
              , .if_ .empty
                  ([ .local_get 0, .i32_const 3#32, .i32_eq
                   , .if_ .empty
                       ([.i64_const 2#64, .local_set 2] ++ ld64 0x002000#32 ++ [.local_set 3])
                       (some
                         [ .local_get 0, .i32_const 4#32, .i32_eq
                         , .if_ .empty
                             ([.i64_const 3#64, .local_set 2] ++ ld64 0x002000#32 ++ [.local_set 3])
                             (some
                               [ .local_get 0, .i32_const 5#32, .i32_eq
                               , .if_ .empty
                                   ([.i64_const 4#64, .local_set 2] ++ ld64 0x002000#32 ++ [.local_set 3])
                                   (some
                                     [ .local_get 0, .i32_const 6#32, .i32_eq
                                     , .if_ .empty
                                         ([.i64_const 5#64, .local_set 2] ++ ld64 0x002000#32 ++ [.local_set 3])
                                         (some retNeg1) ]) ]) ]) ])
                  (some retNeg1) ]) ]) ] ++ postDispatchTail

private def workerWasmMod : WasmModule :=
  { types := [{ params := [.i32, .i32], results := [.i32] }]
    funcs := [0]
    memory := some { minPages := 36, maxPages := 36 }
    exports :=
      [ { name := "memory", desc := .mem 0 }
      , { name := "handle_frame", desc := .func 0 } ]
    codes :=
      [ { locals := [{ count := 5, ty := .i64 }]
          body := workerWasmBody } ] }

private theorem worker_bytes_eq_encode : candidateBytes = encodeModule workerWasmMod := by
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

private theorem worker_mod_encodable : workerWasmMod.Encodable := by
  refine ⟨by decide, ?_, by decide, by decide, ?_, by decide, ?_, by decide, ?_,
          by decide +kernel, by decide, ?_, by decide +kernel⟩
  · intro ft hft; simp [workerWasmMod] at hft; subst hft; decide
  · intro f hf; simp [workerWasmMod] at hf; subst hf; decide
  · intro lim hlim; simp [workerWasmMod] at hlim; subst hlim; decide
  · intro e he
    simp [workerWasmMod] at he
    rcases he with rfl | rfl <;> exact ⟨by decide +kernel, by decide, by decide +kernel⟩
  · intro fb hfb
    simp [workerWasmMod] at hfb; subst hfb
    refine ⟨by decide, ?_, checkInstrsEnc_sound workerWasmBody (by decide +kernel), by decide +kernel⟩
    intro d hd; simp at hd; subst hd; decide

private theorem worker_decode_ok : decodeModule candidateBytes = .ok workerWasmMod := by
  rw [worker_bytes_eq_encode]
  exact decodeModule_encodeModule workerWasmMod worker_mod_encodable

private theorem worker_validate_mod_ok :
    validateModule workerWasmMod = .ok { mod := workerWasmMod } := by
  have h : (validateFuncList workerWasmMod workerWasmMod.funcs workerWasmMod.codes).isOk = true := by
    decide +kernel
  unfold validateModule
  cases hf : validateFuncList workerWasmMod workerWasmMod.funcs workerWasmMod.codes with
  | error e => rw [hf] at h; cases h
  | ok u => cases u; rfl

private theorem worker_validate_private_ok :
    validatePrivateApp candidateContract candidateBytes (some workerSha256) =
      .ok { mod := workerWasmMod } := by
  unfold validatePrivateApp validatePrivateAppBody
  rw [worker_decode_ok]
  dsimp only
  rw [worker_validate_mod_ok]
  rfl

/-! ### 2. Bitset, Popcount & Worker Invariant Helpers -/

private abbrev Word64 := BitVec 64

private theorem ofNat64_toNat_eq (w : Word64) : BitVec.ofNat 64 w.toNat = w :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt])

private theorem getLsbD_one_ne_zero (j : Nat) (hj : j ≠ 0) : (1#64).getLsbD j = false := by
  cases j with
  | zero => exact absurd rfl hj
  | succ k => simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]

private def bitOf (w : Word64) (i : Nat) : Bool :=
  (((w >>> i) &&& 1#64) == 1#64)

private theorem bitOf_eq_getLsbD (w : Word64) (i : Nat) (_hi : i < 64) :
    bitOf w i = w.getLsbD i := by
  unfold bitOf
  have hBit : ((w >>> i) &&& 1#64) = if w.getLsbD i then 1#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    by_cases hj0 : j = 0
    · cases hw : w.getLsbD i <;> simp [hj0, hw]
    · have h1 := getLsbD_one_ne_zero j hj0
      cases w.getLsbD i <;> simp [h1]
  rw [hBit]
  cases w.getLsbD i <;> rfl

private theorem bit_and_1_cases (w : Word64) (i : Nat) (hi : i < 64) :
    ((w >>> i) &&& 1#64) = if bitOf w i then 1#64 else 0#64 := by
  rw [bitOf_eq_getLsbD w i hi]
  apply BitVec.eq_of_getLsbD_eq
  intro j
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  by_cases hj0 : j = 0
  · cases hw : w.getLsbD i <;> simp [hj0, hw]
  · have h1 := getLsbD_one_ne_zero j hj0
    cases w.getLsbD i <;> simp [h1]

private theorem nat_shr_mod2_eq (w : Word64) (i : Nat) :
    w.toNat >>> i % 2 = ((w >>> i) &&& 1#64).toNat := by
  simp [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.and_one_is_mod]

private theorem bitOf_or_shl (w : Word64) (s i : Nat) (hs : s < 64) (hi : i < 64) :
    bitOf (w ||| (1#64 <<< s)) i = if i = s then true else bitOf w i := by
  rw [bitOf_eq_getLsbD _ i hi, bitOf_eq_getLsbD _ i hi]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases his : i = s
  · subst his; simp [hs]
  · by_cases hlt : i < s
    · simp [his, hlt]
    · have hne : i - s ≠ 0 := by omega
      simp [his, hlt, getLsbD_one_ne_zero (i - s) hne]

private def popcountList (w : Word64) (ks : List Nat) : Nat :=
  ks.foldl (fun acc k => if bitOf w k then acc + 1 else acc) 0

private def popcount64 (w : Word64) : Nat :=
  popcountList w (List.range 64)

private theorem popcountList_cons (w : Word64) (a : Nat) (ks : List Nat) :
    popcountList w (a :: ks) = (if bitOf w a then 1 else 0) + popcountList w ks := by
  unfold popcountList
  suffices ∀ (xs : List Nat) (acc : Nat),
      xs.foldl (fun c k => if bitOf w k then c + 1 else c) acc =
        acc + xs.foldl (fun c k => if bitOf w k then c + 1 else c) 0 by
    simp only [List.foldl_cons]
    cases bitOf w a
    · simp
    · simp only [↓reduceIte, Nat.zero_add]; rw [this ks 1]
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons x rest ih =>
    intro acc
    simp only [List.foldl_cons]
    cases bitOf w x
    · exact ih acc
    · simp only [↓reduceIte, Nat.zero_add]; rw [ih (acc + 1), ih 1]; omega

private theorem popcountList_le_length (w : Word64) (ks : List Nat) :
    popcountList w ks ≤ ks.length := by
  induction ks with
  | nil => simp [popcountList]
  | cons a rest ih =>
    rw [popcountList_cons, List.length_cons]
    cases bitOf w a <;> simp <;> omega

private theorem popcountList_set_bit (w : Word64) (s : Nat) (hs : s < 64) (hZero : bitOf w s = false)
    (ks : List Nat) (hNodup : ks.Nodup) (hBound : ∀ k ∈ ks, k < 64) :
    popcountList (w ||| (1#64 <<< s)) ks =
      popcountList w ks + if s ∈ ks then 1 else 0 := by
  induction ks with
  | nil => simp [popcountList]
  | cons a rest ih =>
    rw [List.nodup_cons] at hNodup
    have ha64 : a < 64 := hBound a (List.Mem.head _)
    have hRestB : ∀ k ∈ rest, k < 64 := fun k hk => hBound k (List.Mem.tail _ hk)
    rw [popcountList_cons, popcountList_cons, ih hNodup.2 hRestB, bitOf_or_shl w s a hs ha64]
    by_cases has : a = s
    · subst has
      have hNotMem : a ∉ rest := hNodup.1
      simp [hZero, hNotMem]; omega
    · have hMemEq : (s ∈ a :: rest) ↔ (s ∈ rest) := by simp [Ne.symm has]
      simp [has, hMemEq]; omega

private theorem popcount64_set_bit (w : Word64) (s : Nat) (hs : s < 64) (hZero : bitOf w s = false) :
    popcount64 (w ||| (1#64 <<< s)) = popcount64 w + 1 := by
  unfold popcount64
  rw [popcountList_set_bit w s hs hZero (List.range 64) List.nodup_range (fun k hk => List.mem_range.mp hk)]
  simp [List.mem_range, hs]

private theorem popcount64_le_64 (w : Word64) : popcount64 w ≤ 64 := by
  simpa [popcount64] using popcountList_le_length w (List.range 64)

private theorem eval_popcount64_expr (w : Word64) (env : CanonEnv)
    (hLookup : envLookup env "processed_mask" = some (.u64 w.toNat)) :
    WrelaCore.Core.Canonical.evalExpr 255 env env env
      (.quant .countQ "m" (.u64Lit 0) (.u64Lit 64)
        (.binOp .eq (.binOp .bitAnd (.binOp .shr (.var "processed_mask") (.var "m")) (.u64Lit 1)) (.u64Lit 1))) =
    some (.u64 (popcount64 w)) := by
  have hLo : WrelaCore.Core.Canonical.evalExpr 254 env env env (.u64Lit 0) = some (.u64 0) := rfl
  have hHi : WrelaCore.Core.Canonical.evalExpr 254 env env env (.u64Lit 64) = some (.u64 64) := rfl
  have h1R : u64InRange 1 = true := by decide
  have hCap : (decide (64 < 0) || decide (64 - 0 > CANON_MAX_LIST_LEN)) = false := by decide
  unfold WrelaCore.Core.Canonical.evalExpr; dsimp only
  rw [hLo, hHi]; dsimp only
  rw [hCap]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.zero_add, List.map_id']
  suffices hFold : ∀ (ks : List Nat) (acc : Nat), (∀ k ∈ ks, k < 64) →
      ks.foldlM (fun c k =>
        match WrelaCore.Core.Canonical.evalExpr 254 env (envBind env "m" (.u64 k)) env
            (.binOp .eq (.binOp .bitAnd (.binOp .shr (.var "processed_mask") (.var "m")) (.u64Lit 1)) (.u64Lit 1)) with
        | some (.bool true) => some (c + 1)
        | some (.bool false) => some c
        | _ => none) acc =
      some (ks.foldl (fun c k => if bitOf w k then c + 1 else c) acc) by
    exact congrArg (Option.map CanonVal.u64) (hFold (List.range 64) 0 (fun k hk => List.mem_range.mp hk))
  intro ks
  induction ks with
  | nil => intro acc _; rfl
  | cons k rest ih =>
    intro acc hks
    have hk : k < 64 := hks k (List.Mem.head _)
    have hBitNat : (((BitVec.ofNat 64 w.toNat >>> k) &&& 1#64).toNat == 1) = bitOf w k := by
      rw [ofNat64_toNat_eq]
      unfold bitOf
      cases hEq : ((w >>> k) &&& 1#64 == 1#64)
      · have hNe : (w >>> k) &&& 1#64 ≠ 1#64 := fun h => by simp [h] at hEq
        have hNeNat : ((w >>> k) &&& 1#64).toNat ≠ 1 := fun h => hNe (BitVec.eq_of_toNat_eq h)
        exact beq_false_of_ne hNeNat
      · have hE : (w >>> k) &&& 1#64 = 1#64 := beq_iff_eq.mp hEq
        rw [hE]; rfl
    have hLkT : envLookup (envBind env "m" (.u64 k)) "processed_mask" = some (.u64 w.toNat) := by
      simpa [envBind, envLookup] using hLookup
    have hLkI : envLookup (envBind env "m" (.u64 k)) "m" = some (.u64 k) := rfl
    have hStep : WrelaCore.Core.Canonical.evalExpr 254 env (envBind env "m" (.u64 k)) env
        (.binOp .eq (.binOp .bitAnd (.binOp .shr (.var "processed_mask") (.var "m")) (.u64Lit 1)) (.u64Lit 1)) =
        some (.bool (bitOf w k)) := by
      simp only [WrelaCore.Core.Canonical.evalExpr, hLkT, hLkI, h1R, evalBinOp,
        evalValEq, hk, ↓reduceIte, Option.map_some]
      rw [ofNat64_toNat_eq, show BitVec.ofNat 64 1 = 1#64 from rfl, hBitNat]
    simp only [List.foldlM_cons, List.foldl_cons, hStep, bind, Option.bind]
    cases bitOf w k
    · exact ih acc (fun x hx => hks x (List.Mem.tail _ hx))
    · exact ih (acc + 1) (fun x hx => hks x (List.Mem.tail _ hx))

private def mkEnv (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word64) : CanonEnv :=
  [ ("processed_mask", .u64 s0.toNat)
  , ("committed_count", .u64 s1.toNat)
  , ("has_pending_ack", .u64 s2.toNat)
  , ("pending_ack_tag", .u64 s3.toNat)
  , ("pending_ack_msg", .u64 s4.toNat)
  , ("has_inflight", .u64 s5.toNat)
  , ("inflight_tag", .u64 s6.toNat)
  , ("inflight_msg", .u64 s7.toNat)
  , ("inflight_payload", .u64 s8.toNat) ]

private structure WorkerInv (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word64) : Prop where
  cnt_le   : s1.toNat ≤ 64
  cnt_pop  : s1.toNat = popcount64 s0
  imsg_lt  : s7.toNat < 64
  pmsg_lt  : s4.toNat < 64
  hasP_bin : s2 = 0#64 ∨ s2 = 1#64
  hasI_bin : s5 = 0#64 ∨ s5 = 1#64
  noI_tag0 : s5 = 0#64 → s6 = 0#64
  inI_ok   : s5 = 1#64 → s6 ≠ 0#64 ∧ bitOf s0 s7.toNat = false
  noP_tag0 : s2 = 0#64 → s3 = 0#64
  inP_ok   : s2 = 1#64 → s3 ≠ 0#64 ∧ bitOf s0 s4.toNat = true

private theorem inv_extract (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word64)
    (hInv : (toTransitionContract canonicalBehavior).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)) :
    WorkerInv s0 s1 s2 s3 s4 s5 s6 s7 s8 := by
  have h1' : s1.toNat ≤ 64 := by
    have hi := hInv _ (List.Mem.head _)
    unfold evalProp at hi
    simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, u64InRange] at hi
    exact hi
  have h2' : s1.toNat = popcount64 s0 := by
    have hi := hInv _ (List.Mem.tail _ (List.Mem.head _))
    unfold evalProp at hi
    dsimp only [CANON_EVAL_FUEL] at hi
    unfold WrelaCore.Core.Canonical.evalExpr at hi
    dsimp only at hi
    have hL : WrelaCore.Core.Canonical.evalExpr 255 (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
        (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8) (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
        (.var "committed_count") = some (.u64 s1.toNat) := rfl
    have hR := eval_popcount64_expr s0 (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8) rfl
    rw [hL, hR] at hi
    simp [evalBinOp, evalValEq] at hi
    exact hi
  have h3' : s7.toNat < 64 := by
    have hi := hInv _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    unfold evalProp at hi
    simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, u64InRange] at hi
    exact hi
  have h4' : s4.toNat < 64 := by
    have hi := hInv _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    unfold evalProp at hi
    simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, u64InRange] at hi
    exact hi
  have h5' : s2 = 0#64 ∨ s2 = 1#64 := by
    have hi := hInv _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    unfold evalProp at hi
    simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hi
    rcases hi with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using h))
    · exact Or.inr (BitVec.eq_of_toNat_eq (by simpa using h))
  have h6' : s5 = 0#64 ∨ s5 = 1#64 := by
    have hi := hInv _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
    unfold evalProp at hi
    simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hi
    rcases hi with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using h))
    · exact Or.inr (BitVec.eq_of_toNat_eq (by simpa using h))
  have h7' : s5 = 0#64 → s6 = 0#64 := by
    intro hs5
    have hi := hInv _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
    unfold evalProp at hi
    simp [hs5, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hi
    exact BitVec.eq_of_toNat_eq (by simpa using hi)
  have h8' : s5 = 1#64 → s6 ≠ 0#64 ∧ bitOf s0 s7.toNat = false := by
    intro hs5
    have hi := hInv _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
    unfold evalProp at hi
    simp [hs5, h3', CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, u64InRange, evalBinOp, evalValEq] at hi
    have h6gt : 0 < s6.toNat := hi.1
    have hmod0 : s0.toNat >>> s7.toNat % 2 = 0 := hi.2
    have h6ne : s6 ≠ 0#64 := fun h => by subst h; simp at h6gt
    have hbf : bitOf s0 s7.toNat = false := by
      rw [nat_shr_mod2_eq, bit_and_1_cases s0 s7.toNat h3'] at hmod0
      cases hb : bitOf s0 s7.toNat <;> simp [hb] at hmod0 ⊢
    exact ⟨h6ne, hbf⟩
  have h9' : s2 = 0#64 → s3 = 0#64 := by
    intro hs2
    have hi := hInv _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))
    unfold evalProp at hi
    simp [hs2, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hi
    exact BitVec.eq_of_toNat_eq (by simpa using hi)
  have h10' : s2 = 1#64 → s3 ≠ 0#64 ∧ bitOf s0 s4.toNat = true := by
    intro hs2
    have hi := hInv _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))
    unfold evalProp at hi
    simp [hs2, h4', CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, u64InRange, evalBinOp, evalValEq] at hi
    have h3gt : 0 < s3.toNat := hi.1
    have hmod1 : s0.toNat >>> s4.toNat % 2 = 1 := hi.2
    have h3ne : s3 ≠ 0#64 := fun h => by subst h; simp at h3gt
    have hbt : bitOf s0 s4.toNat = true := by
      rw [nat_shr_mod2_eq, bit_and_1_cases s0 s4.toNat h4'] at hmod1
      cases hb : bitOf s0 s4.toNat <;> simp [hb] at hmod1 ⊢
    exact ⟨h3ne, hbt⟩
  exact ⟨h1', h2', h3', h4', h5', h6', h7', h8', h9', h10'⟩

private theorem inv_make (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word64)
    (h : WorkerInv s0 s1 s2 s3 s4 s5 s6 s7 s8) :
    (toTransitionContract canonicalBehavior).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8) := by
  intro invE hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold evalProp
    have hb : decide (s1.toNat ≤ 64) = true := decide_eq_true h.cnt_le
    simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, u64InRange, hb]
  · unfold evalProp
    dsimp only [CANON_EVAL_FUEL]
    unfold WrelaCore.Core.Canonical.evalExpr; dsimp only
    have hL : WrelaCore.Core.Canonical.evalExpr 255 (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
        (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8) (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
        (.var "committed_count") = some (.u64 s1.toNat) := rfl
    have hR := eval_popcount64_expr s0 (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8) rfl
    rw [hL, hR]
    simp [evalBinOp, evalValEq, h.cnt_pop]
  · unfold evalProp
    simp [h.imsg_lt, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, u64InRange]
  · unfold evalProp
    simp [h.pmsg_lt, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, u64InRange]
  · unfold evalProp
    rcases h.hasP_bin with h0 | h1
    · simp [h0, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
    · simp [h1, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
  · unfold evalProp
    rcases h.hasI_bin with h0 | h1
    · simp [h0, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
    · simp [h1, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
  · unfold evalProp
    rcases h.hasI_bin with h0 | h1
    · have ht := h.noI_tag0 h0
      simp [h0, ht, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
    · simp [h1, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
  · unfold evalProp
    rcases h.hasI_bin with h0 | h1
    · simp [h0, h.imsg_lt, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
    · have ⟨h6ne, hbf⟩ := h.inI_ok h1
      have h6gt : 0 < s6.toNat := by
        cases Nat.eq_zero_or_pos s6.toNat with
        | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) h6ne
        | inr hp => exact hp
      have hbit0 : s0.toNat >>> s7.toNat % 2 = 0 := by
        rw [nat_shr_mod2_eq, bit_and_1_cases s0 s7.toNat h.imsg_lt, hbf]; rfl
      simp [h1, h.imsg_lt, h6gt, hbit0, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
  · unfold evalProp
    rcases h.hasP_bin with h0 | h1
    · have ht := h.noP_tag0 h0
      simp [h0, ht, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
    · simp [h1, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
  · unfold evalProp
    rcases h.hasP_bin with h0 | h1
    · simp [h0, h.pmsg_lt, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
    · have ⟨h3ne, hbt⟩ := h.inP_ok h1
      have h3gt : 0 < s3.toNat := by
        cases Nat.eq_zero_or_pos s3.toNat with
        | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) h3ne
        | inr hp => exact hp
      have hbit1 : s0.toNat >>> s4.toNat % 2 = 1 := by
        rw [nat_shr_mod2_eq, bit_and_1_cases s0 s4.toNat h.pmsg_lt, hbt]; rfl
      simp [h1, h.pmsg_lt, h3gt, hbit1, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]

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

private theorem prepared_input_1 (initMem : WasmMem) (stateBytes entropyBytes : List UInt8) (a0 : Word64)
    (hsz : initMem.bytes.size = standardPrivateLayout.memBytes) :
    let m0 := preparePrivateMem standardPrivateLayout initMem stateBytes (encodeWordsLE [a0]) entropyBytes
    m0.loadBytesNat 0x002000 8 = .ok a0.toNat := by
  intro m0
  have hmemEq : standardPrivateLayout.memBytes = 2359296 := rfl
  have hm0sz : m0.bytes.size = 2359296 := by
    rw [← hmemEq, ← hsz]
    exact preparePrivateMem_size standardPrivateLayout initMem stateBytes (encodeWordsLE [a0]) entropyBytes
  apply loadBytesNat_of_readBytes_u64 m0 0x002000 a0 (by omega)
  dsimp only [m0, preparePrivateMem, standardPrivateLayout]
  rw [readBytes_writeBytes_disjoint _ 0x20A000 0x002000 8 entropyBytes (Or.inr (by decide))]
  have hfit : 0x002000 + (encodeWordsLE [a0]).length ≤ (writeBytes initMem 0x001000 stateBytes).bytes.size := by
    rw [writeBytes_size, hsz, hmemEq, encodeWordsLE_length]; simp only [List.length_cons, List.length_nil]; decide
  have hex := readBytes_writeBytes_exact (writeBytes initMem 0x001000 stateBytes) 0x002000 (encodeWordsLE [a0]) hfit
  have hlen8 : (encodeWordsLE [a0]).length = 8 := by rw [encodeWordsLE_length]; rfl
  rw [hlen8] at hex
  simpa [encodeWordsLE] using hex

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

/-! ### 4. Symbolic Wasm Step Combinators -/

private def StepsTo (k : Nat) (s1 s2 : ExecState) : Prop :=
  ∀ fuel, k ≤ fuel →
    eraseObs (runWasmObsAux workerWasmMod fuel s1 []) =
    eraseObs (runWasmObsAux workerWasmMod (fuel - k) s2 [])

private def HaltsWith (k : Nat) (s1 : ExecState) (rv : BitVec 32) (fm : WasmMem) (c : WasmCostVec) : Prop :=
  ∀ fuel, k ≤ fuel →
    eraseObs (runWasmObsAux workerWasmMod fuel s1 []) = .ok [.i32 rv] fm c

private theorem StepsTo.refl (s : ExecState) : StepsTo 0 s s := by
  intro fuel _; simp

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
    (h : stepWasmObs workerWasmMod s1 = .cont s2 evs) : StepsTo 1 s1 s2 := by
  intro fuel hle
  cases fuel with
  | zero => omega
  | succ f =>
    rw [show f + 1 - 1 = f by omega]
    conv => lhs; arg 1; unfold runWasmObsAux
    rw [h]
    dsimp only
    exact runWasmObsAux_obs_independent workerWasmMod f s2 (evs.reverse ++ []) []

private theorem HaltsWith.step1 {s1 : ExecState} {rv : BitVec 32} {fm : WasmMem} {c : WasmCostVec}
    {evs : List WasmObsEvent}
    (h : stepWasmObs workerWasmMod s1 = .halt [.i32 rv] fm c evs) : HaltsWith 1 s1 rv fm c := by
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
    unfold stepWasmObs mkTop mkS
    dsimp only
    rw [hLoc]; rfl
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

private theorem step_if_skip_func {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {vals : List Val} {tb rest : List Instr} :
    StepsTo 2 (mkFunc mem cost locs (.i32 0#32 :: vals) (.if_ .empty tb none :: rest))
              (mkFunc mem (cost.add { branch := 1 }) locs vals rest) :=
  (StepsTo.step1 (evs := [.branch false]) rfl).trans (StepsTo.step1 (evs := []) rfl)

private theorem step_if_enter_func {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {vals : List Val} {tb rest : List Instr} :
    StepsTo 1 (mkFunc mem cost locs (.i32 1#32 :: vals) (.if_ .empty tb none :: rest))
              (mkTop mem (cost.add { branch := 1 }) locs [] tb
                [{ kind := .func, arity := 1, resultArity := 1, vals := vals, rest := rest }]) :=
  StepsTo.step1 (evs := [.branch true]) rfl

private theorem step_local_get_top {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {vals : List Val} {rest : List Instr} {outer : List LabelFrame} {l : Nat} {v : Val}
    (hLoc : locs[l]? = some v) :
    StepsTo 1 (mkTop mem cost locs vals (.local_get l :: rest) outer)
              (mkTop mem (cost.add { alu := 1 }) locs (v :: vals) rest outer) := by
  apply StepsTo.step1 (evs := [])
  unfold stepWasmObs mkTop mkS; dsimp only; rw [hLoc]; rfl

private theorem step_local_get_func {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {vals : List Val} {rest : List Instr} {l : Nat} {v : Val}
    (hLoc : locs[l]? = some v) :
    StepsTo 1 (mkFunc mem cost locs vals (.local_get l :: rest))
              (mkFunc mem (cost.add { alu := 1 }) locs (v :: vals) rest) := by
  apply StepsTo.step1 (evs := [])
  unfold stepWasmObs mkFunc mkS; dsimp only; rw [hLoc]; rfl

private theorem step_local_set_top {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {vals : List Val} {rest : List Instr} {outer : List LabelFrame} {l : Nat} {v : Val}
    (hLt : l < locs.size) :
    StepsTo 1 (mkTop mem cost locs (v :: vals) (.local_set l :: rest) outer)
              (mkTop mem (cost.add { alu := 1 }) (locs.set! l v) vals rest outer) := by
  apply StepsTo.step1 (evs := [])
  unfold stepWasmObs mkTop mkS; dsimp only; simp [hLt]

private theorem step_pop_empty_top {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {parent : LabelFrame} {more : List LabelFrame} :
    StepsTo 1 (mkTop mem cost locs [] [] (parent :: more))
              (mkS mem cost locs (parent :: more)) :=
  StepsTo.step1 (evs := []) rfl

/-! ### 5. Dispatch Preamble Lemmas for All 6 Canonical Handlers -/

/-! ### 4.5 StateSlot Updates, Output & Effect Store Helpers -/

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

private theorem step_guard_ne_const_pass {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {rest : List Instr} {outer : List LabelFrame} (addr : BitVec 32) {v : Word64}
    (hLd : mem.loadBytesNat addr.toNat 8 = .ok v.toNat) :
    StepsTo 6 (mkTop mem cost locs [] (ld64 addr ++ [.i64_const v, .i64_ne, .if_ .empty retNeg1 none] ++ rest) outer)
              (mkTop mem (cost.add { alu := 3, mem := 1, branch := 1 }) locs [] rest outer) := by
  have s1 := step_ld64_top (cost := cost) (locs := locs) (vals := [])
    (rest := .i64_const v :: .i64_ne :: .if_ .empty retNeg1 none :: rest) (outer := outer) addr hLd
  have s2 : StepsTo 1 (mkTop mem (cost.add { alu := 1, mem := 1 }) locs [.i64 v] (.i64_const v :: .i64_ne :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem ((cost.add { alu := 1, mem := 1 }).add { alu := 1 }) locs [.i64 v, .i64 v] (.i64_ne :: .if_ .empty retNeg1 none :: rest) outer) :=
    StepsTo.step1 rfl
  have s3 : StepsTo 1 (mkTop mem ((cost.add { alu := 1, mem := 1 }).add { alu := 1 }) locs [.i64 v, .i64 v] (.i64_ne :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem (((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }) locs [.i32 0#32] (.if_ .empty retNeg1 none :: rest) outer) := by
    apply StepsTo.step1 (evs := [])
    unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [boolToI32]
  have s4 := step_if_skip_top (mem := mem) (cost := ((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 })
    (locs := locs) (vals := []) (tb := retNeg1) (rest := rest) (outer := outer)
  have hc : (((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 } =
      cost.add { alu := 3, mem := 1, branch := 1 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s4
  exact ((s1.trans s2).trans s3).trans s4

private theorem halt_guard_ne_const_fail {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {rest : List Instr} {outer : List LabelFrame} (addr : BitVec 32) {v k : Word64}
    (hLd : mem.loadBytesNat addr.toNat 8 = .ok v.toNat) (hne : v ≠ k) :
    HaltsWith 7 (mkTop mem cost locs [] (ld64 addr ++ [.i64_const k, .i64_ne, .if_ .empty retNeg1 none] ++ rest) outer)
      0xFFFFFFFF#32 mem (cost.add { alu := 4, mem := 1, branch := 2 }) := by
  have s1 := step_ld64_top (cost := cost) (locs := locs) (vals := [])
    (rest := .i64_const k :: .i64_ne :: .if_ .empty retNeg1 none :: rest) (outer := outer) addr hLd
  have s2 : StepsTo 1 (mkTop mem (cost.add { alu := 1, mem := 1 }) locs [.i64 v] (.i64_const k :: .i64_ne :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem ((cost.add { alu := 1, mem := 1 }).add { alu := 1 }) locs [.i64 k, .i64 v] (.i64_ne :: .if_ .empty retNeg1 none :: rest) outer) :=
    StepsTo.step1 rfl
  have s3 : StepsTo 1 (mkTop mem ((cost.add { alu := 1, mem := 1 }).add { alu := 1 }) locs [.i64 k, .i64 v] (.i64_ne :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem (((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }) locs [.i32 1#32] (.if_ .empty retNeg1 none :: rest) outer) := by
    apply StepsTo.step1 (evs := [])
    have hb : (v != k) = true := bne_iff_ne.mpr hne
    unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [hb, boolToI32]
  have s4 := halt_if_retNeg1_top (mem := mem) (cost := ((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 })
    (locs := locs) (vals := []) (rest := rest) (outer := outer)
  have hc : (((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1, branch := 2 } =
      cost.add { alu := 4, mem := 1, branch := 2 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s4
  exact ((s1.trans s2).trans s3).halt s4

private theorem step_guard_ne_local3_pass {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {rest : List Instr} {outer : List LabelFrame} (addr : BitVec 32) {v : Word64}
    (hLoc : locs[3]? = some (.i64 v))
    (hLd : mem.loadBytesNat addr.toNat 8 = .ok v.toNat) :
    StepsTo 6 (mkTop mem cost locs [] (ld64 addr ++ [.local_get 3, .i64_ne, .if_ .empty retNeg1 none] ++ rest) outer)
              (mkTop mem (cost.add { alu := 3, mem := 1, branch := 1 }) locs [] rest outer) := by
  have s1 := step_ld64_top (cost := cost) (locs := locs) (vals := [])
    (rest := .local_get 3 :: .i64_ne :: .if_ .empty retNeg1 none :: rest) (outer := outer) addr hLd
  have s2 := step_local_get_top (mem := mem) (cost := cost.add { alu := 1, mem := 1 })
    (locs := locs) (vals := [.i64 v]) (rest := .i64_ne :: .if_ .empty retNeg1 none :: rest) (outer := outer) hLoc
  have s3 : StepsTo 1 (mkTop mem ((cost.add { alu := 1, mem := 1 }).add { alu := 1 }) locs [.i64 v, .i64 v] (.i64_ne :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem (((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }) locs [.i32 0#32] (.if_ .empty retNeg1 none :: rest) outer) := by
    apply StepsTo.step1 (evs := [])
    unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [boolToI32]
  have s4 := step_if_skip_top (mem := mem) (cost := ((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 })
    (locs := locs) (vals := []) (tb := retNeg1) (rest := rest) (outer := outer)
  have hc : (((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 } =
      cost.add { alu := 3, mem := 1, branch := 1 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s4
  exact ((s1.trans s2).trans s3).trans s4

private theorem halt_guard_ne_local3_fail {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {rest : List Instr} {outer : List LabelFrame} (addr : BitVec 32) {v a0 : Word64}
    (hLoc : locs[3]? = some (.i64 a0))
    (hLd : mem.loadBytesNat addr.toNat 8 = .ok v.toNat) (hne : v ≠ a0) :
    HaltsWith 7 (mkTop mem cost locs [] (ld64 addr ++ [.local_get 3, .i64_ne, .if_ .empty retNeg1 none] ++ rest) outer)
      0xFFFFFFFF#32 mem (cost.add { alu := 4, mem := 1, branch := 2 }) := by
  have s1 := step_ld64_top (cost := cost) (locs := locs) (vals := [])
    (rest := .local_get 3 :: .i64_ne :: .if_ .empty retNeg1 none :: rest) (outer := outer) addr hLd
  have s2 := step_local_get_top (mem := mem) (cost := cost.add { alu := 1, mem := 1 })
    (locs := locs) (vals := [.i64 v]) (rest := .i64_ne :: .if_ .empty retNeg1 none :: rest) (outer := outer) hLoc
  have s3 : StepsTo 1 (mkTop mem ((cost.add { alu := 1, mem := 1 }).add { alu := 1 }) locs [.i64 a0, .i64 v] (.i64_ne :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem (((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }) locs [.i32 1#32] (.if_ .empty retNeg1 none :: rest) outer) := by
    apply StepsTo.step1 (evs := [])
    have hb : (v != a0) = true := bne_iff_ne.mpr hne
    unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [hb, boolToI32]
  have s4 := halt_if_retNeg1_top (mem := mem) (cost := ((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 })
    (locs := locs) (vals := []) (rest := rest) (outer := outer)
  have hc : (((cost.add { alu := 1, mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1, branch := 2 } =
      cost.add { alu := 4, mem := 1, branch := 2 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s4
  exact ((s1.trans s2).trans s3).halt s4

private theorem step_guard_ge64_pass {mem : WasmMem} {cost : WasmCostVec} {locs : Array Val}
    {rest : List Instr} {outer : List LabelFrame} {a1 : Word64}
    (hLoc : locs[4]? = some (.i64 a1)) (hlt : a1.toNat < 64) :
    StepsTo 5 (mkTop mem cost locs [] (.local_get 4 :: .i64_const 64#64 :: .i64_ge_u :: .if_ .empty retNeg1 none :: rest) outer)
              (mkTop mem (cost.add { alu := 3, branch := 1 }) locs [] rest outer) := by
  have s1 := step_local_get_top (mem := mem) (cost := cost) (locs := locs) (vals := [])
    (rest := .i64_const 64#64 :: .i64_ge_u :: .if_ .empty retNeg1 none :: rest) (outer := outer) hLoc
  have s2 : StepsTo 1 (mkTop mem (cost.add { alu := 1 }) locs [.i64 a1] (.i64_const 64#64 :: .i64_ge_u :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem ((cost.add { alu := 1 }).add { alu := 1 }) locs [.i64 64#64, .i64 a1] (.i64_ge_u :: .if_ .empty retNeg1 none :: rest) outer) :=
    StepsTo.step1 rfl
  have s3 : StepsTo 1 (mkTop mem ((cost.add { alu := 1 }).add { alu := 1 }) locs [.i64 64#64, .i64 a1] (.i64_ge_u :: .if_ .empty retNeg1 none :: rest) outer)
      (mkTop mem (((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }) locs [.i32 0#32] (.if_ .empty retNeg1 none :: rest) outer) := by
    apply StepsTo.step1 (evs := [])
    have hge : ¬ (64 ≤ a1.toNat) := by omega
    unfold stepWasmObs updateTopLabel mkTop mkS; dsimp only; simp [boolToI32, hge]
  have s4 := step_if_skip_top (mem := mem) (cost := ((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 })
    (locs := locs) (vals := []) (tb := retNeg1) (rest := rest) (outer := outer)
  have hc : (((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 } =
      cost.add { alu := 3, branch := 1 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s4
  exact ((s1.trans s2).trans s3).trans s4

private theorem exec_out_eff1 {m : WasmMem} {s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 : Word64}
    {cost : WasmCostVec} {locs : Array Val} {outer : List LabelFrame}
    (hs : StateSlots m s0 s1 s2 s3 s4 s5 s6 s7 s8)
    (hLoc3 : locs[3]? = some (.i64 a0)) :
    ∃ fm,
      HaltsWith 17 (mkTop m cost locs []
        (st64Local 0x104000#32 3 ++
         st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++
         st64Const 0x206010#32 0#64 ++ st64Const 0x206018#32 0#64 ++
         [.i32_const 0x20000008#32, .return_]) outer)
        0x20000008#32 fm (cost.add { alu := 11, mem := 5, branch := 1 }) ∧
      StateSlots fm s0 s1 s2 s3 s4 s5 s6 s7 s8 ∧
      readBytes fm 0x104000 8 = encodeU64LE a0 ∧
      readBytes fm 0x206000 32 = encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64 ∧
      readBytes fm standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes m standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
  rcases storeBytesNat_8_u64_readBytes m 0x104000 a0 (by rw [hs.sz]; decide) with ⟨m1, hS1, hSz1, _, hOut1, _⟩
  have hs1 := hs.store_outside hS1 (by decide)
  rcases storeBytesNat_8_u64_readBytes m1 0x206000 0#64 (by rw [hs1.sz]; decide) with ⟨m2, hS2, _, _, hE0, _⟩
  have hs2 := hs1.store_outside hS2 (by decide)
  rcases storeBytesNat_8_u64_readBytes m2 0x206008 a0 (by rw [hs2.sz]; decide) with ⟨m3, hS3, _, _, hE1, _⟩
  have hs3 := hs2.store_outside hS3 (by decide)
  rcases storeBytesNat_8_u64_readBytes m3 0x206010 0#64 (by rw [hs3.sz]; decide) with ⟨m4, hS4, _, _, hE2, _⟩
  have hs4 := hs3.store_outside hS4 (by decide)
  rcases storeBytesNat_8_u64_readBytes m4 0x206018 0#64 (by rw [hs4.sz]; decide) with ⟨m5, hS5, _, _, hE3, _⟩
  have hs5 := hs4.store_outside hS5 (by decide)
  have hc : (((((cost.add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 1, branch := 1 } =
      cost.add { alu := 11, mem := 5, branch := 1 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  refine ⟨m5, ?_, hs5, ?_, ?_, ?_⟩
  · rw [← hc]
    exact ((((step_st64Local_top 0x104000#32 hLoc3 hS1 |>.trans
      (step_st64Const_top 0x206000#32 hS2)).trans
      (step_st64Local_top 0x206008#32 hLoc3 hS3)).trans
      (step_st64Const_top 0x206010#32 hS4)).trans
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

private theorem exec_out_eff2 {m : WasmMem} {s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 : Word64}
    {cost : WasmCostVec} {locs : Array Val} {outer : List LabelFrame}
    (hs : StateSlots m s0 s1 s2 s3 s4 s5 s6 s7 s8)
    (hLoc3 : locs[3]? = some (.i64 a0)) :
    ∃ fm,
      HaltsWith 29 (mkTop m cost locs []
        (st64Local 0x104000#32 3 ++
         st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++
         st64Const 0x206010#32 0#64 ++ st64Const 0x206018#32 0#64 ++
         st64Const 0x206020#32 1#64 ++ st64Local 0x206028#32 3 ++
         st64Const 0x206030#32 0#64 ++ st64Const 0x206038#32 0#64 ++
         [.i32_const 0x40000008#32, .return_]) outer)
        0x40000008#32 fm (cost.add { alu := 19, mem := 9, branch := 1 }) ∧
      StateSlots fm s0 s1 s2 s3 s4 s5 s6 s7 s8 ∧
      readBytes fm 0x104000 8 = encodeU64LE a0 ∧
      readBytes fm 0x206000 64 =
        encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64 ++
        encodeU64LE 1#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64 ∧
      readBytes fm standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes m standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
  rcases storeBytesNat_8_u64_readBytes m 0x104000 a0 (by rw [hs.sz]; decide) with ⟨m1, hS1, _, _, hOut1, _⟩
  have hs1 := hs.store_outside hS1 (by decide)
  rcases storeBytesNat_8_u64_readBytes m1 0x206000 0#64 (by rw [hs1.sz]; decide) with ⟨m2, hS2, _, _, hE0, _⟩
  have hs2 := hs1.store_outside hS2 (by decide)
  rcases storeBytesNat_8_u64_readBytes m2 0x206008 a0 (by rw [hs2.sz]; decide) with ⟨m3, hS3, _, _, hE1, _⟩
  have hs3 := hs2.store_outside hS3 (by decide)
  rcases storeBytesNat_8_u64_readBytes m3 0x206010 0#64 (by rw [hs3.sz]; decide) with ⟨m4, hS4, _, _, hE2, _⟩
  have hs4 := hs3.store_outside hS4 (by decide)
  rcases storeBytesNat_8_u64_readBytes m4 0x206018 0#64 (by rw [hs4.sz]; decide) with ⟨m5, hS5, _, _, hE3, _⟩
  have hs5 := hs4.store_outside hS5 (by decide)
  rcases storeBytesNat_8_u64_readBytes m5 0x206020 1#64 (by rw [hs5.sz]; decide) with ⟨m6, hS6, _, _, hE4, _⟩
  have hs6 := hs5.store_outside hS6 (by decide)
  rcases storeBytesNat_8_u64_readBytes m6 0x206028 a0 (by rw [hs6.sz]; decide) with ⟨m7, hS7, _, _, hE5, _⟩
  have hs7 := hs6.store_outside hS7 (by decide)
  rcases storeBytesNat_8_u64_readBytes m7 0x206030 0#64 (by rw [hs7.sz]; decide) with ⟨m8, hS8, _, _, hE6, _⟩
  have hs8 := hs7.store_outside hS8 (by decide)
  rcases storeBytesNat_8_u64_readBytes m8 0x206038 0#64 (by rw [hs8.sz]; decide) with ⟨m9, hS9, _, _, hE7, _⟩
  have hs9 := hs8.store_outside hS9 (by decide)
  have hc : (((((((((cost.add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 1, branch := 1 } =
      cost.add { alu := 19, mem := 9, branch := 1 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  refine ⟨m9, ?_, hs9, ?_, ?_, ?_⟩
  · rw [← hc]
    exact ((((((((step_st64Local_top 0x104000#32 hLoc3 hS1 |>.trans
      (step_st64Const_top 0x206000#32 hS2)).trans
      (step_st64Local_top 0x206008#32 hLoc3 hS3)).trans
      (step_st64Const_top 0x206010#32 hS4)).trans
      (step_st64Const_top 0x206018#32 hS5)).trans
      (step_st64Const_top 0x206020#32 hS6)).trans
      (step_st64Local_top 0x206028#32 hLoc3 hS7)).trans
      (step_st64Const_top 0x206030#32 hS8)).trans
      (step_st64Const_top 0x206038#32 hS9)).halt halt_ret_top
  · rw [storeBytesNat_readBytes_disjoint hS9 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS8 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS7 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS6 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS5 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS4 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS3 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS2 (Or.inr (by decide)), hOut1]
  · rw [readBytes_append m9 0x206000 32 32,
        storeBytesNat_readBytes_disjoint hS9 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS8 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS7 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS6 (Or.inr (by decide))]
    have hFirst : readBytes m5 0x206000 32 = encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64 := by
      rw [show (32 : Nat) = 8 + 24 by rfl, readBytes_append,
          show (24 : Nat) = 8 + 16 by rfl, readBytes_append,
          show (16 : Nat) = 8 + 8 by rfl, readBytes_append,
          storeBytesNat_readBytes_disjoint hS5 (Or.inr (by decide)),
          storeBytesNat_readBytes_disjoint hS4 (Or.inr (by decide)),
          storeBytesNat_readBytes_disjoint hS3 (Or.inr (by decide)), hE0,
          storeBytesNat_readBytes_disjoint hS5 (Or.inr (by decide)),
          storeBytesNat_readBytes_disjoint hS4 (Or.inr (by decide)), hE1,
          storeBytesNat_readBytes_disjoint hS5 (Or.inr (by decide)), hE2, hE3]
      simp [List.append_assoc]
    have hSecond : readBytes m9 (0x206000 + 32) 32 = encodeU64LE 1#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64 := by
      rw [show (32 : Nat) = 8 + 24 by rfl, readBytes_append,
          show (24 : Nat) = 8 + 16 by rfl, readBytes_append,
          show (16 : Nat) = 8 + 8 by rfl, readBytes_append,
          storeBytesNat_readBytes_disjoint hS9 (Or.inr (by decide)),
          storeBytesNat_readBytes_disjoint hS8 (Or.inr (by decide)),
          storeBytesNat_readBytes_disjoint hS7 (Or.inr (by decide)), hE4,
          storeBytesNat_readBytes_disjoint hS9 (Or.inr (by decide)),
          storeBytesNat_readBytes_disjoint hS8 (Or.inr (by decide)), hE5,
          storeBytesNat_readBytes_disjoint hS9 (Or.inr (by decide)), hE6, hE7]
      simp [List.append_assoc]
    rw [hFirst, hSecond]; simp [List.append_assoc]
  · rw [store_preserves_secret hS9 (by decide), store_preserves_secret hS8 (by decide),
        store_preserves_secret hS7 (by decide), store_preserves_secret hS6 (by decide),
        store_preserves_secret hS5 (by decide), store_preserves_secret hS4 (by decide),
        store_preserves_secret hS3 (by decide), store_preserves_secret hS2 (by decide),
        store_preserves_secret hS1 (by decide)]

private theorem exec_out_eff3 {m : WasmMem} {s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 : Word64}
    {cost : WasmCostVec} {locs : Array Val} {outer : List LabelFrame}
    (hs : StateSlots m s0 s1 s2 s3 s4 s5 s6 s7 s8)
    (hLoc3 : locs[3]? = some (.i64 a0))
    (hLoc4 : locs[4]? = some (.i64 a1))
    (hLoc5 : locs[5]? = some (.i64 a2)) :
    ∃ fm,
      HaltsWith 41 (mkTop m cost locs []
        (st64Local 0x104000#32 3 ++
         st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++
         st64Const 0x206010#32 0#64 ++ st64Const 0x206018#32 0#64 ++
         st64Const 0x206020#32 1#64 ++ st64Local 0x206028#32 3 ++
         st64Local 0x206030#32 4 ++ st64Local 0x206038#32 5 ++
         st64Const 0x206040#32 2#64 ++ st64Local 0x206048#32 3 ++
         st64Const 0x206050#32 0#64 ++ st64Const 0x206058#32 0#64 ++
         [.i32_const 0x60000008#32, .return_]) outer)
        0x60000008#32 fm (cost.add { alu := 27, mem := 13, branch := 1 }) ∧
      StateSlots fm s0 s1 s2 s3 s4 s5 s6 s7 s8 ∧
      readBytes fm 0x104000 8 = encodeU64LE a0 ∧
      readBytes fm 0x206000 96 =
        encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64 ++
        encodeU64LE 1#64 ++ encodeU64LE a0 ++ encodeU64LE a1 ++ encodeU64LE a2 ++
        encodeU64LE 2#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64 ∧
      readBytes fm standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes m standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
  rcases storeBytesNat_8_u64_readBytes m 0x104000 a0 (by rw [hs.sz]; decide) with ⟨m1, hS1, _, _, hOut1, _⟩
  have hs1 := hs.store_outside hS1 (by decide)
  rcases storeBytesNat_8_u64_readBytes m1 0x206000 0#64 (by rw [hs1.sz]; decide) with ⟨m2, hS2, _, _, hE0, _⟩
  have hs2 := hs1.store_outside hS2 (by decide)
  rcases storeBytesNat_8_u64_readBytes m2 0x206008 a0 (by rw [hs2.sz]; decide) with ⟨m3, hS3, _, _, hE1, _⟩
  have hs3 := hs2.store_outside hS3 (by decide)
  rcases storeBytesNat_8_u64_readBytes m3 0x206010 0#64 (by rw [hs3.sz]; decide) with ⟨m4, hS4, _, _, hE2, _⟩
  have hs4 := hs3.store_outside hS4 (by decide)
  rcases storeBytesNat_8_u64_readBytes m4 0x206018 0#64 (by rw [hs4.sz]; decide) with ⟨m5, hS5, _, _, hE3, _⟩
  have hs5 := hs4.store_outside hS5 (by decide)
  rcases storeBytesNat_8_u64_readBytes m5 0x206020 1#64 (by rw [hs5.sz]; decide) with ⟨m6, hS6, _, _, hE4, _⟩
  have hs6 := hs5.store_outside hS6 (by decide)
  rcases storeBytesNat_8_u64_readBytes m6 0x206028 a0 (by rw [hs6.sz]; decide) with ⟨m7, hS7, _, _, hE5, _⟩
  have hs7 := hs6.store_outside hS7 (by decide)
  rcases storeBytesNat_8_u64_readBytes m7 0x206030 a1 (by rw [hs7.sz]; decide) with ⟨m8, hS8, _, _, hE6, _⟩
  have hs8 := hs7.store_outside hS8 (by decide)
  rcases storeBytesNat_8_u64_readBytes m8 0x206038 a2 (by rw [hs8.sz]; decide) with ⟨m9, hS9, _, _, hE7, _⟩
  have hs9 := hs8.store_outside hS9 (by decide)
  rcases storeBytesNat_8_u64_readBytes m9 0x206040 2#64 (by rw [hs9.sz]; decide) with ⟨m10, hS10, _, _, hE8, _⟩
  have hs10 := hs9.store_outside hS10 (by decide)
  rcases storeBytesNat_8_u64_readBytes m10 0x206048 a0 (by rw [hs10.sz]; decide) with ⟨m11, hS11, _, _, hE9, _⟩
  have hs11 := hs10.store_outside hS11 (by decide)
  rcases storeBytesNat_8_u64_readBytes m11 0x206050 0#64 (by rw [hs11.sz]; decide) with ⟨m12, hS12, _, _, hE10, _⟩
  have hs12 := hs11.store_outside hS12 (by decide)
  rcases storeBytesNat_8_u64_readBytes m12 0x206058 0#64 (by rw [hs12.sz]; decide) with ⟨m13, hS13, _, _, hE11, _⟩
  have hs13 := hs12.store_outside hS13 (by decide)
  have hc : (((((((((((((cost.add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 1, branch := 1 } =
      cost.add { alu := 27, mem := 13, branch := 1 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  refine ⟨m13, ?_, hs13, ?_, ?_, ?_⟩
  · rw [← hc]
    exact ((((((((((((step_st64Local_top 0x104000#32 hLoc3 hS1 |>.trans
      (step_st64Const_top 0x206000#32 hS2)).trans
      (step_st64Local_top 0x206008#32 hLoc3 hS3)).trans
      (step_st64Const_top 0x206010#32 hS4)).trans
      (step_st64Const_top 0x206018#32 hS5)).trans
      (step_st64Const_top 0x206020#32 hS6)).trans
      (step_st64Local_top 0x206028#32 hLoc3 hS7)).trans
      (step_st64Local_top 0x206030#32 hLoc4 hS8)).trans
      (step_st64Local_top 0x206038#32 hLoc5 hS9)).trans
      (step_st64Const_top 0x206040#32 hS10)).trans
      (step_st64Local_top 0x206048#32 hLoc3 hS11)).trans
      (step_st64Const_top 0x206050#32 hS12)).trans
      (step_st64Const_top 0x206058#32 hS13)).halt halt_ret_top
  · rw [storeBytesNat_readBytes_disjoint hS13 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS12 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS11 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS10 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS9 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS8 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS7 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS6 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS5 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS4 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS3 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS2 (Or.inr (by decide)), hOut1]
  · rw [readBytes_append m13 0x206000 32 64,
        readBytes_append m13 (0x206000 + 32) 32 32,
        storeBytesNat_readBytes_disjoint hS13 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS12 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS11 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS10 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS9 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS8 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS7 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS6 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS13 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS12 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS11 (Or.inr (by decide)),
        storeBytesNat_readBytes_disjoint hS10 (Or.inr (by decide))]
    have hFirst : readBytes m5 0x206000 32 = encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64 := by
      rw [show (32 : Nat) = 8 + 24 by rfl, readBytes_append,
          show (24 : Nat) = 8 + 16 by rfl, readBytes_append,
          show (16 : Nat) = 8 + 8 by rfl, readBytes_append,
          storeBytesNat_readBytes_disjoint hS5 (Or.inr (by decide)),
          storeBytesNat_readBytes_disjoint hS4 (Or.inr (by decide)),
          storeBytesNat_readBytes_disjoint hS3 (Or.inr (by decide)), hE0,
          storeBytesNat_readBytes_disjoint hS5 (Or.inr (by decide)),
          storeBytesNat_readBytes_disjoint hS4 (Or.inr (by decide)), hE1,
          storeBytesNat_readBytes_disjoint hS5 (Or.inr (by decide)), hE2, hE3]
      simp [List.append_assoc]
    have hSecond : readBytes m9 (0x206000 + 32) 32 = encodeU64LE 1#64 ++ encodeU64LE a0 ++ encodeU64LE a1 ++ encodeU64LE a2 := by
      rw [show (32 : Nat) = 8 + 24 by rfl, readBytes_append,
          show (24 : Nat) = 8 + 16 by rfl, readBytes_append,
          show (16 : Nat) = 8 + 8 by rfl, readBytes_append,
          storeBytesNat_readBytes_disjoint hS9 (Or.inr (by decide)),
          storeBytesNat_readBytes_disjoint hS8 (Or.inr (by decide)),
          storeBytesNat_readBytes_disjoint hS7 (Or.inr (by decide)), hE4,
          storeBytesNat_readBytes_disjoint hS9 (Or.inr (by decide)),
          storeBytesNat_readBytes_disjoint hS8 (Or.inr (by decide)), hE5,
          storeBytesNat_readBytes_disjoint hS9 (Or.inr (by decide)), hE6, hE7]
      simp [List.append_assoc]
    have hThird : readBytes m13 (0x206000 + 32 + 32) 32 = encodeU64LE 2#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64 := by
      rw [show (32 : Nat) = 8 + 24 by rfl, readBytes_append,
          show (24 : Nat) = 8 + 16 by rfl, readBytes_append,
          show (16 : Nat) = 8 + 8 by rfl, readBytes_append,
          storeBytesNat_readBytes_disjoint hS13 (Or.inr (by decide)),
          storeBytesNat_readBytes_disjoint hS12 (Or.inr (by decide)),
          storeBytesNat_readBytes_disjoint hS11 (Or.inr (by decide)), hE8,
          storeBytesNat_readBytes_disjoint hS13 (Or.inr (by decide)),
          storeBytesNat_readBytes_disjoint hS12 (Or.inr (by decide)), hE9,
          storeBytesNat_readBytes_disjoint hS13 (Or.inr (by decide)), hE10, hE11]
      simp [List.append_assoc]
    rw [hFirst, hSecond, hThird]; simp [List.append_assoc]
  · rw [store_preserves_secret hS13 (by decide), store_preserves_secret hS12 (by decide),
        store_preserves_secret hS11 (by decide), store_preserves_secret hS10 (by decide),
        store_preserves_secret hS9 (by decide), store_preserves_secret hS8 (by decide),
        store_preserves_secret hS7 (by decide), store_preserves_secret hS6 (by decide),
        store_preserves_secret hS5 (by decide), store_preserves_secret hS4 (by decide),
        store_preserves_secret hS3 (by decide), store_preserves_secret hS2 (by decide),
        store_preserves_secret hS1 (by decide)]

/-! ### 5. Dispatch Preamble Lemmas for All 6 Canonical Handlers -/

private theorem exec_from_init {args : List Val} {m0 fm : WasmMem} {rv : BitVec 32} {c : WasmCostVec} {k : Nat}
    {st0 : ExecState}
    (hInit : initExecState workerWasmMod 0 args m0 = some st0)
    (hHalt : HaltsWith k st0 rv fm c) (hle : k ≤ 512) :
    execModule workerWasmMod "handle_frame" args m0 512 = .ok [.i32 rv] fm c := by
  unfold execModule execModuleObs
  have hFind : findExportedFunc workerWasmMod "handle_frame" = some 0 := rfl
  rw [hFind]; dsimp only
  rw [hInit]; dsimp only
  exact hHalt 512 hle

private theorem exec_to_postDispatch_h0 (m0 : WasmMem) (a0 a1 a2 : Word64)
    (h0 : m0.loadBytesNat 0x002000 8 = .ok a0.toNat)
    (h1 : m0.loadBytesNat 0x002008 8 = .ok a1.toNat)
    (h2 : m0.loadBytesNat 0x002010 8 = .ok a2.toNat) :
    let locs : Array Val := #[.i32 1#32, .i32 24#32, .i64 0#64, .i64 a0, .i64 a1, .i64 a2, .i64 0#64]
    ∃ st0, initExecState workerWasmMod 0 [.i32 1#32, .i32 24#32] m0 = some st0 ∧
      StepsTo 26 st0 (mkFunc m0 { alu := 17, mem := 3, branch := 3, mulDiv := 0, call := 0 } locs [] postDispatchTail) := by
  intro locs
  let st0 := mkFunc m0 WasmCostVec.zero #[.i32 1#32, .i32 24#32, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] [] workerWasmBody
  refine ⟨st0, rfl, ?_⟩
  let o0 : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail }
  let o1 : LabelFrame := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] }
  let o2 : LabelFrame := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] }
  have p1 : StepsTo 14 st0
      (mkTop m0 { alu := 11, mem := 0, branch := 3, mulDiv := 0, call := 0 }
        #[.i32 1#32, .i32 24#32, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] []
        (ld64 0x002000#32 ++ [.local_set 3] ++ ld64 0x002008#32 ++ [.local_set 4] ++ ld64 0x002010#32 ++ [.local_set 5])
        [o2, o1, o0]) := by
    intro fuel hle
    match fuel with
    | f + 14 =>
      have h14 : eraseObs (runWasmObsAux workerWasmMod (f + 14) st0 []) =
        eraseObs (runWasmObsAux workerWasmMod f
          (mkTop m0 { alu := 11, mem := 0, branch := 3, mulDiv := 0, call := 0 }
            #[.i32 1#32, .i32 24#32, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] []
            (ld64 0x002000#32 ++ [.local_set 3] ++ ld64 0x002008#32 ++ [.local_set 4] ++ ld64 0x002010#32 ++ [.local_set 5])
            [o2, o1, o0]) [.branch true, .branch false, .branch true]) := rfl
      rw [h14]
      exact runWasmObsAux_obs_independent workerWasmMod f _ _ []
  have p2 := step_ld64_top (cost := { alu := 11, mem := 0, branch := 3, mulDiv := 0, call := 0 })
    (locs := #[.i32 1#32, .i32 24#32, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64])
    (vals := []) (rest := .local_set 3 :: ld64 0x002008#32 ++ [.local_set 4] ++ ld64 0x002010#32 ++ [.local_set 5])
    (outer := [o2, o1, o0]) 0x002000#32 h0
  have p3 := step_local_set_top (mem := m0) (cost := { alu := 12, mem := 1, branch := 3, mulDiv := 0, call := 0 })
    (locs := #[.i32 1#32, .i32 24#32, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64])
    (vals := []) (rest := ld64 0x002008#32 ++ [.local_set 4] ++ ld64 0x002010#32 ++ [.local_set 5])
    (outer := [o2, o1, o0]) (l := 3) (v := .i64 a0) (by decide)
  have p4 := step_ld64_top (cost := { alu := 13, mem := 1, branch := 3, mulDiv := 0, call := 0 })
    (locs := #[.i32 1#32, .i32 24#32, .i64 0#64, .i64 a0, .i64 0#64, .i64 0#64, .i64 0#64])
    (vals := []) (rest := .local_set 4 :: ld64 0x002010#32 ++ [.local_set 5])
    (outer := [o2, o1, o0]) 0x002008#32 h1
  have p5 := step_local_set_top (mem := m0) (cost := { alu := 14, mem := 2, branch := 3, mulDiv := 0, call := 0 })
    (locs := #[.i32 1#32, .i32 24#32, .i64 0#64, .i64 a0, .i64 0#64, .i64 0#64, .i64 0#64])
    (vals := []) (rest := ld64 0x002010#32 ++ [.local_set 5])
    (outer := [o2, o1, o0]) (l := 4) (v := .i64 a1) (by simp)
  have p6 := step_ld64_top (cost := { alu := 15, mem := 2, branch := 3, mulDiv := 0, call := 0 })
    (locs := #[.i32 1#32, .i32 24#32, .i64 0#64, .i64 a0, .i64 a1, .i64 0#64, .i64 0#64])
    (vals := []) (rest := [.local_set 5])
    (outer := [o2, o1, o0]) 0x002010#32 h2
  have p7 := step_local_set_top (mem := m0) (cost := { alu := 16, mem := 3, branch := 3, mulDiv := 0, call := 0 })
    (locs := #[.i32 1#32, .i32 24#32, .i64 0#64, .i64 a0, .i64 a1, .i64 0#64, .i64 0#64])
    (vals := []) (rest := [])
    (outer := [o2, o1, o0]) (l := 5) (v := .i64 a2) (by simp)
  have p8 : StepsTo 3 (mkTop m0 { alu := 17, mem := 3, branch := 3, mulDiv := 0, call := 0 } locs [] [] [o2, o1, o0])
      (mkFunc m0 { alu := 17, mem := 3, branch := 3, mulDiv := 0, call := 0 } locs [] postDispatchTail) :=
    ((StepsTo.step1 (evs := []) rfl).trans (StepsTo.step1 (evs := []) rfl)).trans (StepsTo.step1 (evs := []) rfl)
  exact ((((((p1.trans p2).trans p3).trans p4).trans p5).trans p6).trans p7).trans p8

private theorem exec_to_postDispatch_h1 (m0 : WasmMem) (a0 a1 : Word64)
    (h0 : m0.loadBytesNat 0x002000 8 = .ok a0.toNat)
    (h1 : m0.loadBytesNat 0x002008 8 = .ok a1.toNat) :
    let locs : Array Val := #[.i32 2#32, .i32 16#32, .i64 1#64, .i64 a0, .i64 a1, .i64 0#64, .i64 0#64]
    ∃ st0, initExecState workerWasmMod 0 [.i32 2#32, .i32 16#32] m0 = some st0 ∧
      StepsTo 23 st0 (mkFunc m0 { alu := 15, mem := 2, branch := 3, mulDiv := 0, call := 0 } locs [] postDispatchTail) := by
  intro locs
  let st0 := mkFunc m0 WasmCostVec.zero #[.i32 2#32, .i32 16#32, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] [] workerWasmBody
  refine ⟨st0, rfl, ?_⟩
  let o0 : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail }
  let o1 : LabelFrame := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] }
  let o2 : LabelFrame := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] }
  have p1 : StepsTo 14 st0
      (mkTop m0 { alu := 11, mem := 0, branch := 3, mulDiv := 0, call := 0 }
        #[.i32 2#32, .i32 16#32, .i64 1#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] []
        (ld64 0x002000#32 ++ [.local_set 3] ++ ld64 0x002008#32 ++ [.local_set 4])
        [o2, o1, o0]) := by
    intro fuel hle
    match fuel with
    | f + 14 =>
      have h14 : eraseObs (runWasmObsAux workerWasmMod (f + 14) st0 []) =
        eraseObs (runWasmObsAux workerWasmMod f
          (mkTop m0 { alu := 11, mem := 0, branch := 3, mulDiv := 0, call := 0 }
            #[.i32 2#32, .i32 16#32, .i64 1#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] []
            (ld64 0x002000#32 ++ [.local_set 3] ++ ld64 0x002008#32 ++ [.local_set 4])
            [o2, o1, o0]) [.branch true, .branch true, .branch false]) := rfl
      rw [h14]
      exact runWasmObsAux_obs_independent workerWasmMod f _ _ []
  have p2 := step_ld64_top (cost := { alu := 11, mem := 0, branch := 3, mulDiv := 0, call := 0 })
    (locs := #[.i32 2#32, .i32 16#32, .i64 1#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64])
    (vals := []) (rest := .local_set 3 :: ld64 0x002008#32 ++ [.local_set 4])
    (outer := [o2, o1, o0]) 0x002000#32 h0
  have p3 := step_local_set_top (mem := m0) (cost := { alu := 12, mem := 1, branch := 3, mulDiv := 0, call := 0 })
    (locs := #[.i32 2#32, .i32 16#32, .i64 1#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64])
    (vals := []) (rest := ld64 0x002008#32 ++ [.local_set 4])
    (outer := [o2, o1, o0]) (l := 3) (v := .i64 a0) (by decide)
  have p4 := step_ld64_top (cost := { alu := 13, mem := 1, branch := 3, mulDiv := 0, call := 0 })
    (locs := #[.i32 2#32, .i32 16#32, .i64 1#64, .i64 a0, .i64 0#64, .i64 0#64, .i64 0#64])
    (vals := []) (rest := [.local_set 4])
    (outer := [o2, o1, o0]) 0x002008#32 h1
  have p5 := step_local_set_top (mem := m0) (cost := { alu := 14, mem := 2, branch := 3, mulDiv := 0, call := 0 })
    (locs := #[.i32 2#32, .i32 16#32, .i64 1#64, .i64 a0, .i64 0#64, .i64 0#64, .i64 0#64])
    (vals := []) (rest := [])
    (outer := [o2, o1, o0]) (l := 4) (v := .i64 a1) (by simp)
  have p6 : StepsTo 3 (mkTop m0 { alu := 15, mem := 2, branch := 3, mulDiv := 0, call := 0 } locs [] [] [o2, o1, o0])
      (mkFunc m0 { alu := 15, mem := 2, branch := 3, mulDiv := 0, call := 0 } locs [] postDispatchTail) :=
    ((StepsTo.step1 (evs := []) rfl).trans (StepsTo.step1 (evs := []) rfl)).trans (StepsTo.step1 (evs := []) rfl)
  exact ((((p1.trans p2).trans p3).trans p4).trans p5).trans p6

private theorem exec_to_postDispatch_h2 (m0 : WasmMem) (a0 : Word64)
    (h0 : m0.loadBytesNat 0x002000 8 = .ok a0.toNat) :
    let locs : Array Val := #[.i32 3#32, .i32 8#32, .i64 2#64, .i64 a0, .i64 0#64, .i64 0#64, .i64 0#64]
    ∃ st0, initExecState workerWasmMod 0 [.i32 3#32, .i32 8#32] m0 = some st0 ∧
      StepsTo 25 st0 (mkFunc m0 { alu := 16, mem := 1, branch := 4, mulDiv := 0, call := 0 } locs [] postDispatchTail) := by
  intro locs
  let st0 := mkFunc m0 WasmCostVec.zero #[.i32 3#32, .i32 8#32, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] [] workerWasmBody
  refine ⟨st0, rfl, ?_⟩
  let o0 : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail }
  let o1 : LabelFrame := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] }
  have p1 : StepsTo 18 st0
      (mkTop m0 { alu := 14, mem := 0, branch := 4, mulDiv := 0, call := 0 }
        #[.i32 3#32, .i32 8#32, .i64 2#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] []
        (ld64 0x002000#32 ++ [.local_set 3]) [o1, o1, o1, o0]) := by
    intro fuel hle
    match fuel with
    | f + 18 =>
      have h18 : eraseObs (runWasmObsAux workerWasmMod (f + 18) st0 []) =
        eraseObs (runWasmObsAux workerWasmMod f
          (mkTop m0 { alu := 14, mem := 0, branch := 4, mulDiv := 0, call := 0 }
            #[.i32 3#32, .i32 8#32, .i64 2#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] []
            (ld64 0x002000#32 ++ [.local_set 3]) [o1, o1, o1, o0])
          [.branch true, .branch true, .branch false, .branch false]) := rfl
      rw [h18]
      exact runWasmObsAux_obs_independent workerWasmMod f _ _ []
  have p2 := step_ld64_top (cost := { alu := 14, mem := 0, branch := 4, mulDiv := 0, call := 0 })
    (locs := #[.i32 3#32, .i32 8#32, .i64 2#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64])
    (vals := []) (rest := [.local_set 3]) (outer := [o1, o1, o1, o0]) 0x002000#32 h0
  have p3 := step_local_set_top (mem := m0) (cost := { alu := 15, mem := 1, branch := 4, mulDiv := 0, call := 0 })
    (locs := #[.i32 3#32, .i32 8#32, .i64 2#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64])
    (vals := []) (rest := []) (outer := [o1, o1, o1, o0]) (l := 3) (v := .i64 a0) (by decide)
  have p4 : StepsTo 4 (mkTop m0 { alu := 16, mem := 1, branch := 4, mulDiv := 0, call := 0 } locs [] [] [o1, o1, o1, o0])
      (mkFunc m0 { alu := 16, mem := 1, branch := 4, mulDiv := 0, call := 0 } locs [] postDispatchTail) :=
    (((StepsTo.step1 (evs := []) rfl).trans (StepsTo.step1 (evs := []) rfl)).trans (StepsTo.step1 (evs := []) rfl)).trans (StepsTo.step1 (evs := []) rfl)
  exact ((p1.trans p2).trans p3).trans p4

private theorem exec_to_postDispatch_h3 (m0 : WasmMem) (a0 : Word64)
    (h0 : m0.loadBytesNat 0x002000 8 = .ok a0.toNat) :
    let locs : Array Val := #[.i32 4#32, .i32 8#32, .i64 3#64, .i64 a0, .i64 0#64, .i64 0#64, .i64 0#64]
    ∃ st0, initExecState workerWasmMod 0 [.i32 4#32, .i32 8#32] m0 = some st0 ∧
      StepsTo 30 st0 (mkFunc m0 { alu := 19, mem := 1, branch := 5, mulDiv := 0, call := 0 } locs [] postDispatchTail) := by
  intro locs
  let st0 := mkFunc m0 WasmCostVec.zero #[.i32 4#32, .i32 8#32, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] [] workerWasmBody
  refine ⟨st0, rfl, ?_⟩
  let o0 : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail }
  let o1 : LabelFrame := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] }
  have p1 : StepsTo 22 st0
      (mkTop m0 { alu := 17, mem := 0, branch := 5, mulDiv := 0, call := 0 }
        #[.i32 4#32, .i32 8#32, .i64 3#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] []
        (ld64 0x002000#32 ++ [.local_set 3]) [o1, o1, o1, o1, o0]) := by
    intro fuel hle
    match fuel with
    | f + 22 =>
      have h22 : eraseObs (runWasmObsAux workerWasmMod (f + 22) st0 []) =
        eraseObs (runWasmObsAux workerWasmMod f
          (mkTop m0 { alu := 17, mem := 0, branch := 5, mulDiv := 0, call := 0 }
            #[.i32 4#32, .i32 8#32, .i64 3#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] []
            (ld64 0x002000#32 ++ [.local_set 3]) [o1, o1, o1, o1, o0])
          [.branch true, .branch false, .branch true, .branch false, .branch false]) := rfl
      rw [h22]
      exact runWasmObsAux_obs_independent workerWasmMod f _ _ []
  have p2 := step_ld64_top (cost := { alu := 17, mem := 0, branch := 5, mulDiv := 0, call := 0 })
    (locs := #[.i32 4#32, .i32 8#32, .i64 3#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64])
    (vals := []) (rest := [.local_set 3]) (outer := [o1, o1, o1, o1, o0]) 0x002000#32 h0
  have p3 := step_local_set_top (mem := m0) (cost := { alu := 18, mem := 1, branch := 5, mulDiv := 0, call := 0 })
    (locs := #[.i32 4#32, .i32 8#32, .i64 3#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64])
    (vals := []) (rest := []) (outer := [o1, o1, o1, o1, o0]) (l := 3) (v := .i64 a0) (by decide)
  have p4 : StepsTo 5 (mkTop m0 { alu := 19, mem := 1, branch := 5, mulDiv := 0, call := 0 } locs [] [] [o1, o1, o1, o1, o0])
      (mkFunc m0 { alu := 19, mem := 1, branch := 5, mulDiv := 0, call := 0 } locs [] postDispatchTail) :=
    ((((StepsTo.step1 (evs := []) rfl).trans (StepsTo.step1 (evs := []) rfl)).trans (StepsTo.step1 (evs := []) rfl)).trans (StepsTo.step1 (evs := []) rfl)).trans (StepsTo.step1 (evs := []) rfl)
  exact ((p1.trans p2).trans p3).trans p4

private theorem exec_to_postDispatch_h4 (m0 : WasmMem) (a0 : Word64)
    (h0 : m0.loadBytesNat 0x002000 8 = .ok a0.toNat) :
    let locs : Array Val := #[.i32 5#32, .i32 8#32, .i64 4#64, .i64 a0, .i64 0#64, .i64 0#64, .i64 0#64]
    ∃ st0, initExecState workerWasmMod 0 [.i32 5#32, .i32 8#32] m0 = some st0 ∧
      StepsTo 35 st0 (mkFunc m0 { alu := 22, mem := 1, branch := 6, mulDiv := 0, call := 0 } locs [] postDispatchTail) := by
  intro locs
  let st0 := mkFunc m0 WasmCostVec.zero #[.i32 5#32, .i32 8#32, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] [] workerWasmBody
  refine ⟨st0, rfl, ?_⟩
  let o0 : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail }
  let o1 : LabelFrame := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] }
  have p1 : StepsTo 26 st0
      (mkTop m0 { alu := 20, mem := 0, branch := 6, mulDiv := 0, call := 0 }
        #[.i32 5#32, .i32 8#32, .i64 4#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] []
        (ld64 0x002000#32 ++ [.local_set 3]) [o1, o1, o1, o1, o1, o0]) := by
    intro fuel hle
    match fuel with
    | f + 26 =>
      have h26 : eraseObs (runWasmObsAux workerWasmMod (f + 26) st0 []) =
        eraseObs (runWasmObsAux workerWasmMod f
          (mkTop m0 { alu := 20, mem := 0, branch := 6, mulDiv := 0, call := 0 }
            #[.i32 5#32, .i32 8#32, .i64 4#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] []
            (ld64 0x002000#32 ++ [.local_set 3]) [o1, o1, o1, o1, o1, o0])
          [.branch true, .branch false, .branch false, .branch true, .branch false, .branch false]) := rfl
      rw [h26]
      exact runWasmObsAux_obs_independent workerWasmMod f _ _ []
  have p2 := step_ld64_top (cost := { alu := 20, mem := 0, branch := 6, mulDiv := 0, call := 0 })
    (locs := #[.i32 5#32, .i32 8#32, .i64 4#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64])
    (vals := []) (rest := [.local_set 3]) (outer := [o1, o1, o1, o1, o1, o0]) 0x002000#32 h0
  have p3 := step_local_set_top (mem := m0) (cost := { alu := 21, mem := 1, branch := 6, mulDiv := 0, call := 0 })
    (locs := #[.i32 5#32, .i32 8#32, .i64 4#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64])
    (vals := []) (rest := []) (outer := [o1, o1, o1, o1, o1, o0]) (l := 3) (v := .i64 a0) (by decide)
  have p4 : StepsTo 6 (mkTop m0 { alu := 22, mem := 1, branch := 6, mulDiv := 0, call := 0 } locs [] [] [o1, o1, o1, o1, o1, o0])
      (mkFunc m0 { alu := 22, mem := 1, branch := 6, mulDiv := 0, call := 0 } locs [] postDispatchTail) :=
    (((((StepsTo.step1 (evs := []) rfl).trans (StepsTo.step1 (evs := []) rfl)).trans (StepsTo.step1 (evs := []) rfl)).trans (StepsTo.step1 (evs := []) rfl)).trans (StepsTo.step1 (evs := []) rfl)).trans (StepsTo.step1 (evs := []) rfl)
  exact ((p1.trans p2).trans p3).trans p4

private theorem exec_to_postDispatch_h5 (m0 : WasmMem) (a0 : Word64)
    (h0 : m0.loadBytesNat 0x002000 8 = .ok a0.toNat) :
    let locs : Array Val := #[.i32 6#32, .i32 8#32, .i64 5#64, .i64 a0, .i64 0#64, .i64 0#64, .i64 0#64]
    ∃ st0, initExecState workerWasmMod 0 [.i32 6#32, .i32 8#32] m0 = some st0 ∧
      StepsTo 40 st0 (mkFunc m0 { alu := 25, mem := 1, branch := 7, mulDiv := 0, call := 0 } locs [] postDispatchTail) := by
  intro locs
  let st0 := mkFunc m0 WasmCostVec.zero #[.i32 6#32, .i32 8#32, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] [] workerWasmBody
  refine ⟨st0, rfl, ?_⟩
  let o0 : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail }
  let o1 : LabelFrame := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] }
  have p1 : StepsTo 30 st0
      (mkTop m0 { alu := 23, mem := 0, branch := 7, mulDiv := 0, call := 0 }
        #[.i32 6#32, .i32 8#32, .i64 5#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] []
        (ld64 0x002000#32 ++ [.local_set 3]) [o1, o1, o1, o1, o1, o1, o0]) := by
    intro fuel hle
    match fuel with
    | f + 30 =>
      have h30 : eraseObs (runWasmObsAux workerWasmMod (f + 30) st0 []) =
        eraseObs (runWasmObsAux workerWasmMod f
          (mkTop m0 { alu := 23, mem := 0, branch := 7, mulDiv := 0, call := 0 }
            #[.i32 6#32, .i32 8#32, .i64 5#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64] []
            (ld64 0x002000#32 ++ [.local_set 3]) [o1, o1, o1, o1, o1, o1, o0])
          [.branch true, .branch false, .branch false, .branch false, .branch true, .branch false, .branch false]) := rfl
      rw [h30]
      exact runWasmObsAux_obs_independent workerWasmMod f _ _ []
  have p2 := step_ld64_top (cost := { alu := 23, mem := 0, branch := 7, mulDiv := 0, call := 0 })
    (locs := #[.i32 6#32, .i32 8#32, .i64 5#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64])
    (vals := []) (rest := [.local_set 3]) (outer := [o1, o1, o1, o1, o1, o1, o0]) 0x002000#32 h0
  have p3 := step_local_set_top (mem := m0) (cost := { alu := 24, mem := 1, branch := 7, mulDiv := 0, call := 0 })
    (locs := #[.i32 6#32, .i32 8#32, .i64 5#64, .i64 0#64, .i64 0#64, .i64 0#64, .i64 0#64])
    (vals := []) (rest := []) (outer := [o1, o1, o1, o1, o1, o1, o0]) (l := 3) (v := .i64 a0) (by decide)
  have p4 : StepsTo 7 (mkTop m0 { alu := 25, mem := 1, branch := 7, mulDiv := 0, call := 0 } locs [] [] [o1, o1, o1, o1, o1, o1, o0])
      (mkFunc m0 { alu := 25, mem := 1, branch := 7, mulDiv := 0, call := 0 } locs [] postDispatchTail) :=
    ((((((StepsTo.step1 (evs := []) rfl).trans (StepsTo.step1 (evs := []) rfl)).trans (StepsTo.step1 (evs := []) rfl)).trans (StepsTo.step1 (evs := []) rfl)).trans (StepsTo.step1 (evs := []) rfl)).trans (StepsTo.step1 (evs := []) rfl)).trans (StepsTo.step1 (evs := []) rfl)
  exact ((p1.trans p2).trans p3).trans p4

private theorem step_skip_a0_eqz {m : WasmMem} {cost : WasmCostVec} {locs : Array Val} {a0 : Word64}
    (hLoc3 : locs[3]? = some (.i64 a0)) (hNe : a0 ≠ 0#64) :
    StepsTo 4 (mkFunc m cost locs [] postDispatchTail)
              (mkFunc m (cost.add { alu := 2, branch := 1 }) locs [] postDispatchTail.tail.tail.tail) := by
  have s1 := step_local_get_func (mem := m) (cost := cost) (locs := locs) (vals := []) (rest := postDispatchTail.tail) hLoc3
  have s2 : StepsTo 1 (mkFunc m (cost.add { alu := 1 }) locs [.i64 a0] postDispatchTail.tail)
      (mkFunc m ((cost.add { alu := 1 }).add { alu := 1 }) locs [.i32 0#32] postDispatchTail.tail.tail) := by
    apply StepsTo.step1 (evs := [])
    have hb : (a0 == 0#64) = false := beq_false_of_ne hNe
    unfold stepWasmObs updateTopLabel mkFunc mkS postDispatchTail; dsimp only; simp [hb, boolToI32]
  have s3 := step_if_skip_func (mem := m) (cost := (cost.add { alu := 1 }).add { alu := 1 })
    (locs := locs) (vals := []) (tb := retNeg1) (rest := postDispatchTail.tail.tail.tail)
  have hc : ((cost.add { alu := 1 }).add { alu := 1 }).add { branch := 1 } = cost.add { alu := 2, branch := 1 } := by
    cases cost; simp [WasmCostVec.add, Nat.add_assoc]
  rw [hc] at s3
  exact (s1.trans s2).trans s3

/-! ### 6. Handler Execution & Specification Theorems (`h0`..`h5`) -/

private def workerTrans : CanonTransition :=
  match canonicalBehavior with
  | .transition t => t
  | _ => { name := "", states := [], handlers := [], invariants := [], conserves := [], releases := [] }

private structure WasmStepResult (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word64)
    (hIdx : Nat) (hh : hIdx < workerTrans.handlers.length) (argWords : List Word64)
    (entropyBytes : List UInt8) (initMem : WasmMem)
    (retVal : BitVec 32) (postWords : List Word64)
    (outBytes effBytes : List UInt8) : Prop where
  exec : ∃ finalMem cost out effs,
    let stateBytes := encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]
    let inputBytes := encodeWordsLE argWords
    let m0 := preparePrivateMem standardPrivateLayout initMem stateBytes inputBytes entropyBytes
    let h := workerTrans.handlers[hIdx]'hh
    execModule workerWasmMod "handle_frame"
      [.i32 (BitVec.ofNat 32 (hIdx + 1)), .i32 (BitVec.ofNat 32 inputBytes.length)]
      m0 512 = .ok [.i32 retVal] finalMem cost ∧
    finalMem.bytes.size = standardPrivateLayout.memBytes ∧
    cost.le candidateContract.costBound ∧
    wasmCostWithinBound cost candidateCostBound 9 ∧
    (unpackFrameRet retVal).2.1 ≤ standardPrivateLayout.outputRegion.len ∧
    (unpackFrameRet retVal).2.2 ≤ standardPrivateLayout.effectRegion.len ∧
    (unpackFrameRet retVal).2.2 / 32 ≤ 4 ∧
    (unpackFrameRet retVal).2.2 / 32 ≤ CANON_MAX_EFFECTS_PER_STEP ∧
    readBytes finalMem standardPrivateLayout.stateRegion.base 72 = encodeWordsLE postWords ∧
    readBytes finalMem standardPrivateLayout.outputRegion.base (unpackFrameRet retVal).2.1 = outBytes ∧
    readBytes finalMem standardPrivateLayout.effectRegion.base (unpackFrameRet retVal).2.2 = effBytes ∧
    decodeWordsLE 9 (readBytes finalMem standardPrivateLayout.stateRegion.base 72) = some postWords ∧
    decodeWasmScalarOutcome retVal
      (readBytes finalMem standardPrivateLayout.outputRegion.base (unpackFrameRet retVal).2.1) = some out ∧
    decodeWasmEffects? h.emits
      (readBytes finalMem standardPrivateLayout.effectRegion.base (unpackFrameRet retVal).2.2) = some effs ∧
    (toTransitionContract canonicalBehavior).inv (wordsToStateEnv workerTrans.states postWords) ∧
    (toTransitionContract canonicalBehavior).step
      (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8) (h.name, argWords.map wordToCanonVal)
      (wordsToStateEnv workerTrans.states postWords)
      out effs ∧
    readBytes finalMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
      readBytes initMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len

private theorem close_reject_wasm {s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word64}
    {hIdx : Nat} (hh : hIdx < workerTrans.handlers.length) {argWords : List Word64}
    {entropyBytes : List UInt8} {initMem : WasmMem} {cost : WasmCostVec}
    (hArgLen : argWords.length = (workerTrans.handlers[hIdx]'hh).params.length)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (hInLen : (encodeWordsLE argWords).length ≤ standardPrivateLayout.inputRegion.len)
    (hEnt : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len)
    (hInv : (toTransitionContract canonicalBehavior).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8))
    (hRun :
      let m0 := preparePrivateMem standardPrivateLayout initMem
        (encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]) (encodeWordsLE argWords) entropyBytes
      execModule workerWasmMod "handle_frame"
        [.i32 (BitVec.ofNat 32 (hIdx + 1)), .i32 (BitVec.ofNat 32 (encodeWordsLE argWords).length)]
        m0 512 = .ok [.i32 0xFFFFFFFF#32] m0 cost)
    (hCost : cost.le candidateContract.costBound)
    (hBound : wasmCostWithinBound cost candidateCostBound 9)
    (hNotAcc :
      let h := workerTrans.handlers[hIdx]'hh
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
  refine ⟨⟨m0, cost, .reject (wordToCanonVal (BitVec.ofNat 64 (0xFFFFFFFF#32 : BitVec 32).toNat)), [],
    hRun, hs0.sz, hCost, hBound, by decide, by decide, by decide, by decide,
    hs0.read72, rfl, rfl, hs0.decode9, ?_, ?_, hInv, ?_, hSec⟩⟩
  · unfold decodeWasmScalarOutcome
    simp only [show (0xFFFFFFFF#32 : BitVec 32).toInt < 0 by decide, ↓reduceIte]
  · change decodeWasmEffects? (workerTrans.handlers[hIdx]'hh).emits [] = some []
    rfl
  · have hBind : ∃ pEnv, bindParams (workerTrans.handlers[hIdx]'hh).params
        (argWords.map wordToCanonVal) = some pEnv :=
      ⟨((workerTrans.handlers[hIdx]'hh).params.zip (argWords.map wordToCanonVal)).map
        (fun x => (x.1.name, x.2)), by simp [bindParams, hArgLen]⟩
    rcases hBind with ⟨pEnv, hpEnv⟩
    refine ⟨workerTrans.handlers[hIdx]'hh, List.getElem_mem hh, rfl, pEnv, hpEnv, fun _ _ _ => rfl, hNotAcc pEnv hpEnv, rfl, rfl⟩

private theorem decodeWasmScalarOutcome_ok (rv : BitVec 32) (v : Word64) (bs : List UInt8)
    (hNonNeg : ¬ (rv.toInt < 0)) (hBs : bs = encodeU64LE v) :
    decodeWasmScalarOutcome rv bs = some (.ok (wordToCanonVal v)) := by
  unfold decodeWasmScalarOutcome
  simp only [hNonNeg, ↓reduceIte, hBs]
  have hd := decodeU64LE_encodeU64LE v []
  simp only [List.append_nil] at hd
  rw [hd]

private theorem decodeWasmEffects_1 (emits : List CanonEffectCall) (nm : String) (e0 : CanonExpr)
    (a0 : Word64) (hAt0 : emits[0]? = some { name := nm, args := [e0] }) :
    decodeWasmEffects? emits (encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64) =
      some [(nm, [.u64 a0.toNat])] := by
  have hlen : (encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64).length = 32 := by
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

private theorem decodeWasmEffects_2 (emits : List CanonEffectCall) (nm0 nm1 : String) (e0 e1 : CanonExpr)
    (a0 : Word64)
    (hAt0 : emits[0]? = some { name := nm0, args := [e0] })
    (hAt1 : emits[1]? = some { name := nm1, args := [e1] }) :
    decodeWasmEffects? emits
      (encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64 ++
       encodeU64LE 1#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64) =
      some [(nm0, [.u64 a0.toNat]), (nm1, [.u64 a0.toNat])] := by
  have hlen : (encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64 ++
       encodeU64LE 1#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64).length = 64 := by
    simp [encodeU64LE_length]
  unfold decodeWasmEffects?
  rw [hlen]
  simp only [show (64 % 32 != 0) = false by decide, Bool.false_eq_true, ↓reduceIte, show 64 / 32 = 2 by decide]
  unfold decodeWasmEffects?.go
  simp only [List.append_assoc]
  rw [decodeU64LE_encodeU64LE]; dsimp only
  rw [decodeU64LE_encodeU64LE]; dsimp only
  rw [decodeU64LE_encodeU64LE]; dsimp only
  rw [decodeU64LE_encodeU64LE]; dsimp only
  simp only [show (0#64 : BitVec 64).toNat = 0 by decide, hAt0]
  unfold decodeWasmEffects?.go
  rw [decodeU64LE_encodeU64LE]; dsimp only
  rw [decodeU64LE_encodeU64LE]; dsimp only
  rw [decodeU64LE_encodeU64LE]; dsimp only
  have hd8 := decodeU64LE_encodeU64LE 0#64 []
  simp only [List.append_nil] at hd8
  rw [hd8]; dsimp only
  simp only [show (1#64 : BitVec 64).toNat = 1 by decide, hAt1]
  rfl

private theorem decodeWasmEffects_3 (emits : List CanonEffectCall)
    (nm0 nm1 nm2 : String) (e0 e1a e1b e1c e2 : CanonExpr)
    (a0 a1 a2 : Word64)
    (hAt0 : emits[0]? = some { name := nm0, args := [e0] })
    (hAt1 : emits[1]? = some { name := nm1, args := [e1a, e1b, e1c] })
    (hAt2 : emits[2]? = some { name := nm2, args := [e2] }) :
    decodeWasmEffects? emits
      (encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64 ++
       encodeU64LE 1#64 ++ encodeU64LE a0 ++ encodeU64LE a1 ++ encodeU64LE a2 ++
       encodeU64LE 2#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64) =
      some [(nm0, [.u64 a0.toNat]), (nm1, [.u64 a0.toNat, .u64 a1.toNat, .u64 a2.toNat]), (nm2, [.u64 a0.toNat])] := by
  have hlen : (encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64 ++
       encodeU64LE 1#64 ++ encodeU64LE a0 ++ encodeU64LE a1 ++ encodeU64LE a2 ++
       encodeU64LE 2#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64).length = 96 := by
    simp [encodeU64LE_length]
  unfold decodeWasmEffects?
  rw [hlen]
  simp only [show (96 % 32 != 0) = false by decide, Bool.false_eq_true, ↓reduceIte, show 96 / 32 = 3 by decide]
  unfold decodeWasmEffects?.go
  simp only [List.append_assoc]
  rw [decodeU64LE_encodeU64LE]; dsimp only
  rw [decodeU64LE_encodeU64LE]; dsimp only
  rw [decodeU64LE_encodeU64LE]; dsimp only
  rw [decodeU64LE_encodeU64LE]; dsimp only
  simp only [show (0#64 : BitVec 64).toNat = 0 by decide, hAt0]
  unfold decodeWasmEffects?.go
  rw [decodeU64LE_encodeU64LE]; dsimp only
  rw [decodeU64LE_encodeU64LE]; dsimp only
  rw [decodeU64LE_encodeU64LE]; dsimp only
  rw [decodeU64LE_encodeU64LE]; dsimp only
  simp only [show (1#64 : BitVec 64).toNat = 1 by decide, hAt1]
  unfold decodeWasmEffects?.go
  rw [decodeU64LE_encodeU64LE]; dsimp only
  rw [decodeU64LE_encodeU64LE]; dsimp only
  rw [decodeU64LE_encodeU64LE]; dsimp only
  have hd12 := decodeU64LE_encodeU64LE 0#64 []
  simp only [List.append_nil] at hd12
  rw [hd12]; dsimp only
  simp only [show (2#64 : BitVec 64).toNat = 2 by decide, hAt2]
  rfl

-- Pure expected-outcome specifications for all 6 handlers (independent of initMem / secretRegion!)
private def h0Expect (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 : Word64) :
    BitVec 32 × List Word64 × List UInt8 × List UInt8 :=
  if s5 == 0#64 && s2 == 0#64 && !bitOf s0 a1.toNat then
    (0x60000008#32, [s0, s1, s2, s3, s4, 1#64, a0, a1, a2], encodeU64LE a0,
      encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64 ++
      encodeU64LE 1#64 ++ encodeU64LE a0 ++ encodeU64LE a1 ++ encodeU64LE a2 ++
      encodeU64LE 2#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64)
  else
    (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, s7, s8], [], [])

private def h1Expect (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 : Word64) :
    BitVec 32 × List Word64 × List UInt8 × List UInt8 :=
  if bitOf s0 a1.toNat then
    (0x20000008#32, [s0, s1, s2, s3, s4, s5, s6, s7, s8], encodeU64LE a0,
      encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64)
  else
    (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, s7, s8], [], [])

private def h2Expect (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 : Word64) :
    BitVec 32 × List Word64 × List UInt8 × List UInt8 :=
  if s5 == 1#64 && s6 == a0 && s2 == 0#64 then
    (0x00000008#32, [s0 ||| (1#64 <<< s7.toNat), s1 + 1#64, 1#64, a0, s7, 0#64, 0#64, 0#64, 0#64],
      encodeU64LE a0, [])
  else
    (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, s7, s8], [], [])

private def h3Expect (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 : Word64) :
    BitVec 32 × List Word64 × List UInt8 × List UInt8 :=
  if s2 == 1#64 && s3 == a0 then
    (0x20000008#32, [s0, s1, 0#64, 0#64, 0#64, s5, s6, s7, s8], encodeU64LE a0,
      encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64)
  else
    (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, s7, s8], [], [])

private def h45Expect (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 : Word64) :
    BitVec 32 × List Word64 × List UInt8 × List UInt8 :=
  if s5 == 1#64 && s6 == a0 then
    (0x40000008#32, [s0, s1, s2, s3, s4, 0#64, 0#64, 0#64, 0#64], encodeU64LE a0,
      encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64 ++
      encodeU64LE 1#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64)
  else
    (0xFFFFFFFF#32, [s0, s1, s2, s3, s4, s5, s6, s7, s8], [], [])

private theorem exec_h0 (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 : Word64)
    (entropyBytes : List UInt8) (initMem : WasmMem)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (hEnt : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len)
    (hInv : (toTransitionContract canonicalBehavior).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8))
    (hA0ne : a0 ≠ 0#64) (hA1lt : a1.toNat < 64) :
    let exp := h0Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2
    WasmStepResult s0 s1 s2 s3 s4 s5 s6 s7 s8 0 (by decide) [a0, a1, a2] entropyBytes initMem
      exp.1 exp.2.1 exp.2.2.1 exp.2.2.2 := by
  have hWInv := inv_extract s0 s1 s2 s3 s4 s5 s6 s7 s8 hInv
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
  rcases exec_to_postDispatch_h0 m0 a0 a1 a2 hIn0 hIn1 hIn2 with ⟨st0, hInit, hPre⟩
  let locs : Array Val := #[.i32 1#32, .i32 24#32, .i64 0#64, .i64 a0, .i64 a1, .i64 a2, .i64 0#64]
  have hA0 := step_skip_a0_eqz (m := m0) (cost := { alu := 17, mem := 3, branch := 3, mulDiv := 0, call := 0 }) (locs := locs) (a0 := a0) rfl hA0ne
  -- Enter cmd == 0 branch
  let oF : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail.tail.tail.tail.tail.tail.tail }
  have hEnter : StepsTo 3
      (mkFunc m0 { alu := 19, mem := 3, branch := 4, mulDiv := 0, call := 0 } locs [] postDispatchTail.tail.tail.tail)
      (mkTop m0 { alu := 21, mem := 3, branch := 5, mulDiv := 0, call := 0 } locs [] h0Body [oF]) := by
    intro fuel hle; match fuel with
    | f + 3 => exact runWasmObsAux_obs_independent workerWasmMod f _ _ []
  have hPreH0 : StepsTo (26 + 4 + 3 + 5) st0
      (mkTop m0 { alu := 24, mem := 3, branch := 6, mulDiv := 0, call := 0 } locs []
        (h0Body.drop 4) [oF]) :=
    ((hPre.trans hA0).trans hEnter).trans (step_guard_ge64_pass (a1 := a1) rfl hA1lt)
  have hLd5 : m0.loadBytesNat 0x001028 8 = .ok s5.toNat := loadBytesNat_of_readBytes_u64 m0 0x001028 s5 (by rw [hs0.sz]; decide) hs0.r5
  have hLd2 : m0.loadBytesNat 0x001010 8 = .ok s2.toNat := loadBytesNat_of_readBytes_u64 m0 0x001010 s2 (by rw [hs0.sz]; decide) hs0.r2
  have hLd0 : m0.loadBytesNat 0x001000 8 = .ok s0.toNat := loadBytesNat_of_readBytes_u64 m0 0x001000 s0 (by rw [hs0.sz]; decide) hs0.r0
  by_cases hs5 : s5 = 0#64
  · subst hs5
    have hPreG1 : StepsTo (26 + 4 + 3 + 5 + 6) st0
        (mkTop m0 { alu := 27, mem := 4, branch := 7, mulDiv := 0, call := 0 } locs []
          (h0Body.drop 9) [oF]) :=
      hPreH0.trans (step_guard_ne_const_pass 0x001028#32 hLd5)
    by_cases hs2 : s2 = 0#64
    · subst hs2
      have hPreG2 : StepsTo (26 + 4 + 3 + 5 + 6 + 6) st0
          (mkTop m0 { alu := 30, mem := 5, branch := 8, mulDiv := 0, call := 0 } locs []
            (h0Body.drop 14) [oF]) :=
        hPreG1.trans (step_guard_ne_const_pass 0x001010#32 hLd2)
      -- Bit check: (s0 >>> a1) &&& 1 != 0
      have hShrMod : a1.toNat % 64 = a1.toNat := Nat.mod_eq_of_lt hA1lt
      have hBitEval : StepsTo 8
          (mkTop m0 { alu := 30, mem := 5, branch := 8, mulDiv := 0, call := 0 } locs []
            (ld64 0x001000#32 ++ [.local_get 4, .i64_shr_u, .i64_const 1#64, .i64_and, .i64_const 0#64, .i64_ne, .if_ .empty retNeg1 none] ++
              (st64Const 0x001028#32 1#64 ++ st64Local 0x001030#32 3 ++ st64Local 0x001038#32 4 ++ st64Local 0x001040#32 5 ++
               st64Local 0x104000#32 3 ++
               st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++ st64Const 0x206010#32 0#64 ++ st64Const 0x206018#32 0#64 ++
               st64Const 0x206020#32 1#64 ++ st64Local 0x206028#32 3 ++ st64Local 0x206030#32 4 ++ st64Local 0x206038#32 5 ++
               st64Const 0x206040#32 2#64 ++ st64Local 0x206048#32 3 ++ st64Const 0x206050#32 0#64 ++ st64Const 0x206058#32 0#64 ++
               [.i32_const 0x60000008#32, .return_])) [oF])
          (mkTop m0 { alu := 37, mem := 6, branch := 8, mulDiv := 0, call := 0 } locs
            [boolToI32 (((BitVec.ushiftRight s0 a1.toNat) &&& 1#64) != 0#64)]
            (.if_ .empty retNeg1 none ::
              (st64Const 0x001028#32 1#64 ++ st64Local 0x001030#32 3 ++ st64Local 0x001038#32 4 ++ st64Local 0x001040#32 5 ++
               st64Local 0x104000#32 3 ++
               st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++ st64Const 0x206010#32 0#64 ++ st64Const 0x206018#32 0#64 ++
               st64Const 0x206020#32 1#64 ++ st64Local 0x206028#32 3 ++ st64Local 0x206030#32 4 ++ st64Local 0x206038#32 5 ++
               st64Const 0x206040#32 2#64 ++ st64Local 0x206048#32 3 ++ st64Const 0x206050#32 0#64 ++ st64Const 0x206058#32 0#64 ++
               [.i32_const 0x60000008#32, .return_])) [oF]) := by
        let tail0 : List Instr :=
          st64Const 0x001028#32 1#64 ++ st64Local 0x001030#32 3 ++ st64Local 0x001038#32 4 ++ st64Local 0x001040#32 5 ++
          st64Local 0x104000#32 3 ++
          st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++ st64Const 0x206010#32 0#64 ++ st64Const 0x206018#32 0#64 ++
          st64Const 0x206020#32 1#64 ++ st64Local 0x206028#32 3 ++ st64Local 0x206030#32 4 ++ st64Local 0x206038#32 5 ++
          st64Const 0x206040#32 2#64 ++ st64Local 0x206048#32 3 ++ st64Const 0x206050#32 0#64 ++ st64Const 0x206058#32 0#64 ++
          [.i32_const 0x60000008#32, .return_]
        have b1 := step_ld64_top (cost := { alu := 30, mem := 5, branch := 8, mulDiv := 0, call := 0 }) (locs := locs) (vals := [])
          (rest := [.local_get 4, .i64_shr_u, .i64_const 1#64, .i64_and, .i64_const 0#64, .i64_ne, .if_ .empty retNeg1 none] ++ tail0)
          (outer := [oF]) 0x001000#32 hLd0
        have b2 := step_local_get_top (mem := m0) (cost := { alu := 31, mem := 6, branch := 8, mulDiv := 0, call := 0 }) (locs := locs) (vals := [.i64 s0])
          (rest := [.i64_shr_u, .i64_const 1#64, .i64_and, .i64_const 0#64, .i64_ne, .if_ .empty retNeg1 none] ++ tail0)
          (outer := [oF]) (l := 4) (v := .i64 a1) rfl
        have b3 : StepsTo 1 (mkTop m0 { alu := 32, mem := 6, branch := 8, mulDiv := 0, call := 0 } locs [.i64 a1, .i64 s0] (.i64_shr_u :: ([.i64_const 1#64, .i64_and, .i64_const 0#64, .i64_ne, .if_ .empty retNeg1 none] ++ tail0)) [oF])
            (mkTop m0 { alu := 33, mem := 6, branch := 8, mulDiv := 0, call := 0 } locs [.i64 (BitVec.ushiftRight s0 a1.toNat)]
              ([.i64_const 1#64, .i64_and, .i64_const 0#64, .i64_ne, .if_ .empty retNeg1 none] ++ tail0) [oF]) := by
          apply StepsTo.step1 (evs := []); unfold stepWasmObs mkTop mkS; dsimp only; rw [hShrMod]; rfl
        have b4 : StepsTo 1 (mkTop m0 { alu := 33, mem := 6, branch := 8, mulDiv := 0, call := 0 } locs [.i64 (BitVec.ushiftRight s0 a1.toNat)]
              (.i64_const 1#64 :: ([.i64_and, .i64_const 0#64, .i64_ne, .if_ .empty retNeg1 none] ++ tail0)) [oF])
            (mkTop m0 { alu := 34, mem := 6, branch := 8, mulDiv := 0, call := 0 } locs [.i64 1#64, .i64 (BitVec.ushiftRight s0 a1.toNat)]
              ([.i64_and, .i64_const 0#64, .i64_ne, .if_ .empty retNeg1 none] ++ tail0) [oF]) :=
          StepsTo.step1 (evs := []) rfl
        have b5 : StepsTo 1 (mkTop m0 { alu := 34, mem := 6, branch := 8, mulDiv := 0, call := 0 } locs [.i64 1#64, .i64 (BitVec.ushiftRight s0 a1.toNat)]
              (.i64_and :: ([.i64_const 0#64, .i64_ne, .if_ .empty retNeg1 none] ++ tail0)) [oF])
            (mkTop m0 { alu := 35, mem := 6, branch := 8, mulDiv := 0, call := 0 } locs [.i64 (BitVec.ushiftRight s0 a1.toNat &&& 1#64)]
              ([.i64_const 0#64, .i64_ne, .if_ .empty retNeg1 none] ++ tail0) [oF]) :=
          StepsTo.step1 (evs := []) rfl
        have b6 : StepsTo 1 (mkTop m0 { alu := 35, mem := 6, branch := 8, mulDiv := 0, call := 0 } locs [.i64 (BitVec.ushiftRight s0 a1.toNat &&& 1#64)]
              (.i64_const 0#64 :: ([.i64_ne, .if_ .empty retNeg1 none] ++ tail0)) [oF])
            (mkTop m0 { alu := 36, mem := 6, branch := 8, mulDiv := 0, call := 0 } locs [.i64 0#64, .i64 (BitVec.ushiftRight s0 a1.toNat &&& 1#64)]
              ([.i64_ne, .if_ .empty retNeg1 none] ++ tail0) [oF]) :=
          StepsTo.step1 (evs := []) rfl
        have b7 : StepsTo 1 (mkTop m0 { alu := 36, mem := 6, branch := 8, mulDiv := 0, call := 0 } locs [.i64 0#64, .i64 (BitVec.ushiftRight s0 a1.toNat &&& 1#64)]
              (.i64_ne :: (.if_ .empty retNeg1 none :: tail0)) [oF])
            (mkTop m0 { alu := 37, mem := 6, branch := 8, mulDiv := 0, call := 0 } locs [boolToI32 (((BitVec.ushiftRight s0 a1.toNat) &&& 1#64) != 0#64)]
              (.if_ .empty retNeg1 none :: tail0) [oF]) :=
          StepsTo.step1 (evs := []) rfl
        exact (((((b1.trans b2).trans b3).trans b4).trans b5).trans b6).trans b7
      cases hbBit : bitOf s0 a1.toNat
      · -- ACCEPT! bit == 0
        have hBit0 : ((BitVec.ushiftRight s0 a1.toNat) &&& 1#64) = 0#64 := by
          have := bit_and_1_cases s0 a1.toNat hA1lt; rw [hbBit] at this; exact this
        rw [hBit0] at hBitEval
        have hG3 := step_if_skip_top (mem := m0) (cost := { alu := 37, mem := 6, branch := 8, mulDiv := 0, call := 0 }) (locs := locs) (vals := []) (tb := retNeg1)
          (rest := st64Const 0x001028#32 1#64 ++ st64Local 0x001030#32 3 ++ st64Local 0x001038#32 4 ++ st64Local 0x001040#32 5 ++
            st64Local 0x104000#32 3 ++
            st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++ st64Const 0x206010#32 0#64 ++ st64Const 0x206018#32 0#64 ++
            st64Const 0x206020#32 1#64 ++ st64Local 0x206028#32 3 ++ st64Local 0x206030#32 4 ++ st64Local 0x206038#32 5 ++
            st64Const 0x206040#32 2#64 ++ st64Local 0x206048#32 3 ++ st64Const 0x206050#32 0#64 ++ st64Const 0x206058#32 0#64 ++
            [.i32_const 0x60000008#32, .return_])
          (outer := [oF])
        rcases hs0.set_slot 5 1#64 (by decide) with ⟨m1, hS1, _, hSec1, hs1⟩
        rcases hs1.set_slot 6 a0 (by decide) with ⟨m2, hS2, _, hSec2, hs2'⟩
        rcases hs2'.set_slot 7 a1 (by decide) with ⟨m3, hS3, _, hSec3, hs3⟩
        rcases hs3.set_slot 8 a2 (by decide) with ⟨m4, hS4, _, hSec4, hs4⟩
        simp only [show (5 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 1 by decide, show (5 : Nat) ≠ 2 by decide,
          show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide, show (5 : Nat) ≠ 6 by decide,
          show (5 : Nat) ≠ 7 by decide, show (5 : Nat) ≠ 8 by decide,
          show (6 : Nat) ≠ 0 by decide, show (6 : Nat) ≠ 1 by decide, show (6 : Nat) ≠ 2 by decide,
          show (6 : Nat) ≠ 3 by decide, show (6 : Nat) ≠ 4 by decide, show (6 : Nat) ≠ 5 by decide,
          show (6 : Nat) ≠ 7 by decide, show (6 : Nat) ≠ 8 by decide,
          show (7 : Nat) ≠ 0 by decide, show (7 : Nat) ≠ 1 by decide, show (7 : Nat) ≠ 2 by decide,
          show (7 : Nat) ≠ 3 by decide, show (7 : Nat) ≠ 4 by decide, show (7 : Nat) ≠ 5 by decide,
          show (7 : Nat) ≠ 6 by decide, show (7 : Nat) ≠ 8 by decide,
          show (8 : Nat) ≠ 0 by decide, show (8 : Nat) ≠ 1 by decide, show (8 : Nat) ≠ 2 by decide,
          show (8 : Nat) ≠ 3 by decide, show (8 : Nat) ≠ 4 by decide, show (8 : Nat) ≠ 5 by decide,
          show (8 : Nat) ≠ 6 by decide, show (8 : Nat) ≠ 7 by decide, ↓reduceIte] at hs1 hs2' hs3 hs4
        rcases exec_out_eff3 (cost := { alu := 45, mem := 10, branch := 9, mulDiv := 0, call := 0 }) (locs := locs) (outer := [oF]) hs4 rfl rfl rfl with
          ⟨fm, hHaltEff, hsF, hOutF, hEffF, hSecF⟩
        have hHaltAll : HaltsWith _ st0 0x60000008#32 fm (({ alu := 45, mem := 10, branch := 9, mulDiv := 0, call := 0 } : WasmCostVec).add { alu := 27, mem := 13, branch := 1 }) :=
          ((((((hPreG2.trans hBitEval).trans hG3).trans (step_st64Const_top 0x001028#32 hS1)).trans
            (step_st64Local_top 0x001030#32 (l := 3) rfl hS2)).trans
            (step_st64Local_top 0x001038#32 (l := 4) rfl hS3)).trans
            (step_st64Local_top 0x001040#32 (l := 5) rfl hS4)).halt hHaltEff
        have hRun := exec_from_init hInit hHaltAll (by decide)
        have hPostInv : WorkerInv s0 s1 0#64 s3 s4 1#64 a0 a1 a2 :=
          ⟨hWInv.cnt_le, hWInv.cnt_pop, hA1lt, hWInv.pmsg_lt, hWInv.hasP_bin, Or.inr rfl,
           fun h => absurd h (by decide), fun _ => ⟨hA0ne, hbBit⟩, hWInv.noP_tag0, hWInv.inP_ok⟩
        have hMod0 : s0.toNat >>> a1.toNat % 2 = 0 := by rw [nat_shr_mod2_eq]; exact congrArg BitVec.toNat hBit0
        have hA0gt : 0 < a0.toNat := by
          cases Nat.eq_zero_or_pos a0.toNat with
          | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) hA0ne
          | inr hp => exact hp
        simp only [h0Expect, beq_self_eq_true, hbBit, Bool.not_false, Bool.and_self, ↓reduceIte]
        refine ⟨⟨fm, _, .ok (wordToCanonVal a0),
          [("pg_begin", [.u64 a0.toNat]), ("pg_upsert_if_absent", [.u64 a0.toNat, .u64 a1.toNat, .u64 a2.toNat]), ("pg_commit", [.u64 a0.toNat])],
          by simpa [inputBytes, hInLen] using hRun, hsF.sz, ⟨by decide, by decide, by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide,
          hsF.read72, hOutF, hEffF, hsF.decode9,
          decodeWasmScalarOutcome_ok 0x60000008#32 a0 _ (by decide) hOutF,
          by change decodeWasmEffects? _ (readBytes fm 0x206000 96) = _; rw [hEffF]; exact decodeWasmEffects_3 _ _ _ _ _ _ _ _ _ a0 a1 a2 rfl rfl rfl,
          inv_make _ _ _ _ _ _ _ _ _ hPostInv, ?_,
          by rw [hSecF, hSec4, hSec3, hSec2, hSec1, hSec0]⟩⟩
        refine ⟨_, List.Mem.head _, rfl, [("delivery_tag", .u64 a0.toNat), ("msg_id", .u64 a1.toNat), ("payload", .u64 a2.toNat)], rfl, ?_, ?_, rfl, ?_, ?_⟩
        · intro sf' hsf' hNotC
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf' hNotC
          rcases hsf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> simp at hNotC
        · unfold evalProp
          simp [hA1lt, hMod0, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
        · change evalProp _ _ (mkEnv s0 s1 0#64 s3 s4 1#64 a0 a1 a2) _
          unfold evalProp
          simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange, envBind, wordToCanonVal]
        · intro c hc; simp at hc
      · -- REJECT: bit == 1
        have hBit1 : ((BitVec.ushiftRight s0 a1.toNat) &&& 1#64) = 1#64 := by
          have := bit_and_1_cases s0 a1.toNat hA1lt; rw [hbBit] at this; exact this
        rw [hBit1] at hBitEval
        have hHaltR := (hPreG2.trans hBitEval).halt
          (halt_if_retNeg1_top (mem := m0) (cost := { alu := 37, mem := 6, branch := 8, mulDiv := 0, call := 0 }) (locs := locs) (vals := []) (outer := [oF]))
        have hRun := exec_from_init hInit hHaltR (by decide)
        have hMod1 : s0.toNat >>> a1.toNat % 2 = 1 := by rw [nat_shr_mod2_eq]; exact congrArg BitVec.toNat hBit1
        simp only [h0Expect, beq_self_eq_true, hbBit, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
          (by simpa [inputBytes, hInLen] using hRun) ⟨by decide, by decide, by decide, by decide, by decide⟩
          ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
            simp only [workerTrans, canonicalBehavior, List.getElem_cons_zero] at hpEnv hAcc
            simp [bindParams, wordToCanonVal] at hpEnv; subst pEnv
            unfold evalProp at hAcc
            simp [hA1lt, hMod1, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
    · -- REJECT: s2 != 0
      have hHaltR := hPreG1.halt
        (halt_guard_ne_const_fail (mem := m0) (cost := { alu := 27, mem := 4, branch := 7, mulDiv := 0, call := 0 }) (locs := locs) (outer := [oF]) 0x001010#32 hLd2 hs2)
      have hRun := exec_from_init hInit hHaltR (by decide)
      have hs2ne : s2.toNat ≠ 0 := fun hz => hs2 (BitVec.eq_of_toNat_eq hz)
      have hB : (s2 == 0#64) = false := beq_false_of_ne hs2
      simp only [h0Expect, beq_self_eq_true, hB, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
        (by simpa [inputBytes, hInLen] using hRun) ⟨by decide, by decide, by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
          simp only [workerTrans, canonicalBehavior, List.getElem_cons_zero] at hpEnv hAcc
          simp [bindParams, wordToCanonVal] at hpEnv; subst pEnv
          unfold evalProp at hAcc
          simp [hA1lt, hs2ne, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
  · -- REJECT: s5 != 0
    have hHaltR := hPreH0.halt
      (halt_guard_ne_const_fail (mem := m0) (cost := { alu := 24, mem := 3, branch := 6, mulDiv := 0, call := 0 }) (locs := locs) (outer := [oF]) 0x001028#32 hLd5 hs5)
    have hRun := exec_from_init hInit hHaltR (by decide)
    have hs5ne : s5.toNat ≠ 0 := fun hz => hs5 (BitVec.eq_of_toNat_eq hz)
    have hB : (s5 == 0#64) = false := beq_false_of_ne hs5
    simp only [h0Expect, hB, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
      (by simpa [inputBytes, hInLen] using hRun) ⟨by decide, by decide, by decide, by decide, by decide⟩
      ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
        simp only [workerTrans, canonicalBehavior, List.getElem_cons_zero] at hpEnv hAcc
        simp [bindParams, wordToCanonVal] at hpEnv; subst pEnv
        unfold evalProp at hAcc
        simp [hA1lt, hs5ne, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)

private theorem exec_h1 (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 : Word64)
    (entropyBytes : List UInt8) (initMem : WasmMem)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (hEnt : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len)
    (hInv : (toTransitionContract canonicalBehavior).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8))
    (hA0ne : a0 ≠ 0#64) (hA1lt : a1.toNat < 64) :
    let exp := h1Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1
    WasmStepResult s0 s1 s2 s3 s4 s5 s6 s7 s8 1 (by decide) [a0, a1] entropyBytes initMem
      exp.1 exp.2.1 exp.2.2.1 exp.2.2.2 := by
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
  rcases exec_to_postDispatch_h1 m0 a0 a1 hIn0 hIn1 with ⟨st0, hInit, hPre⟩
  let locs : Array Val := #[.i32 2#32, .i32 16#32, .i64 1#64, .i64 a0, .i64 a1, .i64 0#64, .i64 0#64]
  have hA0 := step_skip_a0_eqz (m := m0) (cost := { alu := 15, mem := 2, branch := 3, mulDiv := 0, call := 0 }) (locs := locs) (a0 := a0) rfl hA0ne
  -- Skip cmd==0, enter cmd==1
  let oF : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail }
  have hSkip0 : StepsTo 4
      (mkFunc m0 { alu := 17, mem := 2, branch := 4, mulDiv := 0, call := 0 } locs [] postDispatchTail.tail.tail.tail)
      (mkFunc m0 { alu := 19, mem := 2, branch := 5, mulDiv := 0, call := 0 } locs [] postDispatchTail.tail.tail.tail.tail.tail.tail) := by
    intro fuel hle; match fuel with
    | f + 4 => exact runWasmObsAux_obs_independent workerWasmMod f _ _ []
  have hEnter1 : StepsTo 4
      (mkFunc m0 { alu := 19, mem := 2, branch := 5, mulDiv := 0, call := 0 } locs [] postDispatchTail.tail.tail.tail.tail.tail.tail)
      (mkTop m0 { alu := 22, mem := 2, branch := 6, mulDiv := 0, call := 0 } locs [] h1Body [oF]) := by
    intro fuel hle; match fuel with
    | f + 4 => exact runWasmObsAux_obs_independent workerWasmMod f _ _ []
  have hG0 := step_guard_ge64_pass (mem := m0) (cost := { alu := 22, mem := 2, branch := 6, mulDiv := 0, call := 0 })
    (locs := locs)
    (rest := ld64 0x001000#32 ++ [.local_get 4, .i64_shr_u, .i64_const 1#64, .i64_and, .i64_eqz, .if_ .empty retNeg1 none] ++
      (st64Local 0x104000#32 3 ++
       st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++
       st64Const 0x206010#32 0#64 ++ st64Const 0x206018#32 0#64 ++
       [.i32_const 0x20000008#32, .return_]))
    (outer := [oF]) (a1 := a1) rfl hA1lt
  have hPreH1 := (((hPre.trans hA0).trans hSkip0).trans hEnter1).trans hG0
  have hLd0 : m0.loadBytesNat 0x001000 8 = .ok s0.toNat := loadBytesNat_of_readBytes_u64 m0 0x001000 s0 (by rw [hs0.sz]; decide) hs0.r0
  have hShrMod : a1.toNat % 64 = a1.toNat := Nat.mod_eq_of_lt hA1lt
  have hBitEval : StepsTo 7
      (mkTop m0 { alu := 25, mem := 2, branch := 7, mulDiv := 0, call := 0 } locs []
        (ld64 0x001000#32 ++ [.local_get 4, .i64_shr_u, .i64_const 1#64, .i64_and, .i64_eqz, .if_ .empty retNeg1 none] ++
          (st64Local 0x104000#32 3 ++
           st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++
           st64Const 0x206010#32 0#64 ++ st64Const 0x206018#32 0#64 ++
           [.i32_const 0x20000008#32, .return_])) [oF])
      (mkTop m0 { alu := 31, mem := 3, branch := 7, mulDiv := 0, call := 0 } locs
        [boolToI32 (((BitVec.ushiftRight s0 a1.toNat) &&& 1#64) == 0#64)]
        (.if_ .empty retNeg1 none ::
          (st64Local 0x104000#32 3 ++
           st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++
           st64Const 0x206010#32 0#64 ++ st64Const 0x206018#32 0#64 ++
           [.i32_const 0x20000008#32, .return_])) [oF]) := by
    let tail1 : List Instr :=
      st64Local 0x104000#32 3 ++
      st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++
      st64Const 0x206010#32 0#64 ++ st64Const 0x206018#32 0#64 ++
      [.i32_const 0x20000008#32, .return_]
    have b1 := step_ld64_top (cost := { alu := 25, mem := 2, branch := 7, mulDiv := 0, call := 0 }) (locs := locs) (vals := [])
      (rest := [.local_get 4, .i64_shr_u, .i64_const 1#64, .i64_and, .i64_eqz, .if_ .empty retNeg1 none] ++ tail1)
      (outer := [oF]) 0x001000#32 hLd0
    have b2 := step_local_get_top (mem := m0) (cost := { alu := 26, mem := 3, branch := 7, mulDiv := 0, call := 0 }) (locs := locs) (vals := [.i64 s0])
      (rest := [.i64_shr_u, .i64_const 1#64, .i64_and, .i64_eqz, .if_ .empty retNeg1 none] ++ tail1)
      (outer := [oF]) (l := 4) (v := .i64 a1) rfl
    have b3 : StepsTo 1 (mkTop m0 { alu := 27, mem := 3, branch := 7, mulDiv := 0, call := 0 } locs [.i64 a1, .i64 s0] (.i64_shr_u :: ([.i64_const 1#64, .i64_and, .i64_eqz, .if_ .empty retNeg1 none] ++ tail1)) [oF])
        (mkTop m0 { alu := 28, mem := 3, branch := 7, mulDiv := 0, call := 0 } locs [.i64 (BitVec.ushiftRight s0 a1.toNat)]
          ([.i64_const 1#64, .i64_and, .i64_eqz, .if_ .empty retNeg1 none] ++ tail1) [oF]) := by
      apply StepsTo.step1 (evs := []); unfold stepWasmObs mkTop mkS; dsimp only; rw [hShrMod]; rfl
    have b4 : StepsTo 1 (mkTop m0 { alu := 28, mem := 3, branch := 7, mulDiv := 0, call := 0 } locs [.i64 (BitVec.ushiftRight s0 a1.toNat)]
          (.i64_const 1#64 :: ([.i64_and, .i64_eqz, .if_ .empty retNeg1 none] ++ tail1)) [oF])
        (mkTop m0 { alu := 29, mem := 3, branch := 7, mulDiv := 0, call := 0 } locs [.i64 1#64, .i64 (BitVec.ushiftRight s0 a1.toNat)]
          ([.i64_and, .i64_eqz, .if_ .empty retNeg1 none] ++ tail1) [oF]) :=
      StepsTo.step1 (evs := []) rfl
    have b5 : StepsTo 1 (mkTop m0 { alu := 29, mem := 3, branch := 7, mulDiv := 0, call := 0 } locs [.i64 1#64, .i64 (BitVec.ushiftRight s0 a1.toNat)]
          (.i64_and :: ([.i64_eqz, .if_ .empty retNeg1 none] ++ tail1)) [oF])
        (mkTop m0 { alu := 30, mem := 3, branch := 7, mulDiv := 0, call := 0 } locs [.i64 (BitVec.ushiftRight s0 a1.toNat &&& 1#64)]
          ([.i64_eqz, .if_ .empty retNeg1 none] ++ tail1) [oF]) :=
      StepsTo.step1 (evs := []) rfl
    have b6 : StepsTo 1 (mkTop m0 { alu := 30, mem := 3, branch := 7, mulDiv := 0, call := 0 } locs [.i64 (BitVec.ushiftRight s0 a1.toNat &&& 1#64)]
          (.i64_eqz :: (.if_ .empty retNeg1 none :: tail1)) [oF])
        (mkTop m0 { alu := 31, mem := 3, branch := 7, mulDiv := 0, call := 0 } locs [boolToI32 (((BitVec.ushiftRight s0 a1.toNat) &&& 1#64) == 0#64)]
          (.if_ .empty retNeg1 none :: tail1) [oF]) :=
      StepsTo.step1 (evs := []) rfl
    exact ((((b1.trans b2).trans b3).trans b4).trans b5).trans b6
  cases hbBit : bitOf s0 a1.toNat
  · -- REJECT: bit == 0
    have hBit0 : ((BitVec.ushiftRight s0 a1.toNat) &&& 1#64) = 0#64 := by
      have := bit_and_1_cases s0 a1.toNat hA1lt; rw [hbBit] at this; exact this
    rw [hBit0] at hBitEval
    have hHaltR := (hPreH1.trans hBitEval).halt
      (halt_if_retNeg1_top (mem := m0) (cost := { alu := 31, mem := 3, branch := 7, mulDiv := 0, call := 0 }) (locs := locs) (vals := []) (outer := [oF]))
    have hRun := exec_from_init hInit hHaltR (by decide)
    have hMod0 : s0.toNat >>> a1.toNat % 2 = 0 := by rw [nat_shr_mod2_eq]; exact congrArg BitVec.toNat hBit0
    simp only [h1Expect, hbBit, Bool.false_eq_true, ↓reduceIte]
    exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
      (by simpa [inputBytes, hInLen] using hRun) ⟨by decide, by decide, by decide, by decide, by decide⟩
      ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
        simp only [workerTrans, canonicalBehavior, List.getElem_cons_succ, List.getElem_cons_zero] at hpEnv hAcc
        simp [bindParams, wordToCanonVal] at hpEnv; subst pEnv
        unfold evalProp at hAcc
        simp [hA1lt, hMod0, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
  · -- ACCEPT: bit == 1
    have hBit1 : ((BitVec.ushiftRight s0 a1.toNat) &&& 1#64) = 1#64 := by
      have := bit_and_1_cases s0 a1.toNat hA1lt; rw [hbBit] at this; exact this
    rw [hBit1] at hBitEval
    have hG1 := step_if_skip_top (mem := m0) (cost := { alu := 31, mem := 3, branch := 7, mulDiv := 0, call := 0 }) (locs := locs) (vals := []) (tb := retNeg1)
      (rest := st64Local 0x104000#32 3 ++
        st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++
        st64Const 0x206010#32 0#64 ++ st64Const 0x206018#32 0#64 ++
        [.i32_const 0x20000008#32, .return_])
      (outer := [oF])
    rcases exec_out_eff1 (cost := { alu := 31, mem := 3, branch := 8, mulDiv := 0, call := 0 }) (locs := locs) (outer := [oF]) hs0 rfl with
      ⟨fm, hHaltEff, hsF, hOutF, hEffF, hSecF⟩
    have hHaltAll := ((hPreH1.trans hBitEval).trans hG1).halt hHaltEff
    have hRun := exec_from_init hInit hHaltAll (by decide)
    have hMod1 : s0.toNat >>> a1.toNat % 2 = 1 := by rw [nat_shr_mod2_eq]; exact congrArg BitVec.toNat hBit1
    simp only [h1Expect, hbBit, ↓reduceIte]
    refine ⟨⟨fm, _, .ok (wordToCanonVal a0), [("rmq_ack", [.u64 a0.toNat])],
      by simpa [inputBytes, hInLen] using hRun, hsF.sz, ⟨by decide, by decide, by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide,
      hsF.read72, hOutF, hEffF, hsF.decode9,
      decodeWasmScalarOutcome_ok 0x20000008#32 a0 _ (by decide) hOutF,
      by change decodeWasmEffects? _ (readBytes fm 0x206000 32) = _; rw [hEffF]; exact decodeWasmEffects_1 _ _ _ a0 rfl,
      hInv, ?_, by rw [hSecF, hSec0]⟩⟩
    refine ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, [("delivery_tag", .u64 a0.toNat), ("msg_id", .u64 a1.toNat)], rfl,
      fun _ _ _ => rfl, ?_, rfl, ?_, ?_⟩
    · unfold evalProp
      simp [hA1lt, hMod1, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
    · unfold evalProp
      simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, envBind, wordToCanonVal]
    · intro c hc; simp at hc

private theorem exec_h2 (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 : Word64)
    (entropyBytes : List UInt8) (initMem : WasmMem)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (hEnt : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len)
    (hInv : (toTransitionContract canonicalBehavior).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8))
    (hA0ne : a0 ≠ 0#64) :
    let exp := h2Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0
    WasmStepResult s0 s1 s2 s3 s4 s5 s6 s7 s8 2 (by decide) [a0] entropyBytes initMem
      exp.1 exp.2.1 exp.2.2.1 exp.2.2.2 := by
  have hWInv := inv_extract s0 s1 s2 s3 s4 s5 s6 s7 s8 hInv
  have hInLen : (encodeWordsLE [a0]).length = 8 := by rw [encodeWordsLE_length]; rfl
  let stateBytes := encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]
  let inputBytes := encodeWordsLE [a0]
  let m0 := preparePrivateMem standardPrivateLayout initMem stateBytes inputBytes entropyBytes
  have hs0 := prepared_state_slots initMem s0 s1 s2 s3 s4 s5 s6 s7 s8 inputBytes entropyBytes hSz (by rw [hInLen]; decide)
  have hIn0 := prepared_input_1 initMem stateBytes entropyBytes a0 hSz
  have hStLen72 : stateBytes.length ≤ standardPrivateLayout.stateRegion.len := by
    have : stateBytes.length = 72 := by rw [encodeWordsLE_length]; rfl
    rw [this]; decide
  have hSec0 := preparePrivateMem_preserves_secret standardPrivateLayout_valid initMem stateBytes inputBytes entropyBytes
    hStLen72 (by rw [hInLen]; decide) hEnt
  rcases exec_to_postDispatch_h2 m0 a0 hIn0 with ⟨st0, hInit, hPre⟩
  let locs : Array Val := #[.i32 3#32, .i32 8#32, .i64 2#64, .i64 a0, .i64 0#64, .i64 0#64, .i64 0#64]
  have hA0 := step_skip_a0_eqz (m := m0) (cost := { alu := 16, mem := 1, branch := 4, mulDiv := 0, call := 0 }) (locs := locs) (a0 := a0) rfl hA0ne
  let oF : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail }
  have hSkip01 : StepsTo 9
      (mkFunc m0 { alu := 18, mem := 1, branch := 5, mulDiv := 0, call := 0 } locs [] postDispatchTail.tail.tail.tail)
      (mkFunc m0 { alu := 23, mem := 1, branch := 7, mulDiv := 0, call := 0 } locs [] postDispatchTail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail) := by
    intro fuel hle; match fuel with
    | f + 9 => exact runWasmObsAux_obs_independent workerWasmMod f _ _ []
  have hEnter2 : StepsTo 4
      (mkFunc m0 { alu := 23, mem := 1, branch := 7, mulDiv := 0, call := 0 } locs [] postDispatchTail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail)
      (mkTop m0 { alu := 26, mem := 1, branch := 8, mulDiv := 0, call := 0 } locs [] h2Body [oF]) := by
    intro fuel hle; match fuel with
    | f + 4 => exact runWasmObsAux_obs_independent workerWasmMod f _ _ []
  have hPreH2 := ((hPre.trans hA0).trans hSkip01).trans hEnter2
  have hLd5 : m0.loadBytesNat 0x001028 8 = .ok s5.toNat := loadBytesNat_of_readBytes_u64 m0 0x001028 s5 (by rw [hs0.sz]; decide) hs0.r5
  have hLd6 : m0.loadBytesNat 0x001030 8 = .ok s6.toNat := loadBytesNat_of_readBytes_u64 m0 0x001030 s6 (by rw [hs0.sz]; decide) hs0.r6
  have hLd2 : m0.loadBytesNat 0x001010 8 = .ok s2.toNat := loadBytesNat_of_readBytes_u64 m0 0x001010 s2 (by rw [hs0.sz]; decide) hs0.r2
  have hLd7 : m0.loadBytesNat 0x001038 8 = .ok s7.toNat := loadBytesNat_of_readBytes_u64 m0 0x001038 s7 (by rw [hs0.sz]; decide) hs0.r7
  have hLd0 : m0.loadBytesNat 0x001000 8 = .ok s0.toNat := loadBytesNat_of_readBytes_u64 m0 0x001000 s0 (by rw [hs0.sz]; decide) hs0.r0
  by_cases hs5 : s5 = 1#64
  · subst s5
    have hG1 := step_guard_ne_const_pass (mem := m0) (cost := { alu := 26, mem := 1, branch := 8, mulDiv := 0, call := 0 }) (locs := locs) (rest := h2Body.drop 5) (outer := [oF]) 0x001028#32 hLd5
    by_cases hs6 : s6 = a0
    · subst s6
      have hG2 := step_guard_ne_local3_pass (mem := m0) (cost := { alu := 29, mem := 2, branch := 9, mulDiv := 0, call := 0 }) (locs := locs) (rest := h2Body.drop 10) (outer := [oF]) 0x001030#32 rfl hLd6
      by_cases hs2 : s2 = 0#64
      · subst s2
        have hG3 := step_guard_ne_const_pass (mem := m0) (cost := { alu := 32, mem := 3, branch := 10, mulDiv := 0, call := 0 }) (locs := locs) (rest := h2Body.drop 15) (outer := [oF]) 0x001010#32 hLd2
        -- Load s7 into local 6
        let locs6 : Array Val := #[.i32 3#32, .i32 8#32, .i64 2#64, .i64 a0, .i64 0#64, .i64 0#64, .i64 s7]
        have hL7 : StepsTo 3 (mkTop m0 { alu := 35, mem := 4, branch := 11, mulDiv := 0, call := 0 } locs [] (h2Body.drop 15) [oF])
            (mkTop m0 { alu := 37, mem := 5, branch := 11, mulDiv := 0, call := 0 } locs6 [] (h2Body.drop 18) [oF]) :=
          (step_ld64_top (rest := .local_set 6 :: h2Body.drop 18) 0x001038#32 hLd7).trans
            (step_local_set_top (locs := locs) (l := 6) (v := .i64 s7) (by simp [locs]))
        -- Store s0' = s0 ||| (1 <<< s7)
        let newMask : Word64 := s0 ||| (1#64 <<< s7.toNat)
        let newCnt : Word64 := s1 + 1#64
        rcases hs0.set_slot 0 newMask (by decide) with ⟨m1, hS0, _, hSec1, hs1⟩
        simp only [show (0 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 3 by decide,
          show (0 : Nat) ≠ 4 by decide, show (0 : Nat) ≠ 5 by decide, show (0 : Nat) ≠ 6 by decide,
          show (0 : Nat) ≠ 7 by decide, show (0 : Nat) ≠ 8 by decide, ↓reduceIte] at hs1
        have hLd1 : m1.loadBytesNat 0x001008 8 = .ok s1.toNat := loadBytesNat_of_readBytes_u64 m1 0x001008 s1 (by rw [hs1.sz]; decide) hs1.r1
        rcases hs1.set_slot 1 newCnt (by decide) with ⟨m2, hS1, _, hSec2, hs2'⟩
        rcases hs2'.set_slot 2 1#64 (by decide) with ⟨m3, hS2, _, hSec3, hs3⟩
        rcases hs3.set_slot 3 a0 (by decide) with ⟨m4, hS3, _, hSec4, hs4⟩
        rcases hs4.set_slot 4 s7 (by decide) with ⟨m5, hS4, _, hSec5, hs5'⟩
        rcases hs5'.set_slot 5 0#64 (by decide) with ⟨m6, hS5, _, hSec6, hs6'⟩
        rcases hs6'.set_slot 6 0#64 (by decide) with ⟨m7, hS6, _, hSec7, hs7⟩
        rcases hs7.set_slot 7 0#64 (by decide) with ⟨m8, hS7, _, hSec8, hs8⟩
        rcases hs8.set_slot 8 0#64 (by decide) with ⟨m9, hS8, _, hSec9, hs9⟩
        simp only [show (1 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 3 by decide,
          show (1 : Nat) ≠ 4 by decide, show (1 : Nat) ≠ 5 by decide, show (1 : Nat) ≠ 6 by decide,
          show (1 : Nat) ≠ 7 by decide, show (1 : Nat) ≠ 8 by decide,
          show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 3 by decide,
          show (2 : Nat) ≠ 4 by decide, show (2 : Nat) ≠ 5 by decide, show (2 : Nat) ≠ 6 by decide,
          show (2 : Nat) ≠ 7 by decide, show (2 : Nat) ≠ 8 by decide,
          show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
          show (3 : Nat) ≠ 4 by decide, show (3 : Nat) ≠ 5 by decide, show (3 : Nat) ≠ 6 by decide,
          show (3 : Nat) ≠ 7 by decide, show (3 : Nat) ≠ 8 by decide,
          show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide,
          show (4 : Nat) ≠ 3 by decide, show (4 : Nat) ≠ 5 by decide, show (4 : Nat) ≠ 6 by decide,
          show (4 : Nat) ≠ 7 by decide, show (4 : Nat) ≠ 8 by decide,
          show (5 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 1 by decide, show (5 : Nat) ≠ 2 by decide,
          show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide, show (5 : Nat) ≠ 6 by decide,
          show (5 : Nat) ≠ 7 by decide, show (5 : Nat) ≠ 8 by decide,
          show (6 : Nat) ≠ 0 by decide, show (6 : Nat) ≠ 1 by decide, show (6 : Nat) ≠ 2 by decide,
          show (6 : Nat) ≠ 3 by decide, show (6 : Nat) ≠ 4 by decide, show (6 : Nat) ≠ 5 by decide,
          show (6 : Nat) ≠ 7 by decide, show (6 : Nat) ≠ 8 by decide,
          show (7 : Nat) ≠ 0 by decide, show (7 : Nat) ≠ 1 by decide, show (7 : Nat) ≠ 2 by decide,
          show (7 : Nat) ≠ 3 by decide, show (7 : Nat) ≠ 4 by decide, show (7 : Nat) ≠ 5 by decide,
          show (7 : Nat) ≠ 6 by decide, show (7 : Nat) ≠ 8 by decide,
          show (8 : Nat) ≠ 0 by decide, show (8 : Nat) ≠ 1 by decide, show (8 : Nat) ≠ 2 by decide,
          show (8 : Nat) ≠ 3 by decide, show (8 : Nat) ≠ 4 by decide, show (8 : Nat) ≠ 5 by decide,
          show (8 : Nat) ≠ 6 by decide, show (8 : Nat) ≠ 7 by decide, ↓reduceIte] at hs2' hs3 hs4 hs5' hs6' hs7 hs8 hs9
        rcases storeBytesNat_8_u64_readBytes m9 0x104000 a0 (by rw [hs9.sz]; decide) with ⟨fm, hSOut, _, _, hOutF, _⟩
        have hsF := hs9.store_outside hSOut (by decide)
        have hSecF := store_preserves_secret hSOut (by decide)
        -- Step mask update: [.i32_const 0x1000] ++ ld64 0x1000 ++ [.i64_const 1, .local_get 6, .i64_shl, .i64_or, .i64_store ma8]
        have hShlMod : s7.toNat % 64 = s7.toNat := Nat.mod_eq_of_lt hWInv.imsg_lt
        have hUpd0 : StepsTo 8 (mkTop m0 { alu := 37, mem := 5, branch := 11, mulDiv := 0, call := 0 } locs6 [] (h2Body.drop 18) [oF])
            (mkTop m1 { alu := 43, mem := 7, branch := 11, mulDiv := 0, call := 0 } locs6 [] (h2Body.drop 26) [oF]) := by
          have u1 : StepsTo 1 (mkTop m0 { alu := 37, mem := 5, branch := 11, mulDiv := 0, call := 0 } locs6 [] (h2Body.drop 18) [oF])
              (mkTop m0 { alu := 38, mem := 5, branch := 11, mulDiv := 0, call := 0 } locs6 [.i32 0x001000#32] (h2Body.drop 19) [oF]) :=
            StepsTo.step1 (evs := []) rfl
          have u2 := step_ld64_top (mem := m0) (cost := { alu := 38, mem := 5, branch := 11, mulDiv := 0, call := 0 }) (locs := locs6) (vals := [.i32 0x001000#32]) (rest := h2Body.drop 21) (outer := [oF]) 0x001000#32 hLd0
          have u3 : StepsTo 1 (mkTop m0 { alu := 39, mem := 6, branch := 11, mulDiv := 0, call := 0 } locs6 [.i64 s0, .i32 0x001000#32] (h2Body.drop 21) [oF])
              (mkTop m0 { alu := 40, mem := 6, branch := 11, mulDiv := 0, call := 0 } locs6 [.i64 1#64, .i64 s0, .i32 0x001000#32] (h2Body.drop 22) [oF]) :=
            StepsTo.step1 (evs := []) rfl
          have u4 := step_local_get_top (mem := m0) (cost := { alu := 40, mem := 6, branch := 11, mulDiv := 0, call := 0 }) (locs := locs6) (vals := [.i64 1#64, .i64 s0, .i32 0x001000#32]) (rest := h2Body.drop 23) (outer := [oF]) (l := 6) (v := .i64 s7) rfl
          have u5 : StepsTo 1 (mkTop m0 { alu := 41, mem := 6, branch := 11, mulDiv := 0, call := 0 } locs6 [.i64 s7, .i64 1#64, .i64 s0, .i32 0x001000#32] (h2Body.drop 23) [oF])
              (mkTop m0 { alu := 42, mem := 6, branch := 11, mulDiv := 0, call := 0 } locs6 [.i64 (1#64 <<< s7.toNat), .i64 s0, .i32 0x001000#32] (h2Body.drop 24) [oF]) := by
            apply StepsTo.step1 (evs := []); unfold stepWasmObs mkTop mkS; dsimp only; rw [hShlMod]; rfl
          have u6 : StepsTo 1 (mkTop m0 { alu := 42, mem := 6, branch := 11, mulDiv := 0, call := 0 } locs6 [.i64 (1#64 <<< s7.toNat), .i64 s0, .i32 0x001000#32] (h2Body.drop 24) [oF])
              (mkTop m0 { alu := 43, mem := 6, branch := 11, mulDiv := 0, call := 0 } locs6 [.i64 newMask, .i32 0x001000#32] (h2Body.drop 25) [oF]) :=
            StepsTo.step1 (evs := []) rfl
          have u7 := step_st64_top (mem := m0) (mem' := m1) (cost := { alu := 43, mem := 6, branch := 11, mulDiv := 0, call := 0 }) (locs := locs6) (vals := []) (rest := h2Body.drop 26) (outer := [oF]) 0x001000#32 (v := newMask) hS0
          exact (((((u1.trans u2).trans u3).trans u4).trans u5).trans u6).trans u7
        -- Step count update: [.i32_const 0x1008] ++ ld64 0x1008 ++ [.i64_const 1, .i64_add, .i64_store ma8]
        have hUpd1 : StepsTo 6 (mkTop m1 { alu := 43, mem := 7, branch := 11, mulDiv := 0, call := 0 } locs6 [] (h2Body.drop 26) [oF])
            (mkTop m2 { alu := 47, mem := 9, branch := 11, mulDiv := 0, call := 0 } locs6 [] (h2Body.drop 32) [oF]) := by
          have u1 : StepsTo 1 (mkTop m1 { alu := 43, mem := 7, branch := 11, mulDiv := 0, call := 0 } locs6 [] (h2Body.drop 26) [oF])
              (mkTop m1 { alu := 44, mem := 7, branch := 11, mulDiv := 0, call := 0 } locs6 [.i32 0x001008#32] (h2Body.drop 27) [oF]) :=
            StepsTo.step1 (evs := []) rfl
          have u2 := step_ld64_top (mem := m1) (cost := { alu := 44, mem := 7, branch := 11, mulDiv := 0, call := 0 }) (locs := locs6) (vals := [.i32 0x001008#32]) (rest := h2Body.drop 29) (outer := [oF]) 0x001008#32 hLd1
          have u3 : StepsTo 1 (mkTop m1 { alu := 45, mem := 8, branch := 11, mulDiv := 0, call := 0 } locs6 [.i64 s1, .i32 0x001008#32] (h2Body.drop 29) [oF])
              (mkTop m1 { alu := 46, mem := 8, branch := 11, mulDiv := 0, call := 0 } locs6 [.i64 1#64, .i64 s1, .i32 0x001008#32] (h2Body.drop 30) [oF]) :=
            StepsTo.step1 (evs := []) rfl
          have u4 : StepsTo 1 (mkTop m1 { alu := 46, mem := 8, branch := 11, mulDiv := 0, call := 0 } locs6 [.i64 1#64, .i64 s1, .i32 0x001008#32] (h2Body.drop 30) [oF])
              (mkTop m1 { alu := 47, mem := 8, branch := 11, mulDiv := 0, call := 0 } locs6 [.i64 newCnt, .i32 0x001008#32] (h2Body.drop 31) [oF]) :=
            StepsTo.step1 (evs := []) rfl
          have u5 := step_st64_top (mem := m1) (mem' := m2) (cost := { alu := 47, mem := 8, branch := 11, mulDiv := 0, call := 0 }) (locs := locs6) (vals := []) (rest := h2Body.drop 32) (outer := [oF]) 0x001008#32 (v := newCnt) hS1
          exact (((u1.trans u2).trans u3).trans u4).trans u5
        have w2 := step_st64Const_top (cost := { alu := 47, mem := 9, branch := 11, mulDiv := 0, call := 0 }) (locs := locs6) (vals := []) (rest := h2Body.drop 35) (outer := [oF]) 0x001010#32 hS2
        have w3 := step_st64Local_top (cost := { alu := 49, mem := 10, branch := 11, mulDiv := 0, call := 0 }) (locs := locs6) (vals := []) (rest := h2Body.drop 38) (outer := [oF]) 0x001018#32 (l := 3) rfl hS3
        have w4 := step_st64Local_top (cost := { alu := 51, mem := 11, branch := 11, mulDiv := 0, call := 0 }) (locs := locs6) (vals := []) (rest := h2Body.drop 41) (outer := [oF]) 0x001020#32 (l := 6) rfl hS4
        have w5 := step_st64Const_top (cost := { alu := 53, mem := 12, branch := 11, mulDiv := 0, call := 0 }) (locs := locs6) (vals := []) (rest := h2Body.drop 44) (outer := [oF]) 0x001028#32 hS5
        have w6 := step_st64Const_top (cost := { alu := 55, mem := 13, branch := 11, mulDiv := 0, call := 0 }) (locs := locs6) (vals := []) (rest := h2Body.drop 47) (outer := [oF]) 0x001030#32 hS6
        have w7 := step_st64Const_top (cost := { alu := 57, mem := 14, branch := 11, mulDiv := 0, call := 0 }) (locs := locs6) (vals := []) (rest := h2Body.drop 50) (outer := [oF]) 0x001038#32 hS7
        have w8 := step_st64Const_top (cost := { alu := 59, mem := 15, branch := 11, mulDiv := 0, call := 0 }) (locs := locs6) (vals := []) (rest := h2Body.drop 53) (outer := [oF]) 0x001040#32 hS8
        have wOut := step_st64Local_top (cost := { alu := 61, mem := 16, branch := 11, mulDiv := 0, call := 0 }) (locs := locs6) (vals := []) (rest := h2Body.drop 56) (outer := [oF]) 0x104000#32 (l := 3) rfl hSOut
        have wRet := halt_ret_top (mem := fm) (cost := { alu := 63, mem := 17, branch := 11, mulDiv := 0, call := 0 }) (locs := locs6) (vals := []) (rest := []) (outer := [oF]) (rv := 0x00000008#32)
        have hHaltAll := (((((((((((((hPreH2.trans hG1).trans hG2).trans hG3).trans hL7).trans hUpd0).trans hUpd1).trans w2).trans w3).trans w4).trans w5).trans w6).trans w7).trans w8).trans wOut |>.halt wRet
        have hRun := exec_from_init hInit hHaltAll (by decide)
        -- Prove post-invariant & ensure
        have ⟨_, hBit0⟩ := hWInv.inI_ok rfl
        have hPopEq := hWInv.cnt_pop
        have hPop : popcount64 newMask = popcount64 s0 + 1 := popcount64_set_bit s0 s7.toNat hWInv.imsg_lt hBit0
        have hPopLe : popcount64 newMask ≤ 64 := popcount64_le_64 newMask
        have hCntLt : s1.toNat + 1 ≤ 64 := by omega
        have hCntVal : newCnt.toNat = s1.toNat + 1 := by
          simp only [newCnt, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide]
          exact Nat.mod_eq_of_lt (by omega)
        have hNewBit1 : bitOf newMask s7.toNat = true := by
          simp only [newMask, bitOf_or_shl s0 s7.toNat s7.toNat hWInv.imsg_lt hWInv.imsg_lt, ↓reduceIte]
        have hPostInv : WorkerInv newMask newCnt 1#64 a0 s7 0#64 0#64 0#64 0#64 :=
          ⟨by omega, by omega, by decide, hWInv.imsg_lt, Or.inr rfl, Or.inl rfl,
           fun _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨hA0ne, hNewBit1⟩⟩
        have hMaskEq : newMask.toNat = s0.toNat ||| 1 <<< s7.toNat % 18446744073709551616 := by
          simp [newMask, BitVec.toNat_or, BitVec.toNat_shiftLeft]
        have hCntLt64 : s1.toNat + 1 < 18446744073709551616 := by omega
        simp only [h2Expect, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        refine ⟨⟨fm, _, .ok (wordToCanonVal a0), [],
          by simpa [inputBytes, hInLen] using hRun, hsF.sz, ⟨by decide, by decide, by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide,
          hsF.read72, hOutF, rfl, hsF.decode9,
          decodeWasmScalarOutcome_ok 0x00000008#32 a0 _ (by decide) hOutF,
          by change decodeWasmEffects? _ (readBytes fm 0x206000 0) = _; simp [readBytes, decodeWasmEffects?]; rfl,
          inv_make _ _ _ _ _ _ _ _ _ hPostInv, ?_,
          by rw [hSecF, hSec9, hSec8, hSec7, hSec6, hSec5, hSec4, hSec3, hSec2, hSec1, hSec0]⟩⟩
        refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl, [("tx_id", .u64 a0.toNat)], rfl, ?_, ?_, rfl, ?_, ?_⟩
        · intro sf' hsf' hNotC
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf' hNotC
          rcases hsf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hNotC
        · unfold evalProp
          simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
        · change evalProp _ _ (mkEnv newMask newCnt 1#64 a0 s7 0#64 0#64 0#64 0#64) _
          unfold evalProp
          simp [hWInv.imsg_lt, hMaskEq, hCntVal, hCntLt64, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange, envBind, wordToCanonVal]
        · intro c hc; simp at hc
      · -- REJECT: s2 != 0
        have hHaltR := ((hPreH2.trans hG1).trans hG2).halt
          (halt_guard_ne_const_fail (mem := m0) (cost := { alu := 32, mem := 3, branch := 10, mulDiv := 0, call := 0 }) (locs := locs) (outer := [oF]) 0x001010#32 hLd2 hs2)
        have hRun := exec_from_init hInit hHaltR (by decide)
        have hs2ne : s2.toNat ≠ 0 := fun hz => hs2 (BitVec.eq_of_toNat_eq hz)
        have hB : (s2 == 0#64) = false := beq_false_of_ne hs2
        simp only [h2Expect, beq_self_eq_true, hB, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
          (by simpa [inputBytes, hInLen] using hRun) ⟨by decide, by decide, by decide, by decide, by decide⟩
          ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
            simp only [workerTrans, canonicalBehavior, List.getElem_cons_succ, List.getElem_cons_zero] at hpEnv hAcc
            simp [bindParams, wordToCanonVal] at hpEnv; subst pEnv
            unfold evalProp at hAcc
            simp [hs2ne, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
    · -- REJECT: s6 != a0
      have hHaltR := (hPreH2.trans hG1).halt
        (halt_guard_ne_local3_fail (mem := m0) (cost := { alu := 29, mem := 2, branch := 9, mulDiv := 0, call := 0 }) (locs := locs) (outer := [oF]) 0x001030#32 rfl hLd6 hs6)
      have hRun := exec_from_init hInit hHaltR (by decide)
      have hNeNat : a0.toNat ≠ s6.toNat := fun heq => hs6 (BitVec.eq_of_toNat_eq heq.symm)
      have hB : (s6 == a0) = false := beq_false_of_ne hs6
      simp only [h2Expect, beq_self_eq_true, hB, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
        (by simpa [inputBytes, hInLen] using hRun) ⟨by decide, by decide, by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
          simp only [workerTrans, canonicalBehavior, List.getElem_cons_succ, List.getElem_cons_zero] at hpEnv hAcc
          simp [bindParams, wordToCanonVal] at hpEnv; subst pEnv
          unfold evalProp at hAcc
          simp [hNeNat, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
  · -- REJECT: s5 != 1
    have hHaltR := hPreH2.halt
      (halt_guard_ne_const_fail (mem := m0) (cost := { alu := 26, mem := 1, branch := 8, mulDiv := 0, call := 0 }) (locs := locs) (outer := [oF]) 0x001028#32 hLd5 hs5)
    have hRun := exec_from_init hInit hHaltR (by decide)
    have hs5ne : s5.toNat ≠ 1 := fun h1 => hs5 (BitVec.eq_of_toNat_eq (by simpa using h1))
    have hB : (s5 == 1#64) = false := beq_false_of_ne hs5
    simp only [h2Expect, hB, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
      (by simpa [inputBytes, hInLen] using hRun) ⟨by decide, by decide, by decide, by decide, by decide⟩
      ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
        simp only [workerTrans, canonicalBehavior, List.getElem_cons_succ, List.getElem_cons_zero] at hpEnv hAcc
        simp [bindParams, wordToCanonVal] at hpEnv; subst pEnv
        unfold evalProp at hAcc
        simp [hs5ne, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)

private theorem exec_h3 (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 : Word64)
    (entropyBytes : List UInt8) (initMem : WasmMem)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (hEnt : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len)
    (hInv : (toTransitionContract canonicalBehavior).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8))
    (hA0ne : a0 ≠ 0#64) :
    let exp := h3Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0
    WasmStepResult s0 s1 s2 s3 s4 s5 s6 s7 s8 3 (by decide) [a0] entropyBytes initMem
      exp.1 exp.2.1 exp.2.2.1 exp.2.2.2 := by
  have hWInv := inv_extract s0 s1 s2 s3 s4 s5 s6 s7 s8 hInv
  have hInLen : (encodeWordsLE [a0]).length = 8 := by rw [encodeWordsLE_length]; rfl
  let stateBytes := encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]
  let inputBytes := encodeWordsLE [a0]
  let m0 := preparePrivateMem standardPrivateLayout initMem stateBytes inputBytes entropyBytes
  have hs0 := prepared_state_slots initMem s0 s1 s2 s3 s4 s5 s6 s7 s8 inputBytes entropyBytes hSz (by rw [hInLen]; decide)
  have hIn0 := prepared_input_1 initMem stateBytes entropyBytes a0 hSz
  have hStLen72 : stateBytes.length ≤ standardPrivateLayout.stateRegion.len := by
    have : stateBytes.length = 72 := by rw [encodeWordsLE_length]; rfl
    rw [this]; decide
  have hSec0 := preparePrivateMem_preserves_secret standardPrivateLayout_valid initMem stateBytes inputBytes entropyBytes
    hStLen72 (by rw [hInLen]; decide) hEnt
  rcases exec_to_postDispatch_h3 m0 a0 hIn0 with ⟨st0, hInit, hPre⟩
  let locs : Array Val := #[.i32 4#32, .i32 8#32, .i64 3#64, .i64 a0, .i64 0#64, .i64 0#64, .i64 0#64]
  have hA0 := step_skip_a0_eqz (m := m0) (cost := { alu := 19, mem := 1, branch := 5, mulDiv := 0, call := 0 }) (locs := locs) (a0 := a0) rfl hA0ne
  let oF : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := postDispatchTail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail }
  have hSkip012 : StepsTo 14
      (mkFunc m0 { alu := 21, mem := 1, branch := 6, mulDiv := 0, call := 0 } locs [] postDispatchTail.tail.tail.tail)
      (mkFunc m0 { alu := 29, mem := 1, branch := 9, mulDiv := 0, call := 0 } locs [] postDispatchTail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail) := by
    intro fuel hle; match fuel with
    | f + 14 => exact runWasmObsAux_obs_independent workerWasmMod f _ _ []
  have hEnter3 : StepsTo 4
      (mkFunc m0 { alu := 29, mem := 1, branch := 9, mulDiv := 0, call := 0 } locs [] postDispatchTail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail)
      (mkTop m0 { alu := 32, mem := 1, branch := 10, mulDiv := 0, call := 0 } locs [] h3Body [oF]) := by
    intro fuel hle; match fuel with
    | f + 4 => exact runWasmObsAux_obs_independent workerWasmMod f _ _ []
  have hPreH3 := ((hPre.trans hA0).trans hSkip012).trans hEnter3
  have hLd2 : m0.loadBytesNat 0x001010 8 = .ok s2.toNat := loadBytesNat_of_readBytes_u64 m0 0x001010 s2 (by rw [hs0.sz]; decide) hs0.r2
  have hLd3 : m0.loadBytesNat 0x001018 8 = .ok s3.toNat := loadBytesNat_of_readBytes_u64 m0 0x001018 s3 (by rw [hs0.sz]; decide) hs0.r3
  have hLd0 : m0.loadBytesNat 0x001000 8 = .ok s0.toNat := loadBytesNat_of_readBytes_u64 m0 0x001000 s0 (by rw [hs0.sz]; decide) hs0.r0
  have hLd4 : m0.loadBytesNat 0x001020 8 = .ok s4.toNat := loadBytesNat_of_readBytes_u64 m0 0x001020 s4 (by rw [hs0.sz]; decide) hs0.r4
  by_cases hs2 : s2 = 1#64
  · subst s2
    have hG1 := step_guard_ne_const_pass (mem := m0) (cost := { alu := 32, mem := 1, branch := 10, mulDiv := 0, call := 0 }) (locs := locs) (rest := h3Body.drop 5) (outer := [oF]) 0x001010#32 hLd2
    by_cases hs3 : s3 = a0
    · subst s3
      have hG2 := step_guard_ne_local3_pass (mem := m0) (cost := { alu := 35, mem := 2, branch := 11, mulDiv := 0, call := 0 }) (locs := locs) (rest := h3Body.drop 10) (outer := [oF]) 0x001018#32 rfl hLd3
      -- From WorkerInv, bitOf s0 s4.toNat = true!
      have ⟨_, hBitTrue⟩ := hWInv.inP_ok rfl
      have hBit1 : ((BitVec.ushiftRight s0 s4.toNat) &&& 1#64) = 1#64 := by
        have := bit_and_1_cases s0 s4.toNat hWInv.pmsg_lt; rw [hBitTrue] at this; exact this
      have hShrMod : s4.toNat % 64 = s4.toNat := Nat.mod_eq_of_lt hWInv.pmsg_lt
      have hG3 : StepsTo 10
          (mkTop m0 { alu := 38, mem := 3, branch := 12, mulDiv := 0, call := 0 } locs []
            (ld64 0x001000#32 ++ ld64 0x001020#32 ++ [.i64_shr_u, .i64_const 1#64, .i64_and, .i64_eqz, .if_ .empty retNeg1 none] ++
              (st64Const 0x001010#32 0#64 ++ st64Const 0x001018#32 0#64 ++ st64Const 0x001020#32 0#64 ++
               st64Local 0x104000#32 3 ++
               st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++ st64Const 0x206010#32 0#64 ++ st64Const 0x206018#32 0#64 ++
               [.i32_const 0x20000008#32, .return_])) [oF])
          (mkTop m0 { alu := 44, mem := 5, branch := 13, mulDiv := 0, call := 0 } locs []
            (st64Const 0x001010#32 0#64 ++ st64Const 0x001018#32 0#64 ++ st64Const 0x001020#32 0#64 ++
             st64Local 0x104000#32 3 ++
             st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++ st64Const 0x206010#32 0#64 ++ st64Const 0x206018#32 0#64 ++
             [.i32_const 0x20000008#32, .return_]) [oF]) := by
        let tail3 : List Instr :=
          st64Const 0x001010#32 0#64 ++ st64Const 0x001018#32 0#64 ++ st64Const 0x001020#32 0#64 ++
          st64Local 0x104000#32 3 ++
          st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++ st64Const 0x206010#32 0#64 ++ st64Const 0x206018#32 0#64 ++
          [.i32_const 0x20000008#32, .return_]
        have b1 := step_ld64_top (cost := { alu := 38, mem := 3, branch := 12, mulDiv := 0, call := 0 }) (locs := locs) (vals := [])
          (rest := ld64 0x001020#32 ++ [.i64_shr_u, .i64_const 1#64, .i64_and, .i64_eqz, .if_ .empty retNeg1 none] ++ tail3)
          (outer := [oF]) 0x001000#32 hLd0
        have b2 := step_ld64_top (cost := { alu := 39, mem := 4, branch := 12, mulDiv := 0, call := 0 }) (locs := locs) (vals := [.i64 s0])
          (rest := [.i64_shr_u, .i64_const 1#64, .i64_and, .i64_eqz, .if_ .empty retNeg1 none] ++ tail3)
          (outer := [oF]) 0x001020#32 hLd4
        have b3 : StepsTo 1 (mkTop m0 { alu := 40, mem := 5, branch := 12, mulDiv := 0, call := 0 } locs [.i64 s4, .i64 s0]
              (.i64_shr_u :: ([.i64_const 1#64, .i64_and, .i64_eqz, .if_ .empty retNeg1 none] ++ tail3)) [oF])
            (mkTop m0 { alu := 41, mem := 5, branch := 12, mulDiv := 0, call := 0 } locs [.i64 (BitVec.ushiftRight s0 s4.toNat)]
              ([.i64_const 1#64, .i64_and, .i64_eqz, .if_ .empty retNeg1 none] ++ tail3) [oF]) := by
          apply StepsTo.step1 (evs := []); unfold stepWasmObs mkTop mkS; dsimp only; rw [hShrMod]; rfl
        have b4 : StepsTo 1 (mkTop m0 { alu := 41, mem := 5, branch := 12, mulDiv := 0, call := 0 } locs [.i64 (BitVec.ushiftRight s0 s4.toNat)]
              (.i64_const 1#64 :: ([.i64_and, .i64_eqz, .if_ .empty retNeg1 none] ++ tail3)) [oF])
            (mkTop m0 { alu := 42, mem := 5, branch := 12, mulDiv := 0, call := 0 } locs [.i64 1#64, .i64 (BitVec.ushiftRight s0 s4.toNat)]
              ([.i64_and, .i64_eqz, .if_ .empty retNeg1 none] ++ tail3) [oF]) :=
          StepsTo.step1 (evs := []) rfl
        have b5 : StepsTo 1 (mkTop m0 { alu := 42, mem := 5, branch := 12, mulDiv := 0, call := 0 } locs [.i64 1#64, .i64 (BitVec.ushiftRight s0 s4.toNat)]
              (.i64_and :: ([.i64_eqz, .if_ .empty retNeg1 none] ++ tail3)) [oF])
            (mkTop m0 { alu := 43, mem := 5, branch := 12, mulDiv := 0, call := 0 } locs [.i64 1#64]
              ([.i64_eqz, .if_ .empty retNeg1 none] ++ tail3) [oF]) := by
          apply StepsTo.step1 (evs := []); unfold stepWasmObs mkTop mkS; dsimp only; rw [hBit1]; rfl
        have b6 : StepsTo 1 (mkTop m0 { alu := 43, mem := 5, branch := 12, mulDiv := 0, call := 0 } locs [.i64 1#64]
              (.i64_eqz :: (.if_ .empty retNeg1 none :: tail3)) [oF])
            (mkTop m0 { alu := 44, mem := 5, branch := 12, mulDiv := 0, call := 0 } locs [.i32 0#32]
              (.if_ .empty retNeg1 none :: tail3) [oF]) :=
          StepsTo.step1 (evs := []) rfl
        have b7 := step_if_skip_top (mem := m0) (cost := { alu := 44, mem := 5, branch := 12, mulDiv := 0, call := 0 }) (locs := locs) (vals := []) (tb := retNeg1) (rest := tail3) (outer := [oF])
        exact (((((b1.trans b2).trans b3).trans b4).trans b5).trans b6).trans b7
      rcases hs0.set_slot 2 0#64 (by decide) with ⟨m1, hS1, _, hSec1, hs1⟩
      rcases hs1.set_slot 3 0#64 (by decide) with ⟨m2, hS2, _, hSec2, hs2'⟩
      rcases hs2'.set_slot 4 0#64 (by decide) with ⟨m3, hS3, _, hSec3, hs3'⟩
      simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 3 by decide,
        show (2 : Nat) ≠ 4 by decide, show (2 : Nat) ≠ 5 by decide, show (2 : Nat) ≠ 6 by decide,
        show (2 : Nat) ≠ 7 by decide, show (2 : Nat) ≠ 8 by decide,
        show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
        show (3 : Nat) ≠ 4 by decide, show (3 : Nat) ≠ 5 by decide, show (3 : Nat) ≠ 6 by decide,
        show (3 : Nat) ≠ 7 by decide, show (3 : Nat) ≠ 8 by decide,
        show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide,
        show (4 : Nat) ≠ 3 by decide, show (4 : Nat) ≠ 5 by decide, show (4 : Nat) ≠ 6 by decide,
        show (4 : Nat) ≠ 7 by decide, show (4 : Nat) ≠ 8 by decide, ↓reduceIte] at hs1 hs2' hs3'
      let outTail3 : List Instr :=
        st64Local 0x104000#32 3 ++
        st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++ st64Const 0x206010#32 0#64 ++ st64Const 0x206018#32 0#64 ++
        [.i32_const 0x20000008#32, .return_]
      have w1 := step_st64Const_top (cost := { alu := 44, mem := 5, branch := 13, mulDiv := 0, call := 0 }) (locs := locs) (vals := [])
        (rest := st64Const 0x001018#32 0#64 ++ st64Const 0x001020#32 0#64 ++ outTail3) (outer := [oF]) 0x001010#32 hS1
      have w2 := step_st64Const_top (cost := { alu := 46, mem := 6, branch := 13, mulDiv := 0, call := 0 }) (locs := locs) (vals := [])
        (rest := st64Const 0x001020#32 0#64 ++ outTail3) (outer := [oF]) 0x001018#32 hS2
      have w3 := step_st64Const_top (cost := { alu := 48, mem := 7, branch := 13, mulDiv := 0, call := 0 }) (locs := locs) (vals := [])
        (rest := outTail3) (outer := [oF]) 0x001020#32 hS3
      rcases exec_out_eff1 (cost := { alu := 50, mem := 8, branch := 13, mulDiv := 0, call := 0 }) (locs := locs) (outer := [oF]) hs3' rfl with
        ⟨fm, hHaltEff, hsF, hOutF, hEffF, hSecF⟩
      have hHaltAll := ((((((hPreH3.trans hG1).trans hG2).trans hG3).trans w1).trans w2).trans w3).halt hHaltEff
      have hRun := exec_from_init hInit hHaltAll (by decide)
      have hPostInv : WorkerInv s0 s1 0#64 0#64 0#64 s5 s6 s7 s8 :=
        ⟨hWInv.cnt_le, hWInv.cnt_pop, hWInv.imsg_lt, by decide, Or.inl rfl, hWInv.hasI_bin,
         hWInv.noI_tag0, hWInv.inI_ok, fun _ => rfl, fun h => absurd h (by decide)⟩
      have hMod1 : s0.toNat >>> s4.toNat % 2 = 1 := by rw [nat_shr_mod2_eq]; exact congrArg BitVec.toNat hBit1
      simp only [h3Expect, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      refine ⟨⟨fm, _, .ok (wordToCanonVal a0), [("rmq_ack", [.u64 a0.toNat])],
        by simpa [inputBytes, hInLen] using hRun, hsF.sz, ⟨by decide, by decide, by decide, by decide, by decide⟩,
        ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide,
        hsF.read72, hOutF, hEffF, hsF.decode9,
        decodeWasmScalarOutcome_ok 0x20000008#32 a0 _ (by decide) hOutF,
        by change decodeWasmEffects? _ (readBytes fm 0x206000 32) = _; rw [hEffF]; exact decodeWasmEffects_1 _ _ _ a0 rfl,
        inv_make _ _ _ _ _ _ _ _ _ hPostInv, ?_,
        by rw [hSecF, hSec3, hSec2, hSec1, hSec0]⟩⟩
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl, [("tag", .u64 a0.toNat)], rfl, ?_, ?_, rfl, ?_, ?_⟩
      · intro sf' hsf' hNotC
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf' hNotC
        rcases hsf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> simp at hNotC
      · unfold evalProp
        simp [hWInv.pmsg_lt, hMod1, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
      · change evalProp _ _ (mkEnv s0 s1 0#64 0#64 0#64 s5 s6 s7 s8) _
        unfold evalProp
        simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange, envBind, wordToCanonVal]
      · intro c hc; simp at hc
    · -- REJECT: s3 != a0
      have hHaltR := (hPreH3.trans hG1).halt
        (halt_guard_ne_local3_fail (mem := m0) (cost := { alu := 35, mem := 2, branch := 11, mulDiv := 0, call := 0 }) (locs := locs) (outer := [oF]) 0x001018#32 rfl hLd3 hs3)
      have hRun := exec_from_init hInit hHaltR (by decide)
      have hNeNat : a0.toNat ≠ s3.toNat := fun heq => hs3 (BitVec.eq_of_toNat_eq heq.symm)
      have hB : (s3 == a0) = false := beq_false_of_ne hs3
      simp only [h3Expect, beq_self_eq_true, hB, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
        (by simpa [inputBytes, hInLen] using hRun) ⟨by decide, by decide, by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
          simp only [workerTrans, canonicalBehavior, List.getElem_cons_succ, List.getElem_cons_zero] at hpEnv hAcc
          simp [bindParams, wordToCanonVal] at hpEnv; subst pEnv
          unfold evalProp at hAcc
          simp [hWInv.pmsg_lt, hNeNat, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
  · -- REJECT: s2 != 1
    have hHaltR := hPreH3.halt
      (halt_guard_ne_const_fail (mem := m0) (cost := { alu := 32, mem := 1, branch := 10, mulDiv := 0, call := 0 }) (locs := locs) (outer := [oF]) 0x001010#32 hLd2 hs2)
    have hRun := exec_from_init hInit hHaltR (by decide)
    have hs2ne : s2.toNat ≠ 1 := fun h1 => hs2 (BitVec.eq_of_toNat_eq (by simpa using h1))
    have hB : (s2 == 1#64) = false := beq_false_of_ne hs2
    simp only [h3Expect, hB, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
      (by simpa [inputBytes, hInLen] using hRun) ⟨by decide, by decide, by decide, by decide, by decide⟩
      ⟨by decide, by decide, by decide, by decide⟩ (fun pEnv hpEnv hAcc => by
        simp only [workerTrans, canonicalBehavior, List.getElem_cons_succ, List.getElem_cons_zero] at hpEnv hAcc
        simp [bindParams, wordToCanonVal] at hpEnv; subst pEnv
        unfold evalProp at hAcc
        simp [hWInv.pmsg_lt, hs2ne, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)

private theorem exec_h45_body {m0 : WasmMem} {s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 : Word64}
    {cost : WasmCostVec} {locs : Array Val} {outer : List LabelFrame}
    (hs0 : StateSlots m0 s0 s1 s2 s3 s4 s5 s6 s7 s8)
    (hLoc3 : locs[3]? = some (.i64 a0)) :
    if s5 == 1#64 && s6 == a0 then
      ∃ fm,
        HaltsWith 53 (mkTop m0 cost locs [] h45Body outer)
          0x40000008#32 fm (cost.add { alu := 33, mem := 15, branch := 3 }) ∧
        StateSlots fm s0 s1 s2 s3 s4 0#64 0#64 0#64 0#64 ∧
        readBytes fm 0x104000 8 = encodeU64LE a0 ∧
        readBytes fm 0x206000 64 =
          encodeU64LE 0#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64 ++
          encodeU64LE 1#64 ++ encodeU64LE a0 ++ encodeU64LE 0#64 ++ encodeU64LE 0#64 ∧
        readBytes fm standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
          readBytes m0 standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len
    else
      ∃ k c, k ≤ 13 ∧ c.le (cost.add { alu := 7, mem := 2, branch := 3 }) ∧
        HaltsWith k (mkTop m0 cost locs [] h45Body outer) 0xFFFFFFFF#32 m0 c := by
  have hLd5 : m0.loadBytesNat 0x001028 8 = .ok s5.toNat := loadBytesNat_of_readBytes_u64 m0 0x001028 s5 (by rw [hs0.sz]; decide) hs0.r5
  have hLd6 : m0.loadBytesNat 0x001030 8 = .ok s6.toNat := loadBytesNat_of_readBytes_u64 m0 0x001030 s6 (by rw [hs0.sz]; decide) hs0.r6
  by_cases hs5 : s5 = 1#64
  · subst hs5
    let restAfterG1 : List Instr :=
      ld64 0x001030#32 ++ [.local_get 3, .i64_ne, .if_ .empty retNeg1 none] ++
      st64Const 0x001028#32 0#64 ++ st64Const 0x001030#32 0#64 ++
      st64Const 0x001038#32 0#64 ++ st64Const 0x001040#32 0#64 ++
      st64Local 0x104000#32 3 ++
      st64Const 0x206000#32 0#64 ++ st64Local 0x206008#32 3 ++ st64Const 0x206010#32 0#64 ++ st64Const 0x206018#32 0#64 ++
      st64Const 0x206020#32 1#64 ++ st64Local 0x206028#32 3 ++ st64Const 0x206030#32 0#64 ++ st64Const 0x206038#32 0#64 ++
      [.i32_const 0x40000008#32, .return_]
    have hG1 := step_guard_ne_const_pass (mem := m0) (cost := cost) (locs := locs) (rest := restAfterG1) (outer := outer) 0x001028#32 hLd5
    by_cases hs6 : s6 = a0
    · subst hs6
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      rcases hs0.set_slot 5 0#64 (by decide) with ⟨m1, hS1, _, hSec1, hs1⟩
      rcases hs1.set_slot 6 0#64 (by decide) with ⟨m2, hS2, _, hSec2, hs2'⟩
      rcases hs2'.set_slot 7 0#64 (by decide) with ⟨m3, hS3, _, hSec3, hs3⟩
      rcases hs3.set_slot 8 0#64 (by decide) with ⟨m4, hS4, _, hSec4, hs4⟩
      simp only [show (5 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 1 by decide, show (5 : Nat) ≠ 2 by decide,
        show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide, show (5 : Nat) ≠ 6 by decide,
        show (5 : Nat) ≠ 7 by decide, show (5 : Nat) ≠ 8 by decide,
        show (6 : Nat) ≠ 0 by decide, show (6 : Nat) ≠ 1 by decide, show (6 : Nat) ≠ 2 by decide,
        show (6 : Nat) ≠ 3 by decide, show (6 : Nat) ≠ 4 by decide, show (6 : Nat) ≠ 5 by decide,
        show (6 : Nat) ≠ 7 by decide, show (6 : Nat) ≠ 8 by decide,
        show (7 : Nat) ≠ 0 by decide, show (7 : Nat) ≠ 1 by decide, show (7 : Nat) ≠ 2 by decide,
        show (7 : Nat) ≠ 3 by decide, show (7 : Nat) ≠ 4 by decide, show (7 : Nat) ≠ 5 by decide,
        show (7 : Nat) ≠ 6 by decide, show (7 : Nat) ≠ 8 by decide,
        show (8 : Nat) ≠ 0 by decide, show (8 : Nat) ≠ 1 by decide, show (8 : Nat) ≠ 2 by decide,
        show (8 : Nat) ≠ 3 by decide, show (8 : Nat) ≠ 4 by decide, show (8 : Nat) ≠ 5 by decide,
        show (8 : Nat) ≠ 6 by decide, show (8 : Nat) ≠ 7 by decide, ↓reduceIte] at hs1 hs2' hs3 hs4
      rcases exec_out_eff2 (cost := (((((cost.add { alu := 3, mem := 1, branch := 1 }).add { alu := 3, mem := 1, branch := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }) (locs := locs) (outer := outer) hs4 hLoc3 with
        ⟨fm, hHaltEff, hsF, hOutF, hEffF, hSecF⟩
      have hc : (((((((cost.add { alu := 3, mem := 1, branch := 1 }).add { alu := 3, mem := 1, branch := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 2, mem := 1 }).add { alu := 19, mem := 9, branch := 1 }) =
          cost.add { alu := 33, mem := 15, branch := 3 } := by
        cases cost; simp [WasmCostVec.add, Nat.add_assoc]
      refine ⟨fm, ?_, hsF, hOutF, hEffF, by rw [hSecF, hSec4, hSec3, hSec2, hSec1]⟩
      rw [← hc]
      exact (((((hG1.trans (step_guard_ne_local3_pass 0x001030#32 hLoc3 hLd6)).trans
        (step_st64Const_top 0x001028#32 hS1)).trans
        (step_st64Const_top 0x001030#32 hS2)).trans
        (step_st64Const_top 0x001038#32 hS3)).trans
        (step_st64Const_top 0x001040#32 hS4)).halt hHaltEff
    · have hB : (s6 == a0) = false := beq_false_of_ne hs6
      simp only [beq_self_eq_true, hB, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨13, (cost.add { alu := 3, mem := 1, branch := 1 }).add { alu := 4, mem := 1, branch := 2 }, by decide, ?_,
        hG1.halt (halt_guard_ne_local3_fail (mem := m0) (cost := cost.add { alu := 3, mem := 1, branch := 1 }) (locs := locs) (outer := outer) 0x001030#32 hLoc3 hLd6 hs6)⟩
      cases cost; simp [WasmCostVec.add, WasmCostVec.le]
  · have hB : (s5 == 1#64) = false := beq_false_of_ne hs5
    simp only [hB, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine ⟨7, cost.add { alu := 4, mem := 1, branch := 2 }, by decide, ?_,
      halt_guard_ne_const_fail (mem := m0) (cost := cost) (locs := locs) (outer := outer) 0x001028#32 hLd5 hs5⟩
    cases cost; simp [WasmCostVec.add, WasmCostVec.le]

private theorem exec_h4 (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 : Word64)
    (entropyBytes : List UInt8) (initMem : WasmMem)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (hEnt : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len)
    (hInv : (toTransitionContract canonicalBehavior).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8))
    (hA0ne : a0 ≠ 0#64) :
    let exp := h45Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0
    WasmStepResult s0 s1 s2 s3 s4 s5 s6 s7 s8 4 (by decide) [a0] entropyBytes initMem
      exp.1 exp.2.1 exp.2.2.1 exp.2.2.2 := by
  have hWInv := inv_extract s0 s1 s2 s3 s4 s5 s6 s7 s8 hInv
  have hInLen : (encodeWordsLE [a0]).length = 8 := by rw [encodeWordsLE_length]; rfl
  let stateBytes := encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]
  let inputBytes := encodeWordsLE [a0]
  let m0 := preparePrivateMem standardPrivateLayout initMem stateBytes inputBytes entropyBytes
  have hs0 := prepared_state_slots initMem s0 s1 s2 s3 s4 s5 s6 s7 s8 inputBytes entropyBytes hSz (by rw [hInLen]; decide)
  have hIn0 := prepared_input_1 initMem stateBytes entropyBytes a0 hSz
  have hStLen72 : stateBytes.length ≤ standardPrivateLayout.stateRegion.len := by
    have : stateBytes.length = 72 := by rw [encodeWordsLE_length]; rfl
    rw [this]; decide
  have hSec0 := preparePrivateMem_preserves_secret standardPrivateLayout_valid initMem stateBytes inputBytes entropyBytes
    hStLen72 (by rw [hInLen]; decide) hEnt
  rcases exec_to_postDispatch_h4 m0 a0 hIn0 with ⟨st0, hInit, hPre⟩
  let locs : Array Val := #[.i32 5#32, .i32 8#32, .i64 4#64, .i64 a0, .i64 0#64, .i64 0#64, .i64 0#64]
  have hA0 := step_skip_a0_eqz (m := m0) (cost := { alu := 22, mem := 1, branch := 6, mulDiv := 0, call := 0 }) (locs := locs) (a0 := a0) rfl hA0ne
  let oF : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := [.i32_const 0xFFFFFFFF#32] }
  have hSkip0123 : StepsTo 19
      (mkFunc m0 { alu := 24, mem := 1, branch := 7, mulDiv := 0, call := 0 } locs [] postDispatchTail.tail.tail.tail)
      (mkFunc m0 { alu := 35, mem := 1, branch := 11, mulDiv := 0, call := 0 } locs [] postDispatchTail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail) := by
    intro fuel hle; match fuel with
    | f + 19 => exact runWasmObsAux_obs_independent workerWasmMod f _ _ []
  have hEnter45 : StepsTo 8
      (mkFunc m0 { alu := 35, mem := 1, branch := 11, mulDiv := 0, call := 0 } locs [] postDispatchTail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail)
      (mkTop m0 { alu := 42, mem := 1, branch := 12, mulDiv := 0, call := 0 } locs [] h45Body [oF]) := by
    intro fuel hle; match fuel with
    | f + 8 => exact runWasmObsAux_obs_independent workerWasmMod f _ _ []
  have hPreH4 := ((hPre.trans hA0).trans hSkip0123).trans hEnter45
  have hBody := exec_h45_body (cost := { alu := 42, mem := 1, branch := 12, mulDiv := 0, call := 0 }) (locs := locs) (outer := [oF]) hs0 rfl
  by_cases hCond : s5 = 1#64 ∧ s6 = a0
  · rcases hCond with ⟨hs5, hs6⟩
    subst s5; subst s6
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, h45Expect] at hBody ⊢
    rcases hBody with ⟨fm, hHalt, hsF, hOutF, hEffF, hSecF⟩
    have hRun := exec_from_init hInit (hPreH4.halt hHalt) (by decide)
    have hPostInv : WorkerInv s0 s1 s2 s3 s4 0#64 0#64 0#64 0#64 :=
      ⟨hWInv.cnt_le, hWInv.cnt_pop, by decide, hWInv.pmsg_lt, hWInv.hasP_bin, Or.inl rfl,
       fun _ => rfl, fun h => absurd h (by decide), hWInv.noP_tag0, hWInv.inP_ok⟩
    refine ⟨⟨fm, _, .ok (wordToCanonVal a0), [("pg_rollback", [.u64 a0.toNat]), ("rmq_nack_requeue", [.u64 a0.toNat])],
      by simpa [inputBytes, hInLen] using hRun, hsF.sz, ⟨by decide, by decide, by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide,
      hsF.read72, hOutF, hEffF, hsF.decode9,
      decodeWasmScalarOutcome_ok 0x40000008#32 a0 _ (by decide) hOutF,
      by change decodeWasmEffects? _ (readBytes fm 0x206000 64) = _; rw [hEffF]; exact decodeWasmEffects_2 _ _ _ _ _ a0 rfl rfl,
      inv_make _ _ _ _ _ _ _ _ _ hPostInv, ?_, by rw [hSecF, hSec0]⟩⟩
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), rfl, [("tx_id", .u64 a0.toNat)], rfl, ?_, ?_, rfl, ?_, ?_⟩
    · intro sf' hsf' hNotC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf' hNotC
      rcases hsf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> simp at hNotC
    · unfold evalProp
      simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
    · change evalProp _ _ (mkEnv s0 s1 s2 s3 s4 0#64 0#64 0#64 0#64) _
      unfold evalProp
      simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange, envBind, wordToCanonVal]
    · intro c hc; simp at hc
  · have hBF : (s5 == 1#64 && s6 == a0) = false := by
      cases h1 : (s5 == 1#64) <;> cases h2 : (s6 == a0) <;> simp_all
    simp only [hBF, Bool.false_eq_true, ↓reduceIte, h45Expect] at hBody ⊢
    rcases hBody with ⟨k, c, hk, hcLe, hHalt⟩
    have hRun := exec_from_init hInit (hPreH4.halt hHalt) (by omega)
    have hCostOk : c.le candidateContract.costBound := WasmCostVec.le_trans hcLe ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hBoundOk : wasmCostWithinBound c candidateCostBound 9 := by
      have hB9 : candidateCostBound.eval 9 = { alu := 96, mem := 28, branch := 20, mulDiv := 0 } := by decide
      cases c with | mk alu mem branch mulDiv call =>
      rcases hcLe with ⟨c1, c2, c3, c4, c5⟩
      unfold wasmCostWithinBound
      rw [hB9]
      show alu ≤ 96 ∧ mem ≤ 28 ∧ branch + call ≤ 20 ∧ mulDiv ≤ 0
      simp only [WasmCostVec.add] at c1 c2 c3 c4 c5
      exact ⟨by omega, by omega, by omega, by omega⟩
    exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
      (by simpa [inputBytes, hInLen] using hRun) hCostOk hBoundOk (fun pEnv hpEnv hAcc => by
        simp only [workerTrans, canonicalBehavior, List.getElem_cons_succ, List.getElem_cons_zero] at hpEnv hAcc
        simp [bindParams, wordToCanonVal] at hpEnv; subst pEnv
        unfold evalProp at hAcc
        simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc
        exact hCond ⟨BitVec.eq_of_toNat_eq (by simpa using hAcc.1), BitVec.eq_of_toNat_eq hAcc.2.symm⟩)

private theorem exec_h5 (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 : Word64)
    (entropyBytes : List UInt8) (initMem : WasmMem)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (hEnt : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len)
    (hInv : (toTransitionContract canonicalBehavior).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8))
    (hA0ne : a0 ≠ 0#64) :
    let exp := h45Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0
    WasmStepResult s0 s1 s2 s3 s4 s5 s6 s7 s8 5 (by decide) [a0] entropyBytes initMem
      exp.1 exp.2.1 exp.2.2.1 exp.2.2.2 := by
  have hWInv := inv_extract s0 s1 s2 s3 s4 s5 s6 s7 s8 hInv
  have hInLen : (encodeWordsLE [a0]).length = 8 := by rw [encodeWordsLE_length]; rfl
  let stateBytes := encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]
  let inputBytes := encodeWordsLE [a0]
  let m0 := preparePrivateMem standardPrivateLayout initMem stateBytes inputBytes entropyBytes
  have hs0 := prepared_state_slots initMem s0 s1 s2 s3 s4 s5 s6 s7 s8 inputBytes entropyBytes hSz (by rw [hInLen]; decide)
  have hIn0 := prepared_input_1 initMem stateBytes entropyBytes a0 hSz
  have hStLen72 : stateBytes.length ≤ standardPrivateLayout.stateRegion.len := by
    have : stateBytes.length = 72 := by rw [encodeWordsLE_length]; rfl
    rw [this]; decide
  have hSec0 := preparePrivateMem_preserves_secret standardPrivateLayout_valid initMem stateBytes inputBytes entropyBytes
    hStLen72 (by rw [hInLen]; decide) hEnt
  rcases exec_to_postDispatch_h5 m0 a0 hIn0 with ⟨st0, hInit, hPre⟩
  let locs : Array Val := #[.i32 6#32, .i32 8#32, .i64 5#64, .i64 a0, .i64 0#64, .i64 0#64, .i64 0#64]
  have hA0 := step_skip_a0_eqz (m := m0) (cost := { alu := 25, mem := 1, branch := 7, mulDiv := 0, call := 0 }) (locs := locs) (a0 := a0) rfl hA0ne
  let oF : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := [.i32_const 0xFFFFFFFF#32] }
  have hSkip0123 : StepsTo 19
      (mkFunc m0 { alu := 27, mem := 1, branch := 8, mulDiv := 0, call := 0 } locs [] postDispatchTail.tail.tail.tail)
      (mkFunc m0 { alu := 38, mem := 1, branch := 12, mulDiv := 0, call := 0 } locs [] postDispatchTail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail) := by
    intro fuel hle; match fuel with
    | f + 19 => exact runWasmObsAux_obs_independent workerWasmMod f _ _ []
  have hEnter45 : StepsTo 8
      (mkFunc m0 { alu := 38, mem := 1, branch := 12, mulDiv := 0, call := 0 } locs [] postDispatchTail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail)
      (mkTop m0 { alu := 45, mem := 1, branch := 13, mulDiv := 0, call := 0 } locs [] h45Body [oF]) := by
    intro fuel hle; match fuel with
    | f + 8 => exact runWasmObsAux_obs_independent workerWasmMod f _ _ []
  have hPreH5 := ((hPre.trans hA0).trans hSkip0123).trans hEnter45
  have hBody := exec_h45_body (cost := { alu := 45, mem := 1, branch := 13, mulDiv := 0, call := 0 }) (locs := locs) (outer := [oF]) hs0 rfl
  by_cases hCond : s5 = 1#64 ∧ s6 = a0
  · rcases hCond with ⟨hs5, hs6⟩
    subst s5; subst s6
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, h45Expect] at hBody ⊢
    rcases hBody with ⟨fm, hHalt, hsF, hOutF, hEffF, hSecF⟩
    have hRun := exec_from_init hInit (hPreH5.halt hHalt) (by decide)
    have hPostInv : WorkerInv s0 s1 s2 s3 s4 0#64 0#64 0#64 0#64 :=
      ⟨hWInv.cnt_le, hWInv.cnt_pop, by decide, hWInv.pmsg_lt, hWInv.hasP_bin, Or.inl rfl,
       fun _ => rfl, fun h => absurd h (by decide), hWInv.noP_tag0, hWInv.inP_ok⟩
    refine ⟨⟨fm, _, .ok (wordToCanonVal a0), [("pg_rollback", [.u64 a0.toNat]), ("rmq_nack_requeue", [.u64 a0.toNat])],
      by simpa [inputBytes, hInLen] using hRun, hsF.sz, ⟨by decide, by decide, by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide,
      hsF.read72, hOutF, hEffF, hsF.decode9,
      decodeWasmScalarOutcome_ok 0x40000008#32 a0 _ (by decide) hOutF,
      by change decodeWasmEffects? _ (readBytes fm 0x206000 64) = _; rw [hEffF]; exact decodeWasmEffects_2 _ _ _ _ _ a0 rfl rfl,
      inv_make _ _ _ _ _ _ _ _ _ hPostInv, ?_, by rw [hSecF, hSec0]⟩⟩
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), rfl, [("tx_id", .u64 a0.toNat)], rfl, ?_, ?_, rfl, ?_, ?_⟩
    · intro sf' hsf' hNotC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf' hNotC
      rcases hsf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> simp at hNotC
    · unfold evalProp
      simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange]
    · change evalProp _ _ (mkEnv s0 s1 s2 s3 s4 0#64 0#64 0#64 0#64) _
      unfold evalProp
      simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange, envBind, wordToCanonVal]
    · intro c hc; simp at hc
  · have hBF : (s5 == 1#64 && s6 == a0) = false := by
      cases h1 : (s5 == 1#64) <;> cases h2 : (s6 == a0) <;> simp_all
    simp only [hBF, Bool.false_eq_true, ↓reduceIte, h45Expect] at hBody ⊢
    rcases hBody with ⟨k, c, hk, hcLe, hHalt⟩
    have hRun := exec_from_init hInit (hPreH5.halt hHalt) (by omega)
    have hCostOk : c.le candidateContract.costBound := WasmCostVec.le_trans hcLe ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hBoundOk : wasmCostWithinBound c candidateCostBound 9 := by
      have hB9 : candidateCostBound.eval 9 = { alu := 96, mem := 28, branch := 20, mulDiv := 0 } := by decide
      cases c with | mk alu mem branch mulDiv call =>
      rcases hcLe with ⟨c1, c2, c3, c4, c5⟩
      unfold wasmCostWithinBound
      rw [hB9]
      show alu ≤ 96 ∧ mem ≤ 28 ∧ branch + call ≤ 20 ∧ mulDiv ≤ 0
      simp only [WasmCostVec.add] at c1 c2 c3 c4 c5
      exact ⟨by omega, by omega, by omega, by omega⟩
    exact close_reject_wasm (by decide) rfl hSz (by rw [hInLen]; decide) hEnt hInv
      (by simpa [inputBytes, hInLen] using hRun) hCostOk hBoundOk (fun pEnv hpEnv hAcc => by
        simp only [workerTrans, canonicalBehavior, List.getElem_cons_succ, List.getElem_cons_zero] at hpEnv hAcc
        simp [bindParams, wordToCanonVal] at hpEnv; subst pEnv
        unfold evalProp at hAcc
        simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc
        exact hCond ⟨BitVec.eq_of_toNat_eq (by simpa using hAcc.1), BitVec.eq_of_toNat_eq hAcc.2.symm⟩)

-- Helper: extract domain facts from `toTransitionContract.dom`
private theorem dom_extract_h0 {sEnv : CanonEnv} {a0 a1 a2 : Word64}
    (hDom : (toTransitionContract canonicalBehavior).dom sEnv ("rmq_deliver", [a0, a1, a2].map wordToCanonVal)) :
    a0 ≠ 0#64 ∧ a1.toNat < 64 := by
  rcases hDom with ⟨h', hh', hnm, pEnv, hpEnv, hdomP⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'
  rcases hh' with rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp at hnm)
  simp [bindParams, wordToCanonVal] at hpEnv; subst hpEnv
  unfold evalProp at hdomP
  simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, u64InRange] at hdomP
  exact ⟨fun hz => by subst hz; simp at hdomP, hdomP.2⟩

private theorem dom_extract_h1 {sEnv : CanonEnv} {a0 a1 : Word64}
    (hDom : (toTransitionContract canonicalBehavior).dom sEnv ("ack_duplicate", [a0, a1].map wordToCanonVal)) :
    a0 ≠ 0#64 ∧ a1.toNat < 64 := by
  rcases hDom with ⟨h', hh', hnm, pEnv, hpEnv, hdomP⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'
  rcases hh' with rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp at hnm)
  simp [bindParams, wordToCanonVal] at hpEnv; subst hpEnv
  unfold evalProp at hdomP
  simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, u64InRange] at hdomP
  exact ⟨fun hz => by subst hz; simp at hdomP, hdomP.2⟩

private theorem dom_extract_1arg {sEnv : CanonEnv} {hIdx : Nat} (hh : hIdx < workerTrans.handlers.length) {a0 : Word64}
    (hGe2 : 2 ≤ hIdx)
    (hDom : (toTransitionContract canonicalBehavior).dom sEnv
      ((workerTrans.handlers[hIdx]'hh).name, [a0].map wordToCanonVal)) :
    a0 ≠ 0#64 := by
  rcases hDom with ⟨h', hh', hnm, pEnv, hpEnv, hdomP⟩
  have hLen6 : workerTrans.handlers.length = 6 := rfl
  have hEqIdx : hIdx = 2 ∨ hIdx = 3 ∨ hIdx = 4 ∨ hIdx = 5 := by omega
  rcases hEqIdx with rfl | rfl | rfl | rfl <;> (
    simp only [workerTrans, canonicalBehavior, List.getElem_cons_succ, List.getElem_cons_zero] at hnm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'
    rcases hh' with rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp at hnm)
    simp [bindParams, wordToCanonVal] at hpEnv; subst hpEnv
    unfold evalProp at hdomP
    simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, u64InRange] at hdomP
    exact fun hz => by subst hz; simp at hdomP)

private theorem dispatch_all_handlers
    (stWords : List Word64) (hIdx : Nat) (hh : hIdx < workerTrans.handlers.length)
    (argWords : List Word64) (entropyBytes : List UInt8) (initMem : WasmMem)
    (hStLen : stWords.length = 9)
    (hArgLen : argWords.length = (workerTrans.handlers[hIdx]'hh).params.length)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (hEnt : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len)
    (hInv : (toTransitionContract canonicalBehavior).inv (wordsToStateEnv workerTrans.states stWords))
    (hDom : (toTransitionContract canonicalBehavior).dom (wordsToStateEnv workerTrans.states stWords)
      ((workerTrans.handlers[hIdx]'hh).name, argWords.map wordToCanonVal)) :
    ∃ retVal postWords outBytes effBytes,
      (∀ s0 s1 s2 s3 s4 s5 s6 s7 s8, stWords = [s0, s1, s2, s3, s4, s5, s6, s7, s8] →
        WasmStepResult s0 s1 s2 s3 s4 s5 s6 s7 s8 hIdx hh argWords entropyBytes initMem retVal postWords outBytes effBytes) ∧
      (∀ (initMem2 : WasmMem), initMem2.bytes.size = standardPrivateLayout.memBytes →
        ∀ s0 s1 s2 s3 s4 s5 s6 s7 s8, stWords = [s0, s1, s2, s3, s4, s5, s6, s7, s8] →
          WasmStepResult s0 s1 s2 s3 s4 s5 s6 s7 s8 hIdx hh argWords entropyBytes initMem2 retVal postWords outBytes effBytes) := by
  rcases stWords with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, _ | ⟨s8, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hStLen)
  have hEnvEq : wordsToStateEnv workerTrans.states [s0, s1, s2, s3, s4, s5, s6, s7, s8] =
      mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8 := rfl
  rw [hEnvEq] at hInv hDom
  have hLen6 : workerTrans.handlers.length = 6 := rfl
  have hIdxCases : hIdx = 0 ∨ hIdx = 1 ∨ hIdx = 2 ∨ hIdx = 3 ∨ hIdx = 4 ∨ hIdx = 5 := by omega
  rcases hIdxCases with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases argWords with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨_, _⟩⟩⟩⟩ <;> try (simp [workerTrans, canonicalBehavior] at hArgLen)
    have ⟨hA0ne, hA1lt⟩ := dom_extract_h0 hDom
    let exp := h0Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2
    refine ⟨exp.1, exp.2.1, exp.2.2.1, exp.2.2.2, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ heq; injection heq with h0t h1t; injection h1t with h1t h2t; injection h2t with h2t h3t
      injection h3t with h3t h4t; injection h4t with h4t h5t; injection h5t with h5t h6t; injection h6t with h6t h7t; injection h7t with h7t h8t; injection h8t with h8t _
      subst h0t; subst h1t; subst h2t; subst h3t; subst h4t; subst h5t; subst h6t; subst h7t; subst h8t
      exact exec_h0 s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 entropyBytes initMem hSz hEnt hInv hA0ne hA1lt
    · intro m2 hm2 _ _ _ _ _ _ _ _ _ heq; injection heq with h0t h1t; injection h1t with h1t h2t; injection h2t with h2t h3t
      injection h3t with h3t h4t; injection h4t with h4t h5t; injection h5t with h5t h6t; injection h6t with h6t h7t; injection h7t with h7t h8t; injection h8t with h8t _
      subst h0t; subst h1t; subst h2t; subst h3t; subst h4t; subst h5t; subst h6t; subst h7t; subst h8t
      exact exec_h0 s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 entropyBytes m2 hm2 hEnt hInv hA0ne hA1lt
  · rcases argWords with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> try (simp [workerTrans, canonicalBehavior] at hArgLen)
    have ⟨hA0ne, hA1lt⟩ := dom_extract_h1 hDom
    let exp := h1Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1
    refine ⟨exp.1, exp.2.1, exp.2.2.1, exp.2.2.2, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ heq; injection heq with h0t h1t; injection h1t with h1t h2t; injection h2t with h2t h3t
      injection h3t with h3t h4t; injection h4t with h4t h5t; injection h5t with h5t h6t; injection h6t with h6t h7t; injection h7t with h7t h8t; injection h8t with h8t _
      subst h0t; subst h1t; subst h2t; subst h3t; subst h4t; subst h5t; subst h6t; subst h7t; subst h8t
      exact exec_h1 s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 entropyBytes initMem hSz hEnt hInv hA0ne hA1lt
    · intro m2 hm2 _ _ _ _ _ _ _ _ _ heq; injection heq with h0t h1t; injection h1t with h1t h2t; injection h2t with h2t h3t
      injection h3t with h3t h4t; injection h4t with h4t h5t; injection h5t with h5t h6t; injection h6t with h6t h7t; injection h7t with h7t h8t; injection h8t with h8t _
      subst h0t; subst h1t; subst h2t; subst h3t; subst h4t; subst h5t; subst h6t; subst h7t; subst h8t
      exact exec_h1 s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 entropyBytes m2 hm2 hEnt hInv hA0ne hA1lt
  · rcases argWords with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> try (simp [workerTrans, canonicalBehavior] at hArgLen)
    have hA0ne := dom_extract_1arg (hIdx := 2) (by decide) (by decide) hDom
    let exp := h2Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0
    refine ⟨exp.1, exp.2.1, exp.2.2.1, exp.2.2.2, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ heq; injection heq with h0t h1t; injection h1t with h1t h2t; injection h2t with h2t h3t
      injection h3t with h3t h4t; injection h4t with h4t h5t; injection h5t with h5t h6t; injection h6t with h6t h7t; injection h7t with h7t h8t; injection h8t with h8t _
      subst h0t; subst h1t; subst h2t; subst h3t; subst h4t; subst h5t; subst h6t; subst h7t; subst h8t
      exact exec_h2 s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 entropyBytes initMem hSz hEnt hInv hA0ne
    · intro m2 hm2 _ _ _ _ _ _ _ _ _ heq; injection heq with h0t h1t; injection h1t with h1t h2t; injection h2t with h2t h3t
      injection h3t with h3t h4t; injection h4t with h4t h5t; injection h5t with h5t h6t; injection h6t with h6t h7t; injection h7t with h7t h8t; injection h8t with h8t _
      subst h0t; subst h1t; subst h2t; subst h3t; subst h4t; subst h5t; subst h6t; subst h7t; subst h8t
      exact exec_h2 s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 entropyBytes m2 hm2 hEnt hInv hA0ne
  · rcases argWords with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> try (simp [workerTrans, canonicalBehavior] at hArgLen)
    have hA0ne := dom_extract_1arg (hIdx := 3) (by decide) (by decide) hDom
    let exp := h3Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0
    refine ⟨exp.1, exp.2.1, exp.2.2.1, exp.2.2.2, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ heq; injection heq with h0t h1t; injection h1t with h1t h2t; injection h2t with h2t h3t
      injection h3t with h3t h4t; injection h4t with h4t h5t; injection h5t with h5t h6t; injection h6t with h6t h7t; injection h7t with h7t h8t; injection h8t with h8t _
      subst h0t; subst h1t; subst h2t; subst h3t; subst h4t; subst h5t; subst h6t; subst h7t; subst h8t
      exact exec_h3 s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 entropyBytes initMem hSz hEnt hInv hA0ne
    · intro m2 hm2 _ _ _ _ _ _ _ _ _ heq; injection heq with h0t h1t; injection h1t with h1t h2t; injection h2t with h2t h3t
      injection h3t with h3t h4t; injection h4t with h4t h5t; injection h5t with h5t h6t; injection h6t with h6t h7t; injection h7t with h7t h8t; injection h8t with h8t _
      subst h0t; subst h1t; subst h2t; subst h3t; subst h4t; subst h5t; subst h6t; subst h7t; subst h8t
      exact exec_h3 s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 entropyBytes m2 hm2 hEnt hInv hA0ne
  · rcases argWords with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> try (simp [workerTrans, canonicalBehavior] at hArgLen)
    have hA0ne := dom_extract_1arg (hIdx := 4) (by decide) (by decide) hDom
    let exp := h45Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0
    refine ⟨exp.1, exp.2.1, exp.2.2.1, exp.2.2.2, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ heq; injection heq with h0t h1t; injection h1t with h1t h2t; injection h2t with h2t h3t
      injection h3t with h3t h4t; injection h4t with h4t h5t; injection h5t with h5t h6t; injection h6t with h6t h7t; injection h7t with h7t h8t; injection h8t with h8t _
      subst h0t; subst h1t; subst h2t; subst h3t; subst h4t; subst h5t; subst h6t; subst h7t; subst h8t
      exact exec_h4 s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 entropyBytes initMem hSz hEnt hInv hA0ne
    · intro m2 hm2 _ _ _ _ _ _ _ _ _ heq; injection heq with h0t h1t; injection h1t with h1t h2t; injection h2t with h2t h3t
      injection h3t with h3t h4t; injection h4t with h4t h5t; injection h5t with h5t h6t; injection h6t with h6t h7t; injection h7t with h7t h8t; injection h8t with h8t _
      subst h0t; subst h1t; subst h2t; subst h3t; subst h4t; subst h5t; subst h6t; subst h7t; subst h8t
      exact exec_h4 s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 entropyBytes m2 hm2 hEnt hInv hA0ne
  · rcases argWords with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> try (simp [workerTrans, canonicalBehavior] at hArgLen)
    have hA0ne := dom_extract_1arg (hIdx := 5) (by decide) (by decide) hDom
    let exp := h45Expect s0 s1 s2 s3 s4 s5 s6 s7 s8 a0
    refine ⟨exp.1, exp.2.1, exp.2.2.1, exp.2.2.2, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ heq; injection heq with h0t h1t; injection h1t with h1t h2t; injection h2t with h2t h3t
      injection h3t with h3t h4t; injection h4t with h4t h5t; injection h5t with h5t h6t; injection h6t with h6t h7t; injection h7t with h7t h8t; injection h8t with h8t _
      subst h0t; subst h1t; subst h2t; subst h3t; subst h4t; subst h5t; subst h6t; subst h7t; subst h8t
      exact exec_h5 s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 entropyBytes initMem hSz hEnt hInv hA0ne
    · intro m2 hm2 _ _ _ _ _ _ _ _ _ heq; injection heq with h0t h1t; injection h1t with h1t h2t; injection h2t with h2t h3t
      injection h3t with h3t h4t; injection h4t with h4t h5t; injection h5t with h5t h6t; injection h6t with h6t h7t; injection h7t with h7t h8t; injection h8t with h8t _
      subst h0t; subst h1t; subst h2t; subst h3t; subst h4t; subst h5t; subst h6t; subst h7t; subst h8t
      exact exec_h5 s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 entropyBytes m2 hm2 hEnt hInv hA0ne

/-! ### 7. Constitutional Admission Theorems -/

theorem candidate_total_correct :
  WrelaTargets.Isa.WasmTarget.TotalCorrectWasmCanon canonicalBehavior canonicalDeploy candidateContract candidateBytes candidateCostBound 9 9 (some [0x35, 0x7c, 0x96, 0x23, 0x8f, 0x63, 0x93, 0xa5, 0xdc, 0xb8, 0xa2, 0xc1, 0x89, 0x15, 0x26, 0x2f, 0x0b, 0xea, 0x72, 0x90, 0xa9, 0x99, 0x47, 0x27, 0xa5, 0x3c, 0xb0, 0x9f, 0x8b, 0x28, 0x19, 0x65]) := by
  refine ⟨workerSha256, rfl, rfl, rfl, { mod := workerWasmMod }, worker_validate_private_ok,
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
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_, rfl, ?_⟩
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> rfl
      · intro ec hec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hec; rcases hec with rfl | rfl | rfl <;> decide
    · refine ⟨by decide, ?_, rfl, ?_⟩
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> rfl
      · intro ec hec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hec; subst hec; decide
    · refine ⟨by decide, ?_, rfl, ?_⟩
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; rfl
      · intro ec hec; simp at hec
    · refine ⟨by decide, ?_, rfl, ?_⟩
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; rfl
      · intro ec hec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hec; subst hec; decide
    · refine ⟨by decide, ?_, rfl, ?_⟩
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; rfl
      · intro ec hec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hec; rcases hec with rfl | rfl <;> decide
    · refine ⟨by decide, ?_, rfl, ?_⟩
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; rfl
      · intro ec hec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hec; rcases hec with rfl | rfl <;> decide
  · -- Part 1: Total Functional Correctness + Unconditional Secret Preservation
    intro stWords hIdx hh argWords entropyBytes initMem
    dsimp only
    intro hStLen hArgLen _ hSz hEnt hInv hDom
    rcases dispatch_all_handlers stWords hIdx hh argWords entropyBytes initMem hStLen hArgLen hSz hEnt hInv hDom with
      ⟨retVal, postWords, outBytes, effBytes, hRes1, _⟩
    rcases stWords with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, _ | ⟨s8, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hStLen)
    rcases (hRes1 s0 s1 s2 s3 s4 s5 s6 s7 s8 rfl).exec with
      ⟨fm, cost, out, effs, hExec, hFmSz, hCost, hBound, hOutLen, hEffLen, hEff4, hEffMax, _, _, _, hDecSt, hDecOut, hDecEff, hPostInv, hStep, hSec⟩
    have hStBytesLen : (encodeWordsLE [s0, s1, s2, s3, s4, s5, s6, s7, s8]).length = 72 := by rw [encodeWordsLE_length]; rfl
    refine ⟨retVal, fm, cost, out, postWords, effs, hExec, hFmSz, hCost, hBound, hOutLen, hEffLen, hEff4, hEffMax,
      by rw [hStBytesLen]; exact hDecSt, hDecOut, hDecEff, hPostInv, hStep, hSec⟩
  · -- Part 2: Unconditional Two-Run Secret Noninterference
    intro stWords hIdx hh argWords entropyBytes mem1 mem2
    dsimp only
    intro hStLen hArgLen _ hSz1 _ hSz2 _ hEnt hInv hDom
    intro ret1 f1 c1 ret2 f2 c2 hrun1 hrun2
    rcases dispatch_all_handlers stWords hIdx hh argWords entropyBytes mem1 hStLen hArgLen hSz1 hEnt hInv hDom with
      ⟨retVal, postWords, outBytes, effBytes, hRes1, hRes2⟩
    rcases stWords with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, _ | ⟨s8, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hStLen)
    rcases (hRes1 s0 s1 s2 s3 s4 s5 s6 s7 s8 rfl).exec with
      ⟨fm1, c1', _, _, hExec1, _, _, _, _, _, _, _, hSt1, hOut1, hEff1, _, _, _, _, _, _⟩
    rcases (hRes2 mem2 hSz2 s0 s1 s2 s3 s4 s5 s6 s7 s8 rfl).exec with
      ⟨fm2, c2', _, _, hExec2, _, _, _, _, _, _, _, hSt2, hOut2, hEff2, _, _, _, _, _, _⟩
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
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro n hn1 hn2
    have hn : n = 9 := by omega
    subst hn
    exact ⟨⟨by decide, by decide, by decide, by decide⟩, by decide⟩
  · intro kv hkv
    simp only [canonicalDeploy, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    trivial

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior := by
  let s0 := mkEnv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
  let s1 := mkEnv 0#64 0#64 0#64 0#64 0#64 1#64 1#64 0#64 42#64
  have hInit0 : (toTransitionContract canonicalBehavior).init s0 := by
    refine ⟨rfl, ?_⟩
    intro sf hsf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf
    rcases hsf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨.u64 0, rfl, rfl⟩
  have hReach0 : Reachable (toTransitionContract canonicalBehavior) s0 :=
    ⟨s0, hInit0, ReachableFrom.refl s0⟩
  refine ⟨⟨s0, hInit0⟩, ⟨s0, ("rmq_deliver", [.u64 1, .u64 0, .u64 42]), s1, .u64 1,
      [("pg_begin", [.u64 1]), ("pg_upsert_if_absent", [.u64 1, .u64 0, .u64 42]), ("pg_commit", [.u64 1])],
      hReach0, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨_, List.Mem.head _, rfl, [("delivery_tag", .u64 1), ("msg_id", .u64 0), ("payload", .u64 42)], rfl, rfl⟩
  · refine ⟨_, List.Mem.head _, rfl, [("delivery_tag", .u64 1), ("msg_id", .u64 0), ("payload", .u64 42)], rfl, rfl⟩
  · refine ⟨_, List.Mem.head _, rfl, [("delivery_tag", .u64 1), ("msg_id", .u64 0), ("payload", .u64 42)], rfl, ?_, rfl, rfl, rfl, ?_⟩
    · intro sf hsf hNotC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf hNotC
      rcases hsf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> simp at hNotC
    · intro c hc; simp at hc
  · intro _
    refine ⟨s0, ("ack_duplicate", [.u64 1, .u64 0]), s0, .u64 1, [], hReach0, ?_, ?_, ?_⟩
    · refine ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, [("delivery_tag", .u64 1), ("msg_id", .u64 0)], rfl, rfl⟩
    · rintro ⟨h', hh', hnm, pEnv, hpEnv, hacc⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'
      rcases hh' with rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp at hnm)
      simp [bindParams] at hpEnv; subst hpEnv
      have hEval : WrelaCore.Core.Canonical.evalExpr CANON_EVAL_FUEL s0 ([("delivery_tag", .u64 1), ("msg_id", .u64 0)] ++ s0) s0
          (.binOp .eq (.binOp .bitAnd (.binOp .shr (.var "processed_mask") (.var "msg_id")) (.u64Lit 1)) (.u64Lit 1)) = some (.bool false) := rfl
      unfold evalProp at hacc
      rw [hEval] at hacc
      simp at hacc
    · refine ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, [("delivery_tag", .u64 1), ("msg_id", .u64 0)], rfl, fun _ _ _ => rfl, ?_, rfl, rfl⟩
      intro hacc
      have hEval : WrelaCore.Core.Canonical.evalExpr CANON_EVAL_FUEL s0 ([("delivery_tag", .u64 1), ("msg_id", .u64 0)] ++ s0) s0
          (.binOp .eq (.binOp .bitAnd (.binOp .shr (.var "processed_mask") (.var "msg_id")) (.u64Lit 1)) (.u64Lit 1)) = some (.bool false) := rfl
      unfold evalProp at hacc
      rw [hEval] at hacc
      simp at hacc

end RmqPgWorkerWasmProof

