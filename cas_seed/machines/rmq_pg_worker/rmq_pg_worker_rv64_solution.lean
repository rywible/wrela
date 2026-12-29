/-
  Zero-sorry 6-kernel RV64IM `Solution.lean` for `specs/machines/rmq_pg_worker.wrela`.
  Proves `TotalCorrectRv64`, `WithinBudgetRv64`, and `NonVacuous` over the exact
  132-word RV64IM worker binary (`rmq_pg_worker_rv64.bin`).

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
  WrelaCore.Core.Canonical.CanonBehavior.transition { name := "rmq_pg_worker", states := [{ durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "processed_mask", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "committed_count", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "has_pending_ack", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "pending_ack_tag", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "pending_ack_msg", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.ephemeral, name := "has_inflight", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.ephemeral, name := "inflight_tag", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.ephemeral, name := "inflight_msg", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.ephemeral, name := "inflight_payload", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }], handlers := [{ name := "rmq_deliver", params := [{ name := "delivery_tag", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "msg_id", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "payload", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "delivery_tag") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "msg_id") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 64))), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_pending_ack") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shr (WrelaCore.Core.Canonical.CanonExpr.var "processed_mask") (WrelaCore.Core.Canonical.CanonExpr.var "msg_id")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))), changes := ["has_inflight", "inflight_tag", "inflight_msg", "inflight_payload"], emits := [{ name := "pg_begin", args := [(WrelaCore.Core.Canonical.CanonExpr.var "delivery_tag")] }, { name := "pg_upsert_if_absent", args := [(WrelaCore.Core.Canonical.CanonExpr.var "delivery_tag"), (WrelaCore.Core.Canonical.CanonExpr.var "msg_id"), (WrelaCore.Core.Canonical.CanonExpr.var "payload")] }, { name := "pg_commit", args := [(WrelaCore.Core.Canonical.CanonExpr.var "delivery_tag")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_tag") (WrelaCore.Core.Canonical.CanonExpr.var "delivery_tag"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_msg") (WrelaCore.Core.Canonical.CanonExpr.var "msg_id"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_payload") (WrelaCore.Core.Canonical.CanonExpr.var "payload"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "delivery_tag"))) }, { name := "ack_duplicate", params := [{ name := "delivery_tag", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "msg_id", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "delivery_tag") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "msg_id") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 64))), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shr (WrelaCore.Core.Canonical.CanonExpr.var "processed_mask") (WrelaCore.Core.Canonical.CanonExpr.var "msg_id")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)), changes := [], emits := [{ name := "rmq_ack", args := [(WrelaCore.Core.Canonical.CanonExpr.var "delivery_tag")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "delivery_tag")) }, { name := "pg_commit_committed", params := [{ name := "tx_id", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "tx_id") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "tx_id") (WrelaCore.Core.Canonical.CanonExpr.var "inflight_tag"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_pending_ack") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))), changes := ["processed_mask", "committed_count", "has_pending_ack", "pending_ack_tag", "pending_ack_msg", "has_inflight", "inflight_tag", "inflight_msg", "inflight_payload"], emits := [], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "processed_mask") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitOr (WrelaCore.Core.Canonical.CanonExpr.old "processed_mask") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shl (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1) (WrelaCore.Core.Canonical.CanonExpr.old "inflight_msg")))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "committed_count") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.old "committed_count") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "has_pending_ack") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "pending_ack_tag") (WrelaCore.Core.Canonical.CanonExpr.var "tx_id"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "pending_ack_msg") (WrelaCore.Core.Canonical.CanonExpr.old "inflight_msg"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_tag") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_msg") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_payload") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "tx_id"))) }, { name := "drain_outbox_ack", params := [{ name := "tag", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "tag") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_pending_ack") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "tag") (WrelaCore.Core.Canonical.CanonExpr.var "pending_ack_tag"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shr (WrelaCore.Core.Canonical.CanonExpr.var "processed_mask") (WrelaCore.Core.Canonical.CanonExpr.var "pending_ack_msg")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))), changes := ["has_pending_ack", "pending_ack_tag", "pending_ack_msg"], emits := [{ name := "rmq_ack", args := [(WrelaCore.Core.Canonical.CanonExpr.var "tag")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "has_pending_ack") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "pending_ack_tag") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "pending_ack_msg") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "tag"))) }, { name := "pg_commit_deadlocked", params := [{ name := "tx_id", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "tx_id") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "tx_id") (WrelaCore.Core.Canonical.CanonExpr.var "inflight_tag"))), changes := ["has_inflight", "inflight_tag", "inflight_msg", "inflight_payload"], emits := [{ name := "pg_rollback", args := [(WrelaCore.Core.Canonical.CanonExpr.var "tx_id")] }, { name := "rmq_nack_requeue", args := [(WrelaCore.Core.Canonical.CanonExpr.var "tx_id")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_tag") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_msg") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_payload") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "tx_id"))) }, { name := "pg_commit_timeout_ambiguous", params := [{ name := "tx_id", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "tx_id") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "tx_id") (WrelaCore.Core.Canonical.CanonExpr.var "inflight_tag"))), changes := ["has_inflight", "inflight_tag", "inflight_msg", "inflight_payload"], emits := [{ name := "pg_rollback", args := [(WrelaCore.Core.Canonical.CanonExpr.var "tx_id")] }, { name := "rmq_nack_requeue", args := [(WrelaCore.Core.Canonical.CanonExpr.var "tx_id")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_tag") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_msg") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "inflight_payload") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "tx_id"))) }], invariants := [(WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "committed_count") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 64)), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "committed_count") (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.countQ "m" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 64) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shr (WrelaCore.Core.Canonical.CanonExpr.var "processed_mask") (WrelaCore.Core.Canonical.CanonExpr.var "m")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)))), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "inflight_msg") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 64)), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "pending_ack_msg") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 64)), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.or (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_pending_ack") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_pending_ack") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.or (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.imp (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "inflight_tag") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.imp (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_inflight") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "inflight_tag") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shr (WrelaCore.Core.Canonical.CanonExpr.var "processed_mask") (WrelaCore.Core.Canonical.CanonExpr.var "inflight_msg")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.imp (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_pending_ack") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "pending_ack_tag") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))), (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.imp (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "has_pending_ack") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "pending_ack_tag") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shr (WrelaCore.Core.Canonical.CanonExpr.var "processed_mask") (WrelaCore.Core.Canonical.CanonExpr.var "pending_ack_msg")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))))], conserves := [], releases := [] }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 8, linDen := 1, logMul := 0, quadMul := 0, constVal := 512 }, maxEffects := 4, maxMemBytes := 16384, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [("audit_tier", "canonical")] }

def candidateWords : List (BitVec 32) :=
  [0x00053283#32, 0x00583023#32, 0x00853303#32, 0x00683423#32, 0x01053383#32, 0x00783823#32, 0x01853903#32, 0x01283c23#32, 0x02053983#32, 0x03383023#32, 0x02853a03#32, 0x03483423#32, 0x03053a83#32, 0x03583823#32, 0x03853b03#32, 0x03683c23#32, 0x04053b83#32, 0x05783023#32, 0x02068863#32, 0x02060e63#32, 0x00100e13#32, 0x0bc60463#32, 0x00200e13#32, 0x0dc60a63#32, 0x00300e13#32, 0x11c60e63#32, 0x00400e13#32, 0x15c60c63#32, 0x00500e13#32, 0x15c60863#32, 0x00100513#32, 0x00100593#32, 0x00000613#32, 0x00008067#32, 0x04000e13#32, 0xffc776e3#32, 0xfe0a14e3#32, 0xfe0392e3#32, 0x00e2de33#32, 0x001e7e13#32, 0xfc0e1ce3#32, 0x00100e13#32, 0x03c83423#32, 0x02d83823#32, 0x02e83c23#32, 0x04f83023#32, 0x0008b023#32, 0x00d8b423#32, 0x0008b823#32, 0x0008bc23#32, 0x03c8b023#32, 0x02d8b423#32, 0x02e8b823#32, 0x02f8bc23#32, 0x00200e93#32, 0x05d8b023#32, 0x04d8b423#32, 0x0408b823#32, 0x0408bc23#32, 0x00000513#32, 0x00068593#32, 0x00300613#32, 0x00008067#32, 0x04000e13#32, 0xf7c77ce3#32, 0x00e2de33#32, 0x001e7e13#32, 0xf60e06e3#32, 0x0008b023#32, 0x00d8b423#32, 0x0008b823#32, 0x0008bc23#32, 0x00000513#32, 0x00068593#32, 0x00100613#32, 0x00008067#32, 0x00100e13#32, 0xf5ca12e3#32, 0xf55690e3#32, 0xf2039ee3#32, 0x016e1eb3#32, 0x01d2eeb3#32, 0x00130f13#32, 0x01d83023#32, 0x01e83423#32, 0x01c83823#32, 0x00d83c23#32, 0x03683023#32, 0x02083423#32, 0x02083823#32, 0x02083c23#32, 0x04083023#32, 0x00000513#32, 0x00068593#32, 0x00000613#32, 0x00008067#32, 0x00100e13#32, 0xefc39ae3#32, 0xef2698e3#32, 0x0132deb3#32, 0x001efe93#32, 0xee0e82e3#32, 0x00083823#32, 0x00083c23#32, 0x02083023#32, 0x0008b023#32, 0x00d8b423#32, 0x0008b823#32, 0x0008bc23#32, 0x00000513#32, 0x00068593#32, 0x00100613#32, 0x00008067#32, 0x00100e13#32, 0xebca18e3#32, 0xeb5696e3#32, 0x02083423#32, 0x02083823#32, 0x02083c23#32, 0x04083023#32, 0x0008b023#32, 0x00d8b423#32, 0x0008b823#32, 0x0008bc23#32, 0x03c8b023#32, 0x02d8b423#32, 0x0208b823#32, 0x0208bc23#32, 0x00000513#32, 0x00068593#32, 0x00200613#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 12 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 34 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 12 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
  candidateWords = [0x00053283#32, 0x00583023#32, 0x00853303#32, 0x00683423#32, 0x01053383#32, 0x00783823#32, 0x01853903#32, 0x01283c23#32, 0x02053983#32, 0x03383023#32, 0x02853a03#32, 0x03483423#32, 0x03053a83#32, 0x03583823#32, 0x03853b03#32, 0x03683c23#32, 0x04053b83#32, 0x05783023#32, 0x02068863#32, 0x02060e63#32, 0x00100e13#32, 0x0bc60463#32, 0x00200e13#32, 0x0dc60a63#32, 0x00300e13#32, 0x11c60e63#32, 0x00400e13#32, 0x15c60c63#32, 0x00500e13#32, 0x15c60863#32, 0x00100513#32, 0x00100593#32, 0x00000613#32, 0x00008067#32, 0x04000e13#32, 0xffc776e3#32, 0xfe0a14e3#32, 0xfe0392e3#32, 0x00e2de33#32, 0x001e7e13#32, 0xfc0e1ce3#32, 0x00100e13#32, 0x03c83423#32, 0x02d83823#32, 0x02e83c23#32, 0x04f83023#32, 0x0008b023#32, 0x00d8b423#32, 0x0008b823#32, 0x0008bc23#32, 0x03c8b023#32, 0x02d8b423#32, 0x02e8b823#32, 0x02f8bc23#32, 0x00200e93#32, 0x05d8b023#32, 0x04d8b423#32, 0x0408b823#32, 0x0408bc23#32, 0x00000513#32, 0x00068593#32, 0x00300613#32, 0x00008067#32, 0x04000e13#32, 0xf7c77ce3#32, 0x00e2de33#32, 0x001e7e13#32, 0xf60e06e3#32, 0x0008b023#32, 0x00d8b423#32, 0x0008b823#32, 0x0008bc23#32, 0x00000513#32, 0x00068593#32, 0x00100613#32, 0x00008067#32, 0x00100e13#32, 0xf5ca12e3#32, 0xf55690e3#32, 0xf2039ee3#32, 0x016e1eb3#32, 0x01d2eeb3#32, 0x00130f13#32, 0x01d83023#32, 0x01e83423#32, 0x01c83823#32, 0x00d83c23#32, 0x03683023#32, 0x02083423#32, 0x02083823#32, 0x02083c23#32, 0x04083023#32, 0x00000513#32, 0x00068593#32, 0x00000613#32, 0x00008067#32, 0x00100e13#32, 0xefc39ae3#32, 0xef2698e3#32, 0x0132deb3#32, 0x001efe93#32, 0xee0e82e3#32, 0x00083823#32, 0x00083c23#32, 0x02083023#32, 0x0008b023#32, 0x00d8b423#32, 0x0008b823#32, 0x0008bc23#32, 0x00000513#32, 0x00068593#32, 0x00100613#32, 0x00008067#32, 0x00100e13#32, 0xebca18e3#32, 0xeb5696e3#32, 0x02083423#32, 0x02083823#32, 0x02083c23#32, 0x04083023#32, 0x0008b023#32, 0x00d8b423#32, 0x0008b823#32, 0x0008bc23#32, 0x03c8b023#32, 0x02d8b423#32, 0x0208b823#32, 0x0208bc23#32, 0x00000513#32, 0x00068593#32, 0x00200613#32, 0x00008067#32] := rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 12 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 34 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 12 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := rfl

section RmqPgWorkerRv64Proof

/-! ### 1. Bitset, Popcount, and Worker Invariant Helpers -/

private theorem ofNat64_toNat_eq (w : Word) : BitVec.ofNat 64 w.toNat = w :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt])

private theorem getLsbD_one_ne_zero (j : Nat) (hj : j ≠ 0) : (1#64).getLsbD j = false := by
  cases j with
  | zero => exact absurd rfl hj
  | succ k => simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]

private def bitOf (w : Word) (i : Nat) : Bool :=
  (((w >>> i) &&& 1#64) == 1#64)

private theorem bitOf_eq_getLsbD (w : Word) (i : Nat) (_hi : i < 64) :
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

private theorem bit_and_1_cases (w : Word) (i : Nat) (hi : i < 64) :
    ((w >>> i) &&& 1#64) = if bitOf w i then 1#64 else 0#64 := by
  rw [bitOf_eq_getLsbD w i hi]
  apply BitVec.eq_of_getLsbD_eq
  intro j
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  by_cases hj0 : j = 0
  · cases hw : w.getLsbD i <;> simp [hj0, hw]
  · have h1 := getLsbD_one_ne_zero j hj0
    cases w.getLsbD i <;> simp [h1]

private theorem nat_shr_mod2_eq (w : Word) (i : Nat) :
    w.toNat >>> i % 2 = ((w >>> i) &&& 1#64).toNat := by
  simp [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.and_one_is_mod]

private theorem bitOf_or_shl (w : Word) (s i : Nat) (hs : s < 64) (hi : i < 64) :
    bitOf (w ||| (1#64 <<< s)) i = if i = s then true else bitOf w i := by
  rw [bitOf_eq_getLsbD _ i hi, bitOf_eq_getLsbD _ i hi]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases his : i = s
  · subst his; simp [hs]
  · by_cases hlt : i < s
    · simp [his, hlt]
    · have hne : i - s ≠ 0 := by omega
      simp [his, hlt, getLsbD_one_ne_zero (i - s) hne]

private def popcountList (w : Word) (ks : List Nat) : Nat :=
  ks.foldl (fun acc k => if bitOf w k then acc + 1 else acc) 0

private def popcount64 (w : Word) : Nat :=
  popcountList w (List.range 64)

private theorem popcountList_cons (w : Word) (a : Nat) (ks : List Nat) :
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

private theorem popcountList_le_length (w : Word) (ks : List Nat) :
    popcountList w ks ≤ ks.length := by
  induction ks with
  | nil => simp [popcountList]
  | cons a rest ih =>
    rw [popcountList_cons, List.length_cons]
    cases bitOf w a <;> simp <;> omega

private theorem popcountList_set_bit (w : Word) (s : Nat) (hs : s < 64) (hZero : bitOf w s = false)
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

private theorem popcount64_set_bit (w : Word) (s : Nat) (hs : s < 64) (hZero : bitOf w s = false) :
    popcount64 (w ||| (1#64 <<< s)) = popcount64 w + 1 := by
  unfold popcount64
  rw [popcountList_set_bit w s hs hZero (List.range 64) List.nodup_range (fun k hk => List.mem_range.mp hk)]
  simp [List.mem_range, hs]

private theorem popcount64_le_64 (w : Word) : popcount64 w ≤ 64 := by
  simpa [popcount64] using popcountList_le_length w (List.range 64)

private theorem eval_popcount64_expr (w : Word) (env : CanonEnv)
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

private def mkEnv (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word) : CanonEnv :=
  [ ("processed_mask", .u64 s0.toNat)
  , ("committed_count", .u64 s1.toNat)
  , ("has_pending_ack", .u64 s2.toNat)
  , ("pending_ack_tag", .u64 s3.toNat)
  , ("pending_ack_msg", .u64 s4.toNat)
  , ("has_inflight", .u64 s5.toNat)
  , ("inflight_tag", .u64 s6.toNat)
  , ("inflight_msg", .u64 s7.toNat)
  , ("inflight_payload", .u64 s8.toNat) ]

private structure WorkerInv (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word) : Prop where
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

private theorem inv_extract (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word)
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

private theorem inv_make (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word)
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

/-! ### 2. RV64 Step Combinators & Memory-Slot Helpers -/

private theorem code_base_toNat : CODE_BASE.toNat = 0x80000000 := by decide
private theorem in_base_toNat : IN_BASE.toNat = 0x40000000 := by decide
private theorem out_base_toNat : OUT_BASE.toNat = 0x40004000 := by decide
private theorem std_out_base_toNat : standardFrame.outBase.toNat = 0x40004000 := by decide
private theorem eff_base_toNat : EFFECT_BASE.toNat = 0x40006000 := by decide

private theorem cost_add_mk (a1 m1 b1 d1 a2 m2 b2 d2 : Nat) :
    (CostVec.mk a1 m1 b1 d1) + (CostVec.mk a2 m2 b2 d2) =
      CostVec.mk (a1 + a2) (m1 + m2) (b1 + b2) (d1 + d2) := rfl

private theorem cost_add_assoc (x y z : CostVec) : (x + y) + z = x + (y + z) := by
  cases x; cases y; cases z
  simp only [cost_add_mk, Nat.add_assoc]

private theorem pc_inc (k : Nat) (_hk : 4 * (k + 1) < 2 ^ 64) :
    (CODE_BASE + BitVec.ofNat 64 (4 * k)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have hc := code_base_toNat
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem fetch_at (k : Nat) (i : Instr)
    (hk : candidateWords[k]? = some (encode i)) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE candidateWords k hb, hk]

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

/-! ### 3. Generic One-Line Instruction Steppers -/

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

private theorem exec_ANDI (s : MachineState) (idx : Nat) (rd rs1 : Reg) (imm : BitVec 12) (v : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hI : candidateWords[idx]? = some (encode (.ANDI rd rs1 imm)))
    (hrd : rd ≠ .x0) (hb : 4 * (idx + 1) < 2 ^ 64)
    (hv : s.getReg rs1 &&& BitVec.signExtend 64 imm = v) :
    ∃ s', stepN 1 s = some s' ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.cost = s.cost + { alu := 1 } ∧
      (∀ r, s'.getReg r = if r = rd then v else s.getReg r) := by
  obtain ⟨s', hs, h1, h2, h3, h4, h5⟩ := do_step_reg (by
    have hf : s.code s.pc = some (encode (.ANDI rd rs1 imm)) := by
      rw [hcode, hpc]; exact fetch_at idx (.ANDI rd rs1 imm) hI (by omega)
    have hst := step_ANDI s rd rs1 imm hf
    rw [hpc, pc_inc idx hb, hv] at hst; exact hst) hrd
  exact ⟨s', by rw [stepN_one]; exact hs, h1, h2, h3, h4, h5⟩

private theorem exec_SRL (s : MachineState) (idx : Nat) (rd rs1 rs2 : Reg) (v : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hI : candidateWords[idx]? = some (encode (.SRL rd rs1 rs2)))
    (hrd : rd ≠ .x0) (hb : 4 * (idx + 1) < 2 ^ 64)
    (hv : BitVec.ushiftRight (s.getReg rs1) ((s.getReg rs2).toNat % 64) = v) :
    ∃ s', stepN 1 s = some s' ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.cost = s.cost + { alu := 1 } ∧
      (∀ r, s'.getReg r = if r = rd then v else s.getReg r) := by
  obtain ⟨s', hs, h1, h2, h3, h4, h5⟩ := do_step_reg (by
    have hf : s.code s.pc = some (encode (.SRL rd rs1 rs2)) := by
      rw [hcode, hpc]; exact fetch_at idx (.SRL rd rs1 rs2) hI (by omega)
    have hst := step_SRL s rd rs1 rs2 hf
    rw [hpc, pc_inc idx hb, hv] at hst; exact hst) hrd
  exact ⟨s', by rw [stepN_one]; exact hs, h1, h2, h3, h4, h5⟩

private theorem exec_SLL (s : MachineState) (idx : Nat) (rd rs1 rs2 : Reg) (v : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hI : candidateWords[idx]? = some (encode (.SLL rd rs1 rs2)))
    (hrd : rd ≠ .x0) (hb : 4 * (idx + 1) < 2 ^ 64)
    (hv : (s.getReg rs1 <<< ((s.getReg rs2).toNat % 64)) = v) :
    ∃ s', stepN 1 s = some s' ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.cost = s.cost + { alu := 1 } ∧
      (∀ r, s'.getReg r = if r = rd then v else s.getReg r) := by
  obtain ⟨s', hs, h1, h2, h3, h4, h5⟩ := do_step_reg (by
    have hf : s.code s.pc = some (encode (.SLL rd rs1 rs2)) := by
      rw [hcode, hpc]; exact fetch_at idx (.SLL rd rs1 rs2) hI (by omega)
    have hst := step_SLL s rd rs1 rs2 hf
    rw [hpc, pc_inc idx hb, hv] at hst; exact hst) hrd
  exact ⟨s', by rw [stepN_one]; exact hs, h1, h2, h3, h4, h5⟩

private theorem exec_OR (s : MachineState) (idx : Nat) (rd rs1 rs2 : Reg) (v : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hI : candidateWords[idx]? = some (encode (.OR rd rs1 rs2)))
    (hrd : rd ≠ .x0) (hb : 4 * (idx + 1) < 2 ^ 64)
    (hv : (s.getReg rs1 ||| s.getReg rs2) = v) :
    ∃ s', stepN 1 s = some s' ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.cost = s.cost + { alu := 1 } ∧
      (∀ r, s'.getReg r = if r = rd then v else s.getReg r) := by
  obtain ⟨s', hs, h1, h2, h3, h4, h5⟩ := do_step_reg (by
    have hf : s.code s.pc = some (encode (.OR rd rs1 rs2)) := by
      rw [hcode, hpc]; exact fetch_at idx (.OR rd rs1 rs2) hI (by omega)
    have hst := step_OR s rd rs1 rs2 hf
    rw [hpc, pc_inc idx hb, hv] at hst; exact hst) hrd
  exact ⟨s', by rw [stepN_one]; exact hs, h1, h2, h3, h4, h5⟩

private theorem exec_SD_out (s : MachineState) (idx slot : Nat) (rs2 : Reg) (imm : BitVec 12)
    (ws : List Word) (v : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hx16 : s.getReg .x16 = OUT_BASE)
    (hrs2 : s.getReg rs2 = v)
    (hI : candidateWords[idx]? = some (encode (.SD .x16 rs2 imm)))
    (hb : 4 * (idx + 1) < 2 ^ 64)
    (hslot : slot < 9)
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

private theorem exec_BGEU_not (s : MachineState) (idx : Nat) (rs1 rs2 : Reg) (imm : BitVec 13)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hI : candidateWords[idx]? = some (encode (.BGEU rs1 rs2 imm)))
    (hev : imm.toNat % 2 = 0) (hb : 4 * (idx + 1) < 2 ^ 64)
    (hlt : (s.getReg rs1).toNat < (s.getReg rs2).toNat) :
    ∃ s', stepN 1 s = some s' ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.cost = s.cost + { branch := 1 } ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  have hult : BitVec.ult (s.getReg rs1) (s.getReg rs2) = true := by
    simp [BitVec.ult, hlt]
  obtain ⟨s', hs, h1, h2, h3, h4, h5⟩ := do_step_pc (by
    have hf : s.code s.pc = some (encode (.BGEU rs1 rs2 imm)) := by
      rw [hcode, hpc]; exact fetch_at idx (.BGEU rs1 rs2 imm) hI (by omega)
    have hst := step_BGEU s rs1 rs2 imm hf hev (by intro ht; simp [hult] at ht)
    rw [hpc, hult] at hst
    simpa [pc_inc idx hb] using hst)
  exact ⟨s', by rw [stepN_one]; exact hs, h1, h2, h3, h4, h5⟩

/-! ### 4. Shared Prologue (Insts 0..18) and Reject/Ok Epilogues -/

private theorem step_reject (sr : MachineState)
    (hpc : sr.pc = CODE_BASE + BitVec.ofNat 64 (4 * 30))
    (hcode : sr.code = loadWords CODE_BASE candidateWords)
    (hx1 : sr.getReg .x1 = HALT_ADDR) :
    ∃ s', stepN 4 sr = some s' ∧ s'.pc = HALT_ADDR ∧ s'.mem = sr.mem ∧
      s'.cost = sr.cost + { alu := 3, mem := 0, branch := 1, mulDiv := 0 } ∧
      s'.getReg .x10 = 1#64 ∧ s'.getReg .x11 = 1#64 ∧ s'.getReg .x12 = 0#64 := by
  obtain ⟨s1, hs1, hpc1, hcd1, hm1, hc1, hr1⟩ :=
    exec_ADDI sr 30 .x10 .x0 1#12 1#64 hpc hcode rfl (by decide) (by decide) (by simp)
  obtain ⟨s2, hs2, hpc2, hcd2, hm2, hc2, hr2⟩ :=
    exec_ADDI s1 31 .x11 .x0 1#12 1#64 hpc1 (by rw [hcd1, hcode]) rfl (by decide) (by decide) (by simp)
  obtain ⟨s3, hs3, hpc3, hcd3, hm3, hc3, hr3⟩ :=
    exec_ADDI s2 32 .x12 .x0 0#12 0#64 hpc2 (by rw [hcd2, hcd1, hcode]) rfl (by decide) (by decide) (by simp)
  obtain ⟨s4, hs4, hpc4, _, hm4, hc4, hr4⟩ := do_step_ret (by
    have hf : s3.code s3.pc = some (encode (.JALR .x0 .x1 0#12)) := by
      rw [hcd3, hcd2, hcd1, hcode, hpc3]; exact fetch_at 33 (.JALR .x0 .x1 0#12) rfl (by decide)
    have hx1' : s3.getReg .x1 = HALT_ADDR := by simp [hr3, hr2, hr1, hx1]
    have hst := step_JALR s3 .x0 .x1 0#12 hf (by rw [hx1']; decide)
    rw [hx1'] at hst
    simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
  have hN : stepN 4 sr = some s4 := by
    have h12 := stepN_trans hs1 hs2
    have h123 := stepN_trans h12 hs3
    have h4' : stepN 1 s3 = some s4 := by rw [stepN_one]; exact hs4
    exact stepN_trans h123 h4'
  refine ⟨s4, hN, hpc4, by rw [hm4, hm3, hm2, hm1], ?_, ?_, ?_, ?_⟩
  · rw [hc4, hc3, hc2, hc1]; cases sr.cost; rfl
  · simp [hr4, hr3, hr2, hr1]
  · simp [hr4, hr3, hr2]
  · simp [hr4, hr3]

private theorem step_ok_epilogue (sr : MachineState) (idx : Nat) (effCnt : BitVec 12) (a0 : Word)
    (hpc : sr.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : sr.code = loadWords CODE_BASE candidateWords)
    (hx1 : sr.getReg .x1 = HALT_ADDR)
    (hx13 : sr.getReg .x13 = a0)
    (hI0 : candidateWords[idx]? = some (encode (.ADDI .x10 .x0 0#12)))
    (hI1 : candidateWords[idx + 1]? = some (encode (.ADDI .x11 .x13 0#12)))
    (hI2 : candidateWords[idx + 2]? = some (encode (.ADDI .x12 .x0 effCnt)))
    (hI3 : candidateWords[idx + 3]? = some (encode (.JALR .x0 .x1 0#12)))
    (hb : 4 * (idx + 3) < 2 ^ 64) :
    ∃ s', stepN 4 sr = some s' ∧ s'.pc = HALT_ADDR ∧ s'.mem = sr.mem ∧
      s'.cost = sr.cost + { alu := 3, mem := 0, branch := 1, mulDiv := 0 } ∧
      s'.getReg .x10 = 0#64 ∧ s'.getReg .x11 = a0 ∧
      s'.getReg .x12 = BitVec.signExtend 64 effCnt := by
  obtain ⟨s1, hs1, hpc1, hcd1, hm1, hc1, hr1⟩ :=
    exec_ADDI sr idx .x10 .x0 0#12 0#64 hpc hcode hI0 (by decide) (by omega) (by simp)
  obtain ⟨s2, hs2, hpc2, hcd2, hm2, hc2, hr2⟩ :=
    exec_ADDI s1 (idx + 1) .x11 .x13 0#12 a0 hpc1 (by rw [hcd1, hcode]) hI1 (by decide) (by omega) (by simp [hr1, hx13])
  obtain ⟨s3, hs3, hpc3, hcd3, hm3, hc3, hr3⟩ :=
    exec_ADDI s2 (idx + 2) .x12 .x0 effCnt (BitVec.signExtend 64 effCnt) hpc2 (by rw [hcd2, hcd1, hcode]) hI2 (by decide) (by omega) (by simp)
  obtain ⟨s4, hs4, hpc4, _, hm4, hc4, hr4⟩ := do_step_ret (by
    have hf : s3.code s3.pc = some (encode (.JALR .x0 .x1 0#12)) := by
      rw [hcd3, hcd2, hcd1, hcode, hpc3]; exact fetch_at (idx + 3) (.JALR .x0 .x1 0#12) hI3 (by omega)
    have hx1' : s3.getReg .x1 = HALT_ADDR := by simp [hr3, hr2, hr1, hx1]
    have hst := step_JALR s3 .x0 .x1 0#12 hf (by rw [hx1']; decide)
    rw [hx1'] at hst
    simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
  have hN : stepN 4 sr = some s4 := by
    have h12 := stepN_trans hs1 hs2
    have h123 := stepN_trans h12 hs3
    have h4' : stepN 1 s3 = some s4 := by rw [stepN_one]; exact hs4
    exact stepN_trans h123 h4'
  refine ⟨s4, hN, hpc4, by rw [hm4, hm3, hm2, hm1], ?_, ?_, ?_, ?_⟩
  · rw [hc4, hc3, hc2, hc1]; cases sr.cost; rfl
  · simp [hr4, hr3, hr2, hr1]
  · simp [hr4, hr3, hr2]
  · simp [hr4, hr3]

private theorem step_load_copy_pair (s : MachineState) (idx : Nat) (rd : Reg) (off : BitVec 12) (v : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hx10 : s.getReg .x10 = IN_BASE)
    (hx16 : s.getReg .x16 = OUT_BASE)
    (hrd_ne0 : rd ≠ .x0) (hrd_ne16 : rd ≠ .x16)
    (hLD : candidateWords[idx]? = some (encode (.LD rd .x10 off)))
    (hSD : candidateWords[idx + 1]? = some (encode (.SD .x16 rd off)))
    (hb : 4 * (idx + 2) < 2 ^ 64)
    (hInValid : isValidAlignedAddr (IN_BASE + BitVec.signExtend 64 off) 8 = true)
    (hOutValid : isValidAlignedAddr (OUT_BASE + BitVec.signExtend 64 off) 8 = true)
    (hVal : readDword s.mem (IN_BASE + BitVec.signExtend 64 off) = v) :
    ∃ s', stepN 2 s = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)) ∧
      s'.code = s.code ∧
      s'.mem = writeDword s.mem (OUT_BASE + BitVec.signExtend 64 off) v ∧
      s'.cost = s.cost + { mem := 2 } ∧
      (∀ r, s'.getReg r = if r = rd then v else s.getReg r) := by
  obtain ⟨s1, hs1, hpc1, hcd1, hm1, hc1, hr1⟩ := do_step_reg (by
    have hf : s.code s.pc = some (encode (.LD rd .x10 off)) := by
      rw [hcode, hpc]; exact fetch_at idx (.LD rd .x10 off) hLD (by omega)
    have hst := step_LD s rd .x10 off hf (by rw [hx10]; exact hInValid)
    rw [hpc, hx10, hVal, pc_inc idx (by omega)] at hst; exact hst) hrd_ne0
  obtain ⟨s2, hs2, hpc2, hcd2, hm2, hc2, hr2⟩ := do_step_mem (by
    have hf : s1.code s1.pc = some (encode (.SD .x16 rd off)) := by
      rw [hcd1, hcode, hpc1]; exact fetch_at (idx + 1) (.SD .x16 rd off) hSD (by omega)
    have hx16' : s1.getReg .x16 = OUT_BASE := by simp [hr1, hrd_ne16.symm, hx16]
    have hrd' : s1.getReg rd = v := by simp [hr1]
    have hst := step_SD s1 .x16 rd off hf (by rw [hx16']; exact hOutValid)
    rw [hpc1, hx16', hrd', hm1, pc_inc (idx + 1) hb] at hst; exact hst)
  refine ⟨s2, ?_, hpc2, by rw [hcd2, hcd1], hm2, ?_, fun r => by rw [hr2, hr1]⟩
  · rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2]; rfl
  · rw [hc2, hc1]; cases s.cost; rfl

private theorem step_prologue
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 cmd a0 a1 a2 : Word)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst)
    (ha0ne : a0 ≠ 0#64) :
    let st := [s0, s1, s2, s3, s4, s5, s6, s7, s8]
    let m0 := initMachineStateAtFrame standardFrame candidateWords st cmd a0 a1 a2 entropyTape seedOpstTape
    ∃ sp, stepN 19 m0 = some sp ∧
      sp.pc = CODE_BASE + BitVec.ofNat 64 (4 * 19) ∧
      sp.code = loadWords CODE_BASE candidateWords ∧
      sp.cost = { alu := 0, mem := 18, branch := 1, mulDiv := 0 } ∧
      OutSlots sp.mem st ∧
      sp.getReg .x1 = HALT_ADDR ∧ sp.getReg .x5 = s0 ∧ sp.getReg .x6 = s1 ∧
      sp.getReg .x7 = s2 ∧ sp.getReg .x12 = cmd ∧ sp.getReg .x13 = a0 ∧
      sp.getReg .x14 = a1 ∧ sp.getReg .x15 = a2 ∧ sp.getReg .x16 = OUT_BASE ∧
      sp.getReg .x17 = EFFECT_BASE ∧ sp.getReg .x18 = s3 ∧ sp.getReg .x19 = s4 ∧
      sp.getReg .x20 = s5 ∧ sp.getReg .x21 = s6 ∧ sp.getReg .x22 = s7 ∧ sp.getReg .x23 = s8 := by
  intro st m0
  have hIn : ∀ k (hk : k < 9), readDword (initMemWords IN_BASE st) (IN_BASE + BitVec.ofNat 64 (8 * k)) = st[k]'hk := by
    intro k hk
    exact readDword_initMemWords IN_BASE st k hk (by simp [st])
  have hcode0 : m0.code = loadWords CODE_BASE candidateWords := rfl
  have hpc0 : m0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 0) := by change CODE_BASE = CODE_BASE + 0#64; simp
  have hmem0 : m0.mem = initMemWords IN_BASE st := rfl
  -- Pair 0 (idx 0): s0 -> x5, OUT[0]
  obtain ⟨p1, hp1, hpc1, hcd1, hm1, hc1, hr1⟩ :=
    step_load_copy_pair m0 0 .x5 0#12 s0 hpc0 hcode0 rfl rfl (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
      (by rw [hmem0]; exact hIn 0 (by decide))
  -- Pair 1 (idx 2): s1 -> x6, OUT[8]
  obtain ⟨p2, hp2, hpc2, hcd2, hm2, hc2, hr2⟩ :=
    step_load_copy_pair p1 2 .x6 8#12 s1 hpc1 (by rw [hcd1, hcode0]) (by simp [hr1]; rfl) (by simp [hr1]; rfl) (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
      (by rw [hm1, hmem0, show BitVec.signExtend 64 8#12 = 8#64 by decide, show BitVec.signExtend 64 0#12 = 0#64 by decide,
              readDword_writeDword_in_disj_out _ 8#64 0#64 _ (by decide) (by decide)]; exact hIn 1 (by decide))
  -- Pair 2 (idx 4): s2 -> x7, OUT[16]
  obtain ⟨p3, hp3, hpc3, hcd3, hm3, hc3, hr3⟩ :=
    step_load_copy_pair p2 4 .x7 16#12 s2 hpc2 (by rw [hcd2, hcd1, hcode0]) (by simp [hr2, hr1]; rfl) (by simp [hr2, hr1]; rfl) (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
      (by rw [hm2, hm1, hmem0, show BitVec.signExtend 64 16#12 = 16#64 by decide, show BitVec.signExtend 64 8#12 = 8#64 by decide, show BitVec.signExtend 64 0#12 = 0#64 by decide,
              readDword_writeDword_in_disj_out _ 16#64 8#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 16#64 0#64 _ (by decide) (by decide)]; exact hIn 2 (by decide))
  -- Pair 3 (idx 6): s3 -> x18, OUT[24]
  obtain ⟨p4, hp4, hpc4, hcd4, hm4, hc4, hr4⟩ :=
    step_load_copy_pair p3 6 .x18 24#12 s3 hpc3 (by rw [hcd3, hcd2, hcd1, hcode0]) (by simp [hr3, hr2, hr1]; rfl) (by simp [hr3, hr2, hr1]; rfl) (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
      (by rw [hm3, hm2, hm1, hmem0, show BitVec.signExtend 64 24#12 = 24#64 by decide, show BitVec.signExtend 64 16#12 = 16#64 by decide, show BitVec.signExtend 64 8#12 = 8#64 by decide, show BitVec.signExtend 64 0#12 = 0#64 by decide,
              readDword_writeDword_in_disj_out _ 24#64 16#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 24#64 8#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 24#64 0#64 _ (by decide) (by decide)]; exact hIn 3 (by decide))
  -- Pair 4 (idx 8): s4 -> x19, OUT[32]
  obtain ⟨p5, hp5, hpc5, hcd5, hm5, hc5, hr5⟩ :=
    step_load_copy_pair p4 8 .x19 32#12 s4 hpc4 (by rw [hcd4, hcd3, hcd2, hcd1, hcode0]) (by simp [hr4, hr3, hr2, hr1]; rfl) (by simp [hr4, hr3, hr2, hr1]; rfl) (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
      (by rw [hm4, hm3, hm2, hm1, hmem0, show BitVec.signExtend 64 32#12 = 32#64 by decide, show BitVec.signExtend 64 24#12 = 24#64 by decide, show BitVec.signExtend 64 16#12 = 16#64 by decide, show BitVec.signExtend 64 8#12 = 8#64 by decide, show BitVec.signExtend 64 0#12 = 0#64 by decide,
              readDword_writeDword_in_disj_out _ 32#64 24#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 32#64 16#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 32#64 8#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 32#64 0#64 _ (by decide) (by decide)]; exact hIn 4 (by decide))
  -- Pair 5 (idx 10): s5 -> x20, OUT[40]
  obtain ⟨p6, hp6, hpc6, hcd6, hm6, hc6, hr6⟩ :=
    step_load_copy_pair p5 10 .x20 40#12 s5 hpc5 (by rw [hcd5, hcd4, hcd3, hcd2, hcd1, hcode0]) (by simp [hr5, hr4, hr3, hr2, hr1]; rfl) (by simp [hr5, hr4, hr3, hr2, hr1]; rfl) (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
      (by rw [hm5, hm4, hm3, hm2, hm1, hmem0, show BitVec.signExtend 64 40#12 = 40#64 by decide, show BitVec.signExtend 64 32#12 = 32#64 by decide, show BitVec.signExtend 64 24#12 = 24#64 by decide, show BitVec.signExtend 64 16#12 = 16#64 by decide, show BitVec.signExtend 64 8#12 = 8#64 by decide, show BitVec.signExtend 64 0#12 = 0#64 by decide,
              readDword_writeDword_in_disj_out _ 40#64 32#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 40#64 24#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 40#64 16#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 40#64 8#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 40#64 0#64 _ (by decide) (by decide)]; exact hIn 5 (by decide))
  -- Pair 6 (idx 12): s6 -> x21, OUT[48]
  obtain ⟨p7, hp7, hpc7, hcd7, hm7, hc7, hr7⟩ :=
    step_load_copy_pair p6 12 .x21 48#12 s6 hpc6 (by rw [hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcode0]) (by simp [hr6, hr5, hr4, hr3, hr2, hr1]; rfl) (by simp [hr6, hr5, hr4, hr3, hr2, hr1]; rfl) (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
      (by rw [hm6, hm5, hm4, hm3, hm2, hm1, hmem0, show BitVec.signExtend 64 48#12 = 48#64 by decide, show BitVec.signExtend 64 40#12 = 40#64 by decide, show BitVec.signExtend 64 32#12 = 32#64 by decide, show BitVec.signExtend 64 24#12 = 24#64 by decide, show BitVec.signExtend 64 16#12 = 16#64 by decide, show BitVec.signExtend 64 8#12 = 8#64 by decide, show BitVec.signExtend 64 0#12 = 0#64 by decide,
              readDword_writeDword_in_disj_out _ 48#64 40#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 48#64 32#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 48#64 24#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 48#64 16#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 48#64 8#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 48#64 0#64 _ (by decide) (by decide)]; exact hIn 6 (by decide))
  -- Pair 7 (idx 14): s7 -> x22, OUT[56]
  obtain ⟨p8, hp8, hpc8, hcd8, hm8, hc8, hr8⟩ :=
    step_load_copy_pair p7 14 .x22 56#12 s7 hpc7 (by rw [hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcode0]) (by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl) (by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl) (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
      (by rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1, hmem0, show BitVec.signExtend 64 56#12 = 56#64 by decide, show BitVec.signExtend 64 48#12 = 48#64 by decide, show BitVec.signExtend 64 40#12 = 40#64 by decide, show BitVec.signExtend 64 32#12 = 32#64 by decide, show BitVec.signExtend 64 24#12 = 24#64 by decide, show BitVec.signExtend 64 16#12 = 16#64 by decide, show BitVec.signExtend 64 8#12 = 8#64 by decide, show BitVec.signExtend 64 0#12 = 0#64 by decide,
              readDword_writeDword_in_disj_out _ 56#64 48#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 56#64 40#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 56#64 32#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 56#64 24#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 56#64 16#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 56#64 8#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 56#64 0#64 _ (by decide) (by decide)]; exact hIn 7 (by decide))
  -- Pair 8 (idx 16): s8 -> x23, OUT[64]
  obtain ⟨p9, hp9, hpc9, hcd9, hm9, hc9, hr9⟩ :=
    step_load_copy_pair p8 16 .x23 64#12 s8 hpc8 (by rw [hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcode0]) (by simp [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl) (by simp [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl) (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
      (by rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hmem0, show BitVec.signExtend 64 64#12 = 64#64 by decide, show BitVec.signExtend 64 56#12 = 56#64 by decide, show BitVec.signExtend 64 48#12 = 48#64 by decide, show BitVec.signExtend 64 40#12 = 40#64 by decide, show BitVec.signExtend 64 32#12 = 32#64 by decide, show BitVec.signExtend 64 24#12 = 24#64 by decide, show BitVec.signExtend 64 16#12 = 16#64 by decide, show BitVec.signExtend 64 8#12 = 8#64 by decide, show BitVec.signExtend 64 0#12 = 0#64 by decide,
              readDword_writeDword_in_disj_out _ 64#64 56#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 64#64 48#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 64#64 40#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 64#64 32#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 64#64 24#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 64#64 16#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 64#64 8#64 _ (by decide) (by decide),
              readDword_writeDword_in_disj_out _ 64#64 0#64 _ (by decide) (by decide)]; exact hIn 8 (by decide))
  -- Build OutSlots p9.mem st via outSlots_set!
  have hOut9 : OutSlots p9.mem st := by
    have hbase : OutSlots m0.mem (readOutWordsAt standardFrame.outBase m0.mem 9) := rfl
    have h0 := outSlots_set m0.mem _ 0 s0 (by decide) hbase
    have h1 := outSlots_set _ _ 1 s1 (by decide) h0
    have h2 := outSlots_set _ _ 2 s2 (by decide) h1
    have h3 := outSlots_set _ _ 3 s3 (by decide) h2
    have h4 := outSlots_set _ _ 4 s4 (by decide) h3
    have h5 := outSlots_set _ _ 5 s5 (by decide) h4
    have h6 := outSlots_set _ _ 6 s6 (by decide) h5
    have h7 := outSlots_set _ _ 7 s7 (by decide) h6
    have h8 := outSlots_set _ _ 8 s8 (by decide) h7
    rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
    have hList : (((((((((readOutWordsAt standardFrame.outBase m0.mem 9).set 0 s0).set 1 s1).set 2 s2).set 3 s3).set 4 s4).set 5 s5).set 6 s6).set 7 s7).set 8 s8 = st := by
      simp [readOutWordsAt, List.range, List.range.loop, st]
    rw [← hList]
    simpa [show BitVec.signExtend 64 0#12 = BitVec.ofNat 64 (8 * 0) by decide,
           show BitVec.signExtend 64 8#12 = BitVec.ofNat 64 (8 * 1) by decide,
           show BitVec.signExtend 64 16#12 = BitVec.ofNat 64 (8 * 2) by decide,
           show BitVec.signExtend 64 24#12 = BitVec.ofNat 64 (8 * 3) by decide,
           show BitVec.signExtend 64 32#12 = BitVec.ofNat 64 (8 * 4) by decide,
           show BitVec.signExtend 64 40#12 = BitVec.ofNat 64 (8 * 5) by decide,
           show BitVec.signExtend 64 48#12 = BitVec.ofNat 64 (8 * 6) by decide,
           show BitVec.signExtend 64 56#12 = BitVec.ofNat 64 (8 * 7) by decide,
           show BitVec.signExtend 64 64#12 = BitVec.ofNat 64 (8 * 8) by decide] using h8
  -- Inst 18: BEQ x13, x0, 48 (not taken since a0 != 0)
  have hcode9 : p9.code = loadWords CODE_BASE candidateWords := by
    rw [hcd9, hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcode0]
  obtain ⟨sp, hsp, hpc19, hcd19, hm19, hc19, hr19⟩ :=
    exec_BEQ_not p9 18 .x13 .x0 (BitVec.ofInt 13 48) hpc9 hcode9 rfl (by decide) (by decide)
      (by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact ha0ne)
  have hN : stepN 19 m0 = some sp := by
    exact stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hp1 hp2) hp3) hp4) hp5) hp6) hp7) hp8) hp9) hsp
  have hCost : sp.cost = { alu := 0, mem := 18, branch := 1, mulDiv := 0 } := by
    rw [hc19, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1]; rfl
  refine ⟨sp, hN, hpc19, by rw [hcd19, hcode9], hCost, by rw [hm19]; exact hOut9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp [hr19, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; try rfl

/-! ### 5. Effect Memory Builders (1, 2, or 3 Effects) -/

private theorem exec_eff1 (s : MachineState) (idx : Nat) (rArg0 : Reg)
    (ws : List Word) (vArg0 : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hx17 : s.getReg .x17 = EFFECT_BASE)
    (hrArg : s.getReg rArg0 = vArg0)
    (hOut : OutSlots s.mem ws)
    (hI0 : candidateWords[idx]? = some (encode (.SD .x17 .x0 0#12)))
    (hI1 : candidateWords[idx + 1]? = some (encode (.SD .x17 rArg0 8#12)))
    (hI2 : candidateWords[idx + 2]? = some (encode (.SD .x17 .x0 16#12)))
    (hI3 : candidateWords[idx + 3]? = some (encode (.SD .x17 .x0 24#12)))
    (hb : 4 * (idx + 4) < 2 ^ 64) :
    ∃ s', stepN 4 s = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 4)) ∧
      s'.code = s.code ∧ OutSlots s'.mem ws ∧
      readEffectsAt standardFrame.effectBase s'.mem 1 =
        [{ tag := 0#64, arg0 := vArg0, arg1 := 0#64, arg2 := 0#64 }] ∧
      s'.cost = s.cost + { mem := 4 } ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  obtain ⟨e1, he1, hpc1, hcd1, hm1, ho1, hc1, hr1⟩ :=
    exec_SD_eff s idx .x0 0#12 ws 0#64 0#64 hpc hcode hx17 (by simp) hI0 (by omega) (by decide) (by decide) (by decide) hOut
  obtain ⟨e2, he2, hpc2, hcd2, hm2, ho2, hc2, hr2⟩ :=
    exec_SD_eff e1 (idx + 1) rArg0 8#12 ws 8#64 vArg0 hpc1 (by rw [hcd1, hcode]) (by rw [hr1, hx17]) (by rw [hr1, hrArg]) hI1 (by omega) (by decide) (by decide) (by decide) ho1
  obtain ⟨e3, he3, hpc3, hcd3, hm3, ho3, hc3, hr3⟩ :=
    exec_SD_eff e2 (idx + 2) .x0 16#12 ws 16#64 0#64 hpc2 (by rw [hcd2, hcd1, hcode]) (by rw [hr2, hr1, hx17]) (by simp) hI2 (by omega) (by decide) (by decide) (by decide) ho2
  obtain ⟨e4, he4, hpc4, hcd4, hm4, ho4, hc4, hr4⟩ :=
    exec_SD_eff e3 (idx + 3) .x0 24#12 ws 24#64 0#64 hpc3 (by rw [hcd3, hcd2, hcd1, hcode]) (by rw [hr3, hr2, hr1, hx17]) (by simp) hI3 (by omega) (by decide) (by decide) (by decide) ho3
  have hEff : readEffectsAt standardFrame.effectBase e4.mem 1 =
      [{ tag := 0#64, arg0 := vArg0, arg1 := 0#64, arg2 := 0#64 }] := by
    change [EffectRecord.mk (readDword e4.mem (EFFECT_BASE + 0#64))
              (readDword e4.mem (EFFECT_BASE + 8#64))
              (readDword e4.mem (EFFECT_BASE + 16#64))
              (readDword e4.mem (EFFECT_BASE + 24#64))] = _
    rw [hm4, hm3, hm2, hm1]
    have r0 : readDword (writeDword (writeDword (writeDword (writeDword s.mem (EFFECT_BASE + 0#64) 0#64) (EFFECT_BASE + 8#64) vArg0) (EFFECT_BASE + 16#64) 0#64) (EFFECT_BASE + 24#64) 0#64) (EFFECT_BASE + 0#64) = 0#64 := by
      rw [effSlot_read_write_disj _ 24#64 0#64 _ (by decide) (by decide) (by decide),
          effSlot_read_write_disj _ 16#64 0#64 _ (by decide) (by decide) (by decide),
          effSlot_read_write_disj _ 8#64 0#64 _ (by decide) (by decide) (by decide),
          readDword_writeDword_same]
    have r1 : readDword (writeDword (writeDword (writeDword (writeDword s.mem (EFFECT_BASE + 0#64) 0#64) (EFFECT_BASE + 8#64) vArg0) (EFFECT_BASE + 16#64) 0#64) (EFFECT_BASE + 24#64) 0#64) (EFFECT_BASE + 8#64) = vArg0 := by
      rw [effSlot_read_write_disj _ 24#64 8#64 _ (by decide) (by decide) (by decide),
          effSlot_read_write_disj _ 16#64 8#64 _ (by decide) (by decide) (by decide),
          readDword_writeDword_same]
    have r2 : readDword (writeDword (writeDword (writeDword (writeDword s.mem (EFFECT_BASE + 0#64) 0#64) (EFFECT_BASE + 8#64) vArg0) (EFFECT_BASE + 16#64) 0#64) (EFFECT_BASE + 24#64) 0#64) (EFFECT_BASE + 16#64) = 0#64 := by
      rw [effSlot_read_write_disj _ 24#64 16#64 _ (by decide) (by decide) (by decide),
          readDword_writeDword_same]
    have r3 : readDword (writeDword (writeDword (writeDword (writeDword s.mem (EFFECT_BASE + 0#64) 0#64) (EFFECT_BASE + 8#64) vArg0) (EFFECT_BASE + 16#64) 0#64) (EFFECT_BASE + 24#64) 0#64) (EFFECT_BASE + 24#64) = 0#64 :=
      readDword_writeDword_same _ _ _
    rw [r0, r1, r2, r3]
  refine ⟨e4, stepN_trans (stepN_trans (stepN_trans he1 he2) he3) he4, hpc4,
    by rw [hcd4, hcd3, hcd2, hcd1], ho4, hEff, ?_, fun r => by rw [hr4, hr3, hr2, hr1]⟩
  rw [hc4, hc3, hc2, hc1]; cases s.cost; rfl

private theorem exec_eff2 (s : MachineState) (idx : Nat) (ws : List Word) (a0 : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hx17 : s.getReg .x17 = EFFECT_BASE)
    (hx13 : s.getReg .x13 = a0)
    (hx28 : s.getReg .x28 = 1#64)
    (hOut : OutSlots s.mem ws)
    (hI0 : candidateWords[idx]? = some (encode (.SD .x17 .x0 0#12)))
    (hI1 : candidateWords[idx + 1]? = some (encode (.SD .x17 .x13 8#12)))
    (hI2 : candidateWords[idx + 2]? = some (encode (.SD .x17 .x0 16#12)))
    (hI3 : candidateWords[idx + 3]? = some (encode (.SD .x17 .x0 24#12)))
    (hI4 : candidateWords[idx + 4]? = some (encode (.SD .x17 .x28 32#12)))
    (hI5 : candidateWords[idx + 5]? = some (encode (.SD .x17 .x13 40#12)))
    (hI6 : candidateWords[idx + 6]? = some (encode (.SD .x17 .x0 48#12)))
    (hI7 : candidateWords[idx + 7]? = some (encode (.SD .x17 .x0 56#12)))
    (hb : 4 * (idx + 8) < 2 ^ 64) :
    ∃ s', stepN 8 s = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 8)) ∧
      s'.code = s.code ∧ OutSlots s'.mem ws ∧
      readEffectsAt standardFrame.effectBase s'.mem 2 =
        [ { tag := 0#64, arg0 := a0, arg1 := 0#64, arg2 := 0#64 }
        , { tag := 1#64, arg0 := a0, arg1 := 0#64, arg2 := 0#64 } ] ∧
      s'.cost = s.cost + { mem := 8 } ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  obtain ⟨e4, he4, hpc4, hcd4, ho4, hEff1, hc4, hr4⟩ :=
    exec_eff1 s idx .x13 ws a0 hpc hcode hx17 hx13 hOut hI0 hI1 hI2 hI3 (by omega)
  obtain ⟨e5, he5, hpc5, hcd5, hm5, ho5, hc5, hr5⟩ :=
    exec_SD_eff e4 (idx + 4) .x28 32#12 ws 32#64 1#64 hpc4 (by rw [hcd4, hcode]) (by rw [hr4, hx17]) (by rw [hr4, hx28]) hI4 (by omega) (by decide) (by decide) (by decide) ho4
  obtain ⟨e6, he6, hpc6, hcd6, hm6, ho6, hc6, hr6⟩ :=
    exec_SD_eff e5 (idx + 5) .x13 40#12 ws 40#64 a0 hpc5 (by rw [hcd5, hcd4, hcode]) (by rw [hr5, hr4, hx17]) (by rw [hr5, hr4, hx13]) hI5 (by omega) (by decide) (by decide) (by decide) ho5
  obtain ⟨e7, he7, hpc7, hcd7, hm7, ho7, hc7, hr7⟩ :=
    exec_SD_eff e6 (idx + 6) .x0 48#12 ws 48#64 0#64 hpc6 (by rw [hcd6, hcd5, hcd4, hcode]) (by rw [hr6, hr5, hr4, hx17]) (by simp) hI6 (by omega) (by decide) (by decide) (by decide) ho6
  obtain ⟨e8, he8, hpc8, hcd8, hm8, ho8, hc8, hr8⟩ :=
    exec_SD_eff e7 (idx + 7) .x0 56#12 ws 56#64 0#64 hpc7 (by rw [hcd7, hcd6, hcd5, hcd4, hcode]) (by rw [hr7, hr6, hr5, hr4, hx17]) (by simp) hI7 (by omega) (by decide) (by decide) (by decide) ho7
  have hEff2 : readEffectsAt standardFrame.effectBase e8.mem 2 =
      [ { tag := 0#64, arg0 := a0, arg1 := 0#64, arg2 := 0#64 }
      , { tag := 1#64, arg0 := a0, arg1 := 0#64, arg2 := 0#64 } ] := by
    have h0_eq : readEffectAt standardFrame.effectBase e4.mem 0 = { tag := 0#64, arg0 := a0, arg1 := 0#64, arg2 := 0#64 } := by
      have := congrArg List.head? hEff1; simpa [readEffectsAt] using this
    have hPres : ∀ off : Word, off.toNat ≤ 24 → readDword e8.mem (EFFECT_BASE + off) = readDword e4.mem (EFFECT_BASE + off) := by
      intro off hoff
      rw [hm8, hm7, hm6, hm5,
          effSlot_read_write_disj _ 56#64 off _ (by decide) (by omega) (Or.inr (by change off.toNat + 8 ≤ 56; omega)),
          effSlot_read_write_disj _ 48#64 off _ (by decide) (by omega) (Or.inr (by change off.toNat + 8 ≤ 48; omega)),
          effSlot_read_write_disj _ 40#64 off _ (by decide) (by omega) (Or.inr (by change off.toNat + 8 ≤ 40; omega)),
          effSlot_read_write_disj _ 32#64 off _ (by decide) (by omega) (Or.inr (by change off.toNat + 8 ≤ 32; omega))]
    have hRec0 : readEffectAt standardFrame.effectBase e8.mem 0 = { tag := 0#64, arg0 := a0, arg1 := 0#64, arg2 := 0#64 } := by
      rw [← h0_eq]
      change EffectRecord.mk (readDword e8.mem (EFFECT_BASE + 0#64)) (readDword e8.mem (EFFECT_BASE + 8#64))
          (readDword e8.mem (EFFECT_BASE + 16#64)) (readDword e8.mem (EFFECT_BASE + 24#64)) =
        EffectRecord.mk (readDword e4.mem (EFFECT_BASE + 0#64)) (readDword e4.mem (EFFECT_BASE + 8#64))
          (readDword e4.mem (EFFECT_BASE + 16#64)) (readDword e4.mem (EFFECT_BASE + 24#64))
      rw [hPres 0#64 (by decide), hPres 8#64 (by decide), hPres 16#64 (by decide), hPres 24#64 (by decide)]
    have hRec1 : readEffectAt standardFrame.effectBase e8.mem 1 = { tag := 1#64, arg0 := a0, arg1 := 0#64, arg2 := 0#64 } := by
      change EffectRecord.mk (readDword e8.mem (EFFECT_BASE + 32#64)) (readDword e8.mem (EFFECT_BASE + 40#64))
          (readDword e8.mem (EFFECT_BASE + 48#64)) (readDword e8.mem (EFFECT_BASE + 56#64)) = _
      rw [hm8, hm7, hm6, hm5]
      have r4 : readDword (writeDword (writeDword (writeDword (writeDword e4.mem (EFFECT_BASE + 32#64) 1#64) (EFFECT_BASE + 40#64) a0) (EFFECT_BASE + 48#64) 0#64) (EFFECT_BASE + 56#64) 0#64) (EFFECT_BASE + 32#64) = 1#64 := by
        rw [effSlot_read_write_disj _ 56#64 32#64 _ (by decide) (by decide) (by decide),
            effSlot_read_write_disj _ 48#64 32#64 _ (by decide) (by decide) (by decide),
            effSlot_read_write_disj _ 40#64 32#64 _ (by decide) (by decide) (by decide), readDword_writeDword_same]
      have r5 : readDword (writeDword (writeDword (writeDword (writeDword e4.mem (EFFECT_BASE + 32#64) 1#64) (EFFECT_BASE + 40#64) a0) (EFFECT_BASE + 48#64) 0#64) (EFFECT_BASE + 56#64) 0#64) (EFFECT_BASE + 40#64) = a0 := by
        rw [effSlot_read_write_disj _ 56#64 40#64 _ (by decide) (by decide) (by decide),
            effSlot_read_write_disj _ 48#64 40#64 _ (by decide) (by decide) (by decide), readDword_writeDword_same]
      have r6 : readDword (writeDword (writeDword (writeDword (writeDword e4.mem (EFFECT_BASE + 32#64) 1#64) (EFFECT_BASE + 40#64) a0) (EFFECT_BASE + 48#64) 0#64) (EFFECT_BASE + 56#64) 0#64) (EFFECT_BASE + 48#64) = 0#64 := by
        rw [effSlot_read_write_disj _ 56#64 48#64 _ (by decide) (by decide) (by decide), readDword_writeDword_same]
      have r7 : readDword (writeDword (writeDword (writeDword (writeDword e4.mem (EFFECT_BASE + 32#64) 1#64) (EFFECT_BASE + 40#64) a0) (EFFECT_BASE + 48#64) 0#64) (EFFECT_BASE + 56#64) 0#64) (EFFECT_BASE + 56#64) = 0#64 :=
        readDword_writeDword_same _ _ _
      rw [r4, r5, r6, r7]
    change [readEffectAt standardFrame.effectBase e8.mem 0, readEffectAt standardFrame.effectBase e8.mem 1] = _
    rw [hRec0, hRec1]
  refine ⟨e8, stepN_trans (stepN_trans (stepN_trans (stepN_trans he4 he5) he6) he7) he8, hpc8,
    by rw [hcd8, hcd7, hcd6, hcd5, hcd4], ho8, hEff2, ?_, fun r => by rw [hr8, hr7, hr6, hr5, hr4]⟩
  rw [hc8, hc7, hc6, hc5, hc4]; cases s.cost; rfl

/-! ### 6. Shared Reject Goal Closer -/

private theorem close_reject_goal
    (t : CanonTransition) (_ht : canonicalBehavior = .transition t)
    (htS : t.states.length = 9) (_htH : t.handlers.length = 6)
    (hEnvEq : ∀ s0 s1 s2 s3 s4 s5 s6 s7 s8 : Word,
      wordsToStateEnv t.states [s0, s1, s2, s3, s4, s5, s6, s7, s8] = mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 : Word)
    (hIdx : Nat) (hh : hIdx < t.handlers.length)
    (hParLen : (t.handlers[hIdx]'hh).params.length ≤ 3)
    (m0 sr : MachineState) (nPre : Nat)
    (hPre : stepN nPre m0 = some sr)
    (hpc : sr.pc = CODE_BASE + BitVec.ofNat 64 (4 * 30))
    (hcode : sr.code = loadWords CODE_BASE candidateWords)
    (hx1 : sr.getReg .x1 = HALT_ADDR)
    (hOut : OutSlots sr.mem [s0, s1, s2, s3, s4, s5, s6, s7, s8])
    (hCost : (sr.cost + { alu := 3, mem := 0, branch := 1, mulDiv := 0 }).le (candidateCostBound.eval 9))
    (hInv : (toTransitionContract (.transition t)).inv (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8))
    (hNotAcc : ∀ pEnv,
      let h := t.handlers[hIdx]'hh
      bindParams h.params (([a0, a1, a2].take h.params.length).map wordToCanonVal) = some pEnv →
      ¬ evalProp (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8) (pEnv ++ mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8) (mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8) h.accept) :
    let h := t.handlers[hIdx]'hh
    let sEnv := wordsToStateEnv t.states [s0, s1, s2, s3, s4, s5, s6, s7, s8]
    let args := ([a0, a1, a2].take h.params.length).map wordToCanonVal
    ∃ steps s' effs,
      stepN steps m0 = some s' ∧
      s'.pc = standardFrame.haltAddr ∧
      s'.cost.le (candidateCostBound.eval t.states.length) ∧
      (s'.getReg .x12).toNat ≤ CANON_MAX_EFFECTS_PER_STEP ∧
      let postWords := readOutWordsAt standardFrame.outBase s'.mem t.states.length
      let sEnv' := wordsToStateEnv t.states postWords
      let out : Outcome CanonVal CanonVal :=
        if s'.getReg .x10 == 0#64 then .ok (wordToCanonVal (s'.getReg .x11))
        else .reject (wordToCanonVal (s'.getReg .x11))
      rv64EffectsToCanon? h.emits (readEffectsAt standardFrame.effectBase s'.mem (s'.getReg .x12).toNat) = some effs ∧
      (toTransitionContract (.transition t)).inv sEnv' ∧
      (toTransitionContract (.transition t)).step sEnv (h.name, args) sEnv' out effs := by
  intro h sEnv args
  obtain ⟨sf, hsf, hpcF, hmF, hcF, hx10F, hx11F, hx12F⟩ := step_reject sr hpc hcode hx1
  have hPost : readOutWordsAt standardFrame.outBase sf.mem t.states.length = [s0, s1, s2, s3, s4, s5, s6, s7, s8] := by
    rw [htS, hmF]; exact hOut
  have hEnvCur : sEnv = mkEnv s0 s1 s2 s3 s4 s5 s6 s7 s8 := hEnvEq s0 s1 s2 s3 s4 s5 s6 s7 s8
  refine ⟨nPre + 4, sf, [], stepN_trans hPre hsf, hpcF, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htS, hcF]; exact hCost
  · rw [hx12F]; decide
  · simp [hx12F, readEffectsAt, rv64EffectsToCanon?]
  · rw [hPost, hEnvEq]; exact hInv
  · rw [hPost]
    have hx10False : (sf.getReg .x10 == 0#64) = false := by rw [hx10F]; decide
    simp only [hx10False, Bool.false_eq_true, ↓reduceIte]
    have hBind : ∃ pEnv, bindParams h.params args = some pEnv :=
      ⟨(h.params.zip args).map (fun (p, v) => (p.name, v)), by
        simp [bindParams, args, List.length_take]; dsimp only [h]; omega⟩
    rcases hBind with ⟨pEnv, hpEnv⟩
    refine ⟨h, List.getElem_mem hh, rfl, pEnv, hpEnv, fun sf' _ _ => rfl, ?_, rfl, rfl⟩
    rw [hEnvCur]
    exact hNotAcc pEnv hpEnv

/-! ### 7. Constitutional Admission Theorems (`TotalCorrectRv64`, `WithinBudgetRv64`, `NonVacuous`) -/

private theorem candidateWords_length : candidateWords.length = 132 := by decide +kernel

theorem candidate_total_correct :
  WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by rw [candidateWords_length]; decide, by decide, by decide, ?_, ?_⟩
  · intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · refine ⟨by decide, by decide, by decide⟩
  · intro st hIdx hh a0 a1 a2 entropyTape seedOpstTape
    dsimp only
    intro hStLen hInv hDom
    rcases st with _ | ⟨s0, st1⟩; · simp at hStLen
    rcases st1 with _ | ⟨s1, st2⟩; · simp at hStLen
    rcases st2 with _ | ⟨s2, st3⟩; · simp at hStLen
    rcases st3 with _ | ⟨s3, st4⟩; · simp at hStLen
    rcases st4 with _ | ⟨s4, st5⟩; · simp at hStLen
    rcases st5 with _ | ⟨s5, st6⟩; · simp at hStLen
    rcases st6 with _ | ⟨s6, st7⟩; · simp at hStLen
    rcases st7 with _ | ⟨s7, st8⟩; · simp at hStLen
    rcases st8 with _ | ⟨s8, st9⟩; · simp at hStLen
    cases st9 with
    | cons _ _ => simp at hStLen
    | nil =>
      have hh6 : hIdx < 6 := by simpa [canonicalBehavior] using hh
      have hWInv : WorkerInv s0 s1 s2 s3 s4 s5 s6 s7 s8 := inv_extract s0 s1 s2 s3 s4 s5 s6 s7 s8 hInv
      let stW : List Word := [s0, s1, s2, s3, s4, s5, s6, s7, s8]
      let m0 := initMachineStateAtFrame standardFrame candidateWords stW (BitVec.ofNat 64 hIdx) a0 a1 a2 entropyTape seedOpstTape
      -- Helper: every handler's `dom` implies `a0 ≠ 0#64` (and for h0/h1, `a1.toNat < 64`).
      have hA0ne : a0 ≠ 0#64 := by
        rcases hDom with ⟨h', hh', hName, pEnv, hpEnv, hDomE⟩
        rcases (show hIdx = 0 ∨ hIdx = 1 ∨ hIdx = 2 ∨ hIdx = 3 ∨ hIdx = 4 ∨ hIdx = 5 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl <;>
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'
          rcases hh' with rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp at hName)
          simp [bindParams, wordToCanonVal] at hpEnv
          subst hpEnv
          unfold evalProp at hDomE
          simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, envLookup, evalBinOp, u64InRange] at hDomE
          intro h0; subst h0; simp at hDomE
      obtain ⟨sp, hsp, hpcP, hcdP, hcP, hOutP, hx1P, hx5P, hx6P, hx7P, hx12P, hx13P, hx14P, hx15P, hx16P, hx17P, hx18P, hx19P, hx20P, hx21P, hx22P, hx23P⟩ :=
        step_prologue s0 s1 s2 s3 s4 s5 s6 s7 s8 (BitVec.ofNat 64 hIdx) a0 a1 a2 entropyTape seedOpstTape hA0ne
      -- Split across all 6 handlers!
      rcases (show hIdx = 0 ∨ hIdx = 1 ∨ hIdx = 2 ∨ hIdx = 3 ∨ hIdx = 4 ∨ hIdx = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · -- ==================== HANDLER 0: rmq_deliver ====================
        have hA1lt : a1.toNat < 64 := by
          rcases hDom with ⟨h', hh', hName, pEnv, hpEnv, hDomE⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'
          rcases hh' with rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp at hName)
          simp [bindParams, wordToCanonVal] at hpEnv; subst hpEnv
          unfold evalProp at hDomE
          simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, envLookup, evalBinOp, u64InRange] at hDomE
          exact hDomE.2
        -- Inst 19: BEQ x12, x0, -> 34 (taken)
        obtain ⟨d0, hd0, hpc0, hcd0, hm0, hc0, hr0⟩ :=
          exec_BEQ_taken sp 19 34 .x12 .x0 (BitVec.ofInt 13 60) hpcP hcdP rfl (by decide) (by decide) (by rw [hx12P]; rfl) (by decide) (by decide)
        -- Inst 34: ADDI x28, x0, 64
        obtain ⟨d1, hd1, hpc1, hcd1, hm1, hc1, hr1⟩ :=
          exec_ADDI d0 34 .x28 .x0 64#12 64#64 hpc0 (by rw [hcd0, hcdP]) rfl (by decide) (by decide) (by simp)
        -- Inst 35: BGEU x14, x28, -> 30 (not taken since a1 < 64)
        obtain ⟨d2, hd2, hpc2, hcd2, hm2, hc2, hr2⟩ :=
          exec_BGEU_not d1 35 .x14 .x28 (BitVec.ofInt 13 (-20)) hpc1 (by rw [hcd1, hcd0, hcdP]) rfl (by decide) (by decide)
            (by simp [hr1, hr0, hx14P]; exact hA1lt)
        -- Inst 36: BNE x20, x0, -> 30 (has_inflight != 0)
        by_cases hI0 : s5 = 0#64
        · obtain ⟨d3, hd3, hpc3, hcd3, hm3, hc3, hr3⟩ :=
            exec_BNE_not d2 36 .x20 .x0 (BitVec.ofInt 13 (-24)) hpc2 (by rw [hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide)
              (by simp [hr2, hr1, hr0, hx20P, hI0])
          -- Inst 37: BNE x7, x0, -> 30 (has_pending_ack != 0)
          by_cases hP0 : s2 = 0#64
          · obtain ⟨d4, hd4, hpc4, hcd4, hm4, hc4, hr4⟩ :=
              exec_BNE_not d3 37 .x7 .x0 (BitVec.ofInt 13 (-28)) hpc3 (by rw [hcd3, hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide)
                (by simp [hr3, hr2, hr1, hr0, hx7P, hP0])
            -- Inst 38: SRL x28, x5, x14; Inst 39: ANDI x28, x28, 1
            obtain ⟨d5, hd5, hpc5, hcd5, hm5, hc5, hr5⟩ :=
              exec_SRL d4 38 .x28 .x5 .x14 (s0 >>> a1.toNat) hpc4 (by rw [hcd4, hcd3, hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide)
                (by simp [hr4, hr3, hr2, hr1, hr0, hx5P, hx14P, Nat.mod_eq_of_lt hA1lt])
            obtain ⟨d6, hd6, hpc6, hcd6, hm6, hc6, hr6⟩ :=
              exec_ANDI d5 39 .x28 .x28 1#12 ((s0 >>> a1.toNat) &&& 1#64) hpc5 (by rw [hcd5, hcd4, hcd3, hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide)
                (by simp [hr5])
            -- Inst 40: BNE x28, x0, -> 30
            cases hbBit : bitOf s0 a1.toNat
            · -- ACCEPT! bit = false => ((s0 >>> a1) &&& 1) = 0
              have hBit0 : ((s0 >>> a1.toNat) &&& 1#64) = 0#64 := by rw [bit_and_1_cases s0 a1.toNat hA1lt, hbBit]; rfl
              obtain ⟨d7, hd7, hpc7, hcd7, hm7, hc7, hr7⟩ :=
                exec_BNE_not d6 40 .x28 .x0 (BitVec.ofInt 13 (-40)) hpc6 (by rw [hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide)
                  (by simp [hr6, hBit0])
              -- Inst 41: ADDI x28, x0, 1
              obtain ⟨d8, hd8, hpc8, hcd8, hm8, hc8, hr8⟩ :=
                exec_ADDI d7 41 .x28 .x0 1#12 1#64 hpc7 (by rw [hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide) (by simp)
              -- Insts 42..45: SD OUT[40]=1, OUT[48]=a0, OUT[56]=a1, OUT[64]=a2
              have hOutD8 : OutSlots d8.mem stW := by rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0]; exact hOutP
              have hcdD8 : d8.code = loadWords CODE_BASE candidateWords := by rw [hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcd0, hcdP]
              obtain ⟨d9, hd9, hpc9, hcd9, _, ho9, hc9, hr9⟩ :=
                exec_SD_out d8 42 5 .x28 40#12 stW 1#64 hpc8 hcdD8 (by simp [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx16P]) (by simp [hr8]) rfl (by decide) (by decide) (by decide) (by decide) hOutD8
              obtain ⟨d10, hd10, hpc10, hcd10, _, ho10, hc10, hr10⟩ :=
                exec_SD_out d9 43 6 .x13 48#12 _ a0 hpc9 (by rw [hcd9, hcdD8]) (by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx16P]) (by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx13P]) rfl (by decide) (by decide) (by decide) (by decide) ho9
              obtain ⟨d11, hd11, hpc11, hcd11, _, ho11, hc11, hr11⟩ :=
                exec_SD_out d10 44 7 .x14 56#12 _ a1 hpc10 (by rw [hcd10, hcd9, hcdD8]) (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx16P]) (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx14P]) rfl (by decide) (by decide) (by decide) (by decide) ho10
              obtain ⟨d12, hd12, hpc12, hcd12, _, ho12, hc12, hr12⟩ :=
                exec_SD_out d11 45 8 .x15 64#12 _ a2 hpc11 (by rw [hcd11, hcd10, hcd9, hcdD8]) (by simp [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx16P]) (by simp [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx15P]) rfl (by decide) (by decide) (by decide) (by decide) ho11
              have hOutPost : OutSlots d12.mem [s0, s1, s2, s3, s4, 1#64, a0, a1, a2] := by simpa [stW] using ho12
              have hcdD12 : d12.code = loadWords CODE_BASE candidateWords := by rw [hcd12, hcd11, hcd10, hcd9, hcdD8]
              -- Insts 46..58: 3 effects (pg_begin(a0), pg_upsert_if_absent(a0,a1,a2), pg_commit(a0))
              obtain ⟨e0, he0, hpcE0, hcdE0, hoE0, hEff0, hcE0, hrE0⟩ :=
                exec_eff1 d12 46 .x13 [s0, s1, s2, s3, s4, 1#64, a0, a1, a2] a0 hpc12 hcdD12
                  (by simp [hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx17P])
                  (by simp [hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx13P])
                  hOutPost rfl rfl rfl rfl (by decide)
              -- eff1 at 50..53: [1, a0, a1, a2]
              obtain ⟨e1, he1, hpcE1, hcdE1, hmE1, hoE1, hcE1, hrE1⟩ :=
                exec_SD_eff e0 50 .x28 32#12 _ 32#64 1#64 hpcE0 (by rw [hcdE0, hcdD12])
                  (by simp [hrE0, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx17P])
                  (by simp [hrE0, hr12, hr11, hr10, hr9, hr8]) rfl (by decide) (by decide) (by decide) (by decide) hoE0
              obtain ⟨e2, he2, hpcE2, hcdE2, hmE2, hoE2, hcE2, hrE2⟩ :=
                exec_SD_eff e1 51 .x13 40#12 _ 40#64 a0 hpcE1 (by rw [hcdE1, hcdE0, hcdD12])
                  (by simp [hrE1, hrE0, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx17P])
                  (by simp [hrE1, hrE0, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx13P]) rfl (by decide) (by decide) (by decide) (by decide) hoE1
              obtain ⟨e3, he3, hpcE3, hcdE3, hmE3, hoE3, hcE3, hrE3⟩ :=
                exec_SD_eff e2 52 .x14 48#12 _ 48#64 a1 hpcE2 (by rw [hcdE2, hcdE1, hcdE0, hcdD12])
                  (by simp [hrE2, hrE1, hrE0, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx17P])
                  (by simp [hrE2, hrE1, hrE0, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx14P]) rfl (by decide) (by decide) (by decide) (by decide) hoE2
              obtain ⟨e4, he4, hpcE4, hcdE4, hmE4, hoE4, hcE4, hrE4⟩ :=
                exec_SD_eff e3 53 .x15 56#12 _ 56#64 a2 hpcE3 (by rw [hcdE3, hcdE2, hcdE1, hcdE0, hcdD12])
                  (by simp [hrE3, hrE2, hrE1, hrE0, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx17P])
                  (by simp [hrE3, hrE2, hrE1, hrE0, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx15P]) rfl (by decide) (by decide) (by decide) (by decide) hoE3
              -- Inst 54: ADDI x29, x0, 2; eff2 at 55..58: [2, a0, 0, 0]
              obtain ⟨e5, he5, hpcE5, hcdE5, hmE5, hcE5, hrE5⟩ :=
                exec_ADDI e4 54 .x29 .x0 2#12 2#64 hpcE4 (by rw [hcdE4, hcdE3, hcdE2, hcdE1, hcdE0, hcdD12]) rfl (by decide) (by decide) (by simp)
              obtain ⟨e6, he6, hpcE6, hcdE6, hmE6, hoE6, hcE6, hrE6⟩ :=
                exec_SD_eff e5 55 .x29 64#12 _ 64#64 2#64 hpcE5 (by rw [hcdE5, hcdE4, hcdE3, hcdE2, hcdE1, hcdE0, hcdD12])
                  (by simp [hrE5, hrE4, hrE3, hrE2, hrE1, hrE0, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx17P])
                  (by simp [hrE5]) rfl (by decide) (by decide) (by decide) (by decide) (by rw [hmE5]; exact hoE4)
              obtain ⟨e7, he7, hpcE7, hcdE7, hmE7, hoE7, hcE7, hrE7⟩ :=
                exec_SD_eff e6 56 .x13 72#12 _ 72#64 a0 hpcE6 (by rw [hcdE6, hcdE5, hcdE4, hcdE3, hcdE2, hcdE1, hcdE0, hcdD12])
                  (by simp [hrE6, hrE5, hrE4, hrE3, hrE2, hrE1, hrE0, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx17P])
                  (by simp [hrE6, hrE5, hrE4, hrE3, hrE2, hrE1, hrE0, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx13P]) rfl (by decide) (by decide) (by decide) (by decide) hoE6
              obtain ⟨e8, he8, hpcE8, hcdE8, hmE8, hoE8, hcE8, hrE8⟩ :=
                exec_SD_eff e7 57 .x0 80#12 _ 80#64 0#64 hpcE7 (by rw [hcdE7, hcdE6, hcdE5, hcdE4, hcdE3, hcdE2, hcdE1, hcdE0, hcdD12])
                  (by simp [hrE7, hrE6, hrE5, hrE4, hrE3, hrE2, hrE1, hrE0, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx17P])
                  (by simp) rfl (by decide) (by decide) (by decide) (by decide) hoE7
              obtain ⟨e9, he9, hpcE9, hcdE9, hmE9, hoE9, hcE9, hrE9⟩ :=
                exec_SD_eff e8 58 .x0 88#12 _ 88#64 0#64 hpcE8 (by rw [hcdE8, hcdE7, hcdE6, hcdE5, hcdE4, hcdE3, hcdE2, hcdE1, hcdE0, hcdD12])
                  (by simp [hrE8, hrE7, hrE6, hrE5, hrE4, hrE3, hrE2, hrE1, hrE0, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx17P])
                  (by simp) rfl (by decide) (by decide) (by decide) (by decide) hoE8
              -- Insts 59..62: ok epilogue (effCnt = 3)
              obtain ⟨sf, hsf, hpcF, hmF, hcF, hx10F, hx11F, hx12F⟩ :=
                step_ok_epilogue e9 59 3#12 a0 hpcE9 (by rw [hcdE9, hcdE8, hcdE7, hcdE6, hcdE5, hcdE4, hcdE3, hcdE2, hcdE1, hcdE0, hcdD12])
                  (by simp [hrE9, hrE8, hrE7, hrE6, hrE5, hrE4, hrE3, hrE2, hrE1, hrE0, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx1P])
                  (by simp [hrE9, hrE8, hrE7, hrE6, hrE5, hrE4, hrE3, hrE2, hrE1, hrE0, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx13P])
                  rfl rfl rfl rfl (by decide)
              have hStepAll := stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hsp hd0) hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) he0) he1) he2) he3) he4) he5) he6) he7) he8) he9
              have hStepFin := stepN_trans hStepAll hsf
              have hEffs : readEffectsAt standardFrame.effectBase sf.mem 3 =
                  [ { tag := 0#64, arg0 := a0, arg1 := 0#64, arg2 := 0#64 }
                  , { tag := 1#64, arg0 := a0, arg1 := a1, arg2 := a2 }
                  , { tag := 2#64, arg0 := a0, arg1 := 0#64, arg2 := 0#64 } ] := by
                have h0_eq : readEffectAt standardFrame.effectBase e0.mem 0 = { tag := 0#64, arg0 := a0, arg1 := 0#64, arg2 := 0#64 } := by
                  have := congrArg List.head? hEff0; simpa [readEffectsAt] using this
                have hPresHi : ∀ m (off : Word), off.toNat ≤ 56 →
                    readDword (writeDword (writeDword (writeDword (writeDword m (EFFECT_BASE + 64#64) 2#64) (EFFECT_BASE + 72#64) a0) (EFFECT_BASE + 80#64) 0#64) (EFFECT_BASE + 88#64) 0#64) (EFFECT_BASE + off) =
                    readDword m (EFFECT_BASE + off) := by
                  intro m off hoff
                  rw [effSlot_read_write_disj _ 88#64 off _ (by decide) (by omega) (Or.inr (by change off.toNat + 8 ≤ 88; omega)),
                      effSlot_read_write_disj _ 80#64 off _ (by decide) (by omega) (Or.inr (by change off.toNat + 8 ≤ 80; omega)),
                      effSlot_read_write_disj _ 72#64 off _ (by decide) (by omega) (Or.inr (by change off.toNat + 8 ≤ 72; omega)),
                      effSlot_read_write_disj _ 64#64 off _ (by decide) (by omega) (Or.inr (by change off.toNat + 8 ≤ 64; omega))]
                have hPresMid : ∀ m (off : Word), off.toNat ≤ 24 →
                    readDword (writeDword (writeDword (writeDword (writeDword m (EFFECT_BASE + 32#64) 1#64) (EFFECT_BASE + 40#64) a0) (EFFECT_BASE + 48#64) a1) (EFFECT_BASE + 56#64) a2) (EFFECT_BASE + off) =
                    readDword m (EFFECT_BASE + off) := by
                  intro m off hoff
                  rw [effSlot_read_write_disj _ 56#64 off _ (by decide) (by omega) (Or.inr (by change off.toNat + 8 ≤ 56; omega)),
                      effSlot_read_write_disj _ 48#64 off _ (by decide) (by omega) (Or.inr (by change off.toNat + 8 ≤ 48; omega)),
                      effSlot_read_write_disj _ 40#64 off _ (by decide) (by omega) (Or.inr (by change off.toNat + 8 ≤ 40; omega)),
                      effSlot_read_write_disj _ 32#64 off _ (by decide) (by omega) (Or.inr (by change off.toNat + 8 ≤ 32; omega))]
                change [readEffectAt standardFrame.effectBase sf.mem 0, readEffectAt standardFrame.effectBase sf.mem 1, readEffectAt standardFrame.effectBase sf.mem 2] = _
                have hr0 : readEffectAt standardFrame.effectBase sf.mem 0 = { tag := 0#64, arg0 := a0, arg1 := 0#64, arg2 := 0#64 } := by
                  rw [hmF, hmE9, hmE8, hmE7, hmE6, hmE5, hmE4, hmE3, hmE2, hmE1, ← h0_eq]
                  change EffectRecord.mk (readDword _ (EFFECT_BASE + 0#64)) (readDword _ (EFFECT_BASE + 8#64)) (readDword _ (EFFECT_BASE + 16#64)) (readDword _ (EFFECT_BASE + 24#64)) =
                    EffectRecord.mk (readDword e0.mem (EFFECT_BASE + 0#64)) (readDword e0.mem (EFFECT_BASE + 8#64)) (readDword e0.mem (EFFECT_BASE + 16#64)) (readDword e0.mem (EFFECT_BASE + 24#64))
                  rw [hPresHi _ 0#64 (by decide), hPresMid _ 0#64 (by decide),
                      hPresHi _ 8#64 (by decide), hPresMid _ 8#64 (by decide),
                      hPresHi _ 16#64 (by decide), hPresMid _ 16#64 (by decide),
                      hPresHi _ 24#64 (by decide), hPresMid _ 24#64 (by decide)]
                have hr1 : readEffectAt standardFrame.effectBase sf.mem 1 = { tag := 1#64, arg0 := a0, arg1 := a1, arg2 := a2 } := by
                  rw [hmF, hmE9, hmE8, hmE7, hmE6, hmE5, hmE4, hmE3, hmE2, hmE1]
                  change EffectRecord.mk (readDword _ (EFFECT_BASE + 32#64)) (readDword _ (EFFECT_BASE + 40#64)) (readDword _ (EFFECT_BASE + 48#64)) (readDword _ (EFFECT_BASE + 56#64)) = _
                  rw [hPresHi _ 32#64 (by decide), hPresHi _ 40#64 (by decide), hPresHi _ 48#64 (by decide), hPresHi _ 56#64 (by decide),
                      effSlot_read_write_disj _ 56#64 32#64 _ (by decide) (by decide) (by decide),
                      effSlot_read_write_disj _ 48#64 32#64 _ (by decide) (by decide) (by decide),
                      effSlot_read_write_disj _ 40#64 32#64 _ (by decide) (by decide) (by decide), readDword_writeDword_same,
                      effSlot_read_write_disj _ 56#64 40#64 _ (by decide) (by decide) (by decide),
                      effSlot_read_write_disj _ 48#64 40#64 _ (by decide) (by decide) (by decide), readDword_writeDword_same,
                      effSlot_read_write_disj _ 56#64 48#64 _ (by decide) (by decide) (by decide), readDword_writeDword_same,
                      readDword_writeDword_same]
                have hr2 : readEffectAt standardFrame.effectBase sf.mem 2 = { tag := 2#64, arg0 := a0, arg1 := 0#64, arg2 := 0#64 } := by
                  rw [hmF, hmE9, hmE8, hmE7, hmE6, hmE5, hmE4, hmE3, hmE2, hmE1]
                  change EffectRecord.mk (readDword _ (EFFECT_BASE + 64#64)) (readDword _ (EFFECT_BASE + 72#64)) (readDword _ (EFFECT_BASE + 80#64)) (readDword _ (EFFECT_BASE + 88#64)) = _
                  rw [effSlot_read_write_disj _ 88#64 64#64 _ (by decide) (by decide) (by decide),
                      effSlot_read_write_disj _ 80#64 64#64 _ (by decide) (by decide) (by decide),
                      effSlot_read_write_disj _ 72#64 64#64 _ (by decide) (by decide) (by decide), readDword_writeDword_same,
                      effSlot_read_write_disj _ 88#64 72#64 _ (by decide) (by decide) (by decide),
                      effSlot_read_write_disj _ 80#64 72#64 _ (by decide) (by decide) (by decide), readDword_writeDword_same,
                      effSlot_read_write_disj _ 88#64 80#64 _ (by decide) (by decide) (by decide), readDword_writeDword_same,
                      readDword_writeDword_same]
                rw [hr0, hr1, hr2]
              have hPostF : readOutWordsAt standardFrame.outBase sf.mem 9 = [s0, s1, s2, s3, s4, 1#64, a0, a1, a2] := by rw [hmF]; exact hoE9
              have hPostInv : WorkerInv s0 s1 s2 s3 s4 1#64 a0 a1 a2 :=
                ⟨hWInv.cnt_le, hWInv.cnt_pop, hA1lt, hWInv.pmsg_lt, hWInv.hasP_bin, Or.inr rfl,
                 fun h => by contradiction, fun _ => ⟨hA0ne, hbBit⟩, hWInv.noP_tag0, hWInv.inP_ok⟩
              have hMod0 : s0.toNat >>> a1.toNat % 2 = 0 := by rw [nat_shr_mod2_eq, hBit0]; rfl
              refine ⟨_, sf, [("pg_begin", [.u64 a0.toNat]), ("pg_upsert_if_absent", [.u64 a0.toNat, .u64 a1.toNat, .u64 a2.toNat]), ("pg_commit", [.u64 a0.toNat])],
                hStepFin, hpcF, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hcF, hcE9, hcE8, hcE7, hcE6, hcE5, hcE4, hcE3, hcE2, hcE1, hcE0, hc12, hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1, hc0, hcP]
                exact ⟨by decide, by decide, by decide, by decide⟩
              · rw [hx12F]; decide
              · have hx12v : (sf.getReg .x12).toNat = 3 := by rw [hx12F]; decide
                rw [hx12v, hEffs]; rfl
              · dsimp only [List.length]; rw [hPostF]; exact inv_make _ _ _ _ _ _ _ _ _ hPostInv
              · dsimp only [List.length]; rw [hPostF, hx10F, hx11F]
                refine ⟨_, List.Mem.head _, rfl, [("delivery_tag", .u64 a0.toNat), ("msg_id", .u64 a1.toNat), ("payload", .u64 a2.toNat)], rfl, ?_, ?_, ?_, ?_, ?_⟩
                · intro sf' hsf' hNotC
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf' hNotC
                  rcases hsf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> simp at hNotC
                · unfold evalProp
                  simp [hI0, hP0, hA1lt, hMod0, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, envLookup, evalBinOp, evalValEq, u64InRange]
                · rfl
                · unfold evalProp
                  simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, envBind, envLookup, evalBinOp, evalValEq, u64InRange]
                · intro c hc; simp at hc
            · -- REJECT: bit(s0, a1) == true
              have hBit1 : ((s0 >>> a1.toNat) &&& 1#64) = 1#64 := by rw [bit_and_1_cases s0 a1.toNat hA1lt, hbBit]; rfl
              obtain ⟨dr, hdr, hpcR, hcdR, hmR, hcR, hrR⟩ :=
                exec_BNE_taken d6 40 30 .x28 .x0 (BitVec.ofInt 13 (-40)) hpc6 (by rw [hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide)
                  (by simp [hr6, hBit1]) (by decide) (by decide)
              have hMod1 : s0.toNat >>> a1.toNat % 2 = 1 := by rw [nat_shr_mod2_eq, hBit1]; rfl
              exact close_reject_goal _ rfl rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 0 (by decide) (by decide) m0 dr _
                (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hsp hd0) hd1) hd2) hd3) hd4) hd5) hd6) hdr)
                hpcR (by rw [hcdR, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcd0, hcdP])
                (by simp [hrR, hr6, hr5, hr4, hr3, hr2, hr1, hr0, hx1P])
                (by rw [hmR, hm6, hm5, hm4, hm3, hm2, hm1, hm0]; exact hOutP)
                (by rw [hcR, hc6, hc5, hc4, hc3, hc2, hc1, hc0, hcP]; exact ⟨by decide, by decide, by decide, by decide⟩)
                hInv (fun pEnv hpEnv hAcc => by
                  simp [bindParams, wordToCanonVal] at hpEnv; subst hpEnv
                  unfold evalProp at hAcc
                  simp [hI0, hP0, hA1lt, hMod1, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
          · -- REJECT: has_pending_ack != 0
            obtain ⟨dr, hdr, hpcR, hcdR, hmR, hcR, hrR⟩ :=
              exec_BNE_taken d3 37 30 .x7 .x0 (BitVec.ofInt 13 (-28)) hpc3 (by rw [hcd3, hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide)
                (by simp [hr3, hr2, hr1, hr0, hx7P, hP0]) (by decide) (by decide)
            have hPne0 : s2.toNat ≠ 0 := fun hz => hP0 (BitVec.eq_of_toNat_eq hz)
            exact close_reject_goal _ rfl rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 0 (by decide) (by decide) m0 dr _
              (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hsp hd0) hd1) hd2) hd3) hdr)
              hpcR (by rw [hcdR, hcd3, hcd2, hcd1, hcd0, hcdP])
              (by simp [hrR, hr3, hr2, hr1, hr0, hx1P])
              (by rw [hmR, hm3, hm2, hm1, hm0]; exact hOutP)
              (by rw [hcR, hc3, hc2, hc1, hc0, hcP]; exact ⟨by decide, by decide, by decide, by decide⟩)
              hInv (fun pEnv hpEnv hAcc => by
                simp [bindParams, wordToCanonVal] at hpEnv; subst hpEnv
                unfold evalProp at hAcc
                simp [hI0, hPne0, hA1lt, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
        · -- REJECT: has_inflight != 0
          obtain ⟨dr, hdr, hpcR, hcdR, hmR, hcR, hrR⟩ :=
            exec_BNE_taken d2 36 30 .x20 .x0 (BitVec.ofInt 13 (-24)) hpc2 (by rw [hcd2, hcd1, hcd0, hcdP]) rfl (by decide) (by decide)
              (by simp [hr2, hr1, hr0, hx20P, hI0]) (by decide) (by decide)
          have hIne0 : s5.toNat ≠ 0 := fun hz => hI0 (BitVec.eq_of_toNat_eq hz)
          exact close_reject_goal _ rfl rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 0 (by decide) (by decide) m0 dr _
            (stepN_trans (stepN_trans (stepN_trans (stepN_trans hsp hd0) hd1) hd2) hdr)
            hpcR (by rw [hcdR, hcd2, hcd1, hcd0, hcdP])
            (by simp [hrR, hr2, hr1, hr0, hx1P])
            (by rw [hmR, hm2, hm1, hm0]; exact hOutP)
            (by rw [hcR, hc2, hc1, hc0, hcP]; exact ⟨by decide, by decide, by decide, by decide⟩)
            hInv (fun pEnv hpEnv hAcc => by
              simp [bindParams, wordToCanonVal] at hpEnv; subst hpEnv
              unfold evalProp at hAcc
              simp [hIne0, hA1lt, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
      · -- ==================== HANDLER 1: ack_duplicate ====================
        have hA1lt : a1.toNat < 64 := by
          rcases hDom with ⟨h', hh', hName, pEnv, hpEnv, hDomE⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'
          rcases hh' with rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp at hName)
          simp [bindParams, wordToCanonVal] at hpEnv; subst hpEnv
          unfold evalProp at hDomE
          simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, envLookup, evalBinOp, u64InRange] at hDomE
          exact hDomE.2
        -- Dispatch 19 -> 20 -> 21 -> 63
        obtain ⟨q0, hq0, hpcQ0, hcdQ0, hmQ0, hcQ0, hrQ0⟩ :=
          exec_BEQ_not sp 19 .x12 .x0 (BitVec.ofInt 13 60) hpcP hcdP rfl (by decide) (by decide) (by simp [hx12P])
        obtain ⟨q1, hq1, hpcQ1, hcdQ1, hmQ1, hcQ1, hrQ1⟩ :=
          exec_ADDI q0 20 .x28 .x0 1#12 1#64 hpcQ0 (by rw [hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp)
        obtain ⟨q2, hq2, hpcQ2, hcdQ2, hmQ2, hcQ2, hrQ2⟩ :=
          exec_BEQ_taken q1 21 63 .x12 .x28 (BitVec.ofInt 13 168) hpcQ1 (by rw [hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp [hrQ1, hrQ0, hx12P]) (by decide) (by decide)
        -- Insts 63..66: ADDI x28,64; BGEU x14,x28; SRL x28,x5,x14; ANDI x28,1
        obtain ⟨d1, hd1, hpc1, hcd1, hm1, hc1, hr1⟩ :=
          exec_ADDI q2 63 .x28 .x0 64#12 64#64 hpcQ2 (by rw [hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp)
        obtain ⟨d2, hd2, hpc2, hcd2, hm2, hc2, hr2⟩ :=
          exec_BGEU_not d1 64 .x14 .x28 (BitVec.ofInt 13 (-136)) hpc1 (by rw [hcd1, hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide)
            (by simp [hr1, hrQ2, hrQ1, hrQ0, hx14P]; exact hA1lt)
        obtain ⟨d3, hd3, hpc3, hcd3, hm3, hc3, hr3⟩ :=
          exec_SRL d2 65 .x28 .x5 .x14 (s0 >>> a1.toNat) hpc2 (by rw [hcd2, hcd1, hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide)
            (by simp [hr2, hr1, hrQ2, hrQ1, hrQ0, hx5P, hx14P, Nat.mod_eq_of_lt hA1lt])
        obtain ⟨d4, hd4, hpc4, hcd4, hm4, hc4, hr4⟩ :=
          exec_ANDI d3 66 .x28 .x28 1#12 ((s0 >>> a1.toNat) &&& 1#64) hpc3 (by rw [hcd3, hcd2, hcd1, hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide)
            (by simp [hr3])
        have hcdD4 : d4.code = loadWords CODE_BASE candidateWords := by rw [hcd4, hcd3, hcd2, hcd1, hcdQ2, hcdQ1, hcdQ0, hcdP]
        have hOutD4 : OutSlots d4.mem stW := by rw [hm4, hm3, hm2, hm1, hmQ2, hmQ1, hmQ0]; exact hOutP
        cases hbBit : bitOf s0 a1.toNat
        · -- REJECT: bit == false -> BEQ x28, x0, -> 30 (taken)
          have hBit0 : ((s0 >>> a1.toNat) &&& 1#64) = 0#64 := by rw [bit_and_1_cases s0 a1.toNat hA1lt, hbBit]; rfl
          obtain ⟨dr, hdr, hpcR, hcdR, hmR, hcR, hrR⟩ :=
            exec_BEQ_taken d4 67 30 .x28 .x0 (BitVec.ofInt 13 (-148)) hpc4 hcdD4 rfl (by decide) (by decide)
              (by simp [hr4, hBit0]) (by decide) (by decide)
          have hMod0 : s0.toNat >>> a1.toNat % 2 = 0 := by rw [nat_shr_mod2_eq, hBit0]; rfl
          exact close_reject_goal _ rfl rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 1 (by decide) (by decide) m0 dr _
            (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hsp hq0) hq1) hq2) hd1) hd2) hd3) hd4) hdr)
            hpcR (by rw [hcdR, hcdD4])
            (by simp [hrR, hr4, hr3, hr2, hr1, hrQ2, hrQ1, hrQ0, hx1P])
            (by rw [hmR]; exact hOutD4)
            (by rw [hcR, hc4, hc3, hc2, hc1, hcQ2, hcQ1, hcQ0, hcP]; exact ⟨by decide, by decide, by decide, by decide⟩)
            hInv (fun pEnv hpEnv hAcc => by
              simp [bindParams, wordToCanonVal] at hpEnv; subst hpEnv
              unfold evalProp at hAcc
              simp [hA1lt, hMod0, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
        · -- ACCEPT: bit == true
          have hBit1 : ((s0 >>> a1.toNat) &&& 1#64) = 1#64 := by rw [bit_and_1_cases s0 a1.toNat hA1lt, hbBit]; rfl
          obtain ⟨d5, hd5, hpc5, hcd5, hm5, hc5, hr5⟩ :=
            exec_BEQ_not d4 67 .x28 .x0 (BitVec.ofInt 13 (-148)) hpc4 hcdD4 rfl (by decide) (by decide)
              (by simp [hr4, hBit1])
          obtain ⟨e0, he0, hpcE0, hcdE0, hoE0, hEff0, hcE0, hrE0⟩ :=
            exec_eff1 d5 68 .x13 stW a0 hpc5 (by rw [hcd5, hcdD4])
              (by simp [hr5, hr4, hr3, hr2, hr1, hrQ2, hrQ1, hrQ0, hx17P])
              (by simp [hr5, hr4, hr3, hr2, hr1, hrQ2, hrQ1, hrQ0, hx13P])
              (by rw [hm5]; exact hOutD4) rfl rfl rfl rfl (by decide)
          obtain ⟨sf, hsf, hpcF, hmF, hcF, hx10F, hx11F, hx12F⟩ :=
            step_ok_epilogue e0 72 1#12 a0 hpcE0 (by rw [hcdE0, hcd5, hcdD4])
              (by simp [hrE0, hr5, hr4, hr3, hr2, hr1, hrQ2, hrQ1, hrQ0, hx1P])
              (by simp [hrE0, hr5, hr4, hr3, hr2, hr1, hrQ2, hrQ1, hrQ0, hx13P])
              rfl rfl rfl rfl (by decide)
          have hMod1 : s0.toNat >>> a1.toNat % 2 = 1 := by rw [nat_shr_mod2_eq, hBit1]; rfl
          have hPostF : readOutWordsAt standardFrame.outBase sf.mem 9 = stW := by rw [hmF]; exact hoE0
          refine ⟨_, sf, [("rmq_ack", [.u64 a0.toNat])],
            stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hsp hq0) hq1) hq2) hd1) hd2) hd3) hd4) hd5) he0) hsf,
            hpcF, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hcF, hcE0, hc5, hc4, hc3, hc2, hc1, hcQ2, hcQ1, hcQ0, hcP]
            exact ⟨by decide, by decide, by decide, by decide⟩
          · rw [hx12F]; decide
          · have hx12v : (sf.getReg .x12).toNat = 1 := by rw [hx12F]; decide
            rw [hx12v, hmF, hEff0]; rfl
          · dsimp only [List.length]; rw [hPostF]; exact hInv
          · dsimp only [List.length]; rw [hPostF, hx10F, hx11F]
            refine ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, [("delivery_tag", .u64 a0.toNat), ("msg_id", .u64 a1.toNat)], rfl, ?_, ?_, ?_, ?_, ?_⟩
            · intro sf' _ _; rfl
            · unfold evalProp
              simp [hA1lt, hMod1, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, envLookup, evalBinOp, evalValEq, u64InRange]
            · rfl
            · unfold evalProp
              simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, envBind, envLookup, evalBinOp, evalValEq]
            · intro c hc; simp at hc
      · -- ==================== HANDLER 2: pg_commit_committed ====================
        -- Dispatch 19 -> 20 -> 21 -> 22 -> 23 -> 76
        obtain ⟨q0, hq0, hpcQ0, hcdQ0, hmQ0, hcQ0, hrQ0⟩ :=
          exec_BEQ_not sp 19 .x12 .x0 (BitVec.ofInt 13 60) hpcP hcdP rfl (by decide) (by decide) (by simp [hx12P])
        obtain ⟨q1, hq1, hpcQ1, hcdQ1, hmQ1, hcQ1, hrQ1⟩ :=
          exec_ADDI q0 20 .x28 .x0 1#12 1#64 hpcQ0 (by rw [hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp)
        obtain ⟨q2, hq2, hpcQ2, hcdQ2, hmQ2, hcQ2, hrQ2⟩ :=
          exec_BEQ_not q1 21 .x12 .x28 (BitVec.ofInt 13 168) hpcQ1 (by rw [hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp [hrQ1, hrQ0, hx12P])
        obtain ⟨q3, hq3, hpcQ3, hcdQ3, hmQ3, hcQ3, hrQ3⟩ :=
          exec_ADDI q2 22 .x28 .x0 2#12 2#64 hpcQ2 (by rw [hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp)
        obtain ⟨q4, hq4, hpcQ4, hcdQ4, hmQ4, hcQ4, hrQ4⟩ :=
          exec_BEQ_taken q3 23 76 .x12 .x28 (BitVec.ofInt 13 212) hpcQ3 (by rw [hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp [hrQ3, hrQ2, hrQ1, hrQ0, hx12P]) (by decide) (by decide)
        -- Inst 76: ADDI x28, x0, 1
        obtain ⟨d1, hd1, hpc1, hcd1, hm1, hc1, hr1⟩ :=
          exec_ADDI q4 76 .x28 .x0 1#12 1#64 hpcQ4 (by rw [hcdQ4, hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp)
        have hcdD1 : d1.code = loadWords CODE_BASE candidateWords := by rw [hcd1, hcdQ4, hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]
        have hOutD1 : OutSlots d1.mem stW := by rw [hm1, hmQ4, hmQ3, hmQ2, hmQ1, hmQ0]; exact hOutP
        have hPreD1 := stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hsp hq0) hq1) hq2) hq3) hq4) hd1
        by_cases hI1 : s5 = 1#64
        · obtain ⟨d2, hd2, hpc2, hcd2, hm2, hc2, hr2⟩ :=
            exec_BNE_not d1 77 .x20 .x28 (BitVec.ofInt 13 (-188)) hpc1 hcdD1 rfl (by decide) (by decide)
              (by simp [hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx20P, hI1])
          by_cases hTagEq : a0 = s6
          · obtain ⟨d3, hd3, hpc3, hcd3, hm3, hc3, hr3⟩ :=
              exec_BNE_not d2 78 .x13 .x21 (BitVec.ofInt 13 (-192)) hpc2 (by rw [hcd2, hcdD1]) rfl (by decide) (by decide)
                (by simp [hr2, hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx13P, hx21P, hTagEq])
            by_cases hP0 : s2 = 0#64
            · -- ACCEPT!
              obtain ⟨d4, hd4, hpc4, hcd4, hm4, hc4, hr4⟩ :=
                exec_BNE_not d3 79 .x7 .x0 (BitVec.ofInt 13 (-196)) hpc3 (by rw [hcd3, hcd2, hcdD1]) rfl (by decide) (by decide)
                  (by simp [hr3, hr2, hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx7P, hP0])
              have ⟨_, hZeroBit⟩ := hWInv.inI_ok hI1
              have hS7lt : s7.toNat < 64 := hWInv.imsg_lt
              have hNewMask : s0 ||| (1#64 <<< s7.toNat) = s0 ||| (1#64 <<< s7.toNat) := rfl
              have hNewPop : popcount64 (s0 ||| (1#64 <<< s7.toNat)) = s1.toNat + 1 := by
                rw [popcount64_set_bit s0 s7.toNat hS7lt hZeroBit, ← hWInv.cnt_pop]
              have hCntLt64 : s1.toNat + 1 ≤ 64 := by
                have hle := popcount64_le_64 (s0 ||| (1#64 <<< s7.toNat)); omega
              have hCntAdd : (s1 + 1#64).toNat = s1.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
              -- Inst 80: SLL x29, x28, x22; Inst 81: OR x29, x5, x29; Inst 82: ADDI x30, x6, 1
              obtain ⟨d5, hd5, hpc5, hcd5, hm5, hc5, hr5⟩ :=
                exec_SLL d4 80 .x29 .x28 .x22 (1#64 <<< s7.toNat) hpc4 (by rw [hcd4, hcd3, hcd2, hcdD1]) rfl (by decide) (by decide)
                  (by simp [hr4, hr3, hr2, hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx22P, Nat.mod_eq_of_lt hS7lt])
              obtain ⟨d6, hd6, hpc6, hcd6, hm6, hc6, hr6⟩ :=
                exec_OR d5 81 .x29 .x5 .x29 (s0 ||| (1#64 <<< s7.toNat)) hpc5 (by rw [hcd5, hcd4, hcd3, hcd2, hcdD1]) rfl (by decide) (by decide)
                  (by simp [hr5, hr4, hr3, hr2, hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx5P])
              obtain ⟨d7, hd7, hpc7, hcd7, hm7, hc7, hr7⟩ :=
                exec_ADDI d6 82 .x30 .x6 1#12 (s1 + 1#64) hpc6 (by rw [hcd6, hcd5, hcd4, hcd3, hcd2, hcdD1]) rfl (by decide) (by decide)
                  (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx6P])
              -- Insts 83..91: SD all 9 updated state words!
              have hcdD7 : d7.code = loadWords CODE_BASE candidateWords := by rw [hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcdD1]
              have hOutD7 : OutSlots d7.mem stW := by rw [hm7, hm6, hm5, hm4, hm3, hm2]; exact hOutD1
              let newMask := s0 ||| (1#64 <<< s7.toNat)
              let newCnt := s1 + 1#64
              obtain ⟨u0, hu0, hpcU0, hcdU0, _, hoU0, hcU0, hrU0⟩ :=
                exec_SD_out d7 83 0 .x29 0#12 stW newMask hpc7 hcdD7
                  (by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx16P])
                  (by simp [hr7, hr6]; rfl) rfl (by decide) (by decide) (by decide) (by decide) hOutD7
              obtain ⟨u1, hu1, hpcU1, hcdU1, _, hoU1, hcU1, hrU1⟩ :=
                exec_SD_out u0 84 1 .x30 8#12 _ newCnt hpcU0 (by rw [hcdU0, hcdD7])
                  (by simp [hrU0, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx16P])
                  (by simp [hrU0, hr7]; rfl) rfl (by decide) (by decide) (by decide) (by decide) hoU0
              obtain ⟨u2, hu2, hpcU2, hcdU2, _, hoU2, hcU2, hrU2⟩ :=
                exec_SD_out u1 85 2 .x28 16#12 _ 1#64 hpcU1 (by rw [hcdU1, hcdU0, hcdD7])
                  (by simp [hrU1, hrU0, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx16P])
                  (by simp [hrU1, hrU0, hr7, hr6, hr5, hr4, hr3, hr2, hr1]) rfl (by decide) (by decide) (by decide) (by decide) hoU1
              obtain ⟨u3, hu3, hpcU3, hcdU3, _, hoU3, hcU3, hrU3⟩ :=
                exec_SD_out u2 86 3 .x13 24#12 _ a0 hpcU2 (by rw [hcdU2, hcdU1, hcdU0, hcdD7])
                  (by simp [hrU2, hrU1, hrU0, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx16P])
                  (by simp [hrU2, hrU1, hrU0, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx13P]) rfl (by decide) (by decide) (by decide) (by decide) hoU2
              obtain ⟨u4, hu4, hpcU4, hcdU4, _, hoU4, hcU4, hrU4⟩ :=
                exec_SD_out u3 87 4 .x22 32#12 _ s7 hpcU3 (by rw [hcdU3, hcdU2, hcdU1, hcdU0, hcdD7])
                  (by simp [hrU3, hrU2, hrU1, hrU0, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx16P])
                  (by simp [hrU3, hrU2, hrU1, hrU0, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx22P]) rfl (by decide) (by decide) (by decide) (by decide) hoU3
              obtain ⟨u5, hu5, hpcU5, hcdU5, _, hoU5, hcU5, hrU5⟩ :=
                exec_SD_out u4 88 5 .x0 40#12 _ 0#64 hpcU4 (by rw [hcdU4, hcdU3, hcdU2, hcdU1, hcdU0, hcdD7])
                  (by simp [hrU4, hrU3, hrU2, hrU1, hrU0, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx16P])
                  (by simp) rfl (by decide) (by decide) (by decide) (by decide) hoU4
              obtain ⟨u6, hu6, hpcU6, hcdU6, _, hoU6, hcU6, hrU6⟩ :=
                exec_SD_out u5 89 6 .x0 48#12 _ 0#64 hpcU5 (by rw [hcdU5, hcdU4, hcdU3, hcdU2, hcdU1, hcdU0, hcdD7])
                  (by simp [hrU5, hrU4, hrU3, hrU2, hrU1, hrU0, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx16P])
                  (by simp) rfl (by decide) (by decide) (by decide) (by decide) hoU5
              obtain ⟨u7, hu7, hpcU7, hcdU7, _, hoU7, hcU7, hrU7⟩ :=
                exec_SD_out u6 90 7 .x0 56#12 _ 0#64 hpcU6 (by rw [hcdU6, hcdU5, hcdU4, hcdU3, hcdU2, hcdU1, hcdU0, hcdD7])
                  (by simp [hrU6, hrU5, hrU4, hrU3, hrU2, hrU1, hrU0, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx16P])
                  (by simp) rfl (by decide) (by decide) (by decide) (by decide) hoU6
              obtain ⟨u8, hu8, hpcU8, hcdU8, _, hoU8, hcU8, hrU8⟩ :=
                exec_SD_out u7 91 8 .x0 64#12 _ 0#64 hpcU7 (by rw [hcdU7, hcdU6, hcdU5, hcdU4, hcdU3, hcdU2, hcdU1, hcdU0, hcdD7])
                  (by simp [hrU7, hrU6, hrU5, hrU4, hrU3, hrU2, hrU1, hrU0, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx16P])
                  (by simp) rfl (by decide) (by decide) (by decide) (by decide) hoU7
              obtain ⟨sf, hsf, hpcF, hmF, hcF, hx10F, hx11F, hx12F⟩ :=
                step_ok_epilogue u8 92 0#12 a0 hpcU8 (by rw [hcdU8, hcdU7, hcdU6, hcdU5, hcdU4, hcdU3, hcdU2, hcdU1, hcdU0, hcdD7])
                  (by simp [hrU8, hrU7, hrU6, hrU5, hrU4, hrU3, hrU2, hrU1, hrU0, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx1P])
                  (by simp [hrU8, hrU7, hrU6, hrU5, hrU4, hrU3, hrU2, hrU1, hrU0, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx13P])
                  rfl rfl rfl rfl (by decide)
              have hPostF : readOutWordsAt standardFrame.outBase sf.mem 9 = [newMask, newCnt, 1#64, a0, s7, 0#64, 0#64, 0#64, 0#64] := by
                rw [hmF]; simpa [OutSlots, stW] using hoU8
              have hBitSet : bitOf newMask s7.toNat = true := by
                change bitOf (s0 ||| (1#64 <<< s7.toNat)) s7.toNat = true
                rw [bitOf_or_shl s0 s7.toNat s7.toNat hS7lt hS7lt]; simp
              have hPostInv : WorkerInv newMask newCnt 1#64 a0 s7 0#64 0#64 0#64 0#64 :=
                ⟨by rw [hCntAdd]; exact hCntLt64, by rw [hCntAdd]; exact hNewPop.symm, by decide, hS7lt,
                 Or.inr rfl, Or.inl rfl, fun _ => rfl, fun h => by contradiction, fun h => by contradiction, fun _ => ⟨hA0ne, hBitSet⟩⟩
              have hMaskToNat : newMask.toNat = (s0.toNat ||| (1 <<< s7.toNat) % 2 ^ 64) := by
                change (s0 ||| (1#64 <<< s7.toNat)).toNat = _
                simp [BitVec.toNat_or, BitVec.toNat_shiftLeft]
              refine ⟨_, sf, [],
                stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hPreD1 hd2) hd3) hd4) hd5) hd6) hd7) hu0) hu1) hu2) hu3) hu4) hu5) hu6) hu7) hu8) hsf,
                hpcF, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hcF, hcU8, hcU7, hcU6, hcU5, hcU4, hcU3, hcU2, hcU1, hcU0, hc7, hc6, hc5, hc4, hc3, hc2, hc1, hcQ4, hcQ3, hcQ2, hcQ1, hcQ0, hcP]
                exact ⟨by decide, by decide, by decide, by decide⟩
              · rw [hx12F]; decide
              · simp [hx12F, readEffectsAt, rv64EffectsToCanon?]
              · dsimp only [List.length]; rw [hPostF]; exact inv_make _ _ _ _ _ _ _ _ _ hPostInv
              · dsimp only [List.length]; rw [hPostF, hx10F, hx11F]
                refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl, [("tx_id", .u64 a0.toNat)], rfl, ?_, ?_, ?_, ?_, ?_⟩
                · intro sf' hsf' hNotC
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf' hNotC
                  rcases hsf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hNotC
                · unfold evalProp
                  simp [hI1, hTagEq, hP0, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, envLookup, evalBinOp, evalValEq, u64InRange]
                · rfl
                · unfold evalProp
                  have hAddRange : s1.toNat + 1 < 18446744073709551616 := by omega
                  have hS0Mod : s0.toNat % 18446744073709551616 = s0.toNat := Nat.mod_eq_of_lt s0.isLt
                  have hMaskEq : newMask.toNat = (s0.toNat ||| (1 <<< s7.toNat) % 18446744073709551616) := by
                    simpa using hMaskToNat
                  simp [hS7lt, hAddRange, hMaskEq, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, envBind, envLookup, evalBinOp, evalValEq, u64InRange]; exact hCntAdd
                · intro c hc; simp at hc
            · -- REJECT: has_pending_ack != 0
              obtain ⟨dr, hdr, hpcR, hcdR, hmR, hcR, hrR⟩ :=
                exec_BNE_taken d3 79 30 .x7 .x0 (BitVec.ofInt 13 (-196)) hpc3 (by rw [hcd3, hcd2, hcdD1]) rfl (by decide) (by decide)
                  (by simp [hr3, hr2, hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx7P, hP0]) (by decide) (by decide)
              have hPne0 : s2.toNat ≠ 0 := fun hz => hP0 (BitVec.eq_of_toNat_eq hz)
              exact close_reject_goal _ rfl rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 2 (by decide) (by decide) m0 dr _
                (stepN_trans (stepN_trans (stepN_trans hPreD1 hd2) hd3) hdr)
                hpcR (by rw [hcdR, hcd3, hcd2, hcdD1])
                (by simp [hrR, hr3, hr2, hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx1P])
                (by rw [hmR, hm3, hm2]; exact hOutD1)
                (by rw [hcR, hc3, hc2, hc1, hcQ4, hcQ3, hcQ2, hcQ1, hcQ0, hcP]; exact ⟨by decide, by decide, by decide, by decide⟩)
                hInv (fun pEnv hpEnv hAcc => by
                  simp [bindParams, wordToCanonVal] at hpEnv; subst hpEnv
                  unfold evalProp at hAcc
                  simp [hI1, hTagEq, hPne0, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
          · -- REJECT: tx_id != inflight_tag
            obtain ⟨dr, hdr, hpcR, hcdR, hmR, hcR, hrR⟩ :=
              exec_BNE_taken d2 78 30 .x13 .x21 (BitVec.ofInt 13 (-192)) hpc2 (by rw [hcd2, hcdD1]) rfl (by decide) (by decide)
                (by simp [hr2, hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx13P, hx21P, hTagEq]) (by decide) (by decide)
            have hTagNe : a0.toNat ≠ s6.toNat := fun he => hTagEq (BitVec.eq_of_toNat_eq he)
            exact close_reject_goal _ rfl rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 2 (by decide) (by decide) m0 dr _
              (stepN_trans (stepN_trans hPreD1 hd2) hdr)
              hpcR (by rw [hcdR, hcd2, hcdD1])
              (by simp [hrR, hr2, hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx1P])
              (by rw [hmR, hm2]; exact hOutD1)
              (by rw [hcR, hc2, hc1, hcQ4, hcQ3, hcQ2, hcQ1, hcQ0, hcP]; exact ⟨by decide, by decide, by decide, by decide⟩)
              hInv (fun pEnv hpEnv hAcc => by
                simp [bindParams, wordToCanonVal] at hpEnv; subst hpEnv
                unfold evalProp at hAcc
                simp [hI1, hTagNe, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
        · -- REJECT: has_inflight != 1
          obtain ⟨dr, hdr, hpcR, hcdR, hmR, hcR, hrR⟩ :=
            exec_BNE_taken d1 77 30 .x20 .x28 (BitVec.ofInt 13 (-188)) hpc1 hcdD1 rfl (by decide) (by decide)
              (by simp [hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx20P, hI1]) (by decide) (by decide)
          have hIne1 : s5.toNat ≠ 1 := fun h1 => hI1 (BitVec.eq_of_toNat_eq (by simpa using h1))
          exact close_reject_goal _ rfl rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 2 (by decide) (by decide) m0 dr _
            (stepN_trans hPreD1 hdr)
            hpcR (by rw [hcdR, hcdD1])
            (by simp [hrR, hr1, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx1P])
            (by rw [hmR]; exact hOutD1)
            (by rw [hcR, hc1, hcQ4, hcQ3, hcQ2, hcQ1, hcQ0, hcP]; exact ⟨by decide, by decide, by decide, by decide⟩)
            hInv (fun pEnv hpEnv hAcc => by
              simp [bindParams, wordToCanonVal] at hpEnv; subst hpEnv
              unfold evalProp at hAcc
              simp [hIne1, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
      · -- ==================== HANDLER 3: drain_outbox_ack ====================
        -- Dispatch 19..25 -> 96
        obtain ⟨q0, hq0, hpcQ0, hcdQ0, hmQ0, hcQ0, hrQ0⟩ :=
          exec_BEQ_not sp 19 .x12 .x0 (BitVec.ofInt 13 60) hpcP hcdP rfl (by decide) (by decide) (by simp [hx12P])
        obtain ⟨q1, hq1, hpcQ1, hcdQ1, hmQ1, hcQ1, hrQ1⟩ :=
          exec_ADDI q0 20 .x28 .x0 1#12 1#64 hpcQ0 (by rw [hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp)
        obtain ⟨q2, hq2, hpcQ2, hcdQ2, hmQ2, hcQ2, hrQ2⟩ :=
          exec_BEQ_not q1 21 .x12 .x28 (BitVec.ofInt 13 168) hpcQ1 (by rw [hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp [hrQ1, hrQ0, hx12P])
        obtain ⟨q3, hq3, hpcQ3, hcdQ3, hmQ3, hcQ3, hrQ3⟩ :=
          exec_ADDI q2 22 .x28 .x0 2#12 2#64 hpcQ2 (by rw [hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp)
        obtain ⟨q4, hq4, hpcQ4, hcdQ4, hmQ4, hcQ4, hrQ4⟩ :=
          exec_BEQ_not q3 23 .x12 .x28 (BitVec.ofInt 13 212) hpcQ3 (by rw [hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp [hrQ3, hrQ2, hrQ1, hrQ0, hx12P])
        obtain ⟨q5, hq5, hpcQ5, hcdQ5, hmQ5, hcQ5, hrQ5⟩ :=
          exec_ADDI q4 24 .x28 .x0 3#12 3#64 hpcQ4 (by rw [hcdQ4, hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp)
        obtain ⟨q6, hq6, hpcQ6, hcdQ6, hmQ6, hcQ6, hrQ6⟩ :=
          exec_BEQ_taken q5 25 96 .x12 .x28 (BitVec.ofInt 13 284) hpcQ5 (by rw [hcdQ5, hcdQ4, hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp [hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx12P]) (by decide) (by decide)
        -- Inst 96: ADDI x28, x0, 1
        obtain ⟨d1, hd1, hpc1, hcd1, hm1, hc1, hr1⟩ :=
          exec_ADDI q6 96 .x28 .x0 1#12 1#64 hpcQ6 (by rw [hcdQ6, hcdQ5, hcdQ4, hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp)
        have hcdD1 : d1.code = loadWords CODE_BASE candidateWords := by rw [hcd1, hcdQ6, hcdQ5, hcdQ4, hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]
        have hOutD1 : OutSlots d1.mem stW := by rw [hm1, hmQ6, hmQ5, hmQ4, hmQ3, hmQ2, hmQ1, hmQ0]; exact hOutP
        have hPreD1 := stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hsp hq0) hq1) hq2) hq3) hq4) hq5) hq6) hd1
        by_cases hP1 : s2 = 1#64
        · obtain ⟨d2, hd2, hpc2, hcd2, hm2, hc2, hr2⟩ :=
            exec_BNE_not d1 97 .x7 .x28 (BitVec.ofInt 13 (-268)) hpc1 hcdD1 rfl (by decide) (by decide)
              (by simp [hr1, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx7P, hP1])
          by_cases hTagEq : a0 = s3
          · -- ACCEPT! (By invariant, s2 = 1 => bitOf s0 s4 = true!)
            have ⟨_, hBitTrue⟩ := hWInv.inP_ok hP1
            have hS4lt : s4.toNat < 64 := hWInv.pmsg_lt
            have hBit1 : ((s0 >>> s4.toNat) &&& 1#64) = 1#64 := by rw [bit_and_1_cases s0 s4.toNat hS4lt, hBitTrue]; rfl
            have hMod1 : s0.toNat >>> s4.toNat % 2 = 1 := by rw [nat_shr_mod2_eq, hBit1]; rfl
            obtain ⟨d3, hd3, hpc3, hcd3, hm3, hc3, hr3⟩ :=
              exec_BNE_not d2 98 .x13 .x18 (BitVec.ofInt 13 (-272)) hpc2 (by rw [hcd2, hcdD1]) rfl (by decide) (by decide)
                (by simp [hr2, hr1, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx13P, hx18P, hTagEq])
            obtain ⟨d4, hd4, hpc4, hcd4, hm4, hc4, hr4⟩ :=
              exec_SRL d3 99 .x29 .x5 .x19 (s0 >>> s4.toNat) hpc3 (by rw [hcd3, hcd2, hcdD1]) rfl (by decide) (by decide)
                (by simp [hr3, hr2, hr1, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx5P, hx19P, Nat.mod_eq_of_lt hS4lt])
            obtain ⟨d5, hd5, hpc5, hcd5, hm5, hc5, hr5⟩ :=
              exec_ANDI d4 100 .x29 .x29 1#12 1#64 hpc4 (by rw [hcd4, hcd3, hcd2, hcdD1]) rfl (by decide) (by decide)
                (by simp [hr4]; exact hBit1)
            obtain ⟨d6, hd6, hpc6, hcd6, hm6, hc6, hr6⟩ :=
              exec_BEQ_not d5 101 .x29 .x0 (BitVec.ofInt 13 (-284)) hpc5 (by rw [hcd5, hcd4, hcd3, hcd2, hcdD1]) rfl (by decide) (by decide)
                (by simp [hr5])
            have hcdD6 : d6.code = loadWords CODE_BASE candidateWords := by rw [hcd6, hcd5, hcd4, hcd3, hcd2, hcdD1]
            have hOutD6 : OutSlots d6.mem stW := by rw [hm6, hm5, hm4, hm3, hm2]; exact hOutD1
            -- Insts 102..104: clear pending_ack_*
            obtain ⟨u0, hu0, hpcU0, hcdU0, _, hoU0, hcU0, hrU0⟩ :=
              exec_SD_out d6 102 2 .x0 16#12 stW 0#64 hpc6 hcdD6
                (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx16P])
                (by simp) rfl (by decide) (by decide) (by decide) (by decide) hOutD6
            obtain ⟨u1, hu1, hpcU1, hcdU1, _, hoU1, hcU1, hrU1⟩ :=
              exec_SD_out u0 103 3 .x0 24#12 _ 0#64 hpcU0 (by rw [hcdU0, hcdD6])
                (by simp [hrU0, hr6, hr5, hr4, hr3, hr2, hr1, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx16P])
                (by simp) rfl (by decide) (by decide) (by decide) (by decide) hoU0
            obtain ⟨u2, hu2, hpcU2, hcdU2, _, hoU2, hcU2, hrU2⟩ :=
              exec_SD_out u1 104 4 .x0 32#12 _ 0#64 hpcU1 (by rw [hcdU1, hcdU0, hcdD6])
                (by simp [hrU1, hrU0, hr6, hr5, hr4, hr3, hr2, hr1, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx16P])
                (by simp) rfl (by decide) (by decide) (by decide) (by decide) hoU1
            have hOutPost : OutSlots u2.mem [s0, s1, 0#64, 0#64, 0#64, s5, s6, s7, s8] := by simpa [stW] using hoU2
            have hcdU2' : u2.code = loadWords CODE_BASE candidateWords := by rw [hcdU2, hcdU1, hcdU0, hcdD6]
            obtain ⟨e0, he0, hpcE0, hcdE0, hoE0, hEff0, hcE0, hrE0⟩ :=
              exec_eff1 u2 105 .x13 [s0, s1, 0#64, 0#64, 0#64, s5, s6, s7, s8] a0 hpcU2 hcdU2'
                (by simp [hrU2, hrU1, hrU0, hr6, hr5, hr4, hr3, hr2, hr1, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx17P])
                (by simp [hrU2, hrU1, hrU0, hr6, hr5, hr4, hr3, hr2, hr1, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx13P])
                hOutPost rfl rfl rfl rfl (by decide)
            obtain ⟨sf, hsf, hpcF, hmF, hcF, hx10F, hx11F, hx12F⟩ :=
              step_ok_epilogue e0 109 1#12 a0 hpcE0 (by rw [hcdE0, hcdU2'])
                (by simp [hrE0, hrU2, hrU1, hrU0, hr6, hr5, hr4, hr3, hr2, hr1, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx1P])
                (by simp [hrE0, hrU2, hrU1, hrU0, hr6, hr5, hr4, hr3, hr2, hr1, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx13P])
                rfl rfl rfl rfl (by decide)
            have hPostF : readOutWordsAt standardFrame.outBase sf.mem 9 = [s0, s1, 0#64, 0#64, 0#64, s5, s6, s7, s8] := by rw [hmF]; exact hoE0
            have hPostInv : WorkerInv s0 s1 0#64 0#64 0#64 s5 s6 s7 s8 :=
              ⟨hWInv.cnt_le, hWInv.cnt_pop, hWInv.imsg_lt, by decide, Or.inl rfl, hWInv.hasI_bin,
               hWInv.noI_tag0, hWInv.inI_ok, fun _ => rfl, fun h => by contradiction⟩
            refine ⟨_, sf, [("rmq_ack", [.u64 a0.toNat])],
              stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hPreD1 hd2) hd3) hd4) hd5) hd6) hu0) hu1) hu2) he0) hsf,
              hpcF, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hcF, hcE0, hcU2, hcU1, hcU0, hc6, hc5, hc4, hc3, hc2, hc1, hcQ6, hcQ5, hcQ4, hcQ3, hcQ2, hcQ1, hcQ0, hcP]
              exact ⟨by decide, by decide, by decide, by decide⟩
            · rw [hx12F]; decide
            · have hx12v : (sf.getReg .x12).toNat = 1 := by rw [hx12F]; decide
              rw [hx12v, hmF, hEff0]; rfl
            · dsimp only [List.length]; rw [hPostF]; exact inv_make _ _ _ _ _ _ _ _ _ hPostInv
            · dsimp only [List.length]; rw [hPostF, hx10F, hx11F]
              refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl, [("tag", .u64 a0.toNat)], rfl, ?_, ?_, ?_, ?_, ?_⟩
              · intro sf' hsf' hNotC
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf' hNotC
                rcases hsf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> simp at hNotC
              · unfold evalProp
                simp [hP1, hTagEq, hS4lt, hMod1, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, envLookup, evalBinOp, evalValEq, u64InRange]
              · rfl
              · unfold evalProp
                simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, envBind, envLookup, evalBinOp, evalValEq, u64InRange]
              · intro c hc; simp at hc
          · -- REJECT: tag != pending_ack_tag
            obtain ⟨dr, hdr, hpcR, hcdR, hmR, hcR, hrR⟩ :=
              exec_BNE_taken d2 98 30 .x13 .x18 (BitVec.ofInt 13 (-272)) hpc2 (by rw [hcd2, hcdD1]) rfl (by decide) (by decide)
                (by simp [hr2, hr1, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx13P, hx18P, hTagEq]) (by decide) (by decide)
            have hTagNe : a0.toNat ≠ s3.toNat := fun he => hTagEq (BitVec.eq_of_toNat_eq he)
            exact close_reject_goal _ rfl rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 3 (by decide) (by decide) m0 dr _
              (stepN_trans (stepN_trans hPreD1 hd2) hdr)
              hpcR (by rw [hcdR, hcd2, hcdD1])
              (by simp [hrR, hr2, hr1, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx1P])
              (by rw [hmR, hm2]; exact hOutD1)
              (by rw [hcR, hc2, hc1, hcQ6, hcQ5, hcQ4, hcQ3, hcQ2, hcQ1, hcQ0, hcP]; exact ⟨by decide, by decide, by decide, by decide⟩)
              hInv (fun pEnv hpEnv hAcc => by
                simp [bindParams, wordToCanonVal] at hpEnv; subst hpEnv
                unfold evalProp at hAcc
                simp [hP1, hTagNe, hWInv.pmsg_lt, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
        · -- REJECT: has_pending_ack != 1
          obtain ⟨dr, hdr, hpcR, hcdR, hmR, hcR, hrR⟩ :=
            exec_BNE_taken d1 97 30 .x7 .x28 (BitVec.ofInt 13 (-268)) hpc1 hcdD1 rfl (by decide) (by decide)
              (by simp [hr1, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx7P, hP1]) (by decide) (by decide)
          have hPne1 : s2.toNat ≠ 1 := fun h1 => hP1 (BitVec.eq_of_toNat_eq (by simpa using h1))
          exact close_reject_goal _ rfl rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 3 (by decide) (by decide) m0 dr _
            (stepN_trans hPreD1 hdr)
            hpcR (by rw [hcdR, hcdD1])
            (by simp [hrR, hr1, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx1P])
            (by rw [hmR]; exact hOutD1)
            (by rw [hcR, hc1, hcQ6, hcQ5, hcQ4, hcQ3, hcQ2, hcQ1, hcQ0, hcP]; exact ⟨by decide, by decide, by decide, by decide⟩)
            hInv (fun pEnv hpEnv hAcc => by
              simp [bindParams, wordToCanonVal] at hpEnv; subst hpEnv
              unfold evalProp at hAcc
              simp [hPne1, hWInv.pmsg_lt, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
      · -- ==================== HANDLER 4: pg_commit_deadlocked ====================
        -- Dispatch 19..27 -> 113
        obtain ⟨q0, hq0, hpcQ0, hcdQ0, hmQ0, hcQ0, hrQ0⟩ :=
          exec_BEQ_not sp 19 .x12 .x0 (BitVec.ofInt 13 60) hpcP hcdP rfl (by decide) (by decide) (by simp [hx12P])
        obtain ⟨q1, hq1, hpcQ1, hcdQ1, hmQ1, hcQ1, hrQ1⟩ :=
          exec_ADDI q0 20 .x28 .x0 1#12 1#64 hpcQ0 (by rw [hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp)
        obtain ⟨q2, hq2, hpcQ2, hcdQ2, hmQ2, hcQ2, hrQ2⟩ :=
          exec_BEQ_not q1 21 .x12 .x28 (BitVec.ofInt 13 168) hpcQ1 (by rw [hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp [hrQ1, hrQ0, hx12P])
        obtain ⟨q3, hq3, hpcQ3, hcdQ3, hmQ3, hcQ3, hrQ3⟩ :=
          exec_ADDI q2 22 .x28 .x0 2#12 2#64 hpcQ2 (by rw [hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp)
        obtain ⟨q4, hq4, hpcQ4, hcdQ4, hmQ4, hcQ4, hrQ4⟩ :=
          exec_BEQ_not q3 23 .x12 .x28 (BitVec.ofInt 13 212) hpcQ3 (by rw [hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp [hrQ3, hrQ2, hrQ1, hrQ0, hx12P])
        obtain ⟨q5, hq5, hpcQ5, hcdQ5, hmQ5, hcQ5, hrQ5⟩ :=
          exec_ADDI q4 24 .x28 .x0 3#12 3#64 hpcQ4 (by rw [hcdQ4, hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp)
        obtain ⟨q6, hq6, hpcQ6, hcdQ6, hmQ6, hcQ6, hrQ6⟩ :=
          exec_BEQ_not q5 25 .x12 .x28 (BitVec.ofInt 13 284) hpcQ5 (by rw [hcdQ5, hcdQ4, hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp [hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx12P])
        obtain ⟨q7, hq7, hpcQ7, hcdQ7, hmQ7, hcQ7, hrQ7⟩ :=
          exec_ADDI q6 26 .x28 .x0 4#12 4#64 hpcQ6 (by rw [hcdQ6, hcdQ5, hcdQ4, hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp)
        obtain ⟨q8, hq8, hpcQ8, hcdQ8, hmQ8, hcQ8, hrQ8⟩ :=
          exec_BEQ_taken q7 27 113 .x12 .x28 (BitVec.ofInt 13 344) hpcQ7 (by rw [hcdQ7, hcdQ6, hcdQ5, hcdQ4, hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp [hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx12P]) (by decide) (by decide)
        obtain ⟨d1, hd1, hpc1, hcd1, hm1, hc1, hr1⟩ :=
          exec_ADDI q8 113 .x28 .x0 1#12 1#64 hpcQ8 (by rw [hcdQ8, hcdQ7, hcdQ6, hcdQ5, hcdQ4, hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp)
        have hcdD1 : d1.code = loadWords CODE_BASE candidateWords := by rw [hcd1, hcdQ8, hcdQ7, hcdQ6, hcdQ5, hcdQ4, hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]
        have hOutD1 : OutSlots d1.mem stW := by rw [hm1, hmQ8, hmQ7, hmQ6, hmQ5, hmQ4, hmQ3, hmQ2, hmQ1, hmQ0]; exact hOutP
        have hPreD1 := stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hsp hq0) hq1) hq2) hq3) hq4) hq5) hq6) hq7) hq8) hd1
        by_cases hI1 : s5 = 1#64
        · obtain ⟨d2, hd2, hpc2, hcd2, hm2, hc2, hr2⟩ :=
            exec_BNE_not d1 114 .x20 .x28 (BitVec.ofInt 13 (-336)) hpc1 hcdD1 rfl (by decide) (by decide)
              (by simp [hr1, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx20P, hI1])
          by_cases hTagEq : a0 = s6
          · obtain ⟨d3, hd3, hpc3, hcd3, hm3, hc3, hr3⟩ :=
              exec_BNE_not d2 115 .x13 .x21 (BitVec.ofInt 13 (-340)) hpc2 (by rw [hcd2, hcdD1]) rfl (by decide) (by decide)
                (by simp [hr2, hr1, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx13P, hx21P, hTagEq])
            have hcdD3 : d3.code = loadWords CODE_BASE candidateWords := by rw [hcd3, hcd2, hcdD1]
            have hOutD3 : OutSlots d3.mem stW := by rw [hm3, hm2]; exact hOutD1
            obtain ⟨u0, hu0, hpcU0, hcdU0, _, hoU0, hcU0, hrU0⟩ :=
              exec_SD_out d3 116 5 .x0 40#12 stW 0#64 hpc3 hcdD3 (by simp [hr3, hr2, hr1, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx16P]) (by simp) rfl (by decide) (by decide) (by decide) (by decide) hOutD3
            obtain ⟨u1, hu1, hpcU1, hcdU1, _, hoU1, hcU1, hrU1⟩ :=
              exec_SD_out u0 117 6 .x0 48#12 _ 0#64 hpcU0 (by rw [hcdU0, hcdD3]) (by simp [hrU0, hr3, hr2, hr1, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx16P]) (by simp) rfl (by decide) (by decide) (by decide) (by decide) hoU0
            obtain ⟨u2, hu2, hpcU2, hcdU2, _, hoU2, hcU2, hrU2⟩ :=
              exec_SD_out u1 118 7 .x0 56#12 _ 0#64 hpcU1 (by rw [hcdU1, hcdU0, hcdD3]) (by simp [hrU1, hrU0, hr3, hr2, hr1, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx16P]) (by simp) rfl (by decide) (by decide) (by decide) (by decide) hoU1
            obtain ⟨u3, hu3, hpcU3, hcdU3, _, hoU3, hcU3, hrU3⟩ :=
              exec_SD_out u2 119 8 .x0 64#12 _ 0#64 hpcU2 (by rw [hcdU2, hcdU1, hcdU0, hcdD3]) (by simp [hrU2, hrU1, hrU0, hr3, hr2, hr1, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx16P]) (by simp) rfl (by decide) (by decide) (by decide) (by decide) hoU2
            have hOutPost : OutSlots u3.mem [s0, s1, s2, s3, s4, 0#64, 0#64, 0#64, 0#64] := by simpa [stW] using hoU3
            have hcdU3' : u3.code = loadWords CODE_BASE candidateWords := by rw [hcdU3, hcdU2, hcdU1, hcdU0, hcdD3]
            obtain ⟨e0, he0, hpcE0, hcdE0, hoE0, hEff0, hcE0, hrE0⟩ :=
              exec_eff2 u3 120 [s0, s1, s2, s3, s4, 0#64, 0#64, 0#64, 0#64] a0 hpcU3 hcdU3'
                (by simp [hrU3, hrU2, hrU1, hrU0, hr3, hr2, hr1, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx17P])
                (by simp [hrU3, hrU2, hrU1, hrU0, hr3, hr2, hr1, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx13P])
                (by simp [hrU3, hrU2, hrU1, hrU0, hr3, hr2, hr1])
                hOutPost rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
            obtain ⟨sf, hsf, hpcF, hmF, hcF, hx10F, hx11F, hx12F⟩ :=
              step_ok_epilogue e0 128 2#12 a0 hpcE0 (by rw [hcdE0, hcdU3'])
                (by simp [hrE0, hrU3, hrU2, hrU1, hrU0, hr3, hr2, hr1, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx1P])
                (by simp [hrE0, hrU3, hrU2, hrU1, hrU0, hr3, hr2, hr1, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx13P])
                rfl rfl rfl rfl (by decide)
            have hPostF : readOutWordsAt standardFrame.outBase sf.mem 9 = [s0, s1, s2, s3, s4, 0#64, 0#64, 0#64, 0#64] := by rw [hmF]; exact hoE0
            have hPostInv : WorkerInv s0 s1 s2 s3 s4 0#64 0#64 0#64 0#64 :=
              ⟨hWInv.cnt_le, hWInv.cnt_pop, by decide, hWInv.pmsg_lt, hWInv.hasP_bin, Or.inl rfl,
               fun _ => rfl, fun h => by contradiction, hWInv.noP_tag0, hWInv.inP_ok⟩
            refine ⟨_, sf, [("pg_rollback", [.u64 a0.toNat]), ("rmq_nack_requeue", [.u64 a0.toNat])],
              stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hPreD1 hd2) hd3) hu0) hu1) hu2) hu3) he0) hsf,
              hpcF, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hcF, hcE0, hcU3, hcU2, hcU1, hcU0, hc3, hc2, hc1, hcQ8, hcQ7, hcQ6, hcQ5, hcQ4, hcQ3, hcQ2, hcQ1, hcQ0, hcP]
              exact ⟨by decide, by decide, by decide, by decide⟩
            · rw [hx12F]; decide
            · have hx12v : (sf.getReg .x12).toNat = 2 := by rw [hx12F]; decide
              rw [hx12v, hmF, hEff0]; rfl
            · dsimp only [List.length]; rw [hPostF]; exact inv_make _ _ _ _ _ _ _ _ _ hPostInv
            · dsimp only [List.length]; rw [hPostF, hx10F, hx11F]
              refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), rfl, [("tx_id", .u64 a0.toNat)], rfl, ?_, ?_, ?_, ?_, ?_⟩
              · intro sf' hsf' hNotC
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf' hNotC
                rcases hsf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> simp at hNotC
              · unfold evalProp
                simp [hI1, hTagEq, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, envLookup, evalBinOp, evalValEq, u64InRange]
              · rfl
              · unfold evalProp
                simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, envBind, envLookup, evalBinOp, evalValEq, u64InRange]
              · intro c hc; simp at hc
          · obtain ⟨dr, hdr, hpcR, hcdR, hmR, hcR, hrR⟩ :=
              exec_BNE_taken d2 115 30 .x13 .x21 (BitVec.ofInt 13 (-340)) hpc2 (by rw [hcd2, hcdD1]) rfl (by decide) (by decide)
                (by simp [hr2, hr1, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx13P, hx21P, hTagEq]) (by decide) (by decide)
            have hTagNe : a0.toNat ≠ s6.toNat := fun he => hTagEq (BitVec.eq_of_toNat_eq he)
            exact close_reject_goal _ rfl rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 4 (by decide) (by decide) m0 dr _
              (stepN_trans (stepN_trans hPreD1 hd2) hdr)
              hpcR (by rw [hcdR, hcd2, hcdD1])
              (by simp [hrR, hr2, hr1, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx1P])
              (by rw [hmR, hm2]; exact hOutD1)
              (by rw [hcR, hc2, hc1, hcQ8, hcQ7, hcQ6, hcQ5, hcQ4, hcQ3, hcQ2, hcQ1, hcQ0, hcP]; exact ⟨by decide, by decide, by decide, by decide⟩)
              hInv (fun pEnv hpEnv hAcc => by
                simp [bindParams, wordToCanonVal] at hpEnv; subst hpEnv
                unfold evalProp at hAcc
                simp [hI1, hTagNe, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
        · obtain ⟨dr, hdr, hpcR, hcdR, hmR, hcR, hrR⟩ :=
            exec_BNE_taken d1 114 30 .x20 .x28 (BitVec.ofInt 13 (-336)) hpc1 hcdD1 rfl (by decide) (by decide)
              (by simp [hr1, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx20P, hI1]) (by decide) (by decide)
          have hIne1 : s5.toNat ≠ 1 := fun h1 => hI1 (BitVec.eq_of_toNat_eq (by simpa using h1))
          exact close_reject_goal _ rfl rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 4 (by decide) (by decide) m0 dr _
            (stepN_trans hPreD1 hdr)
            hpcR (by rw [hcdR, hcdD1])
            (by simp [hrR, hr1, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx1P])
            (by rw [hmR]; exact hOutD1)
            (by rw [hcR, hc1, hcQ8, hcQ7, hcQ6, hcQ5, hcQ4, hcQ3, hcQ2, hcQ1, hcQ0, hcP]; exact ⟨by decide, by decide, by decide, by decide⟩)
            hInv (fun pEnv hpEnv hAcc => by
              simp [bindParams, wordToCanonVal] at hpEnv; subst hpEnv
              unfold evalProp at hAcc
              simp [hIne1, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
      · -- ==================== HANDLER 5: pg_commit_timeout_ambiguous ====================
        -- Dispatch 19..29 -> 113
        obtain ⟨q0, hq0, hpcQ0, hcdQ0, hmQ0, hcQ0, hrQ0⟩ :=
          exec_BEQ_not sp 19 .x12 .x0 (BitVec.ofInt 13 60) hpcP hcdP rfl (by decide) (by decide) (by simp [hx12P])
        obtain ⟨q1, hq1, hpcQ1, hcdQ1, hmQ1, hcQ1, hrQ1⟩ :=
          exec_ADDI q0 20 .x28 .x0 1#12 1#64 hpcQ0 (by rw [hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp)
        obtain ⟨q2, hq2, hpcQ2, hcdQ2, hmQ2, hcQ2, hrQ2⟩ :=
          exec_BEQ_not q1 21 .x12 .x28 (BitVec.ofInt 13 168) hpcQ1 (by rw [hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp [hrQ1, hrQ0, hx12P])
        obtain ⟨q3, hq3, hpcQ3, hcdQ3, hmQ3, hcQ3, hrQ3⟩ :=
          exec_ADDI q2 22 .x28 .x0 2#12 2#64 hpcQ2 (by rw [hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp)
        obtain ⟨q4, hq4, hpcQ4, hcdQ4, hmQ4, hcQ4, hrQ4⟩ :=
          exec_BEQ_not q3 23 .x12 .x28 (BitVec.ofInt 13 212) hpcQ3 (by rw [hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp [hrQ3, hrQ2, hrQ1, hrQ0, hx12P])
        obtain ⟨q5, hq5, hpcQ5, hcdQ5, hmQ5, hcQ5, hrQ5⟩ :=
          exec_ADDI q4 24 .x28 .x0 3#12 3#64 hpcQ4 (by rw [hcdQ4, hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp)
        obtain ⟨q6, hq6, hpcQ6, hcdQ6, hmQ6, hcQ6, hrQ6⟩ :=
          exec_BEQ_not q5 25 .x12 .x28 (BitVec.ofInt 13 284) hpcQ5 (by rw [hcdQ5, hcdQ4, hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp [hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx12P])
        obtain ⟨q7, hq7, hpcQ7, hcdQ7, hmQ7, hcQ7, hrQ7⟩ :=
          exec_ADDI q6 26 .x28 .x0 4#12 4#64 hpcQ6 (by rw [hcdQ6, hcdQ5, hcdQ4, hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp)
        obtain ⟨q8, hq8, hpcQ8, hcdQ8, hmQ8, hcQ8, hrQ8⟩ :=
          exec_BEQ_not q7 27 .x12 .x28 (BitVec.ofInt 13 344) hpcQ7 (by rw [hcdQ7, hcdQ6, hcdQ5, hcdQ4, hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp [hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx12P])
        obtain ⟨q9, hq9, hpcQ9, hcdQ9, hmQ9, hcQ9, hrQ9⟩ :=
          exec_ADDI q8 28 .x28 .x0 5#12 5#64 hpcQ8 (by rw [hcdQ8, hcdQ7, hcdQ6, hcdQ5, hcdQ4, hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp)
        obtain ⟨q10, hq10, hpcQ10, hcdQ10, hmQ10, hcQ10, hrQ10⟩ :=
          exec_BEQ_taken q9 29 113 .x12 .x28 (BitVec.ofInt 13 336) hpcQ9 (by rw [hcdQ9, hcdQ8, hcdQ7, hcdQ6, hcdQ5, hcdQ4, hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp [hrQ9, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx12P]) (by decide) (by decide)
        obtain ⟨d1, hd1, hpc1, hcd1, hm1, hc1, hr1⟩ :=
          exec_ADDI q10 113 .x28 .x0 1#12 1#64 hpcQ10 (by rw [hcdQ10, hcdQ9, hcdQ8, hcdQ7, hcdQ6, hcdQ5, hcdQ4, hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]) rfl (by decide) (by decide) (by simp)
        have hcdD1 : d1.code = loadWords CODE_BASE candidateWords := by rw [hcd1, hcdQ10, hcdQ9, hcdQ8, hcdQ7, hcdQ6, hcdQ5, hcdQ4, hcdQ3, hcdQ2, hcdQ1, hcdQ0, hcdP]
        have hOutD1 : OutSlots d1.mem stW := by rw [hm1, hmQ10, hmQ9, hmQ8, hmQ7, hmQ6, hmQ5, hmQ4, hmQ3, hmQ2, hmQ1, hmQ0]; exact hOutP
        have hPreD1 := stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hsp hq0) hq1) hq2) hq3) hq4) hq5) hq6) hq7) hq8) hq9) hq10) hd1
        by_cases hI1 : s5 = 1#64
        · obtain ⟨d2, hd2, hpc2, hcd2, hm2, hc2, hr2⟩ :=
            exec_BNE_not d1 114 .x20 .x28 (BitVec.ofInt 13 (-336)) hpc1 hcdD1 rfl (by decide) (by decide)
              (by simp [hr1, hrQ10, hrQ9, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx20P, hI1])
          by_cases hTagEq : a0 = s6
          · obtain ⟨d3, hd3, hpc3, hcd3, hm3, hc3, hr3⟩ :=
              exec_BNE_not d2 115 .x13 .x21 (BitVec.ofInt 13 (-340)) hpc2 (by rw [hcd2, hcdD1]) rfl (by decide) (by decide)
                (by simp [hr2, hr1, hrQ10, hrQ9, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx13P, hx21P, hTagEq])
            have hcdD3 : d3.code = loadWords CODE_BASE candidateWords := by rw [hcd3, hcd2, hcdD1]
            have hOutD3 : OutSlots d3.mem stW := by rw [hm3, hm2]; exact hOutD1
            obtain ⟨u0, hu0, hpcU0, hcdU0, _, hoU0, hcU0, hrU0⟩ :=
              exec_SD_out d3 116 5 .x0 40#12 stW 0#64 hpc3 hcdD3 (by simp [hr3, hr2, hr1, hrQ10, hrQ9, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx16P]) (by simp) rfl (by decide) (by decide) (by decide) (by decide) hOutD3
            obtain ⟨u1, hu1, hpcU1, hcdU1, _, hoU1, hcU1, hrU1⟩ :=
              exec_SD_out u0 117 6 .x0 48#12 _ 0#64 hpcU0 (by rw [hcdU0, hcdD3]) (by simp [hrU0, hr3, hr2, hr1, hrQ10, hrQ9, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx16P]) (by simp) rfl (by decide) (by decide) (by decide) (by decide) hoU0
            obtain ⟨u2, hu2, hpcU2, hcdU2, _, hoU2, hcU2, hrU2⟩ :=
              exec_SD_out u1 118 7 .x0 56#12 _ 0#64 hpcU1 (by rw [hcdU1, hcdU0, hcdD3]) (by simp [hrU1, hrU0, hr3, hr2, hr1, hrQ10, hrQ9, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx16P]) (by simp) rfl (by decide) (by decide) (by decide) (by decide) hoU1
            obtain ⟨u3, hu3, hpcU3, hcdU3, _, hoU3, hcU3, hrU3⟩ :=
              exec_SD_out u2 119 8 .x0 64#12 _ 0#64 hpcU2 (by rw [hcdU2, hcdU1, hcdU0, hcdD3]) (by simp [hrU2, hrU1, hrU0, hr3, hr2, hr1, hrQ10, hrQ9, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx16P]) (by simp) rfl (by decide) (by decide) (by decide) (by decide) hoU2
            have hOutPost : OutSlots u3.mem [s0, s1, s2, s3, s4, 0#64, 0#64, 0#64, 0#64] := by simpa [stW] using hoU3
            have hcdU3' : u3.code = loadWords CODE_BASE candidateWords := by rw [hcdU3, hcdU2, hcdU1, hcdU0, hcdD3]
            obtain ⟨e0, he0, hpcE0, hcdE0, hoE0, hEff0, hcE0, hrE0⟩ :=
              exec_eff2 u3 120 [s0, s1, s2, s3, s4, 0#64, 0#64, 0#64, 0#64] a0 hpcU3 hcdU3'
                (by simp [hrU3, hrU2, hrU1, hrU0, hr3, hr2, hr1, hrQ10, hrQ9, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx17P])
                (by simp [hrU3, hrU2, hrU1, hrU0, hr3, hr2, hr1, hrQ10, hrQ9, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx13P])
                (by simp [hrU3, hrU2, hrU1, hrU0, hr3, hr2, hr1])
                hOutPost rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
            obtain ⟨sf, hsf, hpcF, hmF, hcF, hx10F, hx11F, hx12F⟩ :=
              step_ok_epilogue e0 128 2#12 a0 hpcE0 (by rw [hcdE0, hcdU3'])
                (by simp [hrE0, hrU3, hrU2, hrU1, hrU0, hr3, hr2, hr1, hrQ10, hrQ9, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx1P])
                (by simp [hrE0, hrU3, hrU2, hrU1, hrU0, hr3, hr2, hr1, hrQ10, hrQ9, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx13P])
                rfl rfl rfl rfl (by decide)
            have hPostF : readOutWordsAt standardFrame.outBase sf.mem 9 = [s0, s1, s2, s3, s4, 0#64, 0#64, 0#64, 0#64] := by rw [hmF]; exact hoE0
            have hPostInv : WorkerInv s0 s1 s2 s3 s4 0#64 0#64 0#64 0#64 :=
              ⟨hWInv.cnt_le, hWInv.cnt_pop, by decide, hWInv.pmsg_lt, hWInv.hasP_bin, Or.inl rfl,
               fun _ => rfl, fun h => by contradiction, hWInv.noP_tag0, hWInv.inP_ok⟩
            refine ⟨_, sf, [("pg_rollback", [.u64 a0.toNat]), ("rmq_nack_requeue", [.u64 a0.toNat])],
              stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hPreD1 hd2) hd3) hu0) hu1) hu2) hu3) he0) hsf,
              hpcF, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hcF, hcE0, hcU3, hcU2, hcU1, hcU0, hc3, hc2, hc1, hcQ10, hcQ9, hcQ8, hcQ7, hcQ6, hcQ5, hcQ4, hcQ3, hcQ2, hcQ1, hcQ0, hcP]
              exact ⟨by decide, by decide, by decide, by decide⟩
            · rw [hx12F]; decide
            · have hx12v : (sf.getReg .x12).toNat = 2 := by rw [hx12F]; decide
              rw [hx12v, hmF, hEff0]; rfl
            · dsimp only [List.length]; rw [hPostF]; exact inv_make _ _ _ _ _ _ _ _ _ hPostInv
            · dsimp only [List.length]; rw [hPostF, hx10F, hx11F]
              refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), rfl, [("tx_id", .u64 a0.toNat)], rfl, ?_, ?_, ?_, ?_, ?_⟩
              · intro sf' hsf' hNotC
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf' hNotC
                rcases hsf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> simp at hNotC
              · unfold evalProp
                simp [hI1, hTagEq, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, envLookup, evalBinOp, evalValEq, u64InRange]
              · rfl
              · unfold evalProp
                simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, wordsToStateEnv, wordToCanonVal, envBind, envLookup, evalBinOp, evalValEq, u64InRange]
              · intro c hc; simp at hc
          · obtain ⟨dr, hdr, hpcR, hcdR, hmR, hcR, hrR⟩ :=
              exec_BNE_taken d2 115 30 .x13 .x21 (BitVec.ofInt 13 (-340)) hpc2 (by rw [hcd2, hcdD1]) rfl (by decide) (by decide)
                (by simp [hr2, hr1, hrQ10, hrQ9, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx13P, hx21P, hTagEq]) (by decide) (by decide)
            have hTagNe : a0.toNat ≠ s6.toNat := fun he => hTagEq (BitVec.eq_of_toNat_eq he)
            exact close_reject_goal _ rfl rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 5 (by decide) (by decide) m0 dr _
              (stepN_trans (stepN_trans hPreD1 hd2) hdr)
              hpcR (by rw [hcdR, hcd2, hcdD1])
              (by simp [hrR, hr2, hr1, hrQ10, hrQ9, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx1P])
              (by rw [hmR, hm2]; exact hOutD1)
              (by rw [hcR, hc2, hc1, hcQ10, hcQ9, hcQ8, hcQ7, hcQ6, hcQ5, hcQ4, hcQ3, hcQ2, hcQ1, hcQ0, hcP]; exact ⟨by decide, by decide, by decide, by decide⟩)
              hInv (fun pEnv hpEnv hAcc => by
                simp [bindParams, wordToCanonVal] at hpEnv; subst hpEnv
                unfold evalProp at hAcc
                simp [hI1, hTagNe, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)
        · obtain ⟨dr, hdr, hpcR, hcdR, hmR, hcR, hrR⟩ :=
            exec_BNE_taken d1 114 30 .x20 .x28 (BitVec.ofInt 13 (-336)) hpc1 hcdD1 rfl (by decide) (by decide)
              (by simp [hr1, hrQ10, hrQ9, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx20P, hI1]) (by decide) (by decide)
          have hIne1 : s5.toNat ≠ 1 := fun h1 => hI1 (BitVec.eq_of_toNat_eq (by simpa using h1))
          exact close_reject_goal _ rfl rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) s0 s1 s2 s3 s4 s5 s6 s7 s8 a0 a1 a2 5 (by decide) (by decide) m0 dr _
            (stepN_trans hPreD1 hdr)
            hpcR (by rw [hcdR, hcdD1])
            (by simp [hrR, hr1, hrQ10, hrQ9, hrQ8, hrQ7, hrQ6, hrQ5, hrQ4, hrQ3, hrQ2, hrQ1, hrQ0, hx1P])
            (by rw [hmR]; exact hOutD1)
            (by rw [hcR, hc1, hcQ10, hcQ9, hcQ8, hcQ7, hcQ6, hcQ5, hcQ4, hcQ3, hcQ2, hcQ1, hcQ0, hcP]; exact ⟨by decide, by decide, by decide, by decide⟩)
            hInv (fun pEnv hpEnv hAcc => by
              simp [bindParams, wordToCanonVal] at hpEnv; subst hpEnv
              unfold evalProp at hAcc
              simp [hIne1, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, mkEnv, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc)

theorem candidate_budget_ok :
  WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 9 9 := by
  refine ⟨rfl, rfl, rfl, by decide, ⟨by decide, by decide, by decide, by decide⟩,
          by rw [candidateWords_length]; decide, by decide, by decide, by rw [candidateWords_length]; decide, by decide, ?_, ?_, ?_⟩
  · intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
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
      have hEval : evalExpr CANON_EVAL_FUEL s0 ([("delivery_tag", .u64 1), ("msg_id", .u64 0)] ++ s0) s0
          (.binOp .eq (.binOp .bitAnd (.binOp .shr (.var "processed_mask") (.var "msg_id")) (.u64Lit 1)) (.u64Lit 1)) = some (.bool false) := rfl
      unfold evalProp at hacc
      rw [hEval] at hacc
      simp at hacc
    · refine ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, [("delivery_tag", .u64 1), ("msg_id", .u64 0)], rfl, fun _ _ _ => rfl, ?_, rfl, rfl⟩
      intro hacc
      have hEval : evalExpr CANON_EVAL_FUEL s0 ([("delivery_tag", .u64 1), ("msg_id", .u64 0)] ++ s0) s0
          (.binOp .eq (.binOp .bitAnd (.binOp .shr (.var "processed_mask") (.var "msg_id")) (.u64Lit 1)) (.u64Lit 1)) = some (.bool false) := rfl
      unfold evalProp at hacc
      rw [hEval] at hacc
      simp at hacc

end RmqPgWorkerRv64Proof

