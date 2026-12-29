//! v3 Fault-Injecting External Service Simulators (`extern` Postgres & RabbitMQ).
//!
//! Executes real verified RV64IM worker binaries (such as `rmq_pg_worker.bin`) via
//! `wrela_admit::elf::run_verified_binary` against deterministic `MockPostgres` and
//! `MockRabbitMq` fault injectors modeling `[ASSUMED]` external contracts from
//! `specs/vocabs/vocab_postgres.wrela` and `specs/vocabs/vocab_rabbitmq.wrela`:
//! - Postgres deadlocks (`PgCommitOutcome::Deadlocked`)
//! - Postgres ambiguous commit timeouts (`PgCommitOutcome::TimeoutAmbiguous`, where Postgres
//!   durably commits the row BEFORE returning a timeout!)
//! - RabbitMQ at-least-once duplicate deliveries (`duplicate_delivery_rate`)
//! - RabbitMQ delivery reordering (`reorder_rate`)
//! - Pre-`fsync` worker crashes and invalid-call atomic rejections
//!
//! Enforces as hard safety violations:
//! - ZERO double-writes in `MockPostgres` (`write_count == 1` for every committed `msg_id`,
//!   and zero redundant `PG_COMMIT` emissions for already-confirmed messages)
//! - STRICT `PG_COMMIT` happens-before `RMQ_ACK` ordering in `MockRabbitMq`
//! - Bit-exact SHA-256 `trace_digest` determinism across identical seeds.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::path::Path;

use wrela_admit::cas::CasStore;
use wrela_admit::elf::{
    ElfMode, VerifiedRunOutput, encode_program_bytes, read_program_file, run_verified_binary,
};
use wrela_admit::json::JsonValue;
use wrela_admit::kernel_id::CoreKernelId;
use wrela_policy::bridge::{to_admit_behavior_id, to_admit_deploy_id};
use wrela_spec::{
    CheckedSpec, Digest, Hasher, LoweredExtendedSpec, LoweredSpec, LoweredV3Stmt, sha256,
};

use crate::SplitMix64;

const EXTERN_SIM_TRACE_DOMAIN: &str = "wrela.dst.extern_sim.v1";

/// Canonical effect tag for Postgres commit emitted by legacy 2-word `rmq_pg_worker.bin`.
pub const TAG_PG_COMMIT: u64 = 1;
/// Canonical effect tag for RabbitMQ ACK emitted by legacy 2-word `rmq_pg_worker.bin`.
pub const TAG_RMQ_ACK: u64 = 2;
/// Optional rollback effect tag (legacy 2-word protocol).
pub const TAG_PG_ROLLBACK: u64 = 3;
/// Optional NACK-requeue effect tag (legacy 2-word protocol).
pub const TAG_RMQ_NACK: u64 = 4;

/// Canonical 3-handler `specs/machines/rmq_pg_worker.wrela` effect tags (matching `v3_lower.rs`).
pub const TAG_V3_PG_BEGIN: u64 = 0;
pub const TAG_V3_PG_UPSERT_IF_ABSENT: u64 = 1;
pub const TAG_V3_PG_COMMIT: u64 = 2;
pub const TAG_V3_RMQ_ACK: u64 = 3;
pub const TAG_V3_PG_ROLLBACK: u64 = 4;
pub const TAG_V3_RMQ_NACK_REQUEUE: u64 = 5;

/// State layout constants for the full 3-handler `specs/machines/rmq_pg_worker.wrela` machine:
/// - `[0]`: `durable processed_ids : Bitset<64>`
/// - `[1..65]`: `durable committed_val : Array<U64>[64]`
/// - `[65..129]`: `durable write_count : Array<U64>[64]`
/// - `[129]`: `ephemeral has_inflight : Bool`
/// - `[130]`: `ephemeral inflight_tag : U64`
/// - `[131]`: `ephemeral inflight_msg : U64`
/// - `[132]`: `ephemeral inflight_payload : U64`
pub const RMQ_PG_V3_STATE_WORDS: usize = 133;
pub const RMQ_PG_V3_DURABLE_WORDS: usize = 129;
pub const RMQ_PG_V3_IDX_HAS_INFLIGHT: usize = 129;
pub const RMQ_PG_V3_IDX_INFLIGHT_TAG: usize = 130;
pub const RMQ_PG_V3_IDX_INFLIGHT_MSG: usize = 131;
pub const RMQ_PG_V3_IDX_INFLIGHT_PAYLOAD: usize = 132;

/// Worker ABI protocol executed by `ExternFaultSim`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExternWorkerProtocol {
    /// Cleanly detect 133-word 3-handler `rmq_pg_worker` vs legacy 2-word 1-handler layout.
    Auto,
    /// Legacy 2-word 1-handler worker (`cmd=0`, state `[processed_ids, committed_count]`).
    LegacyTwoWord,
    /// Full 133-word 3-handler `rmq_pg_worker.wrela` protocol (`cmd=0 begin_delivery`,
    /// `cmd=1 ack_duplicate`, `cmd=2 on_pg_commit_result`), where the worker binary itself
    /// performs rollback/nack on Postgres deadlock or ambiguous timeout.
    ThreeHandlerRmqPg,
}

impl ExternWorkerProtocol {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::LegacyTwoWord => "legacy_two_word",
            Self::ThreeHandlerRmqPg => "three_handler_rmq_pg",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "auto" => Ok(Self::Auto),
            "legacy" | "legacy_two_word" | "two-word" => Ok(Self::LegacyTwoWord),
            "three-handler" | "three_handler" | "three_handler_rmq_pg" | "v3" => {
                Ok(Self::ThreeHandlerRmqPg)
            }
            other => Err(format!(
                "invalid --protocol '{other}' (expected 'auto', 'legacy', or 'three-handler')"
            )),
        }
    }
}

/// Effect tag mapping for the 3-handler `rmq_pg_worker` protocol (derived from `CheckedSpec`
/// or defaulting to canonical `v3_lower.rs` emission order `0..=5`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ThreeHandlerEffectTags {
    pub pg_begin: u64,
    pub pg_upsert_if_absent: u64,
    pub pg_commit: u64,
    pub rmq_ack: u64,
    pub pg_rollback: u64,
    pub rmq_nack_requeue: u64,
}

impl Default for ThreeHandlerEffectTags {
    fn default() -> Self {
        Self {
            pg_begin: TAG_V3_PG_BEGIN,
            pg_upsert_if_absent: TAG_V3_PG_UPSERT_IF_ABSENT,
            pg_commit: TAG_V3_PG_COMMIT,
            rmq_ack: TAG_V3_RMQ_ACK,
            pg_rollback: TAG_V3_PG_ROLLBACK,
            rmq_nack_requeue: TAG_V3_RMQ_NACK_REQUEUE,
        }
    }
}

impl ThreeHandlerEffectTags {
    fn from_checked_spec(checked: &CheckedSpec) -> Self {
        let mut tags = Self::default();
        let mut map: BTreeMap<String, u64> = BTreeMap::new();
        for eff in checked.effect_decls() {
            map.insert(eff.name.clone(), eff.tag);
        }
        if let Some(LoweredExtendedSpec::Machine(m)) = &checked.lowered_v3 {
            for eff in &m.effects {
                map.entry(eff.name.clone()).or_insert(eff.tag);
            }
            for h in &m.handlers {
                collect_v3_emit_tags(&h.stmts, &mut map);
            }
        }
        if let Some(&t) = map.get("pg_begin") {
            tags.pg_begin = t;
        }
        if let Some(&t) = map.get("pg_upsert_if_absent") {
            tags.pg_upsert_if_absent = t;
        }
        if let Some(&t) = map.get("pg_commit") {
            tags.pg_commit = t;
        }
        if let Some(&t) = map.get("rmq_ack") {
            tags.rmq_ack = t;
        }
        if let Some(&t) = map.get("pg_rollback") {
            tags.pg_rollback = t;
        }
        if let Some(&t) = map.get("rmq_nack_requeue") {
            tags.rmq_nack_requeue = t;
        }
        tags
    }
}

fn collect_v3_emit_tags(stmts: &[LoweredV3Stmt], out: &mut BTreeMap<String, u64>) {
    for stmt in stmts {
        match stmt {
            LoweredV3Stmt::EmitEff { name, tag, .. } => {
                out.entry(name.clone()).or_insert(*tag);
            }
            LoweredV3Stmt::IfElse { thens, elses, .. } => {
                collect_v3_emit_tags(thens, out);
                collect_v3_emit_tags(elses, out);
            }
            _ => {}
        }
    }
}

/// Simulated Postgres commit outcome matching `vocab Postgres { enum PgCommitOutcome }`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PgCommitOutcome {
    Committed,
    Deadlocked,
    TimeoutAmbiguous,
}

impl PgCommitOutcome {
    const fn tag_byte(self) -> u8 {
        match self {
            Self::Committed => 1,
            Self::Deadlocked => 2,
            Self::TimeoutAmbiguous => 3,
        }
    }

    /// Canonical ABI discriminant passed as `outcome` to `on_pg_commit_result(tx_id, outcome)`
    /// (`Committed = 0`, `Deadlocked = 1`, `TimeoutAmbiguous = 2`).
    pub const fn to_discriminant(self) -> u64 {
        match self {
            Self::Committed => 0,
            Self::Deadlocked => 1,
            Self::TimeoutAmbiguous => 2,
        }
    }
}

/// One durably committed row inside `MockPostgres`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PgRow {
    pub msg_id: u64,
    pub amount: u64,
    pub commit_seq: u64,
    pub tx_id: u64,
    pub write_count: u64,
}

/// Hard safety or protocol violation detected by `ExternFaultSim`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExternViolation {
    DoubleWrite {
        step: usize,
        msg_id: u64,
        existing_amount: u64,
        attempted_amount: u64,
        tx_id: u64,
        detail: String,
    },
    AckBeforeCommit {
        step: usize,
        delivery_tag: u64,
        msg_id: u64,
        detail: String,
    },
    UndeclaredEffect {
        step: usize,
        tag: u64,
    },
    RejectedStateMutation {
        step: usize,
        status: u64,
    },
    RejectedEmittedEffects {
        step: usize,
        status: u64,
        count: usize,
    },
    StateInvariantViolation {
        step: usize,
        detail: String,
    },
}

impl fmt::Display for ExternViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DoubleWrite {
                step,
                msg_id,
                existing_amount,
                attempted_amount,
                tx_id,
                detail,
            } => write!(
                f,
                "extern safety violation [DOUBLE-WRITE] at step {step}: msg_id={msg_id}, tx_id={tx_id}, existing_amount={existing_amount}, attempted_amount={attempted_amount} ({detail})"
            ),
            Self::AckBeforeCommit {
                step,
                delivery_tag,
                msg_id,
                detail,
            } => write!(
                f,
                "extern ordering violation [ACK-BEFORE-COMMIT] at step {step}: delivery_tag={delivery_tag}, msg_id={msg_id} ({detail})"
            ),
            Self::UndeclaredEffect { step, tag } => write!(
                f,
                "extern protocol violation at step {step}: undeclared effect tag {tag}"
            ),
            Self::RejectedStateMutation { step, status } => write!(
                f,
                "extern protocol violation at step {step}: rejected transition (status={status}) mutated worker state"
            ),
            Self::RejectedEmittedEffects {
                step,
                status,
                count,
            } => write!(
                f,
                "extern protocol violation at step {step}: rejected transition (status={status}) emitted {count} effect(s)"
            ),
            Self::StateInvariantViolation { step, detail } => write!(
                f,
                "extern state invariant violation at step {step}: {detail}"
            ),
        }
    }
}

impl std::error::Error for ExternViolation {}

/// Fault-injecting PostgreSQL simulator tracking committed `(msg_id, amount)` rows.
///
/// Models `vocab Postgres`:
/// - Injects `deadlock_rate` (rolls back with zero durable writes)
/// - Injects `ambiguous_commit_timeout_rate` (durably commits the row BEFORE returning
///   `TimeoutAmbiguous`, testing idempotent recovery via `pg_upsert_if_absent`)
/// - Detects ANY double-write (redundant `PG_COMMIT` after worker-confirmed durability, or
///   any conflicting payload overwrite for an already-committed `msg_id`) as a hard safety violation!
#[derive(Debug, Clone)]
pub struct MockPostgres {
    deadlock_rate: u8,
    ambiguous_commit_timeout_rate: u8,
    rows: BTreeMap<u64, PgRow>,
    confirmed_msgs: BTreeSet<u64>,
    ambiguous_msgs: BTreeSet<u64>,
    pub commits_attempted: u64,
    pub commits_succeeded: u64,
    pub deadlocks_injected: u64,
    pub ambiguous_timeouts_injected: u64,
    pub idempotent_upsert_dedups: u64,
    pub double_write_violations: u64,
}

impl MockPostgres {
    pub fn new(deadlock_rate: u8, ambiguous_commit_timeout_rate: u8) -> Result<Self, String> {
        if deadlock_rate > 100 {
            return Err(format!(
                "deadlock_rate ({deadlock_rate}) must be in 0..=100"
            ));
        }
        if ambiguous_commit_timeout_rate > 100 {
            return Err(format!(
                "ambiguous_commit_timeout_rate ({ambiguous_commit_timeout_rate}) must be in 0..=100"
            ));
        }
        Ok(Self {
            deadlock_rate,
            ambiguous_commit_timeout_rate,
            rows: BTreeMap::new(),
            confirmed_msgs: BTreeSet::new(),
            ambiguous_msgs: BTreeSet::new(),
            commits_attempted: 0,
            commits_succeeded: 0,
            deadlocks_injected: 0,
            ambiguous_timeouts_injected: 0,
            idempotent_upsert_dedups: 0,
            double_write_violations: 0,
        })
    }

    /// Attempts a parameterized transactional upsert/commit for `(msg_id, amount)`.
    pub fn execute_commit(
        &mut self,
        step: usize,
        tx_id: u64,
        msg_id: u64,
        amount: u64,
        global_seq: u64,
        rng: &mut SplitMix64,
    ) -> Result<PgCommitOutcome, ExternViolation> {
        self.commits_attempted += 1;

        // Hard safety check 1: worker already received durable commit confirmation for `msg_id`
        // and STILL attempted another Postgres write!
        if self.confirmed_msgs.contains(&msg_id) {
            self.double_write_violations += 1;
            let existing_amount = if let Some(existing) = self.rows.get_mut(&msg_id) {
                existing.write_count = existing.write_count.saturating_add(1);
                existing.amount
            } else {
                0
            };
            return Err(ExternViolation::DoubleWrite {
                step,
                msg_id,
                existing_amount,
                attempted_amount: amount,
                tx_id,
                detail: "worker emitted duplicate PG_COMMIT for already-confirmed msg_id"
                    .to_string(),
            });
        }

        // Case 2: `msg_id` was durably committed earlier during an ambiguous timeout or
        // pre-fsync worker crash — retry resolves via `pg_upsert_if_absent` (ON CONFLICT DO NOTHING)
        // iff the payload matches; conflicting payload or non-ambiguous duplicate is a hard
        // double-write violation!
        if let Some(existing) = self.rows.get_mut(&msg_id) {
            if !self.ambiguous_msgs.contains(&msg_id) {
                existing.write_count = existing.write_count.saturating_add(1);
                let existing_amount = existing.amount;
                self.double_write_violations += 1;
                return Err(ExternViolation::DoubleWrite {
                    step,
                    msg_id,
                    existing_amount,
                    attempted_amount: amount,
                    tx_id,
                    detail: "attempted second write to non-ambiguous committed row".to_string(),
                });
            }
            if existing.amount != amount {
                existing.write_count = existing.write_count.saturating_add(1);
                let existing_amount = existing.amount;
                self.double_write_violations += 1;
                return Err(ExternViolation::DoubleWrite {
                    step,
                    msg_id,
                    existing_amount,
                    attempted_amount: amount,
                    tx_id,
                    detail:
                        "ambiguous retry attempted to overwrite committed row with different amount"
                            .to_string(),
                });
            }

            if rng.chance_percent(self.deadlock_rate) {
                self.deadlocks_injected += 1;
                return Ok(PgCommitOutcome::Deadlocked);
            }
            if rng.chance_percent(self.ambiguous_commit_timeout_rate) {
                self.ambiguous_timeouts_injected += 1;
                return Ok(PgCommitOutcome::TimeoutAmbiguous);
            }

            // Primary-key `ON CONFLICT (msg_id) DO NOTHING`: zero extra write!
            // Cleanly committed now, so clear ambiguity unless a later pre-fsync crash marks it.
            self.ambiguous_msgs.remove(&msg_id);
            self.idempotent_upsert_dedups += 1;
            self.commits_succeeded += 1;
            return Ok(PgCommitOutcome::Committed);
        }

        // Case 3: Fresh unseen `msg_id`.
        if rng.chance_percent(self.deadlock_rate) {
            self.deadlocks_injected += 1;
            return Ok(PgCommitOutcome::Deadlocked);
        }

        // Both TimeoutAmbiguous (commit-then-timeout) and Committed durably persist the row ONCE!
        self.rows.insert(
            msg_id,
            PgRow {
                msg_id,
                amount,
                commit_seq: global_seq,
                tx_id,
                write_count: 1,
            },
        );

        // ONLY mark ambiguous on TimeoutAmbiguous (or an explicit pre-fsync crash via
        // `mark_ambiguous_crash`), NEVER on a clean `Committed` outcome!
        if rng.chance_percent(self.ambiguous_commit_timeout_rate) {
            self.ambiguous_msgs.insert(msg_id);
            self.ambiguous_timeouts_injected += 1;
            return Ok(PgCommitOutcome::TimeoutAmbiguous);
        }

        self.commits_succeeded += 1;
        Ok(PgCommitOutcome::Committed)
    }

    /// Marks `msg_id` as ambiguous after a pre-fsync worker crash following a Postgres commit,
    /// allowing an idempotent `ON CONFLICT DO NOTHING` retry with the identical payload.
    pub fn mark_ambiguous_crash(&mut self, msg_id: u64) {
        if self.rows.contains_key(&msg_id) && !self.confirmed_msgs.contains(&msg_id) {
            self.ambiguous_msgs.insert(msg_id);
        }
    }

    /// Records a hard double-write violation (e.g., >1 `TAG_PG_COMMIT` for the same `msg_id`
    /// within a single transition) and increments `existing.write_count` when present.
    pub fn record_double_write_violation(
        &mut self,
        step: usize,
        tx_id: u64,
        msg_id: u64,
        attempted_amount: u64,
        detail: impl Into<String>,
    ) -> ExternViolation {
        self.double_write_violations += 1;
        let existing_amount = if let Some(existing) = self.rows.get_mut(&msg_id) {
            existing.write_count = existing.write_count.saturating_add(1);
            existing.amount
        } else {
            attempted_amount
        };
        ExternViolation::DoubleWrite {
            step,
            msg_id,
            existing_amount,
            attempted_amount,
            tx_id,
            detail: detail.into(),
        }
    }

    /// Marks `msg_id` as durably acknowledged by the worker (after worker `fsync`).
    /// Any subsequent `PG_COMMIT` for `msg_id` is then flagged as a hard double-write violation.
    pub fn mark_worker_durable(&mut self, msg_id: u64) {
        self.ambiguous_msgs.remove(&msg_id);
        self.confirmed_msgs.insert(msg_id);
    }

    /// Returns the global sequence number at which `msg_id` was durably committed, if any.
    pub fn commit_seq(&self, msg_id: u64) -> Option<u64> {
        self.rows.get(&msg_id).map(|r| r.commit_seq)
    }

    /// Returns all committed `(msg_id -> PgRow)` rows.
    pub fn committed_rows(&self) -> &BTreeMap<u64, PgRow> {
        &self.rows
    }

    /// Verifies that every committed row has `write_count == 1` and zero violations occurred.
    pub fn verify_no_double_writes(&self, step: usize) -> Result<(), ExternViolation> {
        for row in self.rows.values() {
            if row.write_count != 1 {
                return Err(ExternViolation::DoubleWrite {
                    step,
                    msg_id: row.msg_id,
                    existing_amount: row.amount,
                    attempted_amount: row.amount,
                    tx_id: row.tx_id,
                    detail: format!("row write_count={} != 1", row.write_count),
                });
            }
        }
        if self.double_write_violations > 0 {
            return Err(ExternViolation::StateInvariantViolation {
                step,
                detail: format!(
                    "MockPostgres recorded {} double-write violation(s)",
                    self.double_write_violations
                ),
            });
        }
        Ok(())
    }
}

/// One RabbitMQ delivery envelope matching `vocab RabbitMQ { struct RmqDelivery }`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RmqDelivery {
    pub delivery_tag: u64,
    pub msg_id: u64,
    pub payload: u64,
    pub redelivered: bool,
}

/// Recorded acknowledgement entry in `MockRabbitMq`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RmqAckRecord {
    pub delivery_tag: u64,
    pub msg_id: u64,
    pub ack_seq: u64,
}

/// Fault-injecting RabbitMQ simulator enforcing strict Postgres-commit-before-ACK order.
///
/// Models `vocab RabbitMQ`:
/// - Injects `duplicate_delivery_rate` (at-least-once redeliveries under distinct positive tags)
/// - Injects `reorder_rate` (out-of-order queue delivery)
/// - Detects ANY `RMQ_ACK` emitted before `PG_COMMIT` as a hard ordering violation!
#[derive(Debug, Clone)]
pub struct MockRabbitMq {
    duplicate_delivery_rate: u8,
    reorder_rate: u8,
    queue: VecDeque<RmqDelivery>,
    next_delivery_tag: u64,
    delivered_tags: BTreeMap<u64, RmqDelivery>,
    acked_tags: BTreeMap<u64, RmqAckRecord>,
    nacked_tags: BTreeSet<u64>,
    pub enqueued: u64,
    pub delivered: u64,
    pub duplicates_injected: u64,
    pub reorders_injected: u64,
    pub acked: u64,
    pub nacked_requeued: u64,
    pub ack_before_commit_violations: u64,
}

impl MockRabbitMq {
    pub fn new(duplicate_delivery_rate: u8, reorder_rate: u8) -> Result<Self, String> {
        if duplicate_delivery_rate > 100 {
            return Err(format!(
                "duplicate_delivery_rate ({duplicate_delivery_rate}) must be in 0..=100"
            ));
        }
        if reorder_rate > 100 {
            return Err(format!("reorder_rate ({reorder_rate}) must be in 0..=100"));
        }
        Ok(Self {
            duplicate_delivery_rate,
            reorder_rate,
            queue: VecDeque::new(),
            next_delivery_tag: 1,
            delivered_tags: BTreeMap::new(),
            acked_tags: BTreeMap::new(),
            nacked_tags: BTreeSet::new(),
            enqueued: 0,
            delivered: 0,
            duplicates_injected: 0,
            reorders_injected: 0,
            acked: 0,
            nacked_requeued: 0,
            ack_before_commit_violations: 0,
        })
    }

    fn alloc_tag(&mut self) -> u64 {
        let tag = self.next_delivery_tag;
        self.next_delivery_tag = self.next_delivery_tag.saturating_add(1);
        tag
    }

    /// Publishes `(msg_id, payload)` onto the broker queue, optionally injecting an at-least-once
    /// duplicate delivery with a distinct positive `delivery_tag`.
    pub fn publish(&mut self, msg_id: u64, payload: u64, rng: &mut SplitMix64) {
        let tag = self.alloc_tag();
        self.queue.push_back(RmqDelivery {
            delivery_tag: tag,
            msg_id,
            payload,
            redelivered: false,
        });
        self.enqueued += 1;

        if rng.chance_percent(self.duplicate_delivery_rate) {
            let dup_tag = self.alloc_tag();
            self.queue.push_back(RmqDelivery {
                delivery_tag: dup_tag,
                msg_id,
                payload,
                redelivered: true,
            });
            self.enqueued += 1;
            self.duplicates_injected += 1;
        }
    }

    /// Enqueues an explicit duplicate redelivery of an existing `(msg_id, payload)`.
    pub fn inject_duplicate(&mut self, msg_id: u64, payload: u64) {
        let dup_tag = self.alloc_tag();
        self.queue.push_back(RmqDelivery {
            delivery_tag: dup_tag,
            msg_id,
            payload,
            redelivered: true,
        });
        self.enqueued += 1;
        self.duplicates_injected += 1;
    }

    /// Pops the next delivery, optionally reordering queue entries per `reorder_rate`.
    pub fn next_delivery(&mut self, rng: &mut SplitMix64) -> Option<RmqDelivery> {
        if self.queue.len() >= 2 && rng.chance_percent(self.reorder_rate) {
            let idx = 1 + ((rng.next_u64() as usize) % (self.queue.len() - 1));
            self.queue.swap(0, idx);
            self.reorders_injected += 1;
        }
        let delivery = self.queue.pop_front()?;
        self.delivered += 1;
        self.delivered_tags
            .insert(delivery.delivery_tag, delivery.clone());
        Some(delivery)
    }

    /// Records a `RMQ_ACK(delivery_tag)` and asserts strictly that `PG_COMMIT(msg_id)`
    /// happened-before this ACK!
    pub fn record_ack(
        &mut self,
        step: usize,
        delivery_tag: u64,
        msg_id: u64,
        ack_seq: u64,
        pg: &MockPostgres,
    ) -> Result<(), ExternViolation> {
        if self.nacked_tags.contains(&delivery_tag) {
            self.ack_before_commit_violations += 1;
            return Err(ExternViolation::AckBeforeCommit {
                step,
                delivery_tag,
                msg_id,
                detail: "attempted to ACK a delivery_tag that was already NACKed".to_string(),
            });
        }
        match pg.commit_seq(msg_id) {
            None => {
                self.ack_before_commit_violations += 1;
                return Err(ExternViolation::AckBeforeCommit {
                    step,
                    delivery_tag,
                    msg_id,
                    detail: "RMQ_ACK emitted while msg_id has NOT been committed in Postgres"
                        .to_string(),
                });
            }
            Some(commit_seq) if commit_seq >= ack_seq => {
                self.ack_before_commit_violations += 1;
                return Err(ExternViolation::AckBeforeCommit {
                    step,
                    delivery_tag,
                    msg_id,
                    detail: format!(
                        "RMQ_ACK seq ({ack_seq}) did not strictly follow PG_COMMIT seq ({commit_seq})"
                    ),
                });
            }
            Some(_) => {}
        }

        self.acked_tags.insert(
            delivery_tag,
            RmqAckRecord {
                delivery_tag,
                msg_id,
                ack_seq,
            },
        );
        self.acked += 1;
        Ok(())
    }

    /// Records an immediate `RMQ_ACK` ordering violation when an effect batch emits `RMQ_ACK`
    /// prior to `PG_COMMIT`.
    pub fn record_ordering_violation(
        &mut self,
        step: usize,
        delivery_tag: u64,
        msg_id: u64,
        detail: impl Into<String>,
    ) -> ExternViolation {
        self.ack_before_commit_violations += 1;
        ExternViolation::AckBeforeCommit {
            step,
            delivery_tag,
            msg_id,
            detail: detail.into(),
        }
    }

    /// NACKs `delivery` and requeues `(msg_id, payload)` under a fresh positive `delivery_tag`.
    pub fn nack_requeue(&mut self, delivery: &RmqDelivery) {
        self.nacked_tags.insert(delivery.delivery_tag);
        let new_tag = self.alloc_tag();
        self.queue.push_back(RmqDelivery {
            delivery_tag: new_tag,
            msg_id: delivery.msg_id,
            payload: delivery.payload,
            redelivered: true,
        });
        self.nacked_requeued += 1;
    }

    pub fn queue_len(&self) -> usize {
        self.queue.len()
    }

    pub fn acked_tags(&self) -> &BTreeMap<u64, RmqAckRecord> {
        &self.acked_tags
    }

    pub fn delivered_tags(&self) -> &BTreeMap<u64, RmqDelivery> {
        &self.delivered_tags
    }

    /// Verifies that every ACKed delivery in history strictly followed its Postgres commit.
    pub fn verify_commit_before_ack(
        &self,
        step: usize,
        pg: &MockPostgres,
    ) -> Result<(), ExternViolation> {
        if self.ack_before_commit_violations > 0 {
            return Err(ExternViolation::AckBeforeCommit {
                step,
                delivery_tag: 0,
                msg_id: 0,
                detail: format!(
                    "MockRabbitMq recorded {} ACK-before-commit violation(s)",
                    self.ack_before_commit_violations
                ),
            });
        }
        for rec in self.acked_tags.values() {
            match pg.commit_seq(rec.msg_id) {
                Some(commit_seq) if commit_seq < rec.ack_seq => {}
                other => {
                    return Err(ExternViolation::AckBeforeCommit {
                        step,
                        delivery_tag: rec.delivery_tag,
                        msg_id: rec.msg_id,
                        detail: format!(
                            "global ordering audit failed: ack_seq={}, pg_commit_seq={other:?}",
                            rec.ack_seq
                        ),
                    });
                }
            }
        }
        Ok(())
    }
}

/// Fault-injection parameters for `ExternFaultSim`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExternFaultSimConfig {
    pub seed: u64,
    pub steps: usize,
    pub max_msg_id: u64,
    pub deadlock_rate: u8,
    pub ambiguous_commit_timeout_rate: u8,
    pub duplicate_delivery_rate: u8,
    pub reorder_rate: u8,
    pub invalid_call_rate: u8,
    pub pre_fsync_crash_rate: u8,
}

impl Default for ExternFaultSimConfig {
    fn default() -> Self {
        Self {
            seed: 1,
            steps: 200,
            max_msg_id: 64,
            deadlock_rate: 15,
            ambiguous_commit_timeout_rate: 15,
            duplicate_delivery_rate: 30,
            reorder_rate: 25,
            invalid_call_rate: 5,
            pre_fsync_crash_rate: 10,
        }
    }
}

/// Deterministic simulation report returned by `ExternFaultSim::run_binary` / `run_verified_spec`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExternFaultSimReport {
    pub seed: u64,
    pub steps: usize,
    pub protocol: String,
    pub binary_sha256: Digest,
    pub deliveries_processed: u64,
    pub fresh_commits: u64,
    pub duplicate_dedups: u64,
    pub worker_rollbacks: u64,
    pub rejected_calls: u64,
    pub pre_fsync_crashes: u64,
    pub pg_commits_attempted: u64,
    pub pg_unique_rows_committed: u64,
    pub pg_deadlocks_injected: u64,
    pub pg_ambiguous_timeouts_injected: u64,
    pub pg_idempotent_upsert_dedups: u64,
    pub rmq_duplicates_injected: u64,
    pub rmq_reorders_injected: u64,
    pub rmq_acked: u64,
    pub rmq_nacked_requeued: u64,
    pub double_write_violations: u64,
    pub ack_before_commit_violations: u64,
    pub final_state: Vec<u64>,
    pub trace_digest: Digest,
}

impl ExternFaultSimReport {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("mode", JsonValue::from("extern_fault_sim")),
            ("protocol", JsonValue::Str(self.protocol.clone())),
            ("seed", JsonValue::Uint(self.seed)),
            ("steps", JsonValue::from(self.steps)),
            ("binary_sha256", JsonValue::Str(self.binary_sha256.to_hex())),
            (
                "deliveries_processed",
                JsonValue::Uint(self.deliveries_processed),
            ),
            ("fresh_commits", JsonValue::Uint(self.fresh_commits)),
            ("duplicate_dedups", JsonValue::Uint(self.duplicate_dedups)),
            ("worker_rollbacks", JsonValue::Uint(self.worker_rollbacks)),
            ("rejected_calls", JsonValue::Uint(self.rejected_calls)),
            ("pre_fsync_crashes", JsonValue::Uint(self.pre_fsync_crashes)),
            (
                "pg_commits_attempted",
                JsonValue::Uint(self.pg_commits_attempted),
            ),
            (
                "pg_unique_rows_committed",
                JsonValue::Uint(self.pg_unique_rows_committed),
            ),
            (
                "pg_deadlocks_injected",
                JsonValue::Uint(self.pg_deadlocks_injected),
            ),
            (
                "pg_ambiguous_timeouts_injected",
                JsonValue::Uint(self.pg_ambiguous_timeouts_injected),
            ),
            (
                "pg_idempotent_upsert_dedups",
                JsonValue::Uint(self.pg_idempotent_upsert_dedups),
            ),
            (
                "rmq_duplicates_injected",
                JsonValue::Uint(self.rmq_duplicates_injected),
            ),
            (
                "rmq_reorders_injected",
                JsonValue::Uint(self.rmq_reorders_injected),
            ),
            ("rmq_acked", JsonValue::Uint(self.rmq_acked)),
            (
                "rmq_nacked_requeued",
                JsonValue::Uint(self.rmq_nacked_requeued),
            ),
            (
                "double_write_violations",
                JsonValue::Uint(self.double_write_violations),
            ),
            (
                "ack_before_commit_violations",
                JsonValue::Uint(self.ack_before_commit_violations),
            ),
            (
                "final_state",
                JsonValue::Array(
                    self.final_state
                        .iter()
                        .copied()
                        .map(JsonValue::Uint)
                        .collect(),
                ),
            ),
            ("trace_digest", JsonValue::Str(self.trace_digest.to_hex())),
        ])
    }
}

/// Fault-injecting external service harness running real verified RV64IM worker binaries
/// (`rmq_pg_worker.bin`) against `MockPostgres` and `MockRabbitMq`.
#[derive(Debug, Clone)]
pub struct ExternFaultSim {
    config: ExternFaultSimConfig,
    pg: MockPostgres,
    rmq: MockRabbitMq,
    worker_state: Vec<u64>,
    global_seq: u64,
    rng: SplitMix64,
}

impl ExternFaultSim {
    pub fn new(config: ExternFaultSimConfig) -> Result<Self, String> {
        if config.steps == 0 {
            return Err("ExternFaultSim steps must be >= 1".to_string());
        }
        if config.max_msg_id == 0 || config.max_msg_id > 64 {
            return Err(format!(
                "ExternFaultSim max_msg_id ({}) must be in 1..=64",
                config.max_msg_id
            ));
        }
        if config.invalid_call_rate > 100 {
            return Err(format!(
                "invalid_call_rate ({}) must be in 0..=100",
                config.invalid_call_rate
            ));
        }
        if config.pre_fsync_crash_rate > 100 {
            return Err(format!(
                "pre_fsync_crash_rate ({}) must be in 0..=100",
                config.pre_fsync_crash_rate
            ));
        }
        let pg = MockPostgres::new(config.deadlock_rate, config.ambiguous_commit_timeout_rate)?;
        let rmq = MockRabbitMq::new(config.duplicate_delivery_rate, config.reorder_rate)?;
        let rng = SplitMix64::new(config.seed ^ 0xe77e_2a1f_9057_0003);
        Ok(Self {
            config,
            pg,
            rmq,
            worker_state: vec![0u64, 0u64],
            global_seq: 0,
            rng,
        })
    }

    pub fn postgres(&self) -> &MockPostgres {
        &self.pg
    }

    pub fn rabbitmq(&self) -> &MockRabbitMq {
        &self.rmq
    }

    pub fn worker_state(&self) -> &[u64] {
        &self.worker_state
    }

    fn next_seq(&mut self) -> u64 {
        self.global_seq = self.global_seq.saturating_add(1);
        self.global_seq
    }

    /// Loads a cryptographically verified `rmq_pg_worker` binary from `.cas/heads/app/` via
    /// `CasStore::resolve_verified_app_binary`, dispatches its worker layout from `CheckedSpec`
    /// metadata (133-word 3-handler vs legacy 2-word), and runs `ExternFaultSim`.
    pub fn run_verified_spec(
        config: ExternFaultSimConfig,
        checked: &CheckedSpec,
        cas: &CasStore,
        kernel_id: CoreKernelId,
        allow_budget_mismatch: bool,
    ) -> Result<ExternFaultSimReport, String> {
        if matches!(checked.lowered, LoweredSpec::Pure(_)) {
            return Err(format!(
                "`wrela dst --extern-sim --spec` requires a stateful worker machine spec; '{}' is pure",
                checked.name()
            ));
        }
        let verified = cas
            .resolve_verified_app_binary(
                to_admit_behavior_id(checked.behavior_id),
                None,
                kernel_id,
                None,
            )
            .map_err(|e| {
                format!(
                    "failed to load verified worker binary for '{}': {e}",
                    checked.name()
                )
            })?;
        if !allow_budget_mismatch
            && verified.receipt.body.deploy_id != Some(to_admit_deploy_id(checked.deploy_id))
        {
            return Err(format!(
                "verified receipt {} deploy_id mismatch for '{}' (pass --allow-budget-mismatch to override)",
                verified.receipt.receipt_id,
                checked.name()
            ));
        }

        let (protocol, tags) = detect_protocol_from_spec(checked)?;
        let rv64_words = verified
            .rv64_words()
            .map_err(|e| format!("verified binary for '{}' is not RV64: {e}", checked.name()))?;
        let mut sim = Self::new(config)?;
        sim.run_binary_with_protocol(rv64_words, protocol, tags)
    }

    /// Convenience entrypoint reading a raw RV64IM `.bin` file and executing `ExternFaultSim`
    /// with automatic layout detection (`Auto`).
    pub fn run_binary_file(
        config: ExternFaultSimConfig,
        bin_path: &Path,
    ) -> Result<ExternFaultSimReport, String> {
        Self::run_binary_file_with_protocol(config, bin_path, ExternWorkerProtocol::Auto)
    }

    /// Reads a raw RV64IM `.bin` file and executes `ExternFaultSim` under an explicit
    /// `ExternWorkerProtocol`.
    pub fn run_binary_file_with_protocol(
        config: ExternFaultSimConfig,
        bin_path: &Path,
        protocol: ExternWorkerProtocol,
    ) -> Result<ExternFaultSimReport, String> {
        let (_, words) = read_program_file(bin_path)
            .map_err(|e| format!("failed to load worker binary {}: {e}", bin_path.display()))?;
        let mut sim = Self::new(config)?;
        sim.run_binary_with_protocol(&words, protocol, ThreeHandlerEffectTags::default())
    }

    /// Executes the real verified RV64IM worker binary over `config.steps` fault-injected
    /// RabbitMQ/Postgres steps via `wrela_admit::elf::run_verified_binary`, cleanly auto-detecting
    /// the full 133-word 3-handler `rmq_pg_worker` protocol vs legacy 2-word worker layout.
    pub fn run_binary(&mut self, words: &[u32]) -> Result<ExternFaultSimReport, String> {
        self.run_binary_with_protocol(
            words,
            ExternWorkerProtocol::Auto,
            ThreeHandlerEffectTags::default(),
        )
    }

    /// Executes the worker binary under an explicit `ExternWorkerProtocol` and effect tag table.
    pub fn run_binary_with_protocol(
        &mut self,
        words: &[u32],
        protocol: ExternWorkerProtocol,
        tags: ThreeHandlerEffectTags,
    ) -> Result<ExternFaultSimReport, String> {
        let resolved = match protocol {
            ExternWorkerProtocol::Auto => detect_protocol_from_binary(words)?,
            other => other,
        };
        match resolved {
            ExternWorkerProtocol::ThreeHandlerRmqPg => self.run_three_handler_protocol(words, tags),
            ExternWorkerProtocol::LegacyTwoWord | ExternWorkerProtocol::Auto => {
                self.run_legacy_two_word_protocol(words)
            }
        }
    }

    /// Executes the REAL 3-handler 133-word `specs/machines/rmq_pg_worker.wrela` protocol:
    /// - `cmd=0`: `begin_delivery(delivery_tag, msg_id, payload)` -> `pg_begin`, `pg_upsert_if_absent`, `pg_commit`
    /// - `cmd=1`: `ack_duplicate(delivery_tag, msg_id)` -> `rmq_ack`
    /// - `cmd=2`: `on_pg_commit_result(tx_id, outcome)` -> worker ITSELF performs commit/ack on
    ///   `Committed(0)` or rollback/nack on `Deadlocked(1)` / `TimeoutAmbiguous(2)`!
    fn run_three_handler_protocol(
        &mut self,
        words: &[u32],
        tags: ThreeHandlerEffectTags,
    ) -> Result<ExternFaultSimReport, String> {
        let bin_bytes = encode_program_bytes(words);
        let binary_sha256 = sha256(&bin_bytes);

        self.worker_state = vec![0u64; RMQ_PG_V3_STATE_WORDS];
        let mut durable_disk = vec![0u64; RMQ_PG_V3_DURABLE_WORDS];

        let max_msg = self.config.max_msg_id;
        let mut msg_payloads = Vec::with_capacity(max_msg as usize);
        for msg_id in 0..max_msg {
            let amount = 10 + (self.rng.next_u64() % 10_000) + msg_id;
            msg_payloads.push(amount);
        }

        let mut published_ids: Vec<u64> = Vec::new();
        let mut next_fresh_msg: u64 = 0;

        let initial_seed_count = (max_msg as usize).min(4);
        for _ in 0..initial_seed_count {
            let m = next_fresh_msg;
            next_fresh_msg += 1;
            published_ids.push(m);
            self.rmq.publish(m, msg_payloads[m as usize], &mut self.rng);
        }

        let mut trace = Hasher::new();
        trace.update_domain(EXTERN_SIM_TRACE_DOMAIN);
        trace.update_len_prefixed(b"three_handler_rmq_pg");
        trace.update_len_prefixed(binary_sha256.as_bytes());
        trace.update(&self.config.seed.to_le_bytes());
        trace.update(&(self.config.steps as u64).to_le_bytes());

        let mut deliveries_processed = 0u64;
        let mut fresh_commits = 0u64;
        let mut duplicate_dedups = 0u64;
        let mut worker_rollbacks = 0u64;
        let mut rejected_calls = 0u64;
        let mut pre_fsync_crashes = 0u64;

        for step in 0..self.config.steps {
            if self.rmq.queue_len() < 4 {
                if next_fresh_msg < max_msg
                    && (published_ids.is_empty()
                        || !self.rng.chance_percent(self.config.duplicate_delivery_rate))
                {
                    let m = next_fresh_msg;
                    next_fresh_msg += 1;
                    published_ids.push(m);
                    self.rmq.publish(m, msg_payloads[m as usize], &mut self.rng);
                } else if !published_ids.is_empty() {
                    let dup_m = published_ids[(self.rng.next_u64() as usize) % published_ids.len()];
                    self.rmq
                        .inject_duplicate(dup_m, msg_payloads[dup_m as usize]);
                }
            } else if !published_ids.is_empty()
                && self
                    .rng
                    .chance_percent(self.config.duplicate_delivery_rate / 2)
            {
                let dup_m = published_ids[(self.rng.next_u64() as usize) % published_ids.len()];
                self.rmq
                    .inject_duplicate(dup_m, msg_payloads[dup_m as usize]);
            }

            // Periodically inject invalid calls across all 3 handlers to verify atomic reject.
            if self.rng.chance_percent(self.config.invalid_call_rate) {
                let (bad_cmd, a0, a1, a2) = match self.rng.next_u64() % 5 {
                    0 => (3 + (self.rng.next_u64() % 3), 1, 0, 123),
                    1 => (0, 0, 0, 123), // begin_delivery with delivery_tag == 0
                    2 => (0, 999, 64 + (self.rng.next_u64() % 8), 123), // msg_id >= 64
                    3 => (1, 0, 0, 0),   // ack_duplicate with delivery_tag == 0
                    _ => (2, 999, PgCommitOutcome::Committed.to_discriminant(), 0), // callback when !has_inflight
                };
                let pre_state = self.worker_state.clone();
                let out = run_worker_step(words, &pre_state, bad_cmd, a0, a1, a2, step)?;
                if out.status == 0 {
                    return Err(format!(
                        "ExternFaultSim(3h) step {step}: invalid call (cmd={bad_cmd}, args=[{a0}, {a1}, {a2}]) unexpectedly accepted"
                    ));
                }
                if out.post_state != pre_state {
                    return Err(ExternViolation::RejectedStateMutation {
                        step,
                        status: out.status,
                    }
                    .to_string());
                }
                if !out.effects.is_empty() {
                    return Err(ExternViolation::RejectedEmittedEffects {
                        step,
                        status: out.status,
                        count: out.effects.len(),
                    }
                    .to_string());
                }
                rejected_calls += 1;

                trace.update(&[0u8]);
                trace.update(&(step as u64).to_le_bytes());
                trace.update(&bad_cmd.to_le_bytes());
                trace.update(&a0.to_le_bytes());
                trace.update(&a1.to_le_bytes());
                trace.update(&out.status.to_le_bytes());
                continue;
            }

            let Some(delivery) = self.rmq.next_delivery(&mut self.rng) else {
                trace.update(&[1u8]);
                trace.update(&(step as u64).to_le_bytes());
                continue;
            };

            let pre_state = self.worker_state.clone();
            let pre_bit_set = delivery.msg_id < 64 && ((pre_state[0] >> delivery.msg_id) & 1) == 1;

            // Always try `cmd=0` (`begin_delivery(delivery_tag, msg_id, payload)`) first so any
            // adversarial worker that fails to guard `!bit(processed_ids, msg_id)` is caught!
            let begin_out = run_worker_step(
                words,
                &pre_state,
                0,
                delivery.delivery_tag,
                delivery.msg_id,
                delivery.payload,
                step,
            )?;
            deliveries_processed += 1;

            let outcome_tag: u8;
            let mut crash_tag = 0u8;

            if begin_out.status != 0 {
                if begin_out.post_state != pre_state {
                    return Err(ExternViolation::RejectedStateMutation {
                        step,
                        status: begin_out.status,
                    }
                    .to_string());
                }
                if !begin_out.effects.is_empty() {
                    return Err(ExternViolation::RejectedEmittedEffects {
                        step,
                        status: begin_out.status,
                        count: begin_out.effects.len(),
                    }
                    .to_string());
                }

                if pre_bit_set {
                    // Duplicate delivery cleanly rejected by `begin_delivery` -> dispatch `cmd=1`
                    // `ack_duplicate(delivery_tag, msg_id)` so the worker ITSELF emits `rmq_ack`!
                    let dup_out = run_worker_step(
                        words,
                        &pre_state,
                        1,
                        delivery.delivery_tag,
                        delivery.msg_id,
                        0,
                        step,
                    )?;
                    if dup_out.status != 0 {
                        return Err(ExternViolation::StateInvariantViolation {
                            step,
                            detail: format!(
                                "ack_duplicate rejected already-processed msg_id={} (status={})",
                                delivery.msg_id, dup_out.status
                            ),
                        }
                        .to_string());
                    }
                    if dup_out.post_state != pre_state {
                        return Err(ExternViolation::StateInvariantViolation {
                            step,
                            detail: "ack_duplicate mutated worker state".to_string(),
                        }
                        .to_string());
                    }
                    let mut saw_dup_ack = false;
                    for eff in &dup_out.effects {
                        if eff.tag == tags.pg_commit || eff.tag == tags.pg_upsert_if_absent {
                            let viol = self.pg.record_double_write_violation(
                                step,
                                delivery.delivery_tag,
                                delivery.msg_id,
                                delivery.payload,
                                "ack_duplicate emitted a Postgres write effect on duplicate delivery",
                            );
                            return Err(viol.to_string());
                        }
                        if eff.tag == tags.rmq_ack {
                            if eff.arg0 != delivery.delivery_tag {
                                return Err(ExternViolation::StateInvariantViolation {
                                    step,
                                    detail: format!(
                                        "ack_duplicate RMQ_ACK tag mismatch: expected {}, got {}",
                                        delivery.delivery_tag, eff.arg0
                                    ),
                                }
                                .to_string());
                            }
                            let ack_seq = self.next_seq();
                            self.rmq
                                .record_ack(step, eff.arg0, delivery.msg_id, ack_seq, &self.pg)
                                .map_err(|e| e.to_string())?;
                            saw_dup_ack = true;
                        } else {
                            return Err(ExternViolation::UndeclaredEffect { step, tag: eff.tag }
                                .to_string());
                        }
                    }
                    if !saw_dup_ack {
                        return Err(ExternViolation::StateInvariantViolation {
                            step,
                            detail: format!(
                                "ack_duplicate for msg_id={} emitted no rmq_ack effect",
                                delivery.msg_id
                            ),
                        }
                        .to_string());
                    }
                    duplicate_dedups += 1;
                    outcome_tag = 4;
                } else {
                    rejected_calls += 1;
                    self.rmq.nack_requeue(&delivery);
                    outcome_tag = 5;
                }
            } else {
                // `begin_delivery` accepted: validate emitted Postgres transaction effects and
                // ensure ZERO premature `rmq_ack` occurred before Postgres responds!
                let mut saw_begin = false;
                let mut saw_upsert = false;
                let mut pg_commit_count = 0usize;
                for eff in &begin_out.effects {
                    if eff.tag == tags.rmq_ack {
                        let viol = self.rmq.record_ordering_violation(
                            step,
                            eff.arg0,
                            delivery.msg_id,
                            "begin_delivery emitted RMQ_ACK before Postgres commit callback",
                        );
                        return Err(viol.to_string());
                    } else if eff.tag == tags.pg_begin {
                        if eff.arg0 != delivery.delivery_tag {
                            return Err(ExternViolation::StateInvariantViolation {
                                step,
                                detail: format!(
                                    "pg_begin tx_id mismatch: expected {}, got {}",
                                    delivery.delivery_tag, eff.arg0
                                ),
                            }
                            .to_string());
                        }
                        saw_begin = true;
                    } else if eff.tag == tags.pg_upsert_if_absent {
                        if !saw_begin {
                            return Err(ExternViolation::StateInvariantViolation {
                                step,
                                detail: "pg_upsert_if_absent emitted before pg_begin".to_string(),
                            }
                            .to_string());
                        }
                        if eff.arg0 != delivery.delivery_tag
                            || eff.arg1 != delivery.msg_id
                            || eff.arg2 != delivery.payload
                        {
                            return Err(ExternViolation::StateInvariantViolation {
                                step,
                                detail: format!(
                                    "pg_upsert_if_absent binding mismatch: expected ({}, {}, {}), got ({}, {}, {})",
                                    delivery.delivery_tag,
                                    delivery.msg_id,
                                    delivery.payload,
                                    eff.arg0,
                                    eff.arg1,
                                    eff.arg2
                                ),
                            }
                            .to_string());
                        }
                        saw_upsert = true;
                    } else if eff.tag == tags.pg_commit {
                        if !saw_upsert {
                            return Err(ExternViolation::StateInvariantViolation {
                                step,
                                detail: "pg_commit emitted before pg_upsert_if_absent".to_string(),
                            }
                            .to_string());
                        }
                        if eff.arg0 != delivery.delivery_tag {
                            return Err(ExternViolation::StateInvariantViolation {
                                step,
                                detail: format!(
                                    "pg_commit tx_id mismatch: expected {}, got {}",
                                    delivery.delivery_tag, eff.arg0
                                ),
                            }
                            .to_string());
                        }
                        pg_commit_count += 1;
                        if pg_commit_count > 1 {
                            let viol = self.pg.record_double_write_violation(
                                step,
                                delivery.delivery_tag,
                                delivery.msg_id,
                                delivery.payload,
                                "begin_delivery emitted >1 pg_commit within a single transition",
                            );
                            return Err(viol.to_string());
                        }
                    } else {
                        return Err(
                            ExternViolation::UndeclaredEffect { step, tag: eff.tag }.to_string()
                        );
                    }
                }
                if !saw_begin || !saw_upsert || pg_commit_count != 1 {
                    return Err(ExternViolation::StateInvariantViolation {
                        step,
                        detail: format!(
                            "begin_delivery missing required PG tx effects (begin={saw_begin}, upsert={saw_upsert}, commits={pg_commit_count})"
                        ),
                    }
                    .to_string());
                }
                if begin_out.post_state[..RMQ_PG_V3_DURABLE_WORDS]
                    != pre_state[..RMQ_PG_V3_DURABLE_WORDS]
                {
                    return Err(ExternViolation::StateInvariantViolation {
                        step,
                        detail:
                            "begin_delivery mutated durable state before Postgres commit callback"
                                .to_string(),
                    }
                    .to_string());
                }

                // Live RAM now holds ephemeral inflight state from the worker binary!
                self.worker_state = begin_out.post_state.clone();

                // Execute simulated Postgres commit first so duplicate `pg_commit` emissions for
                // an already-confirmed `msg_id` are directly flagged as `DOUBLE-WRITE` violations!
                let commit_seq = self.next_seq();
                let outcome = self
                    .pg
                    .execute_commit(
                        step,
                        delivery.delivery_tag,
                        delivery.msg_id,
                        delivery.payload,
                        commit_seq,
                        &mut self.rng,
                    )
                    .map_err(|e| e.to_string())?;
                self.verify_three_handler_invariants(step)
                    .map_err(|e| e.to_string())?;
                outcome_tag = outcome.tag_byte();

                // Simulate a realistic power-cut crash AFTER Postgres committed but BEFORE the
                // worker finishes `on_pg_commit_result` fsync: durable words survive from disk,
                // ephemeral inflight RAM words wipe to 0, and RabbitMQ redelivers unacked msg!
                if outcome == PgCommitOutcome::Committed
                    && self.rng.chance_percent(self.config.pre_fsync_crash_rate)
                {
                    pre_fsync_crashes += 1;
                    crash_tag = 1;
                    self.pg.mark_ambiguous_crash(delivery.msg_id);
                    self.worker_state = vec![0u64; RMQ_PG_V3_STATE_WORDS];
                    self.worker_state[..RMQ_PG_V3_DURABLE_WORDS].copy_from_slice(&durable_disk);
                    self.rmq.nack_requeue(&delivery);
                } else {
                    // Deliver `cmd=2` (`on_pg_commit_result(tx_id, outcome)`) to the worker binary:
                    // the worker binary ITSELF decides commit+ACK vs rollback+NACK (ZERO manual
                    // Rust state rollback on Postgres failure!).
                    let cb_pre = self.worker_state.clone();
                    let cb_out = run_worker_step(
                        words,
                        &cb_pre,
                        2,
                        delivery.delivery_tag,
                        outcome.to_discriminant(),
                        0,
                        step,
                    )?;
                    if cb_out.status != 0 {
                        return Err(ExternViolation::StateInvariantViolation {
                            step,
                            detail: format!(
                                "on_pg_commit_result(tx_id={}, outcome={outcome:?}) rejected (status={})",
                                delivery.delivery_tag, cb_out.status
                            ),
                        }
                        .to_string());
                    }

                    // Accept the worker binary's own post_state directly (no Rust-faked rollback!).
                    self.worker_state = cb_out.post_state.clone();
                    durable_disk.copy_from_slice(&self.worker_state[..RMQ_PG_V3_DURABLE_WORDS]);

                    match outcome {
                        PgCommitOutcome::Committed => {
                            let mut saw_ack = false;
                            for eff in &cb_out.effects {
                                if eff.tag == tags.rmq_ack {
                                    if eff.arg0 != delivery.delivery_tag {
                                        return Err(ExternViolation::StateInvariantViolation {
                                            step,
                                            detail: format!(
                                                "on_pg_commit_result(Committed) RMQ_ACK tag mismatch: expected {}, got {}",
                                                delivery.delivery_tag, eff.arg0
                                            ),
                                        }
                                        .to_string());
                                    }
                                    self.pg.mark_worker_durable(delivery.msg_id);
                                    let ack_seq = self.next_seq();
                                    self.rmq
                                        .record_ack(
                                            step,
                                            eff.arg0,
                                            delivery.msg_id,
                                            ack_seq,
                                            &self.pg,
                                        )
                                        .map_err(|e| e.to_string())?;
                                    saw_ack = true;
                                } else if eff.tag == tags.pg_commit
                                    || eff.tag == tags.pg_upsert_if_absent
                                {
                                    let viol = self.pg.record_double_write_violation(
                                        step,
                                        delivery.delivery_tag,
                                        delivery.msg_id,
                                        delivery.payload,
                                        "on_pg_commit_result emitted unexpected Postgres write",
                                    );
                                    return Err(viol.to_string());
                                } else {
                                    return Err(ExternViolation::StateInvariantViolation {
                                        step,
                                        detail: format!(
                                            "on_pg_commit_result(Committed) emitted unexpected effect tag {}",
                                            eff.tag
                                        ),
                                    }
                                    .to_string());
                                }
                            }
                            if !saw_ack {
                                return Err(ExternViolation::StateInvariantViolation {
                                    step,
                                    detail: format!(
                                        "on_pg_commit_result(Committed) missing RMQ_ACK for tx_id={}",
                                        delivery.delivery_tag
                                    ),
                                }
                                .to_string());
                            }
                            fresh_commits += 1;
                        }
                        PgCommitOutcome::Deadlocked | PgCommitOutcome::TimeoutAmbiguous => {
                            let mut saw_rollback = false;
                            let mut saw_nack = false;
                            for eff in &cb_out.effects {
                                if eff.tag == tags.rmq_ack {
                                    let viol = self.rmq.record_ordering_violation(
                                        step,
                                        eff.arg0,
                                        delivery.msg_id,
                                        format!(
                                            "worker emitted RMQ_ACK on non-Committed Postgres outcome {outcome:?}"
                                        ),
                                    );
                                    return Err(viol.to_string());
                                } else if eff.tag == tags.pg_commit
                                    || eff.tag == tags.pg_upsert_if_absent
                                {
                                    let viol = self.pg.record_double_write_violation(
                                        step,
                                        delivery.delivery_tag,
                                        delivery.msg_id,
                                        delivery.payload,
                                        "on_pg_commit_result emitted Postgres write during rollback path",
                                    );
                                    return Err(viol.to_string());
                                } else if eff.tag == tags.pg_rollback {
                                    if eff.arg0 != delivery.delivery_tag {
                                        return Err(ExternViolation::StateInvariantViolation {
                                            step,
                                            detail: format!(
                                                "pg_rollback tx_id mismatch: expected {}, got {}",
                                                delivery.delivery_tag, eff.arg0
                                            ),
                                        }
                                        .to_string());
                                    }
                                    saw_rollback = true;
                                } else if eff.tag == tags.rmq_nack_requeue {
                                    if eff.arg0 != delivery.delivery_tag {
                                        return Err(ExternViolation::StateInvariantViolation {
                                            step,
                                            detail: format!(
                                                "rmq_nack_requeue tag mismatch: expected {}, got {}",
                                                delivery.delivery_tag, eff.arg0
                                            ),
                                        }
                                        .to_string());
                                    }
                                    self.rmq.nack_requeue(&delivery);
                                    saw_nack = true;
                                } else {
                                    return Err(ExternViolation::UndeclaredEffect {
                                        step,
                                        tag: eff.tag,
                                    }
                                    .to_string());
                                }
                            }
                            if !saw_rollback || !saw_nack {
                                return Err(ExternViolation::StateInvariantViolation {
                                    step,
                                    detail: format!(
                                        "on_pg_commit_result({outcome:?}) must emit both pg_rollback and rmq_nack_requeue (rollback={saw_rollback}, nack={saw_nack})"
                                    ),
                                }
                                .to_string());
                            }
                            if self.worker_state[RMQ_PG_V3_IDX_HAS_INFLIGHT] != 0
                                || self.worker_state[RMQ_PG_V3_IDX_INFLIGHT_TAG] != 0
                            {
                                return Err(ExternViolation::StateInvariantViolation {
                                    step,
                                    detail: format!(
                                        "worker failed to clear ephemeral inflight state on {outcome:?} rollback"
                                    ),
                                }
                                .to_string());
                            }
                            if self.worker_state[..RMQ_PG_V3_DURABLE_WORDS]
                                != pre_state[..RMQ_PG_V3_DURABLE_WORDS]
                            {
                                return Err(ExternViolation::StateInvariantViolation {
                                    step,
                                    detail: format!(
                                        "worker mutated durable state during {outcome:?} rollback path"
                                    ),
                                }
                                .to_string());
                            }
                            worker_rollbacks += 1;
                        }
                    }
                }
            }

            self.verify_three_handler_invariants(step)
                .map_err(|e| e.to_string())?;

            trace.update(&[3u8, outcome_tag, crash_tag]);
            trace.update(&(step as u64).to_le_bytes());
            trace.update(&delivery.delivery_tag.to_le_bytes());
            trace.update(&delivery.msg_id.to_le_bytes());
            trace.update(&delivery.payload.to_le_bytes());
            trace.update(&self.worker_state[0].to_le_bytes());
            trace.update(&self.worker_state[RMQ_PG_V3_IDX_HAS_INFLIGHT].to_le_bytes());
            trace.update(&self.worker_state[RMQ_PG_V3_IDX_INFLIGHT_TAG].to_le_bytes());
        }

        self.verify_three_handler_invariants(self.config.steps)
            .map_err(|e| e.to_string())?;

        for row in self.pg.committed_rows().values() {
            trace.update(&row.msg_id.to_le_bytes());
            trace.update(&row.amount.to_le_bytes());
            trace.update(&row.write_count.to_le_bytes());
        }
        let trace_digest = trace.finalize();

        Ok(ExternFaultSimReport {
            seed: self.config.seed,
            steps: self.config.steps,
            protocol: ExternWorkerProtocol::ThreeHandlerRmqPg.as_str().to_string(),
            binary_sha256,
            deliveries_processed,
            fresh_commits,
            duplicate_dedups,
            worker_rollbacks,
            rejected_calls,
            pre_fsync_crashes,
            pg_commits_attempted: self.pg.commits_attempted,
            pg_unique_rows_committed: self.pg.committed_rows().len() as u64,
            pg_deadlocks_injected: self.pg.deadlocks_injected,
            pg_ambiguous_timeouts_injected: self.pg.ambiguous_timeouts_injected,
            pg_idempotent_upsert_dedups: self.pg.idempotent_upsert_dedups,
            rmq_duplicates_injected: self.rmq.duplicates_injected,
            rmq_reorders_injected: self.rmq.reorders_injected,
            rmq_acked: self.rmq.acked,
            rmq_nacked_requeued: self.rmq.nacked_requeued,
            double_write_violations: self.pg.double_write_violations,
            ack_before_commit_violations: self.rmq.ack_before_commit_violations,
            final_state: self.worker_state.clone(),
            trace_digest,
        })
    }

    fn verify_three_handler_invariants(&self, step: usize) -> Result<(), ExternViolation> {
        self.pg.verify_no_double_writes(step)?;
        self.rmq.verify_commit_before_ack(step, &self.pg)?;

        if self.worker_state.len() != RMQ_PG_V3_STATE_WORDS {
            return Err(ExternViolation::StateInvariantViolation {
                step,
                detail: format!(
                    "expected {} state words for 3-handler rmq_pg_worker, got {}",
                    RMQ_PG_V3_STATE_WORDS,
                    self.worker_state.len()
                ),
            });
        }
        let processed_ids = self.worker_state[0];
        let has_inflight = self.worker_state[RMQ_PG_V3_IDX_HAS_INFLIGHT];
        let inflight_tag = self.worker_state[RMQ_PG_V3_IDX_INFLIGHT_TAG];
        let inflight_msg = self.worker_state[RMQ_PG_V3_IDX_INFLIGHT_MSG];

        if has_inflight > 1 {
            return Err(ExternViolation::StateInvariantViolation {
                step,
                detail: format!("has_inflight ({has_inflight}) violates Bool domain (0 or 1)"),
            });
        }
        if has_inflight == 0 && inflight_tag != 0 {
            return Err(ExternViolation::StateInvariantViolation {
                step,
                detail: format!("!has_inflight -> inflight_tag == 0 violated (tag={inflight_tag})"),
            });
        }
        if has_inflight == 1
            && (inflight_tag == 0
                || inflight_msg >= 64
                || ((processed_ids >> inflight_msg) & 1) != 0)
        {
            return Err(ExternViolation::StateInvariantViolation {
                step,
                detail: format!(
                    "has_inflight invariant violated (tag={inflight_tag}, msg={inflight_msg}, processed=0x{processed_ids:016x})"
                ),
            });
        }

        for m in 0..64usize {
            let wc = self.worker_state[65 + m];
            let bit = ((processed_ids >> m) & 1) == 1;
            if wc > 1 {
                return Err(ExternViolation::StateInvariantViolation {
                    step,
                    detail: format!("write_count[{m}]={wc} > 1"),
                });
            }
            if (wc == 1) != bit {
                return Err(ExternViolation::StateInvariantViolation {
                    step,
                    detail: format!(
                        "write_count[{m}]==1 ({}) != bit(processed_ids, {m}) ({bit})",
                        wc == 1
                    ),
                });
            }
            if bit {
                let Some(row) = self.pg.committed_rows().get(&(m as u64)) else {
                    return Err(ExternViolation::StateInvariantViolation {
                        step,
                        detail: format!(
                            "worker marked msg_id={m} processed, but MockPostgres has no committed row"
                        ),
                    });
                };
                let committed_val = self.worker_state[1 + m];
                if row.amount != committed_val {
                    return Err(ExternViolation::StateInvariantViolation {
                        step,
                        detail: format!(
                            "committed_val[{m}]={committed_val} != MockPostgres row amount {}",
                            row.amount
                        ),
                    });
                }
            }
        }
        Ok(())
    }

    fn run_legacy_two_word_protocol(
        &mut self,
        words: &[u32],
    ) -> Result<ExternFaultSimReport, String> {
        let bin_bytes = encode_program_bytes(words);
        let binary_sha256 = sha256(&bin_bytes);

        let max_msg = self.config.max_msg_id;
        let mut msg_payloads = Vec::with_capacity(max_msg as usize);
        for msg_id in 0..max_msg {
            let amount = 10 + (self.rng.next_u64() % 10_000) + msg_id;
            msg_payloads.push(amount);
        }

        let mut published_ids: Vec<u64> = Vec::new();
        let mut next_fresh_msg: u64 = 0;

        // Seed the broker queue with initial deliveries.
        let initial_seed_count = (max_msg as usize).min(4);
        for _ in 0..initial_seed_count {
            let m = next_fresh_msg;
            next_fresh_msg += 1;
            published_ids.push(m);
            self.rmq.publish(m, msg_payloads[m as usize], &mut self.rng);
        }

        let mut trace = Hasher::new();
        trace.update_domain(EXTERN_SIM_TRACE_DOMAIN);
        trace.update_len_prefixed(binary_sha256.as_bytes());
        trace.update(&self.config.seed.to_le_bytes());
        trace.update(&(self.config.steps as u64).to_le_bytes());

        let mut deliveries_processed = 0u64;
        let mut fresh_commits = 0u64;
        let mut duplicate_dedups = 0u64;
        let mut rejected_calls = 0u64;
        let mut pre_fsync_crashes = 0u64;

        for step in 0..self.config.steps {
            // Replenish broker queue with fresh messages or deliberate duplicate redeliveries.
            if self.rmq.queue_len() < 4 {
                if next_fresh_msg < max_msg
                    && (published_ids.is_empty()
                        || !self.rng.chance_percent(self.config.duplicate_delivery_rate))
                {
                    let m = next_fresh_msg;
                    next_fresh_msg += 1;
                    published_ids.push(m);
                    self.rmq.publish(m, msg_payloads[m as usize], &mut self.rng);
                } else if !published_ids.is_empty() {
                    let dup_m = published_ids[(self.rng.next_u64() as usize) % published_ids.len()];
                    self.rmq
                        .inject_duplicate(dup_m, msg_payloads[dup_m as usize]);
                }
            } else if !published_ids.is_empty()
                && self
                    .rng
                    .chance_percent(self.config.duplicate_delivery_rate / 2)
            {
                let dup_m = published_ids[(self.rng.next_u64() as usize) % published_ids.len()];
                self.rmq
                    .inject_duplicate(dup_m, msg_payloads[dup_m as usize]);
            }

            // Periodically inject an invalid worker call to test atomic reject + zero effects.
            // Out-of-range msg_id is always >= 64 (outside the 64-bit bitset) so `--max-msg-id < 64`
            // does not trigger false harness rejections.
            if self.rng.chance_percent(self.config.invalid_call_rate) {
                let (bad_cmd, bad_msg, bad_tag) = match self.rng.next_u64() % 3 {
                    0 => (1 + (self.rng.next_u64() % 3), 0, 999),
                    1 => (0, 64 + (self.rng.next_u64() % 8), 999),
                    _ => (0, 0, 0),
                };
                let pre_state = self.worker_state.clone();
                let out = run_worker_step(words, &pre_state, bad_cmd, bad_msg, 123, bad_tag, step)?;
                if out.status == 0 {
                    return Err(format!(
                        "ExternFaultSim step {step}: invalid call (cmd={bad_cmd}, msg={bad_msg}, tag={bad_tag}) unexpectedly accepted"
                    ));
                }
                if out.post_state != pre_state {
                    return Err(ExternViolation::RejectedStateMutation {
                        step,
                        status: out.status,
                    }
                    .to_string());
                }
                if !out.effects.is_empty() {
                    return Err(ExternViolation::RejectedEmittedEffects {
                        step,
                        status: out.status,
                        count: out.effects.len(),
                    }
                    .to_string());
                }
                rejected_calls += 1;

                trace.update(&[0u8]);
                trace.update(&(step as u64).to_le_bytes());
                trace.update(&bad_cmd.to_le_bytes());
                trace.update(&bad_msg.to_le_bytes());
                trace.update(&bad_tag.to_le_bytes());
                trace.update(&out.status.to_le_bytes());
                continue;
            }

            let Some(delivery) = self.rmq.next_delivery(&mut self.rng) else {
                trace.update(&[1u8]);
                trace.update(&(step as u64).to_le_bytes());
                continue;
            };

            let pre_state = self.worker_state.clone();
            let out = run_worker_step(
                words,
                &pre_state,
                0,
                delivery.msg_id,
                delivery.payload,
                delivery.delivery_tag,
                step,
            )?;
            deliveries_processed += 1;

            if out.status != 0 {
                if out.post_state != pre_state {
                    return Err(ExternViolation::RejectedStateMutation {
                        step,
                        status: out.status,
                    }
                    .to_string());
                }
                if !out.effects.is_empty() {
                    return Err(ExternViolation::RejectedEmittedEffects {
                        step,
                        status: out.status,
                        count: out.effects.len(),
                    }
                    .to_string());
                }
                rejected_calls += 1;
                self.rmq.nack_requeue(&delivery);
                trace.update(&[2u8]);
                trace.update(&(step as u64).to_le_bytes());
                trace.update(&delivery.delivery_tag.to_le_bytes());
                trace.update(&delivery.msg_id.to_le_bytes());
                continue;
            }

            // Validate effect tags, strict delivery-to-effect argument binding, and strict
            // PG_COMMIT-before-RMQ_ACK order inside the emitted batch.
            let mut saw_pg_commit_in_batch = false;
            for eff in &out.effects {
                match eff.tag {
                    TAG_PG_COMMIT => {
                        if eff.arg0 != delivery.delivery_tag
                            || eff.arg1 != delivery.msg_id
                            || eff.arg2 != delivery.payload
                        {
                            return Err(ExternViolation::StateInvariantViolation {
                                step,
                                detail: format!(
                                    "PG_COMMIT argument binding mismatch: expected (tag={}, msg_id={}, payload={}), got ({}, {}, {})",
                                    delivery.delivery_tag,
                                    delivery.msg_id,
                                    delivery.payload,
                                    eff.arg0,
                                    eff.arg1,
                                    eff.arg2
                                ),
                            }
                            .to_string());
                        }
                        saw_pg_commit_in_batch = true;
                    }
                    TAG_RMQ_ACK => {
                        let ack_tag = eff.arg0;
                        let ack_msg = eff.arg1;
                        if ack_tag != delivery.delivery_tag || ack_msg != delivery.msg_id {
                            return Err(ExternViolation::StateInvariantViolation {
                                step,
                                detail: format!(
                                    "RMQ_ACK argument binding mismatch: expected (tag={}, msg_id={}), got ({}, {})",
                                    delivery.delivery_tag, delivery.msg_id, ack_tag, ack_msg
                                ),
                            }
                            .to_string());
                        }
                        let pg_already_has_msg = self.pg.commit_seq(ack_msg).is_some();
                        if !saw_pg_commit_in_batch && !pg_already_has_msg {
                            let viol = self.rmq.record_ordering_violation(
                                step,
                                ack_tag,
                                ack_msg,
                                "worker emitted RMQ_ACK before PG_COMMIT in effect batch",
                            );
                            return Err(viol.to_string());
                        }
                        if !saw_pg_commit_in_batch
                            && out.effects.iter().any(|e| e.tag == TAG_PG_COMMIT)
                        {
                            let viol = self.rmq.record_ordering_violation(
                                step,
                                ack_tag,
                                ack_msg,
                                "worker emitted RMQ_ACK prior to PG_COMMIT within the same transition",
                            );
                            return Err(viol.to_string());
                        }
                    }
                    TAG_PG_ROLLBACK | TAG_RMQ_NACK => {}
                    other => {
                        return Err(
                            ExternViolation::UndeclaredEffect { step, tag: other }.to_string()
                        );
                    }
                }
            }

            let mut outcome_tag = 0u8;
            let mut crash_tag = 0u8;

            if out.effects.is_empty() {
                // Only accept empty effects as an idempotent duplicate dedup when the worker's
                // pre-state bitset genuinely had `delivery.msg_id` marked processed, reply == 0,
                // and state was unchanged — NEVER fabricate an ACK for an unprocessed message!
                let pre_bit_set = pre_state.first().is_some_and(|&bits| {
                    delivery.msg_id < 64 && ((bits >> delivery.msg_id) & 1) == 1
                });
                if !pre_bit_set || out.reply != 0 || out.post_state != pre_state {
                    return Err(ExternViolation::StateInvariantViolation {
                        step,
                        detail: format!(
                            "worker returned empty effects for non-dedup/unprocessed delivery (msg_id={}, delivery_tag={}, pre_bit_set={}, reply={}, state_mutated={})",
                            delivery.msg_id,
                            delivery.delivery_tag,
                            pre_bit_set,
                            out.reply,
                            out.post_state != pre_state
                        ),
                    }
                    .to_string());
                }
                let ack_seq = self.next_seq();
                self.rmq
                    .record_ack(
                        step,
                        delivery.delivery_tag,
                        delivery.msg_id,
                        ack_seq,
                        &self.pg,
                    )
                    .map_err(|e| e.to_string())?;
                duplicate_dedups += 1;
                outcome_tag = 4;
            } else {
                // Execute effects strictly in emitted order: Postgres FIRST, RabbitMQ ACK strictly AFTER!
                let mut pg_committed_msg: Option<u64> = None;
                let mut pg_commits_in_batch: BTreeMap<u64, usize> = BTreeMap::new();
                let mut saw_rmq_ack = false;
                let mut pre_fsync_checked = false;
                let mut aborted = false;

                for (eff_idx, eff) in out.effects.iter().enumerate() {
                    match eff.tag {
                        TAG_PG_COMMIT => {
                            let tx_id = eff.arg0;
                            let eff_msg = eff.arg1;
                            let eff_amt = eff.arg2;
                            let seen_count = pg_commits_in_batch.entry(eff_msg).or_insert(0);
                            *seen_count += 1;
                            if *seen_count > 1 {
                                let viol = self.pg.record_double_write_violation(
                                    step,
                                    tx_id,
                                    eff_msg,
                                    eff_amt,
                                    "worker emitted >1 TAG_PG_COMMIT for the same msg_id within a single transition",
                                );
                                return Err(viol.to_string());
                            }
                            let commit_seq = self.next_seq();
                            let outcome = self
                                .pg
                                .execute_commit(
                                    step,
                                    tx_id,
                                    eff_msg,
                                    eff_amt,
                                    commit_seq,
                                    &mut self.rng,
                                )
                                .map_err(|e| e.to_string())?;
                            outcome_tag = outcome.tag_byte();
                            match outcome {
                                PgCommitOutcome::Committed => {
                                    pg_committed_msg = Some(eff_msg);
                                }
                                PgCommitOutcome::Deadlocked | PgCommitOutcome::TimeoutAmbiguous => {
                                    // Even if the first commit deadlocked or timed out, reject
                                    // intra-batch duplicate TAG_PG_COMMIT for the same msg_id!
                                    let has_later_dup = out.effects[eff_idx + 1..]
                                        .iter()
                                        .any(|e| e.tag == TAG_PG_COMMIT && e.arg1 == eff_msg);
                                    if has_later_dup {
                                        let viol = self.pg.record_double_write_violation(
                                            step,
                                            tx_id,
                                            eff_msg,
                                            eff_amt,
                                            "worker emitted >1 TAG_PG_COMMIT for the same msg_id within a single transition",
                                        );
                                        return Err(viol.to_string());
                                    }
                                    // Roll back worker state and NACK-requeue — NEVER send RMQ_ACK!
                                    self.worker_state = pre_state.clone();
                                    self.rmq.nack_requeue(&delivery);
                                    aborted = true;
                                    break;
                                }
                            }
                        }
                        TAG_RMQ_ACK => {
                            // Simulate pre-fsync worker crash AFTER Postgres committed but BEFORE
                            // worker durability & RMQ_ACK!
                            if let Some(committed_m) = pg_committed_msg
                                && !pre_fsync_checked
                            {
                                pre_fsync_checked = true;
                                if self.rng.chance_percent(self.config.pre_fsync_crash_rate) {
                                    pre_fsync_crashes += 1;
                                    crash_tag = 1;
                                    self.pg.mark_ambiguous_crash(committed_m);
                                    self.worker_state = pre_state.clone();
                                    self.rmq.nack_requeue(&delivery);
                                    aborted = true;
                                    break;
                                }
                            }

                            // Persist worker's durable post_state BEFORE sending RMQ_ACK.
                            self.worker_state = out.post_state.clone();
                            if let Some(committed_m) = pg_committed_msg {
                                self.pg.mark_worker_durable(committed_m);
                            }

                            let ack_seq = self.next_seq();
                            self.rmq
                                .record_ack(step, eff.arg0, eff.arg1, ack_seq, &self.pg)
                                .map_err(|e| e.to_string())?;
                            saw_rmq_ack = true;
                        }
                        TAG_PG_ROLLBACK => {}
                        TAG_RMQ_NACK => {
                            self.rmq.nack_requeue(&delivery);
                        }
                        other => {
                            return Err(
                                ExternViolation::UndeclaredEffect { step, tag: other }.to_string()
                            );
                        }
                    }
                }

                if !aborted && let Some(committed_m) = pg_committed_msg {
                    // Enforce pre-fsync crash rate before committing worker_state even if
                    // TAG_RMQ_ACK was omitted from the effect batch.
                    if !pre_fsync_checked
                        && self.rng.chance_percent(self.config.pre_fsync_crash_rate)
                    {
                        pre_fsync_crashes += 1;
                        crash_tag = 1;
                        self.pg.mark_ambiguous_crash(committed_m);
                        self.worker_state = pre_state.clone();
                        self.rmq.nack_requeue(&delivery);
                        aborted = true;
                    }
                    if !aborted && !saw_rmq_ack {
                        return Err(ExternViolation::StateInvariantViolation {
                            step,
                            detail: format!(
                                "missing RMQ_ACK after clean non-ambiguous PG_COMMIT (msg_id={}, delivery_tag={})",
                                committed_m, delivery.delivery_tag
                            ),
                        }
                        .to_string());
                    }
                }

                if !aborted {
                    self.worker_state = out.post_state.clone();
                    if let Some(committed_m) = pg_committed_msg {
                        self.pg.mark_worker_durable(committed_m);
                        fresh_commits += 1;
                    }
                }
            }

            // Assert ALL hard safety invariants after every single step!
            self.verify_invariants(step).map_err(|e| e.to_string())?;

            trace.update(&[3u8, outcome_tag, crash_tag]);
            trace.update(&(step as u64).to_le_bytes());
            trace.update(&delivery.delivery_tag.to_le_bytes());
            trace.update(&delivery.msg_id.to_le_bytes());
            trace.update(&delivery.payload.to_le_bytes());
            trace.update(&out.status.to_le_bytes());
            trace.update(&out.reply.to_le_bytes());
            trace.update(&(out.effects.len() as u64).to_le_bytes());
            for eff in &out.effects {
                trace.update(&eff.tag.to_le_bytes());
                trace.update(&eff.arg0.to_le_bytes());
                trace.update(&eff.arg1.to_le_bytes());
                trace.update(&eff.arg2.to_le_bytes());
            }
            for &w in &self.worker_state {
                trace.update(&w.to_le_bytes());
            }
        }

        // Final global safety audit across all PG rows and RMQ ACKs.
        self.verify_invariants(self.config.steps)
            .map_err(|e| e.to_string())?;

        for row in self.pg.committed_rows().values() {
            trace.update(&row.msg_id.to_le_bytes());
            trace.update(&row.amount.to_le_bytes());
            trace.update(&row.write_count.to_le_bytes());
        }
        let trace_digest = trace.finalize();

        Ok(ExternFaultSimReport {
            seed: self.config.seed,
            steps: self.config.steps,
            protocol: ExternWorkerProtocol::LegacyTwoWord.as_str().to_string(),
            binary_sha256,
            deliveries_processed,
            fresh_commits,
            duplicate_dedups,
            worker_rollbacks: 0,
            rejected_calls,
            pre_fsync_crashes,
            pg_commits_attempted: self.pg.commits_attempted,
            pg_unique_rows_committed: self.pg.committed_rows().len() as u64,
            pg_deadlocks_injected: self.pg.deadlocks_injected,
            pg_ambiguous_timeouts_injected: self.pg.ambiguous_timeouts_injected,
            pg_idempotent_upsert_dedups: self.pg.idempotent_upsert_dedups,
            rmq_duplicates_injected: self.rmq.duplicates_injected,
            rmq_reorders_injected: self.rmq.reorders_injected,
            rmq_acked: self.rmq.acked,
            rmq_nacked_requeued: self.rmq.nacked_requeued,
            double_write_violations: self.pg.double_write_violations,
            ack_before_commit_violations: self.rmq.ack_before_commit_violations,
            final_state: self.worker_state.clone(),
            trace_digest,
        })
    }

    fn verify_invariants(&self, step: usize) -> Result<(), ExternViolation> {
        self.pg.verify_no_double_writes(step)?;
        self.rmq.verify_commit_before_ack(step, &self.pg)?;

        if self.worker_state.len() >= 2 {
            let processed_bits = self.worker_state[0];
            let committed_count = self.worker_state[1];
            if u64::from(processed_bits.count_ones()) != committed_count {
                return Err(ExternViolation::StateInvariantViolation {
                    step,
                    detail: format!(
                        "popcount(processed_ids=0x{processed_bits:016x})={} != committed_count={committed_count}",
                        processed_bits.count_ones()
                    ),
                });
            }
            for bit in 0..self.config.max_msg_id {
                if ((processed_bits >> bit) & 1) == 1 && self.pg.commit_seq(bit).is_none() {
                    return Err(ExternViolation::StateInvariantViolation {
                        step,
                        detail: format!(
                            "worker marked msg_id={bit} processed, but MockPostgres has no committed row"
                        ),
                    });
                }
            }
        }
        Ok(())
    }
}

fn detect_protocol_from_spec(
    checked: &CheckedSpec,
) -> Result<(ExternWorkerProtocol, ThreeHandlerEffectTags), String> {
    let handlers = checked.handlers();
    let has_three_handlers = handlers.iter().any(|h| h.name == "begin_delivery")
        && handlers.iter().any(|h| h.name == "ack_duplicate")
        && handlers.iter().any(|h| h.name == "on_pg_commit_result");
    let word_count = checked.lowered.state_word_count();
    if has_three_handlers && word_count == RMQ_PG_V3_STATE_WORDS {
        return Ok((
            ExternWorkerProtocol::ThreeHandlerRmqPg,
            ThreeHandlerEffectTags::from_checked_spec(checked),
        ));
    }
    if word_count == 2 {
        return Ok((
            ExternWorkerProtocol::LegacyTwoWord,
            ThreeHandlerEffectTags::default(),
        ));
    }
    Err(format!(
        "spec '{}' has unsupported extern-sim worker layout (state_word_count={word_count}, handlers={:?}); expected 133-word 3-handler `rmq_pg_worker` or legacy 2-word worker",
        checked.name(),
        handlers.iter().map(|h| h.name.as_str()).collect::<Vec<_>>()
    ))
}

fn detect_protocol_from_binary(words: &[u32]) -> Result<ExternWorkerProtocol, String> {
    let probe_state = vec![0u64; RMQ_PG_V3_STATE_WORDS];
    let probe = run_verified_binary(
        words,
        &probe_state,
        ElfMode::Machine {
            cmd: 0,
            args: [1, 0, 42],
            out_words: RMQ_PG_V3_STATE_WORDS,
            max_effects: 4,
        },
    )
    .map_err(|e| format!("ExternFaultSim layout probe QEMU/ABI failure: {e}"))?;
    let VerifiedRunOutput::Machine(m) = probe else {
        unreachable!("Machine mode always yields Machine output");
    };
    if m.status == 0
        && m.post_state.len() == RMQ_PG_V3_STATE_WORDS
        && (m.post_state[RMQ_PG_V3_IDX_HAS_INFLIGHT] == 1 || m.effects.len() == 3)
    {
        Ok(ExternWorkerProtocol::ThreeHandlerRmqPg)
    } else {
        Ok(ExternWorkerProtocol::LegacyTwoWord)
    }
}

fn run_worker_step(
    words: &[u32],
    state: &[u64],
    cmd: u64,
    arg0: u64,
    arg1: u64,
    arg2: u64,
    step: usize,
) -> Result<wrela_admit::elf::MachineRunOutput, String> {
    let out = run_verified_binary(
        words,
        state,
        ElfMode::Machine {
            cmd,
            args: [arg0, arg1, arg2],
            out_words: state.len(),
            max_effects: 4,
        },
    )
    .map_err(|e| format!("ExternFaultSim step {step} QEMU/ABI failure: {e}"))?;
    let VerifiedRunOutput::Machine(m) = out else {
        unreachable!("Machine mode always yields Machine output");
    };
    Ok(m)
}
