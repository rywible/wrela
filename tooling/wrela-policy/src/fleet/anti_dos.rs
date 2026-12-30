//! Pre-work anti-DoS gate, per-owner and per-worker rate/byte/complexity limits,
//! verification credit pre-reservation, out-of-CAS quarantine, and fair-progress
//! accounting (`AU-M4`, Design Contract G).
//!
//! Every check runs STRICTLY BEFORE expensive decoding, expansion, elaboration,
//! or admission work:
//! 1. Raw wire-frame byte cap and raw JSON nesting pre-check BEFORE JSON parsing.
//! 2. Per-owner AND per-worker rate limits (with offender quota charging on rejection).
//! 3. Decoded payload size, expanded payload size, AST/graph depth & fan-out (both
//!    declared and structurally verified without recursion), elaboration steps, CPU,
//!    memory, wall-time, and bounded retry limits.
//! 4. Per-worker, per-owner, and global outstanding bytes caps (isolated per worker so
//!    a flooding rogue worker cannot consume an unrelated honest worker's headroom).
//! 5. Verification credit pre-reservation BEFORE quarantine/enqueue.
//! 6. Out-of-CAS quarantine storage (`QuarantineStore`) rejecting `.cas/` overlap,
//!    parent/child overlap, and symlinks fail-closed.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use wrela_admit::cas::{
    atomic_write, canonicalize_with_existing_ancestor, reject_path_overlapping_cas, sync_dir,
};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::sha256::{Digest, Hasher};

use crate::fleet::{
    FleetError, FleetRejectionBoundary, check_allowed_keys, req_u32, validate_fleet_id,
};
use crate::search::{OfflineProposal, OfflineProposalBundle, ProposalContentDigest};

pub const ANTI_DOS_POLICY_DOMAIN: &str = "wrela.fleet.anti_dos_policy.v1";
pub const QUARANTINE_MANIFEST_TYPE: &str = "wrela.fleet.quarantine_manifest";
pub const QUARANTINE_KNOWLEDGE_CLASS: &str = "untrusted_quarantine_outside_cas";
pub const QUARANTINE_SCHEMA_VERSION: u64 = 1;
pub const MAX_QUARANTINE_FILES_DEFAULT: usize = 2048;
pub const MAX_CHARGE_LOG_ENTRIES: usize = 1024;
pub const MAX_AST_INSPECT_NODES: u64 = 100_000;
pub const MAX_RAW_JSON_ELEMENTS: u64 = 4_096;

/// Strict pre-work anti-DoS bounds enforced BEFORE any expensive parsing, expansion,
/// elaboration, or verification work.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AntiDosConfig {
    pub rate_window_secs: u64,
    pub owner_max_requests_per_window: u64,
    pub worker_max_requests_per_window: u64,
    pub max_active_leases_per_owner: usize,
    pub max_active_leases_per_worker: usize,
    pub max_reserved_compute_units_per_owner: u64,
    pub max_reserved_compute_units_per_worker: u64,
    pub max_wire_frame_bytes: u64,
    pub max_decoded_payload_bytes: u64,
    pub max_expanded_payload_bytes: u64,
    pub max_outstanding_bytes_per_owner: u64,
    pub max_outstanding_bytes_per_worker: u64,
    pub max_global_outstanding_bytes: u64,
    pub max_ast_depth: u32,
    pub max_ast_fanout: u32,
    pub max_elaboration_steps: u64,
    pub max_cpu_ms: u64,
    pub max_memory_kib: u64,
    pub max_wall_ms: u64,
    pub max_retries_per_proposal: u32,
    pub max_duplicate_spam_per_worker: u64,
    pub base_verification_credit_cost: u64,
    pub rejected_attempt_penalty_credits: u64,
    pub per_owner_credit_quota: u64,
    pub per_worker_credit_quota: u64,
    pub global_verification_credit_pool: u64,
}

impl Default for AntiDosConfig {
    fn default() -> Self {
        Self {
            rate_window_secs: 60,
            owner_max_requests_per_window: 64,
            worker_max_requests_per_window: 32,
            max_active_leases_per_owner: 8,
            max_active_leases_per_worker: 4,
            max_reserved_compute_units_per_owner: 1_000,
            max_reserved_compute_units_per_worker: 500,
            max_wire_frame_bytes: 2 * 1024 * 1024,
            max_decoded_payload_bytes: 1024 * 1024,
            max_expanded_payload_bytes: 4 * 1024 * 1024,
            max_outstanding_bytes_per_owner: 8 * 1024 * 1024,
            max_outstanding_bytes_per_worker: 2 * 1024 * 1024,
            max_global_outstanding_bytes: 16 * 1024 * 1024,
            max_ast_depth: 64,
            max_ast_fanout: 128,
            max_elaboration_steps: 200_000,
            max_cpu_ms: 30_000,
            max_memory_kib: 512 * 1024,
            max_wall_ms: 60_000,
            max_retries_per_proposal: 3,
            max_duplicate_spam_per_worker: 4,
            base_verification_credit_cost: 10,
            rejected_attempt_penalty_credits: 5,
            per_owner_credit_quota: 2_000,
            per_worker_credit_quota: 1_000,
            global_verification_credit_pool: 10_000,
        }
    }
}

impl AntiDosConfig {
    pub fn validate(&self) -> Result<(), FleetError> {
        if self.rate_window_secs == 0
            || self.owner_max_requests_per_window == 0
            || self.worker_max_requests_per_window == 0
            || self.max_active_leases_per_owner == 0
            || self.max_active_leases_per_worker == 0
            || self.max_reserved_compute_units_per_owner == 0
            || self.max_reserved_compute_units_per_worker == 0
            || self.max_wire_frame_bytes == 0
            || self.max_decoded_payload_bytes == 0
            || self.max_expanded_payload_bytes == 0
            || self.max_outstanding_bytes_per_owner == 0
            || self.max_outstanding_bytes_per_worker == 0
            || self.max_global_outstanding_bytes == 0
            || self.max_ast_depth == 0
            || self.max_ast_fanout == 0
            || self.max_elaboration_steps == 0
            || self.max_cpu_ms == 0
            || self.max_memory_kib == 0
            || self.max_wall_ms == 0
            || self.max_duplicate_spam_per_worker == 0
            || self.base_verification_credit_cost == 0
            || self.rejected_attempt_penalty_credits == 0
            || self.per_owner_credit_quota == 0
            || self.per_worker_credit_quota == 0
            || self.global_verification_credit_pool == 0
        {
            return Err(FleetError::LeaseFormat(
                "all AntiDosConfig numeric limits (except max_retries_per_proposal) must be >= 1"
                    .into(),
            ));
        }
        if self.max_active_leases_per_owner < self.max_active_leases_per_worker {
            return Err(FleetError::LeaseFormat(
                "max_active_leases_per_owner must be >= max_active_leases_per_worker".into(),
            ));
        }
        if self.max_reserved_compute_units_per_owner < self.max_reserved_compute_units_per_worker {
            return Err(FleetError::LeaseFormat(
                "max_reserved_compute_units_per_owner must be >= max_reserved_compute_units_per_worker"
                    .into(),
            ));
        }
        if self.max_expanded_payload_bytes < self.max_decoded_payload_bytes {
            return Err(FleetError::LeaseFormat(
                "max_expanded_payload_bytes must be >= max_decoded_payload_bytes".into(),
            ));
        }
        if self.max_global_outstanding_bytes < self.max_outstanding_bytes_per_worker {
            return Err(FleetError::LeaseFormat(
                "max_global_outstanding_bytes must be >= max_outstanding_bytes_per_worker".into(),
            ));
        }
        if self.per_owner_credit_quota < self.base_verification_credit_cost
            || self.per_worker_credit_quota < self.base_verification_credit_cost
            || self.global_verification_credit_pool < self.base_verification_credit_cost
        {
            return Err(FleetError::LeaseFormat(
                "credit quotas must be >= base_verification_credit_cost".into(),
            ));
        }
        Ok(())
    }

    pub fn policy_digest(&self) -> Digest {
        let mut h = Hasher::new();
        h.update_domain(ANTI_DOS_POLICY_DOMAIN);
        h.update(self.to_json().to_canonical_string().as_bytes());
        h.finalize()
    }

    /// Deterministic pre-work verification credit cost computed BEFORE enqueuing.
    pub fn verification_credit_cost(&self, metrics: &ProposalComplexityMetrics) -> u64 {
        let bytes_factor = metrics.expanded_bytes / 16_384;
        let elab_factor = metrics.elaboration_steps / 50_000;
        self.base_verification_credit_cost
            .saturating_add(bytes_factor)
            .saturating_add(elab_factor)
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("rate_window_secs", JsonValue::Uint(self.rate_window_secs)),
            (
                "owner_max_requests_per_window",
                JsonValue::Uint(self.owner_max_requests_per_window),
            ),
            (
                "worker_max_requests_per_window",
                JsonValue::Uint(self.worker_max_requests_per_window),
            ),
            (
                "max_active_leases_per_owner",
                JsonValue::from(self.max_active_leases_per_owner),
            ),
            (
                "max_active_leases_per_worker",
                JsonValue::from(self.max_active_leases_per_worker),
            ),
            (
                "max_reserved_compute_units_per_owner",
                JsonValue::Uint(self.max_reserved_compute_units_per_owner),
            ),
            (
                "max_reserved_compute_units_per_worker",
                JsonValue::Uint(self.max_reserved_compute_units_per_worker),
            ),
            (
                "max_wire_frame_bytes",
                JsonValue::Uint(self.max_wire_frame_bytes),
            ),
            (
                "max_decoded_payload_bytes",
                JsonValue::Uint(self.max_decoded_payload_bytes),
            ),
            (
                "max_expanded_payload_bytes",
                JsonValue::Uint(self.max_expanded_payload_bytes),
            ),
            (
                "max_outstanding_bytes_per_owner",
                JsonValue::Uint(self.max_outstanding_bytes_per_owner),
            ),
            (
                "max_outstanding_bytes_per_worker",
                JsonValue::Uint(self.max_outstanding_bytes_per_worker),
            ),
            (
                "max_global_outstanding_bytes",
                JsonValue::Uint(self.max_global_outstanding_bytes),
            ),
            (
                "max_ast_depth",
                JsonValue::Uint(u64::from(self.max_ast_depth)),
            ),
            (
                "max_ast_fanout",
                JsonValue::Uint(u64::from(self.max_ast_fanout)),
            ),
            (
                "max_elaboration_steps",
                JsonValue::Uint(self.max_elaboration_steps),
            ),
            ("max_cpu_ms", JsonValue::Uint(self.max_cpu_ms)),
            ("max_memory_kib", JsonValue::Uint(self.max_memory_kib)),
            ("max_wall_ms", JsonValue::Uint(self.max_wall_ms)),
            (
                "max_retries_per_proposal",
                JsonValue::Uint(u64::from(self.max_retries_per_proposal)),
            ),
            (
                "max_duplicate_spam_per_worker",
                JsonValue::Uint(self.max_duplicate_spam_per_worker),
            ),
            (
                "base_verification_credit_cost",
                JsonValue::Uint(self.base_verification_credit_cost),
            ),
            (
                "rejected_attempt_penalty_credits",
                JsonValue::Uint(self.rejected_attempt_penalty_credits),
            ),
            (
                "per_owner_credit_quota",
                JsonValue::Uint(self.per_owner_credit_quota),
            ),
            (
                "per_worker_credit_quota",
                JsonValue::Uint(self.per_worker_credit_quota),
            ),
            (
                "global_verification_credit_pool",
                JsonValue::Uint(self.global_verification_credit_pool),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, FleetError> {
        let cfg = Self {
            rate_window_secs: val
                .req_u64("rate_window_secs")
                .map_err(FleetError::CorruptState)?,
            owner_max_requests_per_window: val
                .req_u64("owner_max_requests_per_window")
                .map_err(FleetError::CorruptState)?,
            worker_max_requests_per_window: val
                .req_u64("worker_max_requests_per_window")
                .map_err(FleetError::CorruptState)?,
            max_active_leases_per_owner: usize::try_from(
                val.req_u64("max_active_leases_per_owner")
                    .map_err(FleetError::CorruptState)?,
            )
            .map_err(|_| {
                FleetError::CorruptState("max_active_leases_per_owner exceeds usize".into())
            })?,
            max_active_leases_per_worker: usize::try_from(
                val.req_u64("max_active_leases_per_worker")
                    .map_err(FleetError::CorruptState)?,
            )
            .map_err(|_| {
                FleetError::CorruptState("max_active_leases_per_worker exceeds usize".into())
            })?,
            max_reserved_compute_units_per_owner: val
                .req_u64("max_reserved_compute_units_per_owner")
                .map_err(FleetError::CorruptState)?,
            max_reserved_compute_units_per_worker: val
                .req_u64("max_reserved_compute_units_per_worker")
                .map_err(FleetError::CorruptState)?,
            max_wire_frame_bytes: val
                .req_u64("max_wire_frame_bytes")
                .map_err(FleetError::CorruptState)?,
            max_decoded_payload_bytes: val
                .req_u64("max_decoded_payload_bytes")
                .map_err(FleetError::CorruptState)?,
            max_expanded_payload_bytes: val
                .req_u64("max_expanded_payload_bytes")
                .map_err(FleetError::CorruptState)?,
            max_outstanding_bytes_per_owner: val
                .req_u64("max_outstanding_bytes_per_owner")
                .map_err(FleetError::CorruptState)?,
            max_outstanding_bytes_per_worker: val
                .req_u64("max_outstanding_bytes_per_worker")
                .map_err(FleetError::CorruptState)?,
            max_global_outstanding_bytes: val
                .req_u64("max_global_outstanding_bytes")
                .map_err(FleetError::CorruptState)?,
            max_ast_depth: req_u32(val, "max_ast_depth").map_err(FleetError::CorruptState)?,
            max_ast_fanout: req_u32(val, "max_ast_fanout").map_err(FleetError::CorruptState)?,
            max_elaboration_steps: val
                .req_u64("max_elaboration_steps")
                .map_err(FleetError::CorruptState)?,
            max_cpu_ms: val
                .req_u64("max_cpu_ms")
                .map_err(FleetError::CorruptState)?,
            max_memory_kib: val
                .req_u64("max_memory_kib")
                .map_err(FleetError::CorruptState)?,
            max_wall_ms: val
                .req_u64("max_wall_ms")
                .map_err(FleetError::CorruptState)?,
            max_retries_per_proposal: req_u32(val, "max_retries_per_proposal")
                .map_err(FleetError::CorruptState)?,
            max_duplicate_spam_per_worker: val
                .req_u64("max_duplicate_spam_per_worker")
                .map_err(FleetError::CorruptState)?,
            base_verification_credit_cost: val
                .req_u64("base_verification_credit_cost")
                .map_err(FleetError::CorruptState)?,
            rejected_attempt_penalty_credits: val
                .req_u64("rejected_attempt_penalty_credits")
                .map_err(FleetError::CorruptState)?,
            per_owner_credit_quota: val
                .req_u64("per_owner_credit_quota")
                .map_err(FleetError::CorruptState)?,
            per_worker_credit_quota: val
                .req_u64("per_worker_credit_quota")
                .map_err(FleetError::CorruptState)?,
            global_verification_credit_pool: val
                .req_u64("global_verification_credit_pool")
                .map_err(FleetError::CorruptState)?,
        };
        cfg.validate()?;
        Ok(cfg)
    }
}

/// Bounded structural & resource envelope declared on an untrusted proposal submission
/// and cross-checked against actual decoded bytes and AST structure BEFORE expensive work.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProposalComplexityMetrics {
    pub decoded_bytes: u64,
    pub expanded_bytes: u64,
    pub ast_depth: u32,
    pub ast_fanout: u32,
    pub elaboration_steps: u64,
    pub estimated_cpu_ms: u64,
    pub estimated_memory_kib: u64,
    pub estimated_wall_ms: u64,
    pub retry_attempt: u32,
}

impl ProposalComplexityMetrics {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("decoded_bytes", JsonValue::Uint(self.decoded_bytes)),
            ("expanded_bytes", JsonValue::Uint(self.expanded_bytes)),
            ("ast_depth", JsonValue::Uint(u64::from(self.ast_depth))),
            ("ast_fanout", JsonValue::Uint(u64::from(self.ast_fanout))),
            ("elaboration_steps", JsonValue::Uint(self.elaboration_steps)),
            ("estimated_cpu_ms", JsonValue::Uint(self.estimated_cpu_ms)),
            (
                "estimated_memory_kib",
                JsonValue::Uint(self.estimated_memory_kib),
            ),
            ("estimated_wall_ms", JsonValue::Uint(self.estimated_wall_ms)),
            (
                "retry_attempt",
                JsonValue::Uint(u64::from(self.retry_attempt)),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, FleetError> {
        check_allowed_keys(
            val,
            &[
                "decoded_bytes",
                "expanded_bytes",
                "ast_depth",
                "ast_fanout",
                "elaboration_steps",
                "estimated_cpu_ms",
                "estimated_memory_kib",
                "estimated_wall_ms",
                "retry_attempt",
            ],
            "proposal complexity metrics",
        )
        .map_err(FleetError::LeaseFormat)?;
        Ok(Self {
            decoded_bytes: val
                .req_u64("decoded_bytes")
                .map_err(FleetError::LeaseFormat)?,
            expanded_bytes: val
                .req_u64("expanded_bytes")
                .map_err(FleetError::LeaseFormat)?,
            ast_depth: req_u32(val, "ast_depth").map_err(FleetError::LeaseFormat)?,
            ast_fanout: req_u32(val, "ast_fanout").map_err(FleetError::LeaseFormat)?,
            elaboration_steps: val
                .req_u64("elaboration_steps")
                .map_err(FleetError::LeaseFormat)?,
            estimated_cpu_ms: val
                .req_u64("estimated_cpu_ms")
                .map_err(FleetError::LeaseFormat)?,
            estimated_memory_kib: val
                .req_u64("estimated_memory_kib")
                .map_err(FleetError::LeaseFormat)?,
            estimated_wall_ms: val
                .req_u64("estimated_wall_ms")
                .map_err(FleetError::LeaseFormat)?,
            retry_attempt: req_u32(val, "retry_attempt").map_err(FleetError::LeaseFormat)?,
        })
    }
}

/// Untrusted proposal submission envelope checked by [`AntiDosGate`] BEFORE quarantine
/// or expensive verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreWorkProposalEnvelope {
    pub proposal: OfflineProposal,
    pub candidate_bytes: Vec<u8>,
    pub proof_bytes: Vec<u8>,
    pub complexity: ProposalComplexityMetrics,
    /// Optional structured AST/graph preview whose actual depth and fan-out are verified
    /// iteratively (non-recursively) to catch dishonest `complexity` declarations.
    pub ast_preview: Option<JsonValue>,
}

impl PreWorkProposalEnvelope {
    pub fn from_bundle(
        bundle: OfflineProposalBundle,
        complexity: ProposalComplexityMetrics,
        ast_preview: Option<JsonValue>,
    ) -> Self {
        Self {
            proposal: bundle.proposal,
            candidate_bytes: bundle.candidate_bytes,
            proof_bytes: bundle.proof_bytes,
            complexity,
            ast_preview,
        }
    }

    pub fn into_bundle(self) -> OfflineProposalBundle {
        OfflineProposalBundle {
            proposal: self.proposal,
            candidate_bytes: self.candidate_bytes,
            proof_bytes: self.proof_bytes,
        }
    }

    pub fn as_bundle(&self) -> OfflineProposalBundle {
        OfflineProposalBundle {
            proposal: self.proposal.clone(),
            candidate_bytes: self.candidate_bytes.clone(),
            proof_bytes: self.proof_bytes.clone(),
        }
    }

    pub fn actual_decoded_bytes(&self) -> u64 {
        (self.candidate_bytes.len() as u64).saturating_add(self.proof_bytes.len() as u64)
    }

    pub fn to_json(&self) -> Result<JsonValue, FleetError> {
        let prop_json = self
            .proposal
            .to_json()
            .map_err(|e| FleetError::LeaseFormat(e.to_string()))?;
        Ok(JsonValue::object(vec![
            ("proposal", prop_json),
            (
                "candidate_hex",
                JsonValue::Str(bytes_to_hex(&self.candidate_bytes)),
            ),
            ("proof_hex", JsonValue::Str(bytes_to_hex(&self.proof_bytes))),
            ("complexity", self.complexity.to_json()),
            (
                "ast_preview",
                self.ast_preview.clone().unwrap_or(JsonValue::Null),
            ),
        ]))
    }

    pub fn from_json(val: &JsonValue, max_decoded_payload_bytes: u64) -> Result<Self, FleetError> {
        check_allowed_keys(
            val,
            &[
                "proposal",
                "candidate_hex",
                "proof_hex",
                "complexity",
                "ast_preview",
            ],
            "pre-work proposal envelope",
        )
        .map_err(FleetError::LeaseFormat)?;

        let cand_hex = val
            .req_str("candidate_hex")
            .map_err(FleetError::LeaseFormat)?;
        let proof_hex = val.req_str("proof_hex").map_err(FleetError::LeaseFormat)?;
        let raw_decoded_estimate =
            ((cand_hex.len() as u64) / 2).saturating_add((proof_hex.len() as u64) / 2);
        if raw_decoded_estimate > max_decoded_payload_bytes {
            return Err(FleetError::PreWorkPayloadLimit {
                limit_name: "decoded_payload_bytes".into(),
                observed: raw_decoded_estimate,
                limit: max_decoded_payload_bytes,
            });
        }

        let complexity = ProposalComplexityMetrics::from_json(
            val.req_object("complexity")
                .map_err(FleetError::LeaseFormat)?,
        )?;
        let candidate_bytes = hex_to_bytes(cand_hex).map_err(FleetError::LeaseFormat)?;
        let proof_bytes = hex_to_bytes(proof_hex).map_err(FleetError::LeaseFormat)?;
        let proposal = OfflineProposal::from_json(
            val.req_object("proposal")
                .map_err(FleetError::LeaseFormat)?,
        )
        .map_err(|e| FleetError::LeaseFormat(e.to_string()))?;
        let ast_preview = match val.get("ast_preview") {
            None | Some(JsonValue::Null) => None,
            Some(v) => Some(v.clone()),
        };

        Ok(Self {
            proposal,
            candidate_bytes,
            proof_bytes,
            complexity,
            ast_preview,
        })
    }
}

/// Zero-allocation, stack-free pre-parse check on raw JSON wire bytes enforcing byte cap,
/// maximum nesting depth, and bounded flat comma/element count BEFORE calling `parse_json`.
pub fn precheck_raw_json_bounds(
    raw: &[u8],
    max_bytes: u64,
    max_depth: u32,
) -> Result<(), FleetError> {
    precheck_raw_json_bounds_with_elements(raw, max_bytes, max_depth, MAX_RAW_JSON_ELEMENTS)
}

/// Zero-allocation, stack-free pre-parse check on raw JSON wire bytes enforcing byte cap,
/// maximum nesting depth, and explicit flat comma/element cap BEFORE calling `parse_json`.
pub fn precheck_raw_json_bounds_with_elements(
    raw: &[u8],
    max_bytes: u64,
    max_depth: u32,
    max_elements: u64,
) -> Result<(), FleetError> {
    if (raw.len() as u64) > max_bytes {
        return Err(FleetError::PreWorkPayloadLimit {
            limit_name: "raw_wire_frame_bytes".into(),
            observed: raw.len() as u64,
            limit: max_bytes,
        });
    }
    let mut depth: u32 = 0;
    let mut element_count: u64 = 0;
    let mut in_string = false;
    let mut escaped = false;
    for &b in raw {
        if in_string {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_string = false;
            }
            continue;
        }
        match b {
            b'"' => in_string = true,
            b'{' | b'[' => {
                depth = depth.saturating_add(1);
                if depth > max_depth {
                    return Err(FleetError::PreWorkComplexityLimit {
                        limit_name: "raw_json_nesting_depth".into(),
                        observed: u64::from(depth),
                        limit: u64::from(max_depth),
                    });
                }
                element_count = element_count.saturating_add(1);
                if element_count > max_elements {
                    return Err(FleetError::PreWorkComplexityLimit {
                        limit_name: "raw_json_element_count".into(),
                        observed: element_count,
                        limit: max_elements,
                    });
                }
            }
            b',' => {
                element_count = element_count.saturating_add(1);
                if element_count > max_elements {
                    return Err(FleetError::PreWorkComplexityLimit {
                        limit_name: "raw_json_element_count".into(),
                        observed: element_count,
                        limit: max_elements,
                    });
                }
            }
            b'}' | b']' => {
                depth = depth.saturating_sub(1);
            }
            _ => {}
        }
    }
    Ok(())
}

/// Stack-safe iterative structural inspector checking AST/graph depth, fan-out, and node count.
pub fn inspect_json_complexity(
    val: &JsonValue,
    max_depth: u32,
    max_fanout: u32,
) -> Result<(u32, u32, u64), FleetError> {
    let mut stack: Vec<(&JsonValue, u32)> = vec![(val, 1)];
    let mut observed_depth: u32 = 0;
    let mut observed_fanout: u32 = 0;
    let mut nodes: u64 = 0;

    while let Some((cur, depth)) = stack.pop() {
        nodes = nodes.saturating_add(1);
        if nodes > MAX_AST_INSPECT_NODES {
            return Err(FleetError::PreWorkComplexityLimit {
                limit_name: "ast_node_count".into(),
                observed: nodes,
                limit: MAX_AST_INSPECT_NODES,
            });
        }
        if depth > observed_depth {
            observed_depth = depth;
        }
        if depth > max_depth {
            return Err(FleetError::PreWorkComplexityLimit {
                limit_name: "ast_depth".into(),
                observed: u64::from(depth),
                limit: u64::from(max_depth),
            });
        }
        match cur {
            JsonValue::Array(items) => {
                let fanout = u32::try_from(items.len()).unwrap_or(u32::MAX);
                if fanout > observed_fanout {
                    observed_fanout = fanout;
                }
                if fanout > max_fanout {
                    return Err(FleetError::PreWorkComplexityLimit {
                        limit_name: "ast_fanout".into(),
                        observed: u64::from(fanout),
                        limit: u64::from(max_fanout),
                    });
                }
                for item in items {
                    stack.push((item, depth.saturating_add(1)));
                }
            }
            JsonValue::Object(entries) => {
                let fanout = u32::try_from(entries.len()).unwrap_or(u32::MAX);
                if fanout > observed_fanout {
                    observed_fanout = fanout;
                }
                if fanout > max_fanout {
                    return Err(FleetError::PreWorkComplexityLimit {
                        limit_name: "ast_fanout".into(),
                        observed: u64::from(fanout),
                        limit: u64::from(max_fanout),
                    });
                }
                for (_, v) in entries {
                    stack.push((v, depth.saturating_add(1)));
                }
            }
            _ => {}
        }
    }
    Ok((observed_depth, observed_fanout, nodes))
}

/// Bounded limits for [`QuarantineStore`], strictly outside `.cas/`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct QuarantineConfig {
    pub max_quarantined_files: usize,
    pub max_quarantined_bytes: u64,
}

impl Default for QuarantineConfig {
    fn default() -> Self {
        Self {
            max_quarantined_files: MAX_QUARANTINE_FILES_DEFAULT,
            max_quarantined_bytes: 64 * 1024 * 1024,
        }
    }
}

/// Receipt proving an untrusted input was quarantined strictly outside `.cas/` with
/// pre-reserved verification credit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuarantineReceipt {
    pub content_digest: ProposalContentDigest,
    pub quarantined_path: PathBuf,
    pub quarantined_bytes: u64,
    pub reserved_verification_credits: u64,
    pub reserved_outstanding_bytes: u64,
}

/// Crash-safe quarantine store for untrusted fleet submissions strictly OUTSIDE `.cas/`.
///
/// Rejects `.cas/` overlap, parent/child overlap, path traversal, and symlinks fail-closed.
#[derive(Debug, Clone)]
pub struct QuarantineStore {
    root: PathBuf,
    cas_guard: PathBuf,
    config: QuarantineConfig,
}

impl QuarantineStore {
    pub fn open(
        quarantine_root: impl AsRef<Path>,
        cas_guard: impl AsRef<Path>,
        config: QuarantineConfig,
    ) -> Result<Self, FleetError> {
        if config.max_quarantined_files == 0 || config.max_quarantined_bytes == 0 {
            return Err(FleetError::QuarantineIsolation(
                "quarantine limits must be >= 1".into(),
            ));
        }
        let q_path = quarantine_root.as_ref();
        let cas_path = cas_guard.as_ref();
        if let Ok(meta) = fs::symlink_metadata(q_path)
            && meta.file_type().is_symlink()
        {
            return Err(FleetError::QuarantineIsolation(format!(
                "refusing symlink quarantine root '{}'",
                q_path.display()
            )));
        }
        let canon_q = reject_path_overlapping_cas(q_path, "fleet quarantine store", cas_path, true)
            .map_err(FleetError::QuarantineIsolation)?;
        let canon_cas = canonicalize_with_existing_ancestor(cas_path)
            .map_err(FleetError::QuarantineIsolation)?;

        fs::create_dir_all(&canon_q).map_err(|e| {
            FleetError::StorageIo(format!(
                "failed to create quarantine root '{}': {e}",
                canon_q.display()
            ))
        })?;
        let staged = canon_q.join("staged");
        if let Ok(meta) = fs::symlink_metadata(&staged)
            && meta.file_type().is_symlink()
        {
            return Err(FleetError::QuarantineIsolation(format!(
                "refusing symlink quarantine staged dir '{}'",
                staged.display()
            )));
        }
        let _ = reject_path_overlapping_cas(&staged, "quarantine staged dir", &canon_cas, true)
            .map_err(FleetError::QuarantineIsolation)?;
        fs::create_dir_all(&staged).map_err(|e| {
            FleetError::StorageIo(format!("failed to create quarantine staged dir: {e}"))
        })?;

        let store = Self {
            root: canon_q,
            cas_guard: canon_cas,
            config,
        };
        store.verify_or_init_manifest()?;
        Ok(store)
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    pub fn cas_guard(&self) -> &Path {
        &self.cas_guard
    }

    fn validate_child(
        &self,
        path: &Path,
        label: &str,
        is_dir: bool,
    ) -> Result<PathBuf, FleetError> {
        if let Ok(meta) = fs::symlink_metadata(path)
            && meta.file_type().is_symlink()
        {
            return Err(FleetError::QuarantineIsolation(format!(
                "refusing symlink {label} at '{}'",
                path.display()
            )));
        }
        let canon = reject_path_overlapping_cas(path, label, &self.cas_guard, is_dir)
            .map_err(FleetError::QuarantineIsolation)?;
        if !canon.starts_with(&self.root) {
            return Err(FleetError::QuarantineIsolation(format!(
                "refusing {label} '{}' escaping quarantine root '{}'",
                path.display(),
                self.root.display()
            )));
        }
        Ok(canon)
    }

    fn verify_or_init_manifest(&self) -> Result<(), FleetError> {
        let mpath = self.validate_child(
            &self.root.join("manifest.json"),
            "quarantine manifest",
            false,
        )?;
        if mpath.exists() {
            let raw = fs::read_to_string(&mpath).map_err(|e| {
                FleetError::StorageIo(format!("failed reading quarantine manifest: {e}"))
            })?;
            let val = parse_json(&raw).map_err(|e| {
                FleetError::CorruptState(format!("corrupt quarantine manifest: {e}"))
            })?;
            let rtype = val
                .req_str("record_type")
                .map_err(FleetError::CorruptState)?;
            let kclass = val
                .req_str("knowledge_class")
                .map_err(FleetError::CorruptState)?;
            let ver = val
                .req_u64("schema_version")
                .map_err(FleetError::CorruptState)?;
            if rtype != QUARANTINE_MANIFEST_TYPE
                || kclass != QUARANTINE_KNOWLEDGE_CLASS
                || ver != QUARANTINE_SCHEMA_VERSION
            {
                return Err(FleetError::CorruptState(format!(
                    "incompatible quarantine manifest (type={rtype}, class={kclass}, ver={ver})"
                )));
            }
            return Ok(());
        }
        let doc = JsonValue::object(vec![
            ("record_type", JsonValue::from(QUARANTINE_MANIFEST_TYPE)),
            (
                "knowledge_class",
                JsonValue::from(QUARANTINE_KNOWLEDGE_CLASS),
            ),
            ("schema_version", JsonValue::Uint(QUARANTINE_SCHEMA_VERSION)),
        ]);
        atomic_write(&mpath, doc.to_pretty_string().as_bytes())
            .map_err(|e| FleetError::StorageIo(e.to_string()))?;
        sync_dir(&self.root).map_err(|e| FleetError::StorageIo(e.to_string()))?;
        Ok(())
    }

    pub fn usage_counts(&self) -> Result<(usize, u64), FleetError> {
        let staged = self.validate_child(&self.root.join("staged"), "quarantine staged", true)?;
        let mut files = 0usize;
        let mut bytes = 0u64;
        for entry in fs::read_dir(&staged).map_err(|e| FleetError::StorageIo(e.to_string()))? {
            let entry = entry.map_err(|e| FleetError::StorageIo(e.to_string()))?;
            let path = entry.path();
            if path.extension().and_then(|s| s.to_str()) == Some("json") {
                let meta = fs::symlink_metadata(&path)
                    .map_err(|e| FleetError::StorageIo(e.to_string()))?;
                if meta.file_type().is_symlink() {
                    return Err(FleetError::QuarantineIsolation(format!(
                        "symlink detected inside quarantine staged dir: '{}'",
                        path.display()
                    )));
                }
                files = files.saturating_add(1);
                bytes = bytes.saturating_add(meta.len());
            }
        }
        Ok((files, bytes))
    }

    pub fn stage_envelope(
        &self,
        content_digest: ProposalContentDigest,
        envelope: &PreWorkProposalEnvelope,
    ) -> Result<(PathBuf, u64), FleetError> {
        let staged = self.validate_child(&self.root.join("staged"), "quarantine staged", true)?;
        let dest = self.validate_child(
            &staged.join(format!("{}.json", content_digest.to_hex())),
            "quarantined proposal",
            false,
        )?;
        let bytes = envelope.to_json()?.to_canonical_string().into_bytes();
        let byte_len = bytes.len() as u64;
        if !dest.exists() {
            let (cur_files, cur_bytes) = self.usage_counts()?;
            if cur_files >= self.config.max_quarantined_files {
                return Err(FleetError::QuarantineIsolation(format!(
                    "quarantine file count {cur_files} reached cap {}",
                    self.config.max_quarantined_files
                )));
            }
            if cur_bytes.saturating_add(byte_len) > self.config.max_quarantined_bytes {
                return Err(FleetError::QuarantineIsolation(format!(
                    "quarantine disk usage {} + {} exceeds cap {}",
                    cur_bytes, byte_len, self.config.max_quarantined_bytes
                )));
            }
            atomic_write(&dest, &bytes).map_err(|e| FleetError::StorageIo(e.to_string()))?;
            sync_dir(&staged).map_err(|e| FleetError::StorageIo(e.to_string()))?;
        }
        Ok((dest, byte_len))
    }

    pub fn read_staged_envelope(
        &self,
        content_digest: ProposalContentDigest,
        max_decoded_payload_bytes: u64,
    ) -> Result<Option<PreWorkProposalEnvelope>, FleetError> {
        let staged = self.validate_child(&self.root.join("staged"), "quarantine staged", true)?;
        let path = self.validate_child(
            &staged.join(format!("{}.json", content_digest.to_hex())),
            "quarantined proposal",
            false,
        )?;
        if !path.exists() {
            return Ok(None);
        }
        let raw = fs::read_to_string(&path).map_err(|e| FleetError::StorageIo(e.to_string()))?;
        let val = parse_json(&raw)
            .map_err(|e| FleetError::CorruptState(format!("corrupt quarantined envelope: {e}")))?;
        let env = PreWorkProposalEnvelope::from_json(&val, max_decoded_payload_bytes)?;
        let actual = env
            .proposal
            .content_digest()
            .map_err(|e| FleetError::CorruptState(e.to_string()))?;
        if actual != content_digest {
            return Err(FleetError::CorruptState(format!(
                "quarantined envelope digest mismatch: expected {content_digest}, found {actual}"
            )));
        }
        Ok(Some(env))
    }
}

/// Audit record of every credit charge (both valid reservations and offender penalties).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuotaChargeRecord {
    pub owner_id: String,
    pub worker_id: String,
    pub boundary: Option<FleetRejectionBoundary>,
    pub credits_charged: u64,
    pub unix_secs: u64,
    pub reason: String,
}

impl QuotaChargeRecord {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("owner_id", JsonValue::from(self.owner_id.as_str())),
            ("worker_id", JsonValue::from(self.worker_id.as_str())),
            (
                "boundary",
                self.boundary
                    .map_or(JsonValue::Null, |b| JsonValue::from(b.as_str())),
            ),
            ("credits_charged", JsonValue::Uint(self.credits_charged)),
            ("unix_secs", JsonValue::Uint(self.unix_secs)),
            ("reason", JsonValue::from(self.reason.as_str())),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, FleetError> {
        let boundary = match val.get("boundary") {
            None | Some(JsonValue::Null) => None,
            Some(JsonValue::Str(s)) => {
                Some(FleetRejectionBoundary::parse(s).map_err(FleetError::CorruptState)?)
            }
            Some(_) => {
                return Err(FleetError::CorruptState(
                    "charge boundary must be string or null".into(),
                ));
            }
        };
        Ok(Self {
            owner_id: val
                .req_str("owner_id")
                .map_err(FleetError::CorruptState)?
                .to_string(),
            worker_id: val
                .req_str("worker_id")
                .map_err(FleetError::CorruptState)?
                .to_string(),
            boundary,
            credits_charged: val
                .req_u64("credits_charged")
                .map_err(FleetError::CorruptState)?,
            unix_secs: val.req_u64("unix_secs").map_err(FleetError::CorruptState)?,
            reason: val
                .req_str("reason")
                .map_err(FleetError::CorruptState)?
                .to_string(),
        })
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct PrincipalAccounting {
    window_start_unix: u64,
    window_requests: u64,
    outstanding_bytes: u64,
    credits_charged: u64,
    credits_reserved: u64,
    penalty_credits_charged: u64,
    accepted_attempts: u64,
    rejected_attempts: u64,
    duplicate_attempts: u64,
}

impl PrincipalAccounting {
    fn reset_window_if_elapsed(&mut self, now_unix: u64, window_secs: u64) {
        if self.window_start_unix == 0
            || now_unix >= self.window_start_unix.saturating_add(window_secs)
        {
            self.window_start_unix = now_unix;
            self.window_requests = 0;
        }
    }

    fn available_credits(&self, quota: u64) -> u64 {
        quota.saturating_sub(self.credits_charged.saturating_add(self.credits_reserved))
    }

    fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("window_start_unix", JsonValue::Uint(self.window_start_unix)),
            ("window_requests", JsonValue::Uint(self.window_requests)),
            ("outstanding_bytes", JsonValue::Uint(self.outstanding_bytes)),
            ("credits_charged", JsonValue::Uint(self.credits_charged)),
            ("credits_reserved", JsonValue::Uint(self.credits_reserved)),
            (
                "penalty_credits_charged",
                JsonValue::Uint(self.penalty_credits_charged),
            ),
            ("accepted_attempts", JsonValue::Uint(self.accepted_attempts)),
            ("rejected_attempts", JsonValue::Uint(self.rejected_attempts)),
            (
                "duplicate_attempts",
                JsonValue::Uint(self.duplicate_attempts),
            ),
        ])
    }

    fn from_json(val: &JsonValue) -> Result<Self, FleetError> {
        Ok(Self {
            window_start_unix: val
                .req_u64("window_start_unix")
                .map_err(FleetError::CorruptState)?,
            window_requests: val
                .req_u64("window_requests")
                .map_err(FleetError::CorruptState)?,
            outstanding_bytes: val
                .req_u64("outstanding_bytes")
                .map_err(FleetError::CorruptState)?,
            credits_charged: val
                .req_u64("credits_charged")
                .map_err(FleetError::CorruptState)?,
            credits_reserved: val
                .req_u64("credits_reserved")
                .map_err(FleetError::CorruptState)?,
            penalty_credits_charged: val
                .req_u64("penalty_credits_charged")
                .map_err(FleetError::CorruptState)?,
            accepted_attempts: val
                .req_u64("accepted_attempts")
                .map_err(FleetError::CorruptState)?,
            rejected_attempts: val
                .req_u64("rejected_attempts")
                .map_err(FleetError::CorruptState)?,
            duplicate_attempts: val
                .req_u64("duplicate_attempts")
                .map_err(FleetError::CorruptState)?,
        })
    }
}

/// Read-only snapshot of an owner's anti-DoS quota state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OwnerQuotaSnapshot {
    pub owner_id: String,
    pub window_requests: u64,
    pub outstanding_bytes: u64,
    pub credits_charged: u64,
    pub credits_reserved: u64,
    pub penalty_credits_charged: u64,
    pub accepted_attempts: u64,
    pub rejected_attempts: u64,
    pub duplicate_attempts: u64,
}

/// Read-only snapshot of a worker's anti-DoS quota state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorkerQuotaSnapshot {
    pub worker_id: String,
    pub window_requests: u64,
    pub outstanding_bytes: u64,
    pub credits_charged: u64,
    pub credits_reserved: u64,
    pub penalty_credits_charged: u64,
    pub accepted_attempts: u64,
    pub rejected_attempts: u64,
    pub duplicate_attempts: u64,
}

/// Aggregate telemetry snapshot from [`AntiDosGate`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AntiDosMetricsSnapshot {
    pub global_outstanding_bytes: u64,
    pub global_verification_credits_charged: u64,
    pub global_verification_credits_reserved: u64,
    pub global_verification_credits_available: u64,
    pub owners: BTreeMap<String, OwnerQuotaSnapshot>,
    pub workers: BTreeMap<String, WorkerQuotaSnapshot>,
    pub total_charge_records: usize,
}

/// Stateful pre-work anti-DoS gate enforcing isolated per-owner and per-worker limits,
/// offender rejection penalties, verification credit pre-reservation, and fair progress.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AntiDosGate {
    config: AntiDosConfig,
    owners: BTreeMap<String, PrincipalAccounting>,
    workers: BTreeMap<String, PrincipalAccounting>,
    global_outstanding_bytes: u64,
    global_credits_charged: u64,
    global_credits_reserved: u64,
    charge_log: Vec<QuotaChargeRecord>,
}

impl AntiDosGate {
    pub fn new(config: AntiDosConfig) -> Result<Self, FleetError> {
        config.validate()?;
        Ok(Self {
            config,
            owners: BTreeMap::new(),
            workers: BTreeMap::new(),
            global_outstanding_bytes: 0,
            global_credits_charged: 0,
            global_credits_reserved: 0,
            charge_log: Vec::new(),
        })
    }

    pub const fn config(&self) -> &AntiDosConfig {
        &self.config
    }

    pub fn global_available_verification_credits(&self) -> u64 {
        self.config.global_verification_credit_pool.saturating_sub(
            self.global_credits_charged
                .saturating_add(self.global_credits_reserved),
        )
    }

    pub fn owner_available_credits(&self, owner_id: &str) -> u64 {
        self.owners
            .get(owner_id)
            .map_or(self.config.per_owner_credit_quota, |o| {
                o.available_credits(self.config.per_owner_credit_quota)
            })
    }

    pub fn worker_available_credits(&self, worker_id: &str) -> u64 {
        self.workers
            .get(worker_id)
            .map_or(self.config.per_worker_credit_quota, |w| {
                w.available_credits(self.config.per_worker_credit_quota)
            })
    }

    /// Counts a valid non-proposal RPC (`request_lease`, `poll_discoveries`, empty submit,
    /// etc.) against the caller's per-window rate limit WITHOUT incrementing `accepted_attempts`.
    pub fn record_rate_counted_request(&mut self, owner_id: &str, worker_id: &str, now_unix: u64) {
        let window_secs = self.config.rate_window_secs;
        let owner = self.owners.entry(owner_id.to_string()).or_default();
        owner.reset_window_if_elapsed(now_unix, window_secs);
        owner.window_requests = owner.window_requests.saturating_add(1);

        let worker = self.workers.entry(worker_id.to_string()).or_default();
        worker.reset_window_if_elapsed(now_unix, window_secs);
        worker.window_requests = worker.window_requests.saturating_add(1);
    }

    pub fn charge_log(&self) -> &[QuotaChargeRecord] {
        &self.charge_log
    }

    pub fn owner_snapshot(&self, owner_id: &str) -> Option<OwnerQuotaSnapshot> {
        self.owners.get(owner_id).map(|a| OwnerQuotaSnapshot {
            owner_id: owner_id.to_string(),
            window_requests: a.window_requests,
            outstanding_bytes: a.outstanding_bytes,
            credits_charged: a.credits_charged,
            credits_reserved: a.credits_reserved,
            penalty_credits_charged: a.penalty_credits_charged,
            accepted_attempts: a.accepted_attempts,
            rejected_attempts: a.rejected_attempts,
            duplicate_attempts: a.duplicate_attempts,
        })
    }

    pub fn worker_snapshot(&self, worker_id: &str) -> Option<WorkerQuotaSnapshot> {
        self.workers.get(worker_id).map(|a| WorkerQuotaSnapshot {
            worker_id: worker_id.to_string(),
            window_requests: a.window_requests,
            outstanding_bytes: a.outstanding_bytes,
            credits_charged: a.credits_charged,
            credits_reserved: a.credits_reserved,
            penalty_credits_charged: a.penalty_credits_charged,
            accepted_attempts: a.accepted_attempts,
            rejected_attempts: a.rejected_attempts,
            duplicate_attempts: a.duplicate_attempts,
        })
    }

    pub fn metrics_snapshot(&self) -> AntiDosMetricsSnapshot {
        let owners = self
            .owners
            .iter()
            .map(|(k, a)| {
                (
                    k.clone(),
                    OwnerQuotaSnapshot {
                        owner_id: k.clone(),
                        window_requests: a.window_requests,
                        outstanding_bytes: a.outstanding_bytes,
                        credits_charged: a.credits_charged,
                        credits_reserved: a.credits_reserved,
                        penalty_credits_charged: a.penalty_credits_charged,
                        accepted_attempts: a.accepted_attempts,
                        rejected_attempts: a.rejected_attempts,
                        duplicate_attempts: a.duplicate_attempts,
                    },
                )
            })
            .collect();
        let workers = self
            .workers
            .iter()
            .map(|(k, a)| {
                (
                    k.clone(),
                    WorkerQuotaSnapshot {
                        worker_id: k.clone(),
                        window_requests: a.window_requests,
                        outstanding_bytes: a.outstanding_bytes,
                        credits_charged: a.credits_charged,
                        credits_reserved: a.credits_reserved,
                        penalty_credits_charged: a.penalty_credits_charged,
                        accepted_attempts: a.accepted_attempts,
                        rejected_attempts: a.rejected_attempts,
                        duplicate_attempts: a.duplicate_attempts,
                    },
                )
            })
            .collect();
        AntiDosMetricsSnapshot {
            global_outstanding_bytes: self.global_outstanding_bytes,
            global_verification_credits_charged: self.global_credits_charged,
            global_verification_credits_reserved: self.global_credits_reserved,
            global_verification_credits_available: self.global_available_verification_credits(),
            owners,
            workers,
            total_charge_records: self.charge_log.len(),
        }
    }

    /// Charges a hostile or rejected attempt against the offender's owner & worker quotas
    /// without impacting any unrelated honest owner or worker.
    pub fn charge_rejected_attempt(
        &mut self,
        owner_id: &str,
        worker_id: &str,
        boundary: FleetRejectionBoundary,
        now_unix: u64,
        reason: impl Into<String>,
        is_duplicate: bool,
    ) {
        let penalty = self.config.rejected_attempt_penalty_credits;
        let window_secs = self.config.rate_window_secs;
        let owner_cap = self.config.per_owner_credit_quota;
        let worker_cap = self.config.per_worker_credit_quota;

        let owner = self.owners.entry(owner_id.to_string()).or_default();
        owner.reset_window_if_elapsed(now_unix, window_secs);
        owner.window_requests = owner.window_requests.saturating_add(1);
        owner.rejected_attempts = owner.rejected_attempts.saturating_add(1);
        if is_duplicate {
            owner.duplicate_attempts = owner.duplicate_attempts.saturating_add(1);
        }
        let owner_charge = penalty.min(owner.available_credits(owner_cap));
        owner.credits_charged = owner.credits_charged.saturating_add(owner_charge);
        owner.penalty_credits_charged = owner.penalty_credits_charged.saturating_add(penalty);

        let worker = self.workers.entry(worker_id.to_string()).or_default();
        worker.reset_window_if_elapsed(now_unix, window_secs);
        worker.window_requests = worker.window_requests.saturating_add(1);
        worker.rejected_attempts = worker.rejected_attempts.saturating_add(1);
        if is_duplicate {
            worker.duplicate_attempts = worker.duplicate_attempts.saturating_add(1);
        }
        let worker_charge = penalty.min(worker.available_credits(worker_cap));
        worker.credits_charged = worker.credits_charged.saturating_add(worker_charge);
        worker.penalty_credits_charged = worker.penalty_credits_charged.saturating_add(penalty);

        // Notice: offender penalty is charged against the offender's own owner/worker quotas
        // rather than draining unrelated workers' global verification pool!
        self.push_charge_log(QuotaChargeRecord {
            owner_id: owner_id.to_string(),
            worker_id: worker_id.to_string(),
            boundary: Some(boundary),
            credits_charged: penalty,
            unix_secs: now_unix,
            reason: reason.into(),
        });
    }

    fn push_charge_log(&mut self, rec: QuotaChargeRecord) {
        if self.charge_log.len() >= MAX_CHARGE_LOG_ENTRIES {
            self.charge_log.remove(0);
        }
        self.charge_log.push(rec);
    }

    /// Pre-parse wire check executed BEFORE allocating or parsing the request body.
    pub fn check_raw_wire_size(
        &mut self,
        owner_id: &str,
        worker_id: &str,
        raw_wire_bytes: u64,
        now_unix: u64,
    ) -> Result<(), FleetError> {
        if raw_wire_bytes > self.config.max_wire_frame_bytes {
            let err = FleetError::PreWorkPayloadLimit {
                limit_name: "wire_frame_bytes".into(),
                observed: raw_wire_bytes,
                limit: self.config.max_wire_frame_bytes,
            };
            self.charge_rejected_attempt(
                owner_id,
                worker_id,
                err.boundary(),
                now_unix,
                err.to_string(),
                false,
            );
            return Err(err);
        }
        Ok(())
    }

    /// Pre-work rate limit check for both `owner_id` and `worker_id` (executes BEFORE
    /// payload decoding, AST inspection, SHA-256 verification, or dedup lookup).
    pub fn check_rate_limits(
        &mut self,
        owner_id: &str,
        worker_id: &str,
        now_unix: u64,
    ) -> Result<(), FleetError> {
        let window_secs = self.config.rate_window_secs;
        let owner_rate_hit = {
            let owner = self.owners.entry(owner_id.to_string()).or_default();
            owner.reset_window_if_elapsed(now_unix, window_secs);
            if owner.window_requests >= self.config.owner_max_requests_per_window {
                Some(owner.window_requests.saturating_add(1))
            } else {
                None
            }
        };
        if let Some(obs) = owner_rate_hit {
            let err = FleetError::PreWorkRateLimit {
                subject: format!("owner:{owner_id}"),
                limit_per_window: self.config.owner_max_requests_per_window,
                observed_count: obs,
            };
            self.charge_rejected_attempt(
                owner_id,
                worker_id,
                err.boundary(),
                now_unix,
                err.to_string(),
                false,
            );
            return Err(err);
        }

        let worker_rate_hit = {
            let worker = self.workers.entry(worker_id.to_string()).or_default();
            worker.reset_window_if_elapsed(now_unix, window_secs);
            if worker.window_requests >= self.config.worker_max_requests_per_window {
                Some(worker.window_requests.saturating_add(1))
            } else {
                None
            }
        };
        if let Some(obs) = worker_rate_hit {
            let err = FleetError::PreWorkRateLimit {
                subject: format!("worker:{worker_id}"),
                limit_per_window: self.config.worker_max_requests_per_window,
                observed_count: obs,
            };
            self.charge_rejected_attempt(
                owner_id,
                worker_id,
                err.boundary(),
                now_unix,
                err.to_string(),
                false,
            );
            return Err(err);
        }
        Ok(())
    }

    /// Executes the full pre-work anti-DoS pipeline, reserves verification credits BEFORE
    /// enqueue, and stages the untrusted envelope inside `quarantine` strictly outside `.cas/`.
    #[allow(clippy::too_many_arguments)]
    pub fn check_reserve_and_quarantine(
        &mut self,
        owner_id: &str,
        worker_id: &str,
        raw_wire_bytes: u64,
        envelope: &PreWorkProposalEnvelope,
        now_unix: u64,
        quarantine: &QuarantineStore,
        already_seen_lease: Option<&str>,
    ) -> Result<QuarantineReceipt, FleetError> {
        validate_fleet_id(owner_id, "owner_id").map_err(FleetError::LeaseFormat)?;
        validate_fleet_id(worker_id, "worker_id").map_err(FleetError::LeaseFormat)?;

        // Stage 0: wire frame byte limit.
        self.check_raw_wire_size(owner_id, worker_id, raw_wire_bytes, now_unix)?;

        // Stage 1: per-owner AND per-worker rate limits (before any payload decoding/AST work).
        self.check_rate_limits(owner_id, worker_id, now_unix)?;

        // Stage 2: decoded size, expanded size, AST depth/fan-out, elaboration steps,
        // CPU, memory, wall-time, and bounded retries.
        if let Err(err) = self.validate_complexity_and_payload(envelope) {
            self.charge_rejected_attempt(
                owner_id,
                worker_id,
                err.boundary(),
                now_unix,
                err.to_string(),
                false,
            );
            return Err(err);
        }

        // Stage 3: verify proposal structure & exact payload bytes -> content digest.
        let content_digest = match envelope.as_bundle().validate() {
            Ok(d) => d,
            Err(e) => {
                let err = FleetError::LeaseFormat(format!("invalid proposal bundle: {e}"));
                self.charge_rejected_attempt(
                    owner_id,
                    worker_id,
                    err.boundary(),
                    now_unix,
                    err.to_string(),
                    false,
                );
                return Err(err);
            }
        };

        // Stage 4: duplicate / spam flood guard.
        if let Some(first_lease_id) = already_seen_lease {
            let err = FleetError::DuplicateResult {
                content_digest: content_digest.digest(),
                first_lease_id: first_lease_id.to_string(),
            };
            self.charge_rejected_attempt(
                owner_id,
                worker_id,
                err.boundary(),
                now_unix,
                err.to_string(),
                true,
            );
            return Err(err);
        }

        self.reserve_and_quarantine_validated(
            owner_id,
            worker_id,
            content_digest,
            envelope,
            now_unix,
            quarantine,
        )
    }

    /// Executes Stages 5-7 (outstanding bytes caps, verification credit pre-reservation,
    /// and out-of-CAS quarantine staging) for an envelope that has ALREADY passed wire size,
    /// rate-limit, complexity, bundle integrity, lease-scope, and dedup checks.
    pub fn reserve_and_quarantine_validated(
        &mut self,
        owner_id: &str,
        worker_id: &str,
        content_digest: ProposalContentDigest,
        envelope: &PreWorkProposalEnvelope,
        now_unix: u64,
        quarantine: &QuarantineStore,
    ) -> Result<QuarantineReceipt, FleetError> {
        // Stage 5: per-worker, per-owner, and global outstanding bytes caps.
        let payload_bytes = envelope
            .actual_decoded_bytes()
            .max(envelope.complexity.decoded_bytes);
        let worker_out = self
            .workers
            .get(worker_id)
            .map_or(0, |w| w.outstanding_bytes);
        if worker_out.saturating_add(payload_bytes) > self.config.max_outstanding_bytes_per_worker {
            let err = FleetError::PreWorkPayloadLimit {
                limit_name: "worker_outstanding_bytes".into(),
                observed: worker_out.saturating_add(payload_bytes),
                limit: self.config.max_outstanding_bytes_per_worker,
            };
            self.charge_rejected_attempt(
                owner_id,
                worker_id,
                err.boundary(),
                now_unix,
                err.to_string(),
                false,
            );
            return Err(err);
        }
        let owner_out = self.owners.get(owner_id).map_or(0, |o| o.outstanding_bytes);
        if owner_out.saturating_add(payload_bytes) > self.config.max_outstanding_bytes_per_owner {
            let err = FleetError::PreWorkPayloadLimit {
                limit_name: "owner_outstanding_bytes".into(),
                observed: owner_out.saturating_add(payload_bytes),
                limit: self.config.max_outstanding_bytes_per_owner,
            };
            self.charge_rejected_attempt(
                owner_id,
                worker_id,
                err.boundary(),
                now_unix,
                err.to_string(),
                false,
            );
            return Err(err);
        }
        if self.global_outstanding_bytes.saturating_add(payload_bytes)
            > self.config.max_global_outstanding_bytes
        {
            let err = FleetError::PreWorkPayloadLimit {
                limit_name: "global_outstanding_bytes".into(),
                observed: self.global_outstanding_bytes.saturating_add(payload_bytes),
                limit: self.config.max_global_outstanding_bytes,
            };
            self.charge_rejected_attempt(
                owner_id,
                worker_id,
                err.boundary(),
                now_unix,
                err.to_string(),
                false,
            );
            return Err(err);
        }

        // Stage 6: reserve verification credit BEFORE quarantine/enqueue!
        let needed_credits = self.config.verification_credit_cost(&envelope.complexity);
        let owner_avail = self.owner_available_credits(owner_id);
        if owner_avail < needed_credits {
            let err = FleetError::CreditAllowanceExhausted {
                subject: format!("owner:{owner_id}"),
                needed_units: needed_credits,
                available_units: owner_avail,
                detail: "owner verification credit quota exhausted before enqueue".into(),
            };
            self.charge_rejected_attempt(
                owner_id,
                worker_id,
                err.boundary(),
                now_unix,
                err.to_string(),
                false,
            );
            return Err(err);
        }
        let worker_avail = self.worker_available_credits(worker_id);
        if worker_avail < needed_credits {
            let err = FleetError::CreditAllowanceExhausted {
                subject: format!("worker:{worker_id}"),
                needed_units: needed_credits,
                available_units: worker_avail,
                detail: "worker verification credit quota exhausted before enqueue".into(),
            };
            self.charge_rejected_attempt(
                owner_id,
                worker_id,
                err.boundary(),
                now_unix,
                err.to_string(),
                false,
            );
            return Err(err);
        }
        let global_avail = self.global_available_verification_credits();
        if global_avail < needed_credits {
            let err = FleetError::CreditAllowanceExhausted {
                subject: "global_verification_pool".into(),
                needed_units: needed_credits,
                available_units: global_avail,
                detail: "global verification credit pool exhausted before enqueue".into(),
            };
            self.charge_rejected_attempt(
                owner_id,
                worker_id,
                err.boundary(),
                now_unix,
                err.to_string(),
                false,
            );
            return Err(err);
        }

        // Stage 7: stage raw untrusted input in quarantine strictly OUTSIDE .cas/.
        let (quarantined_path, quarantined_bytes) =
            quarantine.stage_envelope(content_digest, envelope)?;

        // Commit reservations & request counts atomically after quarantine succeeds.
        let window_secs = self.config.rate_window_secs;
        let owner = self.owners.entry(owner_id.to_string()).or_default();
        owner.reset_window_if_elapsed(now_unix, window_secs);
        owner.window_requests = owner.window_requests.saturating_add(1);
        owner.outstanding_bytes = owner.outstanding_bytes.saturating_add(payload_bytes);
        owner.credits_reserved = owner.credits_reserved.saturating_add(needed_credits);
        owner.accepted_attempts = owner.accepted_attempts.saturating_add(1);

        let worker = self.workers.entry(worker_id.to_string()).or_default();
        worker.reset_window_if_elapsed(now_unix, window_secs);
        worker.window_requests = worker.window_requests.saturating_add(1);
        worker.outstanding_bytes = worker.outstanding_bytes.saturating_add(payload_bytes);
        worker.credits_reserved = worker.credits_reserved.saturating_add(needed_credits);
        worker.accepted_attempts = worker.accepted_attempts.saturating_add(1);

        self.global_outstanding_bytes = self.global_outstanding_bytes.saturating_add(payload_bytes);
        self.global_credits_reserved = self.global_credits_reserved.saturating_add(needed_credits);
        self.push_charge_log(QuotaChargeRecord {
            owner_id: owner_id.to_string(),
            worker_id: worker_id.to_string(),
            boundary: None,
            credits_charged: needed_credits,
            unix_secs: now_unix,
            reason: format!(
                "reserved verification credits for {}",
                content_digest.to_hex()
            ),
        });

        Ok(QuarantineReceipt {
            content_digest,
            quarantined_path,
            quarantined_bytes,
            reserved_verification_credits: needed_credits,
            reserved_outstanding_bytes: payload_bytes,
        })
    }

    /// Settles pre-reserved verification credit (converting reserved -> charged) and
    /// releases outstanding-byte reservation after processing finishes.
    pub fn settle_quarantined_work(
        &mut self,
        owner_id: &str,
        worker_id: &str,
        receipt: &QuarantineReceipt,
    ) {
        if let Some(owner) = self.owners.get_mut(owner_id) {
            owner.outstanding_bytes = owner
                .outstanding_bytes
                .saturating_sub(receipt.reserved_outstanding_bytes);
            let moved = receipt
                .reserved_verification_credits
                .min(owner.credits_reserved);
            owner.credits_reserved -= moved;
            owner.credits_charged = owner.credits_charged.saturating_add(moved);
        }
        if let Some(worker) = self.workers.get_mut(worker_id) {
            worker.outstanding_bytes = worker
                .outstanding_bytes
                .saturating_sub(receipt.reserved_outstanding_bytes);
            let moved = receipt
                .reserved_verification_credits
                .min(worker.credits_reserved);
            worker.credits_reserved -= moved;
            worker.credits_charged = worker.credits_charged.saturating_add(moved);
        }
        self.global_outstanding_bytes = self
            .global_outstanding_bytes
            .saturating_sub(receipt.reserved_outstanding_bytes);
        let global_moved = receipt
            .reserved_verification_credits
            .min(self.global_credits_reserved);
        self.global_credits_reserved -= global_moved;
        self.global_credits_charged = self.global_credits_charged.saturating_add(global_moved);
    }

    /// Validates all decoded/expanded size, AST depth/fan-out, elaboration, CPU/mem/wall,
    /// and retry bounds strictly BEFORE quarantine or verification.
    pub fn validate_complexity_and_payload(
        &self,
        envelope: &PreWorkProposalEnvelope,
    ) -> Result<(), FleetError> {
        let m = &envelope.complexity;
        let actual_decoded = envelope.actual_decoded_bytes();
        let effective_decoded = actual_decoded.max(m.decoded_bytes);
        if effective_decoded > self.config.max_decoded_payload_bytes {
            return Err(FleetError::PreWorkPayloadLimit {
                limit_name: "decoded_payload_bytes".into(),
                observed: effective_decoded,
                limit: self.config.max_decoded_payload_bytes,
            });
        }
        let effective_expanded = m.expanded_bytes.max(effective_decoded);
        if effective_expanded > self.config.max_expanded_payload_bytes {
            return Err(FleetError::PreWorkPayloadLimit {
                limit_name: "expanded_payload_bytes".into(),
                observed: effective_expanded,
                limit: self.config.max_expanded_payload_bytes,
            });
        }
        if m.ast_depth > self.config.max_ast_depth {
            return Err(FleetError::PreWorkComplexityLimit {
                limit_name: "ast_depth".into(),
                observed: u64::from(m.ast_depth),
                limit: u64::from(self.config.max_ast_depth),
            });
        }
        if m.ast_fanout > self.config.max_ast_fanout {
            return Err(FleetError::PreWorkComplexityLimit {
                limit_name: "ast_fanout".into(),
                observed: u64::from(m.ast_fanout),
                limit: u64::from(self.config.max_ast_fanout),
            });
        }
        // Catch dishonest AST declarations by inspecting any supplied AST preview directly!
        if let Some(ref preview) = envelope.ast_preview {
            let _ = inspect_json_complexity(
                preview,
                self.config.max_ast_depth,
                self.config.max_ast_fanout,
            )?;
        }
        if m.elaboration_steps > self.config.max_elaboration_steps {
            return Err(FleetError::PreWorkComplexityLimit {
                limit_name: "elaboration_steps".into(),
                observed: m.elaboration_steps,
                limit: self.config.max_elaboration_steps,
            });
        }
        if m.estimated_cpu_ms > self.config.max_cpu_ms {
            return Err(FleetError::PreWorkComplexityLimit {
                limit_name: "cpu_ms".into(),
                observed: m.estimated_cpu_ms,
                limit: self.config.max_cpu_ms,
            });
        }
        if m.estimated_memory_kib > self.config.max_memory_kib {
            return Err(FleetError::PreWorkComplexityLimit {
                limit_name: "memory_kib".into(),
                observed: m.estimated_memory_kib,
                limit: self.config.max_memory_kib,
            });
        }
        if m.estimated_wall_ms > self.config.max_wall_ms {
            return Err(FleetError::PreWorkComplexityLimit {
                limit_name: "wall_ms".into(),
                observed: m.estimated_wall_ms,
                limit: self.config.max_wall_ms,
            });
        }
        if m.retry_attempt > self.config.max_retries_per_proposal {
            return Err(FleetError::PreWorkComplexityLimit {
                limit_name: "retries_per_proposal".into(),
                observed: u64::from(m.retry_attempt),
                limit: u64::from(self.config.max_retries_per_proposal),
            });
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let owners = self
            .owners
            .iter()
            .map(|(k, v)| (k.clone(), v.to_json()))
            .collect();
        let workers = self
            .workers
            .iter()
            .map(|(k, v)| (k.clone(), v.to_json()))
            .collect();
        let log = self
            .charge_log
            .iter()
            .map(QuotaChargeRecord::to_json)
            .collect();
        JsonValue::object(vec![
            ("config", self.config.to_json()),
            ("owners", JsonValue::Object(owners)),
            ("workers", JsonValue::Object(workers)),
            (
                "global_outstanding_bytes",
                JsonValue::Uint(self.global_outstanding_bytes),
            ),
            (
                "global_credits_charged",
                JsonValue::Uint(self.global_credits_charged),
            ),
            (
                "global_credits_reserved",
                JsonValue::Uint(self.global_credits_reserved),
            ),
            ("charge_log", JsonValue::Array(log)),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, FleetError> {
        let config =
            AntiDosConfig::from_json(val.req_object("config").map_err(FleetError::CorruptState)?)?;
        let mut owners = BTreeMap::new();
        for (k, v) in val
            .req_object("owners")
            .map_err(FleetError::CorruptState)?
            .as_object()
            .ok_or_else(|| FleetError::CorruptState("owners must be object".into()))?
        {
            owners.insert(k.clone(), PrincipalAccounting::from_json(v)?);
        }
        let mut workers = BTreeMap::new();
        for (k, v) in val
            .req_object("workers")
            .map_err(FleetError::CorruptState)?
            .as_object()
            .ok_or_else(|| FleetError::CorruptState("workers must be object".into()))?
        {
            workers.insert(k.clone(), PrincipalAccounting::from_json(v)?);
        }
        let mut charge_log = Vec::new();
        for item in val
            .req_array("charge_log")
            .map_err(FleetError::CorruptState)?
        {
            charge_log.push(QuotaChargeRecord::from_json(item)?);
        }
        Ok(Self {
            config,
            owners,
            workers,
            global_outstanding_bytes: val
                .req_u64("global_outstanding_bytes")
                .map_err(FleetError::CorruptState)?,
            global_credits_charged: val
                .req_u64("global_credits_charged")
                .map_err(FleetError::CorruptState)?,
            global_credits_reserved: val
                .req_u64("global_credits_reserved")
                .map_err(FleetError::CorruptState)?,
            charge_log,
        })
    }
}

pub(crate) fn bytes_to_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

pub(crate) fn hex_to_bytes(hex: &str) -> Result<Vec<u8>, String> {
    if !hex.len().is_multiple_of(2) {
        return Err(format!("odd hex string length {}", hex.len()));
    }
    let mut out = Vec::with_capacity(hex.len() / 2);
    let raw = hex.as_bytes();
    for &[hi_b, lo_b] in raw.as_chunks::<2>().0 {
        let hi = decode_hex_nibble(hi_b)?;
        let lo = decode_hex_nibble(lo_b)?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn decode_hex_nibble(b: u8) -> Result<u8, String> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        other => Err(format!("invalid hex byte 0x{other:02x}")),
    }
}
