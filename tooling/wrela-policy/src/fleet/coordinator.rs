//! Private fleet coordinator (strictly scheduling + deduplication ONLY) and real
//! loopback TCP RPC server (`AU-M4`, Design Contract G).
//!
//! Security & distributed-systems invariants:
//! - Coordinator holds ZERO `.cas/` write handle, ZERO activation authority, ZERO
//!   installation authority, and ZERO grant-widening capability.
//! - Reserves every lease's `CreditReservation` against [`FleetGlobalAllowance`] BEFORE
//!   persisting and dispatching the lease.
//! - NEVER reissues unsettled credit on timeout or coordinator crash-restart: expired or
//!   unsettled leases are conservatively charged 100% of their reservation before any retry.
//! - Fences stale/expired returns via `fencing_epoch` and `expires_at_unix`.
//! - Deduplicates results by [`ProposalContentDigest`] without emitting duplicate
//!   discoveries or granting activation/publication rights.
//! - Enforces [`AntiDosGate`] and out-of-CAS [`QuarantineStore`] on the real loopback TCP
//!   wire boundary (`WFL1` framed protocol) BEFORE allocating oversized request bodies.

use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use wrela_admit::cas::{
    atomic_write, canonicalize_with_existing_ancestor, reject_path_overlapping_cas, sync_dir,
};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::sha256::{BehaviorId, Digest, Hasher};

use crate::fleet::anti_dos::{
    AntiDosConfig, AntiDosGate, AntiDosMetricsSnapshot, PreWorkProposalEnvelope, QuarantineConfig,
    QuarantineStore, precheck_raw_json_bounds,
};
use crate::fleet::lease::{
    CreditReservation, LeaseLifecycle, LeaseRecord, LeaseScope, MAX_LEASE_TTL_SECS, NewLeaseParams,
    RangePartitionKey, RangePartitioner, SearchRangeLease,
};
use crate::fleet::{
    FleetError, FleetRejectionBoundary, check_allowed_keys, opt_digest, req_digest,
    validate_fleet_id,
};
use crate::search::{OfflineProposal, ProposalContentDigest};

pub const COORDINATOR_STATE_SCHEMA_KIND: &str = "wrela.fleet.coordinator_state";
pub const COORDINATOR_STATE_SCHEMA_VERSION: u64 = 1;
pub const FLEET_WIRE_MAGIC: [u8; 4] = *b"WFL1";
pub const MAX_WIRE_HEADER_BYTES: usize = 1024;
pub const MAX_CONCURRENT_TCP_CONNECTIONS: usize = 32;
pub const WORKER_CREDENTIAL_DOMAIN: &str = "wrela.fleet.worker_credential.v1";

const FORBIDDEN_COORDINATOR_OPS: &[&str] = &[
    "activate",
    "install",
    "write_cas",
    "widen_grant",
    "export_profile",
    "mutate_heads",
];

pub(crate) fn now_unix_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_secs())
}

/// Computes the domain-separated credential digest for `(owner_id, worker_id, secret)`.
/// Coordinator stores ONLY this digest — never shared host credentials across installations.
pub fn derive_worker_credential_digest(owner_id: &str, worker_id: &str, secret: &str) -> Digest {
    let mut h = Hasher::new();
    h.update_domain(WORKER_CREDENTIAL_DOMAIN);
    h.update_len_prefixed(owner_id.as_bytes());
    h.update_len_prefixed(worker_id.as_bytes());
    h.update_len_prefixed(secret.as_bytes());
    h.finalize()
}

/// Registered worker identity scoped to a single `owner_id`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegisteredWorkerCredential {
    pub owner_id: String,
    pub worker_id: String,
    pub credential_digest: Digest,
}

impl RegisteredWorkerCredential {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("owner_id", JsonValue::from(self.owner_id.as_str())),
            ("worker_id", JsonValue::from(self.worker_id.as_str())),
            (
                "credential_digest",
                JsonValue::Str(self.credential_digest.to_hex()),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, FleetError> {
        let owner_id = val
            .req_str("owner_id")
            .map_err(FleetError::CorruptState)?
            .to_string();
        let worker_id = val
            .req_str("worker_id")
            .map_err(FleetError::CorruptState)?
            .to_string();
        validate_fleet_id(&owner_id, "owner_id").map_err(FleetError::CorruptState)?;
        validate_fleet_id(&worker_id, "worker_id").map_err(FleetError::CorruptState)?;
        Ok(Self {
            owner_id,
            worker_id,
            credential_digest: req_digest(val, "credential_digest")
                .map_err(FleetError::CorruptState)?,
        })
    }
}

/// Conservative global allowance ledger.
///
/// Conservation invariant enforced at every state transition and on reload:
/// `charged + reserved <= total`, and `charged` NEVER decreases (not even on crash restart
/// or lease timeout!).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FleetGlobalAllowance {
    pub total_compute_units: u64,
    pub charged_compute_units: u64,
    pub reserved_compute_units: u64,
    pub total_verification_credits: u64,
    pub charged_verification_credits: u64,
    pub reserved_verification_credits: u64,
}

impl FleetGlobalAllowance {
    pub fn new(
        total_compute_units: u64,
        total_verification_credits: u64,
    ) -> Result<Self, FleetError> {
        if total_compute_units == 0 || total_verification_credits == 0 {
            return Err(FleetError::LeaseFormat(
                "global allowance compute_units and verification_credits must be >= 1".into(),
            ));
        }
        Ok(Self {
            total_compute_units,
            charged_compute_units: 0,
            reserved_compute_units: 0,
            total_verification_credits,
            charged_verification_credits: 0,
            reserved_verification_credits: 0,
        })
    }

    pub fn validate(&self) -> Result<(), FleetError> {
        let compute_used = self
            .charged_compute_units
            .checked_add(self.reserved_compute_units)
            .ok_or_else(|| FleetError::CorruptState("compute allowance overflow".into()))?;
        if compute_used > self.total_compute_units {
            return Err(FleetError::CorruptState(format!(
                "compute allowance conservation violated: charged({}) + reserved({}) > total({})",
                self.charged_compute_units, self.reserved_compute_units, self.total_compute_units
            )));
        }
        let verif_used = self
            .charged_verification_credits
            .checked_add(self.reserved_verification_credits)
            .ok_or_else(|| FleetError::CorruptState("verification credit overflow".into()))?;
        if verif_used > self.total_verification_credits {
            return Err(FleetError::CorruptState(format!(
                "verification credit conservation violated: charged({}) + reserved({}) > total({})",
                self.charged_verification_credits,
                self.reserved_verification_credits,
                self.total_verification_credits
            )));
        }
        Ok(())
    }

    pub const fn available_compute_units(&self) -> u64 {
        self.total_compute_units.saturating_sub(
            self.charged_compute_units
                .saturating_add(self.reserved_compute_units),
        )
    }

    pub const fn available_verification_credits(&self) -> u64 {
        self.total_verification_credits.saturating_sub(
            self.charged_verification_credits
                .saturating_add(self.reserved_verification_credits),
        )
    }

    /// Reserves a lease's credit against the global allowance STRICTLY BEFORE dispatch.
    pub fn reserve_before_dispatch(&mut self, res: &CreditReservation) -> Result<(), FleetError> {
        let avail_c = self.available_compute_units();
        if avail_c < res.compute_units {
            return Err(FleetError::CreditAllowanceExhausted {
                subject: "global_compute_allowance".into(),
                needed_units: res.compute_units,
                available_units: avail_c,
                detail: "global compute allowance insufficient to reserve lease before dispatch"
                    .into(),
            });
        }
        let avail_v = self.available_verification_credits();
        if avail_v < res.verification_credits {
            return Err(FleetError::CreditAllowanceExhausted {
                subject: "global_verification_allowance".into(),
                needed_units: res.verification_credits,
                available_units: avail_v,
                detail:
                    "global verification allowance insufficient to reserve lease before dispatch"
                        .into(),
            });
        }
        self.reserved_compute_units += res.compute_units;
        self.reserved_verification_credits += res.verification_credits;
        Ok(())
    }

    /// Reconciles actual usage for a lease returned cleanly BEFORE expiry.
    /// Returns `(charged_compute, refunded_compute, charged_verif, refunded_verif)`.
    pub fn reconcile_settled(
        &mut self,
        res: &CreditReservation,
        actual_compute_units: u64,
        actual_verification_credits: u64,
    ) -> (u64, u64, u64, u64) {
        let charged_c = actual_compute_units.min(res.compute_units);
        let refunded_c = res.compute_units.saturating_sub(charged_c);
        self.reserved_compute_units = self
            .reserved_compute_units
            .saturating_sub(res.compute_units);
        self.charged_compute_units = self.charged_compute_units.saturating_add(charged_c);

        let charged_v = actual_verification_credits.min(res.verification_credits);
        let refunded_v = res.verification_credits.saturating_sub(charged_v);
        self.reserved_verification_credits = self
            .reserved_verification_credits
            .saturating_sub(res.verification_credits);
        self.charged_verification_credits =
            self.charged_verification_credits.saturating_add(charged_v);

        (charged_c, refunded_c, charged_v, refunded_v)
    }

    /// Conservatively charges 100% of an unsettled/timed-out reservation.
    /// NEVER refunds or reissues unsettled credit on timeout!
    pub fn conservatively_charge_unsettled(&mut self, res: &CreditReservation) {
        self.reserved_compute_units = self
            .reserved_compute_units
            .saturating_sub(res.compute_units);
        self.charged_compute_units = self.charged_compute_units.saturating_add(res.compute_units);
        self.reserved_verification_credits = self
            .reserved_verification_credits
            .saturating_sub(res.verification_credits);
        self.charged_verification_credits = self
            .charged_verification_credits
            .saturating_add(res.verification_credits);
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "total_compute_units",
                JsonValue::Uint(self.total_compute_units),
            ),
            (
                "charged_compute_units",
                JsonValue::Uint(self.charged_compute_units),
            ),
            (
                "reserved_compute_units",
                JsonValue::Uint(self.reserved_compute_units),
            ),
            (
                "total_verification_credits",
                JsonValue::Uint(self.total_verification_credits),
            ),
            (
                "charged_verification_credits",
                JsonValue::Uint(self.charged_verification_credits),
            ),
            (
                "reserved_verification_credits",
                JsonValue::Uint(self.reserved_verification_credits),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, FleetError> {
        let a = Self {
            total_compute_units: val
                .req_u64("total_compute_units")
                .map_err(FleetError::CorruptState)?,
            charged_compute_units: val
                .req_u64("charged_compute_units")
                .map_err(FleetError::CorruptState)?,
            reserved_compute_units: val
                .req_u64("reserved_compute_units")
                .map_err(FleetError::CorruptState)?,
            total_verification_credits: val
                .req_u64("total_verification_credits")
                .map_err(FleetError::CorruptState)?,
            charged_verification_credits: val
                .req_u64("charged_verification_credits")
                .map_err(FleetError::CorruptState)?,
            reserved_verification_credits: val
                .req_u64("reserved_verification_credits")
                .map_err(FleetError::CorruptState)?,
        };
        a.validate()?;
        Ok(a)
    }
}

/// Top-level private fleet coordinator configuration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FleetCoordinatorConfig {
    pub coordinator_id: String,
    pub max_active_leases: usize,
    pub default_lease_ttl_secs: u64,
    pub initial_global_allowance: FleetGlobalAllowance,
    pub anti_dos: AntiDosConfig,
    pub quarantine: QuarantineConfig,
}

impl FleetCoordinatorConfig {
    pub fn validate(&self) -> Result<(), FleetError> {
        validate_fleet_id(&self.coordinator_id, "coordinator_id")
            .map_err(FleetError::LeaseFormat)?;
        if self.max_active_leases == 0 {
            return Err(FleetError::LeaseFormat(
                "max_active_leases must be >= 1".into(),
            ));
        }
        if self.default_lease_ttl_secs == 0 || self.default_lease_ttl_secs > MAX_LEASE_TTL_SECS {
            return Err(FleetError::LeaseFormat(format!(
                "default_lease_ttl_secs {} outside 1..={MAX_LEASE_TTL_SECS}",
                self.default_lease_ttl_secs
            )));
        }
        self.initial_global_allowance.validate()?;
        self.anti_dos.validate()?;
        Ok(())
    }
}

/// Content-addressed deduplication entry stored by the coordinator.
/// Carries ONLY reproducible proposal metadata (ZERO production profiles, ZERO activation rights).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FleetDedupEntry {
    pub content_digest: ProposalContentDigest,
    pub first_lease_id: String,
    pub first_worker_id: String,
    pub first_owner_id: String,
    pub recorded_at_unix: u64,
    pub duplicate_count: u64,
    pub scope: LeaseScope,
    /// Attribution-stripped reproducible proposal metadata.
    pub pure_proposal: OfflineProposal,
    pub quarantined_path: String,
}

impl FleetDedupEntry {
    pub fn to_json(&self) -> Result<JsonValue, FleetError> {
        let prop_json = self
            .pure_proposal
            .strip_non_authoritative_metadata()
            .to_json()
            .map_err(|e| FleetError::CorruptState(e.to_string()))?;
        Ok(JsonValue::object(vec![
            (
                "content_digest",
                JsonValue::Str(self.content_digest.to_hex()),
            ),
            (
                "first_lease_id",
                JsonValue::from(self.first_lease_id.as_str()),
            ),
            (
                "first_worker_id",
                JsonValue::from(self.first_worker_id.as_str()),
            ),
            (
                "first_owner_id",
                JsonValue::from(self.first_owner_id.as_str()),
            ),
            ("recorded_at_unix", JsonValue::Uint(self.recorded_at_unix)),
            ("duplicate_count", JsonValue::Uint(self.duplicate_count)),
            ("scope", self.scope.to_json()),
            ("pure_proposal", prop_json),
            (
                "quarantined_path",
                JsonValue::from(self.quarantined_path.as_str()),
            ),
        ]))
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, FleetError> {
        let content_digest = ProposalContentDigest::new(
            req_digest(val, "content_digest").map_err(FleetError::CorruptState)?,
        );
        let pure_proposal = OfflineProposal::from_json(
            val.req_object("pure_proposal")
                .map_err(FleetError::CorruptState)?,
        )
        .map_err(|e| FleetError::CorruptState(e.to_string()))?;
        let computed = pure_proposal
            .content_digest()
            .map_err(|e| FleetError::CorruptState(e.to_string()))?;
        if computed != content_digest {
            return Err(FleetError::CorruptState(format!(
                "dedup entry content_digest mismatch: expected {content_digest}, found {computed}"
            )));
        }
        Ok(Self {
            content_digest,
            first_lease_id: val
                .req_str("first_lease_id")
                .map_err(FleetError::CorruptState)?
                .to_string(),
            first_worker_id: val
                .req_str("first_worker_id")
                .map_err(FleetError::CorruptState)?
                .to_string(),
            first_owner_id: val
                .req_str("first_owner_id")
                .map_err(FleetError::CorruptState)?
                .to_string(),
            recorded_at_unix: val
                .req_u64("recorded_at_unix")
                .map_err(FleetError::CorruptState)?,
            duplicate_count: val
                .req_u64("duplicate_count")
                .map_err(FleetError::CorruptState)?,
            scope: LeaseScope::from_json(
                val.req_object("scope").map_err(FleetError::CorruptState)?,
            )?,
            pure_proposal: pure_proposal.strip_non_authoritative_metadata(),
            quarantined_path: val
                .req_str("quarantined_path")
                .map_err(FleetError::CorruptState)?
                .to_string(),
        })
    }
}

/// Request from an authenticated worker to lease a disjoint search range.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeaseIssueRequest {
    pub owner_id: String,
    pub worker_id: String,
    pub credential_digest: Digest,
    pub scope: LeaseScope,
    pub range_width: u64,
    /// Optional explicit `[start, end)` range (e.g. retrying a settled/conservatively-charged
    /// range or deterministic test). ALWAYS checked disjoint against all active leases.
    pub explicit_range: Option<(u64, u64)>,
    /// Optional lease_id of a previously timed-out (conservatively charged) lease being retried.
    pub retry_of_lease_id: Option<String>,
    pub seed: u64,
    pub quota_reservation: CreditReservation,
    pub requested_ttl_secs: Option<u64>,
}

impl LeaseIssueRequest {
    pub fn to_json(&self) -> JsonValue {
        let explicit_range = match self.explicit_range {
            Some((s, e)) => JsonValue::object(vec![
                ("start", JsonValue::Uint(s)),
                ("end", JsonValue::Uint(e)),
            ]),
            None => JsonValue::Null,
        };
        JsonValue::object(vec![
            ("owner_id", JsonValue::from(self.owner_id.as_str())),
            ("worker_id", JsonValue::from(self.worker_id.as_str())),
            (
                "credential_digest",
                JsonValue::Str(self.credential_digest.to_hex()),
            ),
            ("scope", self.scope.to_json()),
            ("range_width", JsonValue::Uint(self.range_width)),
            ("explicit_range", explicit_range),
            (
                "retry_of_lease_id",
                self.retry_of_lease_id
                    .as_deref()
                    .map_or(JsonValue::Null, JsonValue::from),
            ),
            ("seed", JsonValue::Uint(self.seed)),
            ("quota_reservation", self.quota_reservation.to_json()),
            (
                "requested_ttl_secs",
                self.requested_ttl_secs
                    .map_or(JsonValue::Null, JsonValue::Uint),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, FleetError> {
        check_allowed_keys(
            val,
            &[
                "owner_id",
                "worker_id",
                "credential_digest",
                "scope",
                "range_width",
                "explicit_range",
                "retry_of_lease_id",
                "seed",
                "quota_reservation",
                "requested_ttl_secs",
            ],
            "lease issue request",
        )
        .map_err(FleetError::LeaseFormat)?;

        let explicit_range = match val.get("explicit_range") {
            None | Some(JsonValue::Null) => None,
            Some(obj) => Some((
                obj.req_u64("start").map_err(FleetError::LeaseFormat)?,
                obj.req_u64("end").map_err(FleetError::LeaseFormat)?,
            )),
        };
        let retry_of_lease_id = match val.get("retry_of_lease_id") {
            None | Some(JsonValue::Null) => None,
            Some(JsonValue::Str(s)) => Some(s.clone()),
            Some(_) => {
                return Err(FleetError::LeaseFormat(
                    "retry_of_lease_id must be string or null".into(),
                ));
            }
        };
        let requested_ttl_secs =
            match val.get("requested_ttl_secs") {
                None | Some(JsonValue::Null) => None,
                Some(v) => Some(v.as_u64().ok_or_else(|| {
                    FleetError::LeaseFormat("requested_ttl_secs must be u64".into())
                })?),
            };
        Ok(Self {
            owner_id: val
                .req_str("owner_id")
                .map_err(FleetError::LeaseFormat)?
                .to_string(),
            worker_id: val
                .req_str("worker_id")
                .map_err(FleetError::LeaseFormat)?
                .to_string(),
            credential_digest: req_digest(val, "credential_digest")
                .map_err(FleetError::LeaseFormat)?,
            scope: LeaseScope::from_json(
                val.req_object("scope").map_err(FleetError::LeaseFormat)?,
            )?,
            range_width: val
                .req_u64("range_width")
                .map_err(FleetError::LeaseFormat)?,
            explicit_range,
            retry_of_lease_id,
            seed: val.req_u64("seed").map_err(FleetError::LeaseFormat)?,
            quota_reservation: CreditReservation::from_json(
                val.req_object("quota_reservation")
                    .map_err(FleetError::LeaseFormat)?,
            )?,
            requested_ttl_secs,
        })
    }
}

/// Result submission from a worker holding an active fenced lease.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FleetProposalSubmission {
    pub lease_id: String,
    pub fencing_epoch: u64,
    pub owner_id: String,
    pub worker_id: String,
    pub credential_digest: Digest,
    pub actual_compute_units: u64,
    pub actual_verification_credits: u64,
    pub envelope: Option<PreWorkProposalEnvelope>,
}

impl FleetProposalSubmission {
    pub fn to_json(&self) -> Result<JsonValue, FleetError> {
        let env_json = match self.envelope {
            Some(ref e) => e.to_json()?,
            None => JsonValue::Null,
        };
        Ok(JsonValue::object(vec![
            ("lease_id", JsonValue::from(self.lease_id.as_str())),
            ("fencing_epoch", JsonValue::Uint(self.fencing_epoch)),
            ("owner_id", JsonValue::from(self.owner_id.as_str())),
            ("worker_id", JsonValue::from(self.worker_id.as_str())),
            (
                "credential_digest",
                JsonValue::Str(self.credential_digest.to_hex()),
            ),
            (
                "actual_compute_units",
                JsonValue::Uint(self.actual_compute_units),
            ),
            (
                "actual_verification_credits",
                JsonValue::Uint(self.actual_verification_credits),
            ),
            ("envelope", env_json),
        ]))
    }

    pub fn from_json(val: &JsonValue, max_decoded_payload_bytes: u64) -> Result<Self, FleetError> {
        if let Some(entries) = val.as_object() {
            for (k, _) in entries {
                if matches!(
                    k.as_str(),
                    "activate" | "install" | "write_cas" | "widen_grant"
                ) {
                    return Err(FleetError::CoordinatorAuthorityViolation(format!(
                        "forbidden coordinator authority field '{k}' in result submission"
                    )));
                }
                if k.contains("production_profile")
                    || k.contains("raw_profile")
                    || k.contains("secret")
                {
                    return Err(FleetError::ProfilePrivacyViolation(format!(
                        "forbidden private/profile field '{k}' in result submission"
                    )));
                }
            }
        }
        check_allowed_keys(
            val,
            &[
                "lease_id",
                "fencing_epoch",
                "owner_id",
                "worker_id",
                "credential_digest",
                "actual_compute_units",
                "actual_verification_credits",
                "envelope",
            ],
            "fleet proposal submission",
        )
        .map_err(FleetError::LeaseFormat)?;

        let envelope = match val.get("envelope") {
            None | Some(JsonValue::Null) => None,
            Some(v) => Some(PreWorkProposalEnvelope::from_json(
                v,
                max_decoded_payload_bytes,
            )?),
        };
        Ok(Self {
            lease_id: val
                .req_str("lease_id")
                .map_err(FleetError::LeaseFormat)?
                .to_string(),
            fencing_epoch: val
                .req_u64("fencing_epoch")
                .map_err(FleetError::LeaseFormat)?,
            owner_id: val
                .req_str("owner_id")
                .map_err(FleetError::LeaseFormat)?
                .to_string(),
            worker_id: val
                .req_str("worker_id")
                .map_err(FleetError::LeaseFormat)?
                .to_string(),
            credential_digest: req_digest(val, "credential_digest")
                .map_err(FleetError::LeaseFormat)?,
            actual_compute_units: val
                .req_u64("actual_compute_units")
                .map_err(FleetError::LeaseFormat)?,
            actual_verification_credits: val
                .req_u64("actual_verification_credits")
                .map_err(FleetError::LeaseFormat)?,
            envelope,
        })
    }
}

/// Verdict returned by coordinator after fencing, anti-DoS, quarantine, deduplication,
/// and lease credit reconciliation. ALWAYS asserts zero activation/installation/CAS writes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FleetResultVerdict {
    pub lease_id: String,
    pub fencing_epoch: u64,
    pub content_digest: Option<ProposalContentDigest>,
    pub deduplicated: bool,
    pub newly_recorded: bool,
    pub charged_compute_units: u64,
    pub refunded_compute_units: u64,
    pub charged_verification_credits: u64,
    pub refunded_verification_credits: u64,
    pub activated: bool,
    pub installed: bool,
    pub cas_written: bool,
}

impl FleetResultVerdict {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("lease_id", JsonValue::from(self.lease_id.as_str())),
            ("fencing_epoch", JsonValue::Uint(self.fencing_epoch)),
            (
                "content_digest",
                self.content_digest
                    .map_or(JsonValue::Null, |d| JsonValue::Str(d.to_hex())),
            ),
            ("deduplicated", JsonValue::Bool(self.deduplicated)),
            ("newly_recorded", JsonValue::Bool(self.newly_recorded)),
            (
                "charged_compute_units",
                JsonValue::Uint(self.charged_compute_units),
            ),
            (
                "refunded_compute_units",
                JsonValue::Uint(self.refunded_compute_units),
            ),
            (
                "charged_verification_credits",
                JsonValue::Uint(self.charged_verification_credits),
            ),
            (
                "refunded_verification_credits",
                JsonValue::Uint(self.refunded_verification_credits),
            ),
            ("activated", JsonValue::Bool(self.activated)),
            ("installed", JsonValue::Bool(self.installed)),
            ("cas_written", JsonValue::Bool(self.cas_written)),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, FleetError> {
        Ok(Self {
            lease_id: val
                .req_str("lease_id")
                .map_err(FleetError::TransportFraming)?
                .to_string(),
            fencing_epoch: val
                .req_u64("fencing_epoch")
                .map_err(FleetError::TransportFraming)?,
            content_digest: opt_digest(val, "content_digest")
                .map_err(FleetError::TransportFraming)?
                .map(ProposalContentDigest::new),
            deduplicated: val
                .req_bool("deduplicated")
                .map_err(FleetError::TransportFraming)?,
            newly_recorded: val
                .req_bool("newly_recorded")
                .map_err(FleetError::TransportFraming)?,
            charged_compute_units: val
                .req_u64("charged_compute_units")
                .map_err(FleetError::TransportFraming)?,
            refunded_compute_units: val
                .req_u64("refunded_compute_units")
                .map_err(FleetError::TransportFraming)?,
            charged_verification_credits: val
                .req_u64("charged_verification_credits")
                .map_err(FleetError::TransportFraming)?,
            refunded_verification_credits: val
                .req_u64("refunded_verification_credits")
                .map_err(FleetError::TransportFraming)?,
            activated: val
                .req_bool("activated")
                .map_err(FleetError::TransportFraming)?,
            installed: val
                .req_bool("installed")
                .map_err(FleetError::TransportFraming)?,
            cas_written: val
                .req_bool("cas_written")
                .map_err(FleetError::TransportFraming)?,
        })
    }
}

/// Summary returned by an expiry reconciliation sweep.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ReconcileSummary {
    pub expired_lease_ids: Vec<String>,
    pub conservatively_charged_compute_units: u64,
    pub conservatively_charged_verification_credits: u64,
}

impl ReconcileSummary {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "expired_lease_ids",
                JsonValue::Array(
                    self.expired_lease_ids
                        .iter()
                        .map(|s| JsonValue::Str(s.clone()))
                        .collect(),
                ),
            ),
            (
                "conservatively_charged_compute_units",
                JsonValue::Uint(self.conservatively_charged_compute_units),
            ),
            (
                "conservatively_charged_verification_credits",
                JsonValue::Uint(self.conservatively_charged_verification_credits),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, FleetError> {
        let mut expired_lease_ids = Vec::new();
        for item in val
            .req_array("expired_lease_ids")
            .map_err(FleetError::TransportFraming)?
        {
            expired_lease_ids.push(
                item.as_str()
                    .ok_or_else(|| {
                        FleetError::TransportFraming("expired_lease_ids must be strings".into())
                    })?
                    .to_string(),
            );
        }
        Ok(Self {
            expired_lease_ids,
            conservatively_charged_compute_units: val
                .req_u64("conservatively_charged_compute_units")
                .map_err(FleetError::TransportFraming)?,
            conservatively_charged_verification_credits: val
                .req_u64("conservatively_charged_verification_credits")
                .map_err(FleetError::TransportFraming)?,
        })
    }
}

/// Structured wire error response carrying exact first-rejection boundary & diagnostic.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FleetRpcErrorResponse {
    pub boundary: FleetRejectionBoundary,
    pub message: String,
}

impl FleetRpcErrorResponse {
    pub fn from_error(err: &FleetError) -> Self {
        Self {
            boundary: err.boundary(),
            message: err.to_string(),
        }
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("ok", JsonValue::Bool(false)),
            ("boundary", JsonValue::from(self.boundary.as_str())),
            ("message", JsonValue::from(self.message.as_str())),
        ])
    }
}

/// Summary metrics for observability & testing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FleetCoordinatorMetrics {
    pub coordinator_id: String,
    pub next_lease_seq: u64,
    pub next_fencing_epoch: u64,
    pub active_leases: usize,
    pub reconciled_leases: usize,
    pub expired_conservatively_charged_leases: usize,
    pub unique_discoveries: usize,
    pub total_duplicate_results: u64,
    pub allowance: FleetGlobalAllowance,
    pub anti_dos: AntiDosMetricsSnapshot,
}

/// Lightweight RPC status snapshot returned over TCP `status`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FleetStatusSnapshot {
    pub coordinator_id: String,
    pub next_fencing_epoch: u64,
    pub active_leases: usize,
    pub reconciled_leases: usize,
    pub expired_conservatively_charged_leases: usize,
    pub unique_discoveries: usize,
    pub total_duplicate_results: u64,
    pub allowance: FleetGlobalAllowance,
    pub total_charge_records: usize,
}

impl FleetStatusSnapshot {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "coordinator_id",
                JsonValue::from(self.coordinator_id.as_str()),
            ),
            (
                "next_fencing_epoch",
                JsonValue::Uint(self.next_fencing_epoch),
            ),
            ("active_leases", JsonValue::from(self.active_leases)),
            ("reconciled_leases", JsonValue::from(self.reconciled_leases)),
            (
                "expired_conservatively_charged_leases",
                JsonValue::from(self.expired_conservatively_charged_leases),
            ),
            (
                "unique_discoveries",
                JsonValue::from(self.unique_discoveries),
            ),
            (
                "total_duplicate_results",
                JsonValue::Uint(self.total_duplicate_results),
            ),
            ("allowance", self.allowance.to_json()),
            (
                "total_charge_records",
                JsonValue::from(self.total_charge_records),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, FleetError> {
        Ok(Self {
            coordinator_id: val
                .req_str("coordinator_id")
                .map_err(FleetError::TransportFraming)?
                .to_string(),
            next_fencing_epoch: val
                .req_u64("next_fencing_epoch")
                .map_err(FleetError::TransportFraming)?,
            active_leases: usize::try_from(
                val.req_u64("active_leases")
                    .map_err(FleetError::TransportFraming)?,
            )
            .map_err(|_| FleetError::TransportFraming("active_leases exceeds usize".into()))?,
            reconciled_leases: usize::try_from(
                val.req_u64("reconciled_leases")
                    .map_err(FleetError::TransportFraming)?,
            )
            .map_err(|_| FleetError::TransportFraming("reconciled_leases exceeds usize".into()))?,
            expired_conservatively_charged_leases: usize::try_from(
                val.req_u64("expired_conservatively_charged_leases")
                    .map_err(FleetError::TransportFraming)?,
            )
            .map_err(|_| {
                FleetError::TransportFraming(
                    "expired_conservatively_charged_leases exceeds usize".into(),
                )
            })?,
            unique_discoveries: usize::try_from(
                val.req_u64("unique_discoveries")
                    .map_err(FleetError::TransportFraming)?,
            )
            .map_err(|_| FleetError::TransportFraming("unique_discoveries exceeds usize".into()))?,
            total_duplicate_results: val
                .req_u64("total_duplicate_results")
                .map_err(FleetError::TransportFraming)?,
            allowance: FleetGlobalAllowance::from_json(
                val.req_object("allowance")
                    .map_err(FleetError::TransportFraming)?,
            )?,
            total_charge_records: usize::try_from(
                val.req_u64("total_charge_records")
                    .map_err(FleetError::TransportFraming)?,
            )
            .map_err(|_| {
                FleetError::TransportFraming("total_charge_records exceeds usize".into())
            })?,
        })
    }
}

/// Complete crash-safe persisted coordinator state stored strictly outside `.cas/`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PersistedFleetCoordinatorState {
    pub schema_version: u64,
    pub coordinator_id: String,
    pub next_lease_seq: u64,
    pub next_fencing_epoch: u64,
    pub allowance: FleetGlobalAllowance,
    pub partitioner: RangePartitioner,
    pub registered_workers: BTreeMap<String, RegisteredWorkerCredential>,
    pub leases: BTreeMap<String, LeaseRecord>,
    pub dedup_index: BTreeMap<ProposalContentDigest, FleetDedupEntry>,
    pub anti_dos: AntiDosGate,
}

impl PersistedFleetCoordinatorState {
    pub fn to_json(&self) -> Result<JsonValue, FleetError> {
        let workers = self
            .registered_workers
            .iter()
            .map(|(k, v)| (k.clone(), v.to_json()))
            .collect();
        let leases = self
            .leases
            .iter()
            .map(|(k, v)| (k.clone(), v.to_json()))
            .collect();
        let mut dedup = Vec::with_capacity(self.dedup_index.len());
        for (k, v) in &self.dedup_index {
            dedup.push((k.to_hex(), v.to_json()?));
        }
        Ok(JsonValue::object(vec![
            (
                "schema_kind",
                JsonValue::from(COORDINATOR_STATE_SCHEMA_KIND),
            ),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            (
                "coordinator_id",
                JsonValue::from(self.coordinator_id.as_str()),
            ),
            ("next_lease_seq", JsonValue::Uint(self.next_lease_seq)),
            (
                "next_fencing_epoch",
                JsonValue::Uint(self.next_fencing_epoch),
            ),
            ("allowance", self.allowance.to_json()),
            ("partition_cursors", self.partitioner.to_json()),
            ("registered_workers", JsonValue::Object(workers)),
            ("leases", JsonValue::Object(leases)),
            ("dedup_index", JsonValue::Object(dedup)),
            ("anti_dos", self.anti_dos.to_json()),
        ]))
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, FleetError> {
        let kind = val
            .req_str("schema_kind")
            .map_err(FleetError::CorruptState)?;
        if kind != COORDINATOR_STATE_SCHEMA_KIND {
            return Err(FleetError::CorruptState(format!(
                "unexpected coordinator state schema_kind '{kind}'"
            )));
        }
        let schema_version = val
            .req_u64("schema_version")
            .map_err(FleetError::CorruptState)?;
        if schema_version != COORDINATOR_STATE_SCHEMA_VERSION {
            return Err(FleetError::CorruptState(format!(
                "unsupported coordinator state schema_version {schema_version}"
            )));
        }
        let coordinator_id = val
            .req_str("coordinator_id")
            .map_err(FleetError::CorruptState)?
            .to_string();
        validate_fleet_id(&coordinator_id, "coordinator_id").map_err(FleetError::CorruptState)?;
        let next_lease_seq = val
            .req_u64("next_lease_seq")
            .map_err(FleetError::CorruptState)?;
        let next_fencing_epoch = val
            .req_u64("next_fencing_epoch")
            .map_err(FleetError::CorruptState)?;
        let allowance = FleetGlobalAllowance::from_json(
            val.req_object("allowance")
                .map_err(FleetError::CorruptState)?,
        )?;
        let partitioner = RangePartitioner::from_json(
            val.req_object("partition_cursors")
                .map_err(FleetError::CorruptState)?,
        )?;

        let mut registered_workers = BTreeMap::new();
        for (k, v) in val
            .req_object("registered_workers")
            .map_err(FleetError::CorruptState)?
            .as_object()
            .ok_or_else(|| FleetError::CorruptState("registered_workers must be object".into()))?
        {
            let cred = RegisteredWorkerCredential::from_json(v)?;
            if cred.worker_id != *k {
                return Err(FleetError::CorruptState(format!(
                    "worker key '{k}' != worker_id '{}'",
                    cred.worker_id
                )));
            }
            registered_workers.insert(k.clone(), cred);
        }

        let mut leases = BTreeMap::new();
        let mut expected_reserved_c = 0u64;
        let mut expected_reserved_v = 0u64;
        for (k, v) in val
            .req_object("leases")
            .map_err(FleetError::CorruptState)?
            .as_object()
            .ok_or_else(|| FleetError::CorruptState("leases must be object".into()))?
        {
            let rec = LeaseRecord::from_json(v)?;
            if rec.lease.lease_id != *k {
                return Err(FleetError::CorruptState(format!(
                    "lease key '{k}' != lease_id '{}'",
                    rec.lease.lease_id
                )));
            }
            if rec.lifecycle.is_active() {
                expected_reserved_c =
                    expected_reserved_c.saturating_add(rec.lease.quota_reservation.compute_units);
                expected_reserved_v = expected_reserved_v
                    .saturating_add(rec.lease.quota_reservation.verification_credits);
            }
            leases.insert(k.clone(), rec);
        }
        if expected_reserved_c != allowance.reserved_compute_units
            || expected_reserved_v != allowance.reserved_verification_credits
        {
            return Err(FleetError::CorruptState(format!(
                "persisted reserved allowance mismatch: active leases hold ({expected_reserved_c}, {expected_reserved_v}) vs ledger ({}, {})",
                allowance.reserved_compute_units, allowance.reserved_verification_credits
            )));
        }

        let mut dedup_index = BTreeMap::new();
        for (k, v) in val
            .req_object("dedup_index")
            .map_err(FleetError::CorruptState)?
            .as_object()
            .ok_or_else(|| FleetError::CorruptState("dedup_index must be object".into()))?
        {
            let digest = ProposalContentDigest::from_hex(k)
                .map_err(|e| FleetError::CorruptState(e.to_string()))?;
            let entry = FleetDedupEntry::from_json(v)?;
            if entry.content_digest != digest {
                return Err(FleetError::CorruptState(format!(
                    "dedup key {digest} != entry digest {}",
                    entry.content_digest
                )));
            }
            dedup_index.insert(digest, entry);
        }

        let anti_dos = AntiDosGate::from_json(
            val.req_object("anti_dos")
                .map_err(FleetError::CorruptState)?,
        )?;
        Ok(Self {
            schema_version,
            coordinator_id,
            next_lease_seq,
            next_fencing_epoch,
            allowance,
            partitioner,
            registered_workers,
            leases,
            dedup_index,
            anti_dos,
        })
    }
}

/// Crash-safe on-disk coordinator store strictly OUTSIDE `.cas/`.
#[derive(Debug, Clone)]
pub struct FleetCoordinatorStore {
    root: PathBuf,
    cas_guard: PathBuf,
}

impl FleetCoordinatorStore {
    pub fn open(
        store_root: impl AsRef<Path>,
        cas_guard: impl AsRef<Path>,
    ) -> Result<Self, FleetError> {
        let store_path = store_root.as_ref();
        let cas_path = cas_guard.as_ref();
        if let Ok(meta) = fs::symlink_metadata(store_path)
            && meta.file_type().is_symlink()
        {
            return Err(FleetError::QuarantineIsolation(format!(
                "refusing symlink coordinator store '{}'",
                store_path.display()
            )));
        }
        let canon_store =
            reject_path_overlapping_cas(store_path, "fleet coordinator store", cas_path, true)
                .map_err(FleetError::QuarantineIsolation)?;
        let canon_cas = canonicalize_with_existing_ancestor(cas_path)
            .map_err(FleetError::QuarantineIsolation)?;
        fs::create_dir_all(&canon_store).map_err(|e| {
            FleetError::StorageIo(format!(
                "failed creating coordinator store '{}': {e}",
                canon_store.display()
            ))
        })?;
        Ok(Self {
            root: canon_store,
            cas_guard: canon_cas,
        })
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    fn state_path(&self) -> Result<PathBuf, FleetError> {
        let p = self.root.join("fleet_coordinator_state.json");
        if let Ok(meta) = fs::symlink_metadata(&p)
            && meta.file_type().is_symlink()
        {
            return Err(FleetError::QuarantineIsolation(
                "refusing symlink coordinator state file".into(),
            ));
        }
        let canon =
            reject_path_overlapping_cas(&p, "coordinator state file", &self.cas_guard, false)
                .map_err(FleetError::QuarantineIsolation)?;
        if !canon.starts_with(&self.root) {
            return Err(FleetError::QuarantineIsolation(
                "coordinator state path escapes store root".into(),
            ));
        }
        Ok(canon)
    }

    pub fn save(&self, state: &PersistedFleetCoordinatorState) -> Result<(), FleetError> {
        let path = self.state_path()?;
        let bytes = state.to_json()?.to_pretty_string().into_bytes();
        atomic_write(&path, &bytes).map_err(|e| FleetError::StorageIo(e.to_string()))?;
        sync_dir(&self.root).map_err(|e| FleetError::StorageIo(e.to_string()))?;
        Ok(())
    }

    pub fn load(&self) -> Result<Option<PersistedFleetCoordinatorState>, FleetError> {
        let path = self.state_path()?;
        if !path.exists() {
            return Ok(None);
        }
        let raw = fs::read_to_string(&path).map_err(|e| FleetError::StorageIo(e.to_string()))?;
        let val = parse_json(&raw).map_err(|e| {
            FleetError::CorruptState(format!("malformed coordinator state JSON: {e}"))
        })?;
        PersistedFleetCoordinatorState::from_json(&val).map(Some)
    }
}

/// Private fleet coordinator strictly limited to scheduling disjoint expiring search ranges,
/// enforcing pre-work anti-DoS + credit reservations, and deduplicating discoveries by
/// [`ProposalContentDigest`].
///
/// Structural security guarantee: holds ZERO `.cas/` write handle, ZERO installation or
/// activation capability, and ZERO cross-installation profile export capability.
pub struct PrivateFleetCoordinator {
    config: FleetCoordinatorConfig,
    store: FleetCoordinatorStore,
    quarantine: QuarantineStore,
    state: PersistedFleetCoordinatorState,
}

impl PrivateFleetCoordinator {
    pub fn open(
        config: FleetCoordinatorConfig,
        store_root: impl AsRef<Path>,
        quarantine_root: impl AsRef<Path>,
        cas_guard: impl AsRef<Path>,
    ) -> Result<Self, FleetError> {
        config.validate()?;
        let store = FleetCoordinatorStore::open(&store_root, &cas_guard)?;
        let quarantine = QuarantineStore::open(&quarantine_root, &cas_guard, config.quarantine)?;

        let state = match store.load()? {
            Some(mut loaded) => {
                if loaded.coordinator_id != config.coordinator_id {
                    return Err(FleetError::CorruptState(format!(
                        "persisted coordinator_id '{}' != configured '{}'",
                        loaded.coordinator_id, config.coordinator_id
                    )));
                }
                // Advance fencing epoch monotonically on recovery so post-restart leases
                // can never collide with pre-crash epochs.
                loaded.next_fencing_epoch = loaded.next_fencing_epoch.saturating_add(1);
                loaded
            }
            None => PersistedFleetCoordinatorState {
                schema_version: COORDINATOR_STATE_SCHEMA_VERSION,
                coordinator_id: config.coordinator_id.clone(),
                next_lease_seq: 1,
                next_fencing_epoch: 1,
                allowance: config.initial_global_allowance,
                partitioner: RangePartitioner::new(),
                registered_workers: BTreeMap::new(),
                leases: BTreeMap::new(),
                dedup_index: BTreeMap::new(),
                anti_dos: AntiDosGate::new(config.anti_dos.clone())?,
            },
        };
        store.save(&state)?;
        Ok(Self {
            config,
            store,
            quarantine,
            state,
        })
    }

    pub const fn config(&self) -> &FleetCoordinatorConfig {
        &self.config
    }

    pub fn store_root(&self) -> &Path {
        self.store.root()
    }

    pub fn quarantine_store(&self) -> &QuarantineStore {
        &self.quarantine
    }

    pub fn state(&self) -> &PersistedFleetCoordinatorState {
        &self.state
    }

    pub fn metrics(&self) -> FleetCoordinatorMetrics {
        let mut active = 0usize;
        let mut reconciled = 0usize;
        let mut expired = 0usize;
        for rec in self.state.leases.values() {
            match rec.lifecycle {
                LeaseLifecycle::Active { .. } => active += 1,
                LeaseLifecycle::Reconciled { .. } => reconciled += 1,
                LeaseLifecycle::TimedOutConservativelyCharged { .. } => expired += 1,
            }
        }
        let total_duplicate_results: u64 = self
            .state
            .dedup_index
            .values()
            .map(|e| e.duplicate_count)
            .sum();
        FleetCoordinatorMetrics {
            coordinator_id: self.state.coordinator_id.clone(),
            next_lease_seq: self.state.next_lease_seq,
            next_fencing_epoch: self.state.next_fencing_epoch,
            active_leases: active,
            reconciled_leases: reconciled,
            expired_conservatively_charged_leases: expired,
            unique_discoveries: self.state.dedup_index.len(),
            total_duplicate_results,
            allowance: self.state.allowance,
            anti_dos: self.state.anti_dos.metrics_snapshot(),
        }
    }

    pub fn status_snapshot(&self) -> FleetStatusSnapshot {
        let m = self.metrics();
        FleetStatusSnapshot {
            coordinator_id: m.coordinator_id,
            next_fencing_epoch: m.next_fencing_epoch,
            active_leases: m.active_leases,
            reconciled_leases: m.reconciled_leases,
            expired_conservatively_charged_leases: m.expired_conservatively_charged_leases,
            unique_discoveries: m.unique_discoveries,
            total_duplicate_results: m.total_duplicate_results,
            allowance: m.allowance,
            total_charge_records: m.anti_dos.total_charge_records,
        }
    }

    /// Registers a worker with a per-owner, per-worker scoped credential digest.
    /// Rejects sharing credentials across distinct `owner_id`s fail-closed!
    pub fn register_worker(
        &mut self,
        owner_id: &str,
        worker_id: &str,
        worker_secret: &str,
    ) -> Result<RegisteredWorkerCredential, FleetError> {
        validate_fleet_id(owner_id, "owner_id").map_err(FleetError::AuthenticationFailed)?;
        validate_fleet_id(worker_id, "worker_id").map_err(FleetError::AuthenticationFailed)?;
        if worker_secret.len() < 12 {
            return Err(FleetError::AuthenticationFailed(
                "worker secret must be at least 12 bytes".into(),
            ));
        }
        let cred_digest = derive_worker_credential_digest(owner_id, worker_id, worker_secret);
        for existing in self.state.registered_workers.values() {
            if existing.credential_digest == cred_digest
                && (existing.owner_id != owner_id || existing.worker_id != worker_id)
            {
                return Err(FleetError::AuthenticationFailed(
                    "refusing shared credential across distinct owners/workers".into(),
                ));
            }
            if existing.worker_id == worker_id && existing.owner_id != owner_id {
                return Err(FleetError::AuthenticationFailed(format!(
                    "worker_id '{worker_id}' is already bound to owner '{}'",
                    existing.owner_id
                )));
            }
        }
        let cred = RegisteredWorkerCredential {
            owner_id: owner_id.to_string(),
            worker_id: worker_id.to_string(),
            credential_digest: cred_digest,
        };
        self.state
            .registered_workers
            .insert(worker_id.to_string(), cred.clone());
        self.store.save(&self.state)?;
        Ok(cred)
    }

    fn authenticate_worker(
        &self,
        owner_id: &str,
        worker_id: &str,
        credential_digest: Digest,
    ) -> Result<(), FleetError> {
        let Some(rec) = self.state.registered_workers.get(worker_id) else {
            return Err(FleetError::AuthenticationFailed(format!(
                "unknown worker_id '{worker_id}'"
            )));
        };
        if rec.owner_id != owner_id {
            return Err(FleetError::AuthenticationFailed(format!(
                "worker '{worker_id}' is scoped to owner '{}', not '{owner_id}'",
                rec.owner_id
            )));
        }
        if rec.credential_digest != credential_digest {
            return Err(FleetError::AuthenticationFailed(format!(
                "invalid credential digest for worker '{worker_id}'"
            )));
        }
        Ok(())
    }

    /// Reconciles all expired active leases at `now_unix`, conservatively charging 100% of
    /// every unsettled reservation (ZERO credit refunded/reissued!) and persisting atomically.
    pub fn reconcile_expired_at(&mut self, now_unix: u64) -> Result<ReconcileSummary, FleetError> {
        let mut summary = ReconcileSummary::default();
        let expired_ids: Vec<String> = self
            .state
            .leases
            .iter()
            .filter_map(|(id, rec)| {
                if rec.lifecycle.is_active() && rec.lease.is_expired_at(now_unix) {
                    Some(id.clone())
                } else {
                    None
                }
            })
            .collect();

        if expired_ids.is_empty() {
            return Ok(summary);
        }

        for id in expired_ids {
            if let Some(rec) = self.state.leases.get_mut(&id) {
                let res = rec.lease.quota_reservation;
                self.state.allowance.conservatively_charge_unsettled(&res);
                rec.lifecycle = LeaseLifecycle::TimedOutConservativelyCharged {
                    charged_compute_units: res.compute_units,
                    charged_verification_credits: res.verification_credits,
                    reconciled_at_unix: now_unix,
                    retry_count: rec.retry_attempt,
                    reissued_as_lease_id: None,
                };
                summary.expired_lease_ids.push(id);
                summary.conservatively_charged_compute_units = summary
                    .conservatively_charged_compute_units
                    .saturating_add(res.compute_units);
                summary.conservatively_charged_verification_credits = summary
                    .conservatively_charged_verification_credits
                    .saturating_add(res.verification_credits);
            }
        }
        self.state.allowance.validate()?;
        self.store.save(&self.state)?;
        Ok(summary)
    }

    /// Issues a strictly disjoint expiring search-range lease after reserving credit against
    /// the global allowance BEFORE dispatch and persisting atomically.
    pub fn issue_lease_at(
        &mut self,
        req: LeaseIssueRequest,
        now_unix: u64,
    ) -> Result<SearchRangeLease, FleetError> {
        self.authenticate_worker(&req.owner_id, &req.worker_id, req.credential_digest)?;
        let _ = self.reconcile_expired_at(now_unix)?;

        req.scope.validate()?;
        req.quota_reservation.validate()?;
        if req.quota_reservation.compute_units > req.scope.max_budget_units {
            return Err(FleetError::CreditAllowanceExhausted {
                subject: format!("scope:{}", req.scope.behavior_id),
                needed_units: req.quota_reservation.compute_units,
                available_units: req.scope.max_budget_units,
                detail: "requested lease compute reservation exceeds scope max_budget_units".into(),
            });
        }

        let active_count = self
            .state
            .leases
            .values()
            .filter(|r| r.lifecycle.is_active())
            .count();
        if active_count >= self.config.max_active_leases {
            return Err(FleetError::CreditAllowanceExhausted {
                subject: "max_active_leases".into(),
                needed_units: (active_count + 1) as u64,
                available_units: self.config.max_active_leases as u64,
                detail: "coordinator active lease concurrency cap reached".into(),
            });
        }

        let ttl = req
            .requested_ttl_secs
            .unwrap_or(self.config.default_lease_ttl_secs);
        if ttl == 0 || ttl > MAX_LEASE_TTL_SECS {
            return Err(FleetError::LeaseFormat(format!(
                "requested lease TTL {ttl}s outside valid range 1..={MAX_LEASE_TTL_SECS}"
            )));
        }
        let expires_at_unix = now_unix
            .checked_add(ttl)
            .ok_or_else(|| FleetError::LeaseFormat("lease expires_at_unix overflow".into()))?;

        // Validate retry semantics: retries are ONLY allowed after the prior lease has
        // already been conservatively charged (NEVER while unsettled/active!), and strictly
        // bounded by `max_retries`.
        let mut retry_attempt = 0u32;
        let mut explicit_range = req.explicit_range;
        if let Some(ref prior_id) = req.retry_of_lease_id {
            let prior = self.state.leases.get(prior_id).ok_or_else(|| {
                FleetError::LeaseFormat(format!("retry_of_lease_id '{prior_id}' not found"))
            })?;
            match &prior.lifecycle {
                LeaseLifecycle::TimedOutConservativelyCharged {
                    reissued_as_lease_id: None,
                    ..
                } => {
                    if prior.retry_attempt >= prior.lease.quota_reservation.max_retries {
                        return Err(FleetError::PreWorkComplexityLimit {
                            limit_name: "lease_max_retries".into(),
                            observed: u64::from(prior.retry_attempt.saturating_add(1)),
                            limit: u64::from(prior.lease.quota_reservation.max_retries),
                        });
                    }
                    retry_attempt = prior.retry_attempt.saturating_add(1);
                    if explicit_range.is_none() {
                        explicit_range = Some((prior.lease.range_start, prior.lease.range_end));
                    }
                }
                LeaseLifecycle::TimedOutConservativelyCharged {
                    reissued_as_lease_id: Some(existing_retry),
                    ..
                } => {
                    return Err(FleetError::LeaseOverlap {
                        requested_start: prior.lease.range_start,
                        requested_end: prior.lease.range_end,
                        existing_lease_id: existing_retry.clone(),
                        existing_start: prior.lease.range_start,
                        existing_end: prior.lease.range_end,
                    });
                }
                LeaseLifecycle::Active { .. } => {
                    return Err(FleetError::LeaseOverlap {
                        requested_start: prior.lease.range_start,
                        requested_end: prior.lease.range_end,
                        existing_lease_id: prior_id.clone(),
                        existing_start: prior.lease.range_start,
                        existing_end: prior.lease.range_end,
                    });
                }
                LeaseLifecycle::Reconciled { .. } => {
                    return Err(FleetError::FencingEpochStale {
                        lease_id: prior_id.clone(),
                        presented_epoch: prior.lease.fencing_epoch,
                        expected_epoch: self.state.next_fencing_epoch,
                        reason: "cannot retry an already reconciled lease".into(),
                    });
                }
            }
        }

        let key = RangePartitionKey {
            behavior_id: req.scope.behavior_id,
            generation_id: req.scope.generation_id,
            target_name: req.scope.target_name.clone(),
        };

        // Check disjointness BEFORE mutating allowance or cursors.
        let (range_start, range_end) = match explicit_range {
            Some((s, e)) => {
                RangePartitioner::verify_disjoint_from_active(&key, s, e, &self.state.leases)?;
                (s, e)
            }
            None => {
                if req.range_width == 0 {
                    return Err(FleetError::LeaseFormat("range_width must be >= 1".into()));
                }
                let start = self.state.partitioner.cursor_for(&key);
                let end = start
                    .checked_add(req.range_width)
                    .ok_or_else(|| FleetError::LeaseFormat("range cursor overflow".into()))?;
                RangePartitioner::verify_disjoint_from_active(
                    &key,
                    start,
                    end,
                    &self.state.leases,
                )?;
                (start, end)
            }
        };

        // Reserve credit against global allowance STRICTLY BEFORE dispatch!
        self.state
            .allowance
            .reserve_before_dispatch(&req.quota_reservation)?;

        // Advance partition cursor after allowance reservation succeeds.
        if explicit_range.is_some() {
            self.state.partitioner.reserve_explicit_disjoint(
                &key,
                range_start,
                range_end,
                &self.state.leases,
            )?;
        } else {
            let _ = self.state.partitioner.allocate_next_disjoint(
                &key,
                req.range_width,
                &self.state.leases,
            )?;
        }

        let lease_id = format!(
            "{}-lease-{:06}",
            self.state.coordinator_id, self.state.next_lease_seq
        );
        self.state.next_lease_seq = self.state.next_lease_seq.saturating_add(1);
        let fencing_epoch = self.state.next_fencing_epoch;
        self.state.next_fencing_epoch = self.state.next_fencing_epoch.saturating_add(1);

        let scope_digest = req.scope.scope_digest()?;
        let lease = SearchRangeLease::build(NewLeaseParams {
            lease_id: lease_id.clone(),
            owner_id: req.owner_id,
            worker_id: req.worker_id,
            behavior_id: req.scope.behavior_id,
            generation_id: req.scope.generation_id,
            target_name: req.scope.target_name.clone(),
            range_start,
            range_end,
            seed: req.seed,
            scope_digest,
            quota_reservation: req.quota_reservation,
            issued_at_unix: now_unix,
            expires_at_unix,
            fencing_epoch,
        })?;

        if let Some(ref prior_id) = req.retry_of_lease_id
            && let Some(prior_rec) = self.state.leases.get_mut(prior_id)
            && let LeaseLifecycle::TimedOutConservativelyCharged {
                ref mut reissued_as_lease_id,
                ..
            } = prior_rec.lifecycle
        {
            *reissued_as_lease_id = Some(lease_id.clone());
        }

        self.state.leases.insert(
            lease_id,
            LeaseRecord {
                lease: lease.clone(),
                scope: req.scope,
                lifecycle: LeaseLifecycle::Active {
                    dispatched_at_unix: now_unix,
                },
                retry_attempt,
            },
        );
        self.state.allowance.validate()?;
        self.store.save(&self.state)?;
        Ok(lease)
    }

    /// Processes a worker's result return: authenticates, sweeps expired leases, enforces
    /// fencing & expiry, runs the full pre-work anti-DoS gate + out-of-CAS quarantine,
    /// deduplicates by [`ProposalContentDigest`], and reconciles lease credit.
    pub fn submit_result_at(
        &mut self,
        sub: FleetProposalSubmission,
        raw_wire_bytes: u64,
        now_unix: u64,
    ) -> Result<FleetResultVerdict, FleetError> {
        self.authenticate_worker(&sub.owner_id, &sub.worker_id, sub.credential_digest)?;
        let _ = self.reconcile_expired_at(now_unix)?;

        let lease_rec = match self.state.leases.get(&sub.lease_id) {
            Some(r) => r.clone(),
            None => {
                let err = FleetError::FencingEpochStale {
                    lease_id: sub.lease_id.clone(),
                    presented_epoch: sub.fencing_epoch,
                    expected_epoch: self.state.next_fencing_epoch,
                    reason: "unknown lease_id".into(),
                };
                self.state.anti_dos.charge_rejected_attempt(
                    &sub.owner_id,
                    &sub.worker_id,
                    err.boundary(),
                    now_unix,
                    err.to_string(),
                    false,
                );
                self.store.save(&self.state)?;
                return Err(err);
            }
        };

        if lease_rec.lease.owner_id != sub.owner_id || lease_rec.lease.worker_id != sub.worker_id {
            let err = FleetError::AuthenticationFailed(format!(
                "lease '{}' belongs to ({}, {}), not ({}, {})",
                sub.lease_id,
                lease_rec.lease.owner_id,
                lease_rec.lease.worker_id,
                sub.owner_id,
                sub.worker_id
            ));
            self.state.anti_dos.charge_rejected_attempt(
                &sub.owner_id,
                &sub.worker_id,
                err.boundary(),
                now_unix,
                err.to_string(),
                false,
            );
            self.store.save(&self.state)?;
            return Err(err);
        }

        // Fencing & expiry check BEFORE any expensive processing!
        match lease_rec.lifecycle {
            LeaseLifecycle::TimedOutConservativelyCharged { .. } => {
                let err = if sub.fencing_epoch != lease_rec.lease.fencing_epoch {
                    FleetError::FencingEpochStale {
                        lease_id: sub.lease_id.clone(),
                        presented_epoch: sub.fencing_epoch,
                        expected_epoch: self.state.next_fencing_epoch,
                        reason: "lease timed out and was conservatively charged + fenced".into(),
                    }
                } else {
                    FleetError::LeaseExpired {
                        lease_id: sub.lease_id.clone(),
                        expires_at_unix: lease_rec.lease.expires_at_unix,
                        observed_unix: now_unix,
                    }
                };
                self.state.anti_dos.charge_rejected_attempt(
                    &sub.owner_id,
                    &sub.worker_id,
                    err.boundary(),
                    now_unix,
                    err.to_string(),
                    false,
                );
                self.store.save(&self.state)?;
                return Err(err);
            }
            LeaseLifecycle::Reconciled { .. } => {
                let err = FleetError::FencingEpochStale {
                    lease_id: sub.lease_id.clone(),
                    presented_epoch: sub.fencing_epoch,
                    expected_epoch: self.state.next_fencing_epoch,
                    reason: "lease already reconciled/closed".into(),
                };
                self.state.anti_dos.charge_rejected_attempt(
                    &sub.owner_id,
                    &sub.worker_id,
                    err.boundary(),
                    now_unix,
                    err.to_string(),
                    false,
                );
                self.store.save(&self.state)?;
                return Err(err);
            }
            LeaseLifecycle::Active { .. } => {}
        }

        if sub.fencing_epoch != lease_rec.lease.fencing_epoch {
            let err = FleetError::FencingEpochStale {
                lease_id: sub.lease_id.clone(),
                presented_epoch: sub.fencing_epoch,
                expected_epoch: lease_rec.lease.fencing_epoch,
                reason: "presented fencing_epoch does not match active lease epoch".into(),
            };
            self.state.anti_dos.charge_rejected_attempt(
                &sub.owner_id,
                &sub.worker_id,
                err.boundary(),
                now_unix,
                err.to_string(),
                false,
            );
            self.store.save(&self.state)?;
            return Err(err);
        }

        if lease_rec.lease.is_expired_at(now_unix) {
            let _ = self.reconcile_expired_at(now_unix)?;
            let err = FleetError::LeaseExpired {
                lease_id: sub.lease_id.clone(),
                expires_at_unix: lease_rec.lease.expires_at_unix,
                observed_unix: now_unix,
            };
            self.state.anti_dos.charge_rejected_attempt(
                &sub.owner_id,
                &sub.worker_id,
                err.boundary(),
                now_unix,
                err.to_string(),
                false,
            );
            self.store.save(&self.state)?;
            return Err(err);
        }

        // Empty-discovery clean completion (worker searched range, found nothing).
        let Some(envelope) = sub.envelope else {
            let (charged_c, refunded_c, charged_v, refunded_v) =
                self.state.allowance.reconcile_settled(
                    &lease_rec.lease.quota_reservation,
                    sub.actual_compute_units,
                    sub.actual_verification_credits,
                );
            if let Some(rec) = self.state.leases.get_mut(&sub.lease_id) {
                rec.lifecycle = LeaseLifecycle::Reconciled {
                    actual_compute_units: charged_c,
                    actual_verification_credits: charged_v,
                    refunded_compute_units: refunded_c,
                    refunded_verification_credits: refunded_v,
                    settled_at_unix: now_unix,
                    result_digest: None,
                };
            }
            self.state.allowance.validate()?;
            self.store.save(&self.state)?;
            return Ok(FleetResultVerdict {
                lease_id: sub.lease_id,
                fencing_epoch: sub.fencing_epoch,
                content_digest: None,
                deduplicated: false,
                newly_recorded: false,
                charged_compute_units: charged_c,
                refunded_compute_units: refunded_c,
                charged_verification_credits: charged_v,
                refunded_verification_credits: refunded_v,
                activated: false,
                installed: false,
                cas_written: false,
            });
        };

        // Stage 0 & Stage 1 ALWAYS execute BEFORE payload complexity, SHA-256 verification,
        // or dedup lookup so rate-limited offenders cannot force expensive work!
        if let Err(err) = self.state.anti_dos.check_raw_wire_size(
            &sub.owner_id,
            &sub.worker_id,
            raw_wire_bytes,
            now_unix,
        ) {
            self.store.save(&self.state)?;
            return Err(err);
        }
        if let Err(err) =
            self.state
                .anti_dos
                .check_rate_limits(&sub.owner_id, &sub.worker_id, now_unix)
        {
            self.store.save(&self.state)?;
            return Err(err);
        }

        // Stage 2: complexity & payload bounds BEFORE hashing or dedup!
        if let Err(err) = self
            .state
            .anti_dos
            .validate_complexity_and_payload(&envelope)
        {
            self.state.anti_dos.charge_rejected_attempt(
                &sub.owner_id,
                &sub.worker_id,
                err.boundary(),
                now_unix,
                err.to_string(),
                false,
            );
            self.store.save(&self.state)?;
            return Err(err);
        }

        // Stage 3: verify exact payload byte digests -> canonical content_digest.
        let computed_digest = match envelope.as_bundle().validate() {
            Ok(d) => d,
            Err(e) => {
                let err = FleetError::LeaseFormat(format!("invalid proposal bundle: {e}"));
                self.state.anti_dos.charge_rejected_attempt(
                    &sub.owner_id,
                    &sub.worker_id,
                    err.boundary(),
                    now_unix,
                    err.to_string(),
                    false,
                );
                self.store.save(&self.state)?;
                return Err(err);
            }
        };

        // Stage 4: content-digest deduplication (with offender spam charging & cap).
        if let Some(first_lease_id) = self
            .state
            .dedup_index
            .get(&computed_digest)
            .map(|e| e.first_lease_id.clone())
        {
            let worker_dup_count = self
                .state
                .anti_dos
                .worker_snapshot(&sub.worker_id)
                .map_or(0, |w| w.duplicate_attempts);

            self.state.anti_dos.charge_rejected_attempt(
                &sub.owner_id,
                &sub.worker_id,
                FleetRejectionBoundary::DuplicateResult,
                now_unix,
                format!("duplicate proposal digest {}", computed_digest.to_hex()),
                true,
            );
            if let Some(entry) = self.state.dedup_index.get_mut(&computed_digest) {
                entry.duplicate_count = entry.duplicate_count.saturating_add(1);
            }
            if worker_dup_count >= self.config.anti_dos.max_duplicate_spam_per_worker {
                self.store.save(&self.state)?;
                return Err(FleetError::DuplicateResult {
                    content_digest: computed_digest.digest(),
                    first_lease_id,
                });
            }

            // Clean cross-worker deduplication: settle the lease without duplicating discovery!
            let (charged_c, refunded_c, charged_v, refunded_v) =
                self.state.allowance.reconcile_settled(
                    &lease_rec.lease.quota_reservation,
                    sub.actual_compute_units,
                    sub.actual_verification_credits,
                );
            if let Some(rec) = self.state.leases.get_mut(&sub.lease_id) {
                rec.lifecycle = LeaseLifecycle::Reconciled {
                    actual_compute_units: charged_c,
                    actual_verification_credits: charged_v,
                    refunded_compute_units: refunded_c,
                    refunded_verification_credits: refunded_v,
                    settled_at_unix: now_unix,
                    result_digest: Some(computed_digest),
                };
            }
            self.state.allowance.validate()?;
            self.store.save(&self.state)?;
            return Ok(FleetResultVerdict {
                lease_id: sub.lease_id,
                fencing_epoch: sub.fencing_epoch,
                content_digest: Some(computed_digest),
                deduplicated: true,
                newly_recorded: false,
                charged_compute_units: charged_c,
                refunded_compute_units: refunded_c,
                charged_verification_credits: charged_v,
                refunded_verification_credits: refunded_v,
                activated: false,
                installed: false,
                cas_written: false,
            });
        }

        // Stages 5-7: outstanding bytes, verification credit pre-reservation, and out-of-CAS quarantine!
        let quarantine_receipt = match self.state.anti_dos.check_reserve_and_quarantine(
            &sub.owner_id,
            &sub.worker_id,
            raw_wire_bytes,
            &envelope,
            now_unix,
            &self.quarantine,
            None,
        ) {
            Ok(r) => r,
            Err(err) => {
                // Persist offender charge!
                self.store.save(&self.state)?;
                return Err(err);
            }
        };

        // Validate proposal strictly matches the lease's pinned scope.
        if let Err(err) = verify_proposal_matches_lease_scope(&envelope.proposal, &lease_rec.scope)
        {
            self.state.anti_dos.settle_quarantined_work(
                &sub.owner_id,
                &sub.worker_id,
                &quarantine_receipt,
            );
            self.state.anti_dos.charge_rejected_attempt(
                &sub.owner_id,
                &sub.worker_id,
                err.boundary(),
                now_unix,
                err.to_string(),
                false,
            );
            self.store.save(&self.state)?;
            return Err(err);
        }

        let content_digest = quarantine_receipt.content_digest;
        self.state.anti_dos.settle_quarantined_work(
            &sub.owner_id,
            &sub.worker_id,
            &quarantine_receipt,
        );

        // Record reproducible discovery (stripped of attribution and zero production profiles).
        let entry = FleetDedupEntry {
            content_digest,
            first_lease_id: sub.lease_id.clone(),
            first_worker_id: sub.worker_id.clone(),
            first_owner_id: sub.owner_id.clone(),
            recorded_at_unix: now_unix,
            duplicate_count: 0,
            scope: lease_rec.scope.clone(),
            pure_proposal: envelope.proposal.strip_non_authoritative_metadata(),
            quarantined_path: quarantine_receipt
                .quarantined_path
                .to_string_lossy()
                .into_owned(),
        };
        self.state.dedup_index.insert(content_digest, entry);

        // Reconcile lease reservation against actual usage (at least the pre-reserved
        // verification credit cost is charged!).
        let effective_verif = sub
            .actual_verification_credits
            .max(quarantine_receipt.reserved_verification_credits);
        let (charged_c, refunded_c, charged_v, refunded_v) =
            self.state.allowance.reconcile_settled(
                &lease_rec.lease.quota_reservation,
                sub.actual_compute_units,
                effective_verif,
            );
        if let Some(rec) = self.state.leases.get_mut(&sub.lease_id) {
            rec.lifecycle = LeaseLifecycle::Reconciled {
                actual_compute_units: charged_c,
                actual_verification_credits: charged_v,
                refunded_compute_units: refunded_c,
                refunded_verification_credits: refunded_v,
                settled_at_unix: now_unix,
                result_digest: Some(content_digest),
            };
        }
        self.state.allowance.validate()?;
        self.store.save(&self.state)?;

        Ok(FleetResultVerdict {
            lease_id: sub.lease_id,
            fencing_epoch: sub.fencing_epoch,
            content_digest: Some(content_digest),
            deduplicated: false,
            newly_recorded: true,
            charged_compute_units: charged_c,
            refunded_compute_units: refunded_c,
            charged_verification_credits: charged_v,
            refunded_verification_credits: refunded_v,
            activated: false,
            installed: false,
            cas_written: false,
        })
    }

    /// Directly charges an offender when an oversized or malformed wire frame is rejected
    /// BEFORE body allocation or JSON parsing.
    pub fn record_pre_parse_rejection(
        &mut self,
        owner_id: &str,
        worker_id: &str,
        err: &FleetError,
        now_unix: u64,
    ) {
        if validate_fleet_id(owner_id, "owner_id").is_ok()
            && validate_fleet_id(worker_id, "worker_id").is_ok()
        {
            self.state.anti_dos.charge_rejected_attempt(
                owner_id,
                worker_id,
                err.boundary(),
                now_unix,
                err.to_string(),
                false,
            );
            let _ = self.store.save(&self.state);
        }
    }

    /// Returns reproducible discoveries (filtered optionally by `behavior_id`) together with
    /// their quarantined envelopes for independent local verification.
    /// Carries ZERO production profiles and ZERO installation/activation authority.
    pub fn poll_discoveries(
        &self,
        behavior_id: Option<BehaviorId>,
    ) -> Result<Vec<(FleetDedupEntry, PreWorkProposalEnvelope)>, FleetError> {
        let max_decoded = self.config.anti_dos.max_decoded_payload_bytes;
        let mut out = Vec::new();
        for entry in self.state.dedup_index.values() {
            if let Some(bid) = behavior_id
                && entry.scope.behavior_id != bid
            {
                continue;
            }
            if let Some(mut env) = self
                .quarantine
                .read_staged_envelope(entry.content_digest, max_decoded)?
            {
                // Strip any non-authoritative worker attribution before handing to installations.
                env.proposal = env.proposal.strip_non_authoritative_metadata();
                out.push((entry.clone(), env));
            }
        }
        Ok(out)
    }
}

fn verify_proposal_matches_lease_scope(
    proposal: &OfflineProposal,
    scope: &LeaseScope,
) -> Result<(), FleetError> {
    if proposal.behavior_id != scope.behavior_id {
        return Err(FleetError::LocalScopeMismatch(format!(
            "proposal behavior_id {} != lease scope {}",
            proposal.behavior_id, scope.behavior_id
        )));
    }
    if proposal.spec_digest != scope.spec_digest {
        return Err(FleetError::LocalScopeMismatch(format!(
            "proposal spec_digest {} != lease scope {}",
            proposal.spec_digest, scope.spec_digest
        )));
    }
    if proposal.target_name != scope.target_name || proposal.target_id != scope.target_id {
        return Err(FleetError::LocalScopeMismatch(format!(
            "proposal target ({}, {}) != lease scope ({}, {})",
            proposal.target_name, proposal.target_id, scope.target_name, scope.target_id
        )));
    }
    if proposal.memory_mode != scope.memory_mode || proposal.plan_kind != scope.plan_kind {
        return Err(FleetError::LocalScopeMismatch(format!(
            "proposal memory/plan ({}, {}) != lease scope ({}, {})",
            proposal.memory_mode, proposal.plan_kind, scope.memory_mode, scope.plan_kind
        )));
    }
    if let Some(kid) = proposal.core_kernel_id
        && kid != scope.core_kernel_id
    {
        return Err(FleetError::LocalScopeMismatch(format!(
            "proposal core_kernel_id {kid} != lease scope {}",
            scope.core_kernel_id
        )));
    }
    if let Some(scope_did) = scope.deploy_id
        && let Some(prop_did) = proposal.deploy_id
        && prop_did != scope_did
    {
        return Err(FleetError::LocalScopeMismatch(format!(
            "proposal deploy_id {prop_did} != lease scope {scope_did}"
        )));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Framed Loopback TCP RPC Transport (WFL1)
// ---------------------------------------------------------------------------

/// Writes a framed `WFL1` request/response message:
/// `[4B magic "WFL1"][4B header_len BE][4B body_len BE][header_json][body_json]`
pub(crate) fn write_wfl1_frame(
    stream: &mut TcpStream,
    header_bytes: &[u8],
    body_bytes: &[u8],
) -> Result<(), FleetError> {
    let hlen = u32::try_from(header_bytes.len())
        .map_err(|_| FleetError::TransportFraming("header exceeds u32".into()))?;
    let blen = u32::try_from(body_bytes.len())
        .map_err(|_| FleetError::TransportFraming("body exceeds u32".into()))?;
    let mut prefix = [0u8; 12];
    prefix[0..4].copy_from_slice(&FLEET_WIRE_MAGIC);
    prefix[4..8].copy_from_slice(&hlen.to_be_bytes());
    prefix[8..12].copy_from_slice(&blen.to_be_bytes());
    stream
        .write_all(&prefix)
        .map_err(|e| FleetError::TransportFraming(format!("write prefix failed: {e}")))?;
    stream
        .write_all(header_bytes)
        .map_err(|e| FleetError::TransportFraming(format!("write header failed: {e}")))?;
    stream
        .write_all(body_bytes)
        .map_err(|e| FleetError::TransportFraming(format!("write body failed: {e}")))?;
    stream
        .flush()
        .map_err(|e| FleetError::TransportFraming(format!("flush failed: {e}")))?;
    Ok(())
}

/// Reads a framed `WFL1` response message enforcing `max_body_bytes` BEFORE allocation.
pub(crate) fn read_wfl1_response(
    stream: &mut TcpStream,
    max_body_bytes: u64,
) -> Result<JsonValue, FleetError> {
    let mut prefix = [0u8; 12];
    stream
        .read_exact(&mut prefix)
        .map_err(|e| FleetError::TransportFraming(format!("read response prefix failed: {e}")))?;
    if prefix[0..4] != FLEET_WIRE_MAGIC {
        return Err(FleetError::TransportFraming(
            "invalid WFL1 response magic".into(),
        ));
    }
    let hlen = u32::from_be_bytes([prefix[4], prefix[5], prefix[6], prefix[7]]) as usize;
    let blen = u32::from_be_bytes([prefix[8], prefix[9], prefix[10], prefix[11]]) as u64;
    if hlen > MAX_WIRE_HEADER_BYTES {
        return Err(FleetError::TransportFraming(format!(
            "response header {hlen} > {MAX_WIRE_HEADER_BYTES}"
        )));
    }
    if blen > max_body_bytes {
        return Err(FleetError::PreWorkPayloadLimit {
            limit_name: "response_wire_bytes".into(),
            observed: blen,
            limit: max_body_bytes,
        });
    }
    let mut header_buf = vec![0u8; hlen];
    if hlen > 0 {
        stream.read_exact(&mut header_buf).map_err(|e| {
            FleetError::TransportFraming(format!("read response header failed: {e}"))
        })?;
    }
    let mut body_buf = vec![0u8; blen as usize];
    if blen > 0 {
        stream
            .read_exact(&mut body_buf)
            .map_err(|e| FleetError::TransportFraming(format!("read response body failed: {e}")))?;
    }
    let text = std::str::from_utf8(&body_buf)
        .map_err(|e| FleetError::TransportFraming(format!("non-UTF8 response JSON: {e}")))?;
    parse_json(text)
        .map_err(|e| FleetError::TransportFraming(format!("malformed response JSON: {e}")))
}

/// Handle to a running loopback TCP [`FleetTcpServer`].
pub struct FleetTcpServerHandle {
    local_addr: SocketAddr,
    stop_flag: Arc<AtomicBool>,
    clock_override: Arc<AtomicU64>,
    coordinator: Arc<Mutex<PrivateFleetCoordinator>>,
    join_handle: Option<thread::JoinHandle<()>>,
}

impl FleetTcpServerHandle {
    pub const fn local_addr(&self) -> SocketAddr {
        self.local_addr
    }

    /// Sets a deterministic unix timestamp (non-zero) or reverts to real `SystemTime` (`0`).
    pub fn set_clock_unix(&self, unix_secs: u64) {
        self.clock_override.store(unix_secs, Ordering::SeqCst);
    }

    pub fn current_clock_unix(&self) -> u64 {
        let ov = self.clock_override.load(Ordering::SeqCst);
        if ov == 0 { now_unix_secs() } else { ov }
    }

    pub fn coordinator(&self) -> Arc<Mutex<PrivateFleetCoordinator>> {
        Arc::clone(&self.coordinator)
    }

    pub fn shutdown(mut self) {
        self.stop_flag.store(true, Ordering::SeqCst);
        // Poke listener out of accept loop cleanly.
        let _ = TcpStream::connect_timeout(&self.local_addr, Duration::from_millis(100));
        if let Some(h) = self.join_handle.take() {
            let _ = h.join();
        }
    }
}

impl Drop for FleetTcpServerHandle {
    fn drop(&mut self) {
        self.stop_flag.store(true, Ordering::SeqCst);
        let _ = TcpStream::connect_timeout(&self.local_addr, Duration::from_millis(50));
        if let Some(h) = self.join_handle.take() {
            let _ = h.join();
        }
    }
}

/// Real loopback TCP server (`127.0.0.1`) serving [`PrivateFleetCoordinator`] over the
/// bounded `WFL1` framed protocol.
pub struct FleetTcpServer;

impl FleetTcpServer {
    /// Starts the coordinator listening on `bind_addr` (MUST be loopback `127.0.0.1`).
    /// `control_credential` optionally authorizes operator-only `shutdown` and
    /// `advance_test_clock` RPCs (unauthenticated workers can never invoke them).
    pub fn start(
        coordinator: PrivateFleetCoordinator,
        bind_addr: SocketAddr,
        initial_clock_override: u64,
        control_credential: Option<Digest>,
    ) -> Result<FleetTcpServerHandle, FleetError> {
        if !bind_addr.ip().is_loopback() {
            return Err(FleetError::TransportFraming(format!(
                "refusing non-loopback bind address '{bind_addr}' (AU-M4 test harness requires loopback 127.0.0.1)"
            )));
        }
        let listener = TcpListener::bind(bind_addr).map_err(|e| {
            FleetError::TransportFraming(format!("failed binding loopback {bind_addr}: {e}"))
        })?;
        let local_addr = listener
            .local_addr()
            .map_err(|e| FleetError::TransportFraming(e.to_string()))?;
        listener
            .set_nonblocking(true)
            .map_err(|e| FleetError::TransportFraming(e.to_string()))?;

        let stop_flag = Arc::new(AtomicBool::new(false));
        let clock_override = Arc::new(AtomicU64::new(initial_clock_override));
        let shared = Arc::new(Mutex::new(coordinator));
        let active_conns = Arc::new(AtomicUsize::new(0));

        let stop_bg = Arc::clone(&stop_flag);
        let clock_bg = Arc::clone(&clock_override);
        let coord_bg = Arc::clone(&shared);
        let conns_bg = Arc::clone(&active_conns);

        let join_handle = thread::spawn(move || {
            while !stop_bg.load(Ordering::SeqCst) {
                match listener.accept() {
                    Ok((stream, _peer)) => {
                        if stop_bg.load(Ordering::SeqCst) {
                            break;
                        }
                        if conns_bg.fetch_add(1, Ordering::SeqCst) >= MAX_CONCURRENT_TCP_CONNECTIONS
                        {
                            conns_bg.fetch_sub(1, Ordering::SeqCst);
                            drop(stream);
                            continue;
                        }
                        let c = Arc::clone(&coord_bg);
                        let clk = Arc::clone(&clock_bg);
                        let stop_c = Arc::clone(&stop_bg);
                        let conns_c = Arc::clone(&conns_bg);
                        thread::spawn(move || {
                            let _ = handle_tcp_connection(
                                stream,
                                &c,
                                &clk,
                                &stop_c,
                                control_credential,
                            );
                            conns_c.fetch_sub(1, Ordering::SeqCst);
                        });
                    }
                    Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(2));
                    }
                    Err(_) => {
                        thread::sleep(Duration::from_millis(5));
                    }
                }
            }
        });

        Ok(FleetTcpServerHandle {
            local_addr,
            stop_flag,
            clock_override,
            coordinator: shared,
            join_handle: Some(join_handle),
        })
    }
}

fn handle_tcp_connection(
    mut stream: TcpStream,
    coord: &Arc<Mutex<PrivateFleetCoordinator>>,
    clock_override: &Arc<AtomicU64>,
    stop_flag: &Arc<AtomicBool>,
    control_credential: Option<Digest>,
) -> Result<(), FleetError> {
    let _ = stream.set_nonblocking(false);
    let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
    let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));

    let mut prefix = [0u8; 12];
    if stream.read_exact(&mut prefix).is_err() {
        return Ok(());
    }
    if prefix[0..4] != FLEET_WIRE_MAGIC {
        let resp = FleetRpcErrorResponse {
            boundary: FleetRejectionBoundary::TransportFraming,
            message: "invalid WFL1 wire magic".into(),
        };
        let _ = send_json_response(&mut stream, &resp.to_json());
        return Ok(());
    }
    let hlen = u32::from_be_bytes([prefix[4], prefix[5], prefix[6], prefix[7]]) as usize;
    let blen = u32::from_be_bytes([prefix[8], prefix[9], prefix[10], prefix[11]]) as u64;
    if hlen == 0 || hlen > MAX_WIRE_HEADER_BYTES {
        let resp = FleetRpcErrorResponse {
            boundary: FleetRejectionBoundary::TransportFraming,
            message: format!("invalid wire header length {hlen} (max {MAX_WIRE_HEADER_BYTES})"),
        };
        let _ = send_json_response(&mut stream, &resp.to_json());
        return Ok(());
    }

    let mut header_buf = vec![0u8; hlen];
    stream
        .read_exact(&mut header_buf)
        .map_err(|e| FleetError::TransportFraming(e.to_string()))?;
    let header_str = match std::str::from_utf8(&header_buf) {
        Ok(s) => s,
        Err(e) => {
            let resp = FleetRpcErrorResponse {
                boundary: FleetRejectionBoundary::TransportFraming,
                message: format!("non-UTF8 wire header: {e}"),
            };
            let _ = send_json_response(&mut stream, &resp.to_json());
            return Ok(());
        }
    };
    let header_val = match parse_json(header_str) {
        Ok(v) => v,
        Err(e) => {
            let resp = FleetRpcErrorResponse {
                boundary: FleetRejectionBoundary::TransportFraming,
                message: format!("malformed wire header JSON: {e}"),
            };
            let _ = send_json_response(&mut stream, &resp.to_json());
            return Ok(());
        }
    };
    let op = header_val.req_str("op").unwrap_or("").to_string();
    let owner_id = header_val.req_str("owner_id").unwrap_or("").to_string();
    let worker_id = header_val.req_str("worker_id").unwrap_or("").to_string();
    let header_cred = match req_digest(&header_val, "credential_digest") {
        Ok(d) => d,
        Err(e) => {
            let err = FleetError::AuthenticationFailed(format!(
                "missing or invalid wire header credential_digest: {e}"
            ));
            let _ = send_json_response(
                &mut stream,
                &FleetRpcErrorResponse::from_error(&err).to_json(),
            );
            return Ok(());
        }
    };

    let now = {
        let ov = clock_override.load(Ordering::SeqCst);
        if ov == 0 { now_unix_secs() } else { ov }
    };

    // Authenticate caller BEFORE charging any pre-parse rejection so a rogue client
    // CANNOT spoof an honest worker's identity to drain the honest worker's quota!
    let is_control_op = matches!(op.as_str(), "advance_test_clock" | "shutdown");
    let is_control_caller = control_credential.is_some_and(|c| c == header_cred);
    let worker_authenticated = if is_control_caller {
        false
    } else {
        let auth_res = coord
            .lock()
            .map_err(|_| FleetError::TransportFraming("coordinator lock poisoned".into()))?
            .authenticate_worker(&owner_id, &worker_id, header_cred);
        if let Err(err) = auth_res {
            let _ = send_json_response(
                &mut stream,
                &FleetRpcErrorResponse::from_error(&err).to_json(),
            );
            return Ok(());
        }
        true
    };

    if is_control_op && !is_control_caller {
        let err = FleetError::AuthenticationFailed(format!(
            "operation '{op}' requires operator control credential"
        ));
        if worker_authenticated && let Ok(mut guard) = coord.lock() {
            guard.record_pre_parse_rejection(&owner_id, &worker_id, &err, now);
        }
        let _ = send_json_response(
            &mut stream,
            &FleetRpcErrorResponse::from_error(&err).to_json(),
        );
        return Ok(());
    }

    // Reject coordinator authority escalations immediately BEFORE reading body!
    if FORBIDDEN_COORDINATOR_OPS.contains(&op.as_str()) {
        let err = if op == "export_profile" {
            FleetError::ProfilePrivacyViolation(
                "coordinator refuses production profile export operation".into(),
            )
        } else {
            FleetError::CoordinatorAuthorityViolation(format!(
                "coordinator strictly refuses forbidden authority operation '{op}' (scheduling + dedup ONLY)"
            ))
        };
        if worker_authenticated && let Ok(mut guard) = coord.lock() {
            guard.record_pre_parse_rejection(&owner_id, &worker_id, &err, now);
        }
        let _ = send_json_response(
            &mut stream,
            &FleetRpcErrorResponse::from_error(&err).to_json(),
        );
        return Ok(());
    }

    // Read pre-work bounds BEFORE allocating body_buf!
    let (max_wire_bytes, max_decoded_bytes, max_ast_depth) = {
        let guard = coord
            .lock()
            .map_err(|_| FleetError::TransportFraming("coordinator lock poisoned".into()))?;
        let ad = &guard.config().anti_dos;
        (
            ad.max_wire_frame_bytes,
            ad.max_decoded_payload_bytes,
            ad.max_ast_depth,
        )
    };

    let total_wire_bytes = (12u64).saturating_add(hlen as u64).saturating_add(blen);

    // Pre-allocation wire frame cap: reject oversized flood WITHOUT allocating `blen` bytes!
    if blen > max_wire_bytes || total_wire_bytes > max_wire_bytes {
        let err = FleetError::PreWorkPayloadLimit {
            limit_name: "wire_frame_bytes".into(),
            observed: total_wire_bytes.max(blen),
            limit: max_wire_bytes,
        };
        if worker_authenticated && let Ok(mut guard) = coord.lock() {
            guard.record_pre_parse_rejection(&owner_id, &worker_id, &err, now);
        }
        let _ = send_json_response(
            &mut stream,
            &FleetRpcErrorResponse::from_error(&err).to_json(),
        );
        return Ok(());
    }

    let mut body_buf = vec![0u8; blen as usize];
    if blen > 0
        && let Err(e) = stream.read_exact(&mut body_buf)
    {
        let resp = FleetRpcErrorResponse {
            boundary: FleetRejectionBoundary::TransportFraming,
            message: format!("truncated wire body: {e}"),
        };
        let _ = send_json_response(&mut stream, &resp.to_json());
        return Ok(());
    }

    // Raw JSON byte + nesting depth pre-check BEFORE parse_json (allows envelope wrapper depth +6).
    let raw_depth_cap = max_ast_depth.saturating_add(6);
    if !body_buf.is_empty()
        && let Err(err) = precheck_raw_json_bounds(&body_buf, max_wire_bytes, raw_depth_cap)
    {
        if worker_authenticated && let Ok(mut guard) = coord.lock() {
            guard.record_pre_parse_rejection(&owner_id, &worker_id, &err, now);
        }
        let _ = send_json_response(
            &mut stream,
            &FleetRpcErrorResponse::from_error(&err).to_json(),
        );
        return Ok(());
    }

    let body_val = if body_buf.is_empty() {
        JsonValue::Object(Vec::new())
    } else {
        let body_str = match std::str::from_utf8(&body_buf) {
            Ok(s) => s,
            Err(e) => {
                let err = FleetError::TransportFraming(format!("non-UTF8 body: {e}"));
                let _ = send_json_response(
                    &mut stream,
                    &FleetRpcErrorResponse::from_error(&err).to_json(),
                );
                return Ok(());
            }
        };
        match parse_json(body_str) {
            Ok(v) => v,
            Err(e) => {
                let err = FleetError::TransportFraming(format!("malformed body JSON: {e}"));
                let _ = send_json_response(
                    &mut stream,
                    &FleetRpcErrorResponse::from_error(&err).to_json(),
                );
                return Ok(());
            }
        }
    };

    let response = dispatch_rpc(
        &op,
        &owner_id,
        &worker_id,
        header_cred,
        worker_authenticated,
        &body_val,
        total_wire_bytes,
        max_decoded_bytes,
        now,
        coord,
        clock_override,
        stop_flag,
    );
    let _ = send_json_response(&mut stream, &response);
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn dispatch_rpc(
    op: &str,
    header_owner_id: &str,
    header_worker_id: &str,
    header_cred: Digest,
    worker_authenticated: bool,
    body_val: &JsonValue,
    total_wire_bytes: u64,
    max_decoded_bytes: u64,
    now: u64,
    coord: &Arc<Mutex<PrivateFleetCoordinator>>,
    clock_override: &Arc<AtomicU64>,
    stop_flag: &Arc<AtomicBool>,
) -> JsonValue {
    let mut guard = match coord.lock() {
        Ok(g) => g,
        Err(_) => {
            return FleetRpcErrorResponse {
                boundary: FleetRejectionBoundary::TransportFraming,
                message: "coordinator mutex poisoned".into(),
            }
            .to_json();
        }
    };

    match op {
        "request_lease" => {
            let req = match LeaseIssueRequest::from_json(body_val) {
                Ok(r) => r,
                Err(err) => {
                    if worker_authenticated {
                        guard.record_pre_parse_rejection(
                            header_owner_id,
                            header_worker_id,
                            &err,
                            now,
                        );
                    }
                    return FleetRpcErrorResponse::from_error(&err).to_json();
                }
            };
            if worker_authenticated
                && (req.owner_id != header_owner_id
                    || req.worker_id != header_worker_id
                    || req.credential_digest != header_cred)
            {
                let err = FleetError::AuthenticationFailed(
                    "request_lease body identity disagrees with authenticated wire header".into(),
                );
                guard.record_pre_parse_rejection(header_owner_id, header_worker_id, &err, now);
                return FleetRpcErrorResponse::from_error(&err).to_json();
            }
            match guard.issue_lease_at(req, now) {
                Ok(lease) => JsonValue::object(vec![
                    ("ok", JsonValue::Bool(true)),
                    ("lease", lease.to_json()),
                ]),
                Err(err) => FleetRpcErrorResponse::from_error(&err).to_json(),
            }
        }
        "submit_result" => {
            let sub = match FleetProposalSubmission::from_json(body_val, max_decoded_bytes) {
                Ok(s) => s,
                Err(err) => {
                    if worker_authenticated {
                        guard.record_pre_parse_rejection(
                            header_owner_id,
                            header_worker_id,
                            &err,
                            now,
                        );
                    }
                    return FleetRpcErrorResponse::from_error(&err).to_json();
                }
            };
            if worker_authenticated
                && (sub.owner_id != header_owner_id
                    || sub.worker_id != header_worker_id
                    || sub.credential_digest != header_cred)
            {
                let err = FleetError::AuthenticationFailed(
                    "submit_result body identity disagrees with authenticated wire header".into(),
                );
                guard.record_pre_parse_rejection(header_owner_id, header_worker_id, &err, now);
                return FleetRpcErrorResponse::from_error(&err).to_json();
            }
            match guard.submit_result_at(sub, total_wire_bytes, now) {
                Ok(verdict) => JsonValue::object(vec![
                    ("ok", JsonValue::Bool(true)),
                    ("verdict", verdict.to_json()),
                ]),
                Err(err) => FleetRpcErrorResponse::from_error(&err).to_json(),
            }
        }
        "reconcile_expired" => match guard.reconcile_expired_at(now) {
            Ok(summary) => JsonValue::object(vec![
                ("ok", JsonValue::Bool(true)),
                ("summary", summary.to_json()),
            ]),
            Err(err) => FleetRpcErrorResponse::from_error(&err).to_json(),
        },
        "poll_discoveries" => {
            let bid = match opt_digest(body_val, "behavior_id") {
                Ok(d) => d.map(BehaviorId::new),
                Err(e) => {
                    let err = FleetError::LeaseFormat(e);
                    return FleetRpcErrorResponse::from_error(&err).to_json();
                }
            };
            match guard.poll_discoveries(bid) {
                Ok(items) => {
                    let mut arr = Vec::with_capacity(items.len());
                    for (entry, env) in items {
                        let ej = match entry.to_json() {
                            Ok(v) => v,
                            Err(err) => return FleetRpcErrorResponse::from_error(&err).to_json(),
                        };
                        let envj = match env.to_json() {
                            Ok(v) => v,
                            Err(err) => return FleetRpcErrorResponse::from_error(&err).to_json(),
                        };
                        arr.push(JsonValue::object(vec![("entry", ej), ("envelope", envj)]));
                    }
                    JsonValue::object(vec![
                        ("ok", JsonValue::Bool(true)),
                        ("discoveries", JsonValue::Array(arr)),
                    ])
                }
                Err(err) => FleetRpcErrorResponse::from_error(&err).to_json(),
            }
        }
        "status" => JsonValue::object(vec![
            ("ok", JsonValue::Bool(true)),
            ("status", guard.status_snapshot().to_json()),
        ]),
        "advance_test_clock" => {
            let new_unix = match body_val.req_u64("unix_secs") {
                Ok(v) => v,
                Err(e) => {
                    let err = FleetError::LeaseFormat(e);
                    return FleetRpcErrorResponse::from_error(&err).to_json();
                }
            };
            clock_override.store(new_unix, Ordering::SeqCst);
            let _ = guard.reconcile_expired_at(new_unix);
            JsonValue::object(vec![
                ("ok", JsonValue::Bool(true)),
                ("unix_secs", JsonValue::Uint(new_unix)),
            ])
        }
        "shutdown" => {
            stop_flag.store(true, Ordering::SeqCst);
            JsonValue::object(vec![("ok", JsonValue::Bool(true))])
        }
        other => FleetRpcErrorResponse {
            boundary: FleetRejectionBoundary::TransportFraming,
            message: format!("unknown fleet RPC op '{other}'"),
        }
        .to_json(),
    }
}

fn send_json_response(stream: &mut TcpStream, val: &JsonValue) -> Result<(), FleetError> {
    let body = val.to_canonical_string().into_bytes();
    let header = br#"{"kind":"wfl1_response"}"#;
    write_wfl1_frame(stream, header, &body)?;
    // Half-close write side (clean TCP FIN) and drain a small bounded tail of any unread
    // client bytes on early rejections so Linux TCP does not emit RST over the response.
    let _ = stream.shutdown(std::net::Shutdown::Write);
    let _ = stream.set_read_timeout(Some(Duration::from_millis(25)));
    let mut drain = [0u8; 512];
    let mut drained = 0usize;
    while drained < 4096 {
        match stream.read(&mut drain) {
            Ok(0) | Err(_) => break,
            Ok(n) => drained += n,
        }
    }
    Ok(())
}
