//! Disjoint expiring search-range leases, scope digests, range partitioning,
//! and conservative credit reservations (`AU-M4`, Design Contract G).
//!
//! Hard invariants enforced here:
//! - Every [`SearchRangeLease`] pins explicit `lease_id`, `owner_id`, `worker_id`,
//!   `behavior_id`, `generation_id`, `target_name`, half-open `[range_start, range_end)`,
//!   deterministic `seed`, `scope_digest`, multi-axis `quota_reservation`,
//!   `issued_at_unix`, `expires_at_unix`, `fencing_epoch >= 1`, and a domain-separated
//!   `content_digest`.
//! - Active leases for the same `(behavior_id, generation_id, target_name)` are strictly
//!   pairwise disjoint (`a.range_end <= b.range_start || b.range_end <= a.range_start`).
//! - Expired leases (`now_unix >= expires_at_unix`) are fenced fail-closed; their
//!   unsettled credit reservation is conservatively charged 100% and NEVER refunded or
//!   reissued on timeout.

use std::collections::BTreeMap;

use wrela_admit::cas::{MemoryMode, SUPPORTED_EXEC_PLAN_KINDS, TargetDescriptor, TargetId};
use wrela_admit::json::JsonValue;
use wrela_admit::kernel_id::CoreKernelId;
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, Hasher};

use crate::fleet::{
    FleetError, check_allowed_keys, opt_digest, req_digest, req_u32, validate_fleet_id,
};
use crate::search::ProposalContentDigest;

pub const SEARCH_RANGE_LEASE_SCHEMA_KIND: &str = "wrela.fleet.search_range_lease";
pub const SEARCH_RANGE_LEASE_SCHEMA_VERSION: u64 = 1;
pub const SEARCH_RANGE_LEASE_DOMAIN: &str = "wrela.fleet.search_range_lease.v1";
pub const SCOPE_DIGEST_DOMAIN: &str = "wrela.fleet.lease_scope.v1";
pub const MAX_LEASE_RANGE_SPAN: u64 = 1_000_000;
pub const MAX_LEASE_TTL_SECS: u64 = 86_400;

/// Forbidden authority-escalation keys rejected explicitly at the lease boundary.
const FORBIDDEN_AUTHORITY_KEYS: &[&str] = &[
    "activate_on_return",
    "auto_install",
    "install_immediately",
    "cas_write_grant",
    "widen_grant",
    "shared_host_credential",
    "raw_production_profile",
];

/// Permitted profile export mode inside a fleet [`LeaseScope`].
///
/// Raw production traffic, private state, and unapproved features are strictly
/// unrepresentable and fail closed on parse.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ProfileExportMode {
    NoProfileExport,
    ApprovedPublicAggregateDigestOnly,
}

impl ProfileExportMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::NoProfileExport => "no_profile_export",
            Self::ApprovedPublicAggregateDigestOnly => "approved_public_aggregate_digest_only",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, FleetError> {
        match raw.trim() {
            "no_profile_export" => Ok(Self::NoProfileExport),
            "approved_public_aggregate_digest_only" => Ok(Self::ApprovedPublicAggregateDigestOnly),
            other => Err(FleetError::ProfilePrivacyViolation(format!(
                "disallowed fleet profile export mode '{other}' (production profiles and raw replays cannot cross fleet boundaries)"
            ))),
        }
    }
}

/// Explicit scope pinned into a lease's `scope_digest`.
///
/// Each independent installation recomputes and validates `scope_digest` locally before
/// accepting or verifying any fleet discovery.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeaseScope {
    pub behavior_id: BehaviorId,
    pub deploy_id: Option<DeployId>,
    pub spec_digest: Digest,
    pub core_kernel_id: CoreKernelId,
    pub generation_id: Digest,
    pub target_name: String,
    pub target_id: TargetId,
    pub memory_mode: MemoryMode,
    pub plan_kind: String,
    pub profile_export_mode: ProfileExportMode,
    pub approved_profile_digest: Option<Digest>,
    pub max_budget_units: u64,
}

impl LeaseScope {
    pub fn validate(&self) -> Result<(), FleetError> {
        if self.target_name.is_empty() || self.target_name != self.target_name.trim() {
            return Err(FleetError::LeaseFormat(format!(
                "scope target_name '{}' must not contain leading/trailing whitespace",
                self.target_name
            )));
        }
        let target_desc = TargetDescriptor::for_registered_target(&self.target_name)
            .map_err(FleetError::LeaseFormat)?;
        target_desc
            .validate_registered_target()
            .map_err(FleetError::LeaseFormat)?;
        if self.target_id != target_desc.target_id() {
            return Err(FleetError::LeaseFormat(format!(
                "scope target_id {} mismatches registered target '{}' ({})",
                self.target_id,
                self.target_name,
                target_desc.target_id()
            )));
        }
        if self.memory_mode != target_desc.memory_mode {
            return Err(FleetError::LeaseFormat(format!(
                "scope memory_mode {} mismatches target '{}'",
                self.memory_mode, self.target_name
            )));
        }
        if !SUPPORTED_EXEC_PLAN_KINDS.contains(&self.plan_kind.as_str()) {
            return Err(FleetError::LeaseFormat(format!(
                "unsupported scope plan_kind '{}'",
                self.plan_kind
            )));
        }
        target_desc
            .validate_requested_plan_kind(Some(&self.plan_kind))
            .map_err(FleetError::LeaseFormat)?;
        if self.max_budget_units == 0 {
            return Err(FleetError::LeaseFormat(
                "scope max_budget_units must be >= 1".into(),
            ));
        }
        match self.profile_export_mode {
            ProfileExportMode::NoProfileExport => {
                if self.approved_profile_digest.is_some() {
                    return Err(FleetError::ProfilePrivacyViolation(
                        "no_profile_export scope must not carry approved_profile_digest".into(),
                    ));
                }
            }
            ProfileExportMode::ApprovedPublicAggregateDigestOnly => {
                if self.approved_profile_digest.is_none() {
                    return Err(FleetError::ProfilePrivacyViolation(
                        "approved_public_aggregate_digest_only scope requires explicit approved_profile_digest".into(),
                    ));
                }
            }
        }
        Ok(())
    }

    pub fn scope_digest(&self) -> Result<Digest, FleetError> {
        self.validate()?;
        let mut h = Hasher::new();
        h.update_domain(SCOPE_DIGEST_DOMAIN);
        h.update(self.behavior_id.as_bytes());
        match self.deploy_id {
            Some(did) => {
                h.update(&[1]);
                h.update(did.as_bytes());
            }
            None => h.update(&[0]),
        }
        h.update(self.spec_digest.as_bytes());
        h.update(self.core_kernel_id.0.as_bytes());
        h.update(self.generation_id.as_bytes());
        h.update_len_prefixed(self.target_name.as_bytes());
        h.update(self.target_id.digest().as_bytes());
        h.update_len_prefixed(self.memory_mode.as_str().as_bytes());
        h.update_len_prefixed(self.plan_kind.as_bytes());
        h.update_len_prefixed(self.profile_export_mode.as_str().as_bytes());
        match self.approved_profile_digest {
            Some(d) => {
                h.update(&[1]);
                h.update(d.as_bytes());
            }
            None => h.update(&[0]),
        }
        h.update(&self.max_budget_units.to_le_bytes());
        Ok(h.finalize())
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            (
                "deploy_id",
                self.deploy_id
                    .map_or(JsonValue::Null, |d| JsonValue::Str(d.to_hex())),
            ),
            ("spec_digest", JsonValue::Str(self.spec_digest.to_hex())),
            (
                "core_kernel_id",
                JsonValue::Str(self.core_kernel_id.to_hex()),
            ),
            ("generation_id", JsonValue::Str(self.generation_id.to_hex())),
            ("target_name", JsonValue::from(self.target_name.as_str())),
            ("target_id", JsonValue::Str(self.target_id.to_hex())),
            ("memory_mode", JsonValue::from(self.memory_mode.as_str())),
            ("plan_kind", JsonValue::from(self.plan_kind.as_str())),
            (
                "profile_export_mode",
                JsonValue::from(self.profile_export_mode.as_str()),
            ),
            (
                "approved_profile_digest",
                self.approved_profile_digest
                    .map_or(JsonValue::Null, |d| JsonValue::Str(d.to_hex())),
            ),
            ("max_budget_units", JsonValue::Uint(self.max_budget_units)),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, FleetError> {
        if let Some(entries) = val.as_object() {
            for (k, _) in entries {
                if k.contains("profile")
                    && k != "profile_export_mode"
                    && k != "approved_profile_digest"
                {
                    return Err(FleetError::ProfilePrivacyViolation(format!(
                        "disallowed raw/unapproved profile field '{k}' in lease scope"
                    )));
                }
            }
        }
        check_allowed_keys(
            val,
            &[
                "behavior_id",
                "deploy_id",
                "spec_digest",
                "core_kernel_id",
                "generation_id",
                "target_name",
                "target_id",
                "memory_mode",
                "plan_kind",
                "profile_export_mode",
                "approved_profile_digest",
                "max_budget_units",
            ],
            "lease scope",
        )
        .map_err(FleetError::LeaseFormat)?;

        let mode_raw = val
            .req_str("profile_export_mode")
            .map_err(FleetError::LeaseFormat)?;
        let profile_export_mode = ProfileExportMode::parse(mode_raw)?;
        let scope = Self {
            behavior_id: BehaviorId::new(
                req_digest(val, "behavior_id").map_err(FleetError::LeaseFormat)?,
            ),
            deploy_id: opt_digest(val, "deploy_id")
                .map_err(FleetError::LeaseFormat)?
                .map(DeployId::new),
            spec_digest: req_digest(val, "spec_digest").map_err(FleetError::LeaseFormat)?,
            core_kernel_id: CoreKernelId::new(
                req_digest(val, "core_kernel_id").map_err(FleetError::LeaseFormat)?,
            ),
            generation_id: req_digest(val, "generation_id").map_err(FleetError::LeaseFormat)?,
            target_name: val
                .req_str("target_name")
                .map_err(FleetError::LeaseFormat)?
                .to_string(),
            target_id: TargetId::new(
                req_digest(val, "target_id").map_err(FleetError::LeaseFormat)?,
            ),
            memory_mode: MemoryMode::parse(
                val.req_str("memory_mode")
                    .map_err(FleetError::LeaseFormat)?,
            )
            .map_err(FleetError::LeaseFormat)?,
            plan_kind: val
                .req_str("plan_kind")
                .map_err(FleetError::LeaseFormat)?
                .to_string(),
            profile_export_mode,
            approved_profile_digest: opt_digest(val, "approved_profile_digest")
                .map_err(FleetError::LeaseFormat)?,
            max_budget_units: val
                .req_u64("max_budget_units")
                .map_err(FleetError::LeaseFormat)?,
        };
        scope.validate()?;
        Ok(scope)
    }
}

/// Multi-axis credit and resource reservation charged against the fleet global allowance
/// BEFORE lease dispatch.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CreditReservation {
    pub compute_units: u64,
    pub verification_credits: u64,
    pub max_wall_ms: u64,
    pub max_memory_kib: u64,
    pub max_output_bytes: u64,
    pub max_retries: u32,
}

impl CreditReservation {
    pub fn validate(&self) -> Result<(), FleetError> {
        if self.compute_units == 0
            || self.verification_credits == 0
            || self.max_wall_ms == 0
            || self.max_memory_kib == 0
            || self.max_output_bytes == 0
        {
            return Err(FleetError::LeaseFormat(
                "quota_reservation compute/verification/wall/memory/output bounds must all be >= 1"
                    .into(),
            ));
        }
        Ok(())
    }

    pub fn hash_into(&self, h: &mut Hasher) {
        h.update(&self.compute_units.to_le_bytes());
        h.update(&self.verification_credits.to_le_bytes());
        h.update(&self.max_wall_ms.to_le_bytes());
        h.update(&self.max_memory_kib.to_le_bytes());
        h.update(&self.max_output_bytes.to_le_bytes());
        h.update(&self.max_retries.to_le_bytes());
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("compute_units", JsonValue::Uint(self.compute_units)),
            (
                "verification_credits",
                JsonValue::Uint(self.verification_credits),
            ),
            ("max_wall_ms", JsonValue::Uint(self.max_wall_ms)),
            ("max_memory_kib", JsonValue::Uint(self.max_memory_kib)),
            ("max_output_bytes", JsonValue::Uint(self.max_output_bytes)),
            ("max_retries", JsonValue::Uint(u64::from(self.max_retries))),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, FleetError> {
        check_allowed_keys(
            val,
            &[
                "compute_units",
                "verification_credits",
                "max_wall_ms",
                "max_memory_kib",
                "max_output_bytes",
                "max_retries",
            ],
            "quota_reservation",
        )
        .map_err(FleetError::LeaseFormat)?;
        let res = Self {
            compute_units: val
                .req_u64("compute_units")
                .map_err(FleetError::LeaseFormat)?,
            verification_credits: val
                .req_u64("verification_credits")
                .map_err(FleetError::LeaseFormat)?,
            max_wall_ms: val
                .req_u64("max_wall_ms")
                .map_err(FleetError::LeaseFormat)?,
            max_memory_kib: val
                .req_u64("max_memory_kib")
                .map_err(FleetError::LeaseFormat)?,
            max_output_bytes: val
                .req_u64("max_output_bytes")
                .map_err(FleetError::LeaseFormat)?,
            max_retries: req_u32(val, "max_retries").map_err(FleetError::LeaseFormat)?,
        };
        res.validate()?;
        Ok(res)
    }
}

/// Expiring, fenced, strictly disjoint search-range lease issued by a private fleet
/// coordinator. Grants ZERO activation, installation, store-write, or grant-widening rights.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SearchRangeLease {
    pub schema_version: u64,
    pub lease_id: String,
    pub owner_id: String,
    pub worker_id: String,
    pub behavior_id: BehaviorId,
    pub generation_id: Digest,
    pub target_name: String,
    pub range_start: u64,
    pub range_end: u64,
    pub seed: u64,
    pub scope_digest: Digest,
    pub quota_reservation: CreditReservation,
    pub issued_at_unix: u64,
    pub expires_at_unix: u64,
    pub fencing_epoch: u64,
    pub content_digest: Digest,
}

/// Arguments for constructing a new [`SearchRangeLease`] with automatically computed
/// domain-separated `content_digest`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NewLeaseParams {
    pub lease_id: String,
    pub owner_id: String,
    pub worker_id: String,
    pub behavior_id: BehaviorId,
    pub generation_id: Digest,
    pub target_name: String,
    pub range_start: u64,
    pub range_end: u64,
    pub seed: u64,
    pub scope_digest: Digest,
    pub quota_reservation: CreditReservation,
    pub issued_at_unix: u64,
    pub expires_at_unix: u64,
    pub fencing_epoch: u64,
}

impl SearchRangeLease {
    pub fn build(params: NewLeaseParams) -> Result<Self, FleetError> {
        let mut lease = Self {
            schema_version: SEARCH_RANGE_LEASE_SCHEMA_VERSION,
            lease_id: params.lease_id,
            owner_id: params.owner_id,
            worker_id: params.worker_id,
            behavior_id: params.behavior_id,
            generation_id: params.generation_id,
            target_name: params.target_name,
            range_start: params.range_start,
            range_end: params.range_end,
            seed: params.seed,
            scope_digest: params.scope_digest,
            quota_reservation: params.quota_reservation,
            issued_at_unix: params.issued_at_unix,
            expires_at_unix: params.expires_at_unix,
            fencing_epoch: params.fencing_epoch,
            content_digest: Digest::from_bytes([0u8; 32]),
        };
        lease.validate_fields()?;
        lease.content_digest = lease.compute_content_digest();
        Ok(lease)
    }

    fn validate_fields(&self) -> Result<(), FleetError> {
        if self.schema_version != SEARCH_RANGE_LEASE_SCHEMA_VERSION {
            return Err(FleetError::LeaseFormat(format!(
                "unsupported search range lease schema_version {} (expected {SEARCH_RANGE_LEASE_SCHEMA_VERSION})",
                self.schema_version
            )));
        }
        validate_fleet_id(&self.lease_id, "lease_id").map_err(FleetError::LeaseFormat)?;
        validate_fleet_id(&self.owner_id, "owner_id").map_err(FleetError::LeaseFormat)?;
        validate_fleet_id(&self.worker_id, "worker_id").map_err(FleetError::LeaseFormat)?;
        if self.target_name.is_empty() || self.target_name != self.target_name.trim() {
            return Err(FleetError::LeaseFormat(format!(
                "target_name '{}' must not contain leading/trailing whitespace",
                self.target_name
            )));
        }
        let desc = TargetDescriptor::for_registered_target(&self.target_name)
            .map_err(FleetError::LeaseFormat)?;
        desc.validate_registered_target()
            .map_err(FleetError::LeaseFormat)?;
        if self.range_start >= self.range_end {
            return Err(FleetError::LeaseFormat(format!(
                "invalid half-open range [{}, {}): range_start must be strictly less than range_end",
                self.range_start, self.range_end
            )));
        }
        let span = self.range_end - self.range_start;
        if span > MAX_LEASE_RANGE_SPAN {
            return Err(FleetError::LeaseFormat(format!(
                "range span {span} exceeds maximum {MAX_LEASE_RANGE_SPAN}"
            )));
        }
        self.quota_reservation.validate()?;
        if self.expires_at_unix <= self.issued_at_unix {
            return Err(FleetError::LeaseFormat(format!(
                "expires_at_unix ({}) must be strictly greater than issued_at_unix ({})",
                self.expires_at_unix, self.issued_at_unix
            )));
        }
        let ttl = self.expires_at_unix - self.issued_at_unix;
        if ttl > MAX_LEASE_TTL_SECS {
            return Err(FleetError::LeaseFormat(format!(
                "lease TTL {ttl}s exceeds maximum {MAX_LEASE_TTL_SECS}s"
            )));
        }
        if self.fencing_epoch == 0 {
            return Err(FleetError::LeaseFormat(
                "fencing_epoch must be >= 1 (0 is reserved as unfenced)".into(),
            ));
        }
        Ok(())
    }

    /// Computes the canonical domain-separated digest covering every authoritative lease field.
    pub fn compute_content_digest(&self) -> Digest {
        let mut h = Hasher::new();
        h.update_domain(SEARCH_RANGE_LEASE_DOMAIN);
        h.update(&self.schema_version.to_le_bytes());
        h.update_len_prefixed(self.lease_id.as_bytes());
        h.update_len_prefixed(self.owner_id.as_bytes());
        h.update_len_prefixed(self.worker_id.as_bytes());
        h.update(self.behavior_id.as_bytes());
        h.update(self.generation_id.as_bytes());
        h.update_len_prefixed(self.target_name.as_bytes());
        h.update(&self.range_start.to_le_bytes());
        h.update(&self.range_end.to_le_bytes());
        h.update(&self.seed.to_le_bytes());
        h.update(self.scope_digest.as_bytes());
        self.quota_reservation.hash_into(&mut h);
        h.update(&self.issued_at_unix.to_le_bytes());
        h.update(&self.expires_at_unix.to_le_bytes());
        h.update(&self.fencing_epoch.to_le_bytes());
        h.finalize()
    }

    pub fn validate(&self) -> Result<(), FleetError> {
        self.validate_fields()?;
        let expected = self.compute_content_digest();
        if self.content_digest != expected {
            return Err(FleetError::LeaseFormat(format!(
                "lease content_digest mismatch: expected {expected}, found {}",
                self.content_digest
            )));
        }
        Ok(())
    }

    pub const fn range_len(&self) -> u64 {
        self.range_end.saturating_sub(self.range_start)
    }

    /// Returns `true` iff this lease is expired at `now_unix` (`[issued_at_unix, expires_at_unix)`).
    pub const fn is_expired_at(&self, now_unix: u64) -> bool {
        now_unix >= self.expires_at_unix
    }

    /// Returns `true` iff `[range_start, range_end)` overlaps another range `[other_start, other_end)`.
    pub const fn overlaps_range(&self, other_start: u64, other_end: u64) -> bool {
        self.range_start < other_end && other_start < self.range_end
    }

    pub fn partition_key(&self) -> RangePartitionKey {
        RangePartitionKey {
            behavior_id: self.behavior_id,
            generation_id: self.generation_id,
            target_name: self.target_name.clone(),
        }
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "schema_kind",
                JsonValue::from(SEARCH_RANGE_LEASE_SCHEMA_KIND),
            ),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("lease_id", JsonValue::from(self.lease_id.as_str())),
            ("owner_id", JsonValue::from(self.owner_id.as_str())),
            ("worker_id", JsonValue::from(self.worker_id.as_str())),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            ("generation_id", JsonValue::Str(self.generation_id.to_hex())),
            ("target_name", JsonValue::from(self.target_name.as_str())),
            ("range_start", JsonValue::Uint(self.range_start)),
            ("range_end", JsonValue::Uint(self.range_end)),
            ("seed", JsonValue::Uint(self.seed)),
            ("scope_digest", JsonValue::Str(self.scope_digest.to_hex())),
            ("quota_reservation", self.quota_reservation.to_json()),
            ("issued_at_unix", JsonValue::Uint(self.issued_at_unix)),
            ("expires_at_unix", JsonValue::Uint(self.expires_at_unix)),
            ("fencing_epoch", JsonValue::Uint(self.fencing_epoch)),
            (
                "content_digest",
                JsonValue::Str(self.content_digest.to_hex()),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, FleetError> {
        if let Some(entries) = val.as_object() {
            for (k, _) in entries {
                if FORBIDDEN_AUTHORITY_KEYS.contains(&k.as_str()) {
                    return Err(FleetError::CoordinatorAuthorityViolation(format!(
                        "forbidden authority/privacy field '{k}' in search range lease"
                    )));
                }
            }
        }
        check_allowed_keys(
            val,
            &[
                "schema_kind",
                "schema_version",
                "lease_id",
                "owner_id",
                "worker_id",
                "behavior_id",
                "generation_id",
                "target_name",
                "range_start",
                "range_end",
                "seed",
                "scope_digest",
                "quota_reservation",
                "issued_at_unix",
                "expires_at_unix",
                "fencing_epoch",
                "content_digest",
            ],
            "search range lease",
        )
        .map_err(FleetError::LeaseFormat)?;

        let kind = val
            .req_str("schema_kind")
            .map_err(FleetError::LeaseFormat)?;
        if kind != SEARCH_RANGE_LEASE_SCHEMA_KIND {
            return Err(FleetError::LeaseFormat(format!(
                "unexpected lease schema_kind '{kind}' (expected '{SEARCH_RANGE_LEASE_SCHEMA_KIND}')"
            )));
        }

        let lease = Self {
            schema_version: val
                .req_u64("schema_version")
                .map_err(FleetError::LeaseFormat)?,
            lease_id: val
                .req_str("lease_id")
                .map_err(FleetError::LeaseFormat)?
                .to_string(),
            owner_id: val
                .req_str("owner_id")
                .map_err(FleetError::LeaseFormat)?
                .to_string(),
            worker_id: val
                .req_str("worker_id")
                .map_err(FleetError::LeaseFormat)?
                .to_string(),
            behavior_id: BehaviorId::new(
                req_digest(val, "behavior_id").map_err(FleetError::LeaseFormat)?,
            ),
            generation_id: req_digest(val, "generation_id").map_err(FleetError::LeaseFormat)?,
            target_name: val
                .req_str("target_name")
                .map_err(FleetError::LeaseFormat)?
                .to_string(),
            range_start: val
                .req_u64("range_start")
                .map_err(FleetError::LeaseFormat)?,
            range_end: val.req_u64("range_end").map_err(FleetError::LeaseFormat)?,
            seed: val.req_u64("seed").map_err(FleetError::LeaseFormat)?,
            scope_digest: req_digest(val, "scope_digest").map_err(FleetError::LeaseFormat)?,
            quota_reservation: CreditReservation::from_json(
                val.req_object("quota_reservation")
                    .map_err(FleetError::LeaseFormat)?,
            )?,
            issued_at_unix: val
                .req_u64("issued_at_unix")
                .map_err(FleetError::LeaseFormat)?,
            expires_at_unix: val
                .req_u64("expires_at_unix")
                .map_err(FleetError::LeaseFormat)?,
            fencing_epoch: val
                .req_u64("fencing_epoch")
                .map_err(FleetError::LeaseFormat)?,
            content_digest: req_digest(val, "content_digest").map_err(FleetError::LeaseFormat)?,
        };
        lease.validate()?;
        Ok(lease)
    }
}

/// Partitioning domain key within which active leases MUST be strictly disjoint.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RangePartitionKey {
    pub behavior_id: BehaviorId,
    pub generation_id: Digest,
    pub target_name: String,
}

impl RangePartitionKey {
    pub fn canonical_key_str(&self) -> String {
        format!(
            "{}:{}:{}",
            self.behavior_id.to_hex(),
            self.generation_id.to_hex(),
            self.target_name
        )
    }

    pub fn parse_canonical(raw: &str) -> Result<Self, FleetError> {
        let mut parts = raw.splitn(3, ':');
        let b_hex = parts.next().ok_or_else(|| {
            FleetError::CorruptState("missing behavior_id in partition key".into())
        })?;
        let g_hex = parts.next().ok_or_else(|| {
            FleetError::CorruptState("missing generation_id in partition key".into())
        })?;
        let target = parts.next().ok_or_else(|| {
            FleetError::CorruptState("missing target_name in partition key".into())
        })?;
        Ok(Self {
            behavior_id: BehaviorId::new(
                Digest::from_hex(b_hex).map_err(|e| FleetError::CorruptState(e.to_string()))?,
            ),
            generation_id: Digest::from_hex(g_hex)
                .map_err(|e| FleetError::CorruptState(e.to_string()))?,
            target_name: target.to_string(),
        })
    }
}

/// Lifecycle state of a tracked lease inside the coordinator ledger.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LeaseLifecycle {
    Active {
        dispatched_at_unix: u64,
    },
    Reconciled {
        actual_compute_units: u64,
        actual_verification_credits: u64,
        refunded_compute_units: u64,
        refunded_verification_credits: u64,
        settled_at_unix: u64,
        result_digest: Option<ProposalContentDigest>,
    },
    /// Unsettled lease expired/partitioned: 100% of reserved credit is permanently charged
    /// (ZERO unsettled credit reissued!), and the lease's fencing_epoch is permanently fenced.
    TimedOutConservativelyCharged {
        charged_compute_units: u64,
        charged_verification_credits: u64,
        reconciled_at_unix: u64,
        retry_count: u32,
        reissued_as_lease_id: Option<String>,
    },
}

impl LeaseLifecycle {
    pub const fn is_active(&self) -> bool {
        matches!(self, Self::Active { .. })
    }

    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::Active { dispatched_at_unix } => JsonValue::object(vec![
                ("state", JsonValue::from("active")),
                ("dispatched_at_unix", JsonValue::Uint(*dispatched_at_unix)),
            ]),
            Self::Reconciled {
                actual_compute_units,
                actual_verification_credits,
                refunded_compute_units,
                refunded_verification_credits,
                settled_at_unix,
                result_digest,
            } => JsonValue::object(vec![
                ("state", JsonValue::from("reconciled")),
                (
                    "actual_compute_units",
                    JsonValue::Uint(*actual_compute_units),
                ),
                (
                    "actual_verification_credits",
                    JsonValue::Uint(*actual_verification_credits),
                ),
                (
                    "refunded_compute_units",
                    JsonValue::Uint(*refunded_compute_units),
                ),
                (
                    "refunded_verification_credits",
                    JsonValue::Uint(*refunded_verification_credits),
                ),
                ("settled_at_unix", JsonValue::Uint(*settled_at_unix)),
                (
                    "result_digest",
                    result_digest.map_or(JsonValue::Null, |d| JsonValue::Str(d.to_hex())),
                ),
            ]),
            Self::TimedOutConservativelyCharged {
                charged_compute_units,
                charged_verification_credits,
                reconciled_at_unix,
                retry_count,
                reissued_as_lease_id,
            } => JsonValue::object(vec![
                ("state", JsonValue::from("timed_out_conservatively_charged")),
                (
                    "charged_compute_units",
                    JsonValue::Uint(*charged_compute_units),
                ),
                (
                    "charged_verification_credits",
                    JsonValue::Uint(*charged_verification_credits),
                ),
                ("reconciled_at_unix", JsonValue::Uint(*reconciled_at_unix)),
                ("retry_count", JsonValue::Uint(u64::from(*retry_count))),
                (
                    "reissued_as_lease_id",
                    reissued_as_lease_id
                        .as_deref()
                        .map_or(JsonValue::Null, JsonValue::from),
                ),
            ]),
        }
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, FleetError> {
        match val.req_str("state").map_err(FleetError::CorruptState)? {
            "active" => Ok(Self::Active {
                dispatched_at_unix: val
                    .req_u64("dispatched_at_unix")
                    .map_err(FleetError::CorruptState)?,
            }),
            "reconciled" => Ok(Self::Reconciled {
                actual_compute_units: val
                    .req_u64("actual_compute_units")
                    .map_err(FleetError::CorruptState)?,
                actual_verification_credits: val
                    .req_u64("actual_verification_credits")
                    .map_err(FleetError::CorruptState)?,
                refunded_compute_units: val
                    .req_u64("refunded_compute_units")
                    .map_err(FleetError::CorruptState)?,
                refunded_verification_credits: val
                    .req_u64("refunded_verification_credits")
                    .map_err(FleetError::CorruptState)?,
                settled_at_unix: val
                    .req_u64("settled_at_unix")
                    .map_err(FleetError::CorruptState)?,
                result_digest: opt_digest(val, "result_digest")
                    .map_err(FleetError::CorruptState)?
                    .map(ProposalContentDigest::new),
            }),
            "timed_out_conservatively_charged" => {
                let reissued_as_lease_id = match val.get("reissued_as_lease_id") {
                    None | Some(JsonValue::Null) => None,
                    Some(JsonValue::Str(s)) => Some(s.clone()),
                    Some(_) => {
                        return Err(FleetError::CorruptState(
                            "reissued_as_lease_id must be string or null".into(),
                        ));
                    }
                };
                Ok(Self::TimedOutConservativelyCharged {
                    charged_compute_units: val
                        .req_u64("charged_compute_units")
                        .map_err(FleetError::CorruptState)?,
                    charged_verification_credits: val
                        .req_u64("charged_verification_credits")
                        .map_err(FleetError::CorruptState)?,
                    reconciled_at_unix: val
                        .req_u64("reconciled_at_unix")
                        .map_err(FleetError::CorruptState)?,
                    retry_count: req_u32(val, "retry_count").map_err(FleetError::CorruptState)?,
                    reissued_as_lease_id,
                })
            }
            other => Err(FleetError::CorruptState(format!(
                "unknown lease lifecycle state '{other}'"
            ))),
        }
    }
}

/// Persisted ledger record combining a [`SearchRangeLease`], its validated [`LeaseScope`],
/// and its current [`LeaseLifecycle`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeaseRecord {
    pub lease: SearchRangeLease,
    pub scope: LeaseScope,
    pub lifecycle: LeaseLifecycle,
    pub retry_attempt: u32,
}

impl LeaseRecord {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("lease", self.lease.to_json()),
            ("scope", self.scope.to_json()),
            ("lifecycle", self.lifecycle.to_json()),
            (
                "retry_attempt",
                JsonValue::Uint(u64::from(self.retry_attempt)),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, FleetError> {
        let lease = SearchRangeLease::from_json(
            val.req_object("lease").map_err(FleetError::CorruptState)?,
        )?;
        let scope =
            LeaseScope::from_json(val.req_object("scope").map_err(FleetError::CorruptState)?)?;
        let expected_scope_digest = scope.scope_digest()?;
        if lease.scope_digest != expected_scope_digest {
            return Err(FleetError::CorruptState(format!(
                "persisted lease '{}' scope_digest {} != computed {}",
                lease.lease_id, lease.scope_digest, expected_scope_digest
            )));
        }
        let lifecycle = LeaseLifecycle::from_json(
            val.req_object("lifecycle")
                .map_err(FleetError::CorruptState)?,
        )?;
        let retry_attempt = req_u32(val, "retry_attempt").map_err(FleetError::CorruptState)?;
        Ok(Self {
            lease,
            scope,
            lifecycle,
            retry_attempt,
        })
    }
}

/// Deterministic disjoint range allocator tracking high-water cursors per partition key
/// and enforcing strict non-overlap against all active leases.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RangePartitioner {
    next_cursor_by_key: BTreeMap<RangePartitionKey, u64>,
}

impl RangePartitioner {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn cursor_for(&self, key: &RangePartitionKey) -> u64 {
        self.next_cursor_by_key.get(key).copied().unwrap_or(0)
    }

    /// Allocates the next strictly disjoint half-open range `[start, end)` of width `width`,
    /// cleanly advancing past any active overlapping intervals before updating the cursor.
    pub fn allocate_next_disjoint(
        &mut self,
        key: &RangePartitionKey,
        width: u64,
        active_leases: &BTreeMap<String, LeaseRecord>,
    ) -> Result<(u64, u64), FleetError> {
        if width == 0 || width > MAX_LEASE_RANGE_SPAN {
            return Err(FleetError::LeaseFormat(format!(
                "requested range width {width} outside valid range 1..={MAX_LEASE_RANGE_SPAN}"
            )));
        }
        let mut active_intervals: Vec<(u64, u64)> = active_leases
            .values()
            .filter(|rec| rec.lifecycle.is_active() && rec.lease.partition_key() == *key)
            .map(|rec| (rec.lease.range_start, rec.lease.range_end))
            .collect();
        active_intervals.sort_unstable();

        let mut start = self.cursor_for(key);
        for (iv_start, iv_end) in active_intervals {
            let end = start.checked_add(width).ok_or_else(|| {
                FleetError::LeaseFormat("search range cursor overflowed u64".into())
            })?;
            if iv_end <= start {
                continue;
            }
            if iv_start >= end {
                break;
            }
            start = iv_end;
        }
        let end = start
            .checked_add(width)
            .ok_or_else(|| FleetError::LeaseFormat("search range cursor overflowed u64".into()))?;
        Self::verify_disjoint_from_active(key, start, end, active_leases)?;
        self.next_cursor_by_key.insert(key.clone(), end);
        Ok((start, end))
    }

    /// Verifies an explicit range `[start, end)` is strictly disjoint from all currently
    /// active leases for `key`. Only advances the sequential cursor when `start == cur` so
    /// arbitrary high explicit ranges (e.g. `u64::MAX`) can never poison auto-partitioning.
    pub fn reserve_explicit_disjoint(
        &mut self,
        key: &RangePartitionKey,
        start: u64,
        end: u64,
        active_leases: &BTreeMap<String, LeaseRecord>,
    ) -> Result<(), FleetError> {
        if start >= end || end - start > MAX_LEASE_RANGE_SPAN {
            return Err(FleetError::LeaseFormat(format!(
                "explicit range [{start}, {end}) invalid or exceeds {MAX_LEASE_RANGE_SPAN}"
            )));
        }
        Self::verify_disjoint_from_active(key, start, end, active_leases)?;
        let cur = self.cursor_for(key);
        if start == cur {
            self.next_cursor_by_key.insert(key.clone(), end);
        }
        Ok(())
    }

    pub fn verify_disjoint_from_active(
        key: &RangePartitionKey,
        start: u64,
        end: u64,
        active_leases: &BTreeMap<String, LeaseRecord>,
    ) -> Result<(), FleetError> {
        for rec in active_leases.values() {
            if !rec.lifecycle.is_active() {
                continue;
            }
            if rec.lease.partition_key() == *key && rec.lease.overlaps_range(start, end) {
                return Err(FleetError::LeaseOverlap {
                    requested_start: start,
                    requested_end: end,
                    existing_lease_id: rec.lease.lease_id.clone(),
                    existing_start: rec.lease.range_start,
                    existing_end: rec.lease.range_end,
                });
            }
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let entries = self
            .next_cursor_by_key
            .iter()
            .map(|(k, &v)| (k.canonical_key_str(), JsonValue::Uint(v)))
            .collect();
        JsonValue::Object(entries)
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, FleetError> {
        let obj = val
            .as_object()
            .ok_or_else(|| FleetError::CorruptState("partition_cursors must be object".into()))?;
        let mut next_cursor_by_key = BTreeMap::new();
        for (k, v) in obj {
            let key = RangePartitionKey::parse_canonical(k)?;
            let cursor = v
                .as_u64()
                .ok_or_else(|| FleetError::CorruptState(format!("cursor for '{k}' must be u64")))?;
            next_cursor_by_key.insert(key, cursor);
        }
        Ok(Self { next_cursor_by_key })
    }
}
