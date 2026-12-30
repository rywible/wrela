//! Versioned, deterministic offline proposal format (`OfflineProposal` v1),
//! producer-independent direct submission boundary, strict type-level separation between
//! [`UnverifiedScreenRecord`] and [`AdmittedCandidateRef`], and the [`ProducerAdapter`] trait.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::str::FromStr;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use wrela_admit::cas::{
    AdmissionReceipt, CasStore, CostBound, CostVec, ExecutionPlanId, MemoryMode, NicheKey,
    ReceiptKind, SUPPORTED_EXEC_PLAN_KINDS, TargetDescriptor, TargetId,
};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, DigestParseError, Hasher, sha256};

use crate::bridge::{to_admit_behavior_id, to_admit_deploy_id, to_admit_digest};
use crate::search::SearchError;

pub const OFFLINE_PROPOSAL_SCHEMA_KIND: &str = "wrela.search.offline_proposal";
pub const OFFLINE_PROPOSAL_SCHEMA_VERSION: u64 = 1;
pub const OFFLINE_PROPOSAL_CONTENT_DOMAIN: &str = "wrela.search.proposal.content.v1";
pub const OFFLINE_PROPOSAL_ENVELOPE_DOMAIN: &str = "wrela.search.proposal.envelope.v1";
pub const PINNED_CONTRACT_DOMAIN: &str = "wrela.search.pinned_contract.v1";
pub const PROFILE_SNAPSHOT_DOMAIN: &str = "wrela.search.profile_snapshot.v1";

pub const KNOWLEDGE_CLASS_EXPERIMENTAL: &str = "experimental_unverified";
pub const KNOWLEDGE_CLASS_VERIFIED: &str = "verified_cas_admitted";
pub const UNVERIFIED_SCREEN_RECORD_TYPE: &str = "wrela.search.unverified_screen_record";
pub const ADMITTED_CANDIDATE_REF_TYPE: &str = "wrela.search.admitted_candidate_ref";

pub const MAX_PROPOSAL_JSON_BYTES: usize = 1024 * 1024;
pub const MAX_PROPOSAL_PROOF_BYTES: u64 = 64 * 1024 * 1024;
pub const MAX_PROPOSAL_DEPENDENCIES: usize = 256;
pub const MAX_IDENTIFIER_LEN: usize = 128;
pub const MAX_PROFILE_BUCKETS: usize = 256;

/// Branded content digest of an [`OfflineProposal`], strictly excluding non-authoritative
/// producer attribution, queue metadata, and search transcripts.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProposalContentDigest(pub Digest);

impl ProposalContentDigest {
    pub const fn new(digest: Digest) -> Self {
        Self(digest)
    }

    pub const fn digest(self) -> Digest {
        self.0
    }

    pub fn to_hex(self) -> String {
        self.0.to_hex()
    }

    pub fn from_hex(hex: &str) -> Result<Self, DigestParseError> {
        Digest::from_hex(hex).map(Self)
    }
}

impl fmt::Display for ProposalContentDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl fmt::Debug for ProposalContentDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ProposalContentDigest({})", self.0.to_hex())
    }
}

impl FromStr for ProposalContentDigest {
    type Err = DigestParseError;
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::from_hex(s)
    }
}

/// Validation error for bounded non-authoritative attribution strings.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProducerAttributionError(pub String);

impl fmt::Display for ProducerAttributionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for ProducerAttributionError {}

pub(crate) fn validate_bounded_ascii_id(value: &str, label: &str) -> Result<(), String> {
    if value.is_empty() || value.len() > MAX_IDENTIFIER_LEN {
        return Err(format!(
            "{label} length {} outside valid range 1..={MAX_IDENTIFIER_LEN}",
            value.len()
        ));
    }
    if !value
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b':' | b'/'))
    {
        return Err(format!(
            "{label} '{value}' contains disallowed non-identifier characters"
        ));
    }
    Ok(())
}

fn check_allowed_object_keys(val: &JsonValue, allowed: &[&str], ctx: &str) -> Result<(), String> {
    let entries = val
        .as_object()
        .ok_or_else(|| format!("{ctx} must be a JSON object"))?;
    for (k, _) in entries {
        if !allowed.contains(&k.as_str()) {
            return Err(format!("unknown field '{k}' in {ctx} (fail-closed)"));
        }
    }
    Ok(())
}

fn req_digest_field(val: &JsonValue, key: &str) -> Result<Digest, String> {
    let s = val.req_str(key)?;
    Digest::from_hex(s).map_err(|e| format!("invalid digest field '{key}': {e}"))
}

fn opt_digest_field(val: &JsonValue, key: &str) -> Result<Option<Digest>, String> {
    match val.get(key) {
        None | Some(JsonValue::Null) => Ok(None),
        Some(JsonValue::Str(s)) => Digest::from_hex(s)
            .map(Some)
            .map_err(|e| format!("invalid optional digest field '{key}': {e}")),
        Some(_) => Err(format!("field '{key}' must be a hex string or null")),
    }
}

fn opt_str_field(val: &JsonValue, key: &str) -> Result<Option<String>, String> {
    match val.get(key) {
        None | Some(JsonValue::Null) => Ok(None),
        Some(JsonValue::Str(s)) => Ok(Some(s.clone())),
        Some(_) => Err(format!("field '{key}' must be a string or null")),
    }
}

/// Typed dependency kind required to check or execute an [`OfflineProposal`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DependencyKind {
    SpecStdlib,
    ProoflibModule,
    TargetConeModule,
    ComponentRealization,
    ChallengeArtifact,
    AdapterArtifact,
}

impl DependencyKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SpecStdlib => "spec_stdlib",
            Self::ProoflibModule => "prooflib_module",
            Self::TargetConeModule => "target_cone_module",
            Self::ComponentRealization => "component_realization",
            Self::ChallengeArtifact => "challenge_artifact",
            Self::AdapterArtifact => "adapter_artifact",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim() {
            "spec_stdlib" => Ok(Self::SpecStdlib),
            "prooflib_module" => Ok(Self::ProoflibModule),
            "target_cone_module" => Ok(Self::TargetConeModule),
            "component_realization" => Ok(Self::ComponentRealization),
            "challenge_artifact" => Ok(Self::ChallengeArtifact),
            "adapter_artifact" => Ok(Self::AdapterArtifact),
            other => Err(format!("unsupported dependency kind '{other}'")),
        }
    }
}

/// Content-addressed required dependency bound inside an [`OfflineProposal`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProposalDependency {
    pub kind: DependencyKind,
    pub name: String,
    pub digest: Digest,
}

impl ProposalDependency {
    pub fn validate(&self) -> Result<(), String> {
        validate_bounded_ascii_id(&self.name, "dependency name")
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("kind", JsonValue::from(self.kind.as_str())),
            ("name", JsonValue::from(self.name.as_str())),
            ("digest", JsonValue::Str(self.digest.to_hex())),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        check_allowed_object_keys(val, &["kind", "name", "digest"], "proposal dependency")?;
        let dep = Self {
            kind: DependencyKind::parse(val.req_str("kind")?)?,
            name: val.req_str("name")?.to_string(),
            digest: req_digest_field(val, "digest")?,
        };
        dep.validate()?;
        Ok(dep)
    }
}

/// Checked evidence route used by an [`OfflineProposal`].
///
/// Producer independence: any producer (human, compiler, external agent, recursive miner)
/// targeting one of these existing checked routes requires zero admission rule changes.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum EvidenceRoute {
    DirectLeanRefinement {
        challenge_digest: Option<Digest>,
        solution_digest: Digest,
    },
    SharedIrLowering {
        ir_digest: Digest,
        lowering_proof_digest: Digest,
    },
    VerifiedCompilerCertificate {
        compiler_digest: Digest,
        proof_export_digest: Digest,
    },
    RefutationWitness {
        refutation_solution_digest: Digest,
    },
}

impl EvidenceRoute {
    pub const fn route_kind(&self) -> &'static str {
        match self {
            Self::DirectLeanRefinement { .. } => "direct_lean_refinement",
            Self::SharedIrLowering { .. } => "shared_ir_lowering",
            Self::VerifiedCompilerCertificate { .. } => "verified_compiler_certificate",
            Self::RefutationWitness { .. } => "refutation_witness",
        }
    }

    pub fn hash_into(&self, h: &mut Hasher) {
        h.update_len_prefixed(self.route_kind().as_bytes());
        match self {
            Self::DirectLeanRefinement {
                challenge_digest,
                solution_digest,
            } => {
                match challenge_digest {
                    Some(d) => {
                        h.update(&[1]);
                        h.update(d.as_bytes());
                    }
                    None => h.update(&[0]),
                }
                h.update(solution_digest.as_bytes());
            }
            Self::SharedIrLowering {
                ir_digest,
                lowering_proof_digest,
            } => {
                h.update(ir_digest.as_bytes());
                h.update(lowering_proof_digest.as_bytes());
            }
            Self::VerifiedCompilerCertificate {
                compiler_digest,
                proof_export_digest,
            } => {
                h.update(compiler_digest.as_bytes());
                h.update(proof_export_digest.as_bytes());
            }
            Self::RefutationWitness {
                refutation_solution_digest,
            } => {
                h.update(refutation_solution_digest.as_bytes());
            }
        }
    }

    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::DirectLeanRefinement {
                challenge_digest,
                solution_digest,
            } => JsonValue::object(vec![
                ("route", JsonValue::from(self.route_kind())),
                (
                    "challenge_digest",
                    challenge_digest.map_or(JsonValue::Null, |d| JsonValue::Str(d.to_hex())),
                ),
                ("solution_digest", JsonValue::Str(solution_digest.to_hex())),
            ]),
            Self::SharedIrLowering {
                ir_digest,
                lowering_proof_digest,
            } => JsonValue::object(vec![
                ("route", JsonValue::from(self.route_kind())),
                ("ir_digest", JsonValue::Str(ir_digest.to_hex())),
                (
                    "lowering_proof_digest",
                    JsonValue::Str(lowering_proof_digest.to_hex()),
                ),
            ]),
            Self::VerifiedCompilerCertificate {
                compiler_digest,
                proof_export_digest,
            } => JsonValue::object(vec![
                ("route", JsonValue::from(self.route_kind())),
                ("compiler_digest", JsonValue::Str(compiler_digest.to_hex())),
                (
                    "proof_export_digest",
                    JsonValue::Str(proof_export_digest.to_hex()),
                ),
            ]),
            Self::RefutationWitness {
                refutation_solution_digest,
            } => JsonValue::object(vec![
                ("route", JsonValue::from(self.route_kind())),
                (
                    "refutation_solution_digest",
                    JsonValue::Str(refutation_solution_digest.to_hex()),
                ),
            ]),
        }
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        let route = val.req_str("route")?;
        match route {
            "direct_lean_refinement" => {
                check_allowed_object_keys(
                    val,
                    &["route", "challenge_digest", "solution_digest"],
                    "evidence_route(direct_lean_refinement)",
                )?;
                Ok(Self::DirectLeanRefinement {
                    challenge_digest: opt_digest_field(val, "challenge_digest")?,
                    solution_digest: req_digest_field(val, "solution_digest")?,
                })
            }
            "shared_ir_lowering" => {
                check_allowed_object_keys(
                    val,
                    &["route", "ir_digest", "lowering_proof_digest"],
                    "evidence_route(shared_ir_lowering)",
                )?;
                Ok(Self::SharedIrLowering {
                    ir_digest: req_digest_field(val, "ir_digest")?,
                    lowering_proof_digest: req_digest_field(val, "lowering_proof_digest")?,
                })
            }
            "verified_compiler_certificate" => {
                check_allowed_object_keys(
                    val,
                    &["route", "compiler_digest", "proof_export_digest"],
                    "evidence_route(verified_compiler_certificate)",
                )?;
                Ok(Self::VerifiedCompilerCertificate {
                    compiler_digest: req_digest_field(val, "compiler_digest")?,
                    proof_export_digest: req_digest_field(val, "proof_export_digest")?,
                })
            }
            "refutation_witness" => {
                check_allowed_object_keys(
                    val,
                    &["route", "refutation_solution_digest"],
                    "evidence_route(refutation_witness)",
                )?;
                Ok(Self::RefutationWitness {
                    refutation_solution_digest: req_digest_field(
                        val,
                        "refutation_solution_digest",
                    )?,
                })
            }
            other => Err(format!("unsupported evidence route '{other}'")),
        }
    }
}

/// Strictly non-authoritative producer/queue attribution attached to an [`OfflineProposal`].
///
/// Producer independence invariant:
/// - NEVER required for direct offline submission.
/// - NEVER hashed into [`OfflineProposal::content_digest`].
/// - ALWAYS stripped before crossing into [`PureAdmissionRequest`] / Tier 0 admission.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProposalAttribution {
    pub producer_id: String,
    pub queue_job_id: Option<String>,
    pub search_transcript_digest: Option<Digest>,
}

impl ProposalAttribution {
    pub fn validate(&self) -> Result<(), ProducerAttributionError> {
        validate_bounded_ascii_id(&self.producer_id, "producer_id")
            .map_err(ProducerAttributionError)?;
        if let Some(ref jid) = self.queue_job_id {
            validate_bounded_ascii_id(jid, "queue_job_id").map_err(ProducerAttributionError)?;
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("producer_id", JsonValue::from(self.producer_id.as_str())),
            (
                "queue_job_id",
                self.queue_job_id
                    .as_deref()
                    .map_or(JsonValue::Null, JsonValue::from),
            ),
            (
                "search_transcript_digest",
                self.search_transcript_digest
                    .map_or(JsonValue::Null, |d| JsonValue::Str(d.to_hex())),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        check_allowed_object_keys(
            val,
            &["producer_id", "queue_job_id", "search_transcript_digest"],
            "proposal attribution",
        )?;
        let attr = Self {
            producer_id: val.req_str("producer_id")?.to_string(),
            queue_job_id: opt_str_field(val, "queue_job_id")?,
            search_transcript_digest: opt_digest_field(val, "search_transcript_digest")?,
        };
        attr.validate().map_err(|e| e.0)?;
        Ok(attr)
    }
}

/// Versioned, deterministic offline proposal format (`OfflineProposal` v1).
///
/// Binds the pinned goal (`behavior_id`, `deploy_id`, `spec_digest`), target (`target_name`,
/// `target_id`, `memory_mode`, `plan_kind`), exact candidate bytes and proof artifact digests,
/// required dependencies, and checked evidence route.
///
/// Optional `attribution` governs access/quotas/audit only and is excluded from
/// [`OfflineProposal::content_digest`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OfflineProposal {
    pub schema_version: u64,
    pub behavior_id: BehaviorId,
    pub deploy_id: Option<DeployId>,
    pub spec_digest: Digest,
    pub core_kernel_id: Option<CoreKernelId>,
    pub target_name: String,
    pub target_id: TargetId,
    pub memory_mode: MemoryMode,
    pub plan_kind: String,
    pub candidate_artifact_sha256: Digest,
    pub candidate_artifact_len: u64,
    pub proof_artifact_sha256: Digest,
    pub proof_artifact_len: u64,
    pub claimed_cost_bound: CostBound,
    pub dependencies: Vec<ProposalDependency>,
    pub evidence_route: EvidenceRoute,
    pub attribution: Option<ProposalAttribution>,
}

impl OfflineProposal {
    /// Returns a canonicalized sorted, deduplicated dependency list or rejects conflicting
    /// digests bound to the same `(kind, name)`.
    pub fn canonical_dependencies(&self) -> Result<Vec<ProposalDependency>, SearchError> {
        if self.dependencies.len() > MAX_PROPOSAL_DEPENDENCIES {
            return Err(SearchError::InvalidProposal(format!(
                "dependency count {} exceeds maximum {MAX_PROPOSAL_DEPENDENCIES}",
                self.dependencies.len()
            )));
        }
        let mut by_key: BTreeMap<(DependencyKind, String), Digest> = BTreeMap::new();
        for dep in &self.dependencies {
            dep.validate().map_err(SearchError::InvalidProposal)?;
            let key = (dep.kind, dep.name.clone());
            if let Some(&prev) = by_key.get(&key) {
                if prev != dep.digest {
                    return Err(SearchError::InvalidProposal(format!(
                        "conflicting dependency digests for ({}, '{}'): {} vs {}",
                        dep.kind.as_str(),
                        dep.name,
                        prev,
                        dep.digest
                    )));
                }
            } else {
                by_key.insert(key, dep.digest);
            }
        }
        Ok(by_key
            .into_iter()
            .map(|((kind, name), digest)| ProposalDependency { kind, name, digest })
            .collect())
    }

    /// Validates all structural, target, plan, bound, dependency, and evidence-route invariants.
    pub fn validate(&self) -> Result<(), SearchError> {
        if self.schema_version != OFFLINE_PROPOSAL_SCHEMA_VERSION {
            return Err(SearchError::InvalidProposal(format!(
                "unsupported offline proposal schema_version {} (expected {OFFLINE_PROPOSAL_SCHEMA_VERSION})",
                self.schema_version
            )));
        }
        if self.target_name.is_empty() || self.target_name != self.target_name.trim() {
            return Err(SearchError::InvalidProposal(format!(
                "target_name '{}' must not contain leading or trailing whitespace",
                self.target_name
            )));
        }
        let target_desc = TargetDescriptor::for_registered_target(&self.target_name)
            .map_err(SearchError::InvalidProposal)?;
        target_desc
            .validate_registered_target()
            .map_err(SearchError::InvalidProposal)?;
        let expected_tid = target_desc.target_id();
        if self.target_id != expected_tid {
            return Err(SearchError::InvalidProposal(format!(
                "target_id mismatch for '{}': expected {expected_tid}, found {}",
                self.target_name, self.target_id
            )));
        }
        if self.memory_mode != target_desc.memory_mode {
            return Err(SearchError::InvalidProposal(format!(
                "memory_mode mismatch for '{}': expected {}, found {}",
                self.target_name, target_desc.memory_mode, self.memory_mode
            )));
        }
        if !SUPPORTED_EXEC_PLAN_KINDS.contains(&self.plan_kind.as_str()) {
            return Err(SearchError::InvalidProposal(format!(
                "unsupported plan_kind '{}'",
                self.plan_kind
            )));
        }
        target_desc
            .validate_requested_plan_kind(Some(&self.plan_kind))
            .map_err(SearchError::InvalidProposal)?;
        if self.candidate_artifact_len == 0
            || self.candidate_artifact_len > target_desc.max_code_bytes
        {
            return Err(SearchError::InvalidProposal(format!(
                "candidate_artifact_len {} outside valid range 1..={} for target '{}'",
                self.candidate_artifact_len, target_desc.max_code_bytes, self.target_name
            )));
        }
        if self.proof_artifact_len == 0 || self.proof_artifact_len > MAX_PROPOSAL_PROOF_BYTES {
            return Err(SearchError::InvalidProposal(format!(
                "proof_artifact_len {} outside valid range 1..={MAX_PROPOSAL_PROOF_BYTES}",
                self.proof_artifact_len
            )));
        }
        if !self.claimed_cost_bound.is_valid() {
            return Err(SearchError::InvalidProposal(
                "claimed_cost_bound is invalid (lin_den must be >= 1)".into(),
            ));
        }
        let _ = self.canonical_dependencies()?;

        match self.evidence_route {
            EvidenceRoute::DirectLeanRefinement {
                solution_digest, ..
            } if solution_digest != self.proof_artifact_sha256 => {
                return Err(SearchError::InvalidProposal(format!(
                    "evidence_route.solution_digest ({solution_digest}) does not match proof_artifact_sha256 ({})",
                    self.proof_artifact_sha256
                )));
            }
            EvidenceRoute::SharedIrLowering {
                lowering_proof_digest,
                ..
            } if lowering_proof_digest != self.proof_artifact_sha256 => {
                return Err(SearchError::InvalidProposal(format!(
                    "evidence_route.lowering_proof_digest ({lowering_proof_digest}) does not match proof_artifact_sha256 ({})",
                    self.proof_artifact_sha256
                )));
            }
            EvidenceRoute::VerifiedCompilerCertificate {
                proof_export_digest,
                ..
            } if proof_export_digest != self.proof_artifact_sha256 => {
                return Err(SearchError::InvalidProposal(format!(
                    "evidence_route.proof_export_digest ({proof_export_digest}) does not match proof_artifact_sha256 ({})",
                    self.proof_artifact_sha256
                )));
            }
            EvidenceRoute::RefutationWitness {
                refutation_solution_digest,
            } if refutation_solution_digest != self.proof_artifact_sha256 => {
                return Err(SearchError::InvalidProposal(format!(
                    "evidence_route.refutation_solution_digest ({refutation_solution_digest}) does not match proof_artifact_sha256 ({})",
                    self.proof_artifact_sha256
                )));
            }
            _ => {}
        }

        if let Some(ref attr) = self.attribution {
            attr.validate()
                .map_err(|e| SearchError::InvalidProposal(e.0))?;
        }
        Ok(())
    }

    /// Computes the canonical, producer-independent content digest of this proposal.
    ///
    /// Strictly EXCLUDES `attribution` (`producer_id`, `queue_job_id`,
    /// `search_transcript_digest`) so identical proposals submitted offline or by different
    /// producers map to the exact same [`ProposalContentDigest`].
    pub fn content_digest(&self) -> Result<ProposalContentDigest, SearchError> {
        self.validate()?;
        let deps = self.canonical_dependencies()?;
        let mut h = Hasher::new();
        h.update_domain(OFFLINE_PROPOSAL_CONTENT_DOMAIN);
        h.update(&self.schema_version.to_le_bytes());
        h.update(self.behavior_id.as_bytes());
        match self.deploy_id {
            Some(did) => {
                h.update(&[1]);
                h.update(did.as_bytes());
            }
            None => h.update(&[0]),
        }
        h.update(self.spec_digest.as_bytes());
        match self.core_kernel_id {
            Some(kid) => {
                h.update(&[1]);
                h.update(kid.0.as_bytes());
            }
            None => h.update(&[0]),
        }
        h.update_len_prefixed(self.target_name.as_bytes());
        h.update(self.target_id.digest().as_bytes());
        h.update_len_prefixed(self.memory_mode.as_str().as_bytes());
        h.update_len_prefixed(self.plan_kind.as_bytes());
        h.update(self.candidate_artifact_sha256.as_bytes());
        h.update(&self.candidate_artifact_len.to_le_bytes());
        h.update(self.proof_artifact_sha256.as_bytes());
        h.update(&self.proof_artifact_len.to_le_bytes());
        h.update_len_prefixed(self.claimed_cost_bound.to_csv().as_bytes());
        h.update(&(deps.len() as u64).to_le_bytes());
        for dep in &deps {
            h.update_len_prefixed(dep.kind.as_str().as_bytes());
            h.update_len_prefixed(dep.name.as_bytes());
            h.update(dep.digest.as_bytes());
        }
        self.evidence_route.hash_into(&mut h);
        Ok(ProposalContentDigest::new(h.finalize()))
    }

    /// Computes a full envelope digest including optional attribution (for audit logs only;
    /// NEVER used for deduplication or admission identity).
    pub fn envelope_digest(&self) -> Result<Digest, SearchError> {
        let bytes = self.to_canonical_json_bytes()?;
        let mut h = Hasher::new();
        h.update_domain(OFFLINE_PROPOSAL_ENVELOPE_DOMAIN);
        h.update(&bytes);
        Ok(h.finalize())
    }

    /// Returns a pure copy with all non-authoritative producer, queue, and transcript
    /// metadata stripped.
    pub fn strip_non_authoritative_metadata(&self) -> Self {
        let mut pure = self.clone();
        pure.attribution = None;
        pure
    }

    /// Verifies raw candidate and proof artifact bytes against the digests and lengths
    /// bound in this proposal (fail-closed).
    pub fn verify_payload_bytes(
        &self,
        candidate_bytes: &[u8],
        proof_bytes: &[u8],
    ) -> Result<(), SearchError> {
        self.validate()?;
        if candidate_bytes.len() as u64 != self.candidate_artifact_len {
            return Err(SearchError::InvalidProposal(format!(
                "candidate byte length mismatch: expected {}, got {}",
                self.candidate_artifact_len,
                candidate_bytes.len()
            )));
        }
        let actual_cand = sha256(candidate_bytes);
        if actual_cand != self.candidate_artifact_sha256 {
            return Err(SearchError::InvalidProposal(format!(
                "candidate artifact sha256 mismatch: expected {}, got {actual_cand}",
                self.candidate_artifact_sha256
            )));
        }
        if proof_bytes.len() as u64 != self.proof_artifact_len {
            return Err(SearchError::InvalidProposal(format!(
                "proof byte length mismatch: expected {}, got {}",
                self.proof_artifact_len,
                proof_bytes.len()
            )));
        }
        let actual_proof = sha256(proof_bytes);
        if actual_proof != self.proof_artifact_sha256 {
            return Err(SearchError::InvalidProposal(format!(
                "proof artifact sha256 mismatch: expected {}, got {actual_proof}",
                self.proof_artifact_sha256
            )));
        }
        Ok(())
    }

    pub fn to_json(&self) -> Result<JsonValue, SearchError> {
        let deps = self.canonical_dependencies()?;
        Ok(JsonValue::object(vec![
            ("schema_kind", JsonValue::from(OFFLINE_PROPOSAL_SCHEMA_KIND)),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            (
                "deploy_id",
                self.deploy_id
                    .map_or(JsonValue::Null, |d| JsonValue::Str(d.to_hex())),
            ),
            ("spec_digest", JsonValue::Str(self.spec_digest.to_hex())),
            (
                "core_kernel_id",
                self.core_kernel_id
                    .map_or(JsonValue::Null, |k| JsonValue::Str(k.to_hex())),
            ),
            ("target_name", JsonValue::from(self.target_name.as_str())),
            ("target_id", JsonValue::Str(self.target_id.to_hex())),
            ("memory_mode", JsonValue::from(self.memory_mode.as_str())),
            ("plan_kind", JsonValue::from(self.plan_kind.as_str())),
            (
                "candidate_artifact_sha256",
                JsonValue::Str(self.candidate_artifact_sha256.to_hex()),
            ),
            (
                "candidate_artifact_len",
                JsonValue::Uint(self.candidate_artifact_len),
            ),
            (
                "proof_artifact_sha256",
                JsonValue::Str(self.proof_artifact_sha256.to_hex()),
            ),
            (
                "proof_artifact_len",
                JsonValue::Uint(self.proof_artifact_len),
            ),
            (
                "claimed_cost_bound_csv",
                JsonValue::Str(self.claimed_cost_bound.to_csv()),
            ),
            (
                "dependencies",
                JsonValue::Array(deps.iter().map(ProposalDependency::to_json).collect()),
            ),
            ("evidence_route", self.evidence_route.to_json()),
            (
                "attribution",
                self.attribution
                    .as_ref()
                    .map_or(JsonValue::Null, ProposalAttribution::to_json),
            ),
        ]))
    }

    pub fn to_canonical_json_bytes(&self) -> Result<Vec<u8>, SearchError> {
        self.validate()?;
        Ok(self.to_json()?.to_canonical_string().into_bytes())
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, SearchError> {
        check_allowed_object_keys(
            val,
            &[
                "schema_kind",
                "schema_version",
                "behavior_id",
                "deploy_id",
                "spec_digest",
                "core_kernel_id",
                "target_name",
                "target_id",
                "memory_mode",
                "plan_kind",
                "candidate_artifact_sha256",
                "candidate_artifact_len",
                "proof_artifact_sha256",
                "proof_artifact_len",
                "claimed_cost_bound_csv",
                "dependencies",
                "evidence_route",
                "attribution",
            ],
            "offline proposal",
        )
        .map_err(SearchError::InvalidProposal)?;

        let kind = val
            .req_str("schema_kind")
            .map_err(SearchError::InvalidProposal)?;
        if kind != OFFLINE_PROPOSAL_SCHEMA_KIND {
            return Err(SearchError::InvalidProposal(format!(
                "unexpected schema_kind '{kind}' (expected '{OFFLINE_PROPOSAL_SCHEMA_KIND}')"
            )));
        }

        let deps_arr = val
            .req_array("dependencies")
            .map_err(SearchError::InvalidProposal)?;
        if deps_arr.len() > MAX_PROPOSAL_DEPENDENCIES {
            return Err(SearchError::InvalidProposal(format!(
                "dependency count {} exceeds maximum {MAX_PROPOSAL_DEPENDENCIES}",
                deps_arr.len()
            )));
        }
        let mut dependencies = Vec::with_capacity(deps_arr.len());
        for entry in deps_arr {
            dependencies
                .push(ProposalDependency::from_json(entry).map_err(SearchError::InvalidProposal)?);
        }

        let attribution = match val.get("attribution") {
            None | Some(JsonValue::Null) => None,
            Some(v) => {
                Some(ProposalAttribution::from_json(v).map_err(SearchError::InvalidProposal)?)
            }
        };

        let proposal = Self {
            schema_version: val
                .req_u64("schema_version")
                .map_err(SearchError::InvalidProposal)?,
            behavior_id: BehaviorId::new(
                req_digest_field(val, "behavior_id").map_err(SearchError::InvalidProposal)?,
            ),
            deploy_id: opt_digest_field(val, "deploy_id")
                .map_err(SearchError::InvalidProposal)?
                .map(DeployId::new),
            spec_digest: req_digest_field(val, "spec_digest")
                .map_err(SearchError::InvalidProposal)?,
            core_kernel_id: opt_digest_field(val, "core_kernel_id")
                .map_err(SearchError::InvalidProposal)?
                .map(CoreKernelId::new),
            target_name: val
                .req_str("target_name")
                .map_err(SearchError::InvalidProposal)?
                .to_string(),
            target_id: TargetId::new(
                req_digest_field(val, "target_id").map_err(SearchError::InvalidProposal)?,
            ),
            memory_mode: MemoryMode::parse(
                val.req_str("memory_mode")
                    .map_err(SearchError::InvalidProposal)?,
            )
            .map_err(SearchError::InvalidProposal)?,
            plan_kind: val
                .req_str("plan_kind")
                .map_err(SearchError::InvalidProposal)?
                .to_string(),
            candidate_artifact_sha256: req_digest_field(val, "candidate_artifact_sha256")
                .map_err(SearchError::InvalidProposal)?,
            candidate_artifact_len: val
                .req_u64("candidate_artifact_len")
                .map_err(SearchError::InvalidProposal)?,
            proof_artifact_sha256: req_digest_field(val, "proof_artifact_sha256")
                .map_err(SearchError::InvalidProposal)?,
            proof_artifact_len: val
                .req_u64("proof_artifact_len")
                .map_err(SearchError::InvalidProposal)?,
            claimed_cost_bound: CostBound::parse(
                val.req_str("claimed_cost_bound_csv")
                    .map_err(SearchError::InvalidProposal)?,
            )
            .map_err(SearchError::InvalidProposal)?,
            dependencies,
            evidence_route: EvidenceRoute::from_json(
                val.req_object("evidence_route")
                    .map_err(SearchError::InvalidProposal)?,
            )
            .map_err(SearchError::InvalidProposal)?,
            attribution,
        };
        proposal.validate()?;
        Ok(proposal)
    }

    pub fn from_json_bytes(bytes: &[u8]) -> Result<Self, SearchError> {
        if bytes.len() > MAX_PROPOSAL_JSON_BYTES {
            return Err(SearchError::InvalidProposal(format!(
                "proposal JSON byte size {} exceeds limit {MAX_PROPOSAL_JSON_BYTES}",
                bytes.len()
            )));
        }
        let text = std::str::from_utf8(bytes)
            .map_err(|e| SearchError::InvalidProposal(format!("non-UTF8 proposal JSON: {e}")))?;
        let val = parse_json(text)
            .map_err(|e| SearchError::InvalidProposal(format!("malformed proposal JSON: {e}")))?;
        Self::from_json(&val)
    }
}

/// Complete self-contained offline proposal bundle carrying the proposal metadata together
/// with the exact candidate binary/module bytes and proof artifact bytes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OfflineProposalBundle {
    pub proposal: OfflineProposal,
    pub candidate_bytes: Vec<u8>,
    pub proof_bytes: Vec<u8>,
}

impl OfflineProposalBundle {
    pub fn validate(&self) -> Result<ProposalContentDigest, SearchError> {
        self.proposal
            .verify_payload_bytes(&self.candidate_bytes, &self.proof_bytes)?;
        self.proposal.content_digest()
    }

    pub fn total_payload_bytes(&self) -> u64 {
        (self.candidate_bytes.len() as u64).saturating_add(self.proof_bytes.len() as u64)
    }
}

/// Pinned contract & target snapshot captured BEFORE any search job is dispatched.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PinnedContractSnapshot {
    pub behavior_id: BehaviorId,
    pub deploy_id: Option<DeployId>,
    pub spec_digest: Digest,
    pub spec_name: String,
    pub target_name: String,
    pub target_id: TargetId,
    pub memory_mode: MemoryMode,
    pub plan_kind: String,
    pub core_kernel_id: CoreKernelId,
}

impl PinnedContractSnapshot {
    pub fn from_checked_spec(
        checked: &wrela_spec::CheckedSpec,
        spec_bytes: &[u8],
        target_name: &str,
        plan_kind: &str,
        core_kernel_id: CoreKernelId,
    ) -> Result<Self, SearchError> {
        let target_desc = TargetDescriptor::for_registered_target(target_name)
            .map_err(SearchError::InvalidProposal)?;
        target_desc
            .validate_registered_target()
            .map_err(SearchError::InvalidProposal)?;
        target_desc
            .validate_requested_plan_kind(Some(plan_kind))
            .map_err(SearchError::InvalidProposal)?;
        let snap = Self {
            behavior_id: to_admit_behavior_id(checked.behavior_id),
            deploy_id: Some(to_admit_deploy_id(checked.deploy_id)),
            spec_digest: sha256(spec_bytes),
            spec_name: checked.name().to_string(),
            target_name: target_name.to_string(),
            target_id: target_desc.target_id(),
            memory_mode: target_desc.memory_mode,
            plan_kind: plan_kind.to_string(),
            core_kernel_id,
        };
        snap.validate()?;
        Ok(snap)
    }

    pub fn from_checked_canonical(
        checked: &wrela_spec::canonical::CheckedCanonical,
        target_name: &str,
        plan_kind: &str,
        core_kernel_id: CoreKernelId,
    ) -> Result<Self, SearchError> {
        let target_desc = TargetDescriptor::for_registered_target(target_name)
            .map_err(SearchError::InvalidProposal)?;
        target_desc
            .validate_registered_target()
            .map_err(SearchError::InvalidProposal)?;
        target_desc
            .validate_requested_plan_kind(Some(plan_kind))
            .map_err(SearchError::InvalidProposal)?;
        let snap = Self {
            behavior_id: to_admit_behavior_id(checked.behavior_id),
            deploy_id: Some(to_admit_deploy_id(checked.deploy_id)),
            spec_digest: to_admit_digest(checked.spec_sha256),
            spec_name: checked.name().to_string(),
            target_name: target_name.to_string(),
            target_id: target_desc.target_id(),
            memory_mode: target_desc.memory_mode,
            plan_kind: plan_kind.to_string(),
            core_kernel_id,
        };
        snap.validate()?;
        Ok(snap)
    }

    /// Parses either a canonical (`canonical ...`) or authoring `.wrela` specification and
    /// pins its exact `BehaviorId`, `DeployId`, `spec_digest`, and target descriptor.
    pub fn from_spec_bytes(
        spec_bytes: &[u8],
        defaults_bytes: &[u8],
        target_name: &str,
        plan_kind: &str,
        core_kernel_id: CoreKernelId,
    ) -> Result<Self, SearchError> {
        if wrela_spec::canonical::is_canonical_source(spec_bytes) {
            let checked =
                wrela_spec::canonical::check_canonical_bytes(spec_bytes, defaults_bytes, &[])
                    .map_err(|e| SearchError::InvalidProposal(e.to_string()))?;
            Self::from_checked_canonical(&checked, target_name, plan_kind, core_kernel_id)
        } else {
            let checked = wrela_spec::check_bytes(spec_bytes, defaults_bytes)
                .map_err(|e| SearchError::InvalidProposal(e.to_string()))?;
            Self::from_checked_spec(&checked, spec_bytes, target_name, plan_kind, core_kernel_id)
        }
    }

    pub fn validate(&self) -> Result<(), SearchError> {
        validate_bounded_ascii_id(&self.spec_name, "spec_name")
            .map_err(SearchError::InvalidProposal)?;
        if self.target_name.is_empty() || self.target_name != self.target_name.trim() {
            return Err(SearchError::InvalidProposal(format!(
                "pinned contract target_name '{}' must not contain leading or trailing whitespace",
                self.target_name
            )));
        }
        let desc = TargetDescriptor::for_registered_target(&self.target_name)
            .map_err(SearchError::InvalidProposal)?;
        desc.validate_registered_target()
            .map_err(SearchError::InvalidProposal)?;
        if self.target_id != desc.target_id() {
            return Err(SearchError::InvalidProposal(format!(
                "pinned contract target_id {} does not match registered target '{}'",
                self.target_id, self.target_name
            )));
        }
        if self.memory_mode != desc.memory_mode {
            return Err(SearchError::InvalidProposal(format!(
                "pinned contract memory_mode {} mismatches target '{}'",
                self.memory_mode, self.target_name
            )));
        }
        desc.validate_requested_plan_kind(Some(&self.plan_kind))
            .map_err(SearchError::InvalidProposal)?;
        Ok(())
    }

    /// Checks that an [`OfflineProposal`] strictly matches this pinned contract snapshot.
    pub fn verify_proposal_matches(&self, proposal: &OfflineProposal) -> Result<(), SearchError> {
        if proposal.behavior_id != self.behavior_id {
            return Err(SearchError::ContractMismatch(format!(
                "proposal behavior_id {} != pinned {}",
                proposal.behavior_id, self.behavior_id
            )));
        }
        if proposal.spec_digest != self.spec_digest {
            return Err(SearchError::ContractMismatch(format!(
                "proposal spec_digest {} != pinned {}",
                proposal.spec_digest, self.spec_digest
            )));
        }
        if proposal.target_id != self.target_id || proposal.target_name != self.target_name {
            return Err(SearchError::ContractMismatch(format!(
                "proposal target ({}, {}) != pinned ({}, {})",
                proposal.target_name, proposal.target_id, self.target_name, self.target_id
            )));
        }
        if proposal.memory_mode != self.memory_mode {
            return Err(SearchError::ContractMismatch(format!(
                "proposal memory_mode {} != pinned {}",
                proposal.memory_mode, self.memory_mode
            )));
        }
        if proposal.plan_kind != self.plan_kind {
            return Err(SearchError::ContractMismatch(format!(
                "proposal plan_kind '{}' != pinned '{}'",
                proposal.plan_kind, self.plan_kind
            )));
        }
        if let Some(pinned_did) = self.deploy_id
            && let Some(prop_did) = proposal.deploy_id
            && prop_did != pinned_did
        {
            return Err(SearchError::ContractMismatch(format!(
                "proposal deploy_id {prop_did} != pinned {pinned_did}"
            )));
        }
        if let Some(prop_kid) = proposal.core_kernel_id
            && prop_kid != self.core_kernel_id
        {
            return Err(SearchError::ContractMismatch(format!(
                "proposal core_kernel_id {prop_kid} != pinned {}",
                self.core_kernel_id
            )));
        }
        Ok(())
    }

    pub fn pin_digest(&self) -> Digest {
        let mut h = Hasher::new();
        h.update_domain(PINNED_CONTRACT_DOMAIN);
        h.update(self.behavior_id.as_bytes());
        match self.deploy_id {
            Some(d) => {
                h.update(&[1]);
                h.update(d.as_bytes());
            }
            None => h.update(&[0]),
        }
        h.update(self.spec_digest.as_bytes());
        h.update_len_prefixed(self.spec_name.as_bytes());
        h.update_len_prefixed(self.target_name.as_bytes());
        h.update(self.target_id.digest().as_bytes());
        h.update_len_prefixed(self.memory_mode.as_str().as_bytes());
        h.update_len_prefixed(self.plan_kind.as_bytes());
        h.update(self.core_kernel_id.0.as_bytes());
        h.finalize()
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
            ("spec_name", JsonValue::from(self.spec_name.as_str())),
            ("target_name", JsonValue::from(self.target_name.as_str())),
            ("target_id", JsonValue::Str(self.target_id.to_hex())),
            ("memory_mode", JsonValue::from(self.memory_mode.as_str())),
            ("plan_kind", JsonValue::from(self.plan_kind.as_str())),
            (
                "core_kernel_id",
                JsonValue::Str(self.core_kernel_id.to_hex()),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, SearchError> {
        check_allowed_object_keys(
            val,
            &[
                "behavior_id",
                "deploy_id",
                "spec_digest",
                "spec_name",
                "target_name",
                "target_id",
                "memory_mode",
                "plan_kind",
                "core_kernel_id",
            ],
            "pinned contract snapshot",
        )
        .map_err(SearchError::CorruptExperimentalState)?;
        let snap = Self {
            behavior_id: BehaviorId::new(
                req_digest_field(val, "behavior_id")
                    .map_err(SearchError::CorruptExperimentalState)?,
            ),
            deploy_id: opt_digest_field(val, "deploy_id")
                .map_err(SearchError::CorruptExperimentalState)?
                .map(DeployId::new),
            spec_digest: req_digest_field(val, "spec_digest")
                .map_err(SearchError::CorruptExperimentalState)?,
            spec_name: val
                .req_str("spec_name")
                .map_err(SearchError::CorruptExperimentalState)?
                .to_string(),
            target_name: val
                .req_str("target_name")
                .map_err(SearchError::CorruptExperimentalState)?
                .to_string(),
            target_id: TargetId::new(
                req_digest_field(val, "target_id")
                    .map_err(SearchError::CorruptExperimentalState)?,
            ),
            memory_mode: MemoryMode::parse(
                val.req_str("memory_mode")
                    .map_err(SearchError::CorruptExperimentalState)?,
            )
            .map_err(SearchError::CorruptExperimentalState)?,
            plan_kind: val
                .req_str("plan_kind")
                .map_err(SearchError::CorruptExperimentalState)?
                .to_string(),
            core_kernel_id: CoreKernelId::new(
                req_digest_field(val, "core_kernel_id")
                    .map_err(SearchError::CorruptExperimentalState)?,
            ),
        };
        snap.validate()?;
        Ok(snap)
    }
}

/// Permitted visibility scope for workload profile snapshots supplied to Tier 3 producers.
/// Raw replays, secret state, and unapproved features are forbidden by type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ProfileVisibility {
    NoProfile,
    PublicAggregatesOnly,
}

impl ProfileVisibility {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::NoProfile => "no_profile",
            Self::PublicAggregatesOnly => "public_aggregates_only",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim() {
            "no_profile" => Ok(Self::NoProfile),
            "public_aggregates_only" => Ok(Self::PublicAggregatesOnly),
            other => Err(format!(
                "unsupported profile visibility '{other}' (only 'no_profile' or 'public_aggregates_only' permitted)"
            )),
        }
    }
}

/// Public, float-free workload profile snapshot pinned alongside a contract BEFORE dispatch.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProfileSnapshot {
    pub profile_id: String,
    pub revision: u64,
    pub visibility_scope: ProfileVisibility,
    pub host_class: String,
    pub feature_buckets: BTreeMap<String, u64>,
    pub captured_unix_secs: u64,
}

impl ProfileSnapshot {
    pub fn empty(host_class: impl Into<String>) -> Self {
        Self {
            profile_id: "none".to_string(),
            revision: 0,
            visibility_scope: ProfileVisibility::NoProfile,
            host_class: host_class.into(),
            feature_buckets: BTreeMap::new(),
            captured_unix_secs: 0,
        }
    }

    pub fn validate(&self) -> Result<(), SearchError> {
        validate_bounded_ascii_id(&self.profile_id, "profile_id")
            .map_err(SearchError::InvalidProposal)?;
        validate_bounded_ascii_id(&self.host_class, "host_class")
            .map_err(SearchError::InvalidProposal)?;
        if self.feature_buckets.len() > MAX_PROFILE_BUCKETS {
            return Err(SearchError::InvalidProposal(format!(
                "profile feature_buckets count {} exceeds maximum {MAX_PROFILE_BUCKETS}",
                self.feature_buckets.len()
            )));
        }
        if self.visibility_scope == ProfileVisibility::NoProfile && !self.feature_buckets.is_empty()
        {
            return Err(SearchError::InvalidProposal(
                "profile with visibility 'no_profile' must have empty feature_buckets".into(),
            ));
        }
        for key in self.feature_buckets.keys() {
            validate_bounded_ascii_id(key, "profile bucket key")
                .map_err(SearchError::InvalidProposal)?;
        }
        Ok(())
    }

    pub fn snapshot_digest(&self) -> Digest {
        let mut h = Hasher::new();
        h.update_domain(PROFILE_SNAPSHOT_DOMAIN);
        h.update_len_prefixed(self.profile_id.as_bytes());
        h.update(&self.revision.to_le_bytes());
        h.update_len_prefixed(self.visibility_scope.as_str().as_bytes());
        h.update_len_prefixed(self.host_class.as_bytes());
        h.update(&(self.feature_buckets.len() as u64).to_le_bytes());
        for (k, v) in &self.feature_buckets {
            h.update_len_prefixed(k.as_bytes());
            h.update(&v.to_le_bytes());
        }
        h.update(&self.captured_unix_secs.to_le_bytes());
        h.finalize()
    }

    pub fn to_json(&self) -> JsonValue {
        let buckets = self
            .feature_buckets
            .iter()
            .map(|(k, &v)| (k.clone(), JsonValue::Uint(v)))
            .collect();
        JsonValue::object(vec![
            ("profile_id", JsonValue::from(self.profile_id.as_str())),
            ("revision", JsonValue::Uint(self.revision)),
            (
                "visibility_scope",
                JsonValue::from(self.visibility_scope.as_str()),
            ),
            ("host_class", JsonValue::from(self.host_class.as_str())),
            ("feature_buckets", JsonValue::Object(buckets)),
            (
                "captured_unix_secs",
                JsonValue::Uint(self.captured_unix_secs),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, SearchError> {
        check_allowed_object_keys(
            val,
            &[
                "profile_id",
                "revision",
                "visibility_scope",
                "host_class",
                "feature_buckets",
                "captured_unix_secs",
            ],
            "profile snapshot",
        )
        .map_err(SearchError::CorruptExperimentalState)?;
        let buckets_obj = val
            .req_object("feature_buckets")
            .map_err(SearchError::CorruptExperimentalState)?
            .as_object()
            .ok_or_else(|| {
                SearchError::CorruptExperimentalState("feature_buckets must be object".into())
            })?;
        let mut feature_buckets = BTreeMap::new();
        for (k, v) in buckets_obj {
            let n = v.as_u64().ok_or_else(|| {
                SearchError::CorruptExperimentalState(format!(
                    "profile bucket '{k}' must be unsigned integer"
                ))
            })?;
            feature_buckets.insert(k.clone(), n);
        }
        let snap = Self {
            profile_id: val
                .req_str("profile_id")
                .map_err(SearchError::CorruptExperimentalState)?
                .to_string(),
            revision: val
                .req_u64("revision")
                .map_err(SearchError::CorruptExperimentalState)?,
            visibility_scope: ProfileVisibility::parse(
                val.req_str("visibility_scope")
                    .map_err(SearchError::CorruptExperimentalState)?,
            )
            .map_err(SearchError::CorruptExperimentalState)?,
            host_class: val
                .req_str("host_class")
                .map_err(SearchError::CorruptExperimentalState)?
                .to_string(),
            feature_buckets,
            captured_unix_secs: val
                .req_u64("captured_unix_secs")
                .map_err(SearchError::CorruptExperimentalState)?,
        };
        snap.validate()?;
        Ok(snap)
    }
}

/// Zero-confusion marker ensuring [`UnverifiedScreenRecord`] can ONLY represent
/// unverified experimental observations — never admitted `.cas/` truth.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UnverifiedTag {
    UnverifiedExperimentalOnly,
}

/// Outcome of an unverified experimental screening pass (heuristic check, timing sample,
/// failed proof attempt, or resource-limit rejection). NEVER grants admission status.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScreenOutcome {
    PassedHeuristicScreen,
    FailedHeuristicScreen {
        reason: String,
    },
    RejectedAtAdmission {
        boundary: RejectionBoundary,
        reason: String,
    },
    TimedOut,
    ResourceLimitExceeded {
        reason: String,
    },
    MalformedProposal {
        reason: String,
    },
}

impl ScreenOutcome {
    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::PassedHeuristicScreen => {
                JsonValue::object(vec![("status", JsonValue::from("passed_heuristic_screen"))])
            }
            Self::FailedHeuristicScreen { reason } => JsonValue::object(vec![
                ("status", JsonValue::from("failed_heuristic_screen")),
                ("reason", JsonValue::from(reason.as_str())),
            ]),
            Self::RejectedAtAdmission { boundary, reason } => JsonValue::object(vec![
                ("status", JsonValue::from("rejected_at_admission")),
                ("boundary", JsonValue::from(boundary.as_str())),
                ("reason", JsonValue::from(reason.as_str())),
            ]),
            Self::TimedOut => JsonValue::object(vec![("status", JsonValue::from("timed_out"))]),
            Self::ResourceLimitExceeded { reason } => JsonValue::object(vec![
                ("status", JsonValue::from("resource_limit_exceeded")),
                ("reason", JsonValue::from(reason.as_str())),
            ]),
            Self::MalformedProposal { reason } => JsonValue::object(vec![
                ("status", JsonValue::from("malformed_proposal")),
                ("reason", JsonValue::from(reason.as_str())),
            ]),
        }
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        match val.req_str("status")? {
            "passed_heuristic_screen" => Ok(Self::PassedHeuristicScreen),
            "failed_heuristic_screen" => Ok(Self::FailedHeuristicScreen {
                reason: val.req_str("reason")?.to_string(),
            }),
            "rejected_at_admission" => Ok(Self::RejectedAtAdmission {
                boundary: RejectionBoundary::parse(val.req_str("boundary")?)?,
                reason: val.req_str("reason")?.to_string(),
            }),
            "timed_out" => Ok(Self::TimedOut),
            "resource_limit_exceeded" => Ok(Self::ResourceLimitExceeded {
                reason: val.req_str("reason")?.to_string(),
            }),
            "malformed_proposal" => Ok(Self::MalformedProposal {
                reason: val.req_str("reason")?.to_string(),
            }),
            other => Err(format!("unknown screen outcome status '{other}'")),
        }
    }
}

/// Empirical, non-proved observations collected during Tier 2A/3 screening.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ObservedScreenMetrics {
    pub elapsed_us: u64,
    pub peak_rss_kib: u64,
    pub sample_count: u64,
    pub estimated_cost: Option<CostVec>,
}

impl ObservedScreenMetrics {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("elapsed_us", JsonValue::Uint(self.elapsed_us)),
            ("peak_rss_kib", JsonValue::Uint(self.peak_rss_kib)),
            ("sample_count", JsonValue::Uint(self.sample_count)),
            (
                "estimated_cost",
                match self.estimated_cost {
                    Some(c) => JsonValue::object(vec![
                        ("alu", JsonValue::Uint(c.alu)),
                        ("mem", JsonValue::Uint(c.mem)),
                        ("branch", JsonValue::Uint(c.branch)),
                        ("mul_div", JsonValue::Uint(c.mul_div)),
                    ]),
                    None => JsonValue::Null,
                },
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        let estimated_cost = match val.get("estimated_cost") {
            None | Some(JsonValue::Null) => None,
            Some(c) => Some(CostVec {
                alu: c.req_u64("alu")?,
                mem: c.req_u64("mem")?,
                branch: c.req_u64("branch")?,
                mul_div: c.req_u64("mul_div")?,
            }),
        };
        Ok(Self {
            elapsed_us: val.req_u64("elapsed_us")?,
            peak_rss_kib: val.req_u64("peak_rss_kib")?,
            sample_count: val.req_u64("sample_count")?,
            estimated_cost,
        })
    }
}

/// Unverified screening record residing strictly in experimental operational storage
/// outside `.cas/`.
///
/// Type-level separation invariant:
/// - Implements ZERO conversions into [`AdmittedCandidateRef`].
/// - Always tagged with `knowledge_class = "experimental_unverified"` and
///   `trust_status = UnverifiedTag::UnverifiedExperimentalOnly`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnverifiedScreenRecord {
    pub screen_id: Digest,
    pub trust_status: UnverifiedTag,
    pub proposal_content_digest: ProposalContentDigest,
    pub behavior_id: BehaviorId,
    pub target_id: TargetId,
    pub profile_snapshot_digest: Option<Digest>,
    pub outcome: ScreenOutcome,
    pub observed_metrics: ObservedScreenMetrics,
    pub created_unix_secs: u64,
}

impl UnverifiedScreenRecord {
    pub fn new(
        proposal_content_digest: ProposalContentDigest,
        behavior_id: BehaviorId,
        target_id: TargetId,
        profile_snapshot_digest: Option<Digest>,
        outcome: ScreenOutcome,
        observed_metrics: ObservedScreenMetrics,
        created_unix_secs: u64,
    ) -> Self {
        let mut rec = Self {
            screen_id: Digest::from_bytes([0u8; 32]),
            trust_status: UnverifiedTag::UnverifiedExperimentalOnly,
            proposal_content_digest,
            behavior_id,
            target_id,
            profile_snapshot_digest,
            outcome,
            observed_metrics,
            created_unix_secs,
        };
        rec.screen_id = rec.compute_screen_id();
        rec
    }

    pub fn compute_screen_id(&self) -> Digest {
        let body = self.body_json().to_canonical_string();
        let mut h = Hasher::new();
        h.update_domain("wrela.search.unverified_screen.v1");
        h.update(body.as_bytes());
        h.finalize()
    }

    fn body_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "record_type",
                JsonValue::from(UNVERIFIED_SCREEN_RECORD_TYPE),
            ),
            (
                "knowledge_class",
                JsonValue::from(KNOWLEDGE_CLASS_EXPERIMENTAL),
            ),
            (
                "proposal_content_digest",
                JsonValue::Str(self.proposal_content_digest.to_hex()),
            ),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            ("target_id", JsonValue::Str(self.target_id.to_hex())),
            (
                "profile_snapshot_digest",
                self.profile_snapshot_digest
                    .map_or(JsonValue::Null, |d| JsonValue::Str(d.to_hex())),
            ),
            ("outcome", self.outcome.to_json()),
            ("observed_metrics", self.observed_metrics.to_json()),
            ("created_unix_secs", JsonValue::Uint(self.created_unix_secs)),
        ])
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("screen_id", JsonValue::Str(self.screen_id.to_hex())),
            (
                "record_type",
                JsonValue::from(UNVERIFIED_SCREEN_RECORD_TYPE),
            ),
            (
                "knowledge_class",
                JsonValue::from(KNOWLEDGE_CLASS_EXPERIMENTAL),
            ),
            (
                "proposal_content_digest",
                JsonValue::Str(self.proposal_content_digest.to_hex()),
            ),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            ("target_id", JsonValue::Str(self.target_id.to_hex())),
            (
                "profile_snapshot_digest",
                self.profile_snapshot_digest
                    .map_or(JsonValue::Null, |d| JsonValue::Str(d.to_hex())),
            ),
            ("outcome", self.outcome.to_json()),
            ("observed_metrics", self.observed_metrics.to_json()),
            ("created_unix_secs", JsonValue::Uint(self.created_unix_secs)),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, SearchError> {
        check_allowed_object_keys(
            val,
            &[
                "screen_id",
                "record_type",
                "knowledge_class",
                "proposal_content_digest",
                "behavior_id",
                "target_id",
                "profile_snapshot_digest",
                "outcome",
                "observed_metrics",
                "created_unix_secs",
            ],
            "unverified screen record",
        )
        .map_err(SearchError::CorruptExperimentalState)?;

        let rtype = val
            .req_str("record_type")
            .map_err(SearchError::CorruptExperimentalState)?;
        if rtype != UNVERIFIED_SCREEN_RECORD_TYPE {
            return Err(SearchError::CorruptExperimentalState(format!(
                "expected record_type '{UNVERIFIED_SCREEN_RECORD_TYPE}', got '{rtype}'"
            )));
        }
        let kclass = val
            .req_str("knowledge_class")
            .map_err(SearchError::CorruptExperimentalState)?;
        if kclass != KNOWLEDGE_CLASS_EXPERIMENTAL {
            return Err(SearchError::CorruptExperimentalState(format!(
                "expected knowledge_class '{KNOWLEDGE_CLASS_EXPERIMENTAL}', got '{kclass}'"
            )));
        }

        let rec = Self {
            screen_id: req_digest_field(val, "screen_id")
                .map_err(SearchError::CorruptExperimentalState)?,
            trust_status: UnverifiedTag::UnverifiedExperimentalOnly,
            proposal_content_digest: ProposalContentDigest::new(
                req_digest_field(val, "proposal_content_digest")
                    .map_err(SearchError::CorruptExperimentalState)?,
            ),
            behavior_id: BehaviorId::new(
                req_digest_field(val, "behavior_id")
                    .map_err(SearchError::CorruptExperimentalState)?,
            ),
            target_id: TargetId::new(
                req_digest_field(val, "target_id")
                    .map_err(SearchError::CorruptExperimentalState)?,
            ),
            profile_snapshot_digest: opt_digest_field(val, "profile_snapshot_digest")
                .map_err(SearchError::CorruptExperimentalState)?,
            outcome: ScreenOutcome::from_json(
                val.req_object("outcome")
                    .map_err(SearchError::CorruptExperimentalState)?,
            )
            .map_err(SearchError::CorruptExperimentalState)?,
            observed_metrics: ObservedScreenMetrics::from_json(
                val.req_object("observed_metrics")
                    .map_err(SearchError::CorruptExperimentalState)?,
            )
            .map_err(SearchError::CorruptExperimentalState)?,
            created_unix_secs: val
                .req_u64("created_unix_secs")
                .map_err(SearchError::CorruptExperimentalState)?,
        };
        let expected_id = rec.compute_screen_id();
        if rec.screen_id != expected_id {
            return Err(SearchError::CorruptExperimentalState(format!(
                "unverified screen record digest mismatch: expected {expected_id}, found {}",
                rec.screen_id
            )));
        }
        Ok(rec)
    }
}

/// Cryptographically verified read-only reference to an admitted candidate in `.cas/`.
///
/// Sealed type-level guarantee:
/// - Fields are private; an [`AdmittedCandidateRef`] CANNOT be constructed from an
///   [`UnverifiedScreenRecord`], a raw [`OfflineProposal`], or untrusted JSON without
///   re-verifying the real 6-kernel sandboxed `AppAdmission` receipt and objects in [`CasStore`].
/// - Grants ZERO publication or activation authority.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedCandidateRef {
    receipt_id: Digest,
    behavior_id: BehaviorId,
    deploy_id: Option<DeployId>,
    target_id: TargetId,
    execution_plan_id: ExecutionPlanId,
    plan_kind: String,
    memory_mode: MemoryMode,
    isa_profile: String,
    cost_model: String,
    required_engine_features: Vec<String>,
    artifact_sha256: Digest,
    artifact_len: u64,
    cost_bound: CostBound,
    min_n: u64,
    representative_n: u64,
    representative_cost: CostVec,
    niche: NicheKey,
    core_kernel_id: CoreKernelId,
    target_cone_id: TargetConeId,
    kernels_ok: u64,
    kernels_total: u64,
    sandboxed: bool,
}

impl AdmittedCandidateRef {
    /// Constructs an [`AdmittedCandidateRef`] strictly by loading and cryptographically
    /// verifying `receipt_id` (body digest, `AppAdmission` kind, 6/6 sandboxed quorum,
    /// target cone consistency, bindings, and all referenced `.cas/objects/` blobs) against `cas`.
    pub fn from_verified_cas_receipt(
        cas: &CasStore,
        receipt_id: Digest,
        expected_core_kernel_id: Option<CoreKernelId>,
    ) -> Result<Self, SearchError> {
        let receipt =
            cas.get_verified_receipt(receipt_id)
                .map_err(|e| SearchError::VerificationFailed {
                    receipt_id: Some(receipt_id),
                    reason: e.to_string(),
                })?;
        Self::verify_loaded_receipt(cas, &receipt, expected_core_kernel_id)
    }

    fn verify_loaded_receipt(
        cas: &CasStore,
        receipt: &AdmissionReceipt,
        expected_core_kernel_id: Option<CoreKernelId>,
    ) -> Result<Self, SearchError> {
        let rid = receipt.receipt_id;
        if receipt.body.kind != ReceiptKind::AppAdmission {
            return Err(SearchError::VerificationFailed {
                receipt_id: Some(rid),
                reason: format!(
                    "expected AppAdmission receipt, found {:?}",
                    receipt.body.kind
                ),
            });
        }
        cas.verify_quorum(receipt)
            .map_err(|e| SearchError::VerificationFailed {
                receipt_id: Some(rid),
                reason: e.to_string(),
            })?;
        cas.verify_receipt_checker_trust(receipt, expected_core_kernel_id)
            .map_err(|e| SearchError::VerificationFailed {
                receipt_id: Some(rid),
                reason: e.to_string(),
            })?;
        cas.verify_receipt_objects(&receipt.body)
            .map_err(|e| SearchError::VerificationFailed {
                receipt_id: Some(rid),
                reason: e.to_string(),
            })?;
        receipt.body.validate_for_admission().map_err(|reason| {
            SearchError::VerificationFailed {
                receipt_id: Some(rid),
                reason,
            }
        })?;
        if let Some(expected_kid) = expected_core_kernel_id
            && receipt.body.core_kernel_id != expected_kid
        {
            return Err(SearchError::VerificationFailed {
                receipt_id: Some(rid),
                reason: format!(
                    "core_kernel_id mismatch: expected {expected_kid}, found {}",
                    receipt.body.core_kernel_id
                ),
            });
        }
        let behavior_id =
            receipt
                .body
                .behavior_id
                .ok_or_else(|| SearchError::VerificationFailed {
                    receipt_id: Some(rid),
                    reason: "AppAdmission receipt missing behavior_id".into(),
                })?;
        let target_id = receipt
            .body
            .target_id
            .ok_or_else(|| SearchError::VerificationFailed {
                receipt_id: Some(rid),
                reason: "AppAdmission receipt missing target_id".into(),
            })?;
        let target_desc = receipt.body.target_descriptor.as_ref().ok_or_else(|| {
            SearchError::VerificationFailed {
                receipt_id: Some(rid),
                reason: "AppAdmission receipt missing target_descriptor".into(),
            }
        })?;
        let execution_plan_id =
            receipt
                .body
                .execution_plan_id
                .ok_or_else(|| SearchError::VerificationFailed {
                    receipt_id: Some(rid),
                    reason: "AppAdmission receipt missing execution_plan_id".into(),
                })?;
        let plan_kind = receipt
            .body
            .execution_plan
            .as_ref()
            .map(|p| p.kind.clone())
            .unwrap_or_else(|| "serial".to_string());
        let mut features = target_desc.required_engine_features.clone();
        features.sort();
        features.dedup();
        Ok(Self {
            receipt_id: rid,
            behavior_id,
            deploy_id: receipt.body.deploy_id,
            target_id,
            execution_plan_id,
            plan_kind,
            memory_mode: receipt.body.memory_mode,
            isa_profile: receipt.body.isa_profile.clone(),
            cost_model: target_desc.cost_model.clone(),
            required_engine_features: features,
            artifact_sha256: receipt.body.artifact_sha256,
            artifact_len: receipt.body.artifact_len,
            cost_bound: receipt.body.cost_bound,
            min_n: receipt.body.min_n,
            representative_n: receipt.body.representative_n,
            representative_cost: receipt.body.representative_cost,
            niche: receipt.body.niche,
            core_kernel_id: receipt.body.core_kernel_id,
            target_cone_id: receipt.body.target_cone_id,
            kernels_ok: receipt.body.kernels_ok,
            kernels_total: receipt.body.kernels_total,
            sandboxed: receipt.body.sandboxed,
        })
    }

    /// Re-verifies a serialized [`AdmittedCandidateRef`] JSON against the live `.cas/` store.
    /// Rejects experimental records, unknown extra fields, forged fields, and unverified receipts fail-closed.
    pub fn reverify_from_json(
        val: &JsonValue,
        cas: &CasStore,
        expected_core_kernel_id: Option<CoreKernelId>,
    ) -> Result<Self, SearchError> {
        const ALLOWED_KEYS: &[&str] = &[
            "record_type",
            "knowledge_class",
            "receipt_id",
            "behavior_id",
            "deploy_id",
            "target_id",
            "execution_plan_id",
            "plan_kind",
            "memory_mode",
            "isa_profile",
            "cost_model",
            "required_engine_features",
            "artifact_sha256",
            "artifact_len",
            "cost_bound_csv",
            "min_n",
            "representative_n",
            "representative_cost",
            "niche",
            "core_kernel_id",
            "target_cone_id",
            "kernels_ok",
            "kernels_total",
            "sandboxed",
        ];
        let kclass =
            val.req_str("knowledge_class")
                .map_err(|reason| SearchError::VerificationFailed {
                    receipt_id: None,
                    reason,
                })?;
        if kclass != KNOWLEDGE_CLASS_VERIFIED {
            return Err(SearchError::VerificationFailed {
                receipt_id: None,
                reason: format!(
                    "refusing non-verified knowledge_class '{kclass}' as AdmittedCandidateRef"
                ),
            });
        }
        let rtype =
            val.req_str("record_type")
                .map_err(|reason| SearchError::VerificationFailed {
                    receipt_id: None,
                    reason,
                })?;
        if rtype != ADMITTED_CANDIDATE_REF_TYPE {
            return Err(SearchError::VerificationFailed {
                receipt_id: None,
                reason: format!("unexpected record_type '{rtype}' for AdmittedCandidateRef"),
            });
        }
        check_allowed_object_keys(val, ALLOWED_KEYS, "AdmittedCandidateRef").map_err(|reason| {
            SearchError::VerificationFailed {
                receipt_id: None,
                reason,
            }
        })?;
        let receipt_id = req_digest_field(val, "receipt_id").map_err(|reason| {
            SearchError::VerificationFailed {
                receipt_id: None,
                reason,
            }
        })?;
        let live = Self::from_verified_cas_receipt(cas, receipt_id, expected_core_kernel_id)?;
        let expected_json = live.to_json();
        let val_entries = val
            .as_object()
            .ok_or_else(|| SearchError::VerificationFailed {
                receipt_id: Some(receipt_id),
                reason: "AdmittedCandidateRef must be a JSON object".into(),
            })?;
        let expected_entries = expected_json.as_object().expect("to_json is object");
        if val_entries.len() != expected_entries.len() {
            return Err(SearchError::VerificationFailed {
                receipt_id: Some(receipt_id),
                reason: format!(
                    "serialized AdmittedCandidateRef field count {} does not match expected {}",
                    val_entries.len(),
                    expected_entries.len()
                ),
            });
        }
        let val_canon =
            val.try_to_canonical_string()
                .map_err(|e| SearchError::VerificationFailed {
                    receipt_id: Some(receipt_id),
                    reason: format!("failed to canonicalize AdmittedCandidateRef JSON: {e}"),
                })?;
        let expected_canon = expected_json.try_to_canonical_string().map_err(|e| {
            SearchError::VerificationFailed {
                receipt_id: Some(receipt_id),
                reason: format!("failed to canonicalize verified AdmittedCandidateRef: {e}"),
            }
        })?;
        if val_canon != expected_canon {
            return Err(SearchError::VerificationFailed {
                receipt_id: Some(receipt_id),
                reason: "serialized AdmittedCandidateRef disagrees with verified .cas/ receipt"
                    .into(),
            });
        }
        Ok(live)
    }

    pub const fn receipt_id(&self) -> Digest {
        self.receipt_id
    }
    pub const fn behavior_id(&self) -> BehaviorId {
        self.behavior_id
    }
    pub const fn deploy_id(&self) -> Option<DeployId> {
        self.deploy_id
    }
    pub const fn target_id(&self) -> TargetId {
        self.target_id
    }
    pub const fn execution_plan_id(&self) -> ExecutionPlanId {
        self.execution_plan_id
    }
    pub fn plan_kind(&self) -> &str {
        &self.plan_kind
    }
    pub const fn memory_mode(&self) -> MemoryMode {
        self.memory_mode
    }
    pub fn isa_profile(&self) -> &str {
        &self.isa_profile
    }
    pub fn cost_model(&self) -> &str {
        &self.cost_model
    }
    pub fn required_engine_features(&self) -> &[String] {
        &self.required_engine_features
    }
    pub const fn artifact_sha256(&self) -> Digest {
        self.artifact_sha256
    }
    pub const fn artifact_len(&self) -> u64 {
        self.artifact_len
    }
    pub const fn cost_bound(&self) -> CostBound {
        self.cost_bound
    }
    pub const fn min_n(&self) -> u64 {
        self.min_n
    }
    pub const fn representative_n(&self) -> u64 {
        self.representative_n
    }
    pub const fn representative_cost(&self) -> CostVec {
        self.representative_cost
    }
    pub const fn niche(&self) -> NicheKey {
        self.niche
    }
    pub const fn core_kernel_id(&self) -> CoreKernelId {
        self.core_kernel_id
    }
    pub const fn target_cone_id(&self) -> TargetConeId {
        self.target_cone_id
    }
    pub const fn kernels_ok(&self) -> u64 {
        self.kernels_ok
    }
    pub const fn kernels_total(&self) -> u64 {
        self.kernels_total
    }
    pub const fn sandboxed(&self) -> bool {
        self.sandboxed
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("record_type", JsonValue::from(ADMITTED_CANDIDATE_REF_TYPE)),
            ("knowledge_class", JsonValue::from(KNOWLEDGE_CLASS_VERIFIED)),
            ("receipt_id", JsonValue::Str(self.receipt_id.to_hex())),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            (
                "deploy_id",
                self.deploy_id
                    .map_or(JsonValue::Null, |d| JsonValue::Str(d.to_hex())),
            ),
            ("target_id", JsonValue::Str(self.target_id.to_hex())),
            (
                "execution_plan_id",
                JsonValue::Str(self.execution_plan_id.to_hex()),
            ),
            ("plan_kind", JsonValue::from(self.plan_kind.as_str())),
            ("memory_mode", JsonValue::from(self.memory_mode.as_str())),
            ("isa_profile", JsonValue::from(self.isa_profile.as_str())),
            ("cost_model", JsonValue::from(self.cost_model.as_str())),
            (
                "required_engine_features",
                JsonValue::Array(
                    self.required_engine_features
                        .iter()
                        .map(|s| JsonValue::Str(s.clone()))
                        .collect(),
                ),
            ),
            (
                "artifact_sha256",
                JsonValue::Str(self.artifact_sha256.to_hex()),
            ),
            ("artifact_len", JsonValue::Uint(self.artifact_len)),
            ("cost_bound_csv", JsonValue::Str(self.cost_bound.to_csv())),
            ("min_n", JsonValue::Uint(self.min_n)),
            ("representative_n", JsonValue::Uint(self.representative_n)),
            (
                "representative_cost",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(self.representative_cost.alu)),
                    ("mem", JsonValue::Uint(self.representative_cost.mem)),
                    ("branch", JsonValue::Uint(self.representative_cost.branch)),
                    ("mul_div", JsonValue::Uint(self.representative_cost.mul_div)),
                ]),
            ),
            ("niche", self.niche.to_json()),
            (
                "core_kernel_id",
                JsonValue::Str(self.core_kernel_id.to_hex()),
            ),
            (
                "target_cone_id",
                JsonValue::Str(self.target_cone_id.to_hex()),
            ),
            ("kernels_ok", JsonValue::Uint(self.kernels_ok)),
            ("kernels_total", JsonValue::Uint(self.kernels_total)),
            ("sandboxed", JsonValue::Bool(self.sandboxed)),
        ])
    }
}

/// First boundary that rejected a proposal during direct or orchestrated evaluation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RejectionBoundary {
    ProposalFormat,
    PayloadIntegrity,
    ContractBinding,
    Admission,
    Quorum,
}

impl RejectionBoundary {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ProposalFormat => "proposal_format",
            Self::PayloadIntegrity => "payload_integrity",
            Self::ContractBinding => "contract_binding",
            Self::Admission => "admission",
            Self::Quorum => "quorum",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim() {
            "proposal_format" => Ok(Self::ProposalFormat),
            "payload_integrity" => Ok(Self::PayloadIntegrity),
            "contract_binding" => Ok(Self::ContractBinding),
            "admission" => Ok(Self::Admission),
            "quorum" => Ok(Self::Quorum),
            other => Err(format!("unknown rejection boundary '{other}'")),
        }
    }
}

/// Producer-independent admission payload passed to the ordinary Tier 0 admission path.
///
/// Guarantees by construction:
/// - `proposal.attribution` is ALWAYS `None` (producer identity, queue metadata, and search
///   transcripts CANNOT reach the admission boundary).
/// - Exact payload bytes match `candidate_artifact_sha256` and `proof_artifact_sha256`.
/// - Carries ZERO activation or promotion flags.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PureAdmissionRequest {
    content_digest: ProposalContentDigest,
    proposal: OfflineProposal,
    candidate_bytes: Vec<u8>,
    proof_bytes: Vec<u8>,
}

impl PureAdmissionRequest {
    pub fn from_bundle(bundle: &OfflineProposalBundle) -> Result<Self, SearchError> {
        let content_digest = bundle.validate()?;
        let mut pure_proposal = bundle.proposal.strip_non_authoritative_metadata();
        pure_proposal.dependencies = pure_proposal.canonical_dependencies()?;
        debug_assert!(pure_proposal.attribution.is_none());
        Ok(Self {
            content_digest,
            proposal: pure_proposal,
            candidate_bytes: bundle.candidate_bytes.clone(),
            proof_bytes: bundle.proof_bytes.clone(),
        })
    }

    pub const fn content_digest(&self) -> ProposalContentDigest {
        self.content_digest
    }
    pub fn proposal(&self) -> &OfflineProposal {
        &self.proposal
    }
    pub fn candidate_bytes(&self) -> &[u8] {
        &self.candidate_bytes
    }
    pub fn proof_bytes(&self) -> &[u8] {
        &self.proof_bytes
    }
}

/// Outcome returned by an [`AdmissionGateway`].
///
/// Admission establishes verified status ONLY via [`AdmittedCandidateRef`] (backed by `.cas/`),
/// and NEVER grants publication or activation rights.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AdmissionOutcome {
    Admitted(Box<AdmittedCandidateRef>),
    Rejected {
        boundary: RejectionBoundary,
        diagnostic: String,
    },
}

/// Ordinary admission boundary invoked both by direct offline submission and by the
/// optional search coordinator.
///
/// Receives ONLY [`PureAdmissionRequest`] (zero producer identity, zero queue metadata,
/// zero activation flags).
pub trait AdmissionGateway: Send + Sync {
    fn admit(&self, request: &PureAdmissionRequest) -> Result<AdmissionOutcome, SearchError>;
}

/// Result of direct offline proposal submission with ZERO coordinator or queue state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DirectSubmissionResult {
    pub content_digest: ProposalContentDigest,
    pub outcome: AdmissionOutcome,
    pub activated: bool,
}

/// Submits an [`OfflineProposalBundle`] directly to the ordinary admission gateway with
/// ZERO search coordinator, ZERO queue state, ZERO experimental storage, and ZERO
/// producer/transcript prerequisites.
pub fn submit_offline_proposal_direct(
    bundle: &OfflineProposalBundle,
    gateway: &dyn AdmissionGateway,
) -> Result<DirectSubmissionResult, SearchError> {
    let req = PureAdmissionRequest::from_bundle(bundle)?;
    let content_digest = req.content_digest();
    let outcome = gateway.admit(&req)?;
    Ok(DirectSubmissionResult {
        content_digest,
        outcome,
        activated: false,
    })
}

/// Hard per-job resource bounds enforced on Tier 3 producer executions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct JobResourceLimits {
    pub max_wall_ms: u64,
    pub max_cpu_ms: u64,
    pub max_peak_rss_kib: u64,
    pub max_attempts: u32,
    pub max_proposals_per_job: usize,
    pub max_proposal_bytes: u64,
}

impl Default for JobResourceLimits {
    fn default() -> Self {
        Self {
            max_wall_ms: 30_000,
            max_cpu_ms: 30_000,
            max_peak_rss_kib: 512 * 1024,
            max_attempts: 3,
            max_proposals_per_job: 8,
            max_proposal_bytes: 16 * 1024 * 1024,
        }
    }
}

impl JobResourceLimits {
    pub fn validate(&self) -> Result<(), SearchError> {
        if self.max_wall_ms == 0
            || self.max_cpu_ms == 0
            || self.max_peak_rss_kib == 0
            || self.max_attempts == 0
            || self.max_proposals_per_job == 0
            || self.max_proposal_bytes == 0
        {
            return Err(SearchError::InvalidProposal(
                "all JobResourceLimits fields must be strictly positive".into(),
            ));
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("max_wall_ms", JsonValue::Uint(self.max_wall_ms)),
            ("max_cpu_ms", JsonValue::Uint(self.max_cpu_ms)),
            ("max_peak_rss_kib", JsonValue::Uint(self.max_peak_rss_kib)),
            (
                "max_attempts",
                JsonValue::Uint(u64::from(self.max_attempts)),
            ),
            (
                "max_proposals_per_job",
                JsonValue::from(self.max_proposals_per_job),
            ),
            (
                "max_proposal_bytes",
                JsonValue::Uint(self.max_proposal_bytes),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, SearchError> {
        let lim = Self {
            max_wall_ms: val
                .req_u64("max_wall_ms")
                .map_err(SearchError::CorruptExperimentalState)?,
            max_cpu_ms: val
                .req_u64("max_cpu_ms")
                .map_err(SearchError::CorruptExperimentalState)?,
            max_peak_rss_kib: val
                .req_u64("max_peak_rss_kib")
                .map_err(SearchError::CorruptExperimentalState)?,
            max_attempts: u32::try_from(
                val.req_u64("max_attempts")
                    .map_err(SearchError::CorruptExperimentalState)?,
            )
            .map_err(|_| {
                SearchError::CorruptExperimentalState("max_attempts exceeds u32".into())
            })?,
            max_proposals_per_job: usize::try_from(
                val.req_u64("max_proposals_per_job")
                    .map_err(SearchError::CorruptExperimentalState)?,
            )
            .map_err(|_| {
                SearchError::CorruptExperimentalState("max_proposals_per_job exceeds usize".into())
            })?,
            max_proposal_bytes: val
                .req_u64("max_proposal_bytes")
                .map_err(SearchError::CorruptExperimentalState)?,
        };
        lim.validate()?;
        Ok(lim)
    }
}

/// Read-only context handed to a Tier 3 [`ProducerAdapter`] on job dispatch.
///
/// Contains pinned contract + public profile snapshot + read-only verified artifact digests
/// and resource limits — NEVER a writable `.cas/` handle, private state, or activation rights.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProducerJobContext {
    pub job_id: String,
    pub producer_id: String,
    pub attempt: u32,
    pub contract: PinnedContractSnapshot,
    pub profile: ProfileSnapshot,
    pub limits: JobResourceLimits,
    pub existing_verified_artifact_digests: BTreeSet<Digest>,
}

/// Resource usage reported by a bounded producer execution (always cross-checked against
/// coordinator wall-clock measurement so untrusted producers cannot under-report).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct ProducerResourceUsage {
    pub wall_ms: u64,
    pub cpu_ms: u64,
    pub peak_rss_kib: u64,
    pub proposals_emitted: u64,
    pub bytes_emitted: u64,
}

impl ProducerResourceUsage {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("wall_ms", JsonValue::Uint(self.wall_ms)),
            ("cpu_ms", JsonValue::Uint(self.cpu_ms)),
            ("peak_rss_kib", JsonValue::Uint(self.peak_rss_kib)),
            ("proposals_emitted", JsonValue::Uint(self.proposals_emitted)),
            ("bytes_emitted", JsonValue::Uint(self.bytes_emitted)),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        Ok(Self {
            wall_ms: val.req_u64("wall_ms")?,
            cpu_ms: val.req_u64("cpu_ms")?,
            peak_rss_kib: val.req_u64("peak_rss_kib")?,
            proposals_emitted: val.req_u64("proposals_emitted")?,
            bytes_emitted: val.req_u64("bytes_emitted")?,
        })
    }
}

/// Outcome returned by a bounded [`ProducerAdapter`] job execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProducerOutcome {
    Produced {
        bundles: Vec<OfflineProposalBundle>,
        screening_notes: Vec<UnverifiedScreenRecord>,
        usage: ProducerResourceUsage,
    },
    NoCandidateFound {
        reason: String,
        screening_notes: Vec<UnverifiedScreenRecord>,
        usage: ProducerResourceUsage,
    },
    Cancelled {
        usage: ProducerResourceUsage,
    },
    Failed {
        retryable: bool,
        reason: String,
        usage: ProducerResourceUsage,
    },
}

/// Cooperative cancellation token passed to bounded Tier 3 producer workers.
#[derive(Debug, Clone)]
pub struct CancellationToken {
    cancelled: Arc<AtomicBool>,
}

impl CancellationToken {
    pub fn new() -> Self {
        Self {
            cancelled: Arc::new(AtomicBool::new(false)),
        }
    }

    pub fn cancel(&self) {
        self.cancelled.store(true, Ordering::SeqCst);
    }

    pub fn is_cancelled(&self) -> bool {
        self.cancelled.load(Ordering::SeqCst)
    }
}

impl Default for CancellationToken {
    fn default() -> Self {
        Self::new()
    }
}

/// Producer-independent adapter trait ready for `AU-S2` (non-interactive synthesizer),
/// `AU-M5` (production workload miner), and `AU-L3` (recursive search producer).
pub trait ProducerAdapter: Send + Sync {
    fn producer_id(&self) -> &str;
    fn supported_targets(&self) -> &[&str];
    fn run_job(&self, ctx: &ProducerJobContext, cancel: &CancellationToken) -> ProducerOutcome;
}
