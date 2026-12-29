//! v4 Multi-Node Cluster Deterministic Simulation Tester (`wrela dst --cluster`).
//!
//! Runs `1,000+` deterministic ticks of a multi-node cluster (`nodes >= 3f + 1` for BFT
//! `at_most f of N faulty`) under a single reproducible `SplitMix64` seed with:
//! - Priority event queue (`BinaryHeap<Reverse<NetworkEvent>>`) with deterministic tie-breaking
//! - Asymmetric directional network partitions (`partition[src][dst]`) with partial-synchrony healing
//! - Configurable packet drop, duplication, and reordering
//! - Bounded per-node clock skew (`±clock_skew_ms`)
//! - Pre-`fsync` and post-`fsync` power-cut crash/recovery (rolling back uncommitted WAL writes
//!   and resetting ephemeral RAM fields while preserving fsynced WAL durability)
//! - Byzantine peers actively injecting conflicting equivocating votes/messages
//! - Non-repudiable cryptographic equivocation blame proofs (`EquivocationBlameProof`) & slashing
//! - Per-tick verification of linearizable committed log prefix agreement (`2f + 1` quorum
//!   intersection) OR causal `happens-before` partial order, global state conservation/invariants,
//!   and bit-for-bit identical SHA-256 `trace_digest` on repeated runs with the same seed!
//! - Supports both the built-in BFT payment cluster state machine (matching
//!   `specs/machines/bft_payment_cluster.wrela`) and real verified RV64IM binaries executed per honest
//!   node via `wrela_admit::elf::run_verified_binary`.

use std::cmp::{Ordering, Reverse};
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use wrela_admit::cas::{
    CasStore, HostCapabilities, SelectionConstraints, TargetId, VerifiedPayload,
};
use wrela_admit::elf::{
    EffectRecord, ElfMode, Rv64ElfProfile, VerifiedRunOutput, encode_program_bytes,
    run_verified_binary, run_verified_binary_for_profile,
};
use wrela_admit::json::JsonValue;
use wrela_admit::kernel_id::CoreKernelId;
use wrela_policy::bridge::{to_admit_behavior_id, to_admit_deploy_id};
use wrela_serve_core::checkpoint::{
    BuiltinReprCodec, CanonicalCheckpoint, CanonicalStateField, CheckpointFieldDurability,
    CheckpointFieldSchema, ObservedStep, RepresentationCodec, SecretHandoffMeta,
};
use wrela_serve_core::outbox::{DispatchedEffect, OutboxEntry};
use wrela_serve_core::wasm_runner::{WasmLaunchConfig, WasmRunner};
use wrela_sidecars::validate_state_domain;
use wrela_spec::{
    CheckedSpec, Digest, Durability, Hasher, LoweredExtStmt, LoweredExtendedSpec, LoweredSpec,
    TopItem, sha256,
};

use crate::{
    SplitMix64, derive_dst_init_state, extract_spec_literal_hints, generate_sim_message_public,
};

const CLUSTER_TRACE_DOMAIN: &str = "wrela.dst.cluster.trace";
const CLUSTER_PROJECTION_DOMAIN: &str = "wrela.dst.cluster.behavior_projection";
const VOTE_SIG_DOMAIN: &str = "wrela.dst.cluster.vote";
const TX_DIGEST_DOMAIN: &str = "wrela.dst.cluster.tx";
const BFT_ACCOUNTS: usize = 16;
const BFT_INITIAL_SUPPLY: u64 = 1_000_000;
const MAX_SAFE_CLOCK_SKEW_MS: u64 = (i64::MAX as u64) / 2;
const PROPOSAL_INTERVAL_MS: i64 = 40;
const HEARTBEAT_INTERVAL_MS: i64 = 30;
const HEARTBEAT_TIMEOUT_MS: i64 = 110;
const VIEW_TIMEOUT_MS: i64 = 160;
const ROUND_TIMEOUT_DELTA_MS: i64 = 35;
const CAUSAL_PROPOSAL_INTERVAL_MS: i64 = 70;
const MSG_EXPIRY_MS: i64 = 160;
const MSG_FUTURE_SKEW_MS: i64 = 160;
const CAUSAL_QUIESCENCE_MAX_TICKS: u64 = 512;

/// Topology and fault-tolerance constraints extracted from a `CheckedSpec` (`deploy topology`
/// and `at_most f of N faulty` clauses).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SpecClusterTopology {
    pub topology_nodes: Option<usize>,
    pub at_most_faulty: Option<usize>,
    pub at_most_total: Option<usize>,
}

/// Extracts `deploy topology` node count `N` and `at_most f of N faulty` constraints from a
/// checked specification.
pub fn extract_spec_cluster_topology(checked: &CheckedSpec) -> SpecClusterTopology {
    let topology_nodes = checked
        .spec_meta
        .deploy_topology
        .as_ref()
        .and_then(|t| t.nodes)
        .and_then(|n| usize::try_from(n).ok());

    let mut at_most_faulty = None;
    let mut at_most_total = None;
    for item in &checked.ast.items {
        if let TopItem::Compose(c) = item
            && let Some(clause) = c.at_most.first()
        {
            at_most_faulty = usize::try_from(clause.faulty).ok();
            at_most_total = usize::try_from(clause.total).ok();
            break;
        }
    }

    SpecClusterTopology {
        topology_nodes,
        at_most_faulty,
        at_most_total,
    }
}

/// Target execution mode for verified-binary Cluster DST (`--target`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum ClusterTargetMode {
    #[default]
    Auto,
    Rv64Im,
    WasmInt,
    Mixed,
}

impl ClusterTargetMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::Rv64Im => "rv64im",
            Self::WasmInt => "wasm_int",
            Self::Mixed => "mixed",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "auto" => Ok(Self::Auto),
            "rv64" | "rv64im" => Ok(Self::Rv64Im),
            "wasm" | "wasm_int" | "wasm32" => Ok(Self::WasmInt),
            "mixed" | "dual" => Ok(Self::Mixed),
            other => Err(format!(
                "invalid --target '{other}' (expected auto|rv64im|wasm_int|mixed)"
            )),
        }
    }
}

/// Active per-node execution backend in single- or mixed-target Cluster DST.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ActiveClusterTarget {
    Rv64,
    Wasm,
}

/// Verified RV64IM target candidate bound to a `.cas/` admission receipt.
#[derive(Debug, Clone)]
pub struct Rv64TargetCandidate {
    pub receipt_id: wrela_admit::sha256::Digest,
    pub target_id: TargetId,
    pub repr_codec: BuiltinReprCodec,
    pub profile: Rv64ElfProfile,
    pub words: Vec<u32>,
    pub allow_zkr: bool,
    pub state_words: usize,
}

/// Verified isolated Wasm target candidate bound to a `.cas/` admission receipt.
#[derive(Debug, Clone)]
pub struct WasmTargetCandidate {
    pub receipt_id: wrela_admit::sha256::Digest,
    pub target_id: TargetId,
    pub repr_codec: BuiltinReprCodec,
    pub wasm_bytes: Vec<u8>,
    pub cas_root: PathBuf,
    pub kernel_id: CoreKernelId,
    pub repo_root: Option<PathBuf>,
    pub wasm_policy: WasmLaunchConfig,
    pub state_words: usize,
    pub canonical_handler_abi: bool,
}

/// Lightweight handler and effect descriptor for canonical transition specs in Cluster DST.
#[derive(Debug, Clone)]
pub struct ClusterTxProfile {
    pub handlers: Vec<(u64, Vec<String>)>,
    pub valid_effect_tags: BTreeSet<u64>,
    pub effect_names: Vec<String>,
}

/// Options for building a `.cas/`-verified single-target or mixed-target Cluster DST backend.
#[derive(Debug, Clone)]
pub struct VerifiedClusterBackendOptions {
    pub target_mode: ClusterTargetMode,
    pub pinned_receipt: Option<wrela_admit::sha256::Digest>,
    pub swap_receipt: Option<wrela_admit::sha256::Digest>,
    pub primary_repr: BuiltinReprCodec,
    pub swap_repr: BuiltinReprCodec,
    pub swap_interval_commits: u64,
    pub inject_interrupted_swap_rate: u8,
    pub wasm_policy: WasmLaunchConfig,
    pub repo_root: Option<PathBuf>,
    pub allow_budget_mismatch: bool,
    pub explicit_init: Option<Vec<u64>>,
}

impl Default for VerifiedClusterBackendOptions {
    fn default() -> Self {
        Self {
            target_mode: ClusterTargetMode::Auto,
            pinned_receipt: None,
            swap_receipt: None,
            primary_repr: BuiltinReprCodec::Direct,
            swap_repr: BuiltinReprCodec::Direct,
            swap_interval_commits: 3,
            inject_interrupted_swap_rate: 25,
            wasm_policy: WasmLaunchConfig::default(),
            repo_root: None,
            allow_budget_mismatch: false,
            explicit_init: None,
        }
    }
}

/// Structured result of confirming a labeled negative candidate fixture is rejected fail-closed
/// without installing any unverified artifact into `.cas/`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NegativeFixtureReport {
    pub fixture_path: String,
    pub fixture_sha256: Digest,
    pub behavior_id: String,
    pub rejected_fail_closed: bool,
    pub cas_unmodified: bool,
    pub rejection_reason: String,
}

impl NegativeFixtureReport {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("mode", JsonValue::from("negative_fixture_check")),
            ("fixture_path", JsonValue::from(self.fixture_path.as_str())),
            (
                "fixture_sha256",
                JsonValue::Str(self.fixture_sha256.to_hex()),
            ),
            ("behavior_id", JsonValue::from(self.behavior_id.as_str())),
            (
                "rejected_fail_closed",
                JsonValue::Bool(self.rejected_fail_closed),
            ),
            ("cas_unmodified", JsonValue::Bool(self.cas_unmodified)),
            (
                "rejection_reason",
                JsonValue::from(self.rejection_reason.as_str()),
            ),
        ])
    }
}

fn snapshot_cas_entries(cas_root: &Path) -> BTreeSet<PathBuf> {
    fn walk(dir: &Path, root: &Path, out: &mut BTreeSet<PathBuf>) {
        if let Ok(rd) = fs::read_dir(dir) {
            for ent in rd.flatten() {
                let p = ent.path();
                if let Ok(rel) = p.strip_prefix(root) {
                    out.insert(rel.to_path_buf());
                }
                if p.is_dir() {
                    walk(&p, root, out);
                }
            }
        }
    }
    let mut out = BTreeSet::new();
    if cas_root.is_dir() {
        walk(cas_root, cas_root, &mut out);
    }
    out
}

/// Verifies fail-closed that an unverified or tampered candidate binary at `fixture_path`
/// is rejected against `.cas/` without installing or modifying any `.cas/` state.
pub fn verify_negative_candidate_fixture(
    fixture_path: &Path,
    behavior_id: wrela_admit::sha256::BehaviorId,
    cas: &CasStore,
    kernel_id: CoreKernelId,
    repo_root: Option<&Path>,
) -> Result<NegativeFixtureReport, String> {
    let bytes = fs::read(fixture_path).map_err(|e| {
        format!(
            "failed to read --negative-fixture {}: {e}",
            fixture_path.display()
        )
    })?;
    let fixture_sha = sha256(&bytes);
    let admit_sha = wrela_admit::sha256::Digest::from_bytes(*fixture_sha.as_bytes());
    let before_cas = snapshot_cas_entries(cas.root());

    // 1. Check whether this raw candidate digest exists as a verified executable in `.cas/`.
    let mut matched_verified = false;
    if let Ok(Some((_, _, index))) = cas.read_candidate_index(behavior_id) {
        let host_caps = HostCapabilities::rv64_and_wasm_default();
        for cand in index.candidates.values() {
            if cand.artifact_sha256 == admit_sha {
                let constraints = SelectionConstraints {
                    pinned_receipt_id: Some(cand.receipt_id),
                    ..SelectionConstraints::default()
                };
                if cas
                    .select_and_load_verified_executable(
                        behavior_id,
                        &constraints,
                        Some(&host_caps),
                        kernel_id,
                        repo_root,
                    )
                    .is_ok()
                {
                    matched_verified = true;
                    break;
                }
            }
        }
    }

    // 2. Also verify pinning the raw artifact digest as a receipt ID fails closed.
    let pin_constraints = SelectionConstraints {
        pinned_receipt_id: Some(admit_sha),
        ..SelectionConstraints::default()
    };
    let host_caps = HostCapabilities::rv64_and_wasm_default();
    let pin_err = cas.select_and_load_verified_executable(
        behavior_id,
        &pin_constraints,
        Some(&host_caps),
        kernel_id,
        repo_root,
    );
    let after_cas = snapshot_cas_entries(cas.root());
    let cas_unmodified = before_cas == after_cas;

    if matched_verified || pin_err.is_ok() {
        return Err(format!(
            "NEGATIVE FIXTURE CHECK FAILED: candidate {} ({fixture_sha}) unexpectedly passed .cas/ verification",
            fixture_path.display()
        ));
    }
    if !cas_unmodified {
        return Err(
            "NEGATIVE FIXTURE CHECK FAILED: .cas/ store was unexpectedly modified during negative check"
                .into(),
        );
    }

    let rejection_reason = format!(
        "unverified/tampered candidate {} (sha256={fixture_sha}) rejected by .cas/ verification gate: {}",
        fixture_path.display(),
        pin_err.unwrap_err()
    );
    Ok(NegativeFixtureReport {
        fixture_path: fixture_path.display().to_string(),
        fixture_sha256: fixture_sha,
        behavior_id: behavior_id.to_hex(),
        rejected_fail_closed: true,
        cas_unmodified,
        rejection_reason,
    })
}

/// Resolves a cryptographically verified RV64 binary from `.cas/heads/app/<behavior_id>` via
/// `CasStore::resolve_verified_app_binary` and constructs a `ClusterNodeBackend::VerifiedRv64Binary`
/// bound to `checked` (with durable/ephemeral crash masks and lowered domain checking).
pub fn build_verified_cluster_backend(
    checked: CheckedSpec,
    cas: &CasStore,
    kernel_id: CoreKernelId,
    allow_budget_mismatch: bool,
    explicit_init: Option<Vec<u64>>,
) -> Result<ClusterNodeBackend, String> {
    build_verified_cluster_backend_with_options(
        checked,
        cas,
        kernel_id,
        &VerifiedClusterBackendOptions {
            target_mode: ClusterTargetMode::Rv64Im,
            allow_budget_mismatch,
            explicit_init,
            ..VerifiedClusterBackendOptions::default()
        },
    )
}

#[allow(clippy::too_many_arguments)]
fn load_verified_target_for_cluster(
    spec_name: &str,
    behavior_id: wrela_admit::sha256::BehaviorId,
    deploy_id: Option<wrela_admit::sha256::DeployId>,
    cas: &CasStore,
    kernel_id: CoreKernelId,
    repo_root: Option<&Path>,
    target_name: Option<&str>,
    pinned_receipt_id: Option<wrela_admit::sha256::Digest>,
    allow_budget_mismatch: bool,
) -> Result<wrela_admit::cas::VerifiedExecutable, String> {
    let constraints = SelectionConstraints {
        target_name: target_name.map(ToOwned::to_owned),
        pinned_receipt_id,
        ..SelectionConstraints::default()
    };
    let host_caps = HostCapabilities::rv64_and_wasm_default();
    let verified = cas
        .select_and_load_verified_executable(
            behavior_id,
            &constraints,
            Some(&host_caps),
            kernel_id,
            repo_root,
        )
        .map_err(|e| format!("failed to load verified binary for '{spec_name}': {e}"))?;
    if !allow_budget_mismatch
        && let Some(did) = deploy_id
        && verified.receipt.body.deploy_id != Some(did)
    {
        return Err(format!(
            "verified receipt {} deploy_id mismatch for '{spec_name}' (pass --allow-budget-mismatch to override)",
            verified.receipt.receipt_id
        ));
    }
    Ok(verified)
}

/// Resolves verified RV64IM, Wasm (`wasm_int`), or Mixed (`rv64im` + `wasm_int`) candidate(s)
/// from `.cas/` for a stateful `CheckedSpec` fail-closed.
pub fn build_verified_cluster_backend_with_options(
    checked: CheckedSpec,
    cas: &CasStore,
    kernel_id: CoreKernelId,
    opts: &VerifiedClusterBackendOptions,
) -> Result<ClusterNodeBackend, String> {
    if matches!(checked.lowered, LoweredSpec::Pure(_)) {
        return Err(format!(
            "`wrela dst --cluster --spec` requires a stateful machine or compose spec; '{}' is pure",
            checked.name()
        ));
    }

    let fields = checked.state_fields();
    let init_state = match opts.explicit_init.as_ref() {
        Some(v) => {
            if v.len() != checked.lowered.state_word_count() {
                return Err(format!(
                    "--init-state length ({}) != spec state_word_count ({})",
                    v.len(),
                    checked.lowered.state_word_count()
                ));
            }
            v.clone()
        }
        None => derive_dst_init_state(&checked.lowered, fields),
    };
    let mut durable_mask = vec![false; init_state.len()];
    for field in fields {
        let is_dur = field.durability == Durability::Durable;
        for idx in field.offset..field.offset + field.word_count {
            if idx < durable_mask.len() {
                durable_mask[idx] = is_dur;
            }
        }
    }
    let bid = to_admit_behavior_id(checked.behavior_id);
    let did = Some(to_admit_deploy_id(checked.deploy_id));
    let max_effects = checked.max_effects() as usize;
    let label = checked.name().to_string();

    build_backend_from_cas_resolution(
        label,
        bid,
        did,
        init_state,
        max_effects,
        durable_mask,
        Some(Box::new(checked)),
        None,
        false,
        cas,
        kernel_id,
        opts,
    )
}

/// Resolves verified RV64IM, Wasm (`wasm_int`), or Mixed (`rv64im` + `wasm_int`) candidate(s)
/// from `.cas/` for a canonical `transition` specification fail-closed.
pub fn build_verified_canonical_cluster_backend(
    spec_bytes: &[u8],
    defaults_bytes: &[u8],
    cas: &CasStore,
    kernel_id: CoreKernelId,
    opts: &VerifiedClusterBackendOptions,
) -> Result<ClusterNodeBackend, String> {
    let checked = wrela_spec::canonical::check_canonical_bytes(spec_bytes, defaults_bytes, &[])
        .map_err(|e| format!("canonical spec check failed: {e}"))?;
    let wrela_spec::canonical::CanonBehavior::Transition(ref tr) = checked.bundle.behavior else {
        return Err(format!(
            "`wrela dst --cluster --spec` requires a stateful `transition` specification; '{}' is '{}'",
            checked.name(),
            checked.kind_str()
        ));
    };
    let default_init: Vec<u64> = tr
        .states
        .iter()
        .map(|s| match &s.init {
            wrela_spec::canonical::CanonExpr::U64Lit(v) => *v,
            wrela_spec::canonical::CanonExpr::BoolLit(b) => u64::from(*b),
            _ => 0,
        })
        .collect();
    let init_state = match opts.explicit_init.as_ref() {
        Some(v) => {
            if v.len() != default_init.len() {
                return Err(format!(
                    "--init-state length ({}) != canonical state word count ({})",
                    v.len(),
                    default_init.len()
                ));
            }
            v.clone()
        }
        None => default_init,
    };
    let durable_mask: Vec<bool> = tr
        .states
        .iter()
        .map(|s| {
            matches!(
                s.durability,
                wrela_spec::canonical::CanonDurability::Durable
                    | wrela_spec::canonical::CanonDurability::Secret
            )
        })
        .collect();
    let mut handlers = Vec::with_capacity(tr.handlers.len());
    let mut effect_names: Vec<String> = Vec::new();
    let mut valid_effect_tags = BTreeSet::new();
    for (idx, h) in tr.handlers.iter().enumerate() {
        handlers.push((
            idx as u64,
            h.params.iter().map(|p| p.name.clone()).collect(),
        ));
        for eff in &h.emits {
            if let Some(pos) = effect_names.iter().position(|n| n == &eff.name) {
                valid_effect_tags.insert(pos as u64);
            } else {
                let tag = effect_names.len() as u64;
                effect_names.push(eff.name.clone());
                valid_effect_tags.insert(tag);
            }
        }
    }
    let tx_profile = Some(ClusterTxProfile {
        handlers,
        valid_effect_tags,
        effect_names,
    });
    let bid = to_admit_behavior_id(checked.behavior_id);
    let did = checked
        .bundle
        .deploy
        .as_ref()
        .map(|_| to_admit_deploy_id(checked.deploy_id));
    let max_effects = checked.max_effects() as usize;

    build_backend_from_cas_resolution(
        tr.name.clone(),
        bid,
        did,
        init_state,
        max_effects,
        durable_mask,
        None,
        tx_profile,
        true,
        cas,
        kernel_id,
        opts,
    )
}

#[allow(clippy::too_many_arguments)]
fn build_backend_from_cas_resolution(
    label: String,
    behavior_id: wrela_admit::sha256::BehaviorId,
    deploy_id: Option<wrela_admit::sha256::DeployId>,
    init_state: Vec<u64>,
    max_effects: usize,
    durable_mask: Vec<bool>,
    checked: Option<Box<CheckedSpec>>,
    tx_profile: Option<ClusterTxProfile>,
    canonical_handler_abi: bool,
    cas: &CasStore,
    kernel_id: CoreKernelId,
    opts: &VerifiedClusterBackendOptions,
) -> Result<ClusterNodeBackend, String> {
    let state_words = init_state.len();
    match opts.target_mode {
        ClusterTargetMode::Mixed => {
            let rv64_verified = load_verified_target_for_cluster(
                &label,
                behavior_id,
                deploy_id,
                cas,
                kernel_id,
                opts.repo_root.as_deref(),
                Some("rv64im"),
                opts.pinned_receipt,
                opts.allow_budget_mismatch,
            )?;
            let rv64_receipt_id = rv64_verified.receipt.receipt_id;
            let rv64_target_id = rv64_verified.target.target_id();
            let rv64_allow_zkr = rv64_verified.target.allows_zkr();
            let (profile, words) = rv64_verified
                .into_rv64_parts()
                .map_err(|e| format!("mixed primary candidate for '{label}' is not RV64: {e}"))?;

            let wasm_verified = load_verified_target_for_cluster(
                &label,
                behavior_id,
                deploy_id,
                cas,
                kernel_id,
                opts.repo_root.as_deref(),
                Some("wasm_int"),
                opts.swap_receipt,
                opts.allow_budget_mismatch,
            )?;
            let wasm_receipt_id = wasm_verified.receipt.receipt_id;
            let wasm_target_id = wasm_verified.target.target_id();
            let VerifiedPayload::Wasm { raw_bytes } = wasm_verified.payload else {
                return Err(format!(
                    "mixed swap candidate for '{label}' is not a verified Wasm module"
                ));
            };

            Ok(ClusterNodeBackend::MixedVerifiedBackends {
                label,
                behavior_id,
                rv64: Rv64TargetCandidate {
                    receipt_id: rv64_receipt_id,
                    target_id: rv64_target_id,
                    repr_codec: opts.primary_repr,
                    profile,
                    words,
                    allow_zkr: rv64_allow_zkr,
                    state_words,
                },
                wasm: WasmTargetCandidate {
                    receipt_id: wasm_receipt_id,
                    target_id: wasm_target_id,
                    repr_codec: opts.swap_repr,
                    wasm_bytes: raw_bytes,
                    cas_root: cas.root().to_path_buf(),
                    kernel_id,
                    repo_root: opts.repo_root.clone(),
                    wasm_policy: opts.wasm_policy.clone(),
                    state_words,
                    canonical_handler_abi,
                },
                swap_interval_commits: opts.swap_interval_commits.max(1),
                inject_interrupted_swap_rate: opts.inject_interrupted_swap_rate,
                init_state,
                max_effects,
                durable_mask,
                checked,
                tx_profile,
                conserved_slice: None,
            })
        }
        ClusterTargetMode::WasmInt => {
            let verified = load_verified_target_for_cluster(
                &label,
                behavior_id,
                deploy_id,
                cas,
                kernel_id,
                opts.repo_root.as_deref(),
                Some("wasm_int"),
                opts.pinned_receipt,
                opts.allow_budget_mismatch,
            )?;
            let receipt_id = verified.receipt.receipt_id;
            let target_id = verified.target.target_id();
            let VerifiedPayload::Wasm { raw_bytes } = verified.payload else {
                return Err(format!(
                    "cluster candidate for '{label}' is not a verified Wasm module"
                ));
            };
            Ok(ClusterNodeBackend::VerifiedWasmBinary {
                label,
                wasm: WasmTargetCandidate {
                    receipt_id,
                    target_id,
                    repr_codec: opts.primary_repr,
                    wasm_bytes: raw_bytes,
                    cas_root: cas.root().to_path_buf(),
                    kernel_id,
                    repo_root: opts.repo_root.clone(),
                    wasm_policy: opts.wasm_policy.clone(),
                    state_words,
                    canonical_handler_abi,
                },
                init_state,
                max_effects,
                durable_mask,
                checked,
                tx_profile,
                conserved_slice: None,
            })
        }
        ClusterTargetMode::Rv64Im => {
            let verified = load_verified_target_for_cluster(
                &label,
                behavior_id,
                deploy_id,
                cas,
                kernel_id,
                opts.repo_root.as_deref(),
                Some("rv64im"),
                opts.pinned_receipt,
                opts.allow_budget_mismatch,
            )?;
            let receipt_id = verified.receipt.receipt_id;
            let target_id = verified.target.target_id();
            let allow_zkr = verified.target.allows_zkr();
            let (profile, words) = verified
                .into_rv64_parts()
                .map_err(|e| format!("cluster node '{label}' is not RV64: {e}"))?;
            Ok(ClusterNodeBackend::VerifiedRv64Candidate {
                label,
                rv64: Rv64TargetCandidate {
                    receipt_id,
                    target_id,
                    repr_codec: opts.primary_repr,
                    profile,
                    words,
                    allow_zkr,
                    state_words,
                },
                init_state,
                max_effects,
                durable_mask,
                checked,
                tx_profile,
                conserved_slice: None,
            })
        }
        ClusterTargetMode::Auto => {
            let verified = load_verified_target_for_cluster(
                &label,
                behavior_id,
                deploy_id,
                cas,
                kernel_id,
                opts.repo_root.as_deref(),
                None,
                opts.pinned_receipt,
                opts.allow_budget_mismatch,
            )?;
            let receipt_id = verified.receipt.receipt_id;
            let target_id = verified.target.target_id();
            let allow_zkr = verified.target.allows_zkr();
            match verified.payload {
                VerifiedPayload::Rv64 { profile, words } => {
                    Ok(ClusterNodeBackend::VerifiedRv64Candidate {
                        label,
                        rv64: Rv64TargetCandidate {
                            receipt_id,
                            target_id,
                            repr_codec: opts.primary_repr,
                            profile,
                            words,
                            allow_zkr,
                            state_words,
                        },
                        init_state,
                        max_effects,
                        durable_mask,
                        checked,
                        tx_profile,
                        conserved_slice: None,
                    })
                }
                VerifiedPayload::Wasm { raw_bytes } => Ok(ClusterNodeBackend::VerifiedWasmBinary {
                    label,
                    wasm: WasmTargetCandidate {
                        receipt_id,
                        target_id,
                        repr_codec: opts.primary_repr,
                        wasm_bytes: raw_bytes,
                        cas_root: cas.root().to_path_buf(),
                        kernel_id,
                        repo_root: opts.repo_root.clone(),
                        wasm_policy: opts.wasm_policy.clone(),
                        state_words,
                        canonical_handler_abi,
                    },
                    init_state,
                    max_effects,
                    durable_mask,
                    checked,
                    tx_profile,
                    conserved_slice: None,
                }),
            }
        }
    }
}

/// Consistency semantics verified on every tick of multi-node Cluster DST.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConsistencyModel {
    Linearizable,
    Causal,
}

impl ConsistencyModel {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Linearizable => "linearizable",
            Self::Causal => "causal",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "linearizable" | "linear" | "bft" => Ok(Self::Linearizable),
            "causal" | "happens-before" => Ok(Self::Causal),
            other => Err(format!(
                "invalid --consistency '{other}' (expected 'linearizable' or 'causal')"
            )),
        }
    }
}

/// Execution backend run by each honest cluster node upon quorum-certified commit.
#[derive(Debug, Clone)]
pub enum ClusterNodeBackend {
    /// Built-in quorum-replicated BFT payment ledger matching `specs/machines/bft_payment_cluster.wrela`:
    /// 16 durable balances conserving `1_000_000` plus durable WAL + ephemeral working state.
    BftPaymentLedger,
    /// Real verified RV64IM binary executed via `wrela_admit::elf::run_verified_binary` on every
    /// honest node's committed transition, with durable/ephemeral crash separation.
    VerifiedRv64Binary {
        label: String,
        words: Vec<u32>,
        init_state: Vec<u64>,
        max_effects: usize,
        /// Per-word durability mask (`true` = durable across crashes, `false` = ephemeral reset).
        durable_mask: Vec<bool>,
        /// Optional `CheckedSpec` for full lowered domain invariant checking on every tick.
        checked: Option<Box<CheckedSpec>>,
        /// Optional conservation check over durable balance word slice `[offset..offset+len]`.
        conserved_slice: Option<(usize, usize)>,
    },
    /// Real verified RV64IM binary with full target candidate metadata (`repr_codec`,
    /// `profile`, `allow_zkr`, and canonical `tx_profile`), mirroring `VerifiedWasmBinary`.
    VerifiedRv64Candidate {
        label: String,
        rv64: Rv64TargetCandidate,
        init_state: Vec<u64>,
        max_effects: usize,
        durable_mask: Vec<bool>,
        checked: Option<Box<CheckedSpec>>,
        tx_profile: Option<ClusterTxProfile>,
        conserved_slice: Option<(usize, usize)>,
    },
    /// Real verified Wasm binary executed via a warm resident isolated `WasmRunner`
    /// (`bwrap` + `seccomp-bpf` + `wasmtime` + `.cas/`-verified `frame_adapter.wasm`).
    VerifiedWasmBinary {
        label: String,
        wasm: WasmTargetCandidate,
        init_state: Vec<u64>,
        max_effects: usize,
        durable_mask: Vec<bool>,
        checked: Option<Box<CheckedSpec>>,
        tx_profile: Option<ClusterTxProfile>,
        conserved_slice: Option<(usize, usize)>,
    },
    /// Mixed cross-target verified backend holding both an RV64IM receipt and a Wasm receipt
    /// for the same `BehaviorId` and deterministically hot-swapping honest nodes across
    /// `rv64im <-> wasm_int` via the canonical checkpoint protocol under faults.
    MixedVerifiedBackends {
        label: String,
        behavior_id: wrela_admit::sha256::BehaviorId,
        rv64: Rv64TargetCandidate,
        wasm: WasmTargetCandidate,
        swap_interval_commits: u64,
        inject_interrupted_swap_rate: u8,
        init_state: Vec<u64>,
        max_effects: usize,
        durable_mask: Vec<bool>,
        checked: Option<Box<CheckedSpec>>,
        tx_profile: Option<ClusterTxProfile>,
        conserved_slice: Option<(usize, usize)>,
    },
}

impl ClusterNodeBackend {
    pub fn label(&self) -> &str {
        match self {
            Self::BftPaymentLedger => "bft_payment_ledger",
            Self::VerifiedRv64Binary { label, .. }
            | Self::VerifiedRv64Candidate { label, .. }
            | Self::VerifiedWasmBinary { label, .. }
            | Self::MixedVerifiedBackends { label, .. } => label.as_str(),
        }
    }

    fn initial_state(&self) -> Vec<u64> {
        match self {
            Self::BftPaymentLedger => {
                let mut bal = vec![BFT_INITIAL_SUPPLY / (BFT_ACCOUNTS as u64); BFT_ACCOUNTS];
                let rem = BFT_INITIAL_SUPPLY % (BFT_ACCOUNTS as u64);
                bal[0] += rem;
                bal
            }
            Self::VerifiedRv64Binary { init_state, .. }
            | Self::VerifiedRv64Candidate { init_state, .. }
            | Self::VerifiedWasmBinary { init_state, .. }
            | Self::MixedVerifiedBackends { init_state, .. } => init_state.clone(),
        }
    }

    fn initial_active_target(&self, node_id: usize) -> ActiveClusterTarget {
        match self {
            Self::BftPaymentLedger
            | Self::VerifiedRv64Binary { .. }
            | Self::VerifiedRv64Candidate { .. } => ActiveClusterTarget::Rv64,
            Self::VerifiedWasmBinary { .. } => ActiveClusterTarget::Wasm,
            Self::MixedVerifiedBackends { .. } => {
                if node_id.is_multiple_of(2) {
                    ActiveClusterTarget::Rv64
                } else {
                    ActiveClusterTarget::Wasm
                }
            }
        }
    }

    fn repr_codec_for_target(&self, target: ActiveClusterTarget) -> BuiltinReprCodec {
        match self {
            Self::BftPaymentLedger | Self::VerifiedRv64Binary { .. } => BuiltinReprCodec::Direct,
            Self::VerifiedRv64Candidate { rv64, .. } => rv64.repr_codec,
            Self::VerifiedWasmBinary { wasm, .. } => wasm.repr_codec,
            Self::MixedVerifiedBackends { rv64, wasm, .. } => match target {
                ActiveClusterTarget::Rv64 => rv64.repr_codec,
                ActiveClusterTarget::Wasm => wasm.repr_codec,
            },
        }
    }

    fn durable_mask_slice(&self) -> Option<&[bool]> {
        match self {
            Self::BftPaymentLedger => None,
            Self::VerifiedRv64Binary { durable_mask, .. }
            | Self::VerifiedRv64Candidate { durable_mask, .. }
            | Self::VerifiedWasmBinary { durable_mask, .. }
            | Self::MixedVerifiedBackends { durable_mask, .. } => Some(durable_mask.as_slice()),
        }
    }

    fn checked_spec(&self) -> Option<&CheckedSpec> {
        match self {
            Self::BftPaymentLedger => None,
            Self::VerifiedRv64Binary { checked, .. }
            | Self::VerifiedRv64Candidate { checked, .. }
            | Self::VerifiedWasmBinary { checked, .. }
            | Self::MixedVerifiedBackends { checked, .. } => checked.as_deref(),
        }
    }

    fn tx_profile(&self) -> Option<&ClusterTxProfile> {
        match self {
            Self::BftPaymentLedger | Self::VerifiedRv64Binary { .. } => None,
            Self::VerifiedRv64Candidate { tx_profile, .. }
            | Self::VerifiedWasmBinary { tx_profile, .. }
            | Self::MixedVerifiedBackends { tx_profile, .. } => tx_profile.as_ref(),
        }
    }

    fn max_effects_cap(&self) -> usize {
        match self {
            Self::BftPaymentLedger => 0,
            Self::VerifiedRv64Binary { max_effects, .. }
            | Self::VerifiedRv64Candidate { max_effects, .. }
            | Self::VerifiedWasmBinary { max_effects, .. }
            | Self::MixedVerifiedBackends { max_effects, .. } => *max_effects,
        }
    }

    fn num_accounts(&self) -> u64 {
        match self {
            Self::BftPaymentLedger => BFT_ACCOUNTS as u64,
            Self::VerifiedRv64Binary {
                init_state,
                conserved_slice,
                ..
            }
            | Self::VerifiedRv64Candidate {
                init_state,
                conserved_slice,
                ..
            }
            | Self::VerifiedWasmBinary {
                init_state,
                conserved_slice,
                ..
            }
            | Self::MixedVerifiedBackends {
                init_state,
                conserved_slice,
                ..
            } => conserved_slice
                .map(|(_, len)| len as u64)
                .unwrap_or(init_state.len() as u64)
                .max(2),
        }
    }

    fn binary_sha256(&self) -> Option<Digest> {
        match self {
            Self::BftPaymentLedger => None,
            Self::VerifiedRv64Binary { words, .. } => Some(sha256(&encode_program_bytes(words))),
            Self::VerifiedRv64Candidate { rv64, .. } => {
                Some(sha256(&encode_program_bytes(&rv64.words)))
            }
            Self::VerifiedWasmBinary { wasm, .. } => Some(sha256(&wasm.wasm_bytes)),
            Self::MixedVerifiedBackends { rv64, wasm, .. } => {
                let mut h = Hasher::new();
                h.update_domain("wrela.dst.cluster.mixed_binary");
                h.update(sha256(&encode_program_bytes(&rv64.words)).as_bytes());
                h.update(sha256(&wasm.wasm_bytes).as_bytes());
                Some(h.finalize())
            }
        }
    }

    fn is_verified_binary_mode(&self) -> bool {
        !matches!(self, Self::BftPaymentLedger)
    }

    fn has_ephemeral_words(&self) -> bool {
        match self {
            Self::BftPaymentLedger => false,
            Self::VerifiedRv64Binary { durable_mask, .. }
            | Self::VerifiedRv64Candidate { durable_mask, .. }
            | Self::VerifiedWasmBinary { durable_mask, .. }
            | Self::MixedVerifiedBackends { durable_mask, .. } => durable_mask.iter().any(|&d| !d),
        }
    }

    fn reset_ephemeral_words(&self, durable: &[u64]) -> Vec<u64> {
        match self {
            Self::BftPaymentLedger => durable.to_vec(),
            Self::VerifiedRv64Binary {
                init_state,
                durable_mask,
                ..
            }
            | Self::VerifiedRv64Candidate {
                init_state,
                durable_mask,
                ..
            }
            | Self::VerifiedWasmBinary {
                init_state,
                durable_mask,
                ..
            }
            | Self::MixedVerifiedBackends {
                init_state,
                durable_mask,
                ..
            } => {
                let mut out = durable.to_vec();
                for (idx, (&is_dur, &init_w)) in
                    durable_mask.iter().zip(init_state.iter()).enumerate()
                {
                    if !is_dur && idx < out.len() {
                        out[idx] = init_w;
                    }
                }
                out
            }
        }
    }

    fn project_canonical_state(
        &self,
        durable_words: &[u64],
        target: ActiveClusterTarget,
    ) -> Result<Vec<CanonicalStateField>, String> {
        let codec = self.repr_codec_for_target(target);
        codec.export_public(durable_words)
    }
}

/// Configuration for multi-node Cluster DST (`run_cluster_dst`).
#[derive(Debug, Clone)]
pub struct ClusterDstConfig {
    pub nodes: usize,
    pub faulty: usize,
    pub ticks: u64,
    pub seed: u64,
    pub partition_rate: u8,
    pub drop_rate: u8,
    pub dup_rate: u8,
    pub reorder_rate: u8,
    pub crash_rate: u8,
    pub clock_skew_ms: u64,
    pub byzantine_rate: u8,
    pub consistency: ConsistencyModel,
    pub backend: ClusterNodeBackend,
}

impl Default for ClusterDstConfig {
    fn default() -> Self {
        Self {
            nodes: 4,
            faulty: 1,
            ticks: 1000,
            seed: 1,
            partition_rate: 15,
            drop_rate: 10,
            dup_rate: 10,
            reorder_rate: 20,
            crash_rate: 10,
            clock_skew_ms: 50,
            byzantine_rate: 35,
            consistency: ConsistencyModel::Linearizable,
            backend: ClusterNodeBackend::BftPaymentLedger,
        }
    }
}

/// Non-repudiable cryptographic evidence proving a Byzantine node equivocated
/// (signed two distinct digests for the same consensus/causal slot).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct EquivocationBlameProof {
    pub culprit: usize,
    pub phase: u8,
    pub view: u64,
    pub seq: u64,
    pub digest_a: u64,
    pub digest_b: u64,
    pub sig_a: Digest,
    pub sig_b: Digest,
    pub detected_by: usize,
    pub detected_tick: u64,
}

impl EquivocationBlameProof {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("culprit", JsonValue::from(self.culprit)),
            ("phase", JsonValue::Uint(u64::from(self.phase))),
            ("view", JsonValue::Uint(self.view)),
            ("seq", JsonValue::Uint(self.seq)),
            ("digest_a", JsonValue::Uint(self.digest_a)),
            ("digest_b", JsonValue::Uint(self.digest_b)),
            ("sig_a", JsonValue::Str(self.sig_a.to_hex())),
            ("sig_b", JsonValue::Str(self.sig_b.to_hex())),
            ("detected_by", JsonValue::from(self.detected_by)),
            ("detected_tick", JsonValue::Uint(self.detected_tick)),
        ])
    }
}

/// Negative-testing probes that inject a simulated storage/state/cert fault on an honest node
/// to verify that `ClusterDst`'s per-tick invariant checker detects it as a hard safety violation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClusterSafetyProbe {
    /// Normal honest execution (no checker-defeat fault injected).
    None,
    /// Drops the last entry from an honest node's committed WAL after >= 2 commits.
    DropCommittedWalEntry,
    /// Mutates the digest of entry 0 in an honest node's committed WAL after >= 1 commit.
    MutateCommittedWalEntry,
    /// Corrupts an honest node's `durable_state` (preserving conserved sum) without changing log length.
    CorruptDurableState,
    /// Strips quorum signatures from a stored `CausalCert` on an honest node after >= 1 causal commit.
    ForgeCausalCert,
    /// Corrupts one honest node's `durable_state` after Causal quiescence to verify that
    /// Causal state convergence verification catches non-convergent durable states.
    DivergeCausalState,
}

/// Final per-node state summary included in `ClusterDstReport`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClusterNodeSummary {
    pub node_id: usize,
    pub is_byzantine: bool,
    pub committed_len: usize,
    pub final_state: Vec<u64>,
    pub final_live_state: Vec<u64>,
    pub clock_offset_ms: i64,
    pub slashed_mask: u64,
    pub pre_fsync_crashes: u64,
    pub post_fsync_crashes: u64,
    pub binary_executions: u64,
    pub rv64_executions: u64,
    pub wasm_executions: u64,
    pub target_swaps: u64,
    pub rejected_swaps: u64,
    pub pending_effects_recovered: u64,
}

impl ClusterNodeSummary {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("node_id", JsonValue::from(self.node_id)),
            ("is_byzantine", JsonValue::Bool(self.is_byzantine)),
            ("committed_len", JsonValue::from(self.committed_len)),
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
            (
                "final_live_state",
                JsonValue::Array(
                    self.final_live_state
                        .iter()
                        .copied()
                        .map(JsonValue::Uint)
                        .collect(),
                ),
            ),
            ("clock_offset_ms", JsonValue::Int(self.clock_offset_ms)),
            ("slashed_mask", JsonValue::Uint(self.slashed_mask)),
            ("pre_fsync_crashes", JsonValue::Uint(self.pre_fsync_crashes)),
            (
                "post_fsync_crashes",
                JsonValue::Uint(self.post_fsync_crashes),
            ),
            ("binary_executions", JsonValue::Uint(self.binary_executions)),
            ("rv64_executions", JsonValue::Uint(self.rv64_executions)),
            ("wasm_executions", JsonValue::Uint(self.wasm_executions)),
            ("target_swaps", JsonValue::Uint(self.target_swaps)),
            ("rejected_swaps", JsonValue::Uint(self.rejected_swaps)),
            (
                "pending_effects_recovered",
                JsonValue::Uint(self.pending_effects_recovered),
            ),
        ])
    }
}

/// Deterministic report returned by `run_cluster_dst`.
#[derive(Debug, Clone, Eq)]
pub struct ClusterDstReport {
    pub nodes: usize,
    pub faulty: usize,
    pub honest_nodes: usize,
    pub quorum_size: usize,
    pub ticks: u64,
    pub seed: u64,
    pub consistency: ConsistencyModel,
    pub backend_label: String,
    pub binary_sha256: Option<Digest>,
    pub proposals_sent: u64,
    pub messages_sent: u64,
    pub messages_delivered: u64,
    pub partition_events: u64,
    pub partition_drops: u64,
    pub packets_dropped: u64,
    pub packets_duplicated: u64,
    pub packets_reordered: u64,
    pub clock_skew_events: u64,
    pub view_changes: u64,
    pub clock_expired_messages: u64,
    pub pre_fsync_crashes: u64,
    pub post_fsync_crashes: u64,
    pub byzantine_equivocations_injected: u64,
    pub blame_proofs_collected: u64,
    pub blame_proofs: Vec<EquivocationBlameProof>,
    pub binary_executions: u64,
    pub rv64_executions: u64,
    pub wasm_executions: u64,
    pub target_swaps: u64,
    pub rejected_swaps: u64,
    pub pending_effects_recovered: u64,
    pub effects_validated: u64,
    pub total_commits: u64,
    pub min_honest_committed: usize,
    pub max_honest_committed: usize,
    pub causal_edges_verified: u64,
    pub causal_converged: bool,
    pub quiescence_ticks: u64,
    pub incremental_cert_verifications: u64,
    pub safety_checks_passed: u64,
    pub safety_violations: u64,
    pub node_summaries: Vec<ClusterNodeSummary>,
    pub trace_digest: Digest,
    pub behavior_projection_sha256: Digest,
    pub trace_events: u64,
    pub trace_bytes: u64,
    pub wall_time_ms: u64,
}

impl PartialEq for ClusterDstReport {
    fn eq(&self, other: &Self) -> bool {
        // Compare every deterministic simulation output field; exclude host `wall_time_ms`.
        self.nodes == other.nodes
            && self.faulty == other.faulty
            && self.honest_nodes == other.honest_nodes
            && self.quorum_size == other.quorum_size
            && self.ticks == other.ticks
            && self.seed == other.seed
            && self.consistency == other.consistency
            && self.backend_label == other.backend_label
            && self.binary_sha256 == other.binary_sha256
            && self.proposals_sent == other.proposals_sent
            && self.messages_sent == other.messages_sent
            && self.messages_delivered == other.messages_delivered
            && self.partition_events == other.partition_events
            && self.partition_drops == other.partition_drops
            && self.packets_dropped == other.packets_dropped
            && self.packets_duplicated == other.packets_duplicated
            && self.packets_reordered == other.packets_reordered
            && self.clock_skew_events == other.clock_skew_events
            && self.view_changes == other.view_changes
            && self.clock_expired_messages == other.clock_expired_messages
            && self.pre_fsync_crashes == other.pre_fsync_crashes
            && self.post_fsync_crashes == other.post_fsync_crashes
            && self.byzantine_equivocations_injected == other.byzantine_equivocations_injected
            && self.blame_proofs_collected == other.blame_proofs_collected
            && self.blame_proofs == other.blame_proofs
            && self.binary_executions == other.binary_executions
            && self.rv64_executions == other.rv64_executions
            && self.wasm_executions == other.wasm_executions
            && self.target_swaps == other.target_swaps
            && self.rejected_swaps == other.rejected_swaps
            && self.pending_effects_recovered == other.pending_effects_recovered
            && self.effects_validated == other.effects_validated
            && self.total_commits == other.total_commits
            && self.min_honest_committed == other.min_honest_committed
            && self.max_honest_committed == other.max_honest_committed
            && self.causal_edges_verified == other.causal_edges_verified
            && self.causal_converged == other.causal_converged
            && self.quiescence_ticks == other.quiescence_ticks
            && self.incremental_cert_verifications == other.incremental_cert_verifications
            && self.safety_checks_passed == other.safety_checks_passed
            && self.safety_violations == other.safety_violations
            && self.node_summaries == other.node_summaries
            && self.trace_digest == other.trace_digest
            && self.behavior_projection_sha256 == other.behavior_projection_sha256
            && self.trace_events == other.trace_events
            && self.trace_bytes == other.trace_bytes
    }
}

impl ClusterDstReport {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("mode", JsonValue::from("cluster_dst")),
            ("nodes", JsonValue::from(self.nodes)),
            ("faulty", JsonValue::from(self.faulty)),
            ("honest_nodes", JsonValue::from(self.honest_nodes)),
            ("quorum_size", JsonValue::from(self.quorum_size)),
            ("ticks", JsonValue::Uint(self.ticks)),
            ("seed", JsonValue::Uint(self.seed)),
            ("consistency", JsonValue::from(self.consistency.as_str())),
            ("backend", JsonValue::Str(self.backend_label.clone())),
            (
                "binary_sha256",
                match self.binary_sha256 {
                    Some(d) => JsonValue::Str(d.to_hex()),
                    None => JsonValue::Null,
                },
            ),
            ("proposals_sent", JsonValue::Uint(self.proposals_sent)),
            ("messages_sent", JsonValue::Uint(self.messages_sent)),
            (
                "messages_delivered",
                JsonValue::Uint(self.messages_delivered),
            ),
            ("partition_events", JsonValue::Uint(self.partition_events)),
            ("partition_drops", JsonValue::Uint(self.partition_drops)),
            ("packets_dropped", JsonValue::Uint(self.packets_dropped)),
            (
                "packets_duplicated",
                JsonValue::Uint(self.packets_duplicated),
            ),
            ("packets_reordered", JsonValue::Uint(self.packets_reordered)),
            ("clock_skew_events", JsonValue::Uint(self.clock_skew_events)),
            ("view_changes", JsonValue::Uint(self.view_changes)),
            (
                "clock_expired_messages",
                JsonValue::Uint(self.clock_expired_messages),
            ),
            ("pre_fsync_crashes", JsonValue::Uint(self.pre_fsync_crashes)),
            (
                "post_fsync_crashes",
                JsonValue::Uint(self.post_fsync_crashes),
            ),
            (
                "byzantine_equivocations_injected",
                JsonValue::Uint(self.byzantine_equivocations_injected),
            ),
            (
                "blame_proofs_collected",
                JsonValue::Uint(self.blame_proofs_collected),
            ),
            (
                "blame_proofs",
                JsonValue::Array(
                    self.blame_proofs
                        .iter()
                        .take(32)
                        .map(EquivocationBlameProof::to_json)
                        .collect(),
                ),
            ),
            ("binary_executions", JsonValue::Uint(self.binary_executions)),
            ("rv64_executions", JsonValue::Uint(self.rv64_executions)),
            ("wasm_executions", JsonValue::Uint(self.wasm_executions)),
            ("target_swaps", JsonValue::Uint(self.target_swaps)),
            ("rejected_swaps", JsonValue::Uint(self.rejected_swaps)),
            (
                "pending_effects_recovered",
                JsonValue::Uint(self.pending_effects_recovered),
            ),
            ("effects_validated", JsonValue::Uint(self.effects_validated)),
            ("total_commits", JsonValue::Uint(self.total_commits)),
            (
                "min_honest_committed",
                JsonValue::from(self.min_honest_committed),
            ),
            (
                "max_honest_committed",
                JsonValue::from(self.max_honest_committed),
            ),
            (
                "causal_edges_verified",
                JsonValue::Uint(self.causal_edges_verified),
            ),
            ("causal_converged", JsonValue::Bool(self.causal_converged)),
            ("quiescence_ticks", JsonValue::Uint(self.quiescence_ticks)),
            (
                "incremental_cert_verifications",
                JsonValue::Uint(self.incremental_cert_verifications),
            ),
            (
                "safety_checks_passed",
                JsonValue::Uint(self.safety_checks_passed),
            ),
            ("safety_violations", JsonValue::Uint(self.safety_violations)),
            (
                "node_summaries",
                JsonValue::Array(
                    self.node_summaries
                        .iter()
                        .map(ClusterNodeSummary::to_json)
                        .collect(),
                ),
            ),
            ("trace_digest", JsonValue::Str(self.trace_digest.to_hex())),
            ("trace_sha256", JsonValue::Str(self.trace_digest.to_hex())),
            (
                "behavior_projection_sha256",
                JsonValue::Str(self.behavior_projection_sha256.to_hex()),
            ),
            ("trace_events", JsonValue::Uint(self.trace_events)),
            ("trace_bytes", JsonValue::Uint(self.trace_bytes)),
            ("wall_time_ms", JsonValue::Uint(self.wall_time_ms)),
        ])
    }

    pub fn format_summary(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "CLUSTER-DST [{}] PASSED (nodes={}, faulty={}, quorum={}, ticks={}, seed={}, backend={}, commits={} [min={}..max={}], safety_checks={}, safety_violations={}, blame_proofs={}, view_changes={}, clock_expired={}, partitions={} [drops={}], pkt_drop={}, pkt_dup={}, pkt_reorder={}, pre_crash={}, post_crash={}, skew_events={}, bin_execs={} [rv64={}, wasm={}, swaps={}, rejected_swaps={}, recovered_effects={}], wall_ms={}, trace_events={}, trace_bytes={}, projection={}, trace={})",
            self.consistency.as_str(),
            self.nodes,
            self.faulty,
            self.quorum_size,
            self.ticks,
            self.seed,
            self.backend_label,
            self.total_commits,
            self.min_honest_committed,
            self.max_honest_committed,
            self.safety_checks_passed,
            self.safety_violations,
            self.blame_proofs_collected,
            self.view_changes,
            self.clock_expired_messages,
            self.partition_events,
            self.partition_drops,
            self.packets_dropped,
            self.packets_duplicated,
            self.packets_reordered,
            self.pre_fsync_crashes,
            self.post_fsync_crashes,
            self.clock_skew_events,
            self.binary_executions,
            self.rv64_executions,
            self.wasm_executions,
            self.target_swaps,
            self.rejected_swaps,
            self.pending_effects_recovered,
            self.wall_time_ms,
            self.trace_events,
            self.trace_bytes,
            self.behavior_projection_sha256,
            self.trace_digest
        );
        out
    }
}

// ---------------------------------------------------------------------------
// Internal deterministic wire types & signed messages
// ---------------------------------------------------------------------------

const PHASE_PREPARE: u8 = 1;
const PHASE_COMMIT: u8 = 2;
const PHASE_CAUSAL: u8 = 3;
const PHASE_VIEW_CHANGE: u8 = 4;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct ClusterTx {
    tx_id: u64,
    cmd: u64,
    args: [u64; 3],
}

impl ClusterTx {
    fn digest(&self) -> u64 {
        let mut h = Hasher::new();
        h.update_domain(TX_DIGEST_DOMAIN);
        h.update(&self.tx_id.to_le_bytes());
        h.update(&self.cmd.to_le_bytes());
        for a in self.args {
            h.update(&a.to_le_bytes());
        }
        let d = h.finalize();
        u64::from_le_bytes(d.as_bytes()[0..8].try_into().unwrap())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct SignedVote {
    signer: usize,
    phase: u8,
    view: u64,
    seq: u64,
    digest: u64,
    sig: Digest,
}

fn sign_vote(signer: usize, phase: u8, view: u64, seq: u64, digest: u64) -> SignedVote {
    let sig = compute_vote_sig(signer, phase, view, seq, digest);
    SignedVote {
        signer,
        phase,
        view,
        seq,
        digest,
        sig,
    }
}

fn compute_vote_sig(signer: usize, phase: u8, view: u64, seq: u64, digest: u64) -> Digest {
    let mut h = Hasher::new();
    h.update_domain(VOTE_SIG_DOMAIN);
    h.update(&(signer as u64).to_le_bytes());
    h.update(&[phase]);
    h.update(&view.to_le_bytes());
    h.update(&seq.to_le_bytes());
    h.update(&digest.to_le_bytes());
    h.finalize()
}

fn verify_vote_sig(v: &SignedVote) -> bool {
    compute_vote_sig(v.signer, v.phase, v.view, v.seq, v.digest) == v.sig
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CausalOp {
    op_id: u64,
    origin: usize,
    origin_seq: u64,
    deps: Vec<u64>,
    sender_vc: Vec<u64>,
    tx: ClusterTx,
    digest: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct PrepareCert {
    seq: u64,
    view: u64,
    digest: u64,
    votes: Vec<SignedVote>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CommitCert {
    seq: u64,
    view: u64,
    tx: ClusterTx,
    digest: u64,
    votes: Vec<SignedVote>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CausalCert {
    op: CausalOp,
    votes: Vec<SignedVote>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ClusterMessage {
    Propose {
        view: u64,
        seq: u64,
        tx: ClusterTx,
        digest: u64,
        lock_cert: Option<PrepareCert>,
    },
    Heartbeat {
        view: u64,
        seq: u64,
    },
    ViewChange {
        vote: SignedVote,
    },
    PrepareVote {
        tx: ClusterTx,
        vote: SignedVote,
    },
    CommitVote {
        tx: ClusterTx,
        vote: SignedVote,
    },
    SyncCommitCert(CommitCert),
    CausalPropose {
        op: CausalOp,
        vote: SignedVote,
    },
    CausalVote {
        op: CausalOp,
        vote: SignedVote,
    },
    SyncCausalCert(CausalCert),
    VoteEvidence(SignedVote),
    BlameEvidence(EquivocationBlameProof),
}

enum OutgoingAction {
    Broadcast(ClusterMessage),
    Unicast { dst: usize, msg: ClusterMessage },
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CommittedLinearWatermark {
    seq: u64,
    tx_id: u64,
    digest: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CommittedCausalWatermark {
    op_id: u64,
    origin: usize,
    origin_seq: u64,
    digest: u64,
}

#[derive(Debug, Clone, Default)]
struct NodeWalHighWaterMark {
    linear_entries: Vec<CommittedLinearWatermark>,
    causal_entries: Vec<CommittedCausalWatermark>,
}

#[derive(Debug, Clone)]
struct CanonicalLinearReplay {
    /// Live state (preserving ephemeral words across non-crash commits!) after `seq` commits.
    live_states: Vec<Vec<u64>>,
    /// Durable projection (`reset_ephemeral_words(&live_states[seq])`) after `seq` commits.
    durable_states: Vec<Vec<u64>>,
    digests: Vec<u64>,
}

impl CanonicalLinearReplay {
    fn new(init_live_state: Vec<u64>, backend: &ClusterNodeBackend) -> Self {
        let init_durable = backend.reset_ephemeral_words(&init_live_state);
        Self {
            live_states: vec![init_live_state],
            durable_states: vec![init_durable],
            digests: Vec::new(),
        }
    }
}

/// Per-node crash-aware canonical replay state: preserves ephemeral state across all non-crash
/// commits and resets ephemeral words ONLY when an actual crash event occurs on that node.
#[derive(Debug, Clone)]
enum NodeReplayEvent {
    CommitLinear(usize),
    Crash,
    SwapReset,
}

#[derive(Debug, Clone)]
struct NodeShadowReplay {
    /// `None` while the node has never crashed (matches `CanonicalLinearReplay::live_states[len]`);
    /// initialized on the node's first crash and updated incrementally thereafter.
    live_state: Option<Vec<u64>>,
    commits_before_crash: usize,
    events: Vec<NodeReplayEvent>,
    cursor: usize,
}

impl NodeShadowReplay {
    fn new() -> Self {
        Self {
            live_state: None,
            commits_before_crash: 0,
            events: Vec::new(),
            cursor: 0,
        }
    }
}

/// Incremental per-node Causal DAG & vector-clock audit state (O(quorum) per newly committed entry).
#[derive(Debug, Clone)]
struct IncrementalCausalNodeAudit {
    pos_by_id: BTreeMap<u64, usize>,
    replayed_vc: Vec<u64>,
    causal_edges: u64,
}

impl IncrementalCausalNodeAudit {
    fn new(total_nodes: usize) -> Self {
        Self {
            pos_by_id: BTreeMap::new(),
            replayed_vc: vec![0u64; total_nodes],
            causal_edges: 0,
        }
    }
}

struct IncrementalClusterAudit {
    verified_blame_count: usize,
    linear_prefix_checked: Vec<usize>,
    causal_nodes: Vec<IncrementalCausalNodeAudit>,
    causal_slot_digests: BTreeMap<(usize, u64), u64>,
    incremental_cert_verifications: u64,
}

impl IncrementalClusterAudit {
    fn new(honest_nodes: usize, total_nodes: usize) -> Self {
        Self {
            verified_blame_count: 0,
            linear_prefix_checked: vec![0usize; honest_nodes],
            causal_nodes: (0..honest_nodes)
                .map(|_| IncrementalCausalNodeAudit::new(total_nodes))
                .collect(),
            causal_slot_digests: BTreeMap::new(),
            incremental_cert_verifications: 0,
        }
    }
}

#[derive(Debug, Clone, Eq, PartialEq)]
struct NetworkEvent {
    deliver_tick: u64,
    event_id: u64,
    src: usize,
    dst: usize,
    sender_timestamp_ms: i64,
    msg: ClusterMessage,
}

impl Ord for NetworkEvent {
    fn cmp(&self, other: &Self) -> Ordering {
        self.deliver_tick
            .cmp(&other.deliver_tick)
            .then_with(|| self.event_id.cmp(&other.event_id))
    }
}

impl PartialOrd for NetworkEvent {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Debug, Clone)]
enum PendingWalCommit {
    Linearizable { cert: CommitCert, fsync_tick: u64 },
    Causal { cert: CausalCert, fsync_tick: u64 },
}

impl PendingWalCommit {
    fn fsync_tick(&self) -> u64 {
        match self {
            Self::Linearizable { fsync_tick, .. } | Self::Causal { fsync_tick, .. } => *fsync_tick,
        }
    }
}

#[derive(Debug, Clone)]
struct CommittedLinearEntry {
    seq: u64,
    tx_id: u64,
    digest: u64,
    cert: CommitCert,
}

#[derive(Debug, Clone)]
struct LockedSlot {
    view: u64,
    digest: u64,
    tx: ClusterTx,
    prepare_cert: PrepareCert,
}

#[derive(Debug, Clone)]
struct ClusterNode {
    id: usize,
    is_byzantine: bool,
    clock_offset_ms: i64,
    crashed_until_tick: Option<u64>,

    // Durable WAL fields (survive crash-recovery after fsync!)
    durable_state: Vec<u64>,
    durable_linear_log: Vec<CommittedLinearEntry>,
    durable_causal_log: Vec<CausalOp>,
    durable_causal_applied_ids: BTreeSet<u64>,
    durable_causal_certs: BTreeMap<u64, CausalCert>,
    durable_causal_origin_digests: BTreeMap<(usize, u64), u64>,
    durable_vector_clock: Vec<u64>,
    durable_causal_next_seq: u64,
    /// Pending self-originated causal op for `durable_vector_clock[id] + 1` so crashes/drops
    /// can safely re-broadcast without equivocating or creating `origin_seq` gaps.
    durable_causal_pending_own: Option<(CausalOp, SignedVote)>,
    /// `(phase, view, seq) -> SignedVote`: persisted BEFORE emitting any vote so honest nodes
    /// NEVER equivocate across crash-recovery!
    durable_votes_cast: BTreeMap<(u8, u64, u64), SignedVote>,
    /// `(view, seq) -> ClusterTx`: persisted proposal for honest leader re-broadcast without
    /// ever generating a conflicting transaction for the same `(view, seq)`.
    durable_proposals: BTreeMap<(u64, u64), ClusterTx>,
    /// `seq -> LockedSlot`: Tendermint/PBFT lock persisted BEFORE sending CommitVote!
    durable_locks: BTreeMap<u64, LockedSlot>,
    durable_slashed: u64,

    // Pre-fsync staging buffer (dropped on pre-fsync power cut!)
    pending_wal: Option<PendingWalCommit>,

    // Per-node skewed-clock local protocol timers
    local_round: u64,
    last_round_activity_local_ms: i64,
    last_heartbeat_seen_local_ms: i64,
    last_proposal_local_ms: i64,
    last_heartbeat_sent_local_ms: i64,

    // Ephemeral RAM state (WIPED completely on ANY crash!)
    live_state: Vec<u64>,
    ephemeral_prepare_votes: BTreeMap<(u64, u64, u64), BTreeMap<usize, SignedVote>>,
    ephemeral_commit_votes: BTreeMap<(u64, u64, u64), BTreeMap<usize, SignedVote>>,
    ephemeral_causal_votes: BTreeMap<(usize, u64, u64), BTreeMap<usize, SignedVote>>,
    ephemeral_view_changes: BTreeMap<(u64, u64), BTreeSet<usize>>,
    ephemeral_seen_votes: BTreeMap<(usize, u8, u64, u64), SignedVote>,
    ephemeral_tx_cache: BTreeMap<u64, ClusterTx>,
    ephemeral_causal_ready: BTreeMap<u64, CausalCert>,
    ephemeral_inflight_proposals: u64,

    // Per-node counters & cross-target swap state
    active_target: ActiveClusterTarget,
    active_epoch: u64,
    pre_fsync_crashes: u64,
    post_fsync_crashes: u64,
    binary_executions: u64,
    rv64_executions: u64,
    wasm_executions: u64,
    target_swaps: u64,
    rejected_swaps: u64,
    pending_effects_recovered: u64,
    effects_validated: u64,
    pending_outbox: Vec<OutboxEntry>,
    observed_steps: Vec<ObservedStep>,
}

impl ClusterNode {
    fn new(
        id: usize,
        is_byzantine: bool,
        nodes: usize,
        init_state: Vec<u64>,
        backend: &ClusterNodeBackend,
        skew: i64,
    ) -> Self {
        let active_target = backend.initial_active_target(id);
        let target_init = match backend {
            ClusterNodeBackend::MixedVerifiedBackends { rv64, wasm, .. }
                if rv64.repr_codec != wasm.repr_codec
                    && active_target == ActiveClusterTarget::Wasm =>
            {
                let base_durable = backend.reset_ephemeral_words(&init_state);
                rv64.repr_codec
                    .export_public(&base_durable)
                    .and_then(|fields| wasm.repr_codec.import_public(&fields, wasm.state_words))
                    .unwrap_or_else(|_| init_state.clone())
            }
            _ => init_state.clone(),
        };
        let durable_init = backend.reset_ephemeral_words(&target_init);
        let t0 = local_time_ms(0, skew);
        Self {
            id,
            is_byzantine,
            clock_offset_ms: skew,
            crashed_until_tick: None,
            durable_state: durable_init,
            durable_linear_log: Vec::new(),
            durable_causal_log: Vec::new(),
            durable_causal_applied_ids: BTreeSet::new(),
            durable_causal_certs: BTreeMap::new(),
            durable_causal_origin_digests: BTreeMap::new(),
            durable_vector_clock: vec![0u64; nodes],
            durable_causal_next_seq: 1,
            durable_causal_pending_own: None,
            durable_votes_cast: BTreeMap::new(),
            durable_proposals: BTreeMap::new(),
            durable_locks: BTreeMap::new(),
            durable_slashed: 0,
            pending_wal: None,
            local_round: 0,
            last_round_activity_local_ms: t0,
            last_heartbeat_seen_local_ms: t0,
            last_proposal_local_ms: t0.saturating_sub(PROPOSAL_INTERVAL_MS),
            last_heartbeat_sent_local_ms: t0.saturating_sub(HEARTBEAT_INTERVAL_MS),
            live_state: target_init,
            ephemeral_prepare_votes: BTreeMap::new(),
            ephemeral_commit_votes: BTreeMap::new(),
            ephemeral_causal_votes: BTreeMap::new(),
            ephemeral_view_changes: BTreeMap::new(),
            ephemeral_seen_votes: BTreeMap::new(),
            ephemeral_tx_cache: BTreeMap::new(),
            ephemeral_causal_ready: BTreeMap::new(),
            ephemeral_inflight_proposals: 0,
            active_target,
            active_epoch: 0,
            pre_fsync_crashes: 0,
            post_fsync_crashes: 0,
            binary_executions: 0,
            rv64_executions: 0,
            wasm_executions: 0,
            target_swaps: 0,
            rejected_swaps: 0,
            pending_effects_recovered: 0,
            effects_validated: 0,
            pending_outbox: Vec::new(),
            observed_steps: Vec::new(),
        }
    }

    fn is_slashed(&self, peer: usize) -> bool {
        peer < 64 && ((self.durable_slashed >> peer) & 1) == 1
    }

    fn slash(&mut self, culprit: usize) {
        if culprit < 64 {
            self.durable_slashed |= 1u64 << culprit;
        }
    }

    fn wipe_ephemeral(&mut self, backend: &ClusterNodeBackend) {
        self.live_state = backend.reset_ephemeral_words(&self.durable_state);
        self.ephemeral_prepare_votes.clear();
        self.ephemeral_commit_votes.clear();
        self.ephemeral_causal_votes.clear();
        self.ephemeral_view_changes.clear();
        self.ephemeral_seen_votes.clear();
        self.ephemeral_tx_cache.clear();
        self.ephemeral_causal_ready.clear();
        self.ephemeral_inflight_proposals = 0;
    }

    fn reset_round_timers(&mut self, tick: u64, new_round: u64) {
        let now_ms = local_time_ms(tick, self.clock_offset_ms);
        self.local_round = new_round;
        self.last_round_activity_local_ms = now_ms;
        self.last_heartbeat_seen_local_ms = now_ms;
        self.last_proposal_local_ms = now_ms.saturating_sub(PROPOSAL_INTERVAL_MS);
        self.last_heartbeat_sent_local_ms = now_ms.saturating_sub(HEARTBEAT_INTERVAL_MS);
    }

    fn is_alive(&self, tick: u64) -> bool {
        match self.crashed_until_tick {
            None => true,
            Some(until) => tick >= until,
        }
    }
}

struct ClusterNetwork {
    nodes: usize,
    partition: Vec<Vec<bool>>,
    partition_heal_tick: u64,
    queue: BinaryHeap<Reverse<NetworkEvent>>,
    next_event_id: u64,
    drop_rate: u8,
    dup_rate: u8,
    reorder_rate: u8,
    partition_rate: u8,
    messages_sent: u64,
    messages_delivered: u64,
    partition_events: u64,
    partition_drops: u64,
    packets_dropped: u64,
    packets_duplicated: u64,
    packets_reordered: u64,
}

impl ClusterNetwork {
    fn new(config: &ClusterDstConfig) -> Self {
        Self {
            nodes: config.nodes,
            partition: vec![vec![false; config.nodes]; config.nodes],
            partition_heal_tick: 0,
            queue: BinaryHeap::new(),
            next_event_id: 1,
            drop_rate: config.drop_rate,
            dup_rate: config.dup_rate,
            reorder_rate: config.reorder_rate,
            partition_rate: config.partition_rate,
            messages_sent: 0,
            messages_delivered: 0,
            partition_events: 0,
            partition_drops: 0,
            packets_dropped: 0,
            packets_duplicated: 0,
            packets_reordered: 0,
        }
    }

    fn update_partitions(
        &mut self,
        tick: u64,
        rng: &mut SplitMix64,
        trace: &mut MeasuredTraceHasher,
    ) {
        if tick >= self.partition_heal_tick && self.has_any_partition() {
            for row in &mut self.partition {
                for cell in row.iter_mut() {
                    *cell = false;
                }
            }
            trace.update(&[0x10u8]);
            trace.update(&tick.to_le_bytes());
        }

        if self.nodes >= 2
            && tick > 0
            && tick.is_multiple_of(15)
            && !self.has_any_partition()
            && rng.chance_percent(self.partition_rate)
        {
            // Asymmetric directional partition: block a -> b (while b -> a may remain open!).
            let src = (rng.next_u64() as usize) % self.nodes;
            let mut dst = (rng.next_u64() as usize) % (self.nodes - 1);
            if dst >= src {
                dst += 1;
            }
            self.partition[src][dst] = true;
            // Optionally add a second asymmetric directional cut.
            if self.nodes >= 3 && rng.chance_percent(40) {
                let src2 = (rng.next_u64() as usize) % self.nodes;
                let mut dst2 = (rng.next_u64() as usize) % (self.nodes - 1);
                if dst2 >= src2 {
                    dst2 += 1;
                }
                self.partition[src2][dst2] = true;
            }
            let duration = rng.gen_range(6, 16);
            self.partition_heal_tick = tick.saturating_add(duration);
            self.partition_events += 1;
            trace.update(&[0x11u8]);
            trace.update(&tick.to_le_bytes());
            trace.update(&(src as u64).to_le_bytes());
            trace.update(&(dst as u64).to_le_bytes());
            trace.update(&duration.to_le_bytes());
        }
    }

    fn has_any_partition(&self) -> bool {
        self.partition.iter().any(|r| r.iter().any(|&b| b))
    }

    fn heal_all(&mut self) {
        for row in &mut self.partition {
            for cell in row.iter_mut() {
                *cell = false;
            }
        }
        self.partition_heal_tick = 0;
    }

    #[allow(clippy::too_many_arguments)]
    fn send(
        &mut self,
        tick: u64,
        src: usize,
        dst: usize,
        sender_clock_offset_ms: i64,
        msg: ClusterMessage,
        rng: &mut SplitMix64,
    ) {
        self.messages_sent += 1;
        if src != dst && self.partition[src][dst] {
            self.partition_drops += 1;
            return;
        }
        if src != dst && rng.chance_percent(self.drop_rate) {
            self.packets_dropped += 1;
            return;
        }
        let mut delay = if src == dst {
            1
        } else {
            1 + rng.gen_range(0, 3)
        };
        if src != dst && rng.chance_percent(self.reorder_rate) {
            delay = delay.saturating_add(rng.gen_range(2, 10));
            self.packets_reordered += 1;
        }

        let ts = local_time_ms(tick, sender_clock_offset_ms);
        let eid = self.next_event_id;
        self.next_event_id += 1;
        self.queue.push(Reverse(NetworkEvent {
            deliver_tick: tick.saturating_add(delay),
            event_id: eid,
            src,
            dst,
            sender_timestamp_ms: ts,
            msg: msg.clone(),
        }));

        if src != dst && rng.chance_percent(self.dup_rate) {
            let dup_delay = delay.saturating_add(rng.gen_range(0, 4));
            let dup_id = self.next_event_id;
            self.next_event_id += 1;
            self.queue.push(Reverse(NetworkEvent {
                deliver_tick: tick.saturating_add(dup_delay),
                event_id: dup_id,
                src,
                dst,
                sender_timestamp_ms: ts,
                msg,
            }));
            self.packets_duplicated += 1;
        }
    }

    fn broadcast(
        &mut self,
        tick: u64,
        src: usize,
        sender_clock_offset_ms: i64,
        msg: ClusterMessage,
        rng: &mut SplitMix64,
    ) {
        for dst in 0..self.nodes {
            self.send(tick, src, dst, sender_clock_offset_ms, msg.clone(), rng);
        }
    }

    fn pop_ready(&mut self, tick: u64) -> Vec<NetworkEvent> {
        let mut ready = Vec::new();
        while let Some(Reverse(ev)) = self.queue.peek() {
            if ev.deliver_tick > tick {
                break;
            }
            let Reverse(popped) = self.queue.pop().unwrap();
            self.messages_delivered += 1;
            ready.push(popped);
        }
        ready
    }
}

struct MeasuredTraceHasher {
    hasher: Hasher,
    events: u64,
    bytes: u64,
}

impl MeasuredTraceHasher {
    fn new() -> Self {
        Self {
            hasher: Hasher::new(),
            events: 0,
            bytes: 0,
        }
    }

    fn update_domain(&mut self, domain: &str) {
        self.hasher.update_domain(domain);
        self.bytes = self.bytes.saturating_add(domain.len() as u64);
        self.events = self.events.saturating_add(1);
    }

    fn update(&mut self, data: &[u8]) {
        self.hasher.update(data);
        self.bytes = self.bytes.saturating_add(data.len() as u64);
        self.events = self.events.saturating_add(1);
    }

    fn update_len_prefixed(&mut self, data: &[u8]) {
        self.hasher.update_len_prefixed(data);
        self.bytes = self.bytes.saturating_add((8 + data.len()) as u64);
        self.events = self.events.saturating_add(1);
    }

    fn finalize(self) -> (Digest, u64, u64) {
        (self.hasher.finalize(), self.events, self.bytes)
    }
}

/// Live isolated execution context holding the warm resident `WasmRunner` (when Wasm or Mixed
/// mode is active) plus an independent `swap_rng` so target swaps never perturb the main
/// consensus/fault PRNG schedule.
struct ClusterExecContext {
    wasm_runner: Option<WasmRunner>,
    swap_rng: SplitMix64,
}

impl ClusterExecContext {
    fn new(backend: &ClusterNodeBackend, seed: u64) -> Result<Self, String> {
        let wasm_runner = match backend {
            ClusterNodeBackend::VerifiedWasmBinary { wasm, .. }
            | ClusterNodeBackend::MixedVerifiedBackends { wasm, .. } => {
                let cas = CasStore::new(&wasm.cas_root);
                let runner = WasmRunner::load_verified(
                    &wasm.wasm_bytes,
                    &cas,
                    wasm.kernel_id,
                    wasm.repo_root.as_deref(),
                    wasm.wasm_policy.clone(),
                )
                .map_err(|e| format!("failed to start isolated Wasm cluster runner: {e}"))?;
                Some(runner)
            }
            ClusterNodeBackend::BftPaymentLedger
            | ClusterNodeBackend::VerifiedRv64Binary { .. }
            | ClusterNodeBackend::VerifiedRv64Candidate { .. } => None,
        };
        Ok(Self {
            wasm_runner,
            swap_rng: SplitMix64::new(seed ^ 0x5a1a_0001_cafe_beef),
        })
    }
}

fn compute_behavior_projection_digest(
    consistency: ConsistencyModel,
    honest: &[ClusterNode],
    backend: &ClusterNodeBackend,
) -> Result<Digest, String> {
    let mut h = Hasher::new();
    h.update_domain(CLUSTER_PROJECTION_DOMAIN);
    h.update(&[match consistency {
        ConsistencyModel::Linearizable => 1,
        ConsistencyModel::Causal => 2,
    }]);
    h.update(&(honest.len() as u64).to_le_bytes());
    for node in honest {
        h.update(&(node.id as u64).to_le_bytes());
        h.update(&(node.durable_linear_log.len() as u64).to_le_bytes());
        for entry in &node.durable_linear_log {
            h.update(&entry.seq.to_le_bytes());
            h.update(&entry.tx_id.to_le_bytes());
            h.update(&entry.digest.to_le_bytes());
        }
        h.update(&(node.durable_causal_log.len() as u64).to_le_bytes());
        for op in &node.durable_causal_log {
            h.update(&op.op_id.to_le_bytes());
            h.update(&(op.origin as u64).to_le_bytes());
            h.update(&op.origin_seq.to_le_bytes());
            h.update(&op.digest.to_le_bytes());
        }
        h.update(&(node.observed_steps.len() as u64).to_le_bytes());
        for step in &node.observed_steps {
            let s = step.canonical_json().to_canonical_string();
            h.update_len_prefixed(s.as_bytes());
        }
        let projected = backend.project_canonical_state(&node.durable_state, node.active_target)?;
        let proj_json =
            JsonValue::Array(projected.iter().map(CanonicalStateField::to_json).collect())
                .to_canonical_string();
        h.update_len_prefixed(proj_json.as_bytes());
    }
    Ok(h.finalize())
}

/// Runs the multi-node deterministic Cluster DST engine for `config.ticks` ticks.
pub fn run_cluster_dst(config: &ClusterDstConfig) -> Result<ClusterDstReport, String> {
    run_cluster_dst_with_probe(config, ClusterSafetyProbe::None)
}

fn tag_safety_violation(err: String) -> String {
    if err.contains("safety_violations=") {
        err
    } else {
        format!("{err} [safety_violations=1]")
    }
}

/// Runs the multi-node deterministic Cluster DST engine with an optional negative-testing
/// safety probe (used to verify that the per-tick invariant checker catches WAL drops,
/// committed-entry mutations, lagging durable-state corruption, and forged causal certs).
pub fn run_cluster_dst_with_probe(
    config: &ClusterDstConfig,
    probe: ClusterSafetyProbe,
) -> Result<ClusterDstReport, String> {
    let wall_start = Instant::now();
    validate_cluster_config(config)?;
    let mut exec_ctx = ClusterExecContext::new(&config.backend, config.seed)?;

    let honest_nodes = config.nodes - config.faulty;
    // General BFT quorum intersection `2Q - N >= f + 1` with `Q <= N - f` for all `N >= 3f + 1`.
    let quorum_size = (config.nodes + config.faulty) / 2 + 1;
    let view_change_quorum = config.faulty + 1;

    let init_state = config.backend.initial_state();
    let initial_conserved_sum = conserved_sum(&config.backend, &init_state);
    let bin_sha = config.backend.binary_sha256();

    let mut rng = SplitMix64::new(config.seed ^ 0x4c10_57e4_b007_0004);
    let mut nodes: Vec<ClusterNode> = Vec::with_capacity(config.nodes);
    for id in 0..config.nodes {
        let is_byz = id >= honest_nodes;
        let skew = sample_clock_skew(&mut rng, config.clock_skew_ms);
        nodes.push(ClusterNode::new(
            id,
            is_byz,
            config.nodes,
            init_state.clone(),
            &config.backend,
            skew,
        ));
    }

    let mut net = ClusterNetwork::new(config);
    let mut trace = MeasuredTraceHasher::new();
    trace.update_domain(CLUSTER_TRACE_DOMAIN);
    trace.update(&(config.nodes as u64).to_le_bytes());
    trace.update(&(config.faulty as u64).to_le_bytes());
    trace.update(&config.ticks.to_le_bytes());
    trace.update(&config.seed.to_le_bytes());
    trace.update(&[match config.consistency {
        ConsistencyModel::Linearizable => 1,
        ConsistencyModel::Causal => 2,
    }]);
    trace.update(&[
        config.partition_rate,
        config.drop_rate,
        config.dup_rate,
        config.reorder_rate,
        config.crash_rate,
        config.byzantine_rate,
    ]);
    trace.update(&config.clock_skew_ms.to_le_bytes());
    if let Some(d) = bin_sha {
        trace.update_len_prefixed(d.as_bytes());
    }

    let mut wal_high_water: Vec<NodeWalHighWaterMark> =
        vec![NodeWalHighWaterMark::default(); honest_nodes];
    let mut canonical_linear = CanonicalLinearReplay::new(init_state.clone(), &config.backend);
    let mut node_shadow_replays: Vec<NodeShadowReplay> =
        (0..honest_nodes).map(|_| NodeShadowReplay::new()).collect();
    let mut inc_audit = IncrementalClusterAudit::new(honest_nodes, config.nodes);
    let mut blame_index: BTreeSet<(usize, u8, u64, u64, u64, u64)> = BTreeSet::new();
    let mut blame_proofs: Vec<EquivocationBlameProof> = Vec::new();
    let mut global_tx_id: u64 = 1;
    let mut global_op_id: u64 = 1;
    let mut proposals_sent: u64 = 0;
    let mut clock_skew_events: u64 = 0;
    let mut view_changes: u64 = 0;
    let mut clock_expired_messages: u64 = 0;
    let mut byz_equiv_injected: u64 = 0;
    let mut total_commits: u64 = 0;
    let mut safety_checks_passed: u64 = 0;
    let mut causal_edges_verified: u64 = 0;
    let mut probe_fired = false;

    let num_accounts = config.backend.num_accounts();
    let mut tx_sim_clock: u64 = 10;
    let mut tx_timer_skews: u64 = 0;
    let spec_literal_hints: Vec<u64> = match config.backend.checked_spec() {
        Some(spec) => extract_spec_literal_hints(&spec.lowered),
        None => Vec::new(),
    };

    for tick in 0..config.ticks {
        // 1. Update asymmetric partitions (partial synchrony: periodic partition + heal).
        net.update_partitions(tick, &mut rng, &mut trace);

        // 2. Bounded per-node clock skew drift (clamped to `i64::MAX / 2` to prevent overflow).
        if config.clock_skew_ms > 0 && tick.is_multiple_of(25) {
            for node in &mut nodes {
                node.clock_offset_ms = sample_clock_skew(&mut rng, config.clock_skew_ms);
            }
            clock_skew_events += 1;
        }

        // 3. Complete staged WAL fsyncs OR inject mid-fsync power cuts + ephemeral wipe!
        for (node_id, node) in nodes.iter_mut().enumerate().take(honest_nodes) {
            if !node.is_alive(tick) {
                continue;
            }
            if let Some(until) = node.crashed_until_tick
                && tick >= until
            {
                node.crashed_until_tick = None;
            }

            let pending_ready = node
                .pending_wal
                .as_ref()
                .is_some_and(|p| tick >= p.fsync_tick());

            if pending_ready {
                let pending = node.pending_wal.take().unwrap();
                if rng.chance_percent(config.crash_rate) {
                    if rng.next_u64().is_multiple_of(2) {
                        // PRE-fsync power cut: uncommitted WAL entry is LOST, ephemeral RAM wiped!
                        node.pre_fsync_crashes += 1;
                        node.wipe_ephemeral(&config.backend);
                        node_shadow_replays[node_id]
                            .events
                            .push(NodeReplayEvent::Crash);
                        node.crashed_until_tick = Some(tick.saturating_add(rng.gen_range(1, 3)));
                        trace.update(&[0x21u8]);
                        trace.update(&tick.to_le_bytes());
                        trace.update(&(node_id as u64).to_le_bytes());
                        continue;
                    } else {
                        // POST-fsync power cut: WAL commits atomically FIRST, then power dies and
                        // ephemeral RAM resets!
                        let swaps_before = node.target_swaps;
                        let committed_msg = apply_pending_wal_fsync(
                            node,
                            pending,
                            &config.backend,
                            &init_state,
                            tick,
                            &mut exec_ctx,
                        )
                        .map_err(tag_safety_violation)?;
                        if committed_msg.is_some() {
                            total_commits += 1;
                            if config.consistency == ConsistencyModel::Linearizable {
                                let seq = node.durable_linear_log.len() - 1;
                                node_shadow_replays[node_id]
                                    .events
                                    .push(NodeReplayEvent::CommitLinear(seq));
                                if node.target_swaps > swaps_before {
                                    node_shadow_replays[node_id]
                                        .events
                                        .push(NodeReplayEvent::SwapReset);
                                }
                            }
                        }
                        if let Some(gossip) = committed_msg {
                            let skew = node.clock_offset_ms;
                            net.broadcast(tick, node_id, skew, gossip, &mut rng);
                        }
                        node.post_fsync_crashes += 1;
                        node.wipe_ephemeral(&config.backend);
                        node_shadow_replays[node_id]
                            .events
                            .push(NodeReplayEvent::Crash);
                        node.crashed_until_tick = Some(tick.saturating_add(rng.gen_range(1, 3)));
                        trace.update(&[0x22u8]);
                        trace.update(&tick.to_le_bytes());
                        trace.update(&(node_id as u64).to_le_bytes());
                        continue;
                    }
                } else {
                    let swaps_before = node.target_swaps;
                    let committed_msg = apply_pending_wal_fsync(
                        node,
                        pending,
                        &config.backend,
                        &init_state,
                        tick,
                        &mut exec_ctx,
                    )
                    .map_err(tag_safety_violation)?;
                    if committed_msg.is_some() {
                        total_commits += 1;
                        if config.consistency == ConsistencyModel::Linearizable {
                            let seq = node.durable_linear_log.len() - 1;
                            node_shadow_replays[node_id]
                                .events
                                .push(NodeReplayEvent::CommitLinear(seq));
                            if node.target_swaps > swaps_before {
                                node_shadow_replays[node_id]
                                    .events
                                    .push(NodeReplayEvent::SwapReset);
                            }
                        }
                    }
                    trace.update(&[0x20u8]);
                    trace.update(&tick.to_le_bytes());
                    trace.update(&(node_id as u64).to_le_bytes());
                    if let Some(gossip) = committed_msg {
                        let skew = node.clock_offset_ms;
                        net.broadcast(tick, node_id, skew, gossip, &mut rng);
                    }
                }
            } else if node.pending_wal.is_none()
                && config.crash_rate > 0
                && rng.chance_percent(config.crash_rate / 4)
            {
                // Idle post-fsync crash: resets ephemeral RAM fields while preserving durable WAL.
                node.post_fsync_crashes += 1;
                node.wipe_ephemeral(&config.backend);
                node_shadow_replays[node_id]
                    .events
                    .push(NodeReplayEvent::Crash);
                node.crashed_until_tick = Some(tick.saturating_add(rng.gen_range(1, 2)));
                trace.update(&[0x23u8]);
                trace.update(&tick.to_le_bytes());
                trace.update(&(node_id as u64).to_le_bytes());
            }
        }

        // 4. Deliver all network events scheduled for `tick` (enforcing skewed-clock expiry on
        //    ephemeral proposals & heartbeats).
        let ready_events = net.pop_ready(tick);
        for ev in ready_events {
            let dst = ev.dst;
            if dst >= honest_nodes || !nodes[dst].is_alive(tick) {
                continue;
            }
            let dst_local_ms = local_time_ms(tick, nodes[dst].clock_offset_ms);
            if matches!(
                ev.msg,
                ClusterMessage::Propose { .. }
                    | ClusterMessage::Heartbeat { .. }
                    | ClusterMessage::CausalPropose { .. }
            ) {
                let age_ms = dst_local_ms.saturating_sub(ev.sender_timestamp_ms);
                let future_ms = ev.sender_timestamp_ms.saturating_sub(dst_local_ms);
                if age_ms > MSG_EXPIRY_MS || future_ms > MSG_FUTURE_SKEW_MS {
                    clock_expired_messages += 1;
                    trace.update(&[0x31u8]);
                    trace.update(&tick.to_le_bytes());
                    trace.update(&(ev.src as u64).to_le_bytes());
                    trace.update(&(dst as u64).to_le_bytes());
                    trace.update(&age_ms.to_le_bytes());
                    continue;
                }
            }

            trace.update(&[0x30u8]);
            trace.update(&tick.to_le_bytes());
            trace.update(&(ev.src as u64).to_le_bytes());
            trace.update(&(dst as u64).to_le_bytes());
            trace.update(&ev.sender_timestamp_ms.to_le_bytes());

            let outgoing = handle_honest_message(
                &mut nodes[dst],
                ev.src,
                ev.msg,
                tick,
                config.nodes,
                quorum_size,
                view_change_quorum,
                honest_nodes,
                &mut blame_index,
                &mut blame_proofs,
            )
            .map_err(tag_safety_violation)?;
            let skew = nodes[dst].clock_offset_ms;
            for action in outgoing {
                match action {
                    OutgoingAction::Broadcast(out_msg) => {
                        net.broadcast(tick, dst, skew, out_msg, &mut rng);
                    }
                    OutgoingAction::Unicast {
                        dst: target,
                        msg: out_msg,
                    } => {
                        net.send(tick, dst, target, skew, out_msg, &mut rng);
                    }
                }
            }
        }

        // 5. Mode-specific skewed-clock timers, proposals, state-sync, evidence gossip, and
        //    real Byzantine split-brain equivocation attacks!
        match config.consistency {
            ConsistencyModel::Linearizable => {
                // 5a. Per-node skewed-clock view-change timeouts, proposals, and heartbeats.
                for (node_id, node) in nodes.iter_mut().enumerate().take(honest_nodes) {
                    if !node.is_alive(tick) {
                        continue;
                    }
                    let now_local_ms = local_time_ms(tick, node.clock_offset_ms);
                    let cur_seq = node.durable_linear_log.len() as u64;

                    let round_delta_ms = (node.local_round.min(8) as i64) * ROUND_TIMEOUT_DELTA_MS;
                    let view_timed_out = now_local_ms
                        .saturating_sub(node.last_round_activity_local_ms)
                        >= VIEW_TIMEOUT_MS + round_delta_ms;
                    let hb_timed_out = now_local_ms
                        .saturating_sub(node.last_heartbeat_seen_local_ms)
                        >= HEARTBEAT_TIMEOUT_MS + round_delta_ms;

                    if view_timed_out || hb_timed_out {
                        let new_round = node.local_round.saturating_add(1);
                        node.reset_round_timers(tick, new_round);
                        let vc_vote = sign_vote(node_id, PHASE_VIEW_CHANGE, new_round, cur_seq, 0);
                        node.ephemeral_view_changes
                            .entry((cur_seq, new_round))
                            .or_default()
                            .insert(node_id);
                        let skew = node.clock_offset_ms;
                        net.broadcast(
                            tick,
                            node_id,
                            skew,
                            ClusterMessage::ViewChange { vote: vc_vote },
                            &mut rng,
                        );
                        view_changes += 1;
                        trace.update(&[0x32u8]);
                        trace.update(&tick.to_le_bytes());
                        trace.update(&(node_id as u64).to_le_bytes());
                        trace.update(&cur_seq.to_le_bytes());
                        trace.update(&new_round.to_le_bytes());
                    }

                    let round = node.local_round;
                    if round > 0 && tick.is_multiple_of(4) {
                        let vc_vote = sign_vote(node_id, PHASE_VIEW_CHANGE, round, cur_seq, 0);
                        let skew = node.clock_offset_ms;
                        net.broadcast(
                            tick,
                            node_id,
                            skew,
                            ClusterMessage::ViewChange { vote: vc_vote },
                            &mut rng,
                        );
                    }
                    // Periodically re-gossip our already-cast Prepare/Commit votes for `(round, cur_seq)`
                    // so peers recovering from crashes or packet drops can complete quorum without equivocating!
                    if tick.is_multiple_of(5) {
                        let skew = node.clock_offset_ms;
                        if let Some(pv) = node
                            .durable_votes_cast
                            .get(&(PHASE_PREPARE, round, cur_seq))
                            .cloned()
                            && let Some(tx) = node
                                .ephemeral_tx_cache
                                .get(&pv.digest)
                                .cloned()
                                .or_else(|| {
                                    node.durable_proposals
                                        .get(&(round, cur_seq))
                                        .filter(|t| t.digest() == pv.digest)
                                        .cloned()
                                })
                        {
                            net.broadcast(
                                tick,
                                node_id,
                                skew,
                                ClusterMessage::PrepareVote { tx, vote: pv },
                                &mut rng,
                            );
                        }
                        if let Some(cv) = node
                            .durable_votes_cast
                            .get(&(PHASE_COMMIT, round, cur_seq))
                            .cloned()
                            && let Some(tx) = node
                                .durable_locks
                                .get(&cur_seq)
                                .filter(|l| l.digest == cv.digest)
                                .map(|l| l.tx.clone())
                                .or_else(|| node.ephemeral_tx_cache.get(&cv.digest).cloned())
                        {
                            net.broadcast(
                                tick,
                                node_id,
                                skew,
                                ClusterMessage::CommitVote { tx, vote: cv },
                                &mut rng,
                            );
                        }
                    }

                    let leader = ((cur_seq as usize) + (round as usize)) % config.nodes;
                    if leader == node_id {
                        let skew = node.clock_offset_ms;
                        if now_local_ms.saturating_sub(node.last_proposal_local_ms)
                            >= PROPOSAL_INTERVAL_MS
                        {
                            // Tendermint/PBFT locking + POLCA + single-proposal-per-round rule:
                            // if leader holds a lock on `cur_seq`, it MUST re-propose its locked
                            // value along with its `PrepareCert` (POLCA) so any peer stuck on an
                            // older lock safely unlocks!
                            let (tx, lock_cert) =
                                if let Some(lock) = node.durable_locks.get(&cur_seq) {
                                    (lock.tx.clone(), Some(lock.prepare_cert.clone()))
                                } else if let Some(prev_tx) =
                                    node.durable_proposals.get(&(round, cur_seq))
                                {
                                    (prev_tx.clone(), None)
                                } else {
                                    let tx = generate_backend_cluster_tx(
                                        global_tx_id,
                                        num_accounts,
                                        &config.backend,
                                        &spec_literal_hints,
                                        &mut tx_sim_clock,
                                        &mut tx_timer_skews,
                                        &mut rng,
                                    );
                                    global_tx_id += 1;
                                    node.durable_proposals.insert((round, cur_seq), tx.clone());
                                    (tx, None)
                                };
                            let digest = tx.digest();
                            node.ephemeral_inflight_proposals += 1;
                            node.last_proposal_local_ms = now_local_ms;
                            node.last_heartbeat_sent_local_ms = now_local_ms;
                            net.broadcast(
                                tick,
                                node_id,
                                skew,
                                ClusterMessage::Propose {
                                    view: round,
                                    seq: cur_seq,
                                    tx,
                                    digest,
                                    lock_cert,
                                },
                                &mut rng,
                            );
                            proposals_sent += 1;
                        } else if now_local_ms.saturating_sub(node.last_heartbeat_sent_local_ms)
                            >= HEARTBEAT_INTERVAL_MS
                        {
                            node.last_heartbeat_sent_local_ms = now_local_ms;
                            net.broadcast(
                                tick,
                                node_id,
                                skew,
                                ClusterMessage::Heartbeat {
                                    view: round,
                                    seq: cur_seq,
                                },
                                &mut rng,
                            );
                        }
                    }
                }

                // 5b. Real Byzantine leader split-brain attack (do NOT skip Byzantine leader views!).
                //     When a Byzantine peer is view leader for an honest node's `(seq, round)`,
                //     it actively sends conflicting `Propose` + `PrepareVote` + `CommitVote` subsets
                //     to disjoint subsets of honest nodes (even vs odd honest indices).
                if config.faulty > 0 {
                    let mut byz_leader_slots: BTreeSet<(usize, u64, u64)> = BTreeSet::new();
                    for node in &nodes[0..honest_nodes] {
                        if !node.is_alive(tick) {
                            continue;
                        }
                        let seq = node.durable_linear_log.len() as u64;
                        let round = node.local_round;
                        let leader = ((seq as usize) + (round as usize)) % config.nodes;
                        if leader >= honest_nodes {
                            byz_leader_slots.insert((leader, round, seq));
                        }
                    }
                    for (byz_id, round, seq) in byz_leader_slots {
                        let byz_now_ms = local_time_ms(tick, nodes[byz_id].clock_offset_ms);
                        if byz_now_ms.saturating_sub(nodes[byz_id].last_proposal_local_ms)
                            < PROPOSAL_INTERVAL_MS
                        {
                            continue;
                        }
                        nodes[byz_id].last_proposal_local_ms = byz_now_ms;
                        let tx_a =
                            generate_cluster_tx(0x8000_0000 + global_tx_id, num_accounts, &mut rng);
                        global_tx_id += 1;
                        let tx_b =
                            generate_cluster_tx(0x8000_0000 + global_tx_id, num_accounts, &mut rng);
                        global_tx_id += 1;
                        let da = tx_a.digest();
                        let db = tx_b.digest();
                        if da != db {
                            let va_prep = sign_vote(byz_id, PHASE_PREPARE, round, seq, da);
                            let vb_prep = sign_vote(byz_id, PHASE_PREPARE, round, seq, db);
                            let va_comm = sign_vote(byz_id, PHASE_COMMIT, round, seq, da);
                            let vb_comm = sign_vote(byz_id, PHASE_COMMIT, round, seq, db);
                            let skew = nodes[byz_id].clock_offset_ms;
                            for h in 0..honest_nodes {
                                if h % 2 == 0 {
                                    net.send(
                                        tick,
                                        byz_id,
                                        h,
                                        skew,
                                        ClusterMessage::Propose {
                                            view: round,
                                            seq,
                                            tx: tx_a.clone(),
                                            digest: da,
                                            lock_cert: None,
                                        },
                                        &mut rng,
                                    );
                                    net.send(
                                        tick,
                                        byz_id,
                                        h,
                                        skew,
                                        ClusterMessage::PrepareVote {
                                            tx: tx_a.clone(),
                                            vote: va_prep.clone(),
                                        },
                                        &mut rng,
                                    );
                                    net.send(
                                        tick,
                                        byz_id,
                                        h,
                                        skew,
                                        ClusterMessage::CommitVote {
                                            tx: tx_a.clone(),
                                            vote: va_comm.clone(),
                                        },
                                        &mut rng,
                                    );
                                } else {
                                    net.send(
                                        tick,
                                        byz_id,
                                        h,
                                        skew,
                                        ClusterMessage::Propose {
                                            view: round,
                                            seq,
                                            tx: tx_b.clone(),
                                            digest: db,
                                            lock_cert: None,
                                        },
                                        &mut rng,
                                    );
                                    net.send(
                                        tick,
                                        byz_id,
                                        h,
                                        skew,
                                        ClusterMessage::PrepareVote {
                                            tx: tx_b.clone(),
                                            vote: vb_prep.clone(),
                                        },
                                        &mut rng,
                                    );
                                    net.send(
                                        tick,
                                        byz_id,
                                        h,
                                        skew,
                                        ClusterMessage::CommitVote {
                                            tx: tx_b.clone(),
                                            vote: vb_comm.clone(),
                                        },
                                        &mut rng,
                                    );
                                }
                            }
                            byz_equiv_injected += 1;
                            trace.update(&[0x42u8]);
                            trace.update(&tick.to_le_bytes());
                            trace.update(&(byz_id as u64).to_le_bytes());
                            trace.update(&round.to_le_bytes());
                            trace.update(&seq.to_le_bytes());
                        }
                    }
                }

                // 5c. Periodic state-sync gossip of latest CommitCerts so partitioned/crashed peers catch up.
                if tick.is_multiple_of(6) {
                    for src in 0..honest_nodes {
                        if !nodes[src].is_alive(tick) || nodes[src].durable_linear_log.is_empty() {
                            continue;
                        }
                        let src_len = nodes[src].durable_linear_log.len();
                        let skew = nodes[src].clock_offset_ms;
                        for dst in 0..honest_nodes {
                            if dst == src || !nodes[dst].is_alive(tick) {
                                continue;
                            }
                            let dst_len = nodes[dst].durable_linear_log.len();
                            if dst_len < src_len {
                                let cert = nodes[src].durable_linear_log[dst_len].cert.clone();
                                net.send(
                                    tick,
                                    src,
                                    dst,
                                    skew,
                                    ClusterMessage::SyncCommitCert(cert),
                                    &mut rng,
                                );
                            }
                        }
                    }
                }

                // 5d. Periodic split-brain Byzantine voter equivocation: send conflicting
                //     PrepareVote / CommitVote subsets to disjoint honest peer subsets!
                if config.faulty > 0
                    && tick.is_multiple_of(10)
                    && rng.chance_percent(config.byzantine_rate)
                {
                    let (seq_slot, target_round) = nodes[0..honest_nodes]
                        .iter()
                        .map(|n| (n.durable_linear_log.len() as u64, n.local_round))
                        .max()
                        .unwrap_or((0, 0));
                    for (byz_id, byz_node) in nodes
                        .iter()
                        .enumerate()
                        .take(config.nodes)
                        .skip(honest_nodes)
                    {
                        let tx_a =
                            generate_cluster_tx(0x8000_0000 + global_tx_id, num_accounts, &mut rng);
                        global_tx_id += 1;
                        let tx_b =
                            generate_cluster_tx(0x8000_0000 + global_tx_id, num_accounts, &mut rng);
                        global_tx_id += 1;
                        let da = tx_a.digest();
                        let db = tx_b.digest();
                        if da != db {
                            let va_prep =
                                sign_vote(byz_id, PHASE_PREPARE, target_round, seq_slot, da);
                            let vb_prep =
                                sign_vote(byz_id, PHASE_PREPARE, target_round, seq_slot, db);
                            let va_comm =
                                sign_vote(byz_id, PHASE_COMMIT, target_round, seq_slot, da);
                            let vb_comm =
                                sign_vote(byz_id, PHASE_COMMIT, target_round, seq_slot, db);
                            let skew = byz_node.clock_offset_ms;
                            for h in 0..honest_nodes {
                                if h % 2 == 0 {
                                    net.send(
                                        tick,
                                        byz_id,
                                        h,
                                        skew,
                                        ClusterMessage::PrepareVote {
                                            tx: tx_a.clone(),
                                            vote: va_prep.clone(),
                                        },
                                        &mut rng,
                                    );
                                    net.send(
                                        tick,
                                        byz_id,
                                        h,
                                        skew,
                                        ClusterMessage::CommitVote {
                                            tx: tx_a.clone(),
                                            vote: va_comm.clone(),
                                        },
                                        &mut rng,
                                    );
                                } else {
                                    net.send(
                                        tick,
                                        byz_id,
                                        h,
                                        skew,
                                        ClusterMessage::PrepareVote {
                                            tx: tx_b.clone(),
                                            vote: vb_prep.clone(),
                                        },
                                        &mut rng,
                                    );
                                    net.send(
                                        tick,
                                        byz_id,
                                        h,
                                        skew,
                                        ClusterMessage::CommitVote {
                                            tx: tx_b.clone(),
                                            vote: vb_comm.clone(),
                                        },
                                        &mut rng,
                                    );
                                }
                            }
                            byz_equiv_injected += 1;
                            trace.update(&[0x40u8]);
                            trace.update(&tick.to_le_bytes());
                            trace.update(&(byz_id as u64).to_le_bytes());
                            trace.update(&target_round.to_le_bytes());
                            trace.update(&seq_slot.to_le_bytes());
                        }
                    }
                }
            }
            ConsistencyModel::Causal => {
                // 5a. Drive causal op origination from each honest node's local skewed clock.
                //     Strict per-origin monotonic `origin_seq = durable_vector_clock[origin] + 1`
                //     with durable pending-op replay on drop/crash so no origin_seq gap stalls!
                for origin in 0..honest_nodes {
                    if !nodes[origin].is_alive(tick) {
                        continue;
                    }
                    let now_local_ms = local_time_ms(tick, nodes[origin].clock_offset_ms);
                    if now_local_ms.saturating_sub(nodes[origin].last_proposal_local_ms)
                        < CAUSAL_PROPOSAL_INTERVAL_MS
                    {
                        continue;
                    }
                    // Stagger origin ticks deterministically via rng so multiple origins interleave.
                    if honest_nodes > 1 && !(rng.next_u64() as usize).is_multiple_of(honest_nodes) {
                        continue;
                    }
                    nodes[origin].last_proposal_local_ms = now_local_ms;
                    let expected_next_seq = nodes[origin].durable_vector_clock[origin] + 1;

                    let (op, vote) = if let Some((pending_op, pending_vote)) =
                        nodes[origin].durable_causal_pending_own.clone()
                        && pending_op.origin_seq == expected_next_seq
                    {
                        (pending_op, pending_vote)
                    } else {
                        let origin_seq = expected_next_seq;
                        nodes[origin].durable_causal_next_seq = origin_seq + 1;
                        let mut sender_vc = nodes[origin].durable_vector_clock.clone();
                        sender_vc[origin] = origin_seq;

                        let mut deps = Vec::new();
                        let log_len = nodes[origin].durable_causal_log.len();
                        if log_len >= 1 {
                            deps.push(nodes[origin].durable_causal_log[log_len - 1].op_id);
                        }
                        if log_len >= 2 {
                            let prev_id = nodes[origin].durable_causal_log[log_len - 2].op_id;
                            if !deps.contains(&prev_id) {
                                deps.push(prev_id);
                            }
                        }

                        let tx = generate_backend_cluster_tx(
                            global_tx_id,
                            num_accounts,
                            &config.backend,
                            &spec_literal_hints,
                            &mut tx_sim_clock,
                            &mut tx_timer_skews,
                            &mut rng,
                        );
                        global_tx_id += 1;
                        let op_id = global_op_id;
                        global_op_id += 1;
                        let digest =
                            compute_causal_op_digest(origin, origin_seq, &deps, &sender_vc, &tx);
                        let op = CausalOp {
                            op_id,
                            origin,
                            origin_seq,
                            deps,
                            sender_vc,
                            tx,
                            digest,
                        };
                        let vote =
                            sign_vote(origin, PHASE_CAUSAL, origin as u64, origin_seq, digest);
                        nodes[origin]
                            .durable_votes_cast
                            .insert((PHASE_CAUSAL, origin as u64, origin_seq), vote.clone());
                        nodes[origin].durable_causal_pending_own = Some((op.clone(), vote.clone()));
                        (op, vote)
                    };

                    nodes[origin].ephemeral_inflight_proposals += 1;
                    let skew = nodes[origin].clock_offset_ms;
                    net.broadcast(
                        tick,
                        origin,
                        skew,
                        ClusterMessage::CausalPropose { op, vote },
                        &mut rng,
                    );
                    proposals_sent += 1;
                }

                // 5b. Try staging any causally ready buffered ops on every alive honest node.
                for node in nodes.iter_mut().take(honest_nodes) {
                    if node.is_alive(tick) {
                        maybe_stage_ready_causal_op(node, tick);
                    }
                }

                // 5c. Periodic causal cert anti-entropy sync so crashed/partitioned peers catch up!
                if tick.is_multiple_of(12) {
                    for src in 0..honest_nodes {
                        if !nodes[src].is_alive(tick) || nodes[src].durable_causal_log.is_empty() {
                            continue;
                        }
                        let skew = nodes[src].clock_offset_ms;
                        for dst in 0..honest_nodes {
                            if dst == src || !nodes[dst].is_alive(tick) {
                                continue;
                            }
                            let missing_op_id = nodes[src]
                                .durable_causal_log
                                .iter()
                                .find(|op| {
                                    !nodes[dst].durable_causal_applied_ids.contains(&op.op_id)
                                })
                                .map(|op| op.op_id);
                            if let Some(op_id) = missing_op_id
                                && let Some(cert) = nodes[src].durable_causal_certs.get(&op_id)
                            {
                                net.send(
                                    tick,
                                    src,
                                    dst,
                                    skew,
                                    ClusterMessage::SyncCausalCert(cert.clone()),
                                    &mut rng,
                                );
                            }
                        }
                    }
                }

                // 5d. Split-brain Byzantine causal equivocation injection (disjoint subsets).
                if config.faulty > 0
                    && tick.is_multiple_of(10)
                    && rng.chance_percent(config.byzantine_rate)
                {
                    for (byz_id, byz_node) in nodes
                        .iter()
                        .enumerate()
                        .take(config.nodes)
                        .skip(honest_nodes)
                    {
                        let byz_seq = 1 + (tick / 10);
                        let tx_a =
                            generate_cluster_tx(0x9000_0000 + global_tx_id, num_accounts, &mut rng);
                        global_tx_id += 1;
                        let tx_b =
                            generate_cluster_tx(0x9000_0000 + global_tx_id, num_accounts, &mut rng);
                        global_tx_id += 1;
                        let mut byz_vc = vec![0u64; config.nodes];
                        byz_vc[byz_id] = byz_seq;
                        let da = compute_causal_op_digest(byz_id, byz_seq, &[], &byz_vc, &tx_a);
                        let db = compute_causal_op_digest(byz_id, byz_seq, &[], &byz_vc, &tx_b);
                        if da != db {
                            let op_a = CausalOp {
                                op_id: 0x9000_0000 + global_op_id,
                                origin: byz_id,
                                origin_seq: byz_seq,
                                deps: Vec::new(),
                                sender_vc: byz_vc.clone(),
                                tx: tx_a,
                                digest: da,
                            };
                            global_op_id += 1;
                            let op_b = CausalOp {
                                op_id: 0x9000_0000 + global_op_id,
                                origin: byz_id,
                                origin_seq: byz_seq,
                                deps: Vec::new(),
                                sender_vc: byz_vc,
                                tx: tx_b,
                                digest: db,
                            };
                            global_op_id += 1;
                            let va = sign_vote(byz_id, PHASE_CAUSAL, byz_id as u64, byz_seq, da);
                            let vb = sign_vote(byz_id, PHASE_CAUSAL, byz_id as u64, byz_seq, db);
                            let skew = byz_node.clock_offset_ms;
                            for h in 0..honest_nodes {
                                if h % 2 == 0 {
                                    net.send(
                                        tick,
                                        byz_id,
                                        h,
                                        skew,
                                        ClusterMessage::CausalVote {
                                            op: op_a.clone(),
                                            vote: va.clone(),
                                        },
                                        &mut rng,
                                    );
                                } else {
                                    net.send(
                                        tick,
                                        byz_id,
                                        h,
                                        skew,
                                        ClusterMessage::CausalVote {
                                            op: op_b.clone(),
                                            vote: vb.clone(),
                                        },
                                        &mut rng,
                                    );
                                }
                            }
                            byz_equiv_injected += 1;
                            trace.update(&[0x41u8]);
                            trace.update(&tick.to_le_bytes());
                            trace.update(&(byz_id as u64).to_le_bytes());
                            trace.update(&byz_seq.to_le_bytes());
                        }
                    }
                }
            }
        }

        // 5e. Periodic peer-to-peer evidence gossip so split-brain equivocation sent to
        //     disjoint honest subsets is exchanged and proven even under drops/partitions.
        if honest_nodes >= 2 && tick.is_multiple_of(8) {
            for (src, src_node) in nodes.iter().enumerate().take(honest_nodes) {
                if !src_node.is_alive(tick) || src_node.ephemeral_seen_votes.is_empty() {
                    continue;
                }
                let vote_count = src_node.ephemeral_seen_votes.len();
                let pick_idx = (rng.next_u64() as usize) % vote_count;
                if let Some(vote) = src_node
                    .ephemeral_seen_votes
                    .values()
                    .nth(pick_idx)
                    .cloned()
                {
                    let mut dst = (rng.next_u64() as usize) % (honest_nodes - 1);
                    if dst >= src {
                        dst += 1;
                    }
                    let skew = src_node.clock_offset_ms;
                    net.send(
                        tick,
                        src,
                        dst,
                        skew,
                        ClusterMessage::VoteEvidence(vote),
                        &mut rng,
                    );
                }
            }
        }

        // Optional negative-testing probe injected right before per-tick invariant verification
        // (strictly after `wal_high_water` has recorded at least one prior tick's committed WAL).
        if !probe_fired && probe != ClusterSafetyProbe::None {
            probe_fired = apply_safety_probe(
                probe,
                config.consistency,
                &mut nodes[0..honest_nodes],
                &wal_high_water,
            );
        }

        // 6. INCREMENTAL PER-TICK SAFETY & INVARIANT VERIFICATION (O(quorum) per newly committed entry!)
        let verified_edges = verify_cluster_tick_invariants(
            tick,
            &nodes[0..honest_nodes],
            config.consistency,
            config.nodes,
            quorum_size,
            honest_nodes,
            &config.backend,
            initial_conserved_sum,
            &blame_proofs,
            &mut wal_high_water,
            &mut canonical_linear,
            &mut node_shadow_replays,
            &mut inc_audit,
            &mut exec_ctx,
        )
        .map_err(tag_safety_violation)?;
        safety_checks_passed += 1;
        causal_edges_verified = causal_edges_verified.max(verified_edges);
    }

    // 7. CAUSAL MODE NETWORK HEAL + QUIESCENCE PHASE FOR GENUINE STATE CONVERGENCE!
    let mut quiescence_ticks = 0u64;
    let mut causal_converged = false;
    if config.consistency == ConsistencyModel::Causal {
        net.heal_all();
        net.drop_rate = 0;
        net.dup_rate = 0;
        net.reorder_rate = 0;
        net.partition_rate = 0;
        for node in nodes.iter_mut().take(honest_nodes) {
            node.crashed_until_tick = None;
        }

        for q in 0..CAUSAL_QUIESCENCE_MAX_TICKS {
            let q_tick = config.ticks.saturating_add(q);
            quiescence_ticks += 1;

            // Complete any pending WAL fsyncs cleanly (zero new crashes during quiescence).
            for (node_id, node) in nodes.iter_mut().enumerate().take(honest_nodes) {
                let pending_ready = node
                    .pending_wal
                    .as_ref()
                    .is_some_and(|p| q_tick >= p.fsync_tick());
                if pending_ready {
                    let pending = node.pending_wal.take().unwrap();
                    let committed_msg = apply_pending_wal_fsync(
                        node,
                        pending,
                        &config.backend,
                        &init_state,
                        q_tick,
                        &mut exec_ctx,
                    )
                    .map_err(tag_safety_violation)?;
                    if committed_msg.is_some() {
                        total_commits += 1;
                    }
                    if let Some(gossip) = committed_msg {
                        let skew = node.clock_offset_ms;
                        net.broadcast(q_tick, node_id, skew, gossip, &mut rng);
                    }
                }
            }

            // Deliver all ready messages (no clock-skew expiry during quiescence convergence).
            let ready_events = net.pop_ready(q_tick);
            for ev in ready_events {
                let dst = ev.dst;
                if dst >= honest_nodes {
                    continue;
                }
                let outgoing = handle_honest_message(
                    &mut nodes[dst],
                    ev.src,
                    ev.msg,
                    q_tick,
                    config.nodes,
                    quorum_size,
                    view_change_quorum,
                    honest_nodes,
                    &mut blame_index,
                    &mut blame_proofs,
                )
                .map_err(tag_safety_violation)?;
                let skew = nodes[dst].clock_offset_ms;
                for action in outgoing {
                    match action {
                        OutgoingAction::Broadcast(out_msg) => {
                            net.broadcast(q_tick, dst, skew, out_msg, &mut rng);
                        }
                        OutgoingAction::Unicast {
                            dst: target,
                            msg: out_msg,
                        } => {
                            net.send(q_tick, dst, target, skew, out_msg, &mut rng);
                        }
                    }
                }
            }

            // Full anti-entropy CausalCert sync across all honest node pairs so every op committed
            // by any non-faulty node propagates to every other non-faulty node!
            for src in 0..honest_nodes {
                let skew = nodes[src].clock_offset_ms;
                for dst in 0..honest_nodes {
                    if dst == src {
                        continue;
                    }
                    let missing_certs: Vec<CausalCert> = nodes[src]
                        .durable_causal_log
                        .iter()
                        .filter(|op| !nodes[dst].durable_causal_applied_ids.contains(&op.op_id))
                        .filter_map(|op| nodes[src].durable_causal_certs.get(&op.op_id).cloned())
                        .take(4)
                        .collect();
                    for cert in missing_certs {
                        net.send(
                            q_tick,
                            src,
                            dst,
                            skew,
                            ClusterMessage::SyncCausalCert(cert),
                            &mut rng,
                        );
                    }
                }
            }

            for node in nodes.iter_mut().take(honest_nodes) {
                maybe_stage_ready_causal_op(node, q_tick);
            }

            let verified_edges = verify_cluster_tick_invariants(
                q_tick,
                &nodes[0..honest_nodes],
                config.consistency,
                config.nodes,
                quorum_size,
                honest_nodes,
                &config.backend,
                initial_conserved_sum,
                &blame_proofs,
                &mut wal_high_water,
                &mut canonical_linear,
                &mut node_shadow_replays,
                &mut inc_audit,
                &mut exec_ctx,
            )
            .map_err(tag_safety_violation)?;
            causal_edges_verified = causal_edges_verified.max(verified_edges);

            // Check if all honest nodes have drained all queues, WALs, and committed ops.
            let all_wal_idle = nodes[0..honest_nodes]
                .iter()
                .all(|n| n.pending_wal.is_none());
            let all_ready_empty = nodes[0..honest_nodes]
                .iter()
                .all(|n| n.ephemeral_causal_ready.is_empty());
            let same_applied_set = nodes[0..honest_nodes]
                .iter()
                .all(|n| n.durable_causal_applied_ids == nodes[0].durable_causal_applied_ids);
            if net.queue.is_empty() && all_wal_idle && all_ready_empty && same_applied_set {
                break;
            }
        }

        // Negative-testing probe for Causal state convergence verification.
        if probe == ClusterSafetyProbe::DivergeCausalState && honest_nodes >= 2 {
            let target = &mut nodes[1];
            if target.durable_state.len() >= 2 {
                target.durable_state[0] = target.durable_state[0].wrapping_add(1);
                target.durable_state[1] = target.durable_state[1].wrapping_sub(1);
                target.live_state = target.durable_state.clone();
            } else if let Some(w) = target.durable_state.first_mut() {
                *w = w.wrapping_add(1);
                target.live_state = target.durable_state.clone();
            }
        }
    }

    // 8. FULL FINAL AUDIT AT END OF SIMULATION (all WAL entries, all quorum certs, full
    //    pairwise prefix/causal agreement, AND strict Causal state convergence verification!).
    let final_edges = verify_cluster_final_audit(
        config.ticks.saturating_add(quiescence_ticks),
        &nodes[0..honest_nodes],
        config.consistency,
        config.nodes,
        quorum_size,
        honest_nodes,
        &config.backend,
        initial_conserved_sum,
        &blame_proofs,
        &wal_high_water,
        &canonical_linear,
    )
    .map_err(tag_safety_violation)?;
    causal_edges_verified = causal_edges_verified.max(final_edges);
    if config.consistency == ConsistencyModel::Causal {
        causal_converged = true;
    }

    // Final deterministic trace digest absorbing all honest durable logs, states, and blame proofs.
    for node in &nodes[0..honest_nodes] {
        trace.update(&(node.id as u64).to_le_bytes());
        trace.update(&(node.durable_linear_log.len() as u64).to_le_bytes());
        for entry in &node.durable_linear_log {
            trace.update(&entry.seq.to_le_bytes());
            trace.update(&entry.tx_id.to_le_bytes());
            trace.update(&entry.digest.to_le_bytes());
        }
        trace.update(&(node.durable_causal_log.len() as u64).to_le_bytes());
        for op in &node.durable_causal_log {
            trace.update(&op.op_id.to_le_bytes());
            trace.update(&(op.origin as u64).to_le_bytes());
            trace.update(&op.origin_seq.to_le_bytes());
            trace.update(&op.digest.to_le_bytes());
        }
        for &w in &node.durable_state {
            trace.update(&w.to_le_bytes());
        }
        trace.update(&node.durable_slashed.to_le_bytes());
    }
    trace.update(&(blame_proofs.len() as u64).to_le_bytes());
    for bp in &blame_proofs {
        trace.update(&(bp.culprit as u64).to_le_bytes());
        trace.update(&[bp.phase]);
        trace.update(&bp.view.to_le_bytes());
        trace.update(&bp.seq.to_le_bytes());
        trace.update(&bp.digest_a.to_le_bytes());
        trace.update(&bp.digest_b.to_le_bytes());
    }
    let (trace_digest, trace_events, trace_bytes) = trace.finalize();
    let behavior_projection_sha256 = compute_behavior_projection_digest(
        config.consistency,
        &nodes[0..honest_nodes],
        &config.backend,
    )
    .map_err(tag_safety_violation)?;

    let mut pre_fsync_crashes = 0u64;
    let mut post_fsync_crashes = 0u64;
    let mut binary_executions = 0u64;
    let mut rv64_executions = 0u64;
    let mut wasm_executions = 0u64;
    let mut target_swaps = 0u64;
    let mut rejected_swaps = 0u64;
    let mut pending_effects_recovered = 0u64;
    let mut effects_validated = 0u64;
    let mut min_honest_committed = usize::MAX;
    let mut max_honest_committed = 0usize;
    let mut node_summaries = Vec::with_capacity(config.nodes);

    for node in &nodes {
        let committed_len = match config.consistency {
            ConsistencyModel::Linearizable => node.durable_linear_log.len(),
            ConsistencyModel::Causal => node.durable_causal_log.len(),
        };
        if !node.is_byzantine {
            pre_fsync_crashes += node.pre_fsync_crashes;
            post_fsync_crashes += node.post_fsync_crashes;
            binary_executions += node.binary_executions;
            rv64_executions += node.rv64_executions;
            wasm_executions += node.wasm_executions;
            target_swaps += node.target_swaps;
            rejected_swaps += node.rejected_swaps;
            pending_effects_recovered += node.pending_effects_recovered;
            effects_validated += node.effects_validated;
            min_honest_committed = min_honest_committed.min(committed_len);
            max_honest_committed = max_honest_committed.max(committed_len);
        }
        node_summaries.push(ClusterNodeSummary {
            node_id: node.id,
            is_byzantine: node.is_byzantine,
            committed_len,
            final_state: node.durable_state.clone(),
            final_live_state: node.live_state.clone(),
            clock_offset_ms: node.clock_offset_ms,
            slashed_mask: node.durable_slashed,
            pre_fsync_crashes: node.pre_fsync_crashes,
            post_fsync_crashes: node.post_fsync_crashes,
            binary_executions: node.binary_executions,
            rv64_executions: node.rv64_executions,
            wasm_executions: node.wasm_executions,
            target_swaps: node.target_swaps,
            rejected_swaps: node.rejected_swaps,
            pending_effects_recovered: node.pending_effects_recovered,
        });
    }
    if min_honest_committed == usize::MAX {
        min_honest_committed = 0;
    }
    match &config.backend {
        ClusterNodeBackend::BftPaymentLedger => {}
        ClusterNodeBackend::VerifiedRv64Binary { .. }
        | ClusterNodeBackend::VerifiedRv64Candidate { .. } => {
            if binary_executions == 0 || rv64_executions == 0 || bin_sha.is_none() {
                return Err(
                    "CLUSTER SAFETY VIOLATION: VerifiedRv64Binary backend completed with binary_executions == 0 (no commits executed on real RV64 binary) [safety_violations=1]"
                        .to_string(),
                );
            }
        }
        ClusterNodeBackend::VerifiedWasmBinary { .. } => {
            if binary_executions == 0 || wasm_executions == 0 || bin_sha.is_none() {
                return Err(
                    "CLUSTER SAFETY VIOLATION: VerifiedWasmBinary backend completed with wasm_executions == 0 (no commits executed on real isolated Wasm binary) [safety_violations=1]"
                        .to_string(),
                );
            }
        }
        ClusterNodeBackend::MixedVerifiedBackends { .. } => {
            if rv64_executions == 0
                || wasm_executions == 0
                || target_swaps == 0
                || bin_sha.is_none()
            {
                return Err(format!(
                    "CLUSTER SAFETY VIOLATION: MixedVerifiedBackends completed without exercising both targets and swaps (rv64_executions={rv64_executions}, wasm_executions={wasm_executions}, target_swaps={target_swaps}) [safety_violations=1]"
                ));
            }
        }
    }

    let wall_time_ms = wall_start.elapsed().as_millis() as u64;

    Ok(ClusterDstReport {
        nodes: config.nodes,
        faulty: config.faulty,
        honest_nodes,
        quorum_size,
        ticks: config.ticks,
        seed: config.seed,
        consistency: config.consistency,
        backend_label: config.backend.label().to_string(),
        binary_sha256: bin_sha,
        proposals_sent,
        messages_sent: net.messages_sent,
        messages_delivered: net.messages_delivered,
        partition_events: net.partition_events,
        partition_drops: net.partition_drops,
        packets_dropped: net.packets_dropped,
        packets_duplicated: net.packets_duplicated,
        packets_reordered: net.packets_reordered,
        clock_skew_events,
        view_changes,
        clock_expired_messages,
        pre_fsync_crashes,
        post_fsync_crashes,
        byzantine_equivocations_injected: byz_equiv_injected,
        blame_proofs_collected: blame_proofs.len() as u64,
        blame_proofs,
        binary_executions,
        rv64_executions,
        wasm_executions,
        target_swaps,
        rejected_swaps,
        pending_effects_recovered,
        effects_validated,
        total_commits,
        min_honest_committed,
        max_honest_committed,
        causal_edges_verified,
        causal_converged,
        quiescence_ticks,
        incremental_cert_verifications: inc_audit.incremental_cert_verifications,
        safety_checks_passed,
        safety_violations: 0,
        node_summaries,
        trace_digest,
        behavior_projection_sha256,
        trace_events,
        trace_bytes,
        wall_time_ms,
    })
}

fn apply_safety_probe(
    probe: ClusterSafetyProbe,
    consistency: ConsistencyModel,
    honest: &mut [ClusterNode],
    wal_high_water: &[NodeWalHighWaterMark],
) -> bool {
    match probe {
        ClusterSafetyProbe::None => false,
        ClusterSafetyProbe::DropCommittedWalEntry => match consistency {
            ConsistencyModel::Linearizable => {
                if let Some((idx, node)) = honest.iter_mut().enumerate().find(|(i, n)| {
                    wal_high_water[*i].linear_entries.len() >= 2 && n.durable_linear_log.len() >= 2
                }) {
                    let target_len = wal_high_water[idx].linear_entries.len() - 1;
                    node.durable_linear_log.truncate(target_len);
                    return true;
                }
                false
            }
            ConsistencyModel::Causal => {
                if let Some((idx, node)) = honest.iter_mut().enumerate().find(|(i, n)| {
                    wal_high_water[*i].causal_entries.len() >= 2 && n.durable_causal_log.len() >= 2
                }) {
                    let target_len = wal_high_water[idx].causal_entries.len() - 1;
                    node.durable_causal_log.truncate(target_len);
                    return true;
                }
                false
            }
        },
        ClusterSafetyProbe::MutateCommittedWalEntry => match consistency {
            ConsistencyModel::Linearizable => {
                if let Some((_, node)) = honest.iter_mut().enumerate().find(|(i, n)| {
                    !wal_high_water[*i].linear_entries.is_empty()
                        && !n.durable_linear_log.is_empty()
                }) {
                    node.durable_linear_log[0].digest ^= 1;
                    return true;
                }
                false
            }
            ConsistencyModel::Causal => {
                if let Some((_, node)) = honest.iter_mut().enumerate().find(|(i, n)| {
                    !wal_high_water[*i].causal_entries.is_empty()
                        && !n.durable_causal_log.is_empty()
                }) {
                    node.durable_causal_log[0].digest ^= 1;
                    return true;
                }
                false
            }
        },
        ClusterSafetyProbe::CorruptDurableState => {
            if consistency != ConsistencyModel::Linearizable {
                return false;
            }
            // Prefer corrupting a node whose log length differs from another honest node
            // (testing lagging-replica corruption detection), else the first committed node.
            let lengths: Vec<usize> = honest.iter().map(|n| n.durable_linear_log.len()).collect();
            let target_idx = lengths
                .iter()
                .enumerate()
                .find(|&(i, &len)| {
                    len >= 1
                        && !wal_high_water[i].linear_entries.is_empty()
                        && honest[i].durable_state.len() >= 2
                        && lengths.iter().filter(|&&l| l == len).count() == 1
                })
                .or_else(|| {
                    lengths.iter().enumerate().find(|&(i, &len)| {
                        len >= 1
                            && !wal_high_water[i].linear_entries.is_empty()
                            && honest[i].durable_state.len() >= 2
                    })
                })
                .map(|(i, _)| i);
            if let Some(idx) = target_idx {
                // Perturb two words by +1/-1 so conserved sum STILL holds, testing replay check!
                honest[idx].durable_state[0] = honest[idx].durable_state[0].wrapping_add(1);
                honest[idx].durable_state[1] = honest[idx].durable_state[1].wrapping_sub(1);
                honest[idx].live_state = honest[idx].durable_state.clone();
                return true;
            }
            false
        }
        ClusterSafetyProbe::ForgeCausalCert => {
            if consistency != ConsistencyModel::Causal {
                return false;
            }
            if let Some((_, node)) = honest.iter_mut().enumerate().find(|(i, n)| {
                !wal_high_water[*i].causal_entries.is_empty() && !n.durable_causal_log.is_empty()
            }) {
                let op_id = node.durable_causal_log[0].op_id;
                if let Some(cert) = node.durable_causal_certs.get_mut(&op_id) {
                    cert.votes.truncate(1);
                    return true;
                }
            }
            false
        }
        ClusterSafetyProbe::DivergeCausalState => false,
    }
}

fn validate_cluster_config(config: &ClusterDstConfig) -> Result<(), String> {
    if config.nodes == 0 || config.nodes > 64 {
        return Err(format!(
            "cluster --nodes ({}) must be in 1..=64",
            config.nodes
        ));
    }
    if config.ticks == 0 {
        return Err("cluster --ticks must be >= 1".to_string());
    }
    if config.faulty >= config.nodes {
        return Err(format!(
            "cluster --faulty ({}) must be < --nodes ({})",
            config.faulty, config.nodes
        ));
    }
    if config.faulty > 0 && config.nodes < 3 * config.faulty + 1 {
        return Err(format!(
            "BFT safety requires nodes >= 3*faulty + 1 (at_most {} of {} violated: need >= {} nodes)",
            config.faulty,
            config.nodes,
            3 * config.faulty + 1
        ));
    }
    for (name, rate) in [
        ("--partition-rate", config.partition_rate),
        ("--drop-rate", config.drop_rate),
        ("--dup-rate", config.dup_rate),
        ("--reorder-rate", config.reorder_rate),
        ("--crash-rate", config.crash_rate),
        ("--byzantine-rate", config.byzantine_rate),
    ] {
        if rate > 100 {
            return Err(format!("{name} ({rate}) must be in 0..=100"));
        }
    }
    match &config.backend {
        ClusterNodeBackend::BftPaymentLedger => {}
        ClusterNodeBackend::VerifiedRv64Binary {
            words,
            init_state,
            durable_mask,
            ..
        } => {
            if words.is_empty() {
                return Err("VerifiedRv64Binary words must be non-empty".to_string());
            }
            if init_state.len() != durable_mask.len() {
                return Err(format!(
                    "VerifiedRv64Binary init_state length ({}) != durable_mask length ({})",
                    init_state.len(),
                    durable_mask.len()
                ));
            }
        }
        ClusterNodeBackend::VerifiedRv64Candidate {
            rv64,
            init_state,
            durable_mask,
            ..
        } => {
            if rv64.words.is_empty() {
                return Err("VerifiedRv64Candidate rv64 words must be non-empty".to_string());
            }
            if init_state.len() != durable_mask.len() {
                return Err(format!(
                    "VerifiedRv64Candidate init_state length ({}) != durable_mask length ({})",
                    init_state.len(),
                    durable_mask.len()
                ));
            }
        }
        ClusterNodeBackend::VerifiedWasmBinary {
            wasm,
            init_state,
            durable_mask,
            ..
        } => {
            if wasm.wasm_bytes.is_empty() {
                return Err("VerifiedWasmBinary wasm_bytes must be non-empty".to_string());
            }
            if init_state.len() != durable_mask.len() {
                return Err(format!(
                    "VerifiedWasmBinary init_state length ({}) != durable_mask length ({})",
                    init_state.len(),
                    durable_mask.len()
                ));
            }
        }
        ClusterNodeBackend::MixedVerifiedBackends {
            rv64,
            wasm,
            swap_interval_commits,
            inject_interrupted_swap_rate,
            init_state,
            durable_mask,
            ..
        } => {
            if rv64.words.is_empty() {
                return Err("MixedVerifiedBackends rv64 words must be non-empty".to_string());
            }
            if wasm.wasm_bytes.is_empty() {
                return Err("MixedVerifiedBackends wasm_bytes must be non-empty".to_string());
            }
            if *swap_interval_commits == 0 {
                return Err("MixedVerifiedBackends swap_interval_commits must be >= 1".to_string());
            }
            if *inject_interrupted_swap_rate > 100 {
                return Err(format!(
                    "MixedVerifiedBackends inject_interrupted_swap_rate ({inject_interrupted_swap_rate}) must be in 0..=100"
                ));
            }
            if init_state.len() != durable_mask.len() {
                return Err(format!(
                    "MixedVerifiedBackends init_state length ({}) != durable_mask length ({})",
                    init_state.len(),
                    durable_mask.len()
                ));
            }
        }
    }
    if let Some(spec) = config.backend.checked_spec() {
        if let Some(topo) = &spec.spec_meta.deploy_topology {
            if let Some(expected_n) = topo.nodes
                && config.nodes as u64 != expected_n
            {
                return Err(format!(
                    "cluster --nodes ({}) does not match spec '{}' deploy topology nodes ({expected_n})",
                    config.nodes,
                    spec.name()
                ));
            }
            for (service, replica_count) in &topo.replicas {
                if *replica_count > 0 && (config.nodes as u64) < *replica_count {
                    return Err(format!(
                        "cluster --nodes ({}) is fewer than spec '{}' deploy topology replicas for '{service}' ({replica_count})",
                        config.nodes,
                        spec.name()
                    ));
                }
            }
        }
        for item in &spec.ast.items {
            if let TopItem::Compose(c) = item {
                for clause in &c.at_most {
                    if config.nodes as u64 != clause.total {
                        return Err(format!(
                            "cluster --nodes ({}) does not match spec '{}' at_most {} of {} faulty",
                            config.nodes,
                            spec.name(),
                            clause.faulty,
                            clause.total
                        ));
                    }
                    if config.faulty as u64 > clause.faulty {
                        return Err(format!(
                            "cluster --faulty ({}) exceeds spec '{}' at_most {} of {} faulty bound",
                            config.faulty,
                            spec.name(),
                            clause.faulty,
                            clause.total
                        ));
                    }
                }
            }
        }
    }
    Ok(())
}

fn local_time_ms(tick: u64, clock_offset_ms: i64) -> i64 {
    let base_ms = i64::try_from(tick).unwrap_or(i64::MAX).saturating_mul(10);
    base_ms.saturating_add(clock_offset_ms)
}

fn sample_clock_skew(rng: &mut SplitMix64, max_skew_ms: u64) -> i64 {
    if max_skew_ms == 0 {
        return 0;
    }
    let clamped = max_skew_ms.min(MAX_SAFE_CLOCK_SKEW_MS);
    let span = clamped.saturating_mul(2);
    let raw = rng.gen_range(0, span);
    (raw as i64) - (clamped as i64)
}

fn generate_backend_cluster_tx(
    tx_id: u64,
    num_accounts: u64,
    backend: &ClusterNodeBackend,
    literal_hints: &[u64],
    sim_clock: &mut u64,
    timer_skews: &mut u64,
    rng: &mut SplitMix64,
) -> ClusterTx {
    if let Some(spec) = backend.checked_spec() {
        let handlers = spec.handlers();
        let is_single_transfer_like = handlers.len() == 1 && handlers[0].arg_count == 3;
        if !handlers.is_empty() && !is_single_transfer_like {
            let (cmd, args) = generate_sim_message_public(
                rng,
                handlers,
                spec.state_fields(),
                literal_hints,
                sim_clock,
                timer_skews,
            );
            return ClusterTx { tx_id, cmd, args };
        }
    }
    if let Some(profile) = backend.tx_profile()
        && !profile.handlers.is_empty()
    {
        let is_single_transfer_like =
            profile.handlers.len() == 1 && profile.handlers[0].1.len() == 3;
        if !is_single_transfer_like {
            let (cmd, param_names) =
                &profile.handlers[(rng.next_u64() as usize) % profile.handlers.len()];
            let mut args = [0u64; 3];
            for (idx, pname) in param_names.iter().take(3).enumerate() {
                let lower = pname.to_ascii_lowercase();
                args[idx] = if matches!(lower.as_str(), "seat" | "s" | "slot" | "bit" | "idx") {
                    rng.next_u64() % 64
                } else if matches!(
                    lower.as_str(),
                    "src" | "dst" | "from" | "to" | "acct" | "account"
                ) {
                    rng.next_u64() % num_accounts.max(2)
                } else if matches!(lower.as_str(), "amt" | "amount" | "delta" | "val") {
                    rng.gen_range(1, 20)
                } else {
                    rng.next_u64() % 16
                };
            }
            return ClusterTx {
                tx_id,
                cmd: *cmd,
                args,
            };
        }
    }
    generate_cluster_tx(tx_id, num_accounts, rng)
}

fn generate_cluster_tx(tx_id: u64, num_accounts: u64, rng: &mut SplitMix64) -> ClusterTx {
    let n = num_accounts.max(2);
    let src = rng.next_u64() % n;
    let mut dst = rng.next_u64() % (n - 1);
    if dst >= src {
        dst += 1;
    }
    let amount = rng.gen_range(1, 15);
    ClusterTx {
        tx_id,
        cmd: 0,
        args: [src, dst, amount],
    }
}

fn compute_causal_op_digest(
    origin: usize,
    origin_seq: u64,
    deps: &[u64],
    sender_vc: &[u64],
    tx: &ClusterTx,
) -> u64 {
    let mut h = Hasher::new();
    h.update_domain("wrela.dst.cluster.causal_op");
    h.update(&(origin as u64).to_le_bytes());
    h.update(&origin_seq.to_le_bytes());
    h.update(&(deps.len() as u64).to_le_bytes());
    for &d in deps {
        h.update(&d.to_le_bytes());
    }
    h.update(&(sender_vc.len() as u64).to_le_bytes());
    for &v in sender_vc {
        h.update(&v.to_le_bytes());
    }
    h.update(&tx.digest().to_le_bytes());
    let dig = h.finalize();
    u64::from_le_bytes(dig.as_bytes()[0..8].try_into().unwrap())
}

enum VoteRecordOutcome {
    AlreadySeen,
    NewlyRecorded,
    Equivocation(EquivocationBlameProof),
}

fn record_vote_and_check_equivocation(
    node: &mut ClusterNode,
    vote: &SignedVote,
    tick: u64,
    honest_nodes: usize,
    blame_index: &mut BTreeSet<(usize, u8, u64, u64, u64, u64)>,
    blame_proofs: &mut Vec<EquivocationBlameProof>,
) -> Result<VoteRecordOutcome, String> {
    if !verify_vote_sig(vote) {
        return Ok(VoteRecordOutcome::AlreadySeen);
    }
    let key = (vote.signer, vote.phase, vote.view, vote.seq);
    if let Some(prev) = node.ephemeral_seen_votes.get(&key) {
        if prev.digest != vote.digest {
            if vote.signer < honest_nodes {
                return Err(format!(
                    "CLUSTER SAFETY VIOLATION at tick {tick}: honest node {} equivocated on (phase={}, view={}, seq={})",
                    vote.signer, vote.phase, vote.view, vote.seq
                ));
            }
            let (da, sa, db, sb) = if prev.digest < vote.digest {
                (prev.digest, prev.sig, vote.digest, vote.sig)
            } else {
                (vote.digest, vote.sig, prev.digest, prev.sig)
            };
            let proof = EquivocationBlameProof {
                culprit: vote.signer,
                phase: vote.phase,
                view: vote.view,
                seq: vote.seq,
                digest_a: da,
                digest_b: db,
                sig_a: sa,
                sig_b: sb,
                detected_by: node.id,
                detected_tick: tick,
            };
            node.slash(vote.signer);
            if blame_index.insert((proof.culprit, proof.phase, proof.view, proof.seq, da, db)) {
                blame_proofs.push(proof.clone());
            }
            return Ok(VoteRecordOutcome::Equivocation(proof));
        }
        Ok(VoteRecordOutcome::AlreadySeen)
    } else {
        node.ephemeral_seen_votes.insert(key, vote.clone());
        Ok(VoteRecordOutcome::NewlyRecorded)
    }
}

#[allow(clippy::too_many_arguments)]
fn handle_honest_message(
    node: &mut ClusterNode,
    src: usize,
    msg: ClusterMessage,
    tick: u64,
    total_nodes: usize,
    quorum_size: usize,
    view_change_quorum: usize,
    honest_nodes: usize,
    blame_index: &mut BTreeSet<(usize, u8, u64, u64, u64, u64)>,
    blame_proofs: &mut Vec<EquivocationBlameProof>,
) -> Result<Vec<OutgoingAction>, String> {
    let mut out = Vec::new();

    match msg {
        ClusterMessage::BlameEvidence(proof) => {
            if verify_blame_proof(&proof) {
                if proof.culprit < honest_nodes {
                    return Err(format!(
                        "CLUSTER SAFETY VIOLATION at tick {tick}: valid blame proof against honest node {}",
                        proof.culprit
                    ));
                }
                node.slash(proof.culprit);
                let key = (
                    proof.culprit,
                    proof.phase,
                    proof.view,
                    proof.seq,
                    proof.digest_a.min(proof.digest_b),
                    proof.digest_a.max(proof.digest_b),
                );
                if blame_index.insert(key) {
                    blame_proofs.push(proof);
                }
            }
        }
        ClusterMessage::VoteEvidence(vote) => {
            if let VoteRecordOutcome::Equivocation(proof) = record_vote_and_check_equivocation(
                node,
                &vote,
                tick,
                honest_nodes,
                blame_index,
                blame_proofs,
            )? {
                out.push(OutgoingAction::Broadcast(ClusterMessage::BlameEvidence(
                    proof,
                )));
            }
        }
        ClusterMessage::Heartbeat { view, seq } => {
            let cur_seq = node.durable_linear_log.len() as u64;
            let expected_leader = ((seq as usize) + (view as usize)) % total_nodes;
            if seq == cur_seq
                && view == node.local_round
                && src == expected_leader
                && !node.is_slashed(src)
            {
                node.last_heartbeat_seen_local_ms = local_time_ms(tick, node.clock_offset_ms);
            }
        }
        ClusterMessage::ViewChange { vote } => {
            if vote.phase != PHASE_VIEW_CHANGE || vote.digest != 0 || !verify_vote_sig(&vote) {
                return Ok(out);
            }
            if node.is_slashed(vote.signer) {
                return Ok(out);
            }
            let cur_seq = node.durable_linear_log.len() as u64;
            if vote.seq != cur_seq || vote.view <= node.local_round {
                return Ok(out);
            }
            node.ephemeral_view_changes
                .entry((cur_seq, vote.view))
                .or_default()
                .insert(vote.signer);

            // Tendermint f+1 skip-ahead: if >= `view_change_quorum` distinct peers are at
            // rounds strictly above `node.local_round`, advance to the highest round supported
            // by at least `view_change_quorum` peers (bounded by an honest peer's round).
            let mut max_round_by_signer: BTreeMap<usize, u64> = BTreeMap::new();
            for (&(s, r), signers) in &node.ephemeral_view_changes {
                if s == cur_seq && r > node.local_round {
                    for &signer in signers {
                        let e = max_round_by_signer.entry(signer).or_insert(0);
                        if r > *e {
                            *e = r;
                        }
                    }
                }
            }
            if max_round_by_signer.len() >= view_change_quorum {
                let mut rounds: Vec<u64> = max_round_by_signer.into_values().collect();
                rounds.sort_unstable();
                let target_round = rounds[rounds.len() - view_change_quorum];
                if target_round > node.local_round {
                    node.reset_round_timers(tick, target_round);
                    let my_vc = sign_vote(node.id, PHASE_VIEW_CHANGE, target_round, cur_seq, 0);
                    node.ephemeral_view_changes
                        .entry((cur_seq, target_round))
                        .or_default()
                        .insert(node.id);
                    out.push(OutgoingAction::Broadcast(ClusterMessage::ViewChange {
                        vote: my_vc,
                    }));
                }
            }
        }
        ClusterMessage::Propose {
            view,
            seq,
            tx,
            digest,
            lock_cert,
        } => {
            if tx.digest() != digest {
                return Ok(out);
            }
            let cur_seq = node.durable_linear_log.len() as u64;
            let expected_leader = ((seq as usize) + (view as usize)) % total_nodes;
            if seq != cur_seq
                || view != node.local_round
                || src != expected_leader
                || node.is_slashed(src)
            {
                return Ok(out);
            }
            node.last_heartbeat_seen_local_ms = local_time_ms(tick, node.clock_offset_ms);
            // Tendermint POLCA rule: a valid higher-view `PrepareCert` for `(seq, digest)` safely
            // unlocks any older lock on `seq` (mathematically impossible if an older value committed).
            if let Some(cert) = lock_cert
                && cert.seq == seq
                && cert.digest == digest
                && cert.view < view
                && verify_prepare_cert(&cert, quorum_size)
            {
                let should_upgrade = match node.durable_locks.get(&seq) {
                    None => true,
                    Some(prev) => cert.view > prev.view,
                };
                if should_upgrade {
                    node.durable_locks.insert(
                        seq,
                        LockedSlot {
                            view: cert.view,
                            digest,
                            tx: tx.clone(),
                            prepare_cert: cert,
                        },
                    );
                }
            }
            // Enforce Tendermint/PBFT durable lock: if locked on `seq`, ONLY vote for locked digest!
            if let Some(lock) = node.durable_locks.get(&seq)
                && lock.digest != digest
            {
                return Ok(out);
            }
            let vote_key = (PHASE_PREPARE, view, seq);
            if let Some(existing) = node.durable_votes_cast.get(&vote_key) {
                if existing.digest == digest {
                    // Repopulate tx cache after crash recovery; periodic re-gossip handles bounded resends.
                    node.ephemeral_tx_cache.insert(digest, tx);
                }
                return Ok(out);
            }
            let vote = sign_vote(node.id, PHASE_PREPARE, view, seq, digest);
            node.durable_votes_cast.insert(vote_key, vote.clone());
            node.ephemeral_tx_cache.insert(digest, tx.clone());
            out.push(OutgoingAction::Broadcast(ClusterMessage::PrepareVote {
                tx,
                vote,
            }));
        }
        ClusterMessage::PrepareVote { tx, vote } => {
            if vote.phase != PHASE_PREPARE || tx.digest() != vote.digest || !verify_vote_sig(&vote)
            {
                return Ok(out);
            }
            match record_vote_and_check_equivocation(
                node,
                &vote,
                tick,
                honest_nodes,
                blame_index,
                blame_proofs,
            )? {
                VoteRecordOutcome::Equivocation(proof) => {
                    out.push(OutgoingAction::Broadcast(ClusterMessage::BlameEvidence(
                        proof,
                    )));
                    return Ok(out);
                }
                VoteRecordOutcome::NewlyRecorded => {
                    // Forward newly observed peer votes across the even/odd honest subset boundary!
                    if vote.signer != node.id && honest_nodes >= 2 {
                        let ring_peer = (node.id + 1) % honest_nodes;
                        out.push(OutgoingAction::Unicast {
                            dst: ring_peer,
                            msg: ClusterMessage::VoteEvidence(vote.clone()),
                        });
                    }
                }
                VoteRecordOutcome::AlreadySeen => {}
            }
            if node.is_slashed(vote.signer) {
                return Ok(out);
            }
            let cur_seq = node.durable_linear_log.len() as u64;
            if vote.seq < cur_seq {
                return Ok(out);
            }

            node.ephemeral_tx_cache.insert(vote.digest, tx.clone());
            let bucket = node
                .ephemeral_prepare_votes
                .entry((vote.view, vote.seq, vote.digest))
                .or_default();
            bucket.insert(vote.signer, vote.clone());
            let count = bucket.len();

            if count >= quorum_size {
                // PrepareQC formed: durably lock `(seq, digest)` along with its verifiable POLCA
                // `PrepareCert` BEFORE casting CommitVote!
                let should_lock = match node.durable_locks.get(&vote.seq) {
                    None => true,
                    Some(prev) => {
                        vote.view > prev.view
                            || (vote.view == prev.view && prev.digest == vote.digest)
                    }
                };
                if should_lock {
                    let prepare_cert = PrepareCert {
                        seq: vote.seq,
                        view: vote.view,
                        digest: vote.digest,
                        votes: bucket.values().cloned().collect(),
                    };
                    node.durable_locks.insert(
                        vote.seq,
                        LockedSlot {
                            view: vote.view,
                            digest: vote.digest,
                            tx: tx.clone(),
                            prepare_cert,
                        },
                    );
                    let commit_key = (PHASE_COMMIT, vote.view, vote.seq);
                    if !node.durable_votes_cast.contains_key(&commit_key) {
                        let cv = sign_vote(node.id, PHASE_COMMIT, vote.view, vote.seq, vote.digest);
                        node.durable_votes_cast.insert(commit_key, cv.clone());
                        out.push(OutgoingAction::Broadcast(ClusterMessage::CommitVote {
                            tx,
                            vote: cv,
                        }));
                    }
                }
            }
        }
        ClusterMessage::CommitVote { tx, vote } => {
            if vote.phase != PHASE_COMMIT || tx.digest() != vote.digest || !verify_vote_sig(&vote) {
                return Ok(out);
            }
            match record_vote_and_check_equivocation(
                node,
                &vote,
                tick,
                honest_nodes,
                blame_index,
                blame_proofs,
            )? {
                VoteRecordOutcome::Equivocation(proof) => {
                    out.push(OutgoingAction::Broadcast(ClusterMessage::BlameEvidence(
                        proof,
                    )));
                    return Ok(out);
                }
                VoteRecordOutcome::NewlyRecorded => {
                    if vote.signer != node.id && honest_nodes >= 2 {
                        let ring_peer = (node.id + 1) % honest_nodes;
                        out.push(OutgoingAction::Unicast {
                            dst: ring_peer,
                            msg: ClusterMessage::VoteEvidence(vote.clone()),
                        });
                    }
                }
                VoteRecordOutcome::AlreadySeen => {}
            }
            if node.is_slashed(vote.signer) {
                return Ok(out);
            }
            let cur_seq = node.durable_linear_log.len() as u64;
            if vote.seq != cur_seq {
                return Ok(out);
            }
            let bucket = node
                .ephemeral_commit_votes
                .entry((vote.view, vote.seq, vote.digest))
                .or_default();
            bucket.insert(vote.signer, vote.clone());

            if bucket.len() >= quorum_size && node.pending_wal.is_none() {
                let votes: Vec<SignedVote> = bucket.values().cloned().collect();
                let cert = CommitCert {
                    seq: vote.seq,
                    view: vote.view,
                    tx,
                    digest: vote.digest,
                    votes,
                };
                node.pending_wal = Some(PendingWalCommit::Linearizable {
                    cert,
                    fsync_tick: tick.saturating_add(1),
                });
            }
        }
        ClusterMessage::SyncCommitCert(cert) => {
            let cur_seq = node.durable_linear_log.len() as u64;
            if cert.seq != cur_seq || node.pending_wal.is_some() {
                return Ok(out);
            }
            if verify_commit_cert(&cert, quorum_size) {
                node.pending_wal = Some(PendingWalCommit::Linearizable {
                    cert,
                    fsync_tick: tick.saturating_add(1),
                });
            }
        }
        ClusterMessage::CausalPropose { op, vote } => {
            if !is_well_formed_causal_op(&op, total_nodes)
                || vote.phase != PHASE_CAUSAL
                || vote.digest != op.digest
                || vote.view != op.origin as u64
                || vote.seq != op.origin_seq
                || !verify_vote_sig(&vote)
            {
                return Ok(out);
            }
            match record_vote_and_check_equivocation(
                node,
                &vote,
                tick,
                honest_nodes,
                blame_index,
                blame_proofs,
            )? {
                VoteRecordOutcome::Equivocation(proof) => {
                    out.push(OutgoingAction::Broadcast(ClusterMessage::BlameEvidence(
                        proof,
                    )));
                    return Ok(out);
                }
                VoteRecordOutcome::NewlyRecorded => {
                    if vote.signer != node.id && honest_nodes >= 2 {
                        let ring_peer = (node.id + 1) % honest_nodes;
                        out.push(OutgoingAction::Unicast {
                            dst: ring_peer,
                            msg: ClusterMessage::VoteEvidence(vote.clone()),
                        });
                    }
                }
                VoteRecordOutcome::AlreadySeen => {}
            }
            if node.is_slashed(vote.signer) || node.is_slashed(op.origin) {
                return Ok(out);
            }

            let bucket = node
                .ephemeral_causal_votes
                .entry((op.origin, op.origin_seq, op.digest))
                .or_default();
            bucket.insert(vote.signer, vote);

            let cast_key = (PHASE_CAUSAL, op.origin as u64, op.origin_seq);
            if !node.durable_votes_cast.contains_key(&cast_key) {
                let my_vote = sign_vote(
                    node.id,
                    PHASE_CAUSAL,
                    op.origin as u64,
                    op.origin_seq,
                    op.digest,
                );
                node.durable_votes_cast.insert(cast_key, my_vote.clone());
                out.push(OutgoingAction::Broadcast(ClusterMessage::CausalVote {
                    op: op.clone(),
                    vote: my_vote,
                }));
            }
        }
        ClusterMessage::CausalVote { op, vote } => {
            if !is_well_formed_causal_op(&op, total_nodes)
                || vote.phase != PHASE_CAUSAL
                || vote.digest != op.digest
                || vote.view != op.origin as u64
                || vote.seq != op.origin_seq
                || !verify_vote_sig(&vote)
            {
                return Ok(out);
            }
            match record_vote_and_check_equivocation(
                node,
                &vote,
                tick,
                honest_nodes,
                blame_index,
                blame_proofs,
            )? {
                VoteRecordOutcome::Equivocation(proof) => {
                    out.push(OutgoingAction::Broadcast(ClusterMessage::BlameEvidence(
                        proof,
                    )));
                    return Ok(out);
                }
                VoteRecordOutcome::NewlyRecorded => {
                    if vote.signer != node.id && honest_nodes >= 2 {
                        let ring_peer = (node.id + 1) % honest_nodes;
                        out.push(OutgoingAction::Unicast {
                            dst: ring_peer,
                            msg: ClusterMessage::VoteEvidence(vote.clone()),
                        });
                    }
                }
                VoteRecordOutcome::AlreadySeen => {}
            }
            if node.is_slashed(vote.signer) || node.is_slashed(op.origin) {
                return Ok(out);
            }

            let bucket = node
                .ephemeral_causal_votes
                .entry((op.origin, op.origin_seq, op.digest))
                .or_default();
            bucket.insert(vote.signer, vote);

            if bucket.len() >= quorum_size && !node.durable_causal_applied_ids.contains(&op.op_id) {
                let votes: Vec<SignedVote> = bucket.values().cloned().collect();
                node.ephemeral_causal_ready
                    .entry(op.op_id)
                    .or_insert(CausalCert { op, votes });
                maybe_stage_ready_causal_op(node, tick);
            }
        }
        ClusterMessage::SyncCausalCert(cert) => {
            if !node.durable_causal_applied_ids.contains(&cert.op.op_id)
                && verify_causal_cert(&cert, quorum_size, total_nodes)
            {
                node.ephemeral_causal_ready
                    .entry(cert.op.op_id)
                    .or_insert(cert);
                maybe_stage_ready_causal_op(node, tick);
            }
        }
    }

    Ok(out)
}

fn is_well_formed_causal_op(op: &CausalOp, total_nodes: usize) -> bool {
    if op.origin >= total_nodes || op.origin_seq == 0 || op.sender_vc.len() != total_nodes {
        return false;
    }
    if op.sender_vc[op.origin] != op.origin_seq {
        return false;
    }
    let expected_digest =
        compute_causal_op_digest(op.origin, op.origin_seq, &op.deps, &op.sender_vc, &op.tx);
    op.digest == expected_digest
}

fn is_causal_op_ready(node: &ClusterNode, op: &CausalOp) -> bool {
    if node.durable_causal_applied_ids.contains(&op.op_id) {
        return false;
    }
    if op.origin >= node.durable_vector_clock.len()
        || op.sender_vc.len() != node.durable_vector_clock.len()
    {
        return false;
    }
    // Strict per-origin FIFO monotonicity: `origin_seq == vc[origin] + 1`.
    if op.origin_seq != node.durable_vector_clock[op.origin].saturating_add(1) {
        return false;
    }
    if op.sender_vc[op.origin] != op.origin_seq {
        return false;
    }
    // Vector-clock causal delivery condition: for all other peers p != origin,
    // `sender_vc[p] <= local_vc[p]`.
    for (p, &sv) in op.sender_vc.iter().enumerate() {
        if p != op.origin && sv > node.durable_vector_clock[p] {
            return false;
        }
    }
    // Explicit causal dependency list must also be satisfied.
    op.deps
        .iter()
        .all(|d| node.durable_causal_applied_ids.contains(d))
}

fn maybe_stage_ready_causal_op(node: &mut ClusterNode, tick: u64) {
    if node.pending_wal.is_some() {
        return;
    }
    let ready_id = node
        .ephemeral_causal_ready
        .iter()
        .find(|(_, cert)| is_causal_op_ready(node, &cert.op))
        .map(|(&op_id, _)| op_id);

    if let Some(op_id) = ready_id
        && let Some(cert) = node.ephemeral_causal_ready.remove(&op_id)
    {
        node.pending_wal = Some(PendingWalCommit::Causal {
            cert,
            fsync_tick: tick.saturating_add(1),
        });
    }
}

fn verify_blame_proof(proof: &EquivocationBlameProof) -> bool {
    if proof.digest_a == proof.digest_b {
        return false;
    }
    let exp_a = compute_vote_sig(
        proof.culprit,
        proof.phase,
        proof.view,
        proof.seq,
        proof.digest_a,
    );
    let exp_b = compute_vote_sig(
        proof.culprit,
        proof.phase,
        proof.view,
        proof.seq,
        proof.digest_b,
    );
    proof.sig_a == exp_a && proof.sig_b == exp_b
}

fn verify_prepare_cert(cert: &PrepareCert, quorum_size: usize) -> bool {
    let mut signers = BTreeSet::new();
    for v in &cert.votes {
        if v.phase == PHASE_PREPARE
            && v.view == cert.view
            && v.seq == cert.seq
            && v.digest == cert.digest
            && verify_vote_sig(v)
        {
            signers.insert(v.signer);
        }
    }
    signers.len() >= quorum_size
}

fn verify_commit_cert(cert: &CommitCert, quorum_size: usize) -> bool {
    if cert.tx.digest() != cert.digest {
        return false;
    }
    let mut signers = BTreeSet::new();
    for v in &cert.votes {
        if v.phase == PHASE_COMMIT
            && v.view == cert.view
            && v.seq == cert.seq
            && v.digest == cert.digest
            && verify_vote_sig(v)
        {
            signers.insert(v.signer);
        }
    }
    signers.len() >= quorum_size
}

fn verify_causal_cert(cert: &CausalCert, quorum_size: usize, total_nodes: usize) -> bool {
    if !is_well_formed_causal_op(&cert.op, total_nodes) {
        return false;
    }
    let mut signers = BTreeSet::new();
    for v in &cert.votes {
        if v.phase == PHASE_CAUSAL
            && v.view == cert.op.origin as u64
            && v.seq == cert.op.origin_seq
            && v.digest == cert.op.digest
            && verify_vote_sig(v)
        {
            signers.insert(v.signer);
        }
    }
    signers.len() >= quorum_size
}

fn collect_ext_stmt_effect_tags(stmts: &[LoweredExtStmt], out: &mut BTreeSet<u64>) {
    for stmt in stmts {
        match stmt {
            LoweredExtStmt::EmitEff { tag, .. } => {
                out.insert(*tag);
            }
            LoweredExtStmt::IfElse { thens, elses, .. } => {
                collect_ext_stmt_effect_tags(thens, out);
                collect_ext_stmt_effect_tags(elses, out);
            }
            _ => {}
        }
    }
}

fn collect_spec_valid_effect_tags(spec: &CheckedSpec) -> BTreeSet<u64> {
    let mut tags: BTreeSet<u64> = spec.effect_decls().iter().map(|d| d.tag).collect();
    if spec.spec_meta.has_extended_behavior
        && let Some(ref v3) = spec.lowered_spec
    {
        match v3 {
            LoweredExtendedSpec::Machine(m) => {
                for eff in &m.effects {
                    tags.insert(eff.tag);
                }
                for h in &m.handlers {
                    collect_ext_stmt_effect_tags(&h.stmts, &mut tags);
                }
            }
            LoweredExtendedSpec::Compose(c) => {
                for (_, ch) in &c.children {
                    for eff in &ch.effects {
                        tags.insert(eff.tag);
                    }
                    for h in &ch.handlers {
                        collect_ext_stmt_effect_tags(&h.stmts, &mut tags);
                    }
                }
            }
            _ => {}
        }
    }
    tags
}

fn validate_cluster_binary_effects(
    backend: &ClusterNodeBackend,
    status: u64,
    effects: &[EffectRecord],
    ctx: &str,
) -> Result<(), String> {
    if !backend.is_verified_binary_mode() {
        return Ok(());
    }
    let max_effects = backend.max_effects_cap();

    if effects.len() > max_effects {
        return Err(format!(
            "CLUSTER EFFECT VIOLATION ({ctx}): emitted {} effect(s) exceeding max_effects ({max_effects})",
            effects.len()
        ));
    }
    if status != 0 {
        if !effects.is_empty() {
            return Err(format!(
                "CLUSTER EFFECT VIOLATION ({ctx}): rejected step (status={status}) emitted {} effect(s)",
                effects.len()
            ));
        }
        return Ok(());
    }

    if let Some(spec) = backend.checked_spec() {
        let spec_max = spec.max_effects() as usize;
        if effects.len() > spec_max {
            return Err(format!(
                "CLUSTER EFFECT VIOLATION ({ctx}): emitted {} effect(s) exceeding spec '{}' max_effects ({spec_max})",
                effects.len(),
                spec.name()
            ));
        }
        let valid_tags = collect_spec_valid_effect_tags(spec);
        for eff in effects {
            if !valid_tags.contains(&eff.tag) {
                return Err(format!(
                    "CLUSTER EFFECT VIOLATION ({ctx}): emitted undeclared effect tag {} for spec '{}' (declared tags={valid_tags:?})",
                    eff.tag,
                    spec.name()
                ));
            }
        }
    } else if let Some(profile) = backend.tx_profile()
        && !profile.valid_effect_tags.is_empty()
    {
        for eff in effects {
            if !profile.valid_effect_tags.contains(&eff.tag) {
                return Err(format!(
                    "CLUSTER EFFECT VIOLATION ({ctx}): emitted undeclared effect tag {} (declared tags={:?})",
                    eff.tag, profile.valid_effect_tags
                ));
            }
        }
    }
    Ok(())
}

/// Executes a single machine transition on either the verified RV64IM or isolated Wasm runner.
fn exec_step_on_target(
    target: ActiveClusterTarget,
    pre_state: &[u64],
    tx: &ClusterTx,
    backend: &ClusterNodeBackend,
    exec_ctx: &mut ClusterExecContext,
    ctx: &str,
) -> Result<(u64, u64, Vec<u64>, Vec<EffectRecord>), String> {
    let max_effects = backend.max_effects_cap();
    match (backend, target) {
        (ClusterNodeBackend::VerifiedRv64Binary { words, .. }, _) => {
            let out = run_verified_binary(
                words,
                pre_state,
                ElfMode::Machine {
                    cmd: tx.cmd,
                    args: tx.args,
                    out_words: pre_state.len(),
                    max_effects,
                },
            )
            .map_err(|e| format!("{ctx} RV64IM execution failed: {e}"))?;
            let VerifiedRunOutput::Machine(m) = out else {
                unreachable!();
            };
            Ok((m.status, m.reply, m.post_state, m.effects))
        }
        (ClusterNodeBackend::VerifiedRv64Candidate { rv64, .. }, _)
        | (ClusterNodeBackend::MixedVerifiedBackends { rv64, .. }, ActiveClusterTarget::Rv64) => {
            let out = run_verified_binary_for_profile(
                rv64.profile,
                &rv64.words,
                pre_state,
                ElfMode::Machine {
                    cmd: tx.cmd,
                    args: tx.args,
                    out_words: pre_state.len(),
                    max_effects,
                },
                rv64.allow_zkr,
            )
            .map_err(|e| format!("{ctx} RV64IM execution failed: {e}"))?;
            let VerifiedRunOutput::Machine(m) = out else {
                unreachable!();
            };
            Ok((m.status, m.reply, m.post_state, m.effects))
        }
        (ClusterNodeBackend::VerifiedWasmBinary { wasm, .. }, _)
        | (ClusterNodeBackend::MixedVerifiedBackends { wasm, .. }, ActiveClusterTarget::Wasm) => {
            let runner = exec_ctx
                .wasm_runner
                .as_mut()
                .ok_or_else(|| format!("{ctx}: isolated Wasm runner missing for Wasm execution"))?;
            let step = if wasm.canonical_handler_abi {
                let arg_count = backend
                    .tx_profile()
                    .and_then(|p| p.handlers.iter().find(|(cid, _)| *cid == tx.cmd))
                    .map_or(0, |(_, params)| params.len().min(3));
                runner
                    .call_canonical_machine_step(
                        pre_state,
                        tx.cmd,
                        &tx.args[..arg_count],
                        max_effects,
                    )
                    .map_err(|e| format!("{ctx} isolated Wasm execution failed: {e}"))?
            } else {
                runner
                    .call_machine_step(pre_state, tx.cmd, tx.args, max_effects)
                    .map_err(|e| format!("{ctx} isolated Wasm execution failed: {e}"))?
            };
            let post = if step.status == 0 {
                step.post_state_words.clone()
            } else {
                pre_state.to_vec()
            };
            Ok((step.status, step.reply, post, step.effects.clone()))
        }
        (ClusterNodeBackend::BftPaymentLedger, _) => {
            unreachable!("BftPaymentLedger handled directly")
        }
    }
}

/// Selects the concrete target actually executed by `replay_tx_canonical`.
fn canonical_replay_target(backend: &ClusterNodeBackend) -> ActiveClusterTarget {
    match backend {
        ClusterNodeBackend::VerifiedRv64Binary { .. }
        | ClusterNodeBackend::VerifiedRv64Candidate { .. }
        | ClusterNodeBackend::BftPaymentLedger => ActiveClusterTarget::Rv64,
        ClusterNodeBackend::MixedVerifiedBackends { rv64, wasm, .. }
            if rv64.repr_codec != wasm.repr_codec =>
        {
            ActiveClusterTarget::Rv64
        }
        ClusterNodeBackend::VerifiedWasmBinary { .. }
        | ClusterNodeBackend::MixedVerifiedBackends { .. } => ActiveClusterTarget::Wasm,
    }
}

/// Deterministic canonical replay of `tx` against `prev_live` — PRESERVES ephemeral state across
/// non-crash ticks (ephemeral words are reset ONLY on explicit node crash events!).
fn replay_tx_canonical(
    prev_live: &[u64],
    tx: &ClusterTx,
    backend: &ClusterNodeBackend,
    tick: u64,
    exec_ctx: &mut ClusterExecContext,
) -> Result<Vec<u64>, String> {
    match backend {
        ClusterNodeBackend::BftPaymentLedger => {
            let mut next = prev_live.to_vec();
            let src = tx.args[0] as usize;
            let dst = tx.args[1] as usize;
            let amt = tx.args[2];
            if src < next.len()
                && dst < next.len()
                && src != dst
                && amt > 0
                && next[src] >= amt
                && next[dst].checked_add(amt).is_some()
            {
                next[src] -= amt;
                next[dst] += amt;
            }
            Ok(next)
        }
        ClusterNodeBackend::VerifiedRv64Binary { .. }
        | ClusterNodeBackend::VerifiedRv64Candidate { .. } => {
            let ctx = format!("canonical replay at tick {tick}");
            let (status, _reply, post, effects) = exec_step_on_target(
                ActiveClusterTarget::Rv64,
                prev_live,
                tx,
                backend,
                exec_ctx,
                &ctx,
            )?;
            validate_cluster_binary_effects(backend, status, &effects, &ctx)?;
            if status == 0 {
                Ok(post)
            } else if post != prev_live {
                Err(format!(
                    "canonical replay at tick {tick}: rejected RV64IM step mutated state"
                ))
            } else {
                Ok(prev_live.to_vec())
            }
        }
        ClusterNodeBackend::VerifiedWasmBinary { .. }
        | ClusterNodeBackend::MixedVerifiedBackends { .. } => {
            let ctx = format!("canonical replay at tick {tick}");
            // In Mixed mode, replay on the warm isolated Wasm runner when codecs match, or on RV64
            // when repr codecs differ (since `init_state` is in RV64's representation).
            let replay_target = canonical_replay_target(backend);
            let (status, _reply, post, effects) =
                exec_step_on_target(replay_target, prev_live, tx, backend, exec_ctx, &ctx)?;
            validate_cluster_binary_effects(backend, status, &effects, &ctx)?;
            if status == 0 {
                Ok(post)
            } else if post != prev_live {
                Err(format!(
                    "canonical replay at tick {tick}: rejected step mutated state"
                ))
            } else {
                Ok(prev_live.to_vec())
            }
        }
    }
}

/// Computes the unique, order-independent canonical topological ordering of a committed causal
/// DAG (strictly preserving every `deps` and `sender_vc` happens-before edge, breaking concurrent
/// ties deterministically by `(op.origin, op.origin_seq, op.op_id)`).
fn canonical_causal_topological_order(ops: &[CausalOp]) -> Vec<usize> {
    let n = ops.len();
    if n <= 1 {
        return (0..n).collect();
    }
    let mut by_id: BTreeMap<u64, usize> = BTreeMap::new();
    let mut by_origin_seq: BTreeMap<(usize, u64), usize> = BTreeMap::new();
    for (idx, op) in ops.iter().enumerate() {
        by_id.insert(op.op_id, idx);
        by_origin_seq.insert((op.origin, op.origin_seq), idx);
    }

    let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
    let mut in_deg: Vec<usize> = vec![0; n];

    for (idx, op) in ops.iter().enumerate() {
        for &dep_id in &op.deps {
            if let Some(&dep_idx) = by_id.get(&dep_id)
                && dep_idx != idx
                && adj[dep_idx].insert(idx)
            {
                in_deg[idx] += 1;
            }
        }
        if op.origin_seq > 1
            && let Some(&prev_idx) = by_origin_seq.get(&(op.origin, op.origin_seq - 1))
            && prev_idx != idx
            && adj[prev_idx].insert(idx)
        {
            in_deg[idx] += 1;
        }
        for (peer, &vc_val) in op.sender_vc.iter().enumerate() {
            if peer != op.origin
                && vc_val > 0
                && let Some(&pred_idx) = by_origin_seq.get(&(peer, vc_val))
                && pred_idx != idx
                && adj[pred_idx].insert(idx)
            {
                in_deg[idx] += 1;
            }
        }
    }

    let mut ready: BTreeSet<((usize, u64, u64), usize)> = BTreeSet::new();
    for (idx, &deg) in in_deg.iter().enumerate() {
        if deg == 0 {
            let op = &ops[idx];
            ready.insert(((op.origin, op.origin_seq, op.op_id), idx));
        }
    }

    let mut order = Vec::with_capacity(n);
    while let Some(&first) = ready.first() {
        ready.remove(&first);
        let u = first.1;
        order.push(u);
        for &v in &adj[u] {
            in_deg[v] -= 1;
            if in_deg[v] == 0 {
                let op = &ops[v];
                ready.insert(((op.origin, op.origin_seq, op.op_id), v));
            }
        }
    }
    order
}

fn rematerialize_causal_durable_state(
    node: &mut ClusterNode,
    backend: &ClusterNodeBackend,
    init_state: &[u64],
    tick: u64,
    exec_ctx: &mut ClusterExecContext,
) -> Result<(), String> {
    let order = canonical_causal_topological_order(&node.durable_causal_log);
    let mut cur_live = init_state.to_vec();
    let replay_target = canonical_replay_target(backend);
    for idx in order {
        let tx = &node.durable_causal_log[idx].tx;
        cur_live = replay_tx_canonical(&cur_live, tx, backend, tick, exec_ctx)?;
        match backend {
            ClusterNodeBackend::BftPaymentLedger => {}
            ClusterNodeBackend::VerifiedRv64Binary { .. }
            | ClusterNodeBackend::VerifiedRv64Candidate { .. } => {
                node.binary_executions += 1;
                node.rv64_executions += 1;
            }
            ClusterNodeBackend::VerifiedWasmBinary { .. } => {
                node.binary_executions += 1;
                node.wasm_executions += 1;
            }
            ClusterNodeBackend::MixedVerifiedBackends { .. } => {
                node.binary_executions += 1;
                match replay_target {
                    ActiveClusterTarget::Rv64 => node.rv64_executions += 1,
                    ActiveClusterTarget::Wasm => node.wasm_executions += 1,
                }
            }
        }
    }
    let mut next_durable = backend.reset_ephemeral_words(&cur_live);
    if let ClusterNodeBackend::MixedVerifiedBackends { rv64, wasm, .. } = backend
        && rv64.repr_codec != wasm.repr_codec
        && node.active_target == ActiveClusterTarget::Wasm
    {
        let canonical = rv64.repr_codec.export_public(&next_durable)?;
        let converted = wasm
            .repr_codec
            .import_public(&canonical, wasm.state_words)?;
        next_durable = backend.reset_ephemeral_words(&converted);
    }
    // Preserve live ephemeral slots while syncing durable slots to canonical convergent state.
    let mut next_live = node.live_state.clone();
    if let Some(durable_mask) = backend.durable_mask_slice()
        && next_live.len() == next_durable.len()
        && durable_mask.len() == next_durable.len()
    {
        for (i, &is_dur) in durable_mask.iter().enumerate() {
            if is_dur {
                next_live[i] = next_durable[i];
            }
        }
    } else {
        next_live = next_durable.clone();
    }
    node.durable_state = next_durable;
    node.live_state = next_live;
    Ok(())
}

fn effect_records_to_dispatched(
    seq: u64,
    effects: &[EffectRecord],
    backend: &ClusterNodeBackend,
) -> Vec<DispatchedEffect> {
    effects
        .iter()
        .enumerate()
        .map(|(index, rec)| {
            let port = backend
                .tx_profile()
                .and_then(|p| p.effect_names.get(rec.tag as usize).cloned())
                .unwrap_or_else(|| format!("effect_{}", rec.tag));
            DispatchedEffect {
                seq,
                index,
                tag: rec.tag,
                port,
                args: vec![rec.arg0, rec.arg1, rec.arg2],
                secret_arg_mask: 0,
            }
        })
        .collect()
}

fn apply_tx_to_state(
    node: &mut ClusterNode,
    tx: &ClusterTx,
    commit_seq: u64,
    backend: &ClusterNodeBackend,
    tick: u64,
    exec_ctx: &mut ClusterExecContext,
) -> Result<(), String> {
    match backend {
        ClusterNodeBackend::BftPaymentLedger => {
            let src = tx.args[0] as usize;
            let dst = tx.args[1] as usize;
            let amt = tx.args[2];
            let accepted = src < node.durable_state.len()
                && dst < node.durable_state.len()
                && src != dst
                && amt > 0
                && node.durable_state[src] >= amt
                && node.durable_state[dst].checked_add(amt).is_some();
            let reply = if accepted {
                node.durable_state[src] -= amt;
                node.durable_state[dst] += amt;
                node.durable_state[dst]
            } else {
                0
            };
            node.live_state = node.durable_state.clone();
            let canonical_post_state =
                backend.project_canonical_state(&node.durable_state, node.active_target)?;
            node.observed_steps.push(ObservedStep {
                cmd: tx.cmd,
                args: tx.args,
                accepted,
                reply,
                reply_redacted: false,
                effects: Vec::new(),
                canonical_post_state,
            });
            Ok(())
        }
        ClusterNodeBackend::VerifiedRv64Binary { .. }
        | ClusterNodeBackend::VerifiedRv64Candidate { .. }
        | ClusterNodeBackend::VerifiedWasmBinary { .. }
        | ClusterNodeBackend::MixedVerifiedBackends { .. } => {
            let pre = node.live_state.clone();
            let ctx = format!("cluster node {} tick {tick}", node.id);
            let target = match backend {
                ClusterNodeBackend::VerifiedRv64Binary { .. }
                | ClusterNodeBackend::VerifiedRv64Candidate { .. } => ActiveClusterTarget::Rv64,
                ClusterNodeBackend::VerifiedWasmBinary { .. } => ActiveClusterTarget::Wasm,
                ClusterNodeBackend::MixedVerifiedBackends { .. } => node.active_target,
                ClusterNodeBackend::BftPaymentLedger => unreachable!(),
            };
            let (status, reply, post_state, effects) =
                exec_step_on_target(target, &pre, tx, backend, exec_ctx, &ctx)?;
            validate_cluster_binary_effects(backend, status, &effects, &ctx)?;
            node.binary_executions += 1;
            match target {
                ActiveClusterTarget::Rv64 => node.rv64_executions += 1,
                ActiveClusterTarget::Wasm => node.wasm_executions += 1,
            }
            node.effects_validated += effects.len() as u64;
            let dispatched = effect_records_to_dispatched(commit_seq, &effects, backend);
            if status == 0 {
                node.live_state = post_state.clone();
                node.durable_state = backend.reset_ephemeral_words(&post_state);
                if !dispatched.is_empty() {
                    node.pending_outbox.push(OutboxEntry {
                        seq: commit_seq,
                        effects: dispatched.clone(),
                        out_log_acked: false,
                        adapter_acked_count: 0,
                        adapters_required: false,
                    });
                }
            } else if post_state != pre {
                return Err(format!(
                    "cluster node {} tick {tick}: rejected RV64IM step mutated state",
                    node.id
                ));
            }
            let canonical_post_state =
                backend.project_canonical_state(&node.durable_state, target)?;
            node.observed_steps.push(ObservedStep {
                cmd: tx.cmd,
                args: tx.args,
                accepted: status == 0,
                reply: if status == 0 { reply } else { 0 },
                reply_redacted: false,
                effects: if status == 0 { dispatched } else { Vec::new() },
                canonical_post_state,
            });
            Ok(())
        }
    }
}

/// Performs a deterministic cross-target (`rv64im <-> wasm_int`) hot-swap on an honest node
/// via `CanonicalCheckpoint`, preserving pending outbox entries and verifying fail-closed
/// rejection of tampered digests and stale epochs before committing the swap.
fn maybe_perform_mixed_target_swap(
    node: &mut ClusterNode,
    committed_seq: u64,
    backend: &ClusterNodeBackend,
    tick: u64,
    exec_ctx: &mut ClusterExecContext,
) -> Result<(), String> {
    let ClusterNodeBackend::MixedVerifiedBackends {
        behavior_id,
        rv64,
        wasm,
        swap_interval_commits,
        inject_interrupted_swap_rate,
        ..
    } = backend
    else {
        node.pending_outbox.clear();
        return Ok(());
    };

    if committed_seq == 0 || !committed_seq.is_multiple_of(*swap_interval_commits) {
        node.pending_outbox.clear();
        return Ok(());
    }

    let (src_target_name, src_receipt, src_codec, dst_target, dst_codec, dst_words) =
        match node.active_target {
            ActiveClusterTarget::Rv64 => (
                "rv64im",
                rv64.receipt_id,
                rv64.repr_codec,
                ActiveClusterTarget::Wasm,
                wasm.repr_codec,
                wasm.state_words,
            ),
            ActiveClusterTarget::Wasm => (
                "wasm_int",
                wasm.receipt_id,
                wasm.repr_codec,
                ActiveClusterTarget::Rv64,
                rv64.repr_codec,
                rv64.state_words,
            ),
        };

    let canonical_state = src_codec.export_public(&node.durable_state)?;
    let schema_fields = vec![CheckpointFieldSchema {
        name: "public_durable".into(),
        ty: if src_codec == BuiltinReprCodec::Direct {
            format!("Array<U64>[{}]", node.durable_state.len())
        } else {
            "Set<Seat>".into()
        },
        word_count: if src_codec == BuiltinReprCodec::Direct {
            node.durable_state.len()
        } else {
            1
        },
        durability: CheckpointFieldDurability::Durable,
    }];

    let cp = CanonicalCheckpoint::build(
        *behavior_id,
        src_receipt,
        src_target_name.into(),
        src_codec.repr_name().into(),
        schema_fields.clone(),
        canonical_state,
        node.active_epoch,
        committed_seq,
        node.pending_outbox.clone(),
        SecretHandoffMeta::default(),
    )?;
    cp.validate_monotonic_swap(
        *behavior_id,
        &schema_fields,
        node.active_epoch,
        committed_seq,
    )
    .map_err(|e| {
        format!(
            "CLUSTER CHECKPOINT VIOLATION at node {} tick {tick}: exported checkpoint invalid: {e}",
            node.id
        )
    })?;

    // Exercise fail-closed tampered / stale-epoch / wrong-behavior rejection checks through
    // the real checkpoint rejection gate and confirm zero state mutation before committing.
    if node.target_swaps == 0
        || exec_ctx
            .swap_rng
            .chance_percent(*inject_interrupted_swap_rate)
    {
        let pre_durable = node.durable_state.clone();
        let pre_live = node.live_state.clone();
        let pre_target = node.active_target;
        let pre_epoch = node.active_epoch;

        let mut tampered = cp.clone();
        tampered.checkpoint_sha256 = wrela_admit::sha256::Digest::from_bytes([0u8; 32]);
        if tampered
            .validate_monotonic_swap(
                *behavior_id,
                &schema_fields,
                node.active_epoch,
                committed_seq,
            )
            .is_ok()
        {
            return Err(format!(
                "CLUSTER CHECKPOINT VIOLATION at node {} tick {tick}: tampered checkpoint digest was not rejected",
                node.id
            ));
        }
        node.rejected_swaps += 1;

        if node.active_epoch > 0 {
            let stale_cp = CanonicalCheckpoint::build(
                *behavior_id,
                src_receipt,
                src_target_name.into(),
                src_codec.repr_name().into(),
                schema_fields.clone(),
                cp.canonical_state.clone(),
                node.active_epoch - 1,
                committed_seq,
                node.pending_outbox.clone(),
                SecretHandoffMeta::default(),
            )?;
            if stale_cp
                .validate_monotonic_swap(
                    *behavior_id,
                    &schema_fields,
                    node.active_epoch,
                    committed_seq,
                )
                .is_ok()
            {
                return Err(format!(
                    "CLUSTER CHECKPOINT VIOLATION at node {} tick {tick}: stale-epoch checkpoint was not rejected",
                    node.id
                ));
            }
            node.rejected_swaps += 1;
        } else {
            let wrong_bid = wrela_admit::sha256::BehaviorId::new(wrela_admit::sha256::sha256(
                b"wrela.cluster.wrong_behavior_probe",
            ));
            let wrong_bid_cp = CanonicalCheckpoint::build(
                wrong_bid,
                src_receipt,
                src_target_name.into(),
                src_codec.repr_name().into(),
                schema_fields.clone(),
                cp.canonical_state.clone(),
                node.active_epoch,
                committed_seq,
                node.pending_outbox.clone(),
                SecretHandoffMeta::default(),
            )?;
            if wrong_bid_cp
                .validate_monotonic_swap(
                    *behavior_id,
                    &schema_fields,
                    node.active_epoch,
                    committed_seq,
                )
                .is_ok()
            {
                return Err(format!(
                    "CLUSTER CHECKPOINT VIOLATION at node {} tick {tick}: wrong-behavior checkpoint was not rejected",
                    node.id
                ));
            }
            node.rejected_swaps += 1;
        }

        if node.durable_state != pre_durable
            || node.live_state != pre_live
            || node.active_target != pre_target
            || node.active_epoch != pre_epoch
        {
            return Err(format!(
                "CLUSTER CHECKPOINT VIOLATION at node {} tick {tick}: rejected checkpoint probe mutated node state",
                node.id
            ));
        }
    }

    // Import into destination representation and preserve pending outbox across the swap.
    let imported_durable = dst_codec.import_public(&cp.canonical_state, dst_words)?;
    node.durable_state = backend.reset_ephemeral_words(&imported_durable);
    node.live_state = node.durable_state.clone();
    node.active_target = dst_target;
    node.active_epoch = node.active_epoch.saturating_add(1);
    node.target_swaps += 1;

    // Drain carried-over pending outbox entries on the destination target.
    let carried_effects: u64 = cp
        .pending_outbox
        .iter()
        .map(|entry| entry.effects.len() as u64)
        .sum();
    node.pending_effects_recovered += carried_effects;
    node.pending_outbox.clear();
    Ok(())
}

fn apply_pending_wal_fsync(
    node: &mut ClusterNode,
    pending: PendingWalCommit,
    backend: &ClusterNodeBackend,
    init_state: &[u64],
    tick: u64,
    exec_ctx: &mut ClusterExecContext,
) -> Result<Option<ClusterMessage>, String> {
    match pending {
        PendingWalCommit::Linearizable { cert, .. } => {
            if cert.seq != node.durable_linear_log.len() as u64 {
                return Ok(None);
            }
            apply_tx_to_state(node, &cert.tx, cert.seq + 1, backend, tick, exec_ctx)?;
            node.durable_linear_log.push(CommittedLinearEntry {
                seq: cert.seq,
                tx_id: cert.tx.tx_id,
                digest: cert.digest,
                cert: cert.clone(),
            });
            maybe_perform_mixed_target_swap(
                node,
                node.durable_linear_log.len() as u64,
                backend,
                tick,
                exec_ctx,
            )?;
            node.reset_round_timers(tick, 0);
            Ok(Some(ClusterMessage::SyncCommitCert(cert)))
        }
        PendingWalCommit::Causal { cert, .. } => {
            if node.durable_causal_applied_ids.contains(&cert.op.op_id) {
                return Ok(None);
            }
            // Enforce full causal + vector-clock readiness right at the fsync barrier too!
            if !is_causal_op_ready(node, &cert.op) {
                node.ephemeral_causal_ready.insert(cert.op.op_id, cert);
                return Ok(None);
            }

            // Detect whether `cert.op` is concurrent with and canonically earlier than any
            // already-applied op (in which case canonical topological rematerialization guarantees
            // Strong Eventual Consistency across all non-faulty replicas!).
            let new_key = (cert.op.origin, cert.op.origin_seq, cert.op.op_id);
            let needs_canonical_remat = node.durable_causal_log.iter().any(|prev| {
                let prev_happened_before = prev.origin < cert.op.sender_vc.len()
                    && prev.origin_seq <= cert.op.sender_vc[prev.origin];
                let prev_key = (prev.origin, prev.origin_seq, prev.op_id);
                !prev_happened_before && new_key < prev_key
            });

            if !needs_canonical_remat {
                apply_tx_to_state(
                    node,
                    &cert.op.tx,
                    (node.durable_causal_log.len() + 1) as u64,
                    backend,
                    tick,
                    exec_ctx,
                )?;
            }
            node.durable_vector_clock[cert.op.origin] = cert.op.origin_seq;
            if cert.op.origin == node.id
                && node
                    .durable_causal_pending_own
                    .as_ref()
                    .is_some_and(|(p, _)| p.origin_seq <= cert.op.origin_seq)
            {
                node.durable_causal_pending_own = None;
            }
            node.durable_causal_origin_digests
                .insert((cert.op.origin, cert.op.origin_seq), cert.op.digest);
            node.durable_causal_applied_ids.insert(cert.op.op_id);
            node.durable_causal_certs
                .insert(cert.op.op_id, cert.clone());
            node.durable_causal_log.push(cert.op.clone());

            if needs_canonical_remat {
                rematerialize_causal_durable_state(node, backend, init_state, tick, exec_ctx)?;
            }
            maybe_perform_mixed_target_swap(
                node,
                node.durable_causal_log.len() as u64,
                backend,
                tick,
                exec_ctx,
            )?;
            Ok(Some(ClusterMessage::SyncCausalCert(cert)))
        }
    }
}

fn conserved_sum(backend: &ClusterNodeBackend, state: &[u64]) -> Option<u64> {
    match backend {
        ClusterNodeBackend::BftPaymentLedger => {
            Some(state.iter().fold(0u64, |acc, &x| acc.wrapping_add(x)))
        }
        ClusterNodeBackend::VerifiedRv64Binary {
            conserved_slice: Some((off, len)),
            ..
        }
        | ClusterNodeBackend::VerifiedRv64Candidate {
            conserved_slice: Some((off, len)),
            ..
        }
        | ClusterNodeBackend::VerifiedWasmBinary {
            conserved_slice: Some((off, len)),
            ..
        }
        | ClusterNodeBackend::MixedVerifiedBackends {
            conserved_slice: Some((off, len)),
            ..
        } => {
            let (off, len) = (*off, *len);
            if off + len <= state.len() {
                Some(
                    state[off..off + len]
                        .iter()
                        .fold(0u64, |acc, &x| acc.wrapping_add(x)),
                )
            } else {
                None
            }
        }
        ClusterNodeBackend::VerifiedRv64Binary {
            conserved_slice: None,
            ..
        }
        | ClusterNodeBackend::VerifiedRv64Candidate {
            conserved_slice: None,
            ..
        }
        | ClusterNodeBackend::VerifiedWasmBinary {
            conserved_slice: None,
            ..
        }
        | ClusterNodeBackend::MixedVerifiedBackends {
            conserved_slice: None,
            ..
        } => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn verify_cluster_tick_invariants(
    tick: u64,
    honest: &[ClusterNode],
    consistency: ConsistencyModel,
    total_nodes: usize,
    quorum_size: usize,
    honest_nodes: usize,
    backend: &ClusterNodeBackend,
    initial_sum: Option<u64>,
    blame_proofs: &[EquivocationBlameProof],
    wal_high_water: &mut [NodeWalHighWaterMark],
    canonical_linear: &mut CanonicalLinearReplay,
    node_shadow_replays: &mut [NodeShadowReplay],
    inc_audit: &mut IncrementalClusterAudit,
    exec_ctx: &mut ClusterExecContext,
) -> Result<u64, String> {
    // 1. Incremental blame proof verification (O(new blame proofs)).
    for bp in &blame_proofs[inc_audit.verified_blame_count..] {
        if !verify_blame_proof(bp) {
            return Err(format!(
                "CLUSTER SAFETY VIOLATION at tick {tick}: invalid cryptographic blame proof for node {}",
                bp.culprit
            ));
        }
        if bp.culprit < honest_nodes {
            return Err(format!(
                "CLUSTER SAFETY VIOLATION at tick {tick}: honest node {} falsely blamed",
                bp.culprit
            ));
        }
    }
    inc_audit.verified_blame_count = blame_proofs.len();

    // 2. Per-node conservation, ephemeral/durable separation, and lowered domain invariants.
    for node in honest {
        let projected_durable = backend.reset_ephemeral_words(&node.durable_state);
        if node.durable_state != projected_durable {
            return Err(format!(
                "CLUSTER EPHEMERAL LEAK VIOLATION at tick {tick}: node {} durable_state contains non-reset ephemeral words ({:?} vs {:?})",
                node.id, node.durable_state, projected_durable
            ));
        }
        let projected_live = backend.reset_ephemeral_words(&node.live_state);
        if projected_live != node.durable_state {
            return Err(format!(
                "CLUSTER STATE CONSISTENCY VIOLATION at tick {tick}: node {} live_state durable projection {:?} != durable_state {:?}",
                node.id, projected_live, node.durable_state
            ));
        }
        if let Some(expected_sum) = initial_sum {
            let cur_durable = conserved_sum(backend, &node.durable_state).unwrap_or(0);
            if cur_durable != expected_sum {
                return Err(format!(
                    "CLUSTER SAFETY VIOLATION at tick {tick}: node {} durable sum drifted from {expected_sum} to {cur_durable}",
                    node.id
                ));
            }
            let cur_live = conserved_sum(backend, &node.live_state).unwrap_or(0);
            if cur_live != expected_sum {
                return Err(format!(
                    "CLUSTER SAFETY VIOLATION at tick {tick}: node {} live sum drifted from {expected_sum} to {cur_live}",
                    node.id
                ));
            }
        }
        if let Some(spec) = backend.checked_spec() {
            validate_state_domain(&spec.lowered, &node.durable_state).map_err(|e| {
                format!(
                    "CLUSTER SAFETY VIOLATION at tick {tick}: node {} durable domain violation: {e}",
                    node.id
                )
            })?;
            validate_state_domain(&spec.lowered, &node.live_state).map_err(|e| {
                format!(
                    "CLUSTER SAFETY VIOLATION at tick {tick}: node {} live domain violation: {e}",
                    node.id
                )
            })?;
        }
    }

    let mut causal_edges = 0u64;

    // 3. Incremental O(quorum) per newly committed entry verification (full-history audit runs at end!).
    match consistency {
        ConsistencyModel::Linearizable => {
            // 3a. O(1) WAL shrinkage check + incremental O(quorum) CommitCert check on NEW entries only.
            for (idx, node) in honest.iter().enumerate() {
                let hwm = &mut wal_high_water[idx].linear_entries;
                if node.durable_linear_log.len() < hwm.len() {
                    return Err(format!(
                        "CLUSTER WAL MONOTONICITY VIOLATION at tick {tick}: honest node {} durable_linear_log shrank from {} to {} (dropped committed WAL entries)",
                        node.id,
                        hwm.len(),
                        node.durable_linear_log.len()
                    ));
                }
                let start = hwm.len();
                for (offset, entry) in node.durable_linear_log[start..].iter().enumerate() {
                    let entry_idx = start + offset;
                    if entry.seq != entry_idx as u64 {
                        return Err(format!(
                            "CLUSTER SAFETY VIOLATION at tick {tick}: node {} committed log gap at idx={entry_idx}, seq={}",
                            node.id, entry.seq
                        ));
                    }
                    if !verify_commit_cert(&entry.cert, quorum_size) {
                        return Err(format!(
                            "CLUSTER SAFETY VIOLATION at tick {tick}: node {} seq={} lacks valid {quorum_size}-quorum cert",
                            node.id, entry.seq
                        ));
                    }
                    inc_audit.incremental_cert_verifications += 1;
                    hwm.push(CommittedLinearWatermark {
                        seq: entry.seq,
                        tx_id: entry.tx_id,
                        digest: entry.digest,
                    });
                }
            }

            // 3b. Advance canonical deterministic replay (preserving ephemeral state across
            //     non-crash commits!) ONLY for newly committed slots.
            if let Some(longest) = honest.iter().max_by_key(|n| n.durable_linear_log.len()) {
                let target_len = longest.durable_linear_log.len();
                while canonical_linear.digests.len() < target_len {
                    let seq = canonical_linear.digests.len();
                    let entry = &longest.durable_linear_log[seq];
                    let prev_live = &canonical_linear.live_states[seq];
                    let next_live =
                        replay_tx_canonical(prev_live, &entry.cert.tx, backend, tick, exec_ctx)?;
                    let next_durable = backend.reset_ephemeral_words(&next_live);
                    canonical_linear.digests.push(entry.digest);
                    canonical_linear.live_states.push(next_live);
                    canonical_linear.durable_states.push(next_durable);
                }
            }

            // 3c. Incremental prefix agreement against canonical digests + crash-aware live/durable
            //     replay state verification on every honest node!
            let has_ephemeral = backend.has_ephemeral_words();
            for (idx, node) in honest.iter().enumerate() {
                let len = node.durable_linear_log.len();
                let checked = inc_audit.linear_prefix_checked[idx];
                for s in checked..len {
                    let entry = &node.durable_linear_log[s];
                    if entry.digest != canonical_linear.digests[s]
                        || entry.cert.tx.digest() != canonical_linear.digests[s]
                    {
                        return Err(format!(
                            "CLUSTER LINEARIZABILITY VIOLATION at tick {tick}: honest node {} seq {s} digest {} disagrees with canonical digest {}",
                            node.id, entry.digest, canonical_linear.digests[s]
                        ));
                    }
                }
                inc_audit.linear_prefix_checked[idx] = len;

                if has_ephemeral {
                    let shadow = &mut node_shadow_replays[idx];
                    while shadow.cursor < shadow.events.len() {
                        let ev = shadow.events[shadow.cursor].clone();
                        shadow.cursor += 1;
                        match ev {
                            NodeReplayEvent::CommitLinear(seq) => {
                                if let Some(ref cur_live) = shadow.live_state {
                                    let entry = &node.durable_linear_log[seq];
                                    let next_live = replay_tx_canonical(
                                        cur_live,
                                        &entry.cert.tx,
                                        backend,
                                        tick,
                                        exec_ctx,
                                    )?;
                                    shadow.live_state = Some(next_live);
                                } else {
                                    shadow.commits_before_crash = seq + 1;
                                }
                            }
                            NodeReplayEvent::Crash | NodeReplayEvent::SwapReset => {
                                let base_live = match shadow.live_state.take() {
                                    Some(cur) => cur,
                                    None => {
                                        let idx_len = shadow
                                            .commits_before_crash
                                            .min(canonical_linear.live_states.len() - 1);
                                        canonical_linear.live_states[idx_len].clone()
                                    }
                                };
                                shadow.live_state = Some(backend.reset_ephemeral_words(&base_live));
                            }
                        }
                    }

                    let expected_live = match &shadow.live_state {
                        Some(live) => live.as_slice(),
                        None => canonical_linear.live_states[len].as_slice(),
                    };
                    if node.live_state != expected_live {
                        return Err(format!(
                            "CLUSTER REPLAY STATE VIOLATION at tick {tick}: honest node {} (log_len={len}) live_state {:?} != crash-aware canonical replayed live_state {:?}",
                            node.id, node.live_state, expected_live
                        ));
                    }
                }

                let node_proj =
                    backend.project_canonical_state(&node.durable_state, node.active_target)?;
                let canon_target = canonical_replay_target(backend);
                let canon_proj = backend
                    .project_canonical_state(&canonical_linear.durable_states[len], canon_target)?;
                if node_proj != canon_proj {
                    return Err(format!(
                        "CLUSTER REPLAY STATE VIOLATION at tick {tick}: honest node {} (log_len={len}) durable_state {:?} != canonical replayed state {:?}",
                        node.id, node.durable_state, canonical_linear.durable_states[len]
                    ));
                }
            }
        }
        ConsistencyModel::Causal => {
            // 3a. O(1) shrinkage check + incremental O(quorum) CausalCert, DAG, vector-clock,
            //     and cross-node conflict checks on NEWLY committed entries only!
            for (idx, node) in honest.iter().enumerate() {
                let hwm = &mut wal_high_water[idx].causal_entries;
                if node.durable_causal_log.len() < hwm.len() {
                    return Err(format!(
                        "CLUSTER WAL MONOTONICITY VIOLATION at tick {tick}: honest node {} durable_causal_log shrank from {} to {} (dropped committed WAL entries)",
                        node.id,
                        hwm.len(),
                        node.durable_causal_log.len()
                    ));
                }
                if node.durable_causal_applied_ids.len() != node.durable_causal_log.len() {
                    return Err(format!(
                        "CLUSTER CAUSAL VIOLATION at tick {tick}: node {} applied_ids len ({}) != durable_causal_log len ({})",
                        node.id,
                        node.durable_causal_applied_ids.len(),
                        node.durable_causal_log.len()
                    ));
                }

                let inc = &mut inc_audit.causal_nodes[idx];
                let start = hwm.len();
                for (offset, op) in node.durable_causal_log[start..].iter().enumerate() {
                    let pos = start + offset;
                    let Some(cert) = node.durable_causal_certs.get(&op.op_id) else {
                        return Err(format!(
                            "CLUSTER CAUSAL CERT VIOLATION at tick {tick}: node {} op {} missing stored CausalCert",
                            node.id, op.op_id
                        ));
                    };
                    if cert.op != *op || !verify_causal_cert(cert, quorum_size, total_nodes) {
                        return Err(format!(
                            "CLUSTER CAUSAL CERT VIOLATION at tick {tick}: node {} op {} lacks valid {quorum_size}-quorum CausalCert",
                            node.id, op.op_id
                        ));
                    }
                    inc_audit.incremental_cert_verifications += 1;

                    for &dep in &op.deps {
                        match inc.pos_by_id.get(&dep) {
                            Some(&dep_pos) if dep_pos < pos => {
                                inc.causal_edges += 1;
                            }
                            other => {
                                return Err(format!(
                                    "CLUSTER CAUSAL VIOLATION at tick {tick}: node {} applied op {} at pos {pos} before causal dependency {dep} (dep_pos={other:?})",
                                    node.id, op.op_id
                                ));
                            }
                        }
                    }
                    if inc.pos_by_id.insert(op.op_id, pos).is_some() {
                        return Err(format!(
                            "CLUSTER CAUSAL VIOLATION at tick {tick}: node {} applied duplicate op_id {}",
                            node.id, op.op_id
                        ));
                    }

                    if op.origin >= total_nodes || op.sender_vc.len() != total_nodes {
                        return Err(format!(
                            "CLUSTER CAUSAL VIOLATION at tick {tick}: node {} op {} has invalid origin/sender_vc",
                            node.id, op.op_id
                        ));
                    }
                    let expected_origin_seq = inc.replayed_vc[op.origin] + 1;
                    if op.origin_seq != expected_origin_seq {
                        return Err(format!(
                            "CLUSTER CAUSAL VIOLATION at tick {tick}: node {} op {} non-monotonic origin_seq {} for origin {} (expected {expected_origin_seq})",
                            node.id, op.op_id, op.origin_seq, op.origin
                        ));
                    }
                    if op.sender_vc[op.origin] != op.origin_seq {
                        return Err(format!(
                            "CLUSTER CAUSAL VIOLATION at tick {tick}: node {} op {} sender_vc[origin]={} != origin_seq={}",
                            node.id, op.op_id, op.sender_vc[op.origin], op.origin_seq
                        ));
                    }
                    for (peer, &sv) in op.sender_vc.iter().enumerate() {
                        if peer != op.origin && sv > inc.replayed_vc[peer] {
                            return Err(format!(
                                "CLUSTER CAUSAL VIOLATION at tick {tick}: node {} applied op {} with sender_vc[{peer}]={sv} > local_vc[{peer}]={}",
                                node.id, op.op_id, inc.replayed_vc[peer]
                            ));
                        }
                    }
                    inc.replayed_vc[op.origin] = op.origin_seq;

                    let slot = (op.origin, op.origin_seq);
                    if let Some(&prev_dig) = inc_audit.causal_slot_digests.get(&slot) {
                        if prev_dig != op.digest {
                            return Err(format!(
                                "CLUSTER CAUSAL CONFLICT at tick {tick}: honest node {} applied conflicting digest ({} vs {prev_dig}) for (origin={}, seq={})",
                                node.id, op.digest, slot.0, slot.1
                            ));
                        }
                    } else {
                        inc_audit.causal_slot_digests.insert(slot, op.digest);
                    }

                    hwm.push(CommittedCausalWatermark {
                        op_id: op.op_id,
                        origin: op.origin,
                        origin_seq: op.origin_seq,
                        digest: op.digest,
                    });
                }

                if inc.replayed_vc != node.durable_vector_clock {
                    return Err(format!(
                        "CLUSTER CAUSAL VIOLATION at tick {tick}: node {} durable_vector_clock {:?} != replayed vc {:?}",
                        node.id, node.durable_vector_clock, inc.replayed_vc
                    ));
                }
                causal_edges += inc.causal_edges;
            }
        }
    }

    Ok(causal_edges)
}

/// Complete end-of-simulation full-history audit verifying EVERY committed WAL entry, EVERY
/// quorum certificate, EVERY blame proof, full pairwise agreement, and Causal state convergence.
#[allow(clippy::too_many_arguments)]
fn verify_cluster_final_audit(
    final_tick: u64,
    honest: &[ClusterNode],
    consistency: ConsistencyModel,
    total_nodes: usize,
    quorum_size: usize,
    honest_nodes: usize,
    backend: &ClusterNodeBackend,
    initial_sum: Option<u64>,
    blame_proofs: &[EquivocationBlameProof],
    wal_high_water: &[NodeWalHighWaterMark],
    canonical_linear: &CanonicalLinearReplay,
) -> Result<u64, String> {
    for bp in blame_proofs {
        if !verify_blame_proof(bp) || bp.culprit < honest_nodes {
            return Err(format!(
                "CLUSTER FINAL AUDIT VIOLATION at tick {final_tick}: invalid or false blame proof for node {}",
                bp.culprit
            ));
        }
    }

    for node in honest {
        let projected_durable = backend.reset_ephemeral_words(&node.durable_state);
        if node.durable_state != projected_durable {
            return Err(format!(
                "CLUSTER FINAL AUDIT VIOLATION at tick {final_tick}: node {} durable_state contains non-reset ephemeral words",
                node.id
            ));
        }
        if let Some(expected_sum) = initial_sum {
            let cur = conserved_sum(backend, &node.durable_state).unwrap_or(0);
            if cur != expected_sum {
                return Err(format!(
                    "CLUSTER FINAL AUDIT VIOLATION at tick {final_tick}: node {} durable sum {cur} != {expected_sum}",
                    node.id
                ));
            }
        }
        if let Some(spec) = backend.checked_spec() {
            validate_state_domain(&spec.lowered, &node.durable_state).map_err(|e| {
                format!(
                    "CLUSTER FINAL AUDIT VIOLATION at tick {final_tick}: node {} domain violation: {e}",
                    node.id
                )
            })?;
        }
    }

    let mut causal_edges = 0u64;

    match consistency {
        ConsistencyModel::Linearizable => {
            for (idx, node) in honest.iter().enumerate() {
                let hwm = &wal_high_water[idx].linear_entries;
                if node.durable_linear_log.len() < hwm.len() {
                    return Err(format!(
                        "CLUSTER WAL MONOTONICITY VIOLATION at final audit tick {final_tick}: honest node {} log shrank from {} to {}",
                        node.id,
                        hwm.len(),
                        node.durable_linear_log.len()
                    ));
                }
                for (i, prev) in hwm.iter().enumerate() {
                    let cur = &node.durable_linear_log[i];
                    if cur.seq != prev.seq || cur.tx_id != prev.tx_id || cur.digest != prev.digest {
                        return Err(format!(
                            "CLUSTER WAL MONOTONICITY VIOLATION at final audit tick {final_tick}: honest node {} mutated committed linear entry at index {i}: prev=({}, {}, {}) vs cur=({}, {}, {})",
                            node.id,
                            prev.seq,
                            prev.tx_id,
                            prev.digest,
                            cur.seq,
                            cur.tx_id,
                            cur.digest
                        ));
                    }
                }
                for (entry_idx, entry) in node.durable_linear_log.iter().enumerate() {
                    if entry.seq != entry_idx as u64 {
                        return Err(format!(
                            "CLUSTER SAFETY VIOLATION at final audit tick {final_tick}: node {} log gap at idx={entry_idx}, seq={}",
                            node.id, entry.seq
                        ));
                    }
                    if !verify_commit_cert(&entry.cert, quorum_size) {
                        return Err(format!(
                            "CLUSTER SAFETY VIOLATION at final audit tick {final_tick}: node {} seq={} lacks valid {quorum_size}-quorum cert",
                            node.id, entry.seq
                        ));
                    }
                    if entry.digest != canonical_linear.digests[entry_idx] {
                        return Err(format!(
                            "CLUSTER LINEARIZABILITY VIOLATION at final audit tick {final_tick}: node {} seq {entry_idx} digest disagrees with canonical log",
                            node.id
                        ));
                    }
                }
                let len = node.durable_linear_log.len();
                let node_proj =
                    backend.project_canonical_state(&node.durable_state, node.active_target)?;
                let canon_target = canonical_replay_target(backend);
                let canon_proj = backend
                    .project_canonical_state(&canonical_linear.durable_states[len], canon_target)?;
                if node_proj != canon_proj {
                    return Err(format!(
                        "CLUSTER REPLAY STATE VIOLATION at final audit tick {final_tick}: honest node {} durable_state {:?} != canonical {:?}",
                        node.id, node.durable_state, canonical_linear.durable_states[len]
                    ));
                }
            }

            for i in 0..honest.len() {
                for j in (i + 1)..honest.len() {
                    let common = honest[i]
                        .durable_linear_log
                        .len()
                        .min(honest[j].durable_linear_log.len());
                    for s in 0..common {
                        let a = &honest[i].durable_linear_log[s];
                        let b = &honest[j].durable_linear_log[s];
                        if a.tx_id != b.tx_id || a.digest != b.digest {
                            return Err(format!(
                                "CLUSTER LINEARIZABILITY VIOLATION at final audit tick {final_tick}: honest nodes {} and {} diverged at seq {s}",
                                honest[i].id, honest[j].id
                            ));
                        }
                    }
                }
            }
        }
        ConsistencyModel::Causal => {
            for (idx, node) in honest.iter().enumerate() {
                let hwm = &wal_high_water[idx].causal_entries;
                if node.durable_causal_log.len() < hwm.len() {
                    return Err(format!(
                        "CLUSTER WAL MONOTONICITY VIOLATION at final audit tick {final_tick}: honest node {} causal log shrank from {} to {}",
                        node.id,
                        hwm.len(),
                        node.durable_causal_log.len()
                    ));
                }
                for (i, prev) in hwm.iter().enumerate() {
                    let cur = &node.durable_causal_log[i];
                    if cur.op_id != prev.op_id
                        || cur.origin != prev.origin
                        || cur.origin_seq != prev.origin_seq
                        || cur.digest != prev.digest
                    {
                        return Err(format!(
                            "CLUSTER WAL MONOTONICITY VIOLATION at final audit tick {final_tick}: honest node {} mutated committed causal entry at index {i}: prev=({}, {}, {}, {}) vs cur=({}, {}, {}, {})",
                            node.id,
                            prev.op_id,
                            prev.origin,
                            prev.origin_seq,
                            prev.digest,
                            cur.op_id,
                            cur.origin,
                            cur.origin_seq,
                            cur.digest
                        ));
                    }
                }

                let mut pos_by_id: BTreeMap<u64, usize> = BTreeMap::new();
                let mut replayed_vc = vec![0u64; total_nodes];
                for (pos, op) in node.durable_causal_log.iter().enumerate() {
                    let Some(cert) = node.durable_causal_certs.get(&op.op_id) else {
                        return Err(format!(
                            "CLUSTER CAUSAL CERT VIOLATION at final audit tick {final_tick}: node {} op {} missing stored CausalCert",
                            node.id, op.op_id
                        ));
                    };
                    if cert.op != *op || !verify_causal_cert(cert, quorum_size, total_nodes) {
                        return Err(format!(
                            "CLUSTER CAUSAL CERT VIOLATION at final audit tick {final_tick}: node {} op {} lacks valid {quorum_size}-quorum CausalCert",
                            node.id, op.op_id
                        ));
                    }
                    for &dep in &op.deps {
                        match pos_by_id.get(&dep) {
                            Some(&dep_pos) if dep_pos < pos => {
                                causal_edges += 1;
                            }
                            other => {
                                return Err(format!(
                                    "CLUSTER CAUSAL VIOLATION at final audit tick {final_tick}: node {} op {} dep {dep} out of order (dep_pos={other:?})",
                                    node.id, op.op_id
                                ));
                            }
                        }
                    }
                    pos_by_id.insert(op.op_id, pos);
                    let expected_seq = replayed_vc[op.origin] + 1;
                    if op.origin_seq != expected_seq {
                        return Err(format!(
                            "CLUSTER CAUSAL VIOLATION at final audit tick {final_tick}: node {} op {} non-monotonic origin_seq {} (expected {expected_seq})",
                            node.id, op.op_id, op.origin_seq
                        ));
                    }
                    replayed_vc[op.origin] = op.origin_seq;
                }
                if replayed_vc != node.durable_vector_clock {
                    return Err(format!(
                        "CLUSTER CAUSAL VIOLATION at final audit tick {final_tick}: node {} durable_vector_clock mismatch",
                        node.id
                    ));
                }
            }

            // Cross-node causal conflict freedom.
            for i in 0..honest.len() {
                for j in (i + 1)..honest.len() {
                    for (slot, &dig_a) in &honest[i].durable_causal_origin_digests {
                        if let Some(&dig_b) = honest[j].durable_causal_origin_digests.get(slot)
                            && dig_a != dig_b
                        {
                            return Err(format!(
                                "CLUSTER CAUSAL CONFLICT at final audit tick {final_tick}: honest nodes {} and {} conflicted on (origin={}, seq={})",
                                honest[i].id, honest[j].id, slot.0, slot.1
                            ));
                        }
                    }
                }
            }

            // GENUINE CAUSAL STATE CONVERGENCE VERIFICATION: after network heal + quiescence,
            // ALL non-faulty nodes MUST converge to identical committed op sets, identical vector
            // clocks, AND bit-for-bit identical durable state!
            if let Some(first) = honest.first() {
                for peer in &honest[1..] {
                    if peer.durable_causal_applied_ids != first.durable_causal_applied_ids {
                        return Err(format!(
                            "CLUSTER CAUSAL CONVERGENCE VIOLATION after quiescence at tick {final_tick}: honest node {} applied {} op(s) vs node {} applied {} op(s)",
                            peer.id,
                            peer.durable_causal_applied_ids.len(),
                            first.id,
                            first.durable_causal_applied_ids.len()
                        ));
                    }
                    if peer.durable_vector_clock != first.durable_vector_clock {
                        return Err(format!(
                            "CLUSTER CAUSAL CONVERGENCE VIOLATION after quiescence at tick {final_tick}: honest node {} vector_clock {:?} != node {} vector_clock {:?}",
                            peer.id,
                            peer.durable_vector_clock,
                            first.id,
                            first.durable_vector_clock
                        ));
                    }
                    let peer_proj =
                        backend.project_canonical_state(&peer.durable_state, peer.active_target)?;
                    let first_proj = backend
                        .project_canonical_state(&first.durable_state, first.active_target)?;
                    if peer_proj != first_proj {
                        return Err(format!(
                            "CLUSTER CAUSAL CONVERGENCE VIOLATION after quiescence at tick {final_tick}: honest node {} durable_state {:?} != node {} durable_state {:?}",
                            peer.id, peer.durable_state, first.id, first.durable_state
                        ));
                    }
                }
            }
        }
    }

    Ok(causal_edges)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn enc_addi(rd: u32, rs1: u32, imm: i32) -> u32 {
        (((imm as u32) & 0x0fff) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x13
    }
    fn enc_ld(rd: u32, rs1: u32, imm: i32) -> u32 {
        (((imm as u32) & 0x0fff) << 20)
            | ((rs1 & 0x1f) << 15)
            | (0x3 << 12)
            | ((rd & 0x1f) << 7)
            | 0x03
    }
    fn enc_sd(rs1: u32, rs2: u32, imm: i32) -> u32 {
        let u = (imm as u32) & 0x0fff;
        let hi = (u >> 5) & 0x7f;
        let lo = u & 0x1f;
        (hi << 25) | ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | (0x3 << 12) | (lo << 7) | 0x23
    }
    fn enc_sll(rd: u32, rs1: u32, rs2: u32) -> u32 {
        ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | (0x1 << 12) | ((rd & 0x1f) << 7) | 0x33
    }
    fn enc_or(rd: u32, rs1: u32, rs2: u32) -> u32 {
        ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | (0x6 << 12) | ((rd & 0x1f) << 7) | 0x33
    }
    fn enc_and(rd: u32, rs1: u32, rs2: u32) -> u32 {
        ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | (0x7 << 12) | ((rd & 0x1f) << 7) | 0x33
    }
    fn enc_b(funct3: u32, rs1: u32, rs2: u32, off: i32) -> u32 {
        let u = off as u32;
        let b12 = (u >> 12) & 1;
        let b11 = (u >> 11) & 1;
        let b10_5 = (u >> 5) & 0x3f;
        let b4_1 = (u >> 1) & 0xf;
        (b12 << 31)
            | (b10_5 << 25)
            | ((rs2 & 0x1f) << 20)
            | ((rs1 & 0x1f) << 15)
            | ((funct3 & 0x7) << 12)
            | (b4_1 << 8)
            | (b11 << 7)
            | 0x63
    }

    /// 3-word RV64IM Bitset64 seat claim machine (`[mask, count, cap=64]`):
    /// cmd == 0, a0 = seat (< 64), claims seat if free, replies ok(seat).
    fn rv64_bitset_seats_words() -> Vec<u32> {
        let ret = 0x0000_8067u32;
        // Copy pre_state[0..3] -> out[0..3]
        let mut w = vec![
            enc_ld(5, 10, 0), // t0 = mask
            enc_sd(16, 5, 0),
            enc_ld(6, 10, 8), // t1 = count
            enc_sd(16, 6, 8),
            enc_ld(7, 10, 16), // t2 = cap
            enc_sd(16, 7, 16),
        ];
        let b_cmd = w.len();
        w.push(0); // bne a2, zero, reject
        w.push(enc_addi(28, 0, 64)); // t3 = 64
        let b_oob = w.len();
        w.push(0); // bgeu a3, t3, reject
        w.push(enc_addi(29, 0, 1)); // t4 = 1
        w.push(enc_sll(29, 29, 13)); // t4 = 1 << seat
        w.push(enc_and(30, 5, 29)); // t5 = mask & bit
        let b_taken = w.len();
        w.push(0); // bne t5, zero, reject
        w.push(enc_or(5, 5, 29));
        w.push(enc_addi(6, 6, 1));
        w.push(enc_sd(16, 5, 0));
        w.push(enc_sd(16, 6, 8));
        w.push(enc_addi(10, 0, 0)); // status = 0
        w.push(enc_addi(11, 13, 0)); // reply = seat
        w.push(enc_addi(12, 0, 0)); // effects = 0
        w.push(ret);
        let reject_idx = w.len();
        w.push(enc_addi(10, 0, 1));
        w.push(enc_addi(11, 0, 0));
        w.push(enc_addi(12, 0, 0));
        w.push(ret);

        let off = |from: usize| ((reject_idx as i32) - (from as i32)) * 4;
        w[b_cmd] = enc_b(0x1, 12, 0, off(b_cmd));
        w[b_oob] = enc_b(0x7, 13, 28, off(b_oob));
        w[b_taken] = enc_b(0x1, 30, 0, off(b_taken));
        w
    }

    #[test]
    fn causal_rematerialize_mixed_cross_repr_attributes_rv64_and_converts_to_sorted_set() {
        let bid = wrela_admit::sha256::BehaviorId::new(wrela_admit::sha256::sha256(
            b"unit_causal_cross_repr_bid",
        ));
        let rv64_words = rv64_bitset_seats_words();
        let init_state = vec![0u64, 0u64, 64u64];
        let backend = ClusterNodeBackend::MixedVerifiedBackends {
            label: "unit_seats_cross_repr".into(),
            behavior_id: bid,
            rv64: Rv64TargetCandidate {
                receipt_id: wrela_admit::sha256::Digest::from_bytes([1u8; 32]),
                target_id: TargetId::new(wrela_admit::sha256::Digest::from_bytes([2u8; 32])),
                repr_codec: BuiltinReprCodec::Bitset64,
                profile: Rv64ElfProfile::Standard64k,
                words: rv64_words,
                allow_zkr: false,
                state_words: 3,
            },
            wasm: WasmTargetCandidate {
                receipt_id: wrela_admit::sha256::Digest::from_bytes([3u8; 32]),
                target_id: TargetId::new(wrela_admit::sha256::Digest::from_bytes([4u8; 32])),
                repr_codec: BuiltinReprCodec::SortedSet64,
                wasm_bytes: Vec::new(),
                cas_root: PathBuf::from("."),
                kernel_id: CoreKernelId::new(wrela_admit::sha256::Digest::from_bytes([5u8; 32])),
                repo_root: None,
                wasm_policy: WasmLaunchConfig::default(),
                state_words: 65,
                canonical_handler_abi: false,
            },
            swap_interval_commits: 2,
            inject_interrupted_swap_rate: 100,
            init_state: init_state.clone(),
            max_effects: 0,
            durable_mask: vec![true, true, true],
            checked: None,
            tx_profile: Some(ClusterTxProfile {
                handlers: vec![(0, vec!["seat".into()])],
                valid_effect_tags: BTreeSet::new(),
                effect_names: Vec::new(),
            }),
            conserved_slice: None,
        };

        // Node 1 starts on Wasm (`SortedSet64`, 65 words) while RV64 uses `Bitset64` (3 words).
        let mut node = ClusterNode::new(1, false, 4, init_state.clone(), &backend, 0);
        assert_eq!(node.active_target, ActiveClusterTarget::Wasm);
        assert_eq!(node.durable_state.len(), 65);
        assert_eq!(node.live_state.len(), 65);

        // Stage two concurrent causal ops (origin 2 seat=11, origin 0 seat=3).
        let op_a = CausalOp {
            op_id: 1,
            origin: 2,
            origin_seq: 1,
            tx: ClusterTx {
                tx_id: 1,
                cmd: 0,
                args: [11, 0, 0],
            },
            deps: Vec::new(),
            sender_vc: vec![0, 0, 1, 0],
            digest: 101,
        };
        let op_b = CausalOp {
            op_id: 2,
            origin: 0,
            origin_seq: 1,
            tx: ClusterTx {
                tx_id: 2,
                cmd: 0,
                args: [3, 0, 0],
            },
            deps: Vec::new(),
            sender_vc: vec![1, 0, 0, 0],
            digest: 102,
        };
        node.durable_causal_log.push(op_a);
        node.durable_causal_log.push(op_b);

        // Causal rematerialization runs `replay_tx_canonical` on RV64 (since repr codecs differ):
        // - MUST attribute both executions to `rv64_executions` (NOT `wasm_executions`!),
        // - MUST convert the resulting Bitset64 state into Wasm's 65-word SortedSet64 `[2, 3, 11, 0...]`.
        let mut exec_ctx = ClusterExecContext {
            wasm_runner: None,
            swap_rng: SplitMix64::new(42),
        };
        rematerialize_causal_durable_state(&mut node, &backend, &init_state, 10, &mut exec_ctx)
            .expect("cross-repr causal rematerialization must succeed");

        assert_eq!(node.binary_executions, 2);
        assert_eq!(
            node.rv64_executions, 2,
            "executions must be attributed to RV64 (the target replay_tx_canonical actually ran)"
        );
        assert_eq!(
            node.wasm_executions, 0,
            "Wasm counter must not be incremented when replay ran on RV64"
        );
        assert_eq!(node.durable_state.len(), 65);
        assert_eq!(node.live_state, node.durable_state);
        assert_eq!(node.durable_state[0], 2);
        assert_eq!(node.durable_state[1], 3);
        assert_eq!(node.durable_state[2], 11);
        assert!(node.durable_state[3..].iter().all(|&w| w == 0));

        let proj = backend
            .project_canonical_state(&node.durable_state, ActiveClusterTarget::Wasm)
            .unwrap();
        assert_eq!(
            proj,
            vec![CanonicalStateField {
                name: "taken".into(),
                value: wrela_serve_core::checkpoint::CanonicalValue::SetU64(vec![3, 11]),
            }]
        );
    }

    #[test]
    fn verified_rv64_candidate_preserves_repr_tx_profile_and_seat_domain() {
        let backend = ClusterNodeBackend::VerifiedRv64Candidate {
            label: "seats".into(),
            rv64: Rv64TargetCandidate {
                receipt_id: wrela_admit::sha256::Digest::from_bytes([7u8; 32]),
                target_id: TargetId::new(wrela_admit::sha256::Digest::from_bytes([8u8; 32])),
                repr_codec: BuiltinReprCodec::Bitset64,
                profile: Rv64ElfProfile::Standard64k,
                words: vec![0x0000_8067],
                allow_zkr: false,
                state_words: 1,
            },
            init_state: vec![0],
            max_effects: 0,
            durable_mask: vec![true],
            checked: None,
            tx_profile: Some(ClusterTxProfile {
                handlers: vec![(0, Vec::new()), (1, vec!["seat".into()])],
                valid_effect_tags: BTreeSet::new(),
                effect_names: Vec::new(),
            }),
            conserved_slice: None,
        };

        assert_eq!(
            backend.repr_codec_for_target(ActiveClusterTarget::Rv64),
            BuiltinReprCodec::Bitset64
        );
        assert!(backend.tx_profile().is_some());
        let proj = backend
            .project_canonical_state(&[0b1010], ActiveClusterTarget::Rv64)
            .unwrap();
        assert_eq!(
            proj,
            vec![CanonicalStateField {
                name: "taken".into(),
                value: wrela_serve_core::checkpoint::CanonicalValue::SetU64(vec![1, 3]),
            }]
        );

        let mut rng = SplitMix64::new(2026);
        let mut sim_clock = 0u64;
        let mut timer_skews = 0u64;
        let mut saw_reserve = false;
        let mut saw_release = false;
        for tx_id in 1..=500 {
            let tx = generate_backend_cluster_tx(
                tx_id,
                2,
                &backend,
                &[],
                &mut sim_clock,
                &mut timer_skews,
                &mut rng,
            );
            if tx.cmd == 0 {
                saw_reserve = true;
            } else if tx.cmd == 1 {
                saw_release = true;
                assert!(
                    tx.args[0] < 64,
                    "generated seat {} must respect canonical dom (seat < 64)",
                    tx.args[0]
                );
            } else {
                panic!("unexpected cmd {} for seats tx_profile", tx.cmd);
            }
        }
        assert!(
            saw_reserve && saw_release,
            "seats tx_profile must generate both reserve and release"
        );
    }
}
