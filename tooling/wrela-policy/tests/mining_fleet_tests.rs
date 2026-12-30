//! Live multi-worker, fault-injection, partition, and anti-DoS integration tests for
//! `AU-M4` ("Partition mining across a private fleet" — Design Contract G).
//!
//! Exercises:
//! 1. Deterministic pinned positive & negative vectors (`docs/unification/vectors/fleet_lease_vectors.json`).
//! 2. Three **isolated OS worker subprocesses** (distinct PIDs, independent `WorkerLocalStore`
//!    directories strictly outside `.cas/`) over real loopback TCP (`127.0.0.1` ephemeral ports)
//!    and **two independently administered test installations** (`inst-alpha`, `inst-beta`) with
//!    separate local `.cas/` stores, distinct host credentials, local policies/budgets, pinned
//!    active serving selections, and zero cross-installation profile leakage.
//! 3. **Kill coordinator OS subprocess (`SIGKILL`) mid-run** -> workers enforce local spend limits
//!    and lease expiry (persisted across worker restart), both installations keep serving locally
//!    uninterrupted, restarted coordinator preserves reservations & conservatively charges unsettled
//!    leases (ZERO credit refilled!), and fences stale pre-crash returns.
//! 4. **Partition a worker** via a real loopback TCP partition proxy -> unsettled lease conservatively
//!    charged 100%, retry reserves fresh credit under strictly higher `fencing_epoch`, healed
//!    worker's late stale return is fenced & rejected fail-closed.
//! 5. **Expire a lease** at exact half-open boundary `[issued_at, expires_at)` -> late return
//!    rejected fail-closed with 100% conservative charge.
//! 6. **Duplicate results** across workers / attributions -> deduplicated by `ProposalContentDigest`,
//!    zero duplicate local admissions/activations, `.cas/heads/` unchanged.
//! 7. **Active anti-DoS flood** (oversized wire length attack BEFORE body allocation, deep raw JSON
//!    bomb, expansion bomb, dishonest AST depth/fan-out preview, elaboration/CPU/mem/wall/retry
//!    overruns, header identity spoofing, coordinator authority escalation ops, rapid duplicate spam
//!    flood, quarantine `.cas/` overlap & symlink escapes) -> every rejected attempt charged against
//!    the offender while an unrelated honest worker makes full fair progress concurrently!
//! 8. Independent installation fail-closed validation (scope, generation, target, kernel ID, local
//!    budget, profile privacy/canaries, forged 5/6 unsandboxed receipt, shared-credential rejection,
//!    and corrupt coordinator state refusal).
//!
//! All timing measurements are strictly labeled `loopback_local_only_not_wan_performance` (never
//! claiming cross-host WAN performance).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Barrier};
use std::thread;
use std::time::{Duration, Instant};

use wrela_admit::cas::{
    AdmissionReceipt, CasStore, ChecksummedHead, CompositionStyle, CostBound, HeadSlot,
    InstallRecord, ReceiptBody, ReceiptKind, ReceiptTelemetry, TargetDescriptor, atomic_write,
    classify_rv64_niche,
};
use wrela_admit::elf::decode_program_bytes;
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId, core_kernel_identity_digest};
use wrela_admit::sha256::{Digest, sha256};
use wrela_policy::fleet::{
    AntiDosConfig, AntiDosGate, CreditReservation, FLEET_WIRE_MAGIC, FleetCoordinatorConfig,
    FleetGlobalAllowance, FleetLoopbackTimingReport, FleetProposalSubmission,
    FleetRejectionBoundary, FleetTcpServer, IndependentInstallation, InstallationActivePin,
    InstallationPolicy, IsolatedWorkerNode, LOOPBACK_TIMING_SCOPE_LABEL, LeaseIssueRequest,
    LeaseScope, MAX_LEASE_RANGE_SPAN, MAX_PER_WORKER_TCP_CONNECTIONS, PreWorkProposalEnvelope,
    PrivateFleetCoordinator, ProfileExportMode, ProfileExportPolicy, ProfilePrivacyGuard,
    ProposalComplexityMetrics, QuarantineConfig, QuarantineStore, SearchRangeLease,
    WorkerLocalSpendConfig, WorkerNodeConfig, WorkerTcpClient, check_rpc_ok,
    derive_worker_credential_digest, precheck_raw_json_bounds,
};
use wrela_policy::scratch::TempDirGuard;
use wrela_policy::search::{
    AdmissionGateway, AdmissionOutcome, AdmittedCandidateRef, EvidenceRoute, OfflineProposal,
    OfflineProposalBundle, PinnedContractSnapshot, ProposalAttribution, PureAdmissionRequest,
    RejectionBoundary,
};

const ROLE_ENV: &str = "WRELA_AU_M4_SUBPROCESS_ROLE";
const CFG_ENV: &str = "WRELA_AU_M4_SUBPROCESS_CFG";
const TEST_BASE_UNIX: u64 = 1_700_000_000;
const CANARY_ALPHA: &str = "SECRET_PROD_CANARY_ALPHA_9f8e7d";

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("tooling/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn six_kernels() -> Vec<String> {
    vec![
        "Lean default".into(),
        "Lean paranoid".into(),
        "lean4lean".into(),
        "nanoda".into(),
        "con-leche".into(),
        "con-ron".into(),
    ]
}

fn put_cas_obj(store: &CasStore, bytes: &[u8]) -> Digest {
    let d = sha256(bytes);
    atomic_write(&store.object_path(d), bytes).expect("write cas object");
    d
}

fn put_cas_receipt(store: &CasStore, r: &AdmissionReceipt) -> Digest {
    put_cas_obj(store, &r.body.canonical_json_bytes());
    atomic_write(
        &store.receipt_path(r.receipt_id),
        r.to_json().to_pretty_string().as_bytes(),
    )
    .expect("write cas receipt");
    r.receipt_id
}

fn write_cas_head(
    store: &CasStore,
    slot: &HeadSlot,
    target_digest: Digest,
    prev: Option<Digest>,
    kid: CoreKernelId,
) -> Digest {
    let rec = InstallRecord {
        schema_version: 1,
        kind: slot.kind(),
        slot: slot.canonical_slot_key(),
        target_digest,
        prev_record_digest: prev,
        core_kernel_id: kid,
        target_cone_id: TargetConeId::empty(),
        reason: "au-m4 baseline pinned active serving install".into(),
    };
    let rd = put_cas_obj(store, rec.to_json().to_canonical_string().as_bytes());
    let head = ChecksummedHead::new(&slot.canonical_slot_key(), rd);
    atomic_write(
        &store.head_path(slot),
        head.to_json().to_pretty_string().as_bytes(),
    )
    .expect("write cas head");
    rd
}

fn snapshot_dir_tree(root: &Path) -> BTreeMap<String, Digest> {
    fn walk(base: &Path, cur: &Path, out: &mut BTreeMap<String, Digest>) {
        if !cur.exists() {
            return;
        }
        let mut entries: Vec<PathBuf> = fs::read_dir(cur)
            .expect("read_dir")
            .map(|e| e.expect("entry").path())
            .collect();
        entries.sort();
        for path in entries {
            if path.is_dir() {
                walk(base, &path, out);
            } else if path.is_file() {
                let rel = path
                    .strip_prefix(base)
                    .expect("strip")
                    .to_string_lossy()
                    .into_owned();
                let bytes = fs::read(&path).expect("read file");
                out.insert(rel, sha256(&bytes));
            }
        }
    }
    let mut out = BTreeMap::new();
    walk(root, root, &mut out);
    out
}

fn directory_contains_substring(root: &Path, needle: &str) -> bool {
    if !root.exists() {
        return false;
    }
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let Ok(rd) = fs::read_dir(&dir) else {
            continue;
        };
        for entry in rd.flatten() {
            let p = entry.path();
            if p.is_dir() {
                stack.push(p);
            } else if p.is_file()
                && let Ok(bytes) = fs::read(&p)
                && bytes.windows(needle.len()).any(|w| w == needle.as_bytes())
            {
                return true;
            }
        }
    }
    false
}

/// Real CAS-backed non-activating local admission gateway for independent installations.
struct LocalCasAdmissionGateway {
    cas: CasStore,
    core_kernel_id: CoreKernelId,
    admit_calls: AtomicUsize,
    forge_five_of_six_unsandboxed: bool,
}

impl LocalCasAdmissionGateway {
    fn new(cas: CasStore, core_kernel_id: CoreKernelId) -> Self {
        Self {
            cas,
            core_kernel_id,
            admit_calls: AtomicUsize::new(0),
            forge_five_of_six_unsandboxed: false,
        }
    }

    fn forged_unsandboxed(cas: CasStore, core_kernel_id: CoreKernelId) -> Self {
        Self {
            cas,
            core_kernel_id,
            admit_calls: AtomicUsize::new(0),
            forge_five_of_six_unsandboxed: true,
        }
    }

    fn call_count(&self) -> usize {
        self.admit_calls.load(Ordering::SeqCst)
    }
}

impl AdmissionGateway for LocalCasAdmissionGateway {
    fn admit(
        &self,
        request: &PureAdmissionRequest,
    ) -> Result<AdmissionOutcome, wrela_policy::search::SearchError> {
        assert!(
            request.proposal().attribution.is_none(),
            "PureAdmissionRequest must never carry attribution"
        );
        self.admit_calls.fetch_add(1, Ordering::SeqCst);
        let prop = request.proposal();
        let target_desc = TargetDescriptor::for_registered_target(&prop.target_name)
            .map_err(wrela_policy::search::SearchError::AdmissionGatewayFailed)?;
        let words = if !target_desc.is_wasm() {
            match decode_program_bytes(request.candidate_bytes()) {
                Ok(w) => w,
                Err(e) => {
                    return Ok(AdmissionOutcome::Rejected {
                        boundary: RejectionBoundary::Admission,
                        diagnostic: format!("invalid RV64IM candidate bytes: {e}"),
                    });
                }
            }
        } else {
            Vec::new()
        };

        let art_digest = put_cas_obj(&self.cas, request.candidate_bytes());
        let proof_digest = put_cas_obj(&self.cas, request.proof_bytes());
        let (sandboxed, kernels_ok, kernels) = if self.forge_five_of_six_unsandboxed {
            (false, 5, six_kernels()[..5].to_vec())
        } else {
            (true, 6, six_kernels())
        };
        let body = ReceiptBody::executable_rv64(
            ReceiptKind::AppAdmission,
            Some(prop.behavior_id),
            prop.deploy_id,
            target_desc,
            art_digest,
            request.candidate_bytes().len() as u64,
            0,
            self.core_kernel_id,
            TargetConeId::empty(),
            Vec::new(),
            "root".into(),
            sandboxed,
            None,
            None,
            None,
            Some(proof_digest),
            Vec::new(),
            prop.claimed_cost_bound,
            1,
            1,
            CompositionStyle::Standalone,
            classify_rv64_niche(&words, false, CompositionStyle::Standalone),
            kernels_ok,
            6,
            kernels,
            None,
            None,
            None,
        );
        let receipt = AdmissionReceipt::new(body, ReceiptTelemetry::now(10));
        let receipt_id = put_cas_receipt(&self.cas, &receipt);

        if self.forge_five_of_six_unsandboxed {
            // Simulate a compromised/buggy gateway attempting to pass an unverified receipt.
            // AdmittedCandidateRef itself rejects 5/6 unsandboxed receipts fail-closed!
            let res = AdmittedCandidateRef::from_verified_cas_receipt(
                &self.cas,
                receipt_id,
                Some(self.core_kernel_id),
            )?;
            return Ok(AdmissionOutcome::Admitted(Box::new(res)));
        }

        let verified = AdmittedCandidateRef::from_verified_cas_receipt(
            &self.cas,
            receipt_id,
            Some(self.core_kernel_id),
        )?;
        Ok(AdmissionOutcome::Admitted(Box::new(verified)))
    }
}

struct G4FixtureSet {
    core_kernel_id: CoreKernelId,
    min_snap: PinnedContractSnapshot,
    min_cand: Vec<u8>,
    min_proof: Vec<u8>,
    min_cost: CostBound,
    seats_snap: PinnedContractSnapshot,
    seats_cand: Vec<u8>,
    seats_proof: Vec<u8>,
    seats_cost: CostBound,
}

fn load_g4_fixtures() -> G4FixtureSet {
    let root = repo_root();
    let core_kernel_id = core_kernel_identity_digest(&root).expect("core_kernel_id");
    let defaults = fs::read(root.join("wrela/defaults.wrela")).expect("defaults.wrela");

    let min_spec = fs::read(root.join("cas_seed/canonical/min_u64/spec.wrela")).expect("min spec");
    let min_cand = fs::read(root.join("cas_seed/canonical/min_u64/prog.bin")).expect("min prog");
    let min_proof =
        fs::read(root.join("cas_seed/canonical/min_u64/Solution.lean")).expect("min proof");
    let min_snap = PinnedContractSnapshot::from_spec_bytes(
        &min_spec,
        &defaults,
        "rv64im",
        "serial",
        core_kernel_id,
    )
    .expect("pin min_u64");
    let min_cost = CostBound::parse("0,1,0,0,3,0,1,0,0,0,0,1,0,0,2,0,1,0,0,0").expect("min cost");

    let seats_spec = fs::read(root.join("specs/machines/seats_bitset.wrela")).expect("seats spec");
    let seats_cand = fs::read(root.join("cas_seed/corpus_core/bins/seats.bin")).expect("seats bin");
    let seats_proof = fs::read(root.join("cas_seed/ir/fixtures/seats_bitset/Solution.lean"))
        .expect("seats proof");
    let seats_snap = PinnedContractSnapshot::from_spec_bytes(
        &seats_spec,
        &defaults,
        "rv64im",
        "serial",
        core_kernel_id,
    )
    .expect("pin seats_bitset");
    let seats_cost =
        CostBound::parse("0,1,0,0,204,0,1,0,0,10,0,1,0,0,134,0,1,0,0,0").expect("seats cost");

    G4FixtureSet {
        core_kernel_id,
        min_snap,
        min_cand,
        min_proof,
        min_cost,
        seats_snap,
        seats_cand,
        seats_proof,
        seats_cost,
    }
}

fn scope_from_snap(snap: &PinnedContractSnapshot, gen_id: Digest, max_budget: u64) -> LeaseScope {
    LeaseScope {
        behavior_id: snap.behavior_id,
        deploy_id: snap.deploy_id,
        spec_digest: snap.spec_digest,
        core_kernel_id: snap.core_kernel_id,
        generation_id: gen_id,
        target_name: snap.target_name.clone(),
        target_id: snap.target_id,
        memory_mode: snap.memory_mode,
        plan_kind: snap.plan_kind.clone(),
        profile_export_mode: ProfileExportMode::NoProfileExport,
        approved_profile_digest: None,
        max_budget_units: max_budget,
    }
}

fn build_envelope_for_fixture(
    snap: &PinnedContractSnapshot,
    cand_bytes: &[u8],
    proof_bytes: &[u8],
    cost_bound: CostBound,
    producer_id: Option<&str>,
    job_tag: Option<&str>,
) -> PreWorkProposalEnvelope {
    let cand_sha = sha256(cand_bytes);
    let proof_sha = sha256(proof_bytes);
    let attribution = producer_id.map(|pid| ProposalAttribution {
        producer_id: pid.to_string(),
        queue_job_id: job_tag.map(ToString::to_string),
        search_transcript_digest: Some(sha256(format!("{pid}:{job_tag:?}").as_bytes())),
    });
    let proposal = OfflineProposal {
        schema_version: 1,
        behavior_id: snap.behavior_id,
        deploy_id: snap.deploy_id,
        spec_digest: snap.spec_digest,
        core_kernel_id: Some(snap.core_kernel_id),
        target_name: snap.target_name.clone(),
        target_id: snap.target_id,
        memory_mode: snap.memory_mode,
        plan_kind: snap.plan_kind.clone(),
        candidate_artifact_sha256: cand_sha,
        candidate_artifact_len: cand_bytes.len() as u64,
        proof_artifact_sha256: proof_sha,
        proof_artifact_len: proof_bytes.len() as u64,
        claimed_cost_bound: cost_bound,
        dependencies: Vec::new(),
        evidence_route: EvidenceRoute::DirectLeanRefinement {
            challenge_digest: None,
            solution_digest: proof_sha,
        },
        attribution,
    };
    let decoded_bytes = (cand_bytes.len() as u64) + (proof_bytes.len() as u64);
    let complexity = ProposalComplexityMetrics {
        decoded_bytes,
        expanded_bytes: decoded_bytes.saturating_mul(2),
        ast_depth: 4,
        ast_fanout: 4,
        elaboration_steps: 2_500,
        estimated_cpu_ms: 80,
        estimated_memory_kib: 16_384,
        estimated_wall_ms: 150,
        retry_attempt: 0,
    };
    PreWorkProposalEnvelope::from_bundle(
        OfflineProposalBundle {
            proposal,
            candidate_bytes: cand_bytes.to_vec(),
            proof_bytes: proof_bytes.to_vec(),
        },
        complexity,
        Some(JsonValue::object(vec![
            ("node", JsonValue::from("root")),
            ("children", JsonValue::Array(vec![JsonValue::from("leaf")])),
        ])),
    )
}

fn std_reservation(compute: u64, verif: u64, max_retries: u32) -> CreditReservation {
    CreditReservation {
        compute_units: compute,
        verification_credits: verif,
        max_wall_ms: 30_000,
        max_memory_kib: 262_144,
        max_output_bytes: 1_048_576,
        max_retries,
    }
}

/// Initializes an independently administered test installation with its OWN `.cas/` store,
/// pinned baseline `min_u64` active serving receipt + head, distinct host credentials, and policy.
#[allow(clippy::too_many_arguments)]
fn init_independent_installation(
    root: &Path,
    installation_id: &str,
    owner_id: &str,
    host_secret: &str,
    fixtures: &G4FixtureSet,
    allowed_behaviors: BTreeSet<wrela_admit::sha256::BehaviorId>,
    allowed_generations: BTreeSet<Digest>,
    local_budget_units: u64,
    forbidden_canaries: Vec<String>,
) -> (IndependentInstallation, CasStore) {
    let cas_root = root.join(format!("{installation_id}_cas"));
    fs::create_dir_all(cas_root.join("objects")).expect("create cas objects");
    fs::create_dir_all(cas_root.join("receipts")).expect("create cas receipts");
    fs::create_dir_all(cas_root.join("heads")).expect("create cas heads");
    let cas = CasStore::new(&cas_root);

    // Seed an initial pinned baseline serving receipt directly into this installation's `.cas/`.
    let gw = LocalCasAdmissionGateway::new(cas.clone(), fixtures.core_kernel_id);
    let baseline_env = build_envelope_for_fixture(
        &fixtures.min_snap,
        &fixtures.min_cand,
        &fixtures.min_proof,
        fixtures.min_cost,
        None,
        None,
    );
    let pure = PureAdmissionRequest::from_bundle(&baseline_env.as_bundle()).expect("pure");
    let baseline_ref = match gw.admit(&pure).expect("admit baseline") {
        AdmissionOutcome::Admitted(r) => *r,
        AdmissionOutcome::Rejected { diagnostic, .. } => panic!("baseline rejected: {diagnostic}"),
    };
    let head_slot = HeadSlot::Candidates(fixtures.min_snap.behavior_id);
    let head_rec_digest = write_cas_head(
        &cas,
        &head_slot,
        baseline_ref.receipt_id(),
        None,
        fixtures.core_kernel_id,
    );
    let active_pin = InstallationActivePin {
        head_slot,
        expected_install_record_digest: head_rec_digest,
        pinned_receipt_id: baseline_ref.receipt_id(),
        pinned_behavior_id: fixtures.min_snap.behavior_id,
        pinned_artifact_sha256: baseline_ref.artifact_sha256(),
    };
    let policy = InstallationPolicy {
        installation_id: installation_id.to_string(),
        owner_id: owner_id.to_string(),
        host_credential_digest: sha256(
            format!("host-cred:{installation_id}:{host_secret}").as_bytes(),
        ),
        allowed_behaviors,
        allowed_generations,
        allowed_targets: BTreeSet::from(["rv64im".to_string()]),
        expected_core_kernel_id: fixtures.core_kernel_id,
        local_verification_budget_units: local_budget_units,
        verification_cost_per_discovery: 15,
        privacy_guard: ProfilePrivacyGuard {
            policy: ProfileExportPolicy::ForbidAllProductionProfiles,
            forbidden_secret_canaries: forbidden_canaries,
        },
        require_six_kernel_sandboxed_quorum: true,
    };
    let inst = IndependentInstallation::open(policy, cas.clone(), active_pin)
        .expect("open independent installation");
    (inst, cas)
}

// ---------------------------------------------------------------------------
// Real OS Subprocess Entrypoint (Worker Process & Coordinator Process)
// ---------------------------------------------------------------------------

#[test]
#[ignore]
fn fleet_subprocess_entrypoint() {
    let role = std::env::var(ROLE_ENV).expect("WRELA_AU_M4_SUBPROCESS_ROLE must be set");
    let cfg_path = PathBuf::from(std::env::var(CFG_ENV).expect("WRELA_AU_M4_SUBPROCESS_CFG"));
    let raw = fs::read_to_string(&cfg_path).expect("read subprocess cfg");
    let cfg = parse_json(&raw).expect("parse subprocess cfg");

    match role.as_str() {
        "worker" => run_worker_subprocess(&cfg),
        "coordinator" => run_coordinator_subprocess(&cfg),
        other => panic!("unknown subprocess role '{other}'"),
    }
}

fn run_worker_subprocess(cfg: &JsonValue) {
    let owner_id = cfg.req_str("owner_id").unwrap().to_string();
    let worker_id = cfg.req_str("worker_id").unwrap().to_string();
    let cred_digest = Digest::from_hex(cfg.req_str("credential_digest").unwrap()).unwrap();
    let coord_addr: SocketAddr = cfg.req_str("coordinator_addr").unwrap().parse().unwrap();
    let worker_store_dir = PathBuf::from(cfg.req_str("worker_store_dir").unwrap());
    let cas_guard = PathBuf::from(cfg.req_str("cas_guard_dir").unwrap());
    let result_path = PathBuf::from(cfg.req_str("result_path").unwrap());
    let scope = LeaseScope::from_json(cfg.req_object("scope").unwrap()).unwrap();
    let seed = cfg.req_u64("seed").unwrap();
    let range_width = cfg.req_u64("range_width").unwrap();
    let compute_res = cfg.req_u64("compute_reservation").unwrap();
    let verif_res = cfg.req_u64("verif_reservation").unwrap();
    let fixture_kind = cfg.req_str("fixture_kind").unwrap().to_string();
    let now_unix = cfg.req_u64("now_unix").unwrap();

    let mut node = IsolatedWorkerNode::open(
        WorkerNodeConfig {
            owner_id: owner_id.clone(),
            worker_id: worker_id.clone(),
            credential_digest: cred_digest,
            coordinator_addr: coord_addr,
            local_spend: WorkerLocalSpendConfig {
                max_local_compute_units: 500,
                max_local_proposals: 16,
                max_local_wall_ms: 60_000,
            },
        },
        &worker_store_dir,
        &cas_guard,
    )
    .expect("open isolated worker node");

    let req = LeaseIssueRequest {
        owner_id: owner_id.clone(),
        worker_id: worker_id.clone(),
        credential_digest: cred_digest,
        scope,
        range_width,
        explicit_range: None,
        retry_of_lease_id: None,
        seed,
        quota_reservation: std_reservation(compute_res, verif_res, 2),
        requested_ttl_secs: Some(60),
    };
    let lease = node.acquire_lease(&req).expect("worker acquire lease");
    node.execute_bounded_local_step(35, 100, now_unix + 1)
        .expect("worker bounded local step");

    let fixtures = load_g4_fixtures();
    let envelope = match fixture_kind.as_str() {
        "min_u64" => Some(build_envelope_for_fixture(
            &fixtures.min_snap,
            &fixtures.min_cand,
            &fixtures.min_proof,
            fixtures.min_cost,
            Some(&worker_id),
            Some(&lease.lease_id),
        )),
        "seats_bitset" => Some(build_envelope_for_fixture(
            &fixtures.seats_snap,
            &fixtures.seats_cand,
            &fixtures.seats_proof,
            fixtures.seats_cost,
            Some(&worker_id),
            Some(&lease.lease_id),
        )),
        "none" => None,
        other => panic!("unknown fixture_kind '{other}'"),
    };

    let verdict = node
        .submit_lease_result(&lease, 35, 15, envelope)
        .expect("worker submit lease result");
    let summary = node.summary();
    let out = JsonValue::object(vec![
        ("pid", JsonValue::Uint(u64::from(summary.pid))),
        ("worker_id", JsonValue::from(summary.worker_id.as_str())),
        ("owner_id", JsonValue::from(summary.owner_id.as_str())),
        ("store_root", JsonValue::from(summary.store_root.as_str())),
        ("lease_id", JsonValue::from(lease.lease_id.as_str())),
        ("range_start", JsonValue::Uint(lease.range_start)),
        ("range_end", JsonValue::Uint(lease.range_end)),
        ("fencing_epoch", JsonValue::Uint(lease.fencing_epoch)),
        ("deduplicated", JsonValue::Bool(verdict.deduplicated)),
        ("newly_recorded", JsonValue::Bool(verdict.newly_recorded)),
        ("activated", JsonValue::Bool(verdict.activated)),
        ("installed", JsonValue::Bool(verdict.installed)),
        ("cas_written", JsonValue::Bool(verdict.cas_written)),
        (
            "spent_compute_units",
            JsonValue::Uint(summary.spent_compute_units),
        ),
    ]);
    atomic_write(&result_path, out.to_pretty_string().as_bytes()).expect("write worker result");
}

fn run_coordinator_subprocess(cfg: &JsonValue) {
    let coord_id = cfg.req_str("coordinator_id").unwrap().to_string();
    let store_dir = PathBuf::from(cfg.req_str("store_dir").unwrap());
    let quarantine_dir = PathBuf::from(cfg.req_str("quarantine_dir").unwrap());
    let cas_guard = PathBuf::from(cfg.req_str("cas_guard_dir").unwrap());
    let ready_path = PathBuf::from(cfg.req_str("ready_path").unwrap());
    let total_compute = cfg.req_u64("total_compute").unwrap();
    let total_verif = cfg.req_u64("total_verif").unwrap();
    let initial_clock = cfg.req_u64("initial_clock_unix").unwrap();
    let control_cred = Digest::from_hex(cfg.req_str("control_credential").unwrap()).unwrap();

    let mut coord = PrivateFleetCoordinator::open(
        FleetCoordinatorConfig {
            coordinator_id: coord_id,
            max_active_leases: 16,
            default_lease_ttl_secs: 60,
            initial_global_allowance: FleetGlobalAllowance::new(total_compute, total_verif)
                .unwrap(),
            anti_dos: AntiDosConfig::default(),
            quarantine: QuarantineConfig::default(),
        },
        &store_dir,
        &quarantine_dir,
        &cas_guard,
    )
    .expect("open coordinator in subprocess");

    for entry in cfg.req_array("workers").unwrap() {
        let oid = entry.req_str("owner_id").unwrap();
        let wid = entry.req_str("worker_id").unwrap();
        let sec = entry.req_str("secret").unwrap();
        let _ = coord.register_worker(oid, wid, sec).unwrap();
    }

    let handle = FleetTcpServer::start(
        coord,
        "127.0.0.1:0".parse().unwrap(),
        initial_clock,
        Some(control_cred),
    )
    .expect("start coordinator TCP server in subprocess");

    let ready_doc = JsonValue::object(vec![
        ("pid", JsonValue::Uint(u64::from(std::process::id()))),
        ("addr", JsonValue::Str(handle.local_addr().to_string())),
    ]);
    atomic_write(&ready_path, ready_doc.to_pretty_string().as_bytes()).expect("write ready file");

    // Block until operator shutdown RPC or external SIGKILL from parent test!
    let client = WorkerTcpClient::new(
        handle.local_addr(),
        "ctrl-owner",
        "ctrl-worker",
        control_cred,
    )
    .unwrap();
    loop {
        thread::sleep(Duration::from_millis(25));
        // If server stop flag tripped via shutdown RPC, listener loop exits and connect fails.
        if client.status().is_err() {
            break;
        }
    }
    handle.shutdown();
}

fn spawn_subprocess(role: &str, cfg_path: &Path) -> Child {
    let exe = std::env::current_exe().expect("current test exe");
    Command::new(exe)
        .env_clear()
        .env(ROLE_ENV, role)
        .env(CFG_ENV, cfg_path)
        .args([
            "fleet_subprocess_entrypoint",
            "--exact",
            "--ignored",
            "--nocapture",
        ])
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn fleet subprocess")
}

fn wait_for_ready_file(path: &Path, timeout: Duration) -> (u32, SocketAddr) {
    let start = Instant::now();
    while start.elapsed() < timeout {
        if path.exists()
            && let Ok(raw) = fs::read_to_string(path)
            && let Ok(val) = parse_json(&raw)
            && let (Ok(pid), Ok(addr_s)) = (val.req_u64("pid"), val.req_str("addr"))
            && let Ok(addr) = addr_s.parse::<SocketAddr>()
        {
            return (pid as u32, addr);
        }
        thread::sleep(Duration::from_millis(10));
    }
    panic!(
        "timed out waiting for subprocess ready file {}",
        path.display()
    );
}

/// Real loopback TCP partition proxy: forwards connections to `upstream` when
/// `partitioned == false`, and immediately drops/refuses connections when `partitioned == true`.
struct LoopbackPartitionProxy {
    proxy_addr: SocketAddr,
    partitioned: Arc<AtomicBool>,
    stop: Arc<AtomicBool>,
    join: Option<thread::JoinHandle<()>>,
}

impl LoopbackPartitionProxy {
    fn start(upstream: SocketAddr) -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind partition proxy");
        let proxy_addr = listener.local_addr().unwrap();
        listener.set_nonblocking(true).unwrap();
        let partitioned = Arc::new(AtomicBool::new(false));
        let stop = Arc::new(AtomicBool::new(false));
        let part_bg = Arc::clone(&partitioned);
        let stop_bg = Arc::clone(&stop);

        let join = thread::spawn(move || {
            while !stop_bg.load(Ordering::SeqCst) {
                match listener.accept() {
                    Ok((mut client, _)) => {
                        if stop_bg.load(Ordering::SeqCst) {
                            break;
                        }
                        if part_bg.load(Ordering::SeqCst) {
                            // Partition active: immediately close without forwarding!
                            drop(client);
                            continue;
                        }
                        let part_c = Arc::clone(&part_bg);
                        thread::spawn(move || {
                            let Ok(mut server) =
                                TcpStream::connect_timeout(&upstream, Duration::from_secs(2))
                            else {
                                return;
                            };
                            let _ = client.set_nonblocking(false);
                            let _ = client.set_read_timeout(Some(Duration::from_secs(2)));
                            let _ = server.set_read_timeout(Some(Duration::from_secs(2)));

                            let mut c_read = match client.try_clone() {
                                Ok(s) => s,
                                Err(_) => return,
                            };
                            let mut s_write = match server.try_clone() {
                                Ok(s) => s,
                                Err(_) => return,
                            };
                            let part_up = Arc::clone(&part_c);
                            let t1 = thread::spawn(move || {
                                let mut buf = [0u8; 4096];
                                while let Ok(n) = c_read.read(&mut buf) {
                                    if n == 0 || part_up.load(Ordering::SeqCst) {
                                        break;
                                    }
                                    if s_write.write_all(&buf[..n]).is_err() {
                                        break;
                                    }
                                }
                                let _ = s_write.shutdown(std::net::Shutdown::Write);
                            });

                            let mut buf = [0u8; 4096];
                            while let Ok(n) = server.read(&mut buf) {
                                if n == 0 || part_c.load(Ordering::SeqCst) {
                                    break;
                                }
                                if client.write_all(&buf[..n]).is_err() {
                                    break;
                                }
                            }
                            let _ = client.shutdown(std::net::Shutdown::Write);
                            let _ = t1.join();
                        });
                    }
                    Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(2));
                    }
                    Err(_) => thread::sleep(Duration::from_millis(5)),
                }
            }
        });

        Self {
            proxy_addr,
            partitioned,
            stop,
            join: Some(join),
        }
    }

    fn set_partitioned(&self, cut: bool) {
        self.partitioned.store(cut, Ordering::SeqCst);
    }
}

impl Drop for LoopbackPartitionProxy {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
        let _ = TcpStream::connect_timeout(&self.proxy_addr, Duration::from_millis(50));
        if let Some(j) = self.join.take() {
            let _ = j.join();
        }
    }
}

// ---------------------------------------------------------------------------
// Test 1: Deterministic Pinned Lease, Scope, and Anti-DoS Vectors
// ---------------------------------------------------------------------------

#[test]
fn fleet_lease_vectors_json_roundtrip_and_negative_rejections() {
    let vec_path = repo_root().join("docs/unification/vectors/fleet_lease_vectors.json");
    let raw = fs::read_to_string(&vec_path).expect("read fleet_lease_vectors.json");
    let doc = parse_json(&raw).expect("parse fleet_lease_vectors.json");

    assert_eq!(
        doc.req_str("schema_version").unwrap(),
        "wrela.au.fleet_lease_vectors.v1"
    );
    assert_eq!(doc.req_str("package_id").unwrap(), "AU-M4");
    assert_eq!(
        doc.req_str("network_timing_policy").unwrap(),
        LOOPBACK_TIMING_SCOPE_LABEL
    );

    // 1. Positive vectors: scope digest, lease content_digest, canonical round-trip, disjointness.
    let pos = doc.req_array("positive_vectors").unwrap();
    assert_eq!(pos.len(), 4);
    let mut parsed_leases = Vec::new();
    for entry in pos {
        let id = entry.req_str("id").unwrap();
        let expected_sd =
            Digest::from_hex(entry.req_str("expected_scope_digest").unwrap()).unwrap();
        let expected_cd =
            Digest::from_hex(entry.req_str("expected_content_digest").unwrap()).unwrap();

        let scope = LeaseScope::from_json(entry.req_object("scope").unwrap())
            .unwrap_or_else(|e| panic!("positive vector {id} scope failed: {e}"));
        let actual_sd = scope.scope_digest().unwrap();
        assert_eq!(actual_sd, expected_sd, "scope_digest mismatch on {id}");

        let lease = SearchRangeLease::from_json(entry.req_object("lease").unwrap())
            .unwrap_or_else(|e| panic!("positive vector {id} lease failed: {e}"));
        assert_eq!(lease.scope_digest, actual_sd);
        assert_eq!(
            lease.compute_content_digest(),
            expected_cd,
            "content_digest mismatch on {id}"
        );
        // Canonical JSON round-trip invariance.
        let rt_json = lease.to_json().to_canonical_string();
        let rt_val = parse_json(&rt_json).unwrap();
        let rt_lease = SearchRangeLease::from_json(&rt_val).unwrap();
        assert_eq!(rt_lease, lease);
        parsed_leases.push(lease);
    }
    // Slice 0 [0,1000) and slice 1 [1000,2000) for min_u64 are strictly disjoint.
    assert!(
        !parsed_leases[0].overlaps_range(parsed_leases[1].range_start, parsed_leases[1].range_end)
    );

    // 2. Negative lease vectors.
    let neg_leases = doc.req_array("negative_lease_vectors").unwrap();
    assert_eq!(neg_leases.len(), 9);
    for entry in neg_leases {
        let id = entry.req_str("id").unwrap();
        let exp_boundary = FleetRejectionBoundary::parse(
            entry.req_str("expected_first_rejection_boundary").unwrap(),
        )
        .unwrap();
        let exp_sub = entry.req_str("expected_error_substring").unwrap();
        let err = SearchRangeLease::from_json(entry.req_object("lease").unwrap())
            .expect_err(&format!("negative lease vector {id} unexpectedly accepted"));
        assert_eq!(
            err.boundary(),
            exp_boundary,
            "wrong boundary for {id}: {err}"
        );
        assert!(
            err.to_string().contains(exp_sub),
            "error '{err}' for {id} did not contain '{exp_sub}'"
        );
    }

    // 3. Negative scope privacy vectors.
    let neg_scopes = doc.req_array("negative_scope_vectors").unwrap();
    assert_eq!(neg_scopes.len(), 2);
    for entry in neg_scopes {
        let id = entry.req_str("id").unwrap();
        let exp_boundary = FleetRejectionBoundary::parse(
            entry.req_str("expected_first_rejection_boundary").unwrap(),
        )
        .unwrap();
        let exp_sub = entry.req_str("expected_error_substring").unwrap();
        let err = LeaseScope::from_json(entry.req_object("scope").unwrap())
            .expect_err(&format!("negative scope vector {id} unexpectedly accepted"));
        assert_eq!(err.boundary(), exp_boundary, "wrong boundary for {id}");
        assert!(
            err.to_string().contains(exp_sub),
            "error '{err}' for {id} did not contain '{exp_sub}'"
        );
    }

    // 4. Negative anti-DoS complexity vectors.
    let fixtures = load_g4_fixtures();
    let base_env = build_envelope_for_fixture(
        &fixtures.min_snap,
        &fixtures.min_cand,
        &fixtures.min_proof,
        fixtures.min_cost,
        None,
        None,
    );
    let gate = AntiDosGate::new(AntiDosConfig::default()).unwrap();
    let neg_ad = doc.req_array("negative_anti_dos_vectors").unwrap();
    assert_eq!(neg_ad.len(), 3);
    for entry in neg_ad {
        let id = entry.req_str("id").unwrap();
        let exp_boundary = FleetRejectionBoundary::parse(
            entry.req_str("expected_first_rejection_boundary").unwrap(),
        )
        .unwrap();
        let exp_sub = entry.req_str("expected_error_substring").unwrap();
        let mut env = base_env.clone();
        env.complexity =
            ProposalComplexityMetrics::from_json(entry.req_object("complexity").unwrap()).unwrap();
        let err = gate
            .validate_complexity_and_payload(&env)
            .expect_err(&format!(
                "negative anti-dos vector {id} unexpectedly accepted"
            ));
        assert_eq!(err.boundary(), exp_boundary, "wrong boundary for {id}");
        assert!(
            err.to_string().contains(exp_sub),
            "error '{err}' for {id} did not contain '{exp_sub}'"
        );
    }
}

// ---------------------------------------------------------------------------
// Test 2: 3 Real Isolated Worker OS Processes + 2 Independently Administered Installations
// ---------------------------------------------------------------------------

#[test]
fn three_isolated_worker_processes_and_two_independent_installations_over_loopback_tcp() {
    let tmp = TempDirGuard::create("au-m4-3workers-2insts").expect("tempdir");
    let fixtures = load_g4_fixtures();
    let gen_m0 = sha256(b"wrela.gen.m0.au-m4");

    // Two independently administered test installations with separate `.cas/` stores,
    // distinct host credentials, independent local policies, and pinned active selections.
    let (mut inst_alpha, alpha_cas) = init_independent_installation(
        tmp.path(),
        "inst-alpha",
        "owner-alpha",
        "alpha-host-secret-unique-001",
        &fixtures,
        BTreeSet::from([
            fixtures.min_snap.behavior_id,
            fixtures.seats_snap.behavior_id,
        ]),
        BTreeSet::from([gen_m0]),
        100,
        vec![CANARY_ALPHA.to_string()],
    );
    let (mut inst_beta, beta_cas) = init_independent_installation(
        tmp.path(),
        "inst-beta",
        "owner-beta",
        "beta-host-secret-unique-002",
        &fixtures,
        // inst-beta ONLY allows min_u64 (NOT seats_bitset!) to prove local policy independence!
        BTreeSet::from([fixtures.min_snap.behavior_id]),
        BTreeSet::from([gen_m0]),
        50,
        vec![CANARY_ALPHA.to_string()],
    );
    assert_ne!(
        inst_alpha.policy().host_credential_digest,
        inst_beta.policy().host_credential_digest,
        "installations must never share host credentials"
    );
    assert_ne!(
        alpha_cas.root(),
        beta_cas.root(),
        "installations must never share a writable .cas/ store"
    );

    let alpha_heads_before = snapshot_dir_tree(&alpha_cas.root().join("heads"));
    let beta_heads_before = snapshot_dir_tree(&beta_cas.root().join("heads"));

    // Start private fleet coordinator on loopback TCP 127.0.0.1:0.
    let coord_store = tmp.path().join("coord_store");
    let quarantine_dir = tmp.path().join("coord_quarantine");
    let mut coord = PrivateFleetCoordinator::open(
        FleetCoordinatorConfig {
            coordinator_id: "fleet-coord-main".into(),
            max_active_leases: 16,
            default_lease_ttl_secs: 60,
            initial_global_allowance: FleetGlobalAllowance::new(1_000, 500).unwrap(),
            anti_dos: AntiDosConfig::default(),
            quarantine: QuarantineConfig::default(),
        },
        &coord_store,
        &quarantine_dir,
        alpha_cas.root(),
    )
    .expect("open coordinator");

    // Register 3 workers with distinct per-worker credentials.
    let cred1 = coord
        .register_worker("owner-alpha", "worker-1", "w1-secret-alpha-0001")
        .unwrap();
    let cred2 = coord
        .register_worker("owner-alpha", "worker-2", "w2-secret-alpha-0002")
        .unwrap();
    let cred3 = coord
        .register_worker("owner-beta", "worker-3", "w3-secret-beta-0003")
        .unwrap();

    let server = FleetTcpServer::start(coord, "127.0.0.1:0".parse().unwrap(), TEST_BASE_UNIX, None)
        .expect("start loopback TCP server");
    let server_addr = server.local_addr();
    assert!(server_addr.ip().is_loopback());

    let scope_min = scope_from_snap(&fixtures.min_snap, gen_m0, 200);
    let scope_seats = scope_from_snap(&fixtures.seats_snap, gen_m0, 200);

    // Spawn 3 real isolated OS worker subprocesses concurrently!
    let t0 = Instant::now();
    let worker_specs = [
        (
            "owner-alpha",
            "worker-1",
            cred1.credential_digest,
            &scope_min,
            101u64,
            "min_u64",
        ),
        (
            "owner-alpha",
            "worker-2",
            cred2.credential_digest,
            &scope_min,
            102u64,
            "none",
        ),
        (
            "owner-beta",
            "worker-3",
            cred3.credential_digest,
            &scope_seats,
            103u64,
            "seats_bitset",
        ),
    ];
    let mut children = Vec::new();
    let mut result_paths = Vec::new();
    let mut worker_dirs = Vec::new();
    for (idx, (oid, wid, cdig, sc, seed, fkind)) in worker_specs.iter().enumerate() {
        let wdir = tmp.path().join(format!("worker_store_{idx}"));
        let cfg_p = tmp.path().join(format!("worker_cfg_{idx}.json"));
        let res_p = tmp.path().join(format!("worker_res_{idx}.json"));
        let cfg_doc = JsonValue::object(vec![
            ("owner_id", JsonValue::from(*oid)),
            ("worker_id", JsonValue::from(*wid)),
            ("credential_digest", JsonValue::Str(cdig.to_hex())),
            ("coordinator_addr", JsonValue::Str(server_addr.to_string())),
            (
                "worker_store_dir",
                JsonValue::Str(wdir.to_string_lossy().into_owned()),
            ),
            (
                "cas_guard_dir",
                JsonValue::Str(alpha_cas.root().to_string_lossy().into_owned()),
            ),
            (
                "result_path",
                JsonValue::Str(res_p.to_string_lossy().into_owned()),
            ),
            ("scope", sc.to_json()),
            ("seed", JsonValue::Uint(*seed)),
            ("range_width", JsonValue::Uint(1_000)),
            ("compute_reservation", JsonValue::Uint(100)),
            ("verif_reservation", JsonValue::Uint(25)),
            ("fixture_kind", JsonValue::from(*fkind)),
            ("now_unix", JsonValue::Uint(TEST_BASE_UNIX)),
        ]);
        atomic_write(&cfg_p, cfg_doc.to_pretty_string().as_bytes()).unwrap();
        children.push(spawn_subprocess("worker", &cfg_p));
        result_paths.push(res_p);
        worker_dirs.push(wdir);
    }

    for (idx, child) in children.into_iter().enumerate() {
        let output = child.wait_with_output().expect("wait worker subprocess");
        assert!(
            output.status.success(),
            "worker subprocess {idx} failed:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }
    let elapsed_ms = t0.elapsed().as_millis() as u64;

    // Verify 3 distinct OS PIDs, 3 independent on-disk worker job stores, strictly disjoint ranges,
    // and zero activation/installation/CAS-write authority from coordinator.
    let parent_pid = std::process::id();
    let mut pids = BTreeSet::new();
    let mut store_roots = BTreeSet::new();
    let mut min_ranges = Vec::new();
    for res_p in &result_paths {
        let val = parse_json(&fs::read_to_string(res_p).unwrap()).unwrap();
        let pid = val.req_u64("pid").unwrap() as u32;
        assert_ne!(pid, parent_pid, "worker must run as isolated OS subprocess");
        pids.insert(pid);
        store_roots.insert(val.req_str("store_root").unwrap().to_string());
        assert!(!val.req_bool("activated").unwrap());
        assert!(!val.req_bool("installed").unwrap());
        assert!(!val.req_bool("cas_written").unwrap());
        if val.req_str("worker_id").unwrap() != "worker-3" {
            min_ranges.push((
                val.req_u64("range_start").unwrap(),
                val.req_u64("range_end").unwrap(),
            ));
        }
    }
    assert_eq!(
        pids.len(),
        3,
        "must run at least 3 isolated OS worker processes"
    );
    assert_eq!(
        store_roots.len(),
        3,
        "each worker must own an independent job store"
    );
    min_ranges.sort();
    assert_eq!(
        min_ranges,
        vec![(0, 1_000), (1_000, 2_000)],
        "min_u64 leases must be strictly disjoint"
    );

    // Poll discoveries over real loopback TCP and verify locally on BOTH independent installations!
    let poll_client = WorkerTcpClient::new(
        server_addr,
        "owner-alpha",
        "worker-1",
        cred1.credential_digest,
    )
    .unwrap();
    let discoveries = poll_client.poll_discoveries(None, 2 * 1024 * 1024).unwrap();
    assert_eq!(
        discoveries.len(),
        2,
        "expected 2 unique discoveries (min_u64 + seats_bitset)"
    );

    let alpha_gw = LocalCasAdmissionGateway::new(alpha_cas.clone(), fixtures.core_kernel_id);
    let beta_gw = LocalCasAdmissionGateway::new(beta_cas.clone(), fixtures.core_kernel_id);

    let mut alpha_admitted = 0usize;
    let mut beta_admitted = 0usize;
    let mut beta_scope_rejected = 0usize;
    for disc in &discoveries {
        let rep_a = inst_alpha
            .verify_and_admit_discovery(disc, &alpha_gw)
            .expect("inst-alpha admits both min_u64 and seats_bitset locally");
        assert!(rep_a.active_pin_unchanged);
        assert!(!rep_a.activated);
        alpha_admitted += 1;

        if disc.entry.scope.behavior_id == fixtures.min_snap.behavior_id {
            let rep_b = inst_beta
                .verify_and_admit_discovery(disc, &beta_gw)
                .expect("inst-beta admits allowed min_u64 locally");
            assert!(rep_b.active_pin_unchanged);
            assert!(!rep_b.activated);
            beta_admitted += 1;
        } else {
            let err = inst_beta
                .verify_and_admit_discovery(disc, &beta_gw)
                .expect_err("inst-beta must reject disallowed seats_bitset locally");
            assert_eq!(err.boundary(), FleetRejectionBoundary::LocalScopeMismatch);
            beta_scope_rejected += 1;
        }
    }
    assert_eq!(alpha_admitted, 2);
    assert_eq!(beta_admitted, 1);
    assert_eq!(beta_scope_rejected, 1);

    // Confirm ZERO head mutations and uninterrupted local serving on both installations.
    assert_eq!(
        snapshot_dir_tree(&alpha_cas.root().join("heads")),
        alpha_heads_before
    );
    assert_eq!(
        snapshot_dir_tree(&beta_cas.root().join("heads")),
        beta_heads_before
    );
    let srv_a = inst_alpha.serve_pinned_request().unwrap();
    let srv_b = inst_beta.serve_pinned_request().unwrap();
    assert!(srv_a.sandboxed && srv_a.kernels_ok == 6);
    assert!(srv_b.sandboxed && srv_b.kernels_ok == 6);

    // Zero profile leakage verification across coordinator, quarantine, all 3 workers, and inst-beta!
    for scan_dir in [
        coord_store.as_path(),
        quarantine_dir.as_path(),
        worker_dirs[0].as_path(),
        worker_dirs[1].as_path(),
        worker_dirs[2].as_path(),
        beta_cas.root(),
    ] {
        assert!(
            !directory_contains_substring(scan_dir, CANARY_ALPHA),
            "secret canary leaked into {}",
            scan_dir.display()
        );
    }

    // Explicitly label loopback timing as local/loopback (NEVER WAN).
    let timing = FleetLoopbackTimingReport::new_loopback(
        3,
        2,
        elapsed_ms,
        3,
        alpha_admitted + beta_admitted,
    );
    assert_eq!(timing.network_scope, LOOPBACK_TIMING_SCOPE_LABEL);
    assert_eq!(
        timing.to_json().req_str("network_scope").unwrap(),
        "loopback_local_only_not_wan_performance"
    );

    server.shutdown();
}

// ---------------------------------------------------------------------------
// Test 3: SIGKILL Coordinator OS Process Mid-Run + Restart Without Credit Refill
// ---------------------------------------------------------------------------

#[test]
fn kill_coordinator_process_mid_run_preserves_spend_bounds_and_local_serving() {
    let tmp = TempDirGuard::create("au-m4-kill-coord").expect("tempdir");
    let fixtures = load_g4_fixtures();
    let gen_m0 = sha256(b"wrela.gen.m0.kill-test");

    let (mut inst_alpha, alpha_cas) = init_independent_installation(
        tmp.path(),
        "inst-alpha",
        "owner-alpha",
        "alpha-host-kill-001",
        &fixtures,
        BTreeSet::from([fixtures.min_snap.behavior_id]),
        BTreeSet::from([gen_m0]),
        100,
        vec![CANARY_ALPHA.to_string()],
    );
    let (mut inst_beta, beta_cas) = init_independent_installation(
        tmp.path(),
        "inst-beta",
        "owner-beta",
        "beta-host-kill-002",
        &fixtures,
        BTreeSet::from([fixtures.min_snap.behavior_id]),
        BTreeSet::from([gen_m0]),
        100,
        vec![CANARY_ALPHA.to_string()],
    );
    let alpha_heads_before = snapshot_dir_tree(&alpha_cas.root().join("heads"));
    let beta_heads_before = snapshot_dir_tree(&beta_cas.root().join("heads"));

    let coord_store = tmp.path().join("coord_store");
    let quarantine_dir = tmp.path().join("coord_quarantine");
    let ready1 = tmp.path().join("coord_ready_1.json");
    let ready2 = tmp.path().join("coord_ready_2.json");
    let cfg_path1 = tmp.path().join("coord_cfg_1.json");
    let cfg_path2 = tmp.path().join("coord_cfg_2.json");
    let ctrl_cred = derive_worker_credential_digest(
        "ctrl-owner",
        "ctrl-worker",
        "operator-control-secret-9999",
    );

    let workers_json = JsonValue::Array(vec![
        JsonValue::object(vec![
            ("owner_id", JsonValue::from("owner-alpha")),
            ("worker_id", JsonValue::from("worker-1")),
            ("secret", JsonValue::from("w1-kill-secret-0001")),
        ]),
        JsonValue::object(vec![
            ("owner_id", JsonValue::from("owner-alpha")),
            ("worker_id", JsonValue::from("worker-2")),
            ("secret", JsonValue::from("w2-kill-secret-0002")),
        ]),
        JsonValue::object(vec![
            ("owner_id", JsonValue::from("owner-beta")),
            ("worker_id", JsonValue::from("worker-3")),
            ("secret", JsonValue::from("w3-kill-secret-0003")),
        ]),
    ]);

    let make_coord_cfg = |ready: &Path, clock_unix: u64| {
        JsonValue::object(vec![
            ("coordinator_id", JsonValue::from("killable-coord")),
            (
                "store_dir",
                JsonValue::Str(coord_store.to_string_lossy().into_owned()),
            ),
            (
                "quarantine_dir",
                JsonValue::Str(quarantine_dir.to_string_lossy().into_owned()),
            ),
            (
                "cas_guard_dir",
                JsonValue::Str(alpha_cas.root().to_string_lossy().into_owned()),
            ),
            (
                "ready_path",
                JsonValue::Str(ready.to_string_lossy().into_owned()),
            ),
            ("total_compute", JsonValue::Uint(350)),
            ("total_verif", JsonValue::Uint(70)),
            ("initial_clock_unix", JsonValue::Uint(clock_unix)),
            ("control_credential", JsonValue::Str(ctrl_cred.to_hex())),
            ("workers", workers_json.clone()),
        ])
    };
    atomic_write(
        &cfg_path1,
        make_coord_cfg(&ready1, TEST_BASE_UNIX)
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();
    let mut coord_proc_1 = spawn_subprocess("coordinator", &cfg_path1);
    let (pid1, addr1) = wait_for_ready_file(&ready1, Duration::from_secs(10));
    assert_ne!(pid1, std::process::id());

    let cred1 = derive_worker_credential_digest("owner-alpha", "worker-1", "w1-kill-secret-0001");
    let cred2 = derive_worker_credential_digest("owner-alpha", "worker-2", "w2-kill-secret-0002");
    let cred3 = derive_worker_credential_digest("owner-beta", "worker-3", "w3-kill-secret-0003");
    let scope = scope_from_snap(&fixtures.min_snap, gen_m0, 150);

    let w1_store = tmp.path().join("w1_store");
    let w2_store = tmp.path().join("w2_store");
    let mut w1 = IsolatedWorkerNode::open(
        WorkerNodeConfig {
            owner_id: "owner-alpha".into(),
            worker_id: "worker-1".into(),
            credential_digest: cred1,
            coordinator_addr: addr1,
            local_spend: WorkerLocalSpendConfig {
                max_local_compute_units: 60,
                max_local_proposals: 4,
                max_local_wall_ms: 10_000,
            },
        },
        &w1_store,
        alpha_cas.root(),
    )
    .unwrap();
    let mut w2 = IsolatedWorkerNode::open(
        WorkerNodeConfig {
            owner_id: "owner-alpha".into(),
            worker_id: "worker-2".into(),
            credential_digest: cred2,
            coordinator_addr: addr1,
            local_spend: WorkerLocalSpendConfig {
                max_local_compute_units: 200,
                max_local_proposals: 4,
                max_local_wall_ms: 10_000,
            },
        },
        &w2_store,
        alpha_cas.root(),
    )
    .unwrap();

    // Acquire 2 active leases (200 of 350 compute reserved, 40 of 70 verif reserved).
    let lease1 = w1
        .acquire_lease(&LeaseIssueRequest {
            owner_id: "owner-alpha".into(),
            worker_id: "worker-1".into(),
            credential_digest: cred1,
            scope: scope.clone(),
            range_width: 1_000,
            explicit_range: None,
            retry_of_lease_id: None,
            seed: 11,
            quota_reservation: std_reservation(100, 20, 2),
            requested_ttl_secs: Some(30),
        })
        .expect("w1 acquires lease1");
    let lease2 = w2
        .acquire_lease(&LeaseIssueRequest {
            owner_id: "owner-alpha".into(),
            worker_id: "worker-2".into(),
            credential_digest: cred2,
            scope: scope.clone(),
            range_width: 1_000,
            explicit_range: None,
            retry_of_lease_id: None,
            seed: 22,
            quota_reservation: std_reservation(100, 20, 2),
            requested_ttl_secs: Some(30),
        })
        .expect("w2 acquires lease2");
    assert_eq!(lease1.expires_at_unix, TEST_BASE_UNIX + 30);
    assert_eq!(lease2.expires_at_unix, TEST_BASE_UNIX + 30);

    // LITERALLY SIGKILL THE COORDINATOR OS SUBPROCESS MID-RUN!
    coord_proc_1.kill().expect("SIGKILL coordinator subprocess");
    let _ = coord_proc_1.wait();

    // While coordinator is dead:
    // 1. Workers cannot contact dead coordinator.
    let dead_err = w1
        .client()
        .status()
        .expect_err("dead coordinator must fail transport");
    assert_eq!(
        dead_err.boundary(),
        FleetRejectionBoundary::TransportFraming
    );

    // 2. Worker-1 enforces its LOCAL spend limit (max 60 units) and halts cleanly!
    w1.execute_bounded_local_step(40, 200, TEST_BASE_UNIX + 5)
        .unwrap();
    let spend_err = w1
        .execute_bounded_local_step(30, 200, TEST_BASE_UNIX + 6)
        .expect_err("worker-1 must halt at local spend limit");
    assert_eq!(
        spend_err.boundary(),
        FleetRejectionBoundary::LocalSpendLimitExceeded
    );
    assert_eq!(w1.state().spent_compute_units, 40);
    assert_eq!(w1.state().halted_due_to_local_limit, 1);

    // Restarting worker-1 from its own store MUST NOT reset its local spend counter!
    let w1_restarted = IsolatedWorkerNode::open(
        WorkerNodeConfig {
            owner_id: "owner-alpha".into(),
            worker_id: "worker-1".into(),
            credential_digest: cred1,
            coordinator_addr: addr1,
            local_spend: WorkerLocalSpendConfig {
                max_local_compute_units: 60,
                max_local_proposals: 4,
                max_local_wall_ms: 10_000,
            },
        },
        &w1_store,
        alpha_cas.root(),
    )
    .unwrap();
    assert_eq!(w1_restarted.state().spent_compute_units, 40);

    // 3. Worker-2 enforces LOCAL lease expiry without coordinator contact!
    let exp_err = w2
        .execute_bounded_local_step(10, 50, TEST_BASE_UNIX + 30)
        .expect_err("worker-2 must halt when local lease expires");
    assert_eq!(exp_err.boundary(), FleetRejectionBoundary::LeaseExpired);
    assert_eq!(w2.state().halted_due_to_lease_expiry, 1);

    // 4. Both installations keep serving locally with ZERO disruption while coordinator is dead!
    for _ in 0..3 {
        assert!(inst_alpha.serve_pinned_request().unwrap().sandboxed);
        assert!(inst_beta.serve_pinned_request().unwrap().sandboxed);
    }
    assert_eq!(
        snapshot_dir_tree(&alpha_cas.root().join("heads")),
        alpha_heads_before
    );
    assert_eq!(
        snapshot_dir_tree(&beta_cas.root().join("heads")),
        beta_heads_before
    );

    // Restart a BRAND NEW coordinator OS subprocess on the SAME persisted store directory,
    // starting at TEST_BASE_UNIX + 10 (before expiry) to verify reservations survived!
    atomic_write(
        &cfg_path2,
        make_coord_cfg(&ready2, TEST_BASE_UNIX + 10)
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();
    let mut coord_proc_2 = spawn_subprocess("coordinator", &cfg_path2);
    let (pid2, addr2) = wait_for_ready_file(&ready2, Duration::from_secs(10));
    assert_ne!(
        pid2, pid1,
        "restarted coordinator must be a fresh OS process"
    );

    let w3_client = WorkerTcpClient::new(addr2, "owner-beta", "worker-3", cred3).unwrap();
    let status_after_restart = w3_client.status().unwrap();
    assert_eq!(status_after_restart.active_leases, 2);
    assert_eq!(status_after_restart.allowance.reserved_compute_units, 200);
    assert_eq!(
        status_after_restart.allowance.available_compute_units(),
        150
    );
    assert!(
        status_after_restart.next_fencing_epoch > lease2.fencing_epoch,
        "restarted coordinator must strictly advance fencing epoch"
    );

    // Advance clock past expiry (+35s) -> both pre-crash unsettled leases conservatively charged 100%!
    w3_client
        .advance_test_clock(ctrl_cred, TEST_BASE_UNIX + 35)
        .unwrap();
    let status_reconciled = w3_client.status().unwrap();
    assert_eq!(status_reconciled.active_leases, 0);
    assert_eq!(status_reconciled.expired_conservatively_charged_leases, 2);
    assert_eq!(status_reconciled.allowance.charged_compute_units, 200);
    assert_eq!(status_reconciled.allowance.reserved_compute_units, 0);
    assert_eq!(status_reconciled.allowance.available_compute_units(), 150);
    assert_eq!(status_reconciled.allowance.charged_verification_credits, 40);

    // Verify ZERO unsettled credit was refilled: 150 remaining allows ONE 100-unit lease,
    // and the SECOND 100-unit lease MUST FAIL CLOSED at CreditAllowanceExhausted!
    let _lease3 = w3_client
        .request_lease(&LeaseIssueRequest {
            owner_id: "owner-beta".into(),
            worker_id: "worker-3".into(),
            credential_digest: cred3,
            scope: scope.clone(),
            range_width: 1_000,
            explicit_range: None,
            retry_of_lease_id: None,
            seed: 33,
            quota_reservation: std_reservation(100, 20, 1),
            requested_ttl_secs: Some(30),
        })
        .expect("100 of 150 remaining must succeed");

    let exhaust_err = w3_client
        .request_lease(&LeaseIssueRequest {
            owner_id: "owner-beta".into(),
            worker_id: "worker-3".into(),
            credential_digest: cred3,
            scope,
            range_width: 1_000,
            explicit_range: None,
            retry_of_lease_id: None,
            seed: 34,
            quota_reservation: std_reservation(100, 20, 1),
            requested_ttl_secs: Some(30),
        })
        .expect_err("second 100-unit lease must fail: unsettled credit was never refilled!");
    assert_eq!(
        exhaust_err.boundary(),
        FleetRejectionBoundary::CreditAllowanceExhausted
    );

    // Pre-crash worker-1 attempting late submit for expired lease1 is fenced & rejected!
    w1.reconnect_to(addr2).unwrap();
    let stale_err = w1
        .submit_lease_result(&lease1, 40, 10, None)
        .expect_err("stale pre-crash lease return must fail closed");
    assert_eq!(stale_err.boundary(), FleetRejectionBoundary::LeaseExpired);

    // Cleanly stop restarted coordinator subprocess.
    let _ = w3_client.shutdown_server(ctrl_cred);
    let _ = coord_proc_2.kill();
    let _ = coord_proc_2.wait();
}

// ---------------------------------------------------------------------------
// Test 4: Partition a Worker via Real Loopback TCP Proxy + Stale Late Return Fencing
// ---------------------------------------------------------------------------

#[test]
fn partition_worker_conservatively_charges_and_fences_late_return() {
    let tmp = TempDirGuard::create("au-m4-partition").expect("tempdir");
    let fixtures = load_g4_fixtures();
    let gen_m0 = sha256(b"wrela.gen.m0.partition");
    let cas_guard = tmp.path().join("unused_cas_guard");
    let ctrl_cred = derive_worker_credential_digest("ctrl", "ctrl", "partition-ctrl-secret-01");

    let mut coord = PrivateFleetCoordinator::open(
        FleetCoordinatorConfig {
            coordinator_id: "part-coord".into(),
            max_active_leases: 8,
            default_lease_ttl_secs: 30,
            initial_global_allowance: FleetGlobalAllowance::new(420, 120).unwrap(),
            anti_dos: AntiDosConfig::default(),
            quarantine: QuarantineConfig::default(),
        },
        tmp.path().join("coord_store"),
        tmp.path().join("coord_quarantine"),
        &cas_guard,
    )
    .unwrap();
    let c1 = coord
        .register_worker("owner-a", "worker-1", "part-secret-w1-0001")
        .unwrap();
    let c2 = coord
        .register_worker("owner-a", "worker-2", "part-secret-w2-0002")
        .unwrap();
    let c3 = coord
        .register_worker("owner-a", "worker-3", "part-secret-w3-0003")
        .unwrap();

    let server = FleetTcpServer::start(
        coord,
        "127.0.0.1:0".parse().unwrap(),
        TEST_BASE_UNIX,
        Some(ctrl_cred),
    )
    .unwrap();
    let coord_addr = server.local_addr();

    // Real loopback TCP partition proxy exclusively between worker-2 and coordinator!
    let proxy = LoopbackPartitionProxy::start(coord_addr);

    let w1 = WorkerTcpClient::new(coord_addr, "owner-a", "worker-1", c1.credential_digest).unwrap();
    let w2 = WorkerTcpClient::new(
        proxy.proxy_addr,
        "owner-a",
        "worker-2",
        c2.credential_digest,
    )
    .unwrap()
    .with_timeouts(Duration::from_millis(500), Duration::from_millis(500));
    let w3 = WorkerTcpClient::new(coord_addr, "owner-a", "worker-3", c3.credential_digest).unwrap();

    let scope = scope_from_snap(&fixtures.min_snap, gen_m0, 150);
    let mk_req = |wid: &str, cd: Digest, seed: u64| LeaseIssueRequest {
        owner_id: "owner-a".into(),
        worker_id: wid.into(),
        credential_digest: cd,
        scope: scope.clone(),
        range_width: 1_000,
        explicit_range: None,
        retry_of_lease_id: None,
        seed,
        quota_reservation: std_reservation(100, 20, 1),
        requested_ttl_secs: Some(30),
    };

    let l1 = w1
        .request_lease(&mk_req("worker-1", c1.credential_digest, 1))
        .unwrap();
    let l2 = w2
        .request_lease(&mk_req("worker-2", c2.credential_digest, 2))
        .unwrap();
    let l3 = w3
        .request_lease(&mk_req("worker-3", c3.credential_digest, 3))
        .unwrap();
    assert_eq!((l1.range_start, l1.range_end), (0, 1_000));
    assert_eq!((l2.range_start, l2.range_end), (1_000, 2_000));
    assert_eq!((l3.range_start, l3.range_end), (2_000, 3_000));

    // CUT NETWORK PARTITION FOR WORKER-2!
    proxy.set_partitioned(true);
    let part_err = w2.status().expect_err("partitioned worker-2 must fail TCP");
    assert_eq!(
        part_err.boundary(),
        FleetRejectionBoundary::TransportFraming
    );

    // Unpartitioned worker-1 and worker-3 settle cleanly (40 compute each, refunding 60 each).
    let v1 = w1
        .submit_result(&FleetProposalSubmission {
            lease_id: l1.lease_id.clone(),
            fencing_epoch: l1.fencing_epoch,
            owner_id: "owner-a".into(),
            worker_id: "worker-1".into(),
            credential_digest: c1.credential_digest,
            actual_compute_units: 40,
            actual_verification_credits: 5,
            envelope: None,
        })
        .unwrap();
    assert_eq!(
        (v1.charged_compute_units, v1.refunded_compute_units),
        (40, 60)
    );

    let v3 = w3
        .submit_result(&FleetProposalSubmission {
            lease_id: l3.lease_id.clone(),
            fencing_epoch: l3.fencing_epoch,
            owner_id: "owner-a".into(),
            worker_id: "worker-3".into(),
            credential_digest: c3.credential_digest,
            actual_compute_units: 40,
            actual_verification_credits: 5,
            envelope: None,
        })
        .unwrap();
    assert_eq!(
        (v3.charged_compute_units, v3.refunded_compute_units),
        (40, 60)
    );

    // Attempt to overlap active l2 BEFORE expiry -> LeaseOverlap fail-closed!
    let overlap_err = w3
        .request_lease(&LeaseIssueRequest {
            owner_id: "owner-a".into(),
            worker_id: "worker-3".into(),
            credential_digest: c3.credential_digest,
            scope: scope.clone(),
            range_width: 1_000,
            explicit_range: Some((1_000, 2_000)),
            retry_of_lease_id: Some(l2.lease_id.clone()),
            seed: 99,
            quota_reservation: std_reservation(100, 20, 1),
            requested_ttl_secs: Some(30),
        })
        .expect_err("must refuse overlapping active lease");
    assert_eq!(overlap_err.boundary(), FleetRejectionBoundary::LeaseOverlap);

    // Advance clock past l2 expiry -> l2 conservatively charged 100% (100 compute, 20 verif)!
    server.set_clock_unix(TEST_BASE_UNIX + 31);
    let rec = w3.reconcile_expired().unwrap();
    assert_eq!(rec.expired_lease_ids, vec![l2.lease_id.clone()]);
    assert_eq!(rec.conservatively_charged_compute_units, 100);
    assert_eq!(rec.conservatively_charged_verification_credits, 20);

    let st = w3.status().unwrap();
    assert_eq!(st.allowance.charged_compute_units, 180); // 40 + 40 + 100 conservative!
    assert_eq!(st.allowance.reserved_compute_units, 0);
    assert_eq!(st.allowance.available_compute_units(), 240);

    // Reissue [1000, 2000) to worker-3 with a FRESH 100-unit reservation & strictly higher epoch!
    let l2_retry = w3
        .request_lease(&LeaseIssueRequest {
            owner_id: "owner-a".into(),
            worker_id: "worker-3".into(),
            credential_digest: c3.credential_digest,
            scope: scope.clone(),
            range_width: 1_000,
            explicit_range: None,
            retry_of_lease_id: Some(l2.lease_id.clone()),
            seed: 202,
            quota_reservation: std_reservation(100, 20, 1),
            requested_ttl_secs: Some(30),
        })
        .expect("retry after conservative charge must succeed with fresh credit");
    assert_eq!((l2_retry.range_start, l2_retry.range_end), (1_000, 2_000));
    assert!(l2_retry.fencing_epoch > l2.fencing_epoch);
    assert_eq!(
        w3.status().unwrap().allowance.available_compute_units(),
        140
    );

    // HEAL THE NETWORK PARTITION! Partitioned worker-2 attempts late stale return for l2!
    proxy.set_partitioned(false);
    let env_late = build_envelope_for_fixture(
        &fixtures.min_snap,
        &fixtures.min_cand,
        &fixtures.min_proof,
        fixtures.min_cost,
        Some("worker-2"),
        Some(&l2.lease_id),
    );
    let stale_err = w2
        .submit_result(&FleetProposalSubmission {
            lease_id: l2.lease_id.clone(),
            fencing_epoch: l2.fencing_epoch,
            owner_id: "owner-a".into(),
            worker_id: "worker-2".into(),
            credential_digest: c2.credential_digest,
            actual_compute_units: 50,
            actual_verification_credits: 10,
            envelope: Some(env_late.clone()),
        })
        .expect_err("delayed partitioned worker return must be fenced & rejected");
    assert_eq!(stale_err.boundary(), FleetRejectionBoundary::LeaseExpired);
    assert_eq!(
        w3.status().unwrap().unique_discoveries,
        0,
        "stale late return must never record a discovery"
    );

    // Worker-3 completes retry lease cleanly with its higher fencing epoch!
    let env_w3 = build_envelope_for_fixture(
        &fixtures.min_snap,
        &fixtures.min_cand,
        &fixtures.min_proof,
        fixtures.min_cost,
        Some("worker-3"),
        Some(&l2_retry.lease_id),
    );
    let v_retry = w3
        .submit_result(&FleetProposalSubmission {
            lease_id: l2_retry.lease_id.clone(),
            fencing_epoch: l2_retry.fencing_epoch,
            owner_id: "owner-a".into(),
            worker_id: "worker-3".into(),
            credential_digest: c3.credential_digest,
            actual_compute_units: 55,
            actual_verification_credits: 12,
            envelope: Some(env_w3),
        })
        .unwrap();
    assert!(v_retry.newly_recorded);
    assert!(!v_retry.deduplicated);
    assert!(!v_retry.activated && !v_retry.installed && !v_retry.cas_written);

    // Check global allowance conservation: 180 + 55 = 235 charged, 0 reserved, 185 available (total 420).
    let final_st = w3.status().unwrap();
    assert_eq!(final_st.allowance.charged_compute_units, 235);
    assert_eq!(final_st.allowance.reserved_compute_units, 0);
    assert_eq!(
        final_st.allowance.charged_compute_units
            + final_st.allowance.reserved_compute_units
            + final_st.allowance.available_compute_units(),
        420
    );

    server.shutdown();
}

// ---------------------------------------------------------------------------
// Test 5: Exact Lease Expiry Boundary + Cross-Worker Duplicate Deduplication
// ---------------------------------------------------------------------------

#[test]
fn lease_expiry_exact_boundary_and_duplicate_result_deduplication() {
    let tmp = TempDirGuard::create("au-m4-expiry-dedup").expect("tempdir");
    let fixtures = load_g4_fixtures();
    let gen_m0 = sha256(b"wrela.gen.m0.expiry-dedup");

    let (mut inst_alpha, alpha_cas) = init_independent_installation(
        tmp.path(),
        "inst-alpha",
        "owner-a",
        "alpha-dedup-secret-01",
        &fixtures,
        BTreeSet::from([fixtures.min_snap.behavior_id]),
        BTreeSet::from([gen_m0]),
        100,
        vec![],
    );
    let heads_before = snapshot_dir_tree(&alpha_cas.root().join("heads"));

    let mut coord = PrivateFleetCoordinator::open(
        FleetCoordinatorConfig {
            coordinator_id: "dedup-coord".into(),
            max_active_leases: 8,
            default_lease_ttl_secs: 30,
            initial_global_allowance: FleetGlobalAllowance::new(1_000, 500).unwrap(),
            anti_dos: AntiDosConfig::default(),
            quarantine: QuarantineConfig::default(),
        },
        tmp.path().join("coord_store"),
        tmp.path().join("coord_quarantine"),
        alpha_cas.root(),
    )
    .unwrap();
    let c1 = coord
        .register_worker("owner-a", "worker-1", "dedup-secret-w1-01")
        .unwrap();
    let c2 = coord
        .register_worker("owner-a", "worker-2", "dedup-secret-w2-02")
        .unwrap();
    let server =
        FleetTcpServer::start(coord, "127.0.0.1:0".parse().unwrap(), TEST_BASE_UNIX, None).unwrap();
    let addr = server.local_addr();
    let w1 = WorkerTcpClient::new(addr, "owner-a", "worker-1", c1.credential_digest).unwrap();
    let w2 = WorkerTcpClient::new(addr, "owner-a", "worker-2", c2.credential_digest).unwrap();
    let scope = scope_from_snap(&fixtures.min_snap, gen_m0, 200);

    // 1. Exact inclusive/exclusive expiry boundary: issued T, expires T+30.
    // Submission at T+29 succeeds!
    let lease_ok = w1
        .request_lease(&LeaseIssueRequest {
            owner_id: "owner-a".into(),
            worker_id: "worker-1".into(),
            credential_digest: c1.credential_digest,
            scope: scope.clone(),
            range_width: 500,
            explicit_range: None,
            retry_of_lease_id: None,
            seed: 1,
            quota_reservation: std_reservation(100, 25, 1),
            requested_ttl_secs: Some(30),
        })
        .unwrap();
    server.set_clock_unix(TEST_BASE_UNIX + 29);
    let env_1 = build_envelope_for_fixture(
        &fixtures.min_snap,
        &fixtures.min_cand,
        &fixtures.min_proof,
        fixtures.min_cost,
        Some("worker-1"),
        Some("job-w1"),
    );
    let v_ok = w1
        .submit_result(&FleetProposalSubmission {
            lease_id: lease_ok.lease_id.clone(),
            fencing_epoch: lease_ok.fencing_epoch,
            owner_id: "owner-a".into(),
            worker_id: "worker-1".into(),
            credential_digest: c1.credential_digest,
            actual_compute_units: 30,
            actual_verification_credits: 10,
            envelope: Some(env_1),
        })
        .expect("T+29 < expires_at(T+30) must succeed");
    assert!(v_ok.newly_recorded && !v_ok.deduplicated);

    // Submission at exact boundary T+59 (expires_at == T+29+30 == T+59) fails closed!
    let lease_exp = w1
        .request_lease(&LeaseIssueRequest {
            owner_id: "owner-a".into(),
            worker_id: "worker-1".into(),
            credential_digest: c1.credential_digest,
            scope: scope.clone(),
            range_width: 500,
            explicit_range: None,
            retry_of_lease_id: None,
            seed: 2,
            quota_reservation: std_reservation(100, 25, 1),
            requested_ttl_secs: Some(30),
        })
        .unwrap();
    assert_eq!(lease_exp.expires_at_unix, TEST_BASE_UNIX + 59);
    server.set_clock_unix(TEST_BASE_UNIX + 59);
    let exp_err = w1
        .submit_result(&FleetProposalSubmission {
            lease_id: lease_exp.lease_id.clone(),
            fencing_epoch: lease_exp.fencing_epoch,
            owner_id: "owner-a".into(),
            worker_id: "worker-1".into(),
            credential_digest: c1.credential_digest,
            actual_compute_units: 20,
            actual_verification_credits: 10,
            envelope: None,
        })
        .expect_err("exact boundary now == expires_at must be rejected");
    assert_eq!(exp_err.boundary(), FleetRejectionBoundary::LeaseExpired);

    // Verify stale wrong fencing_epoch on an active lease also fails at FencingEpochStale!
    let lease_w2 = w2
        .request_lease(&LeaseIssueRequest {
            owner_id: "owner-a".into(),
            worker_id: "worker-2".into(),
            credential_digest: c2.credential_digest,
            scope: scope.clone(),
            range_width: 500,
            explicit_range: None,
            retry_of_lease_id: None,
            seed: 3,
            quota_reservation: std_reservation(100, 25, 1),
            requested_ttl_secs: Some(30),
        })
        .unwrap();
    let bad_epoch_err = w2
        .submit_result(&FleetProposalSubmission {
            lease_id: lease_w2.lease_id.clone(),
            fencing_epoch: lease_w2.fencing_epoch.saturating_sub(1),
            owner_id: "owner-a".into(),
            worker_id: "worker-2".into(),
            credential_digest: c2.credential_digest,
            actual_compute_units: 20,
            actual_verification_credits: 10,
            envelope: None,
        })
        .expect_err("mismatched fencing_epoch must fail closed");
    assert_eq!(
        bad_epoch_err.boundary(),
        FleetRejectionBoundary::FencingEpochStale
    );

    // 2. Duplicate result from worker-2 with different attribution -> same ProposalContentDigest!
    let env_dup = build_envelope_for_fixture(
        &fixtures.min_snap,
        &fixtures.min_cand,
        &fixtures.min_proof,
        fixtures.min_cost,
        Some("worker-2"),
        Some("different-job-tag-w2"),
    );
    let v_dup = w2
        .submit_result(&FleetProposalSubmission {
            lease_id: lease_w2.lease_id.clone(),
            fencing_epoch: lease_w2.fencing_epoch,
            owner_id: "owner-a".into(),
            worker_id: "worker-2".into(),
            credential_digest: c2.credential_digest,
            actual_compute_units: 25,
            actual_verification_credits: 10,
            envelope: Some(env_dup),
        })
        .expect("cross-worker duplicate settles cleanly with deduplication");
    assert!(v_dup.deduplicated);
    assert!(!v_dup.newly_recorded);
    assert_eq!(v_dup.content_digest, v_ok.content_digest);
    assert!(!v_dup.activated && !v_dup.installed && !v_dup.cas_written);

    let st = w1.status().unwrap();
    assert_eq!(st.unique_discoveries, 1);
    assert_eq!(st.total_duplicate_results, 1);

    // 3. Repeated duplicate spam beyond max_duplicate_spam_per_worker (4) fails closed at
    // DuplicateResult and charges every spam attempt against worker-2!
    let mut dup_spam_rejected = false;
    for extra in 0..5u64 {
        let l_spam = w2
            .request_lease(&LeaseIssueRequest {
                owner_id: "owner-a".into(),
                worker_id: "worker-2".into(),
                credential_digest: c2.credential_digest,
                scope: scope.clone(),
                range_width: 100,
                explicit_range: None,
                retry_of_lease_id: None,
                seed: 100 + extra,
                quota_reservation: std_reservation(50, 15, 1),
                requested_ttl_secs: Some(30),
            })
            .unwrap();
        let spam_env = build_envelope_for_fixture(
            &fixtures.min_snap,
            &fixtures.min_cand,
            &fixtures.min_proof,
            fixtures.min_cost,
            Some("worker-2"),
            Some("spam-dup"),
        );
        match w2.submit_result(&FleetProposalSubmission {
            lease_id: l_spam.lease_id.clone(),
            fencing_epoch: l_spam.fencing_epoch,
            owner_id: "owner-a".into(),
            worker_id: "worker-2".into(),
            credential_digest: c2.credential_digest,
            actual_compute_units: 10,
            actual_verification_credits: 10,
            envelope: Some(spam_env),
        }) {
            Ok(v) => assert!(v.deduplicated && !v.newly_recorded),
            Err(e) => {
                assert_eq!(e.boundary(), FleetRejectionBoundary::DuplicateResult);
                dup_spam_rejected = true;
                break;
            }
        }
    }
    assert!(
        dup_spam_rejected,
        "repeated duplicate flood must hit DuplicateResult rejection boundary"
    );

    // Local installation deduplicates too: admitting the same discovery twice calls gateway ONCE!
    let discs = w1.poll_discoveries(None, 2 * 1024 * 1024).unwrap();
    assert_eq!(discs.len(), 1);
    let gw = LocalCasAdmissionGateway::new(alpha_cas.clone(), fixtures.core_kernel_id);
    let r1 = inst_alpha
        .verify_and_admit_discovery(&discs[0], &gw)
        .unwrap();
    let r2 = inst_alpha
        .verify_and_admit_discovery(&discs[0], &gw)
        .unwrap();
    assert!(!r1.already_admitted_locally);
    assert!(r2.already_admitted_locally);
    assert_eq!(r1.admitted_receipt_id, r2.admitted_receipt_id);
    assert_eq!(gw.call_count(), 1, "zero duplicate local admission calls");
    assert_eq!(
        snapshot_dir_tree(&alpha_cas.root().join("heads")),
        heads_before
    );

    server.shutdown();
}

// ---------------------------------------------------------------------------
// Test 6: Active Anti-DoS Flood + Offender Charging + Honest Worker Fair Progress
// ---------------------------------------------------------------------------

#[test]
fn anti_dos_active_flood_charges_offender_and_preserves_honest_worker_fair_progress() {
    let tmp = TempDirGuard::create("au-m4-antidos-flood").expect("tempdir");
    let fixtures = load_g4_fixtures();
    let gen_m0 = sha256(b"wrela.gen.m0.antidos");

    let (mut inst_honest, honest_cas) = init_independent_installation(
        tmp.path(),
        "inst-honest",
        "owner-honest",
        "honest-host-secret-01",
        &fixtures,
        BTreeSet::from([
            fixtures.min_snap.behavior_id,
            fixtures.seats_snap.behavior_id,
        ]),
        BTreeSet::from([gen_m0]),
        200,
        vec![],
    );

    // Verify QuarantineStore rejects .cas/ overlap, child, parent, and symlink fail-closed!
    assert_eq!(
        QuarantineStore::open(
            honest_cas.root(),
            honest_cas.root(),
            QuarantineConfig::default()
        )
        .unwrap_err()
        .boundary(),
        FleetRejectionBoundary::QuarantineIsolation
    );
    assert_eq!(
        QuarantineStore::open(
            honest_cas.root().join("inside_cas"),
            honest_cas.root(),
            QuarantineConfig::default()
        )
        .unwrap_err()
        .boundary(),
        FleetRejectionBoundary::QuarantineIsolation
    );
    assert_eq!(
        QuarantineStore::open(tmp.path(), honest_cas.root(), QuarantineConfig::default())
            .unwrap_err()
            .boundary(),
        FleetRejectionBoundary::QuarantineIsolation
    );
    #[cfg(unix)]
    {
        let sym_q = tmp.path().join("symlink_quarantine");
        std::os::unix::fs::symlink(honest_cas.root(), &sym_q).unwrap();
        assert_eq!(
            QuarantineStore::open(&sym_q, honest_cas.root(), QuarantineConfig::default())
                .unwrap_err()
                .boundary(),
            FleetRejectionBoundary::QuarantineIsolation
        );
    }

    let anti_dos_cfg = AntiDosConfig {
        rate_window_secs: 60,
        owner_max_requests_per_window: 20,
        worker_max_requests_per_window: 16,
        max_active_leases_per_owner: 4,
        max_active_leases_per_worker: 2,
        max_reserved_compute_units_per_owner: 500,
        max_reserved_compute_units_per_worker: 250,
        max_wire_frame_bytes: 256 * 1024,
        max_decoded_payload_bytes: 128 * 1024,
        max_expanded_payload_bytes: 256 * 1024,
        max_outstanding_bytes_per_owner: 256 * 1024,
        max_outstanding_bytes_per_worker: 128 * 1024,
        max_global_outstanding_bytes: 512 * 1024,
        max_ast_depth: 8,
        max_ast_fanout: 8,
        max_elaboration_steps: 20_000,
        max_cpu_ms: 5_000,
        max_memory_kib: 131_072,
        max_wall_ms: 10_000,
        max_retries_per_proposal: 2,
        max_duplicate_spam_per_worker: 2,
        base_verification_credit_cost: 10,
        rejected_attempt_penalty_credits: 5,
        per_owner_credit_quota: 500,
        per_worker_credit_quota: 200,
        global_verification_credit_pool: 2_000,
    };

    let mut coord = PrivateFleetCoordinator::open(
        FleetCoordinatorConfig {
            coordinator_id: "antidos-coord".into(),
            max_active_leases: 16,
            default_lease_ttl_secs: 60,
            initial_global_allowance: FleetGlobalAllowance::new(5_000, 2_000).unwrap(),
            anti_dos: anti_dos_cfg,
            quarantine: QuarantineConfig::default(),
        },
        tmp.path().join("coord_store"),
        tmp.path().join("coord_quarantine"),
        honest_cas.root(),
    )
    .unwrap();

    let cred_rogue = coord
        .register_worker("owner-hostile", "worker-rogue", "rogue-worker-secret-01")
        .unwrap();
    let cred_honest = coord
        .register_worker("owner-honest", "worker-honest", "honest-worker-secret-02")
        .unwrap();

    let server =
        FleetTcpServer::start(coord, "127.0.0.1:0".parse().unwrap(), TEST_BASE_UNIX, None).unwrap();
    let addr = server.local_addr();

    let scope_min = scope_from_snap(&fixtures.min_snap, gen_m0, 300);
    let scope_seats = scope_from_snap(&fixtures.seats_snap, gen_m0, 300);

    // Run hostile rogue flood thread CONCURRENTLY with unrelated honest worker thread!
    let barrier = Arc::new(Barrier::new(2));
    let b_rogue = Arc::clone(&barrier);
    let b_honest = Arc::clone(&barrier);

    let fixtures_min_snap = fixtures.min_snap.clone();
    let fixtures_min_cand = fixtures.min_cand.clone();
    let fixtures_min_proof = fixtures.min_proof.clone();
    let fixtures_min_cost = fixtures.min_cost;
    let scope_min_r = scope_min.clone();

    let rogue_handle = thread::spawn(move || {
        let rogue = WorkerTcpClient::new(
            addr,
            "owner-hostile",
            "worker-rogue",
            cred_rogue.credential_digest,
        )
        .unwrap();

        let lease_rogue = rogue
            .request_lease(&LeaseIssueRequest {
                owner_id: "owner-hostile".into(),
                worker_id: "worker-rogue".into(),
                credential_digest: cred_rogue.credential_digest,
                scope: scope_min_r,
                range_width: 1_000,
                explicit_range: None,
                retry_of_lease_id: None,
                seed: 666,
                quota_reservation: std_reservation(100, 30, 1),
                requested_ttl_secs: Some(60),
            })
            .unwrap();

        b_rogue.wait();

        // Attack 1: Oversized wire frame length header (100 MB declared without sending body!).
        let r1 = rogue
            .send_oversized_length_attack("submit_result", 100_000_000)
            .unwrap();
        assert_eq!(
            check_rpc_ok(&r1).unwrap_err().boundary(),
            FleetRejectionBoundary::PreWorkPayloadLimit
        );

        // Attack 2: Deep raw JSON nesting bomb caught BEFORE parse_json!
        let mut deep_json = String::new();
        for _ in 0..32 {
            deep_json.push('[');
        }
        deep_json.push('0');
        for _ in 0..32 {
            deep_json.push(']');
        }
        let r2 = rogue
            .send_raw_framed("submit_result", deep_json.as_bytes())
            .unwrap();
        assert_eq!(
            check_rpc_ok(&r2).unwrap_err().boundary(),
            FleetRejectionBoundary::PreWorkComplexityLimit
        );

        // Attack 3: Coordinator authority escalation & profile export attempts.
        for (op, expected_b) in [
            (
                "activate",
                FleetRejectionBoundary::CoordinatorAuthorityViolation,
            ),
            (
                "install",
                FleetRejectionBoundary::CoordinatorAuthorityViolation,
            ),
            (
                "write_cas",
                FleetRejectionBoundary::CoordinatorAuthorityViolation,
            ),
            (
                "widen_grant",
                FleetRejectionBoundary::CoordinatorAuthorityViolation,
            ),
            (
                "export_profile",
                FleetRejectionBoundary::ProfilePrivacyViolation,
            ),
        ] {
            let r = rogue.send_raw_framed(op, b"{}").unwrap();
            assert_eq!(
                check_rpc_ok(&r).unwrap_err().boundary(),
                expected_b,
                "forbidden op '{op}' wrong boundary"
            );
        }

        // Attack 4: Identity-spoofing attempt (trying to charge honest worker!).
        let spoof_client = WorkerTcpClient::new(
            addr,
            "owner-honest",
            "worker-honest",
            cred_rogue.credential_digest,
        )
        .unwrap();
        let r_spoof = spoof_client
            .send_oversized_length_attack("submit_result", 99_999_999)
            .unwrap();
        assert_eq!(
            check_rpc_ok(&r_spoof).unwrap_err().boundary(),
            FleetRejectionBoundary::AuthenticationFailed
        );

        // Attack 5: Expansion bomb, dishonest AST depth/fan-out, elaboration/CPU/mem/wall/retry bounds.
        let base = build_envelope_for_fixture(
            &fixtures_min_snap,
            &fixtures_min_cand,
            &fixtures_min_proof,
            fixtures_min_cost,
            Some("worker-rogue"),
            Some("rogue-flood"),
        );

        // 5a. Expansion bomb
        let mut exp_bomb = base.clone();
        exp_bomb.complexity.expanded_bytes = 500_000;
        let e_exp = rogue
            .submit_result(&FleetProposalSubmission {
                lease_id: lease_rogue.lease_id.clone(),
                fencing_epoch: lease_rogue.fencing_epoch,
                owner_id: "owner-hostile".into(),
                worker_id: "worker-rogue".into(),
                credential_digest: cred_rogue.credential_digest,
                actual_compute_units: 10,
                actual_verification_credits: 10,
                envelope: Some(exp_bomb),
            })
            .unwrap_err();
        assert_eq!(
            e_exp.boundary(),
            FleetRejectionBoundary::PreWorkPayloadLimit
        );

        // 5b. Dishonest AST preview: claims depth=2, fanout=2, but actual preview has fanout=12 > 8!
        let mut bad_fanout = base.clone();
        bad_fanout.ast_preview = Some(JsonValue::Array((0..12).map(JsonValue::Uint).collect()));
        let e_fan = rogue
            .submit_result(&FleetProposalSubmission {
                lease_id: lease_rogue.lease_id.clone(),
                fencing_epoch: lease_rogue.fencing_epoch,
                owner_id: "owner-hostile".into(),
                worker_id: "worker-rogue".into(),
                credential_digest: cred_rogue.credential_digest,
                actual_compute_units: 10,
                actual_verification_credits: 10,
                envelope: Some(bad_fanout),
            })
            .unwrap_err();
        assert_eq!(
            e_fan.boundary(),
            FleetRejectionBoundary::PreWorkComplexityLimit
        );

        // 5c. Excessive elaboration steps, CPU, memory, wall-time, retries.
        let mut bad_elab = base.clone();
        bad_elab.complexity.elaboration_steps = 999_999;
        assert_eq!(
            rogue
                .submit_result(&FleetProposalSubmission {
                    lease_id: lease_rogue.lease_id.clone(),
                    fencing_epoch: lease_rogue.fencing_epoch,
                    owner_id: "owner-hostile".into(),
                    worker_id: "worker-rogue".into(),
                    credential_digest: cred_rogue.credential_digest,
                    actual_compute_units: 10,
                    actual_verification_credits: 10,
                    envelope: Some(bad_elab),
                })
                .unwrap_err()
                .boundary(),
            FleetRejectionBoundary::PreWorkComplexityLimit
        );

        let mut bad_cpu = base.clone();
        bad_cpu.complexity.estimated_cpu_ms = 999_999;
        assert_eq!(
            rogue
                .submit_result(&FleetProposalSubmission {
                    lease_id: lease_rogue.lease_id.clone(),
                    fencing_epoch: lease_rogue.fencing_epoch,
                    owner_id: "owner-hostile".into(),
                    worker_id: "worker-rogue".into(),
                    credential_digest: cred_rogue.credential_digest,
                    actual_compute_units: 10,
                    actual_verification_credits: 10,
                    envelope: Some(bad_cpu),
                })
                .unwrap_err()
                .boundary(),
            FleetRejectionBoundary::PreWorkComplexityLimit
        );

        let mut bad_mem = base.clone();
        bad_mem.complexity.estimated_memory_kib = 9_999_999;
        assert_eq!(
            rogue
                .submit_result(&FleetProposalSubmission {
                    lease_id: lease_rogue.lease_id.clone(),
                    fencing_epoch: lease_rogue.fencing_epoch,
                    owner_id: "owner-hostile".into(),
                    worker_id: "worker-rogue".into(),
                    credential_digest: cred_rogue.credential_digest,
                    actual_compute_units: 10,
                    actual_verification_credits: 10,
                    envelope: Some(bad_mem),
                })
                .unwrap_err()
                .boundary(),
            FleetRejectionBoundary::PreWorkComplexityLimit
        );

        let mut bad_wall = base.clone();
        bad_wall.complexity.estimated_wall_ms = 999_999;
        assert_eq!(
            rogue
                .submit_result(&FleetProposalSubmission {
                    lease_id: lease_rogue.lease_id.clone(),
                    fencing_epoch: lease_rogue.fencing_epoch,
                    owner_id: "owner-hostile".into(),
                    worker_id: "worker-rogue".into(),
                    credential_digest: cred_rogue.credential_digest,
                    actual_compute_units: 10,
                    actual_verification_credits: 10,
                    envelope: Some(bad_wall),
                })
                .unwrap_err()
                .boundary(),
            FleetRejectionBoundary::PreWorkComplexityLimit
        );

        // 5d. Rapid spam until rogue hits PreWorkRateLimit!
        let mut rate_limit_hits = 0usize;
        for _ in 0..10 {
            let mut bad_retry = base.clone();
            bad_retry.complexity.retry_attempt = 99;
            let err = rogue
                .submit_result(&FleetProposalSubmission {
                    lease_id: lease_rogue.lease_id.clone(),
                    fencing_epoch: lease_rogue.fencing_epoch,
                    owner_id: "owner-hostile".into(),
                    worker_id: "worker-rogue".into(),
                    credential_digest: cred_rogue.credential_digest,
                    actual_compute_units: 10,
                    actual_verification_credits: 10,
                    envelope: Some(bad_retry),
                })
                .unwrap_err();
            if err.boundary() == FleetRejectionBoundary::PreWorkRateLimit {
                rate_limit_hits += 1;
            }
        }
        assert!(
            rate_limit_hits >= 1,
            "rogue flood must trigger per-worker PreWorkRateLimit"
        );
    });

    // Unrelated honest worker executes concurrently under the active rogue flood!
    let honest_snap_min = fixtures.min_snap.clone();
    let honest_cand_min = fixtures.min_cand.clone();
    let honest_proof_min = fixtures.min_proof.clone();
    let honest_cost_min = fixtures.min_cost;
    let honest_snap_seats = fixtures.seats_snap.clone();
    let honest_cand_seats = fixtures.seats_cand.clone();
    let honest_proof_seats = fixtures.seats_proof.clone();
    let honest_cost_seats = fixtures.seats_cost;

    let honest_handle = thread::spawn(move || {
        let honest = WorkerTcpClient::new(
            addr,
            "owner-honest",
            "worker-honest",
            cred_honest.credential_digest,
        )
        .unwrap();
        b_honest.wait();

        // Honest worker completes TWO independent leases cleanly despite active rogue flood!
        let lh1 = honest
            .request_lease(&LeaseIssueRequest {
                owner_id: "owner-honest".into(),
                worker_id: "worker-honest".into(),
                credential_digest: cred_honest.credential_digest,
                scope: scope_min,
                range_width: 1_000,
                explicit_range: None,
                retry_of_lease_id: None,
                seed: 701,
                quota_reservation: std_reservation(100, 30, 1),
                requested_ttl_secs: Some(60),
            })
            .expect("honest worker lease 1 must succeed under flood");
        let env1 = build_envelope_for_fixture(
            &honest_snap_min,
            &honest_cand_min,
            &honest_proof_min,
            honest_cost_min,
            Some("worker-honest"),
            Some("honest-job-1"),
        );
        let vh1 = honest
            .submit_result(&FleetProposalSubmission {
                lease_id: lh1.lease_id.clone(),
                fencing_epoch: lh1.fencing_epoch,
                owner_id: "owner-honest".into(),
                worker_id: "worker-honest".into(),
                credential_digest: cred_honest.credential_digest,
                actual_compute_units: 30,
                actual_verification_credits: 12,
                envelope: Some(env1),
            })
            .expect("honest worker submit 1 must succeed under flood");
        assert!(vh1.newly_recorded);

        let lh2 = honest
            .request_lease(&LeaseIssueRequest {
                owner_id: "owner-honest".into(),
                worker_id: "worker-honest".into(),
                credential_digest: cred_honest.credential_digest,
                scope: scope_seats,
                range_width: 500,
                explicit_range: None,
                retry_of_lease_id: None,
                seed: 702,
                quota_reservation: std_reservation(100, 30, 1),
                requested_ttl_secs: Some(60),
            })
            .expect("honest worker lease 2 must succeed under flood");
        let env2 = build_envelope_for_fixture(
            &honest_snap_seats,
            &honest_cand_seats,
            &honest_proof_seats,
            honest_cost_seats,
            Some("worker-honest"),
            Some("honest-job-2"),
        );
        let vh2 = honest
            .submit_result(&FleetProposalSubmission {
                lease_id: lh2.lease_id.clone(),
                fencing_epoch: lh2.fencing_epoch,
                owner_id: "owner-honest".into(),
                worker_id: "worker-honest".into(),
                credential_digest: cred_honest.credential_digest,
                actual_compute_units: 40,
                actual_verification_credits: 15,
                envelope: Some(env2),
            })
            .expect("honest worker submit 2 must succeed under flood");
        assert!(vh2.newly_recorded);
    });

    rogue_handle.join().expect("rogue thread");
    honest_handle.join().expect("honest thread");

    // Inspect coordinator anti-DoS accounting:
    // 1. Rogue offender was heavily charged for EVERY rejected attempt.
    // 2. Unrelated honest worker suffered ZERO penalties, ZERO rejections, and 100% fair progress!
    let metrics = server.coordinator().lock().unwrap().metrics();
    let rogue_q = metrics.anti_dos.workers.get("worker-rogue").unwrap();
    let honest_q = metrics.anti_dos.workers.get("worker-honest").unwrap();
    assert!(
        rogue_q.rejected_attempts >= 18,
        "rogue rejected_attempts={}, expected >= 18",
        rogue_q.rejected_attempts
    );
    assert!(
        rogue_q.penalty_credits_charged >= rogue_q.rejected_attempts * 5,
        "every rejected rogue attempt must be charged"
    );
    assert_eq!(rogue_q.accepted_attempts, 0);

    assert_eq!(honest_q.accepted_attempts, 2);
    assert_eq!(honest_q.rejected_attempts, 0);
    assert_eq!(honest_q.penalty_credits_charged, 0);

    // Independent honest installation verifies & admits both honest discoveries cleanly!
    let honest_client = WorkerTcpClient::new(
        addr,
        "owner-honest",
        "worker-honest",
        cred_honest.credential_digest,
    )
    .unwrap();
    let discs = honest_client
        .poll_discoveries(None, 2 * 1024 * 1024)
        .unwrap();
    assert_eq!(discs.len(), 2);
    let gw = LocalCasAdmissionGateway::new(honest_cas.clone(), fixtures.core_kernel_id);
    for d in &discs {
        let rep = inst_honest.verify_and_admit_discovery(d, &gw).unwrap();
        assert!(rep.active_pin_unchanged && !rep.activated);
    }
    assert!(inst_honest.serve_pinned_request().unwrap().sandboxed);

    server.shutdown();
}

// ---------------------------------------------------------------------------
// Test 7: Independent Installation & Coordinator Fail-Closed Security Guards
// ---------------------------------------------------------------------------

#[test]
fn independent_installation_rejects_bad_scope_budget_profile_and_5of6_receipts() {
    let tmp = TempDirGuard::create("au-m4-sec-guards").expect("tempdir");
    let fixtures = load_g4_fixtures();
    let gen_m0 = sha256(b"wrela.gen.m0.guards");
    let gen_rogue = sha256(b"wrela.gen.rogue.untrusted");

    let (mut inst, cas) = init_independent_installation(
        tmp.path(),
        "inst-strict",
        "owner-strict",
        "strict-host-secret-01",
        &fixtures,
        BTreeSet::from([fixtures.min_snap.behavior_id]),
        BTreeSet::from([gen_m0]),
        20, // Enough for 1 local verification (cost 15), NOT 2!
        vec![CANARY_ALPHA.to_string()],
    );

    let gw_ok = LocalCasAdmissionGateway::new(cas.clone(), fixtures.core_kernel_id);
    let gw_forged =
        LocalCasAdmissionGateway::forged_unsandboxed(cas.clone(), fixtures.core_kernel_id);

    let mk_disc = |scope: LeaseScope, env: PreWorkProposalEnvelope| {
        let cd = env.as_bundle().validate().unwrap();
        wrela_policy::fleet::FleetDiscoveryRecord {
            entry: wrela_policy::fleet::FleetDedupEntry {
                content_digest: cd,
                first_lease_id: "lease-test".into(),
                first_worker_id: "worker-x".into(),
                first_owner_id: "owner-x".into(),
                recorded_at_unix: TEST_BASE_UNIX,
                duplicate_count: 0,
                scope,
                pure_proposal: env.proposal.strip_non_authoritative_metadata(),
                quarantined_path: "/quarantine/test.json".into(),
            },
            envelope: env,
        }
    };

    // 1. Unapproved production profile reference rejected at ProfilePrivacyViolation!
    let mut bad_prof_scope = scope_from_snap(&fixtures.min_snap, gen_m0, 100);
    bad_prof_scope.profile_export_mode = ProfileExportMode::ApprovedPublicAggregateDigestOnly;
    bad_prof_scope.approved_profile_digest = Some(sha256(b"unapproved-prod-profile"));
    let mut clean_env = build_envelope_for_fixture(
        &fixtures.min_snap,
        &fixtures.min_cand,
        &fixtures.min_proof,
        fixtures.min_cost,
        None,
        None,
    );
    let err_prof = inst
        .verify_and_admit_discovery(&mk_disc(bad_prof_scope, clean_env.clone()), &gw_ok)
        .unwrap_err();
    assert_eq!(
        err_prof.boundary(),
        FleetRejectionBoundary::ProfilePrivacyViolation
    );

    // 2. Secret canary embedded inside proof bytes rejected at ProfilePrivacyViolation!
    let mut leaky_proof = fixtures.min_proof.clone();
    leaky_proof.extend_from_slice(CANARY_ALPHA.as_bytes());
    let leaky_env = build_envelope_for_fixture(
        &fixtures.min_snap,
        &fixtures.min_cand,
        &leaky_proof,
        fixtures.min_cost,
        None,
        None,
    );
    let err_canary = inst
        .verify_and_admit_discovery(
            &mk_disc(scope_from_snap(&fixtures.min_snap, gen_m0, 100), leaky_env),
            &gw_ok,
        )
        .unwrap_err();
    assert_eq!(
        err_canary.boundary(),
        FleetRejectionBoundary::ProfilePrivacyViolation
    );

    // 3. Disallowed generation_id rejected at LocalScopeMismatch!
    let err_gen = inst
        .verify_and_admit_discovery(
            &mk_disc(
                scope_from_snap(&fixtures.min_snap, gen_rogue, 100),
                clean_env.clone(),
            ),
            &gw_ok,
        )
        .unwrap_err();
    assert_eq!(
        err_gen.boundary(),
        FleetRejectionBoundary::LocalScopeMismatch
    );

    // 4. Forged 5/6 unsandboxed receipt rejected at LocalReceiptVerification!
    let err_forged = inst
        .verify_and_admit_discovery(
            &mk_disc(
                scope_from_snap(&fixtures.min_snap, gen_m0, 100),
                clean_env.clone(),
            ),
            &gw_forged,
        )
        .unwrap_err();
    assert_eq!(
        err_forged.boundary(),
        FleetRejectionBoundary::LocalReceiptVerification
    );

    // 5. Local budget exhaustion: 15 charged on attempt #4 above -> only 5 left < 15 needed!
    // Try distinct valid proof bytes -> rejected at CreditAllowanceExhausted BEFORE calling gateway!
    let mut alt_proof = fixtures.min_proof.clone();
    alt_proof.extend_from_slice(b"\n-- benign comment\n");
    clean_env = build_envelope_for_fixture(
        &fixtures.min_snap,
        &fixtures.min_cand,
        &alt_proof,
        fixtures.min_cost,
        None,
        None,
    );
    let calls_before = gw_ok.call_count();
    let err_budget = inst
        .verify_and_admit_discovery(
            &mk_disc(scope_from_snap(&fixtures.min_snap, gen_m0, 100), clean_env),
            &gw_ok,
        )
        .unwrap_err();
    assert_eq!(
        err_budget.boundary(),
        FleetRejectionBoundary::CreditAllowanceExhausted
    );
    assert_eq!(gw_ok.call_count(), calls_before);

    // 6. Non-loopback bind & client refused fail-closed!
    let non_loopback: SocketAddr = "192.0.2.10:9000".parse().unwrap();
    assert_eq!(
        WorkerTcpClient::new(non_loopback, "o", "w", sha256(b"x"))
            .unwrap_err()
            .boundary(),
        FleetRejectionBoundary::TransportFraming
    );

    // 7. Rebinding same worker_id to a different owner refused fail-closed!
    let mut coord = PrivateFleetCoordinator::open(
        FleetCoordinatorConfig {
            coordinator_id: "sec-coord".into(),
            max_active_leases: 4,
            default_lease_ttl_secs: 60,
            initial_global_allowance: FleetGlobalAllowance::new(500, 100).unwrap(),
            anti_dos: AntiDosConfig::default(),
            quarantine: QuarantineConfig::default(),
        },
        tmp.path().join("sec_coord_store"),
        tmp.path().join("sec_coord_q"),
        cas.root(),
    )
    .unwrap();
    coord
        .register_worker("owner-1", "shared-w", "secret-unique-00001")
        .unwrap();
    assert_eq!(
        coord
            .register_worker("owner-2", "shared-w", "secret-unique-00002")
            .unwrap_err()
            .boundary(),
        FleetRejectionBoundary::AuthenticationFailed
    );

    // 8. Corrupt persisted coordinator state (tampering reserved_compute_units) fails closed on reload!
    let state_file = tmp
        .path()
        .join("sec_coord_store")
        .join("fleet_coordinator_state.json");
    let raw = fs::read_to_string(&state_file).unwrap();
    let tampered = raw.replace(
        "\"reserved_compute_units\": 0",
        "\"reserved_compute_units\": 999",
    );
    assert_ne!(raw, tampered);
    fs::write(&state_file, tampered).unwrap();
    let reload_err = PrivateFleetCoordinator::open(
        FleetCoordinatorConfig {
            coordinator_id: "sec-coord".into(),
            max_active_leases: 4,
            default_lease_ttl_secs: 60,
            initial_global_allowance: FleetGlobalAllowance::new(500, 100).unwrap(),
            anti_dos: AntiDosConfig::default(),
            quarantine: QuarantineConfig::default(),
        },
        tmp.path().join("sec_coord_store"),
        tmp.path().join("sec_coord_q"),
        cas.root(),
    )
    .err()
    .expect("tampered coordinator allowance must fail closed on reload");
    assert_eq!(
        reload_err.boundary(),
        FleetRejectionBoundary::StorageIntegrity
    );
}

// ---------------------------------------------------------------------------
// Test 8: Regression — Atomic Rollback on Invalid Lease Bounds & Explicit Cursor DoS
// ---------------------------------------------------------------------------

#[test]
fn request_lease_atomic_rollback_on_invalid_bounds_and_explicit_high_range_cursor_isolation() {
    let tmp = TempDirGuard::create("au-m4-atomic-cursor").expect("tempdir");
    let fixtures = load_g4_fixtures();
    let gen_m0 = sha256(b"wrela.gen.m0.atomic-cursor");
    let cas_guard = tmp.path().join("unused_cas");
    let store_dir = tmp.path().join("coord_store");
    let q_dir = tmp.path().join("coord_q");

    let cfg = FleetCoordinatorConfig {
        coordinator_id: "atomic-coord".into(),
        max_active_leases: 16,
        default_lease_ttl_secs: 60,
        initial_global_allowance: FleetGlobalAllowance::new(1_000, 300).unwrap(),
        anti_dos: AntiDosConfig::default(),
        quarantine: QuarantineConfig::default(),
    };
    let mut coord = PrivateFleetCoordinator::open(cfg.clone(), &store_dir, &q_dir, &cas_guard)
        .expect("open coordinator");
    let c_rogue = coord
        .register_worker("owner-rogue", "worker-rogue", "atomic-rogue-secret-01")
        .unwrap();
    let c_honest = coord
        .register_worker("owner-honest", "worker-honest", "atomic-honest-secret-02")
        .unwrap();

    let scope = scope_from_snap(&fixtures.min_snap, gen_m0, 200);
    let allowance_before = coord.state().allowance;
    let seq_before = coord.state().next_lease_seq;
    let epoch_before = coord.state().next_fencing_epoch;

    // 1. Invalid range_width > MAX_LEASE_RANGE_SPAN and range_width == 0.
    for bad_width in [0u64, MAX_LEASE_RANGE_SPAN + 1] {
        let err = coord
            .issue_lease_at(
                LeaseIssueRequest {
                    owner_id: "owner-rogue".into(),
                    worker_id: "worker-rogue".into(),
                    credential_digest: c_rogue.credential_digest,
                    scope: scope.clone(),
                    range_width: bad_width,
                    explicit_range: None,
                    retry_of_lease_id: None,
                    seed: 1,
                    quota_reservation: std_reservation(100, 20, 1),
                    requested_ttl_secs: Some(60),
                },
                TEST_BASE_UNIX,
            )
            .expect_err("invalid range_width must fail closed");
        assert_eq!(err.boundary(), FleetRejectionBoundary::LeaseFormat);
        assert_eq!(
            coord.state().allowance,
            allowance_before,
            "zero FleetGlobalAllowance drift on invalid range_width={bad_width}"
        );
        assert_eq!(coord.state().next_lease_seq, seq_before);
        assert_eq!(coord.state().next_fencing_epoch, epoch_before);
    }

    // 2. Invalid explicit_range: (10,10), (10,5), (0, 1_000_001).
    for bad_range in [(10, 10), (10, 5), (0, MAX_LEASE_RANGE_SPAN + 1)] {
        let err = coord
            .issue_lease_at(
                LeaseIssueRequest {
                    owner_id: "owner-rogue".into(),
                    worker_id: "worker-rogue".into(),
                    credential_digest: c_rogue.credential_digest,
                    scope: scope.clone(),
                    range_width: 100,
                    explicit_range: Some(bad_range),
                    retry_of_lease_id: None,
                    seed: 2,
                    quota_reservation: std_reservation(100, 20, 1),
                    requested_ttl_secs: Some(60),
                },
                TEST_BASE_UNIX,
            )
            .expect_err("invalid explicit_range must fail closed");
        assert_eq!(err.boundary(), FleetRejectionBoundary::LeaseFormat);
        assert_eq!(
            coord.state().allowance,
            allowance_before,
            "zero FleetGlobalAllowance drift on invalid explicit_range={bad_range:?}"
        );
        assert!(coord.state().leases.is_empty());
    }

    // Clean coordinator reload after rejected invalid requests!
    drop(coord);
    let mut reloaded = PrivateFleetCoordinator::open(cfg.clone(), &store_dir, &q_dir, &cas_guard)
        .expect("coordinator must reload cleanly with zero allowance drift");
    assert_eq!(reloaded.state().allowance, allowance_before);

    // 3. Explicit high-range cursor DoS: (u64::MAX - 1, u64::MAX) MUST NOT poison cursor!
    let high_lease = reloaded
        .issue_lease_at(
            LeaseIssueRequest {
                owner_id: "owner-rogue".into(),
                worker_id: "worker-rogue".into(),
                credential_digest: c_rogue.credential_digest,
                scope: scope.clone(),
                range_width: 1,
                explicit_range: Some((u64::MAX - 1, u64::MAX)),
                retry_of_lease_id: None,
                seed: 3,
                quota_reservation: std_reservation(50, 10, 1),
                requested_ttl_secs: Some(60),
            },
            TEST_BASE_UNIX,
        )
        .expect("valid explicit high range succeeds without jumping cursor");
    assert_eq!(
        (high_lease.range_start, high_lease.range_end),
        (u64::MAX - 1, u64::MAX)
    );

    // Also place an active explicit island at [1000, 2000) to verify clean interval skipping!
    let island = reloaded
        .issue_lease_at(
            LeaseIssueRequest {
                owner_id: "owner-rogue".into(),
                worker_id: "worker-rogue".into(),
                credential_digest: c_rogue.credential_digest,
                scope: scope.clone(),
                range_width: 1_000,
                explicit_range: Some((1_000, 2_000)),
                retry_of_lease_id: None,
                seed: 4,
                quota_reservation: std_reservation(50, 10, 1),
                requested_ttl_secs: Some(60),
            },
            TEST_BASE_UNIX,
        )
        .unwrap();
    assert_eq!((island.range_start, island.range_end), (1_000, 2_000));

    // Honest workers auto-partition cleanly starting at 0 and skipping the active island!
    let h1 = reloaded
        .issue_lease_at(
            LeaseIssueRequest {
                owner_id: "owner-honest".into(),
                worker_id: "worker-honest".into(),
                credential_digest: c_honest.credential_digest,
                scope: scope.clone(),
                range_width: 1_000,
                explicit_range: None,
                retry_of_lease_id: None,
                seed: 10,
                quota_reservation: std_reservation(50, 10, 1),
                requested_ttl_secs: Some(60),
            },
            TEST_BASE_UNIX,
        )
        .expect("auto-partitioning after u64::MAX explicit range must not overflow");
    assert_eq!((h1.range_start, h1.range_end), (0, 1_000));

    let h2 = reloaded
        .issue_lease_at(
            LeaseIssueRequest {
                owner_id: "owner-honest".into(),
                worker_id: "worker-honest".into(),
                credential_digest: c_honest.credential_digest,
                scope,
                range_width: 1_000,
                explicit_range: None,
                retry_of_lease_id: None,
                seed: 11,
                quota_reservation: std_reservation(50, 10, 1),
                requested_ttl_secs: Some(60),
            },
            TEST_BASE_UNIX,
        )
        .expect("auto-partitioning must cleanly skip active explicit interval [1000,2000)");
    assert_eq!((h2.range_start, h2.range_end), (2_000, 3_000));
}

// ---------------------------------------------------------------------------
// Test 9: Regression — request_lease Quota/Rate Starvation & retry_of_lease_id Hijacking
// ---------------------------------------------------------------------------

#[test]
fn request_lease_quota_isolation_and_cross_owner_cross_scope_retry_hijack_blocked() {
    let tmp = TempDirGuard::create("au-m4-quota-retry").expect("tempdir");
    let fixtures = load_g4_fixtures();
    let gen_m0 = sha256(b"wrela.gen.m0.quota-retry");
    let cas_guard = tmp.path().join("unused_cas");

    let anti_dos_cfg = AntiDosConfig {
        rate_window_secs: 60,
        owner_max_requests_per_window: 10,
        worker_max_requests_per_window: 6,
        max_active_leases_per_owner: 3,
        max_active_leases_per_worker: 2,
        max_reserved_compute_units_per_owner: 300,
        max_reserved_compute_units_per_worker: 150,
        ..AntiDosConfig::default()
    };
    let mut coord = PrivateFleetCoordinator::open(
        FleetCoordinatorConfig {
            coordinator_id: "quota-coord".into(),
            max_active_leases: 16,
            default_lease_ttl_secs: 30,
            initial_global_allowance: FleetGlobalAllowance::new(2_000, 500).unwrap(),
            anti_dos: anti_dos_cfg,
            quarantine: QuarantineConfig::default(),
        },
        tmp.path().join("coord_store"),
        tmp.path().join("coord_q"),
        &cas_guard,
    )
    .unwrap();

    let c_rogue = coord
        .register_worker("owner-rogue", "worker-rogue", "quota-rogue-secret-01")
        .unwrap();
    let c_honest = coord
        .register_worker("owner-honest", "worker-honest", "quota-honest-secret-02")
        .unwrap();

    let scope_min = scope_from_snap(&fixtures.min_snap, gen_m0, 200);
    let scope_seats = scope_from_snap(&fixtures.seats_snap, gen_m0, 200);

    // 1. Rogue hits per-worker reserved compute cap (150), active lease cap (2), and rate limit (6).
    let _r1 = coord
        .issue_lease_at(
            LeaseIssueRequest {
                owner_id: "owner-rogue".into(),
                worker_id: "worker-rogue".into(),
                credential_digest: c_rogue.credential_digest,
                scope: scope_min.clone(),
                range_width: 500,
                explicit_range: None,
                retry_of_lease_id: None,
                seed: 1,
                quota_reservation: std_reservation(100, 20, 1),
                requested_ttl_secs: Some(30),
            },
            TEST_BASE_UNIX,
        )
        .unwrap();
    // Second lease asking for 100 more exceeds per-worker reserved compute cap 150!
    let cap_err = coord
        .issue_lease_at(
            LeaseIssueRequest {
                owner_id: "owner-rogue".into(),
                worker_id: "worker-rogue".into(),
                credential_digest: c_rogue.credential_digest,
                scope: scope_min.clone(),
                range_width: 500,
                explicit_range: None,
                retry_of_lease_id: None,
                seed: 2,
                quota_reservation: std_reservation(100, 20, 1),
                requested_ttl_secs: Some(30),
            },
            TEST_BASE_UNIX,
        )
        .expect_err("must enforce per-worker reserved compute cap");
    assert_eq!(
        cap_err.boundary(),
        FleetRejectionBoundary::CreditAllowanceExhausted
    );

    // Smaller 50-unit lease fits compute cap (150) -> now rogue has 2 active leases (cap=2).
    let _r2 = coord
        .issue_lease_at(
            LeaseIssueRequest {
                owner_id: "owner-rogue".into(),
                worker_id: "worker-rogue".into(),
                credential_digest: c_rogue.credential_digest,
                scope: scope_min.clone(),
                range_width: 500,
                explicit_range: None,
                retry_of_lease_id: None,
                seed: 3,
                quota_reservation: std_reservation(50, 10, 1),
                requested_ttl_secs: Some(30),
            },
            TEST_BASE_UNIX,
        )
        .unwrap();
    // Third active lease hits per-worker active lease cap (2)!
    let active_err = coord
        .issue_lease_at(
            LeaseIssueRequest {
                owner_id: "owner-rogue".into(),
                worker_id: "worker-rogue".into(),
                credential_digest: c_rogue.credential_digest,
                scope: scope_min.clone(),
                range_width: 500,
                explicit_range: None,
                retry_of_lease_id: None,
                seed: 4,
                quota_reservation: std_reservation(10, 5, 1),
                requested_ttl_secs: Some(30),
            },
            TEST_BASE_UNIX,
        )
        .expect_err("must enforce per-worker active lease cap");
    assert_eq!(
        active_err.boundary(),
        FleetRejectionBoundary::CreditAllowanceExhausted
    );

    // Continue flooding request_lease until rogue hits PreWorkRateLimit!
    let mut hit_rate = false;
    for s in 5..12u64 {
        let err = coord
            .issue_lease_at(
                LeaseIssueRequest {
                    owner_id: "owner-rogue".into(),
                    worker_id: "worker-rogue".into(),
                    credential_digest: c_rogue.credential_digest,
                    scope: scope_min.clone(),
                    range_width: 500,
                    explicit_range: None,
                    retry_of_lease_id: None,
                    seed: s,
                    quota_reservation: std_reservation(10, 5, 1),
                    requested_ttl_secs: Some(30),
                },
                TEST_BASE_UNIX,
            )
            .unwrap_err();
        if err.boundary() == FleetRejectionBoundary::PreWorkRateLimit {
            hit_rate = true;
            break;
        }
    }
    assert!(
        hit_rate,
        "request_lease flood must trigger PreWorkRateLimit"
    );
    let rogue_q = coord
        .state()
        .anti_dos
        .worker_snapshot("worker-rogue")
        .unwrap();
    assert!(rogue_q.rejected_attempts >= 4);
    assert!(rogue_q.penalty_credits_charged >= rogue_q.rejected_attempts * 5);

    // Meanwhile unrelated honest worker acquires a lease cleanly with ZERO starvation!
    let honest_lease = coord
        .issue_lease_at(
            LeaseIssueRequest {
                owner_id: "owner-honest".into(),
                worker_id: "worker-honest".into(),
                credential_digest: c_honest.credential_digest,
                scope: scope_min.clone(),
                range_width: 1_000,
                explicit_range: None,
                retry_of_lease_id: None,
                seed: 100,
                quota_reservation: std_reservation(100, 20, 2),
                requested_ttl_secs: Some(30),
            },
            TEST_BASE_UNIX,
        )
        .expect("honest worker must not be starved by rogue request_lease flood");

    // 2. Expire honest_lease (advance clock +61s so rate window also resets) and test retry hijacking!
    let t_after = TEST_BASE_UNIX + 61;
    let _ = coord.reconcile_expired_at(t_after).unwrap();

    // 2a. Cross-owner hijack: owner-rogue tries to retry owner-honest's timed-out lease!
    let cross_owner_err = coord
        .issue_lease_at(
            LeaseIssueRequest {
                owner_id: "owner-rogue".into(),
                worker_id: "worker-rogue".into(),
                credential_digest: c_rogue.credential_digest,
                scope: scope_min.clone(),
                range_width: 1_000,
                explicit_range: None,
                retry_of_lease_id: Some(honest_lease.lease_id.clone()),
                seed: 200,
                quota_reservation: std_reservation(100, 20, 1),
                requested_ttl_secs: Some(30),
            },
            t_after,
        )
        .expect_err("cross-owner retry_of_lease_id hijack must fail closed");
    assert_eq!(
        cross_owner_err.boundary(),
        FleetRejectionBoundary::AuthenticationFailed
    );

    // 2b. Cross-scope hijack: owner-honest tries to retry with seats_bitset instead of min_u64!
    let cross_scope_err = coord
        .issue_lease_at(
            LeaseIssueRequest {
                owner_id: "owner-honest".into(),
                worker_id: "worker-honest".into(),
                credential_digest: c_honest.credential_digest,
                scope: scope_seats,
                range_width: 1_000,
                explicit_range: None,
                retry_of_lease_id: Some(honest_lease.lease_id.clone()),
                seed: 201,
                quota_reservation: std_reservation(100, 20, 1),
                requested_ttl_secs: Some(30),
            },
            t_after,
        )
        .expect_err("cross-scope retry_of_lease_id must fail closed");
    assert_eq!(
        cross_scope_err.boundary(),
        FleetRejectionBoundary::LocalScopeMismatch
    );

    // 2c. Mismatched explicit_range on retry must fail closed!
    let bad_range_err = coord
        .issue_lease_at(
            LeaseIssueRequest {
                owner_id: "owner-honest".into(),
                worker_id: "worker-honest".into(),
                credential_digest: c_honest.credential_digest,
                scope: scope_min.clone(),
                range_width: 1_000,
                explicit_range: Some((
                    honest_lease.range_start + 500,
                    honest_lease.range_end + 500,
                )),
                retry_of_lease_id: Some(honest_lease.lease_id.clone()),
                seed: 202,
                quota_reservation: std_reservation(100, 20, 1),
                requested_ttl_secs: Some(30),
            },
            t_after,
        )
        .expect_err("retry with mismatched explicit_range must fail closed");
    assert_eq!(
        bad_range_err.boundary(),
        FleetRejectionBoundary::LeaseFormat
    );

    // 2d. Legitimate matching owner + scope + range retry STILL succeeds!
    let ok_retry = coord
        .issue_lease_at(
            LeaseIssueRequest {
                owner_id: "owner-honest".into(),
                worker_id: "worker-honest".into(),
                credential_digest: c_honest.credential_digest,
                scope: scope_min,
                range_width: 1_000,
                explicit_range: Some((honest_lease.range_start, honest_lease.range_end)),
                retry_of_lease_id: Some(honest_lease.lease_id.clone()),
                seed: 203,
                quota_reservation: std_reservation(100, 20, 1),
                requested_ttl_secs: Some(30),
            },
            t_after,
        )
        .expect("matching owner/scope/range retry must succeed");
    assert_eq!(
        (ok_retry.range_start, ok_retry.range_end),
        (honest_lease.range_start, honest_lease.range_end)
    );
}

// ---------------------------------------------------------------------------
// Test 10: Regression — Live WFL1 HMAC Wire Replay, Skew & Static-Bearer Rejection
// ---------------------------------------------------------------------------

#[test]
fn wfl1_captured_frame_replay_skew_and_static_bearer_rejected_fail_closed() {
    let tmp = TempDirGuard::create("au-m4-wfl1-replay").expect("tempdir");
    let fixtures = load_g4_fixtures();
    let gen_m0 = sha256(b"wrela.gen.m0.replay");
    let cas_guard = tmp.path().join("unused_cas");

    let mut coord = PrivateFleetCoordinator::open(
        FleetCoordinatorConfig {
            coordinator_id: "replay-coord".into(),
            max_active_leases: 8,
            default_lease_ttl_secs: 60,
            initial_global_allowance: FleetGlobalAllowance::new(1_000, 200).unwrap(),
            anti_dos: AntiDosConfig::default(),
            quarantine: QuarantineConfig::default(),
        },
        tmp.path().join("coord_store"),
        tmp.path().join("coord_q"),
        &cas_guard,
    )
    .unwrap();
    let cred = coord
        .register_worker("owner-a", "worker-1", "replay-test-secret-0001")
        .unwrap();
    let server =
        FleetTcpServer::start(coord, "127.0.0.1:0".parse().unwrap(), TEST_BASE_UNIX, None).unwrap();
    let addr = server.local_addr();
    let client = WorkerTcpClient::new(addr, "owner-a", "worker-1", cred.credential_digest).unwrap();

    let scope = scope_from_snap(&fixtures.min_snap, gen_m0, 200);
    let req = LeaseIssueRequest {
        owner_id: "owner-a".into(),
        worker_id: "worker-1".into(),
        credential_digest: cred.credential_digest,
        scope,
        range_width: 500,
        explicit_range: None,
        retry_of_lease_id: None,
        seed: 77,
        quota_reservation: std_reservation(100, 20, 1),
        requested_ttl_secs: Some(60),
    };
    let req_body = req.to_json().to_canonical_string().into_bytes();

    // Build and capture a live valid WFL1 request_lease frame!
    let captured_frame = client
        .build_signed_wfl1_frame("request_lease", &req_body)
        .unwrap();
    let cred_hex = cred.credential_digest.to_hex();
    assert!(
        !String::from_utf8_lossy(&captured_frame).contains(&cred_hex),
        "raw credential_digest must NEVER appear in plaintext on the WFL1 wire"
    );

    // 1. First delivery succeeds and issues 1 lease.
    let resp1 = client.send_raw_wire_bytes(&captured_frame).unwrap();
    check_rpc_ok(&resp1).expect("first delivery of valid WFL1 frame must succeed");
    let st_after_first = client.status().unwrap();
    assert_eq!(st_after_first.active_leases, 1);
    assert_eq!(st_after_first.allowance.reserved_compute_units, 100);

    // 2. Live replay of the EXACT captured WFL1 request_lease frame fails closed at AuthenticationFailed!
    let resp_replay = client.send_raw_wire_bytes(&captured_frame).unwrap();
    let replay_err =
        check_rpc_ok(&resp_replay).expect_err("replayed WFL1 frame must be rejected fail-closed");
    assert_eq!(
        replay_err.boundary(),
        FleetRejectionBoundary::AuthenticationFailed
    );
    let st_after_replay = client.status().unwrap();
    assert_eq!(
        st_after_replay.active_leases, 1,
        "replayed frame must issue 0 new leases"
    );
    assert_eq!(
        st_after_replay.allowance.reserved_compute_units, 100,
        "replayed frame must reserve 0 extra credits"
    );
    // Passive replay must NOT penalize the honest worker's quota!
    assert_eq!(
        server
            .coordinator()
            .lock()
            .unwrap()
            .state()
            .anti_dos
            .worker_snapshot("worker-1")
            .unwrap()
            .rejected_attempts,
        0
    );

    // 3. Stale timestamp outside skew window fails closed at AuthenticationFailed!
    let stale_frame = client
        .build_signed_wfl1_frame_at("request_lease", &req_body, "stale-nonce-1", 1_000_000)
        .unwrap();
    let resp_stale = client.send_raw_wire_bytes(&stale_frame).unwrap();
    assert_eq!(
        check_rpc_ok(&resp_stale).unwrap_err().boundary(),
        FleetRejectionBoundary::AuthenticationFailed
    );

    // 4. Legacy static bearer credential_digest in WFL1 header fails closed at AuthenticationFailed!
    let legacy_header = JsonValue::object(vec![
        ("op", JsonValue::from("status")),
        ("owner_id", JsonValue::from("owner-a")),
        ("worker_id", JsonValue::from("worker-1")),
        (
            "credential_digest",
            JsonValue::Str(cred.credential_digest.to_hex()),
        ),
    ])
    .to_canonical_string()
    .into_bytes();
    let mut legacy_frame = Vec::new();
    legacy_frame.extend_from_slice(&FLEET_WIRE_MAGIC);
    legacy_frame.extend_from_slice(&(legacy_header.len() as u32).to_be_bytes());
    legacy_frame.extend_from_slice(&(2u32).to_be_bytes());
    legacy_frame.extend_from_slice(&legacy_header);
    legacy_frame.extend_from_slice(b"{}");
    let resp_legacy = client.send_raw_wire_bytes(&legacy_frame).unwrap();
    assert_eq!(
        check_rpc_ok(&resp_legacy).unwrap_err().boundary(),
        FleetRejectionBoundary::AuthenticationFailed
    );

    // 5. Tampered body byte after valid header MAC fails body_sha256 check at AuthenticationFailed!
    let mut tampered_frame = client.build_signed_wfl1_frame("status", b"{}").unwrap();
    let last_idx = tampered_frame.len() - 1;
    tampered_frame[last_idx] = b' ';
    let resp_tampered = client.send_raw_wire_bytes(&tampered_frame).unwrap();
    assert_eq!(
        check_rpc_ok(&resp_tampered).unwrap_err().boundary(),
        FleetRejectionBoundary::AuthenticationFailed
    );

    server.shutdown();
}

// ---------------------------------------------------------------------------
// Test 11: Regression — Slowloris Drip-Feed Deadline, Slot Caps & Malformed/Poll Flood Charging
// ---------------------------------------------------------------------------

#[test]
fn tcp_slowloris_deadline_slot_isolation_and_malformed_body_poll_flood_charging() {
    let tmp = TempDirGuard::create("au-m4-slowloris").expect("tempdir");
    let cas_guard = tmp.path().join("unused_cas");

    let anti_dos_cfg = AntiDosConfig {
        rate_window_secs: 60,
        owner_max_requests_per_window: 12,
        worker_max_requests_per_window: 10,
        ..AntiDosConfig::default()
    };
    let mut coord = PrivateFleetCoordinator::open(
        FleetCoordinatorConfig {
            coordinator_id: "slow-coord".into(),
            max_active_leases: 8,
            default_lease_ttl_secs: 60,
            initial_global_allowance: FleetGlobalAllowance::new(1_000, 200).unwrap(),
            anti_dos: anti_dos_cfg,
            quarantine: QuarantineConfig::default(),
        },
        tmp.path().join("coord_store"),
        tmp.path().join("coord_q"),
        &cas_guard,
    )
    .unwrap();
    let c_rogue = coord
        .register_worker("owner-rogue", "worker-rogue", "slow-rogue-secret-01")
        .unwrap();
    let c_honest = coord
        .register_worker("owner-honest", "worker-honest", "slow-honest-secret-02")
        .unwrap();

    // Use tight wall-clock deadlines (300ms pre-auth, 450ms body) to verify fast deterministic eviction!
    let server = FleetTcpServer::start_with_deadlines(
        coord,
        "127.0.0.1:0".parse().unwrap(),
        TEST_BASE_UNIX,
        None,
        Duration::from_millis(300),
        Duration::from_millis(450),
    )
    .unwrap();
    let addr = server.local_addr();

    // 1. Pre-auth slowloris drip-feed: 1 byte every 80ms across 12 bytes (960ms > 300ms total deadline)
    //    must be evicted decisively well before completing the 12-byte prefix!
    let t0 = Instant::now();
    let mut slow_stream = TcpStream::connect_timeout(&addr, Duration::from_secs(2)).unwrap();
    let _ = slow_stream.set_read_timeout(Some(Duration::from_secs(2)));
    let mut drip_cut = false;
    for &b in b"WFL1\x00\x00\x00\x10\x00\x00\x00\x02" {
        if slow_stream.write_all(&[b]).is_err() {
            drip_cut = true;
            break;
        }
        let _ = slow_stream.flush();
        thread::sleep(Duration::from_millis(80));
        if t0.elapsed() > Duration::from_millis(700) {
            break;
        }
    }
    let mut resp_buf = Vec::new();
    let _ = slow_stream.read_to_end(&mut resp_buf);
    let elapsed = t0.elapsed();
    assert!(
        elapsed < Duration::from_secs(2),
        "slowloris connection must terminate within bounded total deadline (took {elapsed:?})"
    );
    assert!(
        drip_cut || !resp_buf.is_empty(),
        "server must cut or reject slowloris drip-feed peer"
    );
    drop(slow_stream);

    // 2. Per-worker concurrent TCP slot isolation: rogue holding MAX_PER_WORKER_TCP_CONNECTIONS
    //    slow-body connections cannot starve honest worker, and rogue's excess connection is rejected!
    let rogue = WorkerTcpClient::new(
        addr,
        "owner-rogue",
        "worker-rogue",
        c_rogue.credential_digest,
    )
    .unwrap();
    let honest = WorkerTcpClient::new(
        addr,
        "owner-honest",
        "worker-honest",
        c_honest.credential_digest,
    )
    .unwrap();

    let mut held_streams = Vec::new();
    for _ in 0..MAX_PER_WORKER_TCP_CONNECTIONS {
        // Send authenticated header declaring a 100-byte body, then stall without sending body!
        let full = rogue
            .build_signed_wfl1_frame("status", &[b' '; 100])
            .unwrap();
        let header_only = &full[..full.len() - 100];
        let mut s = TcpStream::connect_timeout(&addr, Duration::from_secs(2)).unwrap();
        s.write_all(header_only).unwrap();
        s.flush().unwrap();
        held_streams.push(s);
    }
    thread::sleep(Duration::from_millis(40));
    // Honest worker still completes status() immediately despite rogue saturating its per-worker slots!
    assert!(honest.status().is_ok());
    // Rogue's 5th concurrent connection hits per-worker TCP slot cap (PreWorkRateLimit)!
    let slot_err = rogue
        .status()
        .expect_err("rogue exceeding MAX_PER_WORKER_TCP_CONNECTIONS must fail closed");
    assert_eq!(
        slot_err.boundary(),
        FleetRejectionBoundary::PreWorkRateLimit
    );
    // Wait for slow body deadline to evict rogue's stalled sockets & charge rogue!
    thread::sleep(Duration::from_millis(550));
    drop(held_streams);

    // Wait briefly for server threads to release slots.
    let wait_start = Instant::now();
    while server.active_tcp_connections() > 0 && wait_start.elapsed() < Duration::from_secs(2) {
        thread::sleep(Duration::from_millis(10));
    }
    assert_eq!(
        server.active_tcp_connections(),
        0,
        "all evicted slowloris TCP slots must be cleanly released"
    );

    // 3. Authenticated malformed-body / non-UTF8 / flat comma-bomb / unknown-op / poll_discoveries flood charging!
    // Advance clock +61s for a clean rate window to test every single charging path explicitly.
    server.set_clock_unix(TEST_BASE_UNIX + 61);
    let rej_before = server
        .coordinator()
        .lock()
        .unwrap()
        .state()
        .anti_dos
        .worker_snapshot("worker-rogue")
        .map_or(0, |w| w.rejected_attempts);

    // 3a. Non-UTF8 body -> TransportFraming + charged!
    let r_utf8 = rogue
        .send_raw_framed("status", &[0xff, 0xfe, 0xfd])
        .unwrap();
    assert_eq!(
        check_rpc_ok(&r_utf8).unwrap_err().boundary(),
        FleetRejectionBoundary::TransportFraming
    );
    // 3b. Malformed JSON body -> TransportFraming + charged!
    let r_json = rogue.send_raw_framed("status", b"{bad json").unwrap();
    assert_eq!(
        check_rpc_ok(&r_json).unwrap_err().boundary(),
        FleetRejectionBoundary::TransportFraming
    );
    // 3c. Unknown op -> TransportFraming + charged!
    let r_op = rogue.send_raw_framed("nonexistent_op", b"{}").unwrap();
    assert_eq!(
        check_rpc_ok(&r_op).unwrap_err().boundary(),
        FleetRejectionBoundary::TransportFraming
    );
    // 3d. Flat comma/element bomb (5000 elements, depth=1) caught BEFORE parse_json!
    let mut flat_bomb = String::from("[0");
    for _ in 0..5_000 {
        flat_bomb.push_str(",0");
    }
    flat_bomb.push(']');
    assert_eq!(
        precheck_raw_json_bounds(flat_bomb.as_bytes(), 256 * 1024, 64)
            .unwrap_err()
            .boundary(),
        FleetRejectionBoundary::PreWorkComplexityLimit
    );
    let r_flat = rogue
        .send_raw_framed("submit_result", flat_bomb.as_bytes())
        .unwrap();
    assert_eq!(
        check_rpc_ok(&r_flat).unwrap_err().boundary(),
        FleetRejectionBoundary::PreWorkComplexityLimit
    );

    let rej_after_malformed = server
        .coordinator()
        .lock()
        .unwrap()
        .state()
        .anti_dos
        .worker_snapshot("worker-rogue")
        .unwrap()
        .rejected_attempts;
    assert_eq!(
        rej_after_malformed,
        rej_before + 4,
        "non-UTF8, malformed JSON, unknown op, and flat JSON bomb must each be charged"
    );

    // 3e. poll_discoveries flood hits PreWorkRateLimit BEFORE parsing body and charges offender!
    let mut poll_rate_limited = false;
    for _ in 0..12 {
        match rogue.poll_discoveries(None, 1024 * 1024) {
            Ok(_) => {}
            Err(e) => {
                assert_eq!(e.boundary(), FleetRejectionBoundary::PreWorkRateLimit);
                poll_rate_limited = true;
                break;
            }
        }
    }
    assert!(
        poll_rate_limited,
        "poll_discoveries flood must hit PreWorkRateLimit"
    );

    server.shutdown();
}

// ---------------------------------------------------------------------------
// Test 12: Regression — Scope Mismatch Rejected BEFORE Quarantine, Accepted Count & Global Pool
// ---------------------------------------------------------------------------

#[test]
fn scope_mismatch_rejected_before_quarantine_and_global_credit_pool() {
    let tmp = TempDirGuard::create("au-m4-scope-before-q").expect("tempdir");
    let fixtures = load_g4_fixtures();
    let gen_m0 = sha256(b"wrela.gen.m0.scope-before-q");
    let cas_guard = tmp.path().join("unused_cas");

    let mut coord = PrivateFleetCoordinator::open(
        FleetCoordinatorConfig {
            coordinator_id: "scope-q-coord".into(),
            max_active_leases: 8,
            default_lease_ttl_secs: 60,
            initial_global_allowance: FleetGlobalAllowance::new(1_000, 200).unwrap(),
            anti_dos: AntiDosConfig::default(),
            quarantine: QuarantineConfig::default(),
        },
        tmp.path().join("coord_store"),
        tmp.path().join("coord_q"),
        &cas_guard,
    )
    .unwrap();
    let cred = coord
        .register_worker("owner-a", "worker-1", "scope-q-secret-0001")
        .unwrap();

    // Acquire lease scoped to seats_bitset!
    let scope_seats = scope_from_snap(&fixtures.seats_snap, gen_m0, 200);
    let lease = coord
        .issue_lease_at(
            LeaseIssueRequest {
                owner_id: "owner-a".into(),
                worker_id: "worker-1".into(),
                credential_digest: cred.credential_digest,
                scope: scope_seats,
                range_width: 500,
                explicit_range: None,
                retry_of_lease_id: None,
                seed: 55,
                quota_reservation: std_reservation(100, 25, 1),
                requested_ttl_secs: Some(60),
            },
            TEST_BASE_UNIX,
        )
        .unwrap();

    let (q_files_before, _) = coord.quarantine_store().usage_counts().unwrap();
    assert_eq!(q_files_before, 0);
    let pool_avail_before = coord
        .state()
        .anti_dos
        .global_available_verification_credits();

    // Submit a proposal for min_u64 against the seats_bitset lease!
    let wrong_env = build_envelope_for_fixture(
        &fixtures.min_snap,
        &fixtures.min_cand,
        &fixtures.min_proof,
        fixtures.min_cost,
        Some("worker-1"),
        Some("wrong-scope"),
    );
    let err = coord
        .submit_result_at(
            FleetProposalSubmission {
                lease_id: lease.lease_id.clone(),
                fencing_epoch: lease.fencing_epoch,
                owner_id: "owner-a".into(),
                worker_id: "worker-1".into(),
                credential_digest: cred.credential_digest,
                actual_compute_units: 20,
                actual_verification_credits: 10,
                envelope: Some(wrong_env),
            },
            4096,
            TEST_BASE_UNIX + 1,
        )
        .expect_err("scope-mismatched submission must fail closed");
    assert_eq!(err.boundary(), FleetRejectionBoundary::LocalScopeMismatch);

    // Must write 0 files to QuarantineStore, leave accepted_attempts == 0, and leave
    // global_verification_credit_pool completely untouched!
    let (q_files_after, _) = coord.quarantine_store().usage_counts().unwrap();
    assert_eq!(
        q_files_after, 0,
        "scope-mismatched submission must write 0 files to QuarantineStore"
    );
    let w_snap = coord.state().anti_dos.worker_snapshot("worker-1").unwrap();
    assert_eq!(
        w_snap.accepted_attempts, 0,
        "scope-mismatched submission must not increment accepted_attempts"
    );
    assert_eq!(w_snap.rejected_attempts, 1);
    assert_eq!(
        coord
            .state()
            .anti_dos
            .global_available_verification_credits(),
        pool_avail_before,
        "scope-mismatched submission must leave global_verification_credit_pool untouched"
    );
    assert_eq!(coord.state().dedup_index.len(), 0);
}

// ---------------------------------------------------------------------------
// Test 13: Regression — Persisted State Tamper Detection & Polish Enforcement
// ---------------------------------------------------------------------------

#[test]
fn persisted_state_tamper_detection_and_local_reservation_privacy_tightening() {
    let tmp = TempDirGuard::create("au-m4-tamper-polish").expect("tempdir");
    let fixtures = load_g4_fixtures();
    let gen_m0 = sha256(b"wrela.gen.m0.tamper");
    let cas_guard = tmp.path().join("unused_cas");

    let cfg = FleetCoordinatorConfig {
        coordinator_id: "tamper-coord".into(),
        max_active_leases: 8,
        default_lease_ttl_secs: 30,
        initial_global_allowance: FleetGlobalAllowance::new(1_000, 200).unwrap(),
        anti_dos: AntiDosConfig::default(),
        quarantine: QuarantineConfig::default(),
    };
    let store_dir = tmp.path().join("coord_store");
    let q_dir = tmp.path().join("coord_q");
    let mut coord =
        PrivateFleetCoordinator::open(cfg.clone(), &store_dir, &q_dir, &cas_guard).unwrap();
    let cred = coord
        .register_worker("owner-a", "worker-1", "tamper-worker-secret-01")
        .unwrap();
    let scope = scope_from_snap(&fixtures.min_snap, gen_m0, 200);

    // Issue lease 1 and settle cleanly (charging 40 compute, 10 verif).
    let l1 = coord
        .issue_lease_at(
            LeaseIssueRequest {
                owner_id: "owner-a".into(),
                worker_id: "worker-1".into(),
                credential_digest: cred.credential_digest,
                scope: scope.clone(),
                range_width: 500,
                explicit_range: None,
                retry_of_lease_id: None,
                seed: 1,
                quota_reservation: CreditReservation {
                    compute_units: 100,
                    verification_credits: 25,
                    max_wall_ms: 500,
                    max_memory_kib: 8_192,
                    max_output_bytes: 1_048_576,
                    max_retries: 1,
                },
                requested_ttl_secs: Some(30),
            },
            TEST_BASE_UNIX,
        )
        .unwrap();

    // Polish check: submit_result_at enforces lease CreditReservation::{max_wall_ms, max_memory_kib, max_output_bytes}!
    let mut over_mem_env = build_envelope_for_fixture(
        &fixtures.min_snap,
        &fixtures.min_cand,
        &fixtures.min_proof,
        fixtures.min_cost,
        Some("worker-1"),
        Some("over-mem"),
    );
    over_mem_env.complexity.estimated_memory_kib = 16_384; // > lease max_memory_kib (8192)
    let mem_err = coord
        .submit_result_at(
            FleetProposalSubmission {
                lease_id: l1.lease_id.clone(),
                fencing_epoch: l1.fencing_epoch,
                owner_id: "owner-a".into(),
                worker_id: "worker-1".into(),
                credential_digest: cred.credential_digest,
                actual_compute_units: 40,
                actual_verification_credits: 10,
                envelope: Some(over_mem_env),
            },
            4096,
            TEST_BASE_UNIX + 1,
        )
        .expect_err("must enforce lease quota_reservation.max_memory_kib");
    assert_eq!(
        mem_err.boundary(),
        FleetRejectionBoundary::PreWorkComplexityLimit
    );

    // Settle l1 cleanly (empty result).
    coord
        .submit_result_at(
            FleetProposalSubmission {
                lease_id: l1.lease_id.clone(),
                fencing_epoch: l1.fencing_epoch,
                owner_id: "owner-a".into(),
                worker_id: "worker-1".into(),
                credential_digest: cred.credential_digest,
                actual_compute_units: 40,
                actual_verification_credits: 10,
                envelope: None,
            },
            512,
            TEST_BASE_UNIX + 2,
        )
        .unwrap();

    // Issue two active leases l2 [500, 1000) and l3 [1000, 1500).
    let l2 = coord
        .issue_lease_at(
            LeaseIssueRequest {
                owner_id: "owner-a".into(),
                worker_id: "worker-1".into(),
                credential_digest: cred.credential_digest,
                scope: scope.clone(),
                range_width: 500,
                explicit_range: None,
                retry_of_lease_id: None,
                seed: 2,
                quota_reservation: std_reservation(100, 25, 1),
                requested_ttl_secs: Some(30),
            },
            TEST_BASE_UNIX + 3,
        )
        .unwrap();
    let l3 = coord
        .issue_lease_at(
            LeaseIssueRequest {
                owner_id: "owner-a".into(),
                worker_id: "worker-1".into(),
                credential_digest: cred.credential_digest,
                scope: scope.clone(),
                range_width: 500,
                explicit_range: None,
                retry_of_lease_id: None,
                seed: 3,
                quota_reservation: std_reservation(100, 25, 1),
                requested_ttl_secs: Some(30),
            },
            TEST_BASE_UNIX + 3,
        )
        .unwrap();
    drop(coord);

    let state_file = store_dir.join("fleet_coordinator_state.json");
    let baseline_raw = fs::read_to_string(&state_file).unwrap();

    // 1. Tamper charged_compute_units rollback (40 -> 0) -> StorageIntegrity!
    let t_charged = baseline_raw.replace(
        "\"charged_compute_units\": 40",
        "\"charged_compute_units\": 0",
    );
    assert_ne!(t_charged, baseline_raw);
    fs::write(&state_file, &t_charged).unwrap();
    assert_eq!(
        PrivateFleetCoordinator::open(cfg.clone(), &store_dir, &q_dir, &cas_guard)
            .err()
            .expect("charged_compute_units rollback must fail closed")
            .boundary(),
        FleetRejectionBoundary::StorageIntegrity
    );

    // 2. Tamper next_fencing_epoch regression (4 -> 3 == max lease epoch) -> StorageIntegrity!
    let t_epoch_reg =
        baseline_raw.replace("\"next_fencing_epoch\": 4", "\"next_fencing_epoch\": 3");
    assert_ne!(t_epoch_reg, baseline_raw);
    fs::write(&state_file, &t_epoch_reg).unwrap();
    assert_eq!(
        PrivateFleetCoordinator::open(cfg.clone(), &store_dir, &q_dir, &cas_guard)
            .err()
            .expect("next_fencing_epoch regression must fail closed")
            .boundary(),
        FleetRejectionBoundary::StorageIntegrity
    );

    // 3. Tamper next_fencing_epoch to u64::MAX -> fail closed on recovery instead of saturating!
    let t_epoch_max = baseline_raw.replace(
        "\"next_fencing_epoch\": 4",
        &format!("\"next_fencing_epoch\": {}", u64::MAX),
    );
    assert_ne!(t_epoch_max, baseline_raw);
    fs::write(&state_file, &t_epoch_max).unwrap();
    assert_eq!(
        PrivateFleetCoordinator::open(cfg.clone(), &store_dir, &q_dir, &cas_guard)
            .err()
            .expect("u64::MAX next_fencing_epoch exhaustion must fail closed")
            .boundary(),
        FleetRejectionBoundary::StorageIntegrity
    );

    // 4. Tamper persisted active leases to overlap on the same RangePartitionKey -> StorageIntegrity!
    let mut overlap_l3 = l3.clone();
    overlap_l3.range_start = l2.range_start; // [500, 1500) overlaps l2 [500, 1000)!
    overlap_l3.content_digest = overlap_l3.compute_content_digest();
    let mut parsed_state = parse_json(&baseline_raw).unwrap();
    if let JsonValue::Object(ref mut root_entries) = parsed_state {
        for (k, v) in root_entries.iter_mut() {
            if k == "leases"
                && let JsonValue::Object(ref mut lease_entries) = *v
            {
                for (lk, lv) in lease_entries.iter_mut() {
                    if lk == &l3.lease_id
                        && let JsonValue::Object(ref mut rec_entries) = *lv
                    {
                        for (rk, rv) in rec_entries.iter_mut() {
                            if rk == "lease" {
                                *rv = overlap_l3.to_json();
                            }
                        }
                    }
                }
            }
        }
    }
    fs::write(&state_file, parsed_state.to_pretty_string()).unwrap();
    assert_eq!(
        PrivateFleetCoordinator::open(cfg.clone(), &store_dir, &q_dir, &cas_guard)
            .err()
            .expect("overlapping persisted active leases must fail closed")
            .boundary(),
        FleetRejectionBoundary::StorageIntegrity
    );

    // Restore clean state and verify polish items on ProfilePrivacyGuard & WorkerLocalSpend!
    fs::write(&state_file, &baseline_raw).unwrap();
    let clean_coord = PrivateFleetCoordinator::open(cfg, &store_dir, &q_dir, &cas_guard).unwrap();

    // 5. Polish: ProfilePrivacyGuard catches canary containing quotes/newlines in JSON leaf!
    let quoted_canary = "SECRET_\"QUOTED\"_\nCANARY_42";
    let guard = ProfilePrivacyGuard {
        policy: ProfileExportPolicy::ForbidAllProductionProfiles,
        forbidden_secret_canaries: vec![quoted_canary.to_string()],
    };
    let mut env_escaped = build_envelope_for_fixture(
        &fixtures.min_snap,
        &fixtures.min_cand,
        &fixtures.min_proof,
        fixtures.min_cost,
        None,
        None,
    );
    env_escaped.ast_preview = Some(JsonValue::object(vec![(
        "note",
        JsonValue::from(format!("wrapped {quoted_canary} tail")),
    )]));
    let cd = env_escaped.as_bundle().validate().unwrap();
    let disc = wrela_policy::fleet::FleetDiscoveryRecord {
        entry: wrela_policy::fleet::FleetDedupEntry {
            content_digest: cd,
            first_lease_id: "l-test".into(),
            first_worker_id: "w-test".into(),
            first_owner_id: "o-test".into(),
            recorded_at_unix: TEST_BASE_UNIX,
            duplicate_count: 0,
            scope: scope.clone(),
            pure_proposal: env_escaped.proposal.strip_non_authoritative_metadata(),
            quarantined_path: "/q/test.json".into(),
        },
        envelope: env_escaped,
    };
    assert_eq!(
        guard.check_discovery(&disc).unwrap_err().boundary(),
        FleetRejectionBoundary::ProfilePrivacyViolation
    );

    // 6. Polish: IsolatedWorkerNode enforces lease.quota_reservation.compute_units & max_local_proposals!
    let server = FleetTcpServer::start(
        clean_coord,
        "127.0.0.1:0".parse().unwrap(),
        TEST_BASE_UNIX + 5,
        None,
    )
    .unwrap();
    let mut worker = IsolatedWorkerNode::open(
        WorkerNodeConfig {
            owner_id: "owner-a".into(),
            worker_id: "worker-1".into(),
            credential_digest: cred.credential_digest,
            coordinator_addr: server.local_addr(),
            local_spend: WorkerLocalSpendConfig {
                max_local_compute_units: 500,
                max_local_proposals: 1,
                max_local_wall_ms: 500,
            },
        },
        tmp.path().join("w_polish_store"),
        &cas_guard,
    )
    .unwrap();
    let small_lease = worker
        .acquire_lease(&LeaseIssueRequest {
            owner_id: "owner-a".into(),
            worker_id: "worker-1".into(),
            credential_digest: cred.credential_digest,
            scope,
            range_width: 200,
            explicit_range: None,
            retry_of_lease_id: None,
            seed: 99,
            quota_reservation: CreditReservation {
                compute_units: 30,
                verification_credits: 15,
                max_wall_ms: 200,
                max_memory_kib: 65_536,
                max_output_bytes: 1_048_576,
                max_retries: 1,
            },
            requested_ttl_secs: Some(60),
        })
        .unwrap();
    // Exceeding lease.quota_reservation.compute_units (30) while well under max_local_compute_units (500)!
    let lease_cap_err = worker
        .execute_bounded_local_step(35, 50, TEST_BASE_UNIX + 6)
        .expect_err("must enforce per-lease compute_units reservation locally");
    assert_eq!(
        lease_cap_err.boundary(),
        FleetRejectionBoundary::LocalSpendLimitExceeded
    );
    // Submitting 1st proposal succeeds, then acquiring another lease is blocked by max_local_proposals (1)!
    let env_ok = build_envelope_for_fixture(
        &fixtures.min_snap,
        &fixtures.min_cand,
        &fixtures.min_proof,
        fixtures.min_cost,
        Some("worker-1"),
        Some("polish-1"),
    );
    let _ = worker
        .submit_lease_result(&small_lease, 25, 10, Some(env_ok))
        .unwrap();
    let max_prop_err = worker
        .acquire_lease(&LeaseIssueRequest {
            owner_id: "owner-a".into(),
            worker_id: "worker-1".into(),
            credential_digest: cred.credential_digest,
            scope: scope_from_snap(&fixtures.min_snap, gen_m0, 200),
            range_width: 200,
            explicit_range: None,
            retry_of_lease_id: None,
            seed: 100,
            quota_reservation: std_reservation(30, 15, 1),
            requested_ttl_secs: Some(60),
        })
        .expect_err("must halt when max_local_proposals ceiling reached");
    assert_eq!(
        max_prop_err.boundary(),
        FleetRejectionBoundary::LocalSpendLimitExceeded
    );

    // 7. Polish: IndependentInstallation rejects mismatched deploy_id/plan_kind and tampered
    //    InstallRecord.target_digest != pinned_receipt_id!
    let (mut inst_tight, tight_cas) = init_independent_installation(
        tmp.path(),
        "inst-tight",
        "owner-a",
        "tight-host-secret-01",
        &fixtures,
        BTreeSet::from([fixtures.min_snap.behavior_id]),
        BTreeSet::from([gen_m0]),
        100,
        vec![],
    );
    let tight_gw = LocalCasAdmissionGateway::new(tight_cas.clone(), fixtures.core_kernel_id);
    let mut bad_deploy_scope = scope_from_snap(&fixtures.min_snap, gen_m0, 200);
    bad_deploy_scope.deploy_id = None; // mismatches prop.deploy_id = Some(...)!
    let clean_env2 = build_envelope_for_fixture(
        &fixtures.min_snap,
        &fixtures.min_cand,
        &fixtures.min_proof,
        fixtures.min_cost,
        None,
        None,
    );
    let cd2 = clean_env2.as_bundle().validate().unwrap();
    let bad_deploy_disc = wrela_policy::fleet::FleetDiscoveryRecord {
        entry: wrela_policy::fleet::FleetDedupEntry {
            content_digest: cd2,
            first_lease_id: "l-tight".into(),
            first_worker_id: "w-tight".into(),
            first_owner_id: "o-tight".into(),
            recorded_at_unix: TEST_BASE_UNIX,
            duplicate_count: 0,
            scope: bad_deploy_scope,
            pure_proposal: clean_env2.proposal.strip_non_authoritative_metadata(),
            quarantined_path: "/q/tight.json".into(),
        },
        envelope: clean_env2,
    };
    assert_eq!(
        inst_tight
            .verify_and_admit_discovery(&bad_deploy_disc, &tight_gw)
            .unwrap_err()
            .boundary(),
        FleetRejectionBoundary::LocalScopeMismatch
    );
    // Construct an InstallationActivePin whose InstallRecord points to a different target_digest!
    let bad_target_head = write_cas_head(
        &tight_cas,
        &inst_tight.active_pin().head_slot,
        sha256(b"wrong-target-receipt-digest"),
        None,
        fixtures.core_kernel_id,
    );
    let mut bad_pin = inst_tight.active_pin().clone();
    bad_pin.expected_install_record_digest = bad_target_head;
    assert_eq!(
        IndependentInstallation::open(inst_tight.policy().clone(), tight_cas, bad_pin)
            .err()
            .expect("InstallRecord target_digest != pinned_receipt_id must fail closed")
            .boundary(),
        FleetRejectionBoundary::LocalReceiptVerification
    );

    server.shutdown();
}
