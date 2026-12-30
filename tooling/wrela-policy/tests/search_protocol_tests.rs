//! Live integration and adversarial tests for `AU-O1` ("Define the search and evaluation
//! protocol" — Design Contract F).
//!
//! Exercises:
//! 1. Deterministic `OfflineProposal` v1 format vectors (`docs/unification/vectors/proposal_format_vectors.json`)
//!    and producer-independence digest invariance.
//! 2. Direct offline proposal submission with ZERO coordinator, queue, or experimental store.
//! 3. Two real bounded producers running concurrently and sequentially on real G4 behaviors
//!    (`cas_seed/canonical/min_u64/spec.wrela` and `specs/machines/seats_bitset.wrela`),
//!    live mid-flight cancellation, crash-safe coordinator restart & resume, content-addressed
//!    duplicate proposal replay deduplication, and fail-closed queue saturation backpressure.
//! 4. Persistent per-producer quotas across restarts and fail-closed per-job resource limits
//!    (including under-reporting detection).
//! 5. Strict experimental vs verified `.cas/` storage separation (rejecting `.cas/` overlap,
//!    parent overlap, symlink escapes, and unverified-to-admitted confusion) + purge invariance.
//! 6. Zero effect on serving, active `.cas/heads/` selection, and 6/6 sandboxed quorum.
//! 7. `CandidatePopulationView` / `RankingFeed` contract ready for `AU-O2`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Barrier, Mutex};
use std::thread;
use std::time::Duration;

use wrela_admit::cas::{
    AdmissionReceipt, CandidateIndex, CasStore, ChecksummedHead, CompositionStyle, CostBound,
    HeadSlot, HostCapabilities, InstallRecord, MapElitesArchive, MemoryMode, ReceiptBody,
    ReceiptKind, ReceiptTelemetry, SelectionConstraints, TargetDescriptor, atomic_write,
    classify_rv64_niche,
};
use wrela_admit::elf::{decode_program_bytes, encode_program_bytes};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId, core_kernel_identity_digest};
use wrela_admit::sha256::{Digest, sha256};
use wrela_policy::bridge::to_admit_behavior_id;
use wrela_policy::scratch::TempDirGuard;
use wrela_policy::search::{
    AdmissionGateway, AdmissionOutcome, AdmittedCandidateRef, BehaviorQueueConfig,
    CancellationToken, CandidatePopulationView, CasPopulationView, ConcurrentCancelHandle,
    CoordinatorConfig, DedupOutcome, DependencyKind, EligibilityFilter, EvidenceRoute,
    ExperimentalJobStore, ExperimentalStoreConfig, JobResourceLimits, JobStatus,
    MAX_SCREENING_NOTES_PER_JOB, ObservedScreenMetrics, OfflineProposal, OfflineProposalBundle,
    PinnedContractSnapshot, ProducerAdapter, ProducerJobContext, ProducerOutcome, ProducerQuota,
    ProducerResourceUsage, ProfileSnapshot, ProfileVisibility, ProposalAttribution,
    ProposalContentDigest, ProposalDependency, ProposalDisposition, PureAdmissionRequest,
    RankingFeed, RejectionBoundary, ScreenOutcome, SearchCoordinator, SearchError,
    SearchRankingFeed, UnverifiedScreenRecord, submit_offline_proposal_direct,
};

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
        reason: "au-o1 baseline active install".into(),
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

/// Captures a deterministic SHA-256 snapshot of every file under `.cas/heads/` so tests can
/// prove ZERO head/active-selection mutation by search orchestration.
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

/// Real CAS-backed non-activating admission gateway used in tests.
///
/// Validates pure proposal bytes (including real RV64IM decoding via `wrela_admit::elf`),
/// rejects tampered binaries whose `Solution.lean` fails expected word checks, writes ONLY
/// verified objects + 6/6 sandboxed `AppAdmission` receipt into `.cas/` (NEVER modifying
/// `.cas/heads/` or active selection), and returns a cryptographically verified
/// `AdmittedCandidateRef::from_verified_cas_receipt`.
struct TestCasAdmissionGateway {
    cas: CasStore,
    core_kernel_id: CoreKernelId,
    admit_calls: AtomicUsize,
    observed_requests: Mutex<Vec<PureAdmissionRequest>>,
    rejected_artifact_digests: Mutex<BTreeSet<Digest>>,
}

impl TestCasAdmissionGateway {
    fn new(cas: CasStore, core_kernel_id: CoreKernelId) -> Self {
        Self {
            cas,
            core_kernel_id,
            admit_calls: AtomicUsize::new(0),
            observed_requests: Mutex::new(Vec::new()),
            rejected_artifact_digests: Mutex::new(BTreeSet::new()),
        }
    }

    fn reject_artifact(&self, digest: Digest) {
        self.rejected_artifact_digests
            .lock()
            .unwrap()
            .insert(digest);
    }

    fn call_count(&self) -> usize {
        self.admit_calls.load(Ordering::SeqCst)
    }
}

impl AdmissionGateway for TestCasAdmissionGateway {
    fn admit(&self, request: &PureAdmissionRequest) -> Result<AdmissionOutcome, SearchError> {
        // Producer-independence invariant check: attribution MUST ALWAYS be None here.
        assert!(
            request.proposal().attribution.is_none(),
            "PureAdmissionRequest leaked non-authoritative producer attribution"
        );
        self.admit_calls.fetch_add(1, Ordering::SeqCst);
        self.observed_requests.lock().unwrap().push(request.clone());

        let prop = request.proposal();
        if self
            .rejected_artifact_digests
            .lock()
            .unwrap()
            .contains(&prop.candidate_artifact_sha256)
        {
            return Ok(AdmissionOutcome::Rejected {
                boundary: RejectionBoundary::Admission,
                diagnostic: "comparator rejected candidate: candidate_words_exact mismatch".into(),
            });
        }

        let target_desc = TargetDescriptor::for_registered_target(&prop.target_name)
            .map_err(SearchError::AdmissionGatewayFailed)?;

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

        // Write verified immutable objects + receipt into .cas/ (ZERO .cas/heads/ writes!).
        let art_digest = put_cas_obj(&self.cas, request.candidate_bytes());
        let proof_digest = put_cas_obj(&self.cas, request.proof_bytes());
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
            true,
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
            6,
            6,
            six_kernels(),
            None,
            None,
            None,
        );
        let receipt = AdmissionReceipt::new(body, ReceiptTelemetry::now(12));
        let receipt_id = put_cas_receipt(&self.cas, &receipt);

        // Construct AdmittedCandidateRef strictly by re-verifying against .cas/!
        let verified_ref = AdmittedCandidateRef::from_verified_cas_receipt(
            &self.cas,
            receipt_id,
            Some(self.core_kernel_id),
        )?;
        Ok(AdmissionOutcome::Admitted(Box::new(verified_ref)))
    }
}

/// Real bounded RV64 producer adapter emitting an OfflineProposalBundle for a pinned contract.
struct BoundedFixtureProducer {
    id: String,
    candidate_bytes: Vec<u8>,
    proof_bytes: Vec<u8>,
    cost_bound: CostBound,
    deps: Vec<ProposalDependency>,
    cpu_ms: u64,
    peak_rss_kib: u64,
    start_barrier: Option<Arc<Barrier>>,
    wait_for_cancel: bool,
    fail_retryable_once: AtomicBool,
    runs: AtomicUsize,
}

impl BoundedFixtureProducer {
    fn new(
        id: &str,
        candidate_bytes: Vec<u8>,
        proof_bytes: Vec<u8>,
        cost_bound: CostBound,
        deps: Vec<ProposalDependency>,
    ) -> Self {
        Self {
            id: id.to_string(),
            candidate_bytes,
            proof_bytes,
            cost_bound,
            deps,
            cpu_ms: 25,
            peak_rss_kib: 16_384,
            start_barrier: None,
            wait_for_cancel: false,
            fail_retryable_once: AtomicBool::new(false),
            runs: AtomicUsize::new(0),
        }
    }

    fn build_bundle(&self, ctx: &ProducerJobContext, with_attr: bool) -> OfflineProposalBundle {
        let cand_sha = sha256(&self.candidate_bytes);
        let proof_sha = sha256(&self.proof_bytes);
        let transcript_digest = sha256(format!("{}:{}", self.id, ctx.job_id).as_bytes());
        let proposal = OfflineProposal {
            schema_version: 1,
            behavior_id: ctx.contract.behavior_id,
            deploy_id: ctx.contract.deploy_id,
            spec_digest: ctx.contract.spec_digest,
            core_kernel_id: Some(ctx.contract.core_kernel_id),
            target_name: ctx.contract.target_name.clone(),
            target_id: ctx.contract.target_id,
            memory_mode: ctx.contract.memory_mode,
            plan_kind: ctx.contract.plan_kind.clone(),
            candidate_artifact_sha256: cand_sha,
            candidate_artifact_len: self.candidate_bytes.len() as u64,
            proof_artifact_sha256: proof_sha,
            proof_artifact_len: self.proof_bytes.len() as u64,
            claimed_cost_bound: self.cost_bound,
            dependencies: self.deps.clone(),
            evidence_route: EvidenceRoute::DirectLeanRefinement {
                challenge_digest: None,
                solution_digest: proof_sha,
            },
            attribution: if with_attr {
                Some(ProposalAttribution {
                    producer_id: self.id.clone(),
                    queue_job_id: Some(ctx.job_id.clone()),
                    search_transcript_digest: Some(transcript_digest),
                })
            } else {
                None
            },
        };
        OfflineProposalBundle {
            proposal,
            candidate_bytes: self.candidate_bytes.clone(),
            proof_bytes: self.proof_bytes.clone(),
        }
    }
}

impl ProducerAdapter for BoundedFixtureProducer {
    fn producer_id(&self) -> &str {
        &self.id
    }

    fn supported_targets(&self) -> &[&str] {
        &["rv64im"]
    }

    fn run_job(&self, ctx: &ProducerJobContext, cancel: &CancellationToken) -> ProducerOutcome {
        self.runs.fetch_add(1, Ordering::SeqCst);
        if let Some(ref b) = self.start_barrier {
            b.wait();
        }
        if self.wait_for_cancel {
            for _ in 0..200 {
                if cancel.is_cancelled() {
                    return ProducerOutcome::Cancelled {
                        usage: ProducerResourceUsage {
                            wall_ms: 8,
                            cpu_ms: 5,
                            peak_rss_kib: self.peak_rss_kib,
                            proposals_emitted: 0,
                            bytes_emitted: 0,
                        },
                    };
                }
                thread::sleep(Duration::from_millis(2));
            }
        }
        if cancel.is_cancelled() {
            return ProducerOutcome::Cancelled {
                usage: ProducerResourceUsage {
                    wall_ms: 2,
                    cpu_ms: 1,
                    peak_rss_kib: self.peak_rss_kib,
                    proposals_emitted: 0,
                    bytes_emitted: 0,
                },
            };
        }
        if self.fail_retryable_once.swap(false, Ordering::SeqCst) {
            return ProducerOutcome::Failed {
                retryable: true,
                reason: "transient sandbox resource contention".into(),
                usage: ProducerResourceUsage {
                    wall_ms: 10,
                    cpu_ms: 8,
                    peak_rss_kib: self.peak_rss_kib,
                    proposals_emitted: 0,
                    bytes_emitted: 0,
                },
            };
        }
        let bundle = self.build_bundle(ctx, true);
        let content_digest = bundle.proposal.content_digest().expect("valid bundle");
        let screen = UnverifiedScreenRecord::new(
            content_digest,
            ctx.contract.behavior_id,
            ctx.contract.target_id,
            Some(ctx.profile.snapshot_digest()),
            ScreenOutcome::PassedHeuristicScreen,
            ObservedScreenMetrics {
                elapsed_us: 1_250,
                peak_rss_kib: self.peak_rss_kib,
                sample_count: 16,
                estimated_cost: Some(self.cost_bound.eval(1)),
            },
            1_700_000_123,
        );
        let bytes_emitted = bundle.total_payload_bytes();
        ProducerOutcome::Produced {
            bundles: vec![bundle],
            screening_notes: vec![screen],
            usage: ProducerResourceUsage {
                wall_ms: 15,
                cpu_ms: self.cpu_ms,
                peak_rss_kib: self.peak_rss_kib,
                proposals_emitted: 1,
                bytes_emitted,
            },
        }
    }
}

fn load_real_g4_min_u64(
    root: &Path,
    kid: CoreKernelId,
) -> (PinnedContractSnapshot, Vec<u8>, Vec<u8>, CostBound) {
    let defaults = fs::read(root.join("wrela/defaults.wrela")).expect("read defaults.wrela");
    let spec_path = root.join("cas_seed/canonical/min_u64/spec.wrela");
    let spec_bytes = fs::read(&spec_path).expect("read min_u64 spec");
    let pinned =
        PinnedContractSnapshot::from_spec_bytes(&spec_bytes, &defaults, "rv64im", "serial", kid)
            .expect("pin min_u64");
    let prog = fs::read(root.join("cas_seed/canonical/min_u64/prog.bin")).expect("read prog.bin");
    let sol =
        fs::read(root.join("cas_seed/canonical/min_u64/Solution.lean")).expect("read Solution");
    let cost_csv = fs::read_to_string(root.join("cas_seed/canonical/min_u64/cost.txt"))
        .expect("read cost.txt");
    let cost = CostBound::parse(cost_csv.trim()).expect("parse min_u64 cost");
    (pinned, prog, sol, cost)
}

fn load_real_g4_seats_bitset(
    root: &Path,
    kid: CoreKernelId,
) -> (PinnedContractSnapshot, Vec<u8>, Vec<u8>, CostBound) {
    let defaults = fs::read(root.join("wrela/defaults.wrela")).expect("read defaults.wrela");
    let spec_path = root.join("specs/machines/seats_bitset.wrela");
    let spec_bytes = fs::read(&spec_path).expect("read seats_bitset spec");
    let pinned =
        PinnedContractSnapshot::from_spec_bytes(&spec_bytes, &defaults, "rv64im", "serial", kid)
            .expect("pin seats_bitset");
    let prog = fs::read(root.join("cas_seed/corpus_core/bins/seats.bin")).expect("read seats.bin");
    let sol = fs::read(root.join("cas_seed/ir/fixtures/seats_bitset/Solution.lean"))
        .expect("read seats Solution");
    let cost_csv = fs::read_to_string(root.join("cas_seed/corpus_core/bins/seats.cost.txt"))
        .expect("read seats.cost.txt");
    let cost = CostBound::parse(cost_csv.trim()).expect("parse seats cost");
    (pinned, prog, sol, cost)
}

fn install_baseline_active_candidate(
    cas: &CasStore,
    pinned: &PinnedContractSnapshot,
    words: &[u32],
    alu: u64,
    kid: CoreKernelId,
) -> Digest {
    let bin = encode_program_bytes(words);
    let art_d = put_cas_obj(cas, &bin);
    let proof_d = put_cas_obj(cas, b"baseline proof witness\n");
    let body = ReceiptBody::executable_rv64(
        ReceiptKind::AppAdmission,
        Some(pinned.behavior_id),
        pinned.deploy_id,
        TargetDescriptor::for_registered_target(&pinned.target_name).unwrap(),
        art_d,
        bin.len() as u64,
        0,
        kid,
        TargetConeId::empty(),
        Vec::new(),
        "root".into(),
        true,
        None,
        None,
        None,
        Some(proof_d),
        Vec::new(),
        CostBound::from_linear(0, alu, 0, 2, 0, 2, 0, 0),
        1,
        1,
        CompositionStyle::Standalone,
        classify_rv64_niche(words, false, CompositionStyle::Standalone),
        6,
        6,
        six_kernels(),
        None,
        None,
        None,
    );
    let receipt = AdmissionReceipt::new(body, ReceiptTelemetry::now(1));
    let rid = put_cas_receipt(cas, &receipt);

    let mut idx = CandidateIndex::new(pinned.behavior_id);
    let entry = receipt.body.to_candidate_index_entry(rid).expect("entry");
    idx.insert_candidate(entry.clone());
    idx.set_active(&entry);
    let idx_digest = put_cas_obj(cas, idx.to_json().to_canonical_string().as_bytes());
    write_cas_head(
        cas,
        &HeadSlot::Candidates(pinned.behavior_id),
        idx_digest,
        None,
        kid,
    );

    let mut archive = MapElitesArchive::new();
    let metrics = receipt.body.to_candidate_metrics(rid);
    let _ = archive.record(receipt.body.niche, metrics);
    let arch_digest = put_cas_obj(cas, archive.to_json().to_canonical_string().as_bytes());
    write_cas_head(
        cas,
        &HeadSlot::Archive(pinned.behavior_id),
        arch_digest,
        None,
        kid,
    );
    rid
}

#[test]
fn proposal_format_vectors_json_roundtrip_and_negative_rejection() {
    let root = repo_root();
    let defaults = fs::read(root.join("wrela/defaults.wrela")).expect("read defaults");
    let raw =
        fs::read_to_string(root.join("docs/unification/vectors/proposal_format_vectors.json"))
            .expect("read proposal_format_vectors.json");
    let doc = parse_json(&raw).expect("parse vectors JSON");

    // Verify pinned target IDs match live Tier 0A TargetDescriptor.
    let target_ids = doc.req_object("pinned_target_ids").unwrap();
    assert_eq!(
        TargetDescriptor::for_registered_target("rv64im")
            .unwrap()
            .target_id()
            .to_hex(),
        target_ids.req_str("rv64im").unwrap()
    );
    assert_eq!(
        TargetDescriptor::for_registered_target("wasm_int")
            .unwrap()
            .target_id()
            .to_hex(),
        target_ids.req_str("wasm_int").unwrap()
    );

    // Positive vectors: parse, validate, cross-check live fixture bytes + specs, canonical roundtrip, exact content digest!
    let mut digests_by_id: BTreeMap<String, ProposalContentDigest> = BTreeMap::new();
    for vec_entry in doc.req_array("positive_vectors").unwrap() {
        let id = vec_entry.req_str("id").unwrap().to_string();
        let expected_cd =
            ProposalContentDigest::from_hex(vec_entry.req_str("expected_content_digest").unwrap())
                .unwrap();
        let prop = OfflineProposal::from_json(vec_entry.req_object("proposal").unwrap())
            .unwrap_or_else(|e| panic!("positive vector '{id}' failed to parse: {e}"));

        let actual_cd = prop.content_digest().expect("content_digest");
        assert_eq!(
            actual_cd, expected_cd,
            "content_digest mismatch for vector '{id}'"
        );

        // Round-trip through canonical JSON bytes.
        let canon_bytes = prop.to_canonical_json_bytes().expect("canonical encode");
        let reparsed = OfflineProposal::from_json_bytes(&canon_bytes).expect("roundtrip parse");
        assert_eq!(reparsed.content_digest().unwrap(), expected_cd);
        assert_eq!(
            reparsed.to_canonical_json_bytes().unwrap(),
            canon_bytes,
            "canonical bytes must be idempotent for '{id}'"
        );

        // Cross-check real files on disk!
        let paths = vec_entry.req_object("fixture_paths").unwrap();
        let spec_path = root.join(paths.req_str("spec").unwrap());
        let cand_path = root.join(paths.req_str("candidate").unwrap());
        let proof_path = root.join(paths.req_str("proof").unwrap());

        let spec_bytes = fs::read(&spec_path).expect("read spec");
        let cand_bytes = fs::read(&cand_path).expect("read cand");
        let proof_bytes = fs::read(&proof_path).expect("read proof");
        let live_bid = if wrela_spec::canonical::is_canonical_source(&spec_bytes) {
            let checked = wrela_spec::canonical::check_canonical_bytes(&spec_bytes, &defaults, &[])
                .expect("check canonical spec");
            to_admit_behavior_id(checked.behavior_id)
        } else {
            let checked =
                wrela_spec::check_file_on_disk(&spec_path, &defaults).expect("check spec");
            to_admit_behavior_id(checked.behavior_id)
        };
        assert_eq!(
            live_bid, prop.behavior_id,
            "live BehaviorId mismatch for '{id}'"
        );
        assert_eq!(sha256(&spec_bytes), prop.spec_digest);
        prop.verify_payload_bytes(&cand_bytes, &proof_bytes)
            .unwrap_or_else(|e| panic!("payload byte check failed for '{id}': {e}"));

        // Verify tampered candidate byte fails closed (byte 3 XOR 0x01).
        let mut tampered_cand = cand_bytes.clone();
        tampered_cand[3] ^= 0x01;
        assert!(
            prop.verify_payload_bytes(&tampered_cand, &proof_bytes)
                .is_err(),
            "tampered candidate bytes MUST fail payload digest verification"
        );

        digests_by_id.insert(id, actual_cd);
    }

    // Producer-independence equivalence: attributed vs unattributed min_u64 MUST share identical content_digest.
    assert_eq!(
        digests_by_id["vec_prop_rv64_min_u64_unattributed_direct"],
        digests_by_id["vec_prop_rv64_min_u64_attributed_same_content_digest"]
    );

    // Negative vectors: every malformed/forbidden proposal MUST fail closed with expected diagnostic.
    let negs = doc.req_array("negative_vectors").unwrap();
    assert!(negs.len() >= 7);
    for neg in negs {
        let id = neg.req_str("id").unwrap();
        let expected_sub = neg.req_str("expected_error_substring").unwrap();
        let err = OfflineProposal::from_json(neg.req_object("proposal").unwrap())
            .expect_err(&format!("negative vector '{id}' MUST fail closed"));
        assert!(
            err.to_string().contains(expected_sub),
            "negative vector '{id}' expected error containing '{expected_sub}', got '{err}'"
        );
    }
}

#[test]
fn direct_offline_proposal_submission_requires_zero_coordinator_or_queue_state() {
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).expect("core_kernel_id");
    let tmp = TempDirGuard::create("au_o1_direct_submit").expect("tempdir");
    let cas_dir = tmp.path().join("cas_only");
    let cas = CasStore::new(&cas_dir);
    let gateway = TestCasAdmissionGateway::new(cas.clone(), kid);

    let (pinned_min, prog, sol, cost) = load_real_g4_min_u64(&root, kid);
    let proof_sha = sha256(&sol);
    let base_proposal = OfflineProposal {
        schema_version: 1,
        behavior_id: pinned_min.behavior_id,
        deploy_id: pinned_min.deploy_id,
        spec_digest: pinned_min.spec_digest,
        core_kernel_id: Some(kid),
        target_name: "rv64im".into(),
        target_id: pinned_min.target_id,
        memory_mode: MemoryMode::Private,
        plan_kind: "serial".into(),
        candidate_artifact_sha256: sha256(&prog),
        candidate_artifact_len: prog.len() as u64,
        proof_artifact_sha256: proof_sha,
        proof_artifact_len: sol.len() as u64,
        claimed_cost_bound: cost,
        dependencies: Vec::new(),
        evidence_route: EvidenceRoute::DirectLeanRefinement {
            challenge_digest: None,
            solution_digest: proof_sha,
        },
        attribution: None,
    };

    // Round-trip offline JSON without any coordinator, queue, or experimental store existing.
    let json_bytes = base_proposal.to_canonical_json_bytes().expect("encode");
    let decoded = OfflineProposal::from_json_bytes(&json_bytes).expect("decode");
    let unattributed_bundle = OfflineProposalBundle {
        proposal: decoded,
        candidate_bytes: prog.clone(),
        proof_bytes: sol.clone(),
    };

    let res_direct =
        submit_offline_proposal_direct(&unattributed_bundle, &gateway).expect("direct submit");
    assert!(!res_direct.activated, "direct admission MUST NOT activate");
    let admitted_ref = match res_direct.outcome {
        AdmissionOutcome::Admitted(r) => r,
        other => panic!("expected Admitted, got {other:?}"),
    };
    assert_eq!(admitted_ref.behavior_id(), pinned_min.behavior_id);
    assert_eq!(admitted_ref.kernels_ok(), 6);
    assert_eq!(admitted_ref.kernels_total(), 6);
    assert!(admitted_ref.sandboxed());
    assert!(
        snapshot_dir_tree(&cas.heads_dir()).is_empty(),
        "direct admission MUST NOT write .cas/heads/ or activate"
    );

    // Now submit the exact same proposal WITH arbitrary producer/queue/transcript attribution:
    // the PureAdmissionRequest crossing into Tier 0 MUST be byte-for-byte identical!
    let mut attributed_prop = base_proposal;
    attributed_prop.attribution = Some(ProposalAttribution {
        producer_id: "external_agent_x".into(),
        queue_job_id: Some("job-999999".into()),
        search_transcript_digest: Some(sha256(b"private search trace")),
    });
    let attributed_bundle = OfflineProposalBundle {
        proposal: attributed_prop,
        candidate_bytes: prog,
        proof_bytes: sol,
    };
    let res_attr = submit_offline_proposal_direct(&attributed_bundle, &gateway)
        .expect("attributed direct submit");
    assert_eq!(res_direct.content_digest, res_attr.content_digest);

    let obs = gateway.observed_requests.lock().unwrap();
    assert_eq!(obs.len(), 2);
    assert_eq!(
        obs[0], obs[1],
        "producer attribution MUST NOT alter PureAdmissionRequest"
    );
}

#[test]
fn two_bounded_producers_concurrent_and_sequential_cancel_restart_resume_dedup_and_backpressure() {
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).expect("core_kernel_id");
    let tmp = TempDirGuard::create("au_o1_e2e_protocol").expect("tempdir");
    let cas_dir = tmp.path().join("verified_cas");
    let exp_dir = tmp.path().join("experimental_search");
    let cas = CasStore::new(&cas_dir);

    let (pinned_min, min_prog, min_sol, min_cost) = load_real_g4_min_u64(&root, kid);
    let (pinned_seats, seats_prog, seats_sol, seats_cost) = load_real_g4_seats_bitset(&root, kid);

    // Install active baseline candidates in .cas/ BEFORE starting search to prove zero impact
    // on serving / active selection.
    let baseline_min_words = [0x0005_8513u32, 0x0000_8067u32]; // addi a0, a1, 0; ret
    let baseline_min_rid =
        install_baseline_active_candidate(&cas, &pinned_min, &baseline_min_words, 12, kid);
    let baseline_seats_rid =
        install_baseline_active_candidate(&cas, &pinned_seats, &baseline_min_words, 300, kid);

    let heads_before = snapshot_dir_tree(&cas.heads_dir());
    let host_caps = HostCapabilities::rv64_default();
    let sel_before = cas
        .select_candidate(
            pinned_min.behavior_id,
            &SelectionConstraints::default(),
            Some(&host_caps),
            kid,
            Some(&root),
        )
        .expect("baseline selection");
    assert_eq!(sel_before.selected.receipt_id, baseline_min_rid);

    // Open ExperimentalJobStore strictly outside .cas/ and configure tight queue & quota caps.
    let store = ExperimentalJobStore::open(&exp_dir, &cas_dir, ExperimentalStoreConfig::default())
        .expect("open experimental store");
    let mut cfg = CoordinatorConfig {
        max_total_jobs: 64,
        max_concurrent_workers: 2,
        default_behavior_queue: BehaviorQueueConfig {
            max_queue_depth: 3,
            max_concurrent_workers: 2,
            default_job_limits: JobResourceLimits {
                max_wall_ms: 10_000,
                max_cpu_ms: 10_000,
                max_peak_rss_kib: 128 * 1024,
                max_attempts: 2,
                max_proposals_per_job: 4,
                max_proposal_bytes: 1024 * 1024,
            },
        },
        default_producer_quota: ProducerQuota {
            max_active_jobs: 4,
            max_total_submissions: 16,
            max_total_wall_ms: 60_000,
            max_total_cpu_ms: 60_000,
            max_dedup_replays: 2,
        },
        producer_quotas: BTreeMap::new(),
    };
    cfg.producer_quotas.insert(
        "producer_beta".into(),
        ProducerQuota {
            max_active_jobs: 4,
            max_total_submissions: 16,
            max_total_wall_ms: 60_000,
            max_total_cpu_ms: 60_000,
            max_dedup_replays: 2,
        },
    );

    let mut coord = SearchCoordinator::open(store.clone(), cfg.clone()).expect("open coordinator");

    // Opt-in registration: unregistered behavior must fail closed!
    assert!(matches!(
        coord.enqueue_job(pinned_min.behavior_id, "producer_alpha", None),
        Err(SearchError::BehaviorNotOptedIn(_))
    ));

    let mut buckets_v1 = BTreeMap::new();
    buckets_v1.insert("input_a_lt_b".into(), 640);
    buckets_v1.insert("input_a_ge_b".into(), 360);
    let profile_v1 = ProfileSnapshot {
        profile_id: "local_public_aggregates".into(),
        revision: 1,
        visibility_scope: ProfileVisibility::PublicAggregatesOnly,
        host_class: "x86_64-linux-rv64".into(),
        feature_buckets: buckets_v1,
        captured_unix_secs: 1_700_000_000,
    };
    coord
        .register_behavior(pinned_min.clone(), profile_v1.clone(), None)
        .expect("register min_u64");
    coord
        .register_behavior(
            pinned_seats.clone(),
            ProfileSnapshot::empty("x86_64-linux-rv64"),
            None,
        )
        .expect("register seats_bitset");

    // Phase A: Enqueue TWO real bounded producers on min_u64, then mutate behavior profile
    // AFTER enqueue to verify contract + profile were pinned BEFORE dispatch.
    let job_a = coord
        .enqueue_job(pinned_min.behavior_id, "producer_alpha", None)
        .expect("enqueue job_a");
    let job_b = coord
        .enqueue_job(pinned_min.behavior_id, "producer_beta", None)
        .expect("enqueue job_b");

    let mut buckets_v2 = BTreeMap::new();
    buckets_v2.insert("input_a_lt_b".into(), 100);
    let profile_v2 = ProfileSnapshot {
        profile_id: "local_public_aggregates".into(),
        revision: 2,
        visibility_scope: ProfileVisibility::PublicAggregatesOnly,
        host_class: "x86_64-linux-rv64".into(),
        feature_buckets: buckets_v2,
        captured_unix_secs: 1_700_000_050,
    };
    coord
        .update_behavior_profile(pinned_min.behavior_id, profile_v2)
        .expect("update profile");
    assert_eq!(
        coord.job(&job_a).unwrap().pinned_profile.revision,
        1,
        "already-enqueued job MUST preserve profile snapshot pinned before dispatch"
    );

    // Run producer_alpha (real G4 min_u64) and producer_beta (long-running, cancelled mid-flight)
    // CONCURRENTLY with a 3-party barrier so cancellation happens provably mid-flight!
    let barrier = Arc::new(Barrier::new(3));
    let mut prod_alpha = BoundedFixtureProducer::new(
        "producer_alpha",
        min_prog.clone(),
        min_sol.clone(),
        min_cost,
        Vec::new(),
    );
    prod_alpha.start_barrier = Some(Arc::clone(&barrier));
    let prod_alpha = Arc::new(prod_alpha);

    let alt_min_words = [0x00c5_b533u32, 0x0000_8067u32]; // sltu a0, a1, a2; ret (valid RV64IM)
    let alt_min_prog = encode_program_bytes(&alt_min_words);
    let alt_min_sol = b"-- alternate candidate proof witness\n".to_vec();
    let mut prod_beta_cancel = BoundedFixtureProducer::new(
        "producer_beta",
        alt_min_prog.clone(),
        alt_min_sol.clone(),
        CostBound::from_linear(0, 4, 0, 0, 0, 1, 0, 0),
        Vec::new(),
    );
    prod_beta_cancel.start_barrier = Some(Arc::clone(&barrier));
    prod_beta_cancel.wait_for_cancel = true;
    let prod_beta_cancel = Arc::new(prod_beta_cancel);

    let mut producers_wave1: BTreeMap<String, Arc<dyn ProducerAdapter>> = BTreeMap::new();
    producers_wave1.insert("producer_alpha".into(), prod_alpha.clone());
    producers_wave1.insert("producer_beta".into(), prod_beta_cancel.clone());

    let gateway = TestCasAdmissionGateway::new(cas.clone(), kid);
    let cancel_handle = ConcurrentCancelHandle::new();

    let cancel_handle_bg = cancel_handle.clone();
    let job_b_bg = job_b.clone();
    let barrier_bg = Arc::clone(&barrier);
    let canceller = thread::spawn(move || {
        // Wait until BOTH concurrent producers are actively executing inside run_job!
        barrier_bg.wait();
        assert!(
            cancel_handle_bg.cancel_job(&job_b_bg),
            "job_b token must be registered mid-flight"
        );
    });

    let batch_res = coord
        .run_concurrent_batch(
            &[job_a.clone(), job_b.clone()],
            &producers_wave1,
            &gateway,
            &BTreeSet::new(),
            &cancel_handle,
        )
        .expect("concurrent batch");
    canceller.join().expect("canceller joined");

    assert_eq!(batch_res.len(), 2);
    assert!(matches!(
        coord.job(&job_a).unwrap().status,
        JobStatus::Completed {
            attempts_used: 1,
            proposals_accepted: 1,
            proposals_deduplicated: 0,
        }
    ));
    assert!(matches!(
        coord.job(&job_b).unwrap().status,
        JobStatus::Cancelled {
            attempts_used: 1,
            ..
        }
    ));
    assert_eq!(gateway.call_count(), 1, "cancelled producer must not admit");

    // Phase B: Simulate abrupt coordinator crash mid-flight while a job is Running AND another
    // job is Queued; restart coordinator from durable ExperimentalJobStore and verify resume!
    let job_crash = coord
        .enqueue_job(pinned_min.behavior_id, "producer_beta", None)
        .expect("enqueue job_crash");
    let job_seats = coord
        .enqueue_job(pinned_seats.behavior_id, "producer_alpha", None)
        .expect("enqueue job_seats");
    let (_ctx, _tok) = coord
        .begin_job_attempt(&job_crash, BTreeSet::new())
        .expect("mark job_crash Running");
    assert!(matches!(
        coord.job(&job_crash).unwrap().status,
        JobStatus::Running { attempt: 1, .. }
    ));

    // Abruptly drop coordinator without finishing `job_crash`!
    drop(coord);

    // Restart coordinator from durable experimental storage.
    let mut coord =
        SearchCoordinator::open(store.clone(), cfg.clone()).expect("restart coordinator");
    assert_eq!(coord.metrics().restart_recoveries, 1);
    assert!(
        matches!(
            coord.job(&job_crash).unwrap().status,
            JobStatus::RetryPending {
                attempts_used: 1,
                ..
            }
        ),
        "interrupted Running job must recover cleanly to RetryPending"
    );
    assert!(
        matches!(
            coord.job(&job_a).unwrap().status,
            JobStatus::Completed { .. }
        ),
        "completed job state must survive restart"
    );
    assert!(
        matches!(
            coord.job(&job_b).unwrap().status,
            JobStatus::Cancelled { .. }
        ),
        "cancelled job state must survive restart"
    );
    assert!(
        matches!(coord.job(&job_seats).unwrap().status, JobStatus::Queued),
        "queued seats job must survive restart"
    );

    // Resume interrupted `job_crash` (with producer_beta now emitting alt_min_prog cleanly)
    // and queued `job_seats` (with real G4 seats_bitset).
    let prod_beta_resume = Arc::new(BoundedFixtureProducer::new(
        "producer_beta",
        alt_min_prog,
        alt_min_sol,
        CostBound::from_linear(0, 4, 0, 0, 0, 1, 0, 0),
        Vec::new(),
    ));
    let prod_seats = Arc::new(BoundedFixtureProducer::new(
        "producer_alpha",
        seats_prog,
        seats_sol,
        seats_cost,
        vec![ProposalDependency {
            kind: DependencyKind::ProoflibModule,
            name: "WrelaIR".into(),
            digest: Digest::from_hex(
                "9ef72b15405469029657acbebbbc05d7300f847185e20be44bb48802820eb239",
            )
            .unwrap(),
        }],
    ));

    let mut producers_resume: BTreeMap<String, Arc<dyn ProducerAdapter>> = BTreeMap::new();
    producers_resume.insert("producer_beta".into(), prod_beta_resume);
    producers_resume.insert("producer_alpha".into(), prod_seats);

    let (resumed_id, resumed_status) = coord
        .dispatch_next_for_behavior(
            pinned_min.behavior_id,
            &producers_resume,
            &gateway,
            BTreeSet::new(),
        )
        .expect("dispatch resumed min_u64")
        .expect("resumed job");
    assert_eq!(resumed_id, job_crash);
    assert!(matches!(
        resumed_status,
        JobStatus::Completed {
            attempts_used: 2,
            proposals_accepted: 1,
            proposals_deduplicated: 0,
        }
    ));

    let (seats_done_id, seats_done_status) = coord
        .dispatch_next_for_behavior(
            pinned_seats.behavior_id,
            &producers_resume,
            &gateway,
            BTreeSet::new(),
        )
        .expect("dispatch seats_bitset")
        .expect("seats job");
    assert_eq!(seats_done_id, job_seats);
    assert!(matches!(
        seats_done_status,
        JobStatus::Completed {
            attempts_used: 1,
            proposals_accepted: 1,
            proposals_deduplicated: 0,
        }
    ));
    assert_eq!(gateway.call_count(), 3);

    // Phase C: Replay a DUPLICATE proposal from a DIFFERENT producer (different attribution!)
    // Verify content-addressed dedup hits WITHOUT re-running admission, AND bounded dedup quota!
    let dup_job_1 = coord
        .enqueue_job(pinned_min.behavior_id, "producer_beta", None)
        .expect("enqueue dup_job_1");
    let prod_beta_dup = BoundedFixtureProducer::new(
        "producer_beta",
        min_prog.clone(),
        min_sol.clone(),
        min_cost,
        Vec::new(),
    );
    let dup_status = coord
        .execute_job(&dup_job_1, &prod_beta_dup, &gateway, BTreeSet::new())
        .expect("execute dup_job_1");
    assert!(matches!(
        dup_status,
        JobStatus::Completed {
            attempts_used: 1,
            proposals_accepted: 0,
            proposals_deduplicated: 1,
        }
    ));
    assert_eq!(
        gateway.call_count(),
        3,
        "duplicate proposal replay MUST NOT re-invoke AdmissionGateway"
    );

    // Second replay succeeds (hits quota 2/2); third replay MUST fail closed on max_dedup_replays!
    let dup_job_2 = coord
        .enqueue_job(pinned_min.behavior_id, "producer_beta", None)
        .expect("enqueue dup_job_2");
    let dup_bundle = prod_beta_dup.build_bundle(
        &ProducerJobContext {
            job_id: dup_job_2.clone(),
            producer_id: "producer_beta".into(),
            attempt: 1,
            contract: pinned_min.clone(),
            profile: profile_v1.clone(),
            limits: JobResourceLimits::default(),
            existing_verified_artifact_digests: BTreeSet::new(),
        },
        true,
    );
    let d2 = coord
        .evaluate_proposal_for_job(&dup_job_2, &dup_bundle, &gateway)
        .expect("second dedup replay within quota");
    assert!(matches!(
        d2,
        ProposalDisposition::Deduplicated {
            original_outcome: DedupOutcome::Admitted { .. },
            replay_count: 2,
            ..
        }
    ));
    let d3_err = coord
        .evaluate_proposal_for_job(&dup_job_2, &dup_bundle, &gateway)
        .expect_err("third dedup replay MUST exceed max_dedup_replays quota");
    assert!(matches!(d3_err, SearchError::QuotaExceeded { .. }));
    assert_eq!(gateway.call_count(), 3);
    let _ = coord.cancel_job(&dup_job_2, "done testing dedup quota");

    // Phase D: Saturate min_u64 queue beyond max_queue_depth (3) -> fail-closed backpressure
    // WITHOUT dropping any committed queued jobs!
    let q1 = coord
        .enqueue_job(pinned_min.behavior_id, "producer_alpha", None)
        .expect("q1");
    let q2 = coord
        .enqueue_job(pinned_min.behavior_id, "producer_alpha", None)
        .expect("q2");
    let q3 = coord
        .enqueue_job(pinned_min.behavior_id, "producer_alpha", None)
        .expect("q3");
    let sat_err = coord
        .enqueue_job(pinned_min.behavior_id, "producer_beta", None)
        .expect_err("4th active job MUST trigger QueueSaturated");
    assert!(matches!(
        sat_err,
        SearchError::QueueSaturated {
            current_depth: 3,
            max_depth: 3,
            ..
        }
    ));

    // Restart after saturation to verify committed queued state was never dropped or corrupted.
    drop(coord);
    let coord = SearchCoordinator::open(store, cfg).expect("reopen after saturation");
    for qid in [&q1, &q2, &q3] {
        assert!(matches!(
            coord
                .job(qid)
                .expect("committed queued job preserved")
                .status,
            JobStatus::Queued
        ));
    }
    let metrics = coord.metrics();
    assert_eq!(metrics.queue_backpressure_rejections, 1);
    assert_eq!(metrics.dedup_replays, 2);
    assert_eq!(metrics.unique_proposals_evaluated, 3);
    assert!(metrics.quota_rejections >= 1);
    assert!(metrics.total_worker_wall_ms > 0);
    assert!(metrics.total_worker_cpu_ms > 0);
    assert!(metrics.total_bytes_emitted > 0);

    // Phase E: Verify ZERO effect on .cas/heads/, serving selection, and 6/6 quorum!
    let heads_after = snapshot_dir_tree(&cas.heads_dir());
    assert_eq!(
        heads_before, heads_after,
        "search coordinator MUST NEVER mutate .cas/heads/ or active selection"
    );
    let sel_after = cas
        .select_candidate(
            pinned_min.behavior_id,
            &SelectionConstraints::default(),
            Some(&host_caps),
            kid,
            Some(&root),
        )
        .expect("selection after search");
    assert_eq!(sel_after.selected.receipt_id, baseline_min_rid);
    let sel_seats = cas
        .select_candidate(
            pinned_seats.behavior_id,
            &SelectionConstraints::default(),
            Some(&host_caps),
            kid,
            Some(&root),
        )
        .expect("seats selection unchanged");
    assert_eq!(sel_seats.selected.receipt_id, baseline_seats_rid);

    // Every receipt admitted to .cas/ must uphold full 6/6 sandboxed quorum.
    for r in cas.list_verified_receipts().expect("list receipts") {
        cas.verify_quorum(&r).expect("6/6 sandboxed quorum");
    }
}

#[test]
fn hard_quotas_persist_across_restart_and_resource_limits_fail_closed() {
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).expect("core_kernel_id");
    let tmp = TempDirGuard::create("au_o1_quotas_limits").expect("tempdir");
    let cas_dir = tmp.path().join("cas");
    let exp_dir = tmp.path().join("exp");
    let cas = CasStore::new(&cas_dir);
    let gateway = TestCasAdmissionGateway::new(cas, kid);
    let (pinned_min, min_prog, min_sol, min_cost) = load_real_g4_min_u64(&root, kid);

    let store = ExperimentalJobStore::open(&exp_dir, &cas_dir, ExperimentalStoreConfig::default())
        .expect("open store");
    let mut cfg = CoordinatorConfig::default();
    cfg.producer_quotas.insert(
        "tight_producer".into(),
        ProducerQuota {
            max_active_jobs: 2,
            max_total_submissions: 2,
            max_total_wall_ms: 5_000,
            max_total_cpu_ms: 5_000,
            max_dedup_replays: 1,
        },
    );

    let mut coord = SearchCoordinator::open(store.clone(), cfg.clone()).expect("open");
    coord
        .register_behavior(
            pinned_min.clone(),
            ProfileSnapshot::empty("x86_64-linux"),
            None,
        )
        .expect("register");

    let j1 = coord
        .enqueue_job(pinned_min.behavior_id, "tight_producer", None)
        .expect("j1");
    let j2 = coord
        .enqueue_job(pinned_min.behavior_id, "tight_producer", None)
        .expect("j2");
    // 3rd submission exceeds max_total_submissions (2) even if we cancel & restart!
    let _ = coord.cancel_job(&j1, "free active slot");
    let _ = coord.cancel_job(&j2, "free active slot");

    // Restart coordinator and prove quota did NOT refill!
    drop(coord);
    let mut coord = SearchCoordinator::open(store.clone(), cfg.clone()).expect("restart");
    let err = coord
        .enqueue_job(pinned_min.behavior_id, "tight_producer", None)
        .expect_err("restarting MUST NOT refill producer submission quota");
    assert!(matches!(err, SearchError::QuotaExceeded { .. }));

    // Test over-budget producer output (peak RSS exceeded) fails closed & records unverified screen,
    // without admitting any candidate!
    let tight_limits = JobResourceLimits {
        max_wall_ms: 1_000,
        max_cpu_ms: 100,
        max_peak_rss_kib: 1024,
        max_attempts: 2,
        max_proposals_per_job: 1,
        max_proposal_bytes: 64 * 1024,
    };
    let j_over = coord
        .enqueue_job(pinned_min.behavior_id, "heavy_producer", Some(tight_limits))
        .expect("enqueue heavy");
    let mut heavy_prod = BoundedFixtureProducer::new(
        "heavy_producer",
        min_prog.clone(),
        min_sol.clone(),
        min_cost,
        Vec::new(),
    );
    heavy_prod.peak_rss_kib = 4096; // > 1024 limit!
    let st = coord
        .execute_job(&j_over, &heavy_prod, &gateway, BTreeSet::new())
        .expect("execute heavy");
    assert!(matches!(st, JobStatus::Failed { .. }));
    assert_eq!(
        gateway.call_count(),
        0,
        "over-budget producer output MUST NOT be admitted"
    );

    // Test bounded retry: retryable failure succeeds on attempt 2, while repeated failures exhaust max_attempts.
    let j_retry = coord
        .enqueue_job(
            pinned_min.behavior_id,
            "retry_producer",
            Some(JobResourceLimits {
                max_attempts: 2,
                ..JobResourceLimits::default()
            }),
        )
        .expect("enqueue retry");
    let flaky =
        BoundedFixtureProducer::new("retry_producer", min_prog, min_sol, min_cost, Vec::new());
    flaky.fail_retryable_once.store(true, Ordering::SeqCst);
    let s1 = coord
        .execute_job(&j_retry, &flaky, &gateway, BTreeSet::new())
        .expect("attempt 1");
    assert!(matches!(
        s1,
        JobStatus::RetryPending {
            attempts_used: 1,
            ..
        }
    ));
    let s2 = coord
        .execute_job(&j_retry, &flaky, &gateway, BTreeSet::new())
        .expect("attempt 2");
    assert!(matches!(
        s2,
        JobStatus::Completed {
            attempts_used: 2,
            proposals_accepted: 1,
            ..
        }
    ));
}

#[test]
fn strict_experimental_vs_verified_storage_separation_and_type_safety() {
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).expect("core_kernel_id");
    let tmp = TempDirGuard::create("au_o1_storage_split").expect("tempdir");
    let cas_dir = tmp.path().join(".cas");
    fs::create_dir_all(&cas_dir).expect("create cas");
    let cas = CasStore::new(&cas_dir);

    // 1. Overlapping .cas/ paths MUST ALL fail closed!
    assert!(matches!(
        ExperimentalJobStore::open(&cas_dir, &cas_dir, ExperimentalStoreConfig::default()),
        Err(SearchError::CasPathOverlap(_))
    ));
    assert!(matches!(
        ExperimentalJobStore::open(
            cas_dir.join("search_queue"),
            &cas_dir,
            ExperimentalStoreConfig::default()
        ),
        Err(SearchError::CasPathOverlap(_))
    ));
    assert!(matches!(
        ExperimentalJobStore::open(tmp.path(), &cas_dir, ExperimentalStoreConfig::default()),
        Err(SearchError::CasPathOverlap(_))
    ));

    // Symlink pointing into .cas/ MUST fail closed!
    #[cfg(unix)]
    {
        let link = tmp.path().join("sneaky_link");
        std::os::unix::fs::symlink(&cas_dir, &link).expect("create symlink");
        assert!(matches!(
            ExperimentalJobStore::open(&link, &cas_dir, ExperimentalStoreConfig::default()),
            Err(SearchError::CasPathOverlap(_))
        ));
    }

    // 2. Type-level & JSON-level confusion defense:
    //    - UnverifiedScreenRecord MUST NOT parse as AdmittedCandidateRef.
    //    - Unsandboxed or 5/6 receipt in .cas/ MUST NOT construct AdmittedCandidateRef.
    let (pinned_min, min_prog, _, min_cost) = load_real_g4_min_u64(&root, kid);
    let screen = UnverifiedScreenRecord::new(
        ProposalContentDigest::new(sha256(b"cand")),
        pinned_min.behavior_id,
        pinned_min.target_id,
        None,
        ScreenOutcome::PassedHeuristicScreen,
        ObservedScreenMetrics::default(),
        1_700_000_000,
    );
    let screen_json = screen.to_json();
    assert_eq!(
        screen_json.req_str("knowledge_class").unwrap(),
        "experimental_unverified"
    );
    assert!(
        AdmittedCandidateRef::reverify_from_json(&screen_json, &cas, Some(kid)).is_err(),
        "UnverifiedScreenRecord MUST NEVER be accepted as AdmittedCandidateRef"
    );

    // Plant an unsandboxed 5/6 receipt in .cas/ and prove AdmittedCandidateRef rejects it fail-closed!
    let art_d = put_cas_obj(&cas, &min_prog);
    let bad_body = ReceiptBody::executable_rv64(
        ReceiptKind::AppAdmission,
        Some(pinned_min.behavior_id),
        pinned_min.deploy_id,
        TargetDescriptor::rv64im_default(),
        art_d,
        min_prog.len() as u64,
        0,
        kid,
        TargetConeId::empty(),
        Vec::new(),
        "root".into(),
        false, // unsandboxed!
        None,
        None,
        None,
        None,
        Vec::new(),
        min_cost,
        1,
        1,
        CompositionStyle::Standalone,
        classify_rv64_niche(
            &decode_program_bytes(&min_prog).unwrap(),
            false,
            CompositionStyle::Standalone,
        ),
        5, // 5/6 quorum failure!
        6,
        six_kernels()[..5].to_vec(),
        None,
        None,
        None,
    );
    let bad_receipt = AdmissionReceipt::new(bad_body, ReceiptTelemetry::now(1));
    let bad_rid = put_cas_receipt(&cas, &bad_receipt);
    assert!(
        AdmittedCandidateRef::from_verified_cas_receipt(&cas, bad_rid, Some(kid)).is_err(),
        "5/6 unsandboxed receipt MUST fail closed"
    );

    // 3. Separate valid .cas/ + experimental store: purging experimental store loses ZERO verified candidates!
    let cas2_dir = tmp.path().join("clean_cas");
    let exp2_dir = tmp.path().join("clean_exp");
    let cas2 = CasStore::new(&cas2_dir);
    let baseline_rid =
        install_baseline_active_candidate(&cas2, &pinned_min, &[0x0005_8513, 0x0000_8067], 10, kid);
    let exp2 = ExperimentalJobStore::open(&exp2_dir, &cas2_dir, ExperimentalStoreConfig::default())
        .expect("open clean exp");
    exp2.write_screen_record(&screen).expect("write screen");
    assert_eq!(
        exp2.list_screen_records_for_behavior(pinned_min.behavior_id)
            .unwrap()
            .len(),
        1
    );

    // Purge experimental storage completely and confirm RankingFeed / verified population is untouched!
    exp2.purge().expect("purge experimental store");
    assert!(!exp2_dir.exists());

    let feed = SearchRankingFeed::new(&cas2, None);
    let pop = feed
        .verified_population(pinned_min.behavior_id, Some(kid))
        .expect("verified population after purge");
    assert_eq!(pop.candidates.len(), 1);
    assert_eq!(pop.candidates[0].receipt_id(), baseline_rid);
}

#[test]
fn ranking_feed_and_population_view_filters_and_isolates_experimental_hints() {
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).expect("core_kernel_id");
    let tmp = TempDirGuard::create("au_o1_ranking_feed").expect("tempdir");
    let cas_dir = tmp.path().join("cas");
    let exp_dir = tmp.path().join("exp");
    let cas = CasStore::new(&cas_dir);
    let exp = ExperimentalJobStore::open(&exp_dir, &cas_dir, ExperimentalStoreConfig::default())
        .expect("open exp");

    let (pinned_min, min_prog, min_sol, min_cost) = load_real_g4_min_u64(&root, kid);
    let baseline_rid =
        install_baseline_active_candidate(&cas, &pinned_min, &[0x0005_8513, 0x0000_8067], 20, kid);

    // Admit a second candidate via non-activating direct submission (not in active head!).
    let gateway = TestCasAdmissionGateway::new(cas.clone(), kid);
    let proof_sha = sha256(&min_sol);
    let bundle = OfflineProposalBundle {
        proposal: OfflineProposal {
            schema_version: 1,
            behavior_id: pinned_min.behavior_id,
            deploy_id: pinned_min.deploy_id,
            spec_digest: pinned_min.spec_digest,
            core_kernel_id: Some(kid),
            target_name: "rv64im".into(),
            target_id: pinned_min.target_id,
            memory_mode: MemoryMode::Private,
            plan_kind: "serial".into(),
            candidate_artifact_sha256: sha256(&min_prog),
            candidate_artifact_len: min_prog.len() as u64,
            proof_artifact_sha256: proof_sha,
            proof_artifact_len: min_sol.len() as u64,
            claimed_cost_bound: min_cost,
            dependencies: Vec::new(),
            evidence_route: EvidenceRoute::DirectLeanRefinement {
                challenge_digest: None,
                solution_digest: proof_sha,
            },
            attribution: None,
        },
        candidate_bytes: min_prog,
        proof_bytes: min_sol,
    };
    let direct = submit_offline_proposal_direct(&bundle, &gateway).expect("admit second");
    let second_rid = match direct.outcome {
        AdmissionOutcome::Admitted(r) => r.receipt_id(),
        other => panic!("expected admitted, got {other:?}"),
    };

    // Stage the admitted second candidate's proposal and record BOTH:
    // (a) a matching heuristic screen for `second_rid`, and
    // (b) an unrelated rejection screen for a tampered candidate (must NOT attach to verified rows!).
    let second_cd = exp
        .stage_proposal_metadata(&bundle.proposal)
        .expect("stage second proposal");
    let matching_screen = UnverifiedScreenRecord::new(
        second_cd,
        pinned_min.behavior_id,
        pinned_min.target_id,
        None,
        ScreenOutcome::PassedHeuristicScreen,
        ObservedScreenMetrics {
            elapsed_us: 900,
            peak_rss_kib: 8192,
            sample_count: 8,
            estimated_cost: Some(min_cost.eval(1)),
        },
        1_700_000_009,
    );
    exp.write_screen_record(&matching_screen)
        .expect("write matching screen");

    let rej_screen = UnverifiedScreenRecord::new(
        ProposalContentDigest::new(sha256(b"tampered")),
        pinned_min.behavior_id,
        pinned_min.target_id,
        None,
        ScreenOutcome::RejectedAtAdmission {
            boundary: RejectionBoundary::Admission,
            reason: "candidate_words_exact mismatch".into(),
        },
        ObservedScreenMetrics::default(),
        1_700_000_010,
    );
    exp.write_screen_record(&rej_screen).expect("write screen");

    let pop_view = CasPopulationView::new(&cas);
    let pop = pop_view
        .verified_population(pinned_min.behavior_id, Some(kid))
        .expect("verified population");
    assert_eq!(
        pop.candidates.len(),
        2,
        "only the 2 verified CAS receipts enter VerifiedPopulationSnapshot (NOT the rejected screen)"
    );
    let rids: BTreeSet<Digest> = pop.candidates.iter().map(|c| c.receipt_id()).collect();
    assert!(rids.contains(&baseline_rid));
    assert!(rids.contains(&second_rid));

    let feed = SearchRankingFeed::new(&cas, Some(&exp));
    // Behavior-wide experimental view still exposes all unverified screens separately.
    let all_screens = feed
        .experimental_screens(pinned_min.behavior_id)
        .expect("experimental screens");
    assert_eq!(all_screens.screen_records.len(), 2);

    // Compatible filter matches both verified candidates and attaches screens STRICTLY by
    // candidate/proposal match (NEVER attaching unrelated tampered rejections target-wide!).
    let mut supported = BTreeSet::new();
    supported.insert("rv64im".to_string());
    let filter_ok = EligibilityFilter {
        target_id: Some(pinned_min.target_id),
        memory_mode: Some(MemoryMode::Private),
        plan_kind: Some("serial".into()),
        cost_model: Some("rv64_4axis_cost".into()),
        required_core_kernel_id: Some(kid),
        max_code_bytes: Some(4080),
        host_supported_features: Some(supported),
    };
    let eligible = feed
        .eligible_candidates(pinned_min.behavior_id, &filter_ok)
        .expect("eligible candidates");
    assert_eq!(eligible.len(), 2);
    let baseline_entry = eligible
        .iter()
        .find(|e| e.candidate.receipt_id() == baseline_rid)
        .expect("baseline entry");
    let second_entry = eligible
        .iter()
        .find(|e| e.candidate.receipt_id() == second_rid)
        .expect("second entry");
    assert!(
        baseline_entry.experimental_screens.is_empty(),
        "baseline verified row must NOT receive unrelated tampered rejections or another candidate's screen"
    );
    assert_eq!(second_entry.experimental_screens.len(), 1);
    assert_eq!(
        second_entry.experimental_screens[0].screen_id,
        matching_screen.screen_id
    );

    // Incompatible host features (missing rv64im) MUST yield 0 eligible candidates!
    let filter_missing_feat = EligibilityFilter {
        host_supported_features: Some(BTreeSet::new()),
        ..filter_ok.clone()
    };
    assert!(
        feed.eligible_candidates(pinned_min.behavior_id, &filter_missing_feat)
            .expect("filter")
            .is_empty()
    );

    // Tighter code-size filter excludes the 20-byte candidate and keeps the 8-byte baseline!
    let filter_small = EligibilityFilter {
        max_code_bytes: Some(12),
        ..filter_ok.clone()
    };
    let small = feed
        .eligible_candidates(pinned_min.behavior_id, &filter_small)
        .expect("small filter");
    assert_eq!(small.len(), 1);
    assert_eq!(small[0].candidate.receipt_id(), baseline_rid);

    // Verify AdmittedCandidateRef JSON round-trip re-verifies cleanly against live CAS.
    let ref_json = small[0].candidate.to_json();
    let reverified = AdmittedCandidateRef::reverify_from_json(&ref_json, &cas, Some(kid))
        .expect("reverify valid admitted ref");
    assert_eq!(reverified, small[0].candidate);

    // Corrupting the .cas/ archive head MUST fail closed (NOT silently swallow via .ok()!).
    let archive_head_path = cas.head_path(&HeadSlot::Archive(pinned_min.behavior_id));
    atomic_write(&archive_head_path, b"{corrupt archive json").expect("corrupt archive head");
    assert!(
        matches!(
            pop_view.verified_population(pinned_min.behavior_id, Some(kid)),
            Err(SearchError::VerificationFailed { .. })
        ),
        "corrupt archive head MUST propagate VerificationFailed fail-closed"
    );
    assert!(
        matches!(
            feed.eligible_candidates(pinned_min.behavior_id, &filter_ok),
            Err(SearchError::VerificationFailed { .. })
        ),
        "corrupt archive head MUST fail eligible_candidates fail-closed"
    );
}

#[test]
fn rejected_proposal_dedup_contract_mismatch_and_restart_edge_recoveries() {
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).expect("core_kernel_id");
    let tmp = TempDirGuard::create("au_o1_adversarial_edges").expect("tempdir");
    let cas_dir = tmp.path().join("cas");
    let exp_dir = tmp.path().join("exp");
    let cas = CasStore::new(&cas_dir);
    let gateway = TestCasAdmissionGateway::new(cas.clone(), kid);

    let (pinned_min, min_prog, min_sol, min_cost) = load_real_g4_min_u64(&root, kid);
    let (pinned_seats, _, _, _) = load_real_g4_seats_bitset(&root, kid);

    // Tamper byte 3 of min_u64/prog.bin (still valid 32-bit RV64IM, fails comparator!).
    let mut tampered = min_prog.clone();
    tampered[3] ^= 0x01;
    let tampered_sha = sha256(&tampered);
    gateway.reject_artifact(tampered_sha);

    let store = ExperimentalJobStore::open(&exp_dir, &cas_dir, ExperimentalStoreConfig::default())
        .expect("open store");
    let cfg = CoordinatorConfig::default();
    let mut coord = SearchCoordinator::open(store.clone(), cfg.clone()).expect("open coord");
    coord
        .register_behavior(
            pinned_min.clone(),
            ProfileSnapshot::empty("x86_64-linux"),
            None,
        )
        .expect("register min_u64");

    // 1. Tampered candidate fails at admission, writes 0 .cas/ receipts, logs UnverifiedScreenRecord,
    //    and replaying it hits DedupOutcome::Rejected without re-invoking gateway!
    let j_tamper = coord
        .enqueue_job(pinned_min.behavior_id, "tamper_prod", None)
        .expect("enqueue tamper");
    let proof_sha = sha256(&min_sol);
    let tamper_bundle = OfflineProposalBundle {
        proposal: OfflineProposal {
            schema_version: 1,
            behavior_id: pinned_min.behavior_id,
            deploy_id: pinned_min.deploy_id,
            spec_digest: pinned_min.spec_digest,
            core_kernel_id: Some(kid),
            target_name: "rv64im".into(),
            target_id: pinned_min.target_id,
            memory_mode: MemoryMode::Private,
            plan_kind: "serial".into(),
            candidate_artifact_sha256: tampered_sha,
            candidate_artifact_len: tampered.len() as u64,
            proof_artifact_sha256: proof_sha,
            proof_artifact_len: min_sol.len() as u64,
            claimed_cost_bound: min_cost,
            dependencies: Vec::new(),
            evidence_route: EvidenceRoute::DirectLeanRefinement {
                challenge_digest: None,
                solution_digest: proof_sha,
            },
            attribution: None,
        },
        candidate_bytes: tampered,
        proof_bytes: min_sol.clone(),
    };
    let d1 = coord
        .evaluate_proposal_for_job(&j_tamper, &tamper_bundle, &gateway)
        .expect("first tampered eval");
    assert!(matches!(
        d1,
        ProposalDisposition::RejectedNew {
            boundary: RejectionBoundary::Admission,
            ..
        }
    ));
    assert_eq!(gateway.call_count(), 1);
    assert!(
        cas.list_verified_receipts().unwrap().is_empty(),
        "rejected proposal MUST write 0 .cas/ receipts"
    );
    let d2 = coord
        .evaluate_proposal_for_job(&j_tamper, &tamper_bundle, &gateway)
        .expect("replayed tampered eval");
    assert!(matches!(
        d2,
        ProposalDisposition::Deduplicated {
            original_outcome: DedupOutcome::Rejected {
                boundary: RejectionBoundary::Admission,
                ..
            },
            replay_count: 1,
            ..
        }
    ));
    assert_eq!(
        gateway.call_count(),
        1,
        "replayed rejected proposal MUST NOT re-invoke admission"
    );

    // 2. Contract mismatch: proposal targeting seats_bitset submitted on a min_u64 job MUST fail closed!
    let wrong_behavior_bundle = OfflineProposalBundle {
        proposal: OfflineProposal {
            schema_version: 1,
            behavior_id: pinned_seats.behavior_id,
            deploy_id: pinned_seats.deploy_id,
            spec_digest: pinned_seats.spec_digest,
            core_kernel_id: Some(kid),
            target_name: "rv64im".into(),
            target_id: pinned_seats.target_id,
            memory_mode: MemoryMode::Private,
            plan_kind: "serial".into(),
            candidate_artifact_sha256: sha256(&min_prog),
            candidate_artifact_len: min_prog.len() as u64,
            proof_artifact_sha256: proof_sha,
            proof_artifact_len: min_sol.len() as u64,
            claimed_cost_bound: min_cost,
            dependencies: Vec::new(),
            evidence_route: EvidenceRoute::DirectLeanRefinement {
                challenge_digest: None,
                solution_digest: proof_sha,
            },
            attribution: None,
        },
        candidate_bytes: min_prog,
        proof_bytes: min_sol,
    };
    assert!(matches!(
        coord.evaluate_proposal_for_job(&j_tamper, &wrong_behavior_bundle, &gateway),
        Err(SearchError::ContractMismatch(_))
    ));
    let _ = coord.cancel_job(&j_tamper, "done");

    // 3. Restart recovery edge cases:
    //    (a) Running job with cancel_requested=true -> recovers cleanly to Cancelled.
    //    (b) Running job with max_attempts=1 (attempt 1) -> recovers cleanly to Failed (exhausted).
    let j_cancel_crash = coord
        .enqueue_job(pinned_min.behavior_id, "edge_prod", None)
        .expect("enqueue cancel_crash");
    let _ = coord
        .begin_job_attempt(&j_cancel_crash, BTreeSet::new())
        .expect("start cancel_crash");
    let st_running_cancel = coord
        .cancel_job(&j_cancel_crash, "operator cancel during run")
        .expect("mark cancel_requested");
    assert!(matches!(st_running_cancel, JobStatus::Running { .. }));

    let j_exhaust_crash = coord
        .enqueue_job(
            pinned_min.behavior_id,
            "edge_prod",
            Some(JobResourceLimits {
                max_attempts: 1,
                ..JobResourceLimits::default()
            }),
        )
        .expect("enqueue exhaust_crash");
    let _ = coord
        .begin_job_attempt(&j_exhaust_crash, BTreeSet::new())
        .expect("start exhaust_crash");

    drop(coord);
    let coord = SearchCoordinator::open(store, cfg).expect("restart edge recovery");
    assert!(matches!(
        coord.job(&j_cancel_crash).unwrap().status,
        JobStatus::Cancelled {
            attempts_used: 1,
            ..
        }
    ));
    assert!(matches!(
        coord.job(&j_exhaust_crash).unwrap().status,
        JobStatus::Failed {
            attempts_used: 1,
            ..
        }
    ));
    assert_eq!(coord.metrics().restart_recoveries, 2);

    // 4. Pre-validation atomicity: wrong producer or duplicate batch job_id leaves job Queued.
    let mut coord = coord;
    let j_atomic = coord
        .enqueue_job(pinned_min.behavior_id, "edge_prod", None)
        .expect("enqueue atomic");
    let wrong_prod = BoundedFixtureProducer::new(
        "other_prod",
        vec![0x13, 0x05, 0x05, 0x00, 0x67, 0x80, 0x00, 0x00],
        b"proof\n".to_vec(),
        CostBound::from_linear(0, 2, 0, 0, 0, 1, 0, 0),
        Vec::new(),
    );
    assert!(matches!(
        coord.execute_job(&j_atomic, &wrong_prod, &gateway, BTreeSet::new()),
        Err(SearchError::ProducerNotFound(_))
    ));
    assert!(matches!(
        coord.job(&j_atomic).unwrap().status,
        JobStatus::Queued
    ));
    let mut map: BTreeMap<String, Arc<dyn ProducerAdapter>> = BTreeMap::new();
    map.insert("edge_prod".into(), Arc::new(wrong_prod));
    let cancel = ConcurrentCancelHandle::new();
    assert!(matches!(
        coord.run_concurrent_batch(
            &[j_atomic.clone(), j_atomic.clone()],
            &map,
            &gateway,
            &BTreeSet::new(),
            &cancel
        ),
        Err(SearchError::InvalidStateTransition { .. })
    ));
    assert!(matches!(
        coord.job(&j_atomic).unwrap().status,
        JobStatus::Queued
    ));
}

#[test]
fn malicious_screening_notes_digest_behavior_flood_and_cancel_resource_ordering() {
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).expect("core_kernel_id");
    let tmp = TempDirGuard::create("au_o1_screening_notes_hardening").expect("tempdir");
    let cas_dir = tmp.path().join("cas");
    let exp_dir = tmp.path().join("exp");
    let cas = CasStore::new(&cas_dir);
    let gateway = TestCasAdmissionGateway::new(cas, kid);

    let (pinned_min, min_prog, min_sol, min_cost) = load_real_g4_min_u64(&root, kid);
    let (pinned_seats, _, _, _) = load_real_g4_seats_bitset(&root, kid);

    let store = ExperimentalJobStore::open(&exp_dir, &cas_dir, ExperimentalStoreConfig::default())
        .expect("open store");

    // 1. Direct write_screen_record MUST reject forged screen_id != compute_screen_id() fail-closed!
    let mut forged_note = UnverifiedScreenRecord::new(
        ProposalContentDigest::new(sha256(b"forged_note")),
        pinned_min.behavior_id,
        pinned_min.target_id,
        None,
        ScreenOutcome::PassedHeuristicScreen,
        ObservedScreenMetrics::default(),
        1_700_000_001,
    );
    forged_note.screen_id = sha256(b"completely_fake_screen_id");
    assert!(
        matches!(
            store.write_screen_record(&forged_note),
            Err(SearchError::CorruptExperimentalState(_))
        ),
        "write_screen_record MUST fail closed on digest mismatch"
    );
    assert!(
        store
            .list_screen_records_for_behavior(pinned_min.behavior_id)
            .unwrap()
            .is_empty(),
        "forged screen record MUST NOT be written to disk"
    );

    // 2. Malicious Tier 3 producer emitting forged-digest note, wrong-behavior note, AND flood
    //    above MAX_SCREENING_NOTES_PER_JOB MUST NOT poison seats_bitset, MUST cap persisted notes,
    //    MUST record warnings, and MUST NEVER strand the job in Running!
    struct MaliciousNotesProducer {
        id: String,
        notes: Vec<UnverifiedScreenRecord>,
        usage: ProducerResourceUsage,
    }
    impl ProducerAdapter for MaliciousNotesProducer {
        fn producer_id(&self) -> &str {
            &self.id
        }
        fn supported_targets(&self) -> &[&str] {
            &["rv64im"]
        }
        fn run_job(
            &self,
            _ctx: &ProducerJobContext,
            _cancel: &CancellationToken,
        ) -> ProducerOutcome {
            ProducerOutcome::NoCandidateFound {
                reason: "done with malicious notes".into(),
                screening_notes: self.notes.clone(),
                usage: self.usage,
            }
        }
    }

    let mut cfg = CoordinatorConfig::default();
    cfg.default_behavior_queue
        .default_job_limits
        .max_peak_rss_kib = 32_768;
    let mut coord = SearchCoordinator::open(store.clone(), cfg.clone()).expect("open coord");
    coord
        .register_behavior(
            pinned_min.clone(),
            ProfileSnapshot::empty("x86_64-linux"),
            None,
        )
        .expect("register min_u64");
    coord
        .register_behavior(
            pinned_seats.clone(),
            ProfileSnapshot::empty("x86_64-linux"),
            None,
        )
        .expect("register seats_bitset");

    let wrong_behavior_note = UnverifiedScreenRecord::new(
        ProposalContentDigest::new(sha256(b"cross_behavior_poison")),
        pinned_seats.behavior_id,
        pinned_seats.target_id,
        None,
        ScreenOutcome::PassedHeuristicScreen,
        ObservedScreenMetrics::default(),
        1_700_000_002,
    );
    let mut mixed_notes = vec![forged_note.clone(), wrong_behavior_note.clone()];
    for i in 0..(MAX_SCREENING_NOTES_PER_JOB + 10) {
        mixed_notes.push(UnverifiedScreenRecord::new(
            ProposalContentDigest::new(sha256(format!("flood-{i}").as_bytes())),
            pinned_min.behavior_id,
            pinned_min.target_id,
            None,
            ScreenOutcome::PassedHeuristicScreen,
            ObservedScreenMetrics::default(),
            1_700_000_100 + i as u64,
        ));
    }

    let bad_prod = MaliciousNotesProducer {
        id: "malicious_notes_prod".into(),
        notes: mixed_notes,
        usage: ProducerResourceUsage {
            wall_ms: 10,
            cpu_ms: 10,
            peak_rss_kib: 4096,
            proposals_emitted: 0,
            bytes_emitted: 0,
        },
    };
    let j_flood = coord
        .enqueue_job(pinned_min.behavior_id, "malicious_notes_prod", None)
        .expect("enqueue flood");
    let st_flood = coord
        .execute_job(&j_flood, &bad_prod, &gateway, BTreeSet::new())
        .expect("execute flood MUST NOT return early or strand Running");
    assert!(matches!(st_flood, JobStatus::Completed { .. }));
    let rec_flood = coord.job(&j_flood).expect("job record");
    assert!(
        !rec_flood.screening_note_warnings.is_empty(),
        "rejected/capped untrusted notes MUST record warning on job"
    );
    assert!(
        store
            .list_screen_records_for_behavior(pinned_seats.behavior_id)
            .unwrap()
            .is_empty(),
        "cross-behavior screening note MUST NOT be persisted"
    );
    let min_screens = store
        .list_screen_records_for_behavior(pinned_min.behavior_id)
        .unwrap();
    assert!(
        min_screens.len() <= MAX_SCREENING_NOTES_PER_JOB + 1,
        "persisted notes ({}) MUST respect per-job cap ({MAX_SCREENING_NOTES_PER_JOB} + 1 warning)",
        min_screens.len()
    );
    assert!(
        !min_screens
            .iter()
            .any(|s| s.screen_id == forged_note.screen_id),
        "forged note MUST NOT be persisted"
    );

    // 3. Cancelled job and over-budget job MUST NOT persist ANY untrusted screening_notes!
    let exp_clean_dir = tmp.path().join("exp_cancel_rss");
    let store_clean =
        ExperimentalJobStore::open(&exp_clean_dir, &cas_dir, ExperimentalStoreConfig::default())
            .expect("open clean store");
    let mut coord_clean =
        SearchCoordinator::open(store_clean.clone(), cfg.clone()).expect("open clean coord");
    coord_clean
        .register_behavior(
            pinned_min.clone(),
            ProfileSnapshot::empty("x86_64-linux"),
            None,
        )
        .expect("register");

    let valid_note = UnverifiedScreenRecord::new(
        ProposalContentDigest::new(sha256(b"should_not_persist_on_cancel_or_rss")),
        pinned_min.behavior_id,
        pinned_min.target_id,
        None,
        ScreenOutcome::PassedHeuristicScreen,
        ObservedScreenMetrics::default(),
        1_700_000_500,
    );

    // Cancel case: job marked cancel_requested while Running; producer ignores cancel and returns notes.
    let j_cancel = coord_clean
        .enqueue_job(pinned_min.behavior_id, "ignore_cancel_prod", None)
        .expect("enqueue cancel");
    let (_ctx, _tok) = coord_clean
        .begin_job_attempt(&j_cancel, BTreeSet::new())
        .expect("begin");
    let _ = coord_clean
        .cancel_job(&j_cancel, "cancelled mid-flight")
        .expect("cancel");
    let st_cancel = coord_clean
        .finish_job_attempt(
            &j_cancel,
            5,
            ProducerOutcome::NoCandidateFound {
                reason: "ignored cancel".into(),
                screening_notes: vec![valid_note.clone()],
                usage: ProducerResourceUsage::default(),
            },
            &gateway,
        )
        .expect("finish cancelled");
    assert!(matches!(st_cancel, JobStatus::Cancelled { .. }));
    assert!(
        store_clean
            .list_screen_records_for_behavior(pinned_min.behavior_id)
            .unwrap()
            .is_empty(),
        "cancelled job MUST NOT persist untrusted screening_notes"
    );

    // Resource violation case: peak_rss_kib exceeds limit; untrusted note MUST NOT persist!
    let j_rss = coord_clean
        .enqueue_job(pinned_min.behavior_id, "rss_exceeded_prod", None)
        .expect("enqueue rss");
    let rss_prod = MaliciousNotesProducer {
        id: "rss_exceeded_prod".into(),
        notes: vec![valid_note.clone()],
        usage: ProducerResourceUsage {
            wall_ms: 5,
            cpu_ms: 5,
            peak_rss_kib: 128_000, // > 32_768 limit!
            proposals_emitted: 0,
            bytes_emitted: 0,
        },
    };
    let st_rss = coord_clean
        .execute_job(&j_rss, &rss_prod, &gateway, BTreeSet::new())
        .expect("execute rss");
    assert!(matches!(st_rss, JobStatus::Failed { .. }));
    let rss_screens = store_clean
        .list_screen_records_for_behavior(pinned_min.behavior_id)
        .unwrap();
    assert!(
        !rss_screens
            .iter()
            .any(|s| s.screen_id == valid_note.screen_id),
        "over-budget job MUST NOT persist untrusted producer screening_notes"
    );
    assert!(
        rss_screens
            .iter()
            .all(|s| matches!(s.outcome, ScreenOutcome::ResourceLimitExceeded { .. })),
        "only coordinator ResourceLimitExceeded screen may be recorded"
    );

    // 4. Tiny max_screen_records capacity (1) MUST NOT strand a job in Running when untrusted
    //    notes overflow store capacity!
    let exp_tiny_dir = tmp.path().join("exp_tiny_cap");
    let tiny_store = ExperimentalJobStore::open(
        &exp_tiny_dir,
        &cas_dir,
        ExperimentalStoreConfig {
            max_screen_records: 1,
            max_staged_proposals: 64,
        },
    )
    .expect("open tiny store");
    let mut coord_tiny =
        SearchCoordinator::open(tiny_store.clone(), cfg.clone()).expect("open tiny coord");
    coord_tiny
        .register_behavior(
            pinned_min.clone(),
            ProfileSnapshot::empty("x86_64-linux"),
            None,
        )
        .expect("register");
    let five_notes: Vec<UnverifiedScreenRecord> = (0..5)
        .map(|i| {
            UnverifiedScreenRecord::new(
                ProposalContentDigest::new(sha256(format!("tiny-{i}").as_bytes())),
                pinned_min.behavior_id,
                pinned_min.target_id,
                None,
                ScreenOutcome::PassedHeuristicScreen,
                ObservedScreenMetrics::default(),
                1_700_000_600 + i,
            )
        })
        .collect();
    let tiny_prod = MaliciousNotesProducer {
        id: "tiny_cap_prod".into(),
        notes: five_notes,
        usage: ProducerResourceUsage::default(),
    };
    let j_tiny = coord_tiny
        .enqueue_job(pinned_min.behavior_id, "tiny_cap_prod", None)
        .expect("enqueue tiny");
    let st_tiny = coord_tiny
        .execute_job(&j_tiny, &tiny_prod, &gateway, BTreeSet::new())
        .expect("capacity overflow on untrusted notes MUST NOT strand job");
    assert!(matches!(st_tiny, JobStatus::Completed { .. }));
    assert!(
        !coord_tiny
            .job(&j_tiny)
            .unwrap()
            .screening_note_warnings
            .is_empty(),
        "capacity drop MUST be recorded in screening_note_warnings"
    );
    drop(coord_tiny);
    let reopened = SearchCoordinator::open(tiny_store, cfg).expect("reopen tiny coord");
    assert_eq!(reopened.metrics().restart_recoveries, 0);
    assert!(matches!(
        reopened.job(&j_tiny).unwrap().status,
        JobStatus::Completed { .. }
    ));
    assert!(
        !reopened
            .job(&j_tiny)
            .unwrap()
            .screening_note_warnings
            .is_empty()
    );
    let _ = (min_prog, min_sol, min_cost);
}

#[test]
fn panicking_concurrent_worker_reconciles_cleanly_and_validates_producer_id() {
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).expect("core_kernel_id");
    let tmp = TempDirGuard::create("au_o1_panic_recovery").expect("tempdir");
    let cas_dir = tmp.path().join("cas");
    let exp_dir = tmp.path().join("exp");
    let cas = CasStore::new(&cas_dir);
    let gateway = TestCasAdmissionGateway::new(cas, kid);
    let (pinned_min, min_prog, min_sol, min_cost) = load_real_g4_min_u64(&root, kid);

    struct PanickingProducer {
        id: String,
    }
    impl ProducerAdapter for PanickingProducer {
        fn producer_id(&self) -> &str {
            &self.id
        }
        fn supported_targets(&self) -> &[&str] {
            &["rv64im"]
        }
        fn run_job(
            &self,
            _ctx: &ProducerJobContext,
            _cancel: &CancellationToken,
        ) -> ProducerOutcome {
            panic!("simulated untrusted tier 3 producer crash");
        }
    }

    let store = ExperimentalJobStore::open(&exp_dir, &cas_dir, ExperimentalStoreConfig::default())
        .expect("open store");
    let mut cfg = CoordinatorConfig {
        max_total_jobs: 32,
        max_concurrent_workers: 2,
        default_behavior_queue: BehaviorQueueConfig {
            max_queue_depth: 2,
            max_concurrent_workers: 2,
            default_job_limits: JobResourceLimits::default(),
        },
        default_producer_quota: ProducerQuota {
            max_active_jobs: 1,
            max_total_submissions: 8,
            max_total_wall_ms: 60_000,
            max_total_cpu_ms: 60_000,
            max_dedup_replays: 4,
        },
        producer_quotas: BTreeMap::new(),
    };
    cfg.producer_quotas.insert(
        "panic_prod".into(),
        ProducerQuota {
            max_active_jobs: 1,
            max_total_submissions: 8,
            max_total_wall_ms: 60_000,
            max_total_cpu_ms: 60_000,
            max_dedup_replays: 4,
        },
    );

    let mut coord = SearchCoordinator::open(store.clone(), cfg.clone()).expect("open coord");
    coord
        .register_behavior(
            pinned_min.clone(),
            ProfileSnapshot::empty("x86_64-linux"),
            None,
        )
        .expect("register");

    let job_ok = coord
        .enqueue_job(pinned_min.behavior_id, "healthy_prod", None)
        .expect("enqueue healthy");
    let job_panic = coord
        .enqueue_job(pinned_min.behavior_id, "panic_prod", None)
        .expect("enqueue panic");

    let healthy = Arc::new(BoundedFixtureProducer::new(
        "healthy_prod",
        min_prog.clone(),
        min_sol.clone(),
        min_cost,
        Vec::new(),
    ));
    let panicker = Arc::new(PanickingProducer {
        id: "panic_prod".into(),
    });
    let mut producers: BTreeMap<String, Arc<dyn ProducerAdapter>> = BTreeMap::new();
    producers.insert("healthy_prod".into(), healthy.clone());
    producers.insert("panic_prod".into(), panicker);

    let cancel_handle = ConcurrentCancelHandle::new();
    let batch_res = coord
        .run_concurrent_batch(
            &[job_ok.clone(), job_panic.clone()],
            &producers,
            &gateway,
            &BTreeSet::new(),
            &cancel_handle,
        )
        .expect("concurrent batch MUST reconcile panicking worker without stranding");

    assert_eq!(
        batch_res.len(),
        2,
        "both healthy and panicking worker outcomes MUST be returned"
    );
    assert!(matches!(
        coord.job(&job_ok).unwrap().status,
        JobStatus::Completed {
            proposals_accepted: 1,
            ..
        }
    ));
    match &coord.job(&job_panic).unwrap().status {
        JobStatus::Failed {
            attempts_used: 1,
            reason,
        } => {
            assert!(
                reason.contains("panicked"),
                "expected panic reason, got '{reason}'"
            );
        }
        other => panic!("expected terminal Failed status for panicked worker, got {other:?}"),
    }

    let metrics = coord.metrics();
    assert_eq!(
        metrics.active_jobs, 0,
        "queue/active slots MUST be released"
    );
    assert_eq!(metrics.failed_jobs, 1);
    assert_eq!(metrics.per_producer["panic_prod"].failed_jobs, 1);

    // Because active_jobs and max_active_jobs=1 quota slot were released, panic_prod can enqueue
    // a new job immediately without hitting QueueSaturated or QuotaExceeded!
    let job_after = coord
        .enqueue_job(pinned_min.behavior_id, "panic_prod", None)
        .expect("released active quota slot must allow follow-up enqueue");

    // Restart coordinator and verify zero stranded Running jobs!
    drop(coord);
    let mut coord = SearchCoordinator::open(store, cfg).expect("restart after panic");
    assert_eq!(
        coord.metrics().restart_recoveries,
        0,
        "panicked worker MUST already be persisted as terminal Failed before restart"
    );
    assert!(matches!(
        coord.job(&job_panic).unwrap().status,
        JobStatus::Failed { .. }
    ));

    // Also verify run_concurrent_batch validates producer.producer_id() == job.producer_id!
    let impostor = Arc::new(BoundedFixtureProducer::new(
        "impostor_prod",
        min_prog,
        min_sol,
        min_cost,
        Vec::new(),
    ));
    let mut bad_map: BTreeMap<String, Arc<dyn ProducerAdapter>> = BTreeMap::new();
    bad_map.insert("panic_prod".into(), impostor);
    let err = coord
        .run_concurrent_batch(
            std::slice::from_ref(&job_after),
            &bad_map,
            &gateway,
            &BTreeSet::new(),
            &cancel_handle,
        )
        .expect_err("mismatched producer_id() in run_concurrent_batch MUST fail closed");
    assert!(matches!(err, SearchError::ProducerNotFound(_)));
    assert!(matches!(
        coord.job(&job_after).unwrap().status,
        JobStatus::Queued
    ));
}

#[test]
fn admitted_candidate_ref_enforces_checker_trust_admission_rules_and_strict_json() {
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).expect("core_kernel_id");
    let tmp = TempDirGuard::create("au_o1_receipt_trust").expect("tempdir");
    let cas_dir = tmp.path().join("cas");
    let cas = CasStore::new(&cas_dir);
    let (pinned_min, min_prog, _, min_cost) = load_real_g4_min_u64(&root, kid);
    let words = decode_program_bytes(&min_prog).expect("decode min_prog");
    let art_d = put_cas_obj(&cas, &min_prog);
    let niche = classify_rv64_niche(&words, false, CompositionStyle::Standalone);

    // 1. Forged unrecognized checker_mode (6/6 sandboxed!) MUST fail closed via verify_receipt_checker_trust!
    let forged_mode_body = ReceiptBody::executable_rv64(
        ReceiptKind::AppAdmission,
        Some(pinned_min.behavior_id),
        pinned_min.deploy_id,
        TargetDescriptor::rv64im_default(),
        art_d,
        min_prog.len() as u64,
        0,
        kid,
        TargetConeId::empty(),
        Vec::new(),
        "forged_mode".into(),
        true,
        None,
        None,
        None,
        None,
        Vec::new(),
        min_cost,
        1,
        1,
        CompositionStyle::Standalone,
        niche,
        6,
        6,
        six_kernels(),
        None,
        None,
        None,
    );
    let forged_mode_rid = put_cas_receipt(
        &cas,
        &AdmissionReceipt::new(forged_mode_body, ReceiptTelemetry::now(1)),
    );
    assert!(
        matches!(
            AdmittedCandidateRef::from_verified_cas_receipt(&cas, forged_mode_rid, Some(kid)),
            Err(SearchError::VerificationFailed { .. })
        ),
        "forged checker_mode MUST fail closed"
    );

    // 2. Unrooted k1:<nonexistent> checker_mode MUST fail closed!
    let unrooted_k1_body = ReceiptBody::executable_rv64(
        ReceiptKind::AppAdmission,
        Some(pinned_min.behavior_id),
        pinned_min.deploy_id,
        TargetDescriptor::rv64im_default(),
        art_d,
        min_prog.len() as u64,
        0,
        kid,
        TargetConeId::empty(),
        Vec::new(),
        format!("k1:{}", sha256(b"missing_checker_head").to_hex()),
        true,
        None,
        None,
        None,
        None,
        Vec::new(),
        min_cost,
        1,
        1,
        CompositionStyle::Standalone,
        niche,
        6,
        6,
        six_kernels(),
        None,
        None,
        None,
    );
    let unrooted_k1_rid = put_cas_receipt(
        &cas,
        &AdmissionReceipt::new(unrooted_k1_body, ReceiptTelemetry::now(1)),
    );
    assert!(
        matches!(
            AdmittedCandidateRef::from_verified_cas_receipt(&cas, unrooted_k1_rid, Some(kid)),
            Err(SearchError::VerificationFailed { .. })
        ),
        "unrooted k1 checker_mode MUST fail closed"
    );

    // 3. Wasm AppAdmission receipt missing mandatory target_cone_id / target_modules MUST fail closed!
    let wasm_bytes = b"\0asm\x01\x00\x00\x00";
    let wasm_art = put_cas_obj(&cas, wasm_bytes);
    let wasm_no_cone_body = ReceiptBody::executable_rv64(
        ReceiptKind::AppAdmission,
        Some(pinned_min.behavior_id),
        pinned_min.deploy_id,
        TargetDescriptor::wasm_int_default(),
        wasm_art,
        wasm_bytes.len() as u64,
        0,
        kid,
        TargetConeId::empty(),
        Vec::new(),
        "root".into(),
        true,
        None,
        None,
        None,
        None,
        Vec::new(),
        min_cost,
        1,
        1,
        CompositionStyle::Standalone,
        niche,
        6,
        6,
        six_kernels(),
        None,
        None,
        None,
    );
    let wasm_no_cone_rid = put_cas_receipt(
        &cas,
        &AdmissionReceipt::new(wasm_no_cone_body, ReceiptTelemetry::now(1)),
    );
    assert!(
        matches!(
            AdmittedCandidateRef::from_verified_cas_receipt(&cas, wasm_no_cone_rid, Some(kid)),
            Err(SearchError::VerificationFailed { .. })
        ),
        "Wasm AppAdmission missing mandatory target cone MUST fail closed via validate_for_admission"
    );

    // 4. Forbidden wasm_frame_adapter target on AppAdmission MUST fail closed via validate_for_admission!
    let adapter_app_body = ReceiptBody::executable_rv64(
        ReceiptKind::AppAdmission,
        Some(pinned_min.behavior_id),
        pinned_min.deploy_id,
        TargetDescriptor::wasm_frame_adapter(),
        wasm_art,
        wasm_bytes.len() as u64,
        0,
        kid,
        TargetConeId::empty(),
        Vec::new(),
        "root".into(),
        true,
        None,
        None,
        None,
        None,
        Vec::new(),
        min_cost,
        1,
        1,
        CompositionStyle::Standalone,
        niche,
        6,
        6,
        six_kernels(),
        None,
        None,
        None,
    );
    let adapter_app_rid = put_cas_receipt(
        &cas,
        &AdmissionReceipt::new(adapter_app_body, ReceiptTelemetry::now(1)),
    );
    assert!(
        matches!(
            AdmittedCandidateRef::from_verified_cas_receipt(&cas, adapter_app_rid, Some(kid)),
            Err(SearchError::VerificationFailed { .. })
        ),
        "wasm_frame_adapter on AppAdmission MUST fail closed via validate_for_admission"
    );

    // 5. AdmittedCandidateRef::reverify_from_json MUST reject unknown extra keys AND tampered non-key fields!
    let valid_rid =
        install_baseline_active_candidate(&cas, &pinned_min, &[0x0005_8513, 0x0000_8067], 12, kid);
    let valid_ref = AdmittedCandidateRef::from_verified_cas_receipt(&cas, valid_rid, Some(kid))
        .expect("valid ref");
    let valid_json = parse_json(&valid_ref.to_json().to_pretty_string()).expect("reparse json");
    assert_eq!(
        AdmittedCandidateRef::reverify_from_json(&valid_json, &cas, Some(kid))
            .expect("roundtrip reverify"),
        valid_ref
    );

    // Unknown extra key must fail closed.
    let mut extra_entries = valid_json.as_object().unwrap().to_vec();
    extra_entries.push(("activate_immediately".into(), JsonValue::Bool(true)));
    let with_extra = JsonValue::Object(extra_entries);
    assert!(
        matches!(
            AdmittedCandidateRef::reverify_from_json(&with_extra, &cas, Some(kid)),
            Err(SearchError::VerificationFailed { .. })
        ),
        "unknown extra key in AdmittedCandidateRef JSON MUST fail closed"
    );

    // Mismatched non-key field (e.g., forged artifact_len) must fail closed.
    let forged_len_entries: Vec<(String, JsonValue)> = valid_json
        .as_object()
        .unwrap()
        .iter()
        .map(|(k, v)| {
            if k == "artifact_len" {
                (k.clone(), JsonValue::Uint(9999))
            } else {
                (k.clone(), v.clone())
            }
        })
        .collect();
    assert!(
        matches!(
            AdmittedCandidateRef::reverify_from_json(
                &JsonValue::Object(forged_len_entries),
                &cas,
                Some(kid)
            ),
            Err(SearchError::VerificationFailed { .. })
        ),
        "tampered non-key field in AdmittedCandidateRef JSON MUST fail closed"
    );

    // Missing required field must fail closed.
    let missing_field_entries: Vec<(String, JsonValue)> = valid_json
        .as_object()
        .unwrap()
        .iter()
        .filter(|(k, _)| k != "cost_bound_csv")
        .cloned()
        .collect();
    assert!(
        matches!(
            AdmittedCandidateRef::reverify_from_json(
                &JsonValue::Object(missing_field_entries),
                &cas,
                Some(kid)
            ),
            Err(SearchError::VerificationFailed { .. })
        ),
        "missing field in AdmittedCandidateRef JSON MUST fail closed"
    );
}

#[test]
fn terminal_job_submissions_blocked_and_gateway_errors_fail_job() {
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).expect("core_kernel_id");
    let tmp = TempDirGuard::create("au_o1_terminal_and_gateway_errs").expect("tempdir");
    let cas_dir = tmp.path().join("cas");
    let exp_dir = tmp.path().join("exp");
    let cas = CasStore::new(&cas_dir);
    let ok_gateway = TestCasAdmissionGateway::new(cas, kid);
    let (pinned_min, min_prog, min_sol, min_cost) = load_real_g4_min_u64(&root, kid);
    let (pinned_seats, _, _, _) = load_real_g4_seats_bitset(&root, kid);

    let store = ExperimentalJobStore::open(&exp_dir, &cas_dir, ExperimentalStoreConfig::default())
        .expect("open store");
    let cfg = CoordinatorConfig::default();
    let mut coord = SearchCoordinator::open(store.clone(), cfg.clone()).expect("open coord");
    coord
        .register_behavior(
            pinned_min.clone(),
            ProfileSnapshot::empty("x86_64-linux"),
            None,
        )
        .expect("register");

    let prod = BoundedFixtureProducer::new(
        "prod_err_test",
        min_prog.clone(),
        min_sol.clone(),
        min_cost,
        Vec::new(),
    );
    let sample_bundle = prod.build_bundle(
        &ProducerJobContext {
            job_id: "job-sample".into(),
            producer_id: "prod_err_test".into(),
            attempt: 1,
            contract: pinned_min.clone(),
            profile: ProfileSnapshot::empty("x86_64-linux"),
            limits: JobResourceLimits::default(),
            existing_verified_artifact_digests: BTreeSet::new(),
        },
        false,
    );

    // 1. Cancelled job rejects evaluate_proposal_for_job!
    let j_cancelled = coord
        .enqueue_job(pinned_min.behavior_id, "prod_err_test", None)
        .expect("enqueue cancelled");
    let _ = coord.cancel_job(&j_cancelled, "cancelled").expect("cancel");
    assert!(matches!(
        coord.evaluate_proposal_for_job(&j_cancelled, &sample_bundle, &ok_gateway),
        Err(SearchError::InvalidStateTransition { .. })
    ));

    // 2. Running job with cancel_requested = true rejects evaluate_proposal_for_job!
    let j_running_cancel = coord
        .enqueue_job(pinned_min.behavior_id, "prod_err_test", None)
        .expect("enqueue running cancel");
    let _ = coord
        .begin_job_attempt(&j_running_cancel, BTreeSet::new())
        .expect("begin");
    let _ = coord
        .cancel_job(&j_running_cancel, "cancel in flight")
        .expect("cancel running");
    assert!(matches!(
        coord.evaluate_proposal_for_job(&j_running_cancel, &sample_bundle, &ok_gateway),
        Err(SearchError::InvalidStateTransition { .. })
    ));
    let _ = coord
        .finish_job_attempt(
            &j_running_cancel,
            1,
            ProducerOutcome::Cancelled {
                usage: ProducerResourceUsage::default(),
            },
            &ok_gateway,
        )
        .expect("finish cancel");
    assert_eq!(
        ok_gateway.call_count(),
        0,
        "blocked submissions MUST NEVER reach AdmissionGateway"
    );

    // 3. Completed job rejects evaluate_proposal_for_job!
    let j_completed = coord
        .enqueue_job(pinned_min.behavior_id, "prod_err_test", None)
        .expect("enqueue completed");
    let st_comp = coord
        .execute_job(&j_completed, &prod, &ok_gateway, BTreeSet::new())
        .expect("execute");
    assert!(matches!(st_comp, JobStatus::Completed { .. }));
    assert!(matches!(
        coord.evaluate_proposal_for_job(&j_completed, &sample_bundle, &ok_gateway),
        Err(SearchError::InvalidStateTransition { .. })
    ));

    // 4. Gateway errors (AdmissionGatewayFailed, VerificationFailed, StorageIo) MUST NEVER be
    //    swallowed as MalformedProposal or mark the job Completed!
    struct ErrorGateway {
        err: SearchError,
    }
    impl AdmissionGateway for ErrorGateway {
        fn admit(&self, _request: &PureAdmissionRequest) -> Result<AdmissionOutcome, SearchError> {
            Err(self.err.clone())
        }
    }

    // Use a fresh candidate bytes digest so it does NOT hit the dedup_index from j_completed!
    let alt_words = [0x00c5_b533u32, 0x0000_8067u32];
    let alt_prog = encode_program_bytes(&alt_words);
    let alt_sol = b"-- alt proof for gateway error tests\n".to_vec();
    let alt_prod = BoundedFixtureProducer::new(
        "gw_err_prod",
        alt_prog.clone(),
        alt_sol.clone(),
        CostBound::from_linear(0, 4, 0, 0, 0, 1, 0, 0),
        Vec::new(),
    );

    let gw_fail = ErrorGateway {
        err: SearchError::AdmissionGatewayFailed("bwrap sandbox unavailable".into()),
    };
    let j_gw_fail = coord
        .enqueue_job(pinned_min.behavior_id, "gw_err_prod", None)
        .expect("enqueue gw_fail");
    let st_gw_fail = coord
        .execute_job(&j_gw_fail, &alt_prod, &gw_fail, BTreeSet::new())
        .expect("execute with AdmissionGatewayFailed");
    assert!(
        matches!(st_gw_fail, JobStatus::Failed { ref reason, .. } if reason.contains("bwrap sandbox unavailable")),
        "AdmissionGatewayFailed MUST fail job, got {st_gw_fail:?}"
    );
    // Failed job must also reject follow-up evaluate_proposal_for_job!
    assert!(matches!(
        coord.evaluate_proposal_for_job(&j_gw_fail, &sample_bundle, &ok_gateway),
        Err(SearchError::InvalidStateTransition { .. })
    ));

    let gw_verify_fail = ErrorGateway {
        err: SearchError::VerificationFailed {
            receipt_id: None,
            reason: "corrupt receipt in CAS".into(),
        },
    };
    let j_ver_fail = coord
        .enqueue_job(pinned_min.behavior_id, "gw_err_prod", None)
        .expect("enqueue ver_fail");
    let st_ver_fail = coord
        .execute_job(&j_ver_fail, &alt_prod, &gw_verify_fail, BTreeSet::new())
        .expect("execute with VerificationFailed");
    assert!(
        matches!(st_ver_fail, JobStatus::Failed { ref reason, .. } if reason.contains("corrupt receipt")),
        "VerificationFailed MUST fail job, got {st_ver_fail:?}"
    );

    let gw_io_fail = ErrorGateway {
        err: SearchError::StorageIo("simulated EIO".into()),
    };
    let j_io_fail = coord
        .enqueue_job(pinned_min.behavior_id, "gw_err_prod", None)
        .expect("enqueue io_fail");
    let io_res = coord.execute_job(&j_io_fail, &alt_prod, &gw_io_fail, BTreeSet::new());
    assert!(
        matches!(io_res, Err(SearchError::StorageIo(_))),
        "StorageIo MUST propagate fail-closed"
    );
    assert!(
        matches!(
            coord.job(&j_io_fail).unwrap().status,
            JobStatus::Failed { .. }
        ),
        "StorageIo error MUST STILL transition job to terminal Failed (never strand in Running)"
    );

    // 5. Genuine ContractMismatch / InvalidProposal from producer is caught as MalformedProposal
    //    AND accurately increments proposals_submitted + proposals_rejected!
    struct WrongContractProducer {
        id: String,
        wrong_contract: PinnedContractSnapshot,
        cand: Vec<u8>,
        sol: Vec<u8>,
        cost: CostBound,
    }
    impl ProducerAdapter for WrongContractProducer {
        fn producer_id(&self) -> &str {
            &self.id
        }
        fn supported_targets(&self) -> &[&str] {
            &["rv64im"]
        }
        fn run_job(
            &self,
            _ctx: &ProducerJobContext,
            _cancel: &CancellationToken,
        ) -> ProducerOutcome {
            let proof_sha = sha256(&self.sol);
            let bundle = OfflineProposalBundle {
                proposal: OfflineProposal {
                    schema_version: 1,
                    behavior_id: self.wrong_contract.behavior_id,
                    deploy_id: self.wrong_contract.deploy_id,
                    spec_digest: self.wrong_contract.spec_digest,
                    core_kernel_id: Some(self.wrong_contract.core_kernel_id),
                    target_name: self.wrong_contract.target_name.clone(),
                    target_id: self.wrong_contract.target_id,
                    memory_mode: self.wrong_contract.memory_mode,
                    plan_kind: self.wrong_contract.plan_kind.clone(),
                    candidate_artifact_sha256: sha256(&self.cand),
                    candidate_artifact_len: self.cand.len() as u64,
                    proof_artifact_sha256: proof_sha,
                    proof_artifact_len: self.sol.len() as u64,
                    claimed_cost_bound: self.cost,
                    dependencies: Vec::new(),
                    evidence_route: EvidenceRoute::DirectLeanRefinement {
                        challenge_digest: None,
                        solution_digest: proof_sha,
                    },
                    attribution: None,
                },
                candidate_bytes: self.cand.clone(),
                proof_bytes: self.sol.clone(),
            };
            ProducerOutcome::Produced {
                bundles: vec![bundle],
                screening_notes: Vec::new(),
                usage: ProducerResourceUsage {
                    wall_ms: 5,
                    cpu_ms: 5,
                    peak_rss_kib: 4096,
                    proposals_emitted: 1,
                    bytes_emitted: (self.cand.len() + self.sol.len()) as u64,
                },
            }
        }
    }

    let mismatch_prod = WrongContractProducer {
        id: "mismatch_prod".into(),
        wrong_contract: pinned_seats,
        cand: min_prog,
        sol: min_sol,
        cost: min_cost,
    };
    let j_mismatch = coord
        .enqueue_job(pinned_min.behavior_id, "mismatch_prod", None)
        .expect("enqueue mismatch");
    let st_mismatch = coord
        .execute_job(&j_mismatch, &mismatch_prod, &ok_gateway, BTreeSet::new())
        .expect("execute mismatch");
    assert!(matches!(
        st_mismatch,
        JobStatus::Completed {
            proposals_accepted: 0,
            proposals_deduplicated: 0,
            ..
        }
    ));
    let m_acct = &coord.metrics().per_producer["mismatch_prod"];
    assert_eq!(m_acct.proposals_submitted, 1);
    assert_eq!(
        m_acct.proposals_rejected, 1,
        "MalformedProposal / ContractMismatch MUST increment proposals_rejected"
    );

    // Verify all terminal statuses persist cleanly across restart (zero Running stranding).
    drop(coord);
    let reopened = SearchCoordinator::open(store, cfg).expect("reopen");
    assert_eq!(reopened.metrics().restart_recoveries, 0);
    assert!(matches!(
        reopened.job(&j_gw_fail).unwrap().status,
        JobStatus::Failed { .. }
    ));
    assert!(matches!(
        reopened.job(&j_io_fail).unwrap().status,
        JobStatus::Failed { .. }
    ));
}

#[test]
fn polish_quotas_cumulative_retries_proposal_canonicalization_and_subdir_symlinks() {
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).expect("core_kernel_id");
    let tmp = TempDirGuard::create("au_o1_polish_hardening").expect("tempdir");
    let cas_dir = tmp.path().join("cas");
    fs::create_dir_all(&cas_dir).expect("create cas");
    let cas = CasStore::new(&cas_dir);
    let gateway = TestCasAdmissionGateway::new(cas, kid);
    let (pinned_min, min_prog, min_sol, min_cost) = load_real_g4_min_u64(&root, kid);

    // 1. storage.rs::open MUST reject symlinked screens/ and proposals/ BEFORE create_dir_all!
    #[cfg(unix)]
    {
        let exp_sym_screens = tmp.path().join("exp_sym_screens");
        fs::create_dir_all(&exp_sym_screens).expect("mkdir");
        std::os::unix::fs::symlink(&cas_dir, exp_sym_screens.join("screens"))
            .expect("symlink screens");
        assert!(
            matches!(
                ExperimentalJobStore::open(
                    &exp_sym_screens,
                    &cas_dir,
                    ExperimentalStoreConfig::default()
                ),
                Err(SearchError::CasPathOverlap(_))
            ),
            "symlinked screens/ subdir MUST fail closed before create_dir_all"
        );

        let exp_sym_props = tmp.path().join("exp_sym_props");
        fs::create_dir_all(&exp_sym_props).expect("mkdir");
        std::os::unix::fs::symlink(&cas_dir, exp_sym_props.join("proposals"))
            .expect("symlink proposals");
        assert!(
            matches!(
                ExperimentalJobStore::open(
                    &exp_sym_props,
                    &cas_dir,
                    ExperimentalStoreConfig::default()
                ),
                Err(SearchError::CasPathOverlap(_))
            ),
            "symlinked proposals/ subdir MUST fail closed before create_dir_all"
        );
    }

    // 2. proposal.rs: reject untrimmed whitespace in target_name AND canonicalize dependencies
    //    inside PureAdmissionRequest!
    let proof_sha = sha256(&min_sol);
    let mut bad_ws_prop = OfflineProposal {
        schema_version: 1,
        behavior_id: pinned_min.behavior_id,
        deploy_id: pinned_min.deploy_id,
        spec_digest: pinned_min.spec_digest,
        core_kernel_id: Some(kid),
        target_name: " rv64im ".into(),
        target_id: pinned_min.target_id,
        memory_mode: MemoryMode::Private,
        plan_kind: "serial".into(),
        candidate_artifact_sha256: sha256(&min_prog),
        candidate_artifact_len: min_prog.len() as u64,
        proof_artifact_sha256: proof_sha,
        proof_artifact_len: min_sol.len() as u64,
        claimed_cost_bound: min_cost,
        dependencies: Vec::new(),
        evidence_route: EvidenceRoute::DirectLeanRefinement {
            challenge_digest: None,
            solution_digest: proof_sha,
        },
        attribution: None,
    };
    assert!(
        matches!(bad_ws_prop.validate(), Err(SearchError::InvalidProposal(_))),
        "untrimmed target_name MUST fail closed"
    );
    let mut bad_pin = pinned_min.clone();
    bad_pin.target_name = "rv64im\n".into();
    assert!(matches!(
        bad_pin.validate(),
        Err(SearchError::InvalidProposal(_))
    ));

    // Dependencies canonicalized inside PureAdmissionRequest (reordered + duplicate identical).
    bad_ws_prop.target_name = "rv64im".into();
    let dep_a = ProposalDependency {
        kind: DependencyKind::ProoflibModule,
        name: "AlphaLib".into(),
        digest: sha256(b"alpha"),
    };
    let dep_b = ProposalDependency {
        kind: DependencyKind::ProoflibModule,
        name: "BetaLib".into(),
        digest: sha256(b"beta"),
    };
    let mut prop_order_1 = bad_ws_prop.clone();
    prop_order_1.dependencies = vec![dep_b.clone(), dep_a.clone(), dep_b.clone()];
    let mut prop_order_2 = bad_ws_prop;
    prop_order_2.dependencies = vec![dep_a.clone(), dep_b.clone()];
    let req1 = PureAdmissionRequest::from_bundle(&OfflineProposalBundle {
        proposal: prop_order_1,
        candidate_bytes: min_prog.clone(),
        proof_bytes: min_sol.clone(),
    })
    .expect("req1");
    let req2 = PureAdmissionRequest::from_bundle(&OfflineProposalBundle {
        proposal: prop_order_2,
        candidate_bytes: min_prog.clone(),
        proof_bytes: min_sol.clone(),
    })
    .expect("req2");
    assert_eq!(
        req1, req2,
        "PureAdmissionRequest MUST canonicalize dependencies"
    );
    assert_eq!(req1.proposal().dependencies, vec![dep_a, dep_b]);

    // 3. Persistent ProducerQuota re-checked inside begin_job_attempt AND cumulative job.usage
    //    checked across retries against JobResourceLimits!
    let exp_dir = tmp.path().join("exp_quotas");
    let store = ExperimentalJobStore::open(&exp_dir, &cas_dir, ExperimentalStoreConfig::default())
        .expect("open store");
    let mut cfg = CoordinatorConfig::default();
    cfg.producer_quotas.insert(
        "cpu_capped_prod".into(),
        ProducerQuota {
            max_active_jobs: 4,
            max_total_submissions: 10,
            max_total_wall_ms: 10_000,
            max_total_cpu_ms: 40,
            max_dedup_replays: 4,
        },
    );
    let mut coord = SearchCoordinator::open(store, cfg).expect("open coord");
    coord
        .register_behavior(
            pinned_min.clone(),
            ProfileSnapshot::empty("x86_64-linux"),
            None,
        )
        .expect("register");

    // Enqueue TWO jobs while cpu usage is 0 (< 40).
    let j1 = coord
        .enqueue_job(pinned_min.behavior_id, "cpu_capped_prod", None)
        .expect("enqueue j1");
    let j2 = coord
        .enqueue_job(pinned_min.behavior_id, "cpu_capped_prod", None)
        .expect("enqueue j2");

    // Job 1 consumes 50ms CPU (exceeds producer's 40ms total quota).
    let mut prod_cpu = BoundedFixtureProducer::new(
        "cpu_capped_prod",
        min_prog.clone(),
        min_sol.clone(),
        min_cost,
        Vec::new(),
    );
    prod_cpu.cpu_ms = 50;
    let st1 = coord
        .execute_job(&j1, &prod_cpu, &gateway, BTreeSet::new())
        .expect("execute j1");
    assert!(matches!(st1, JobStatus::Completed { .. }));

    // Attempting to dispatch already-enqueued j2 MUST fail closed inside begin_job_attempt!
    let err_j2 = coord
        .begin_job_attempt(&j2, BTreeSet::new())
        .expect_err("begin_job_attempt MUST re-check persistent ProducerQuota");
    assert!(matches!(err_j2, SearchError::QuotaExceeded { .. }));
    assert!(matches!(coord.job(&j2).unwrap().status, JobStatus::Queued));

    // Cumulative job.usage across retries: max_cpu_ms = 50; attempt 1 uses 30ms (retryable fail),
    // attempt 2 uses 30ms (each attempt individually <= 50, cumulative 60 > 50 -> Failed!).
    let j_cum = coord
        .enqueue_job(
            pinned_min.behavior_id,
            "cum_retry_prod",
            Some(JobResourceLimits {
                max_wall_ms: 10_000,
                max_cpu_ms: 50,
                max_peak_rss_kib: 64 * 1024,
                max_attempts: 2,
                max_proposals_per_job: 2,
                max_proposal_bytes: 1024 * 1024,
            }),
        )
        .expect("enqueue cum");
    let (_ctx1, _tok1) = coord
        .begin_job_attempt(&j_cum, BTreeSet::new())
        .expect("attempt 1");
    let s1 = coord
        .finish_job_attempt(
            &j_cum,
            10,
            ProducerOutcome::Failed {
                retryable: true,
                reason: "transient".into(),
                usage: ProducerResourceUsage {
                    wall_ms: 10,
                    cpu_ms: 30,
                    peak_rss_kib: 4096,
                    proposals_emitted: 0,
                    bytes_emitted: 0,
                },
            },
            &gateway,
        )
        .expect("finish attempt 1");
    assert!(matches!(
        s1,
        JobStatus::RetryPending {
            attempts_used: 1,
            ..
        }
    ));

    let mut prod_cum =
        BoundedFixtureProducer::new("cum_retry_prod", min_prog, min_sol, min_cost, Vec::new());
    prod_cum.cpu_ms = 30;
    let calls_before = gateway.call_count();
    let s2 = coord
        .execute_job(&j_cum, &prod_cum, &gateway, BTreeSet::new())
        .expect("attempt 2");
    assert!(
        matches!(s2, JobStatus::Failed { attempts_used: 2, ref reason } if reason.contains("cumulative cpu_ms")),
        "cumulative cpu_ms across retries MUST fail closed, got {s2:?}"
    );
    assert_eq!(
        gateway.call_count(),
        calls_before,
        "cumulative limit breach MUST block admission"
    );
}
