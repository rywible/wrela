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
//!   `specs/v4/bft_payment_cluster.wrela`) and real verified RV64IM binaries executed per honest
//!   node via `wrela_gate::elf::run_verified_binary`.

use std::cmp::{Ordering, Reverse};
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};
use std::fmt::Write as _;

use wrela_gate::elf::{ElfMode, VerifiedRunOutput, encode_program_bytes, run_verified_binary};
use wrela_gate::json::JsonValue;
use wrela_serve::validate_state_domain;
use wrela_spec::{CheckedSpec, Digest, Hasher, sha256};

use crate::SplitMix64;

const CLUSTER_TRACE_DOMAIN: &str = "wrela.dst.cluster.trace.v1";
const VOTE_SIG_DOMAIN: &str = "wrela.dst.cluster.vote.v1";
const TX_DIGEST_DOMAIN: &str = "wrela.dst.cluster.tx.v1";
const BFT_ACCOUNTS: usize = 16;
const BFT_INITIAL_SUPPLY: u64 = 1_000_000;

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
    /// Built-in quorum-replicated BFT payment ledger matching `specs/v4/bft_payment_cluster.wrela`:
    /// 16 durable balances conserving `1_000_000` plus durable WAL + ephemeral working state.
    BftPaymentLedger,
    /// Real verified RV64IM binary executed via `wrela_gate::elf::run_verified_binary` on every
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
}

impl ClusterNodeBackend {
    pub fn label(&self) -> &str {
        match self {
            Self::BftPaymentLedger => "bft_payment_ledger",
            Self::VerifiedRv64Binary { label, .. } => label.as_str(),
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
            Self::VerifiedRv64Binary { init_state, .. } => init_state.clone(),
        }
    }

    fn num_accounts(&self) -> u64 {
        match self {
            Self::BftPaymentLedger => BFT_ACCOUNTS as u64,
            Self::VerifiedRv64Binary {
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
        }
    }

    fn reset_ephemeral_words(&self, durable: &[u64]) -> Vec<u64> {
        match self {
            Self::BftPaymentLedger => durable.to_vec(),
            Self::VerifiedRv64Binary {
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

/// Final per-node state summary included in `ClusterDstReport`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClusterNodeSummary {
    pub node_id: usize,
    pub is_byzantine: bool,
    pub committed_len: usize,
    pub final_state: Vec<u64>,
    pub clock_offset_ms: i64,
    pub slashed_mask: u64,
    pub pre_fsync_crashes: u64,
    pub post_fsync_crashes: u64,
    pub binary_executions: u64,
}

impl ClusterNodeSummary {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("node_id", JsonValue::from(self.node_id)),
            ("is_byzantine", JsonValue::Bool(self.is_byzantine)),
            ("committed_len", JsonValue::from(self.committed_len)),
            (
                "final_state",
                JsonValue::Array(self.final_state.iter().copied().map(JsonValue::Uint).collect()),
            ),
            ("clock_offset_ms", JsonValue::Int(self.clock_offset_ms)),
            ("slashed_mask", JsonValue::Uint(self.slashed_mask)),
            ("pre_fsync_crashes", JsonValue::Uint(self.pre_fsync_crashes)),
            (
                "post_fsync_crashes",
                JsonValue::Uint(self.post_fsync_crashes),
            ),
            ("binary_executions", JsonValue::Uint(self.binary_executions)),
        ])
    }
}

/// Deterministic report returned by `run_cluster_dst`.
#[derive(Debug, Clone, PartialEq, Eq)]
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
    pub pre_fsync_crashes: u64,
    pub post_fsync_crashes: u64,
    pub byzantine_equivocations_injected: u64,
    pub blame_proofs_collected: u64,
    pub blame_proofs: Vec<EquivocationBlameProof>,
    pub binary_executions: u64,
    pub total_commits: u64,
    pub min_honest_committed: usize,
    pub max_honest_committed: usize,
    pub causal_edges_verified: u64,
    pub safety_checks_passed: u64,
    pub safety_violations: u64,
    pub node_summaries: Vec<ClusterNodeSummary>,
    pub trace_digest: Digest,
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
        ])
    }

    pub fn format_summary(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "CLUSTER-DST [{}] PASSED (nodes={}, faulty={}, quorum={}, ticks={}, seed={}, backend={}, commits={} [min={}..max={}], safety_checks={}, safety_violations={}, blame_proofs={}, partitions={} [drops={}], pkt_drop={}, pkt_dup={}, pkt_reorder={}, pre_crash={}, post_crash={}, skew_events={}, bin_execs={}, trace={})",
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
            self.partition_events,
            self.partition_drops,
            self.packets_dropped,
            self.packets_duplicated,
            self.packets_reordered,
            self.pre_fsync_crashes,
            self.post_fsync_crashes,
            self.clock_skew_events,
            self.binary_executions,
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
    BlameEvidence(EquivocationBlameProof),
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
    Linearizable {
        cert: CommitCert,
        fsync_tick: u64,
    },
    Causal {
        cert: CausalCert,
        fsync_tick: u64,
    },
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
    /// `(phase, view, seq) -> SignedVote`: persisted BEFORE emitting any vote so honest nodes
    /// NEVER equivocate across crash-recovery!
    durable_votes_cast: BTreeMap<(u8, u64, u64), SignedVote>,
    /// `seq -> LockedSlot`: Tendermint/PBFT lock persisted BEFORE sending CommitVote!
    durable_locks: BTreeMap<u64, LockedSlot>,
    durable_slashed: u64,

    // Pre-fsync staging buffer (dropped on pre-fsync power cut!)
    pending_wal: Option<PendingWalCommit>,

    // Ephemeral RAM state (WIPED completely on ANY crash!)
    live_state: Vec<u64>,
    ephemeral_prepare_votes: BTreeMap<(u64, u64, u64), BTreeMap<usize, SignedVote>>,
    ephemeral_commit_votes: BTreeMap<(u64, u64, u64), BTreeMap<usize, SignedVote>>,
    ephemeral_causal_votes: BTreeMap<(usize, u64, u64), BTreeMap<usize, SignedVote>>,
    ephemeral_seen_votes: BTreeMap<(usize, u8, u64, u64), SignedVote>,
    ephemeral_tx_cache: BTreeMap<u64, ClusterTx>,
    ephemeral_causal_ready: BTreeMap<u64, CausalCert>,
    ephemeral_inflight_proposals: u64,

    // Per-node counters
    pre_fsync_crashes: u64,
    post_fsync_crashes: u64,
    binary_executions: u64,
}

impl ClusterNode {
    fn new(id: usize, is_byzantine: bool, nodes: usize, init_state: Vec<u64>, skew: i64) -> Self {
        Self {
            id,
            is_byzantine,
            clock_offset_ms: skew,
            crashed_until_tick: None,
            durable_state: init_state.clone(),
            durable_linear_log: Vec::new(),
            durable_causal_log: Vec::new(),
            durable_causal_applied_ids: BTreeSet::new(),
            durable_causal_certs: BTreeMap::new(),
            durable_causal_origin_digests: BTreeMap::new(),
            durable_vector_clock: vec![0u64; nodes],
            durable_causal_next_seq: 1,
            durable_votes_cast: BTreeMap::new(),
            durable_locks: BTreeMap::new(),
            durable_slashed: 0,
            pending_wal: None,
            live_state: init_state,
            ephemeral_prepare_votes: BTreeMap::new(),
            ephemeral_commit_votes: BTreeMap::new(),
            ephemeral_causal_votes: BTreeMap::new(),
            ephemeral_seen_votes: BTreeMap::new(),
            ephemeral_tx_cache: BTreeMap::new(),
            ephemeral_causal_ready: BTreeMap::new(),
            ephemeral_inflight_proposals: 0,
            pre_fsync_crashes: 0,
            post_fsync_crashes: 0,
            binary_executions: 0,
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
        self.ephemeral_seen_votes.clear();
        self.ephemeral_tx_cache.clear();
        self.ephemeral_causal_ready.clear();
        self.ephemeral_inflight_proposals = 0;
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

    fn update_partitions(&mut self, tick: u64, rng: &mut SplitMix64, trace: &mut Hasher) {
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

        let base_ms = (tick as i64).saturating_mul(10);
        let ts = base_ms.saturating_add(sender_clock_offset_ms);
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

/// Runs the multi-node deterministic Cluster DST engine for `config.ticks` ticks.
pub fn run_cluster_dst(config: &ClusterDstConfig) -> Result<ClusterDstReport, String> {
    validate_cluster_config(config)?;

    let honest_nodes = config.nodes - config.faulty;
    let quorum_size = if config.faulty > 0 {
        2 * config.faulty + 1
    } else {
        (config.nodes / 2) + 1
    };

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
            skew,
        ));
    }

    let mut net = ClusterNetwork::new(config);
    let mut trace = Hasher::new();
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

    let mut blame_index: BTreeSet<(usize, u8, u64, u64, u64, u64)> = BTreeSet::new();
    let mut blame_proofs: Vec<EquivocationBlameProof> = Vec::new();
    let mut global_tx_id: u64 = 1;
    let mut global_op_id: u64 = 1;
    let mut current_view: u64 = 0;
    let mut last_progress_tick: u64 = 0;
    let mut proposals_sent: u64 = 0;
    let mut clock_skew_events: u64 = 0;
    let mut byz_equiv_injected: u64 = 0;
    let mut total_commits: u64 = 0;
    let mut safety_checks_passed: u64 = 0;
    let mut causal_edges_verified: u64 = 0;

    let num_accounts = config.backend.num_accounts();

    for tick in 0..config.ticks {
        // 1. Update asymmetric partitions (partial synchrony: periodic partition + heal).
        net.update_partitions(tick, &mut rng, &mut trace);

        // 2. Bounded per-node clock skew drift.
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
                        node.crashed_until_tick =
                            Some(tick.saturating_add(rng.gen_range(1, 3)));
                        trace.update(&[0x21u8]);
                        trace.update(&tick.to_le_bytes());
                        trace.update(&(node_id as u64).to_le_bytes());
                        continue;
                    } else {
                        // POST-fsync power cut: WAL commits atomically FIRST, then power dies and
                        // ephemeral RAM resets!
                        let committed_msg = apply_pending_wal_fsync(
                            node,
                            pending,
                            &config.backend,
                            tick,
                        )?;
                        total_commits += 1;
                        last_progress_tick = tick;
                        if let Some(gossip) = committed_msg {
                            let skew = node.clock_offset_ms;
                            net.broadcast(tick, node_id, skew, gossip, &mut rng);
                        }
                        node.post_fsync_crashes += 1;
                        node.wipe_ephemeral(&config.backend);
                        node.crashed_until_tick =
                            Some(tick.saturating_add(rng.gen_range(1, 3)));
                        trace.update(&[0x22u8]);
                        trace.update(&tick.to_le_bytes());
                        trace.update(&(node_id as u64).to_le_bytes());
                        continue;
                    }
                } else {
                    let committed_msg = apply_pending_wal_fsync(
                        node,
                        pending,
                        &config.backend,
                        tick,
                    )?;
                    total_commits += 1;
                    last_progress_tick = tick;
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
                node.crashed_until_tick = Some(tick.saturating_add(rng.gen_range(1, 2)));
                trace.update(&[0x23u8]);
                trace.update(&tick.to_le_bytes());
                trace.update(&(node_id as u64).to_le_bytes());
            }
        }

        // 4. Deliver all network events scheduled for `tick`.
        let ready_events = net.pop_ready(tick);
        for ev in ready_events {
            let dst = ev.dst;
            if dst >= honest_nodes || !nodes[dst].is_alive(tick) {
                continue;
            }
            trace.update(&[0x30u8]);
            trace.update(&tick.to_le_bytes());
            trace.update(&(ev.src as u64).to_le_bytes());
            trace.update(&(dst as u64).to_le_bytes());
            trace.update(&ev.sender_timestamp_ms.to_le_bytes());

            let outgoing = handle_honest_message(
                &mut nodes[dst],
                ev.msg,
                tick,
                quorum_size,
                honest_nodes,
                &mut blame_index,
                &mut blame_proofs,
            )?;
            let skew = nodes[dst].clock_offset_ms;
            for out_msg in outgoing {
                net.broadcast(tick, dst, skew, out_msg, &mut rng);
            }
        }

        // 5. Mode-specific proposal, state-sync, and Byzantine equivocation injection!
        match config.consistency {
            ConsistencyModel::Linearizable => {
                // View-change advancement if no commit progress for a window.
                if tick.saturating_sub(last_progress_tick) >= 18 && tick.is_multiple_of(9) {
                    current_view = current_view.saturating_add(1);
                }

                // Periodically propose next sequence slot from the view leader (or honest fallback).
                if tick.is_multiple_of(6) {
                    let target_seq = nodes[0..honest_nodes]
                        .iter()
                        .map(|n| n.durable_linear_log.len() as u64)
                        .max()
                        .unwrap_or(0);
                    let leader = ((target_seq as usize) + (current_view as usize)) % config.nodes;
                    if leader < honest_nodes
                        && nodes[leader].is_alive(tick)
                        && nodes[leader].durable_linear_log.len() as u64 == target_seq
                    {
                        // Tendermint/PBFT locking rule: if leader holds a lock on `target_seq`,
                        // it MUST re-propose its locked value!
                        let tx = if let Some(lock) = nodes[leader].durable_locks.get(&target_seq) {
                            lock.tx.clone()
                        } else {
                            let tx = generate_cluster_tx(global_tx_id, num_accounts, &mut rng);
                            global_tx_id += 1;
                            tx
                        };
                        let digest = tx.digest();
                        nodes[leader].ephemeral_inflight_proposals += 1;
                        let skew = nodes[leader].clock_offset_ms;
                        net.broadcast(
                            tick,
                            leader,
                            skew,
                            ClusterMessage::Propose {
                                view: current_view,
                                seq: target_seq,
                                tx,
                                digest,
                            },
                            &mut rng,
                        );
                        proposals_sent += 1;
                    } else if leader >= honest_nodes {
                        // Byzantine leader slot -> advance view quickly while Byzantine peer
                        // injects conflicting equivocating proposals/votes!
                        current_view = current_view.saturating_add(1);
                    }
                }

                // Periodic state-sync gossip of latest CommitCerts so partitioned/crashed peers catch up.
                if tick.is_multiple_of(12) {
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

                // Byzantine equivocation injection: send conflicting validly-signed votes for the
                // SAME (phase, view, seq) to honest peers so equivocation detection & blame proofs fire!
                if config.faulty > 0
                    && tick.is_multiple_of(10)
                    && rng.chance_percent(config.byzantine_rate)
                {
                    let seq_slot = nodes[0..honest_nodes]
                        .iter()
                        .map(|n| n.durable_linear_log.len() as u64)
                        .max()
                        .unwrap_or(0);
                    for (byz_id, byz_node) in
                        nodes.iter().enumerate().take(config.nodes).skip(honest_nodes)
                    {
                        let tx_a = generate_cluster_tx(
                            0x8000_0000 + global_tx_id,
                            num_accounts,
                            &mut rng,
                        );
                        global_tx_id += 1;
                        let tx_b = generate_cluster_tx(
                            0x8000_0000 + global_tx_id,
                            num_accounts,
                            &mut rng,
                        );
                        global_tx_id += 1;
                        let da = tx_a.digest();
                        let db = tx_b.digest();
                        if da != db {
                            let va = sign_vote(byz_id, PHASE_PREPARE, current_view, seq_slot, da);
                            let vb = sign_vote(byz_id, PHASE_PREPARE, current_view, seq_slot, db);
                            let skew = byz_node.clock_offset_ms;
                            for h in 0..honest_nodes {
                                net.send(
                                    tick,
                                    byz_id,
                                    h,
                                    skew,
                                    ClusterMessage::PrepareVote {
                                        tx: tx_a.clone(),
                                        vote: va.clone(),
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
                                        vote: vb.clone(),
                                    },
                                    &mut rng,
                                );
                            }
                            byz_equiv_injected += 1;
                            trace.update(&[0x40u8]);
                            trace.update(&tick.to_le_bytes());
                            trace.update(&(byz_id as u64).to_le_bytes());
                            trace.update(&current_view.to_le_bytes());
                            trace.update(&seq_slot.to_le_bytes());
                        }
                    }
                }
            }
            ConsistencyModel::Causal => {
                // Periodically originate new causally-dependent operations from honest nodes.
                if tick.is_multiple_of(8) {
                    let origin = (rng.next_u64() as usize) % honest_nodes;
                    if nodes[origin].is_alive(tick) {
                        let origin_seq = nodes[origin].durable_causal_next_seq;
                        nodes[origin].durable_causal_next_seq += 1;
                        let mut sender_vc = nodes[origin].durable_vector_clock.clone();
                        sender_vc[origin] = origin_seq;

                        // Link causal dependencies (`deps`) to the latest 1..=2 applied ops on `origin`.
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

                        let tx = generate_cluster_tx(global_tx_id, num_accounts, &mut rng);
                        global_tx_id += 1;
                        let op_id = global_op_id;
                        global_op_id += 1;
                        let digest = compute_causal_op_digest(origin, origin_seq, &deps, &tx);
                        let op = CausalOp {
                            op_id,
                            origin,
                            origin_seq,
                            deps,
                            sender_vc,
                            tx,
                            digest,
                        };
                        let vote = sign_vote(origin, PHASE_CAUSAL, origin as u64, origin_seq, digest);
                        nodes[origin]
                            .durable_votes_cast
                            .insert((PHASE_CAUSAL, origin as u64, origin_seq), vote.clone());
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
                }

                // Try staging any causally ready buffered ops on every alive honest node.
                for node in nodes.iter_mut().take(honest_nodes) {
                    if node.is_alive(tick) {
                        maybe_stage_ready_causal_op(node, tick);
                    }
                }

                // Periodic causal cert anti-entropy sync so crashed/partitioned peers catch up!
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
                                .find(|op| !nodes[dst].durable_causal_applied_ids.contains(&op.op_id))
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

                // Byzantine causal equivocation injection.
                if config.faulty > 0
                    && tick.is_multiple_of(10)
                    && rng.chance_percent(config.byzantine_rate)
                {
                    for (byz_id, byz_node) in
                        nodes.iter().enumerate().take(config.nodes).skip(honest_nodes)
                    {
                        let byz_seq = 1 + (tick / 10);
                        let tx_a = generate_cluster_tx(
                            0x9000_0000 + global_tx_id,
                            num_accounts,
                            &mut rng,
                        );
                        global_tx_id += 1;
                        let tx_b = generate_cluster_tx(
                            0x9000_0000 + global_tx_id,
                            num_accounts,
                            &mut rng,
                        );
                        global_tx_id += 1;
                        let da = compute_causal_op_digest(byz_id, byz_seq, &[], &tx_a);
                        let db = compute_causal_op_digest(byz_id, byz_seq, &[], &tx_b);
                        if da != db {
                            let op_a = CausalOp {
                                op_id: 0x9000_0000 + global_op_id,
                                origin: byz_id,
                                origin_seq: byz_seq,
                                deps: Vec::new(),
                                sender_vc: vec![0u64; config.nodes],
                                tx: tx_a,
                                digest: da,
                            };
                            global_op_id += 1;
                            let op_b = CausalOp {
                                op_id: 0x9000_0000 + global_op_id,
                                origin: byz_id,
                                origin_seq: byz_seq,
                                deps: Vec::new(),
                                sender_vc: vec![0u64; config.nodes],
                                tx: tx_b,
                                digest: db,
                            };
                            global_op_id += 1;
                            let va = sign_vote(byz_id, PHASE_CAUSAL, byz_id as u64, byz_seq, da);
                            let vb = sign_vote(byz_id, PHASE_CAUSAL, byz_id as u64, byz_seq, db);
                            let skew = byz_node.clock_offset_ms;
                            for h in 0..honest_nodes {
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

        // 6. PER-TICK GLOBAL SAFETY & INVARIANT VERIFICATION across ALL honest nodes!
        let verified_edges = verify_cluster_tick_invariants(
            tick,
            &nodes[0..honest_nodes],
            config.consistency,
            quorum_size,
            honest_nodes,
            &config.backend,
            initial_conserved_sum,
            &blame_proofs,
        )?;
        safety_checks_passed += 1;
        causal_edges_verified = causal_edges_verified.max(verified_edges);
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
    let trace_digest = trace.finalize();

    let mut pre_fsync_crashes = 0u64;
    let mut post_fsync_crashes = 0u64;
    let mut binary_executions = 0u64;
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
            min_honest_committed = min_honest_committed.min(committed_len);
            max_honest_committed = max_honest_committed.max(committed_len);
        }
        node_summaries.push(ClusterNodeSummary {
            node_id: node.id,
            is_byzantine: node.is_byzantine,
            committed_len,
            final_state: node.durable_state.clone(),
            clock_offset_ms: node.clock_offset_ms,
            slashed_mask: node.durable_slashed,
            pre_fsync_crashes: node.pre_fsync_crashes,
            post_fsync_crashes: node.post_fsync_crashes,
            binary_executions: node.binary_executions,
        });
    }
    if min_honest_committed == usize::MAX {
        min_honest_committed = 0;
    }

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
        pre_fsync_crashes,
        post_fsync_crashes,
        byzantine_equivocations_injected: byz_equiv_injected,
        blame_proofs_collected: blame_proofs.len() as u64,
        blame_proofs,
        binary_executions,
        total_commits,
        min_honest_committed,
        max_honest_committed,
        causal_edges_verified,
        safety_checks_passed,
        safety_violations: 0,
        node_summaries,
        trace_digest,
    })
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
    if let ClusterNodeBackend::VerifiedRv64Binary {
        words,
        init_state,
        durable_mask,
        ..
    } = &config.backend
    {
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
    Ok(())
}

fn sample_clock_skew(rng: &mut SplitMix64, max_skew_ms: u64) -> i64 {
    if max_skew_ms == 0 {
        return 0;
    }
    let span = max_skew_ms.saturating_mul(2);
    let raw = rng.gen_range(0, span);
    (raw as i64).saturating_sub(max_skew_ms as i64)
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

fn compute_causal_op_digest(origin: usize, origin_seq: u64, deps: &[u64], tx: &ClusterTx) -> u64 {
    let mut h = Hasher::new();
    h.update_domain("wrela.dst.cluster.causal_op.v1");
    h.update(&(origin as u64).to_le_bytes());
    h.update(&origin_seq.to_le_bytes());
    h.update(&(deps.len() as u64).to_le_bytes());
    for &d in deps {
        h.update(&d.to_le_bytes());
    }
    h.update(&tx.digest().to_le_bytes());
    let dig = h.finalize();
    u64::from_le_bytes(dig.as_bytes()[0..8].try_into().unwrap())
}

fn record_vote_and_check_equivocation(
    node: &mut ClusterNode,
    vote: &SignedVote,
    tick: u64,
    honest_nodes: usize,
    blame_index: &mut BTreeSet<(usize, u8, u64, u64, u64, u64)>,
    blame_proofs: &mut Vec<EquivocationBlameProof>,
) -> Result<Option<EquivocationBlameProof>, String> {
    if !verify_vote_sig(vote) {
        return Ok(None);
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
            return Ok(Some(proof));
        }
    } else {
        node.ephemeral_seen_votes.insert(key, vote.clone());
    }
    Ok(None)
}

fn handle_honest_message(
    node: &mut ClusterNode,
    msg: ClusterMessage,
    tick: u64,
    quorum_size: usize,
    honest_nodes: usize,
    blame_index: &mut BTreeSet<(usize, u8, u64, u64, u64, u64)>,
    blame_proofs: &mut Vec<EquivocationBlameProof>,
) -> Result<Vec<ClusterMessage>, String> {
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
        ClusterMessage::Propose {
            view,
            seq,
            tx,
            digest,
        } => {
            if tx.digest() != digest {
                return Ok(out);
            }
            let cur_seq = node.durable_linear_log.len() as u64;
            if seq != cur_seq {
                return Ok(out);
            }
            // Enforce Tendermint/PBFT durable lock: if locked on `seq`, ONLY vote for locked digest!
            if let Some(lock) = node.durable_locks.get(&seq)
                && lock.digest != digest
            {
                return Ok(out);
            }
            let vote_key = (PHASE_PREPARE, view, seq);
            if let Some(existing) = node.durable_votes_cast.get(&vote_key) {
                if existing.digest != digest {
                    return Ok(out);
                }
                return Ok(out);
            }
            let vote = sign_vote(node.id, PHASE_PREPARE, view, seq, digest);
            node.durable_votes_cast.insert(vote_key, vote.clone());
            node.ephemeral_tx_cache.insert(digest, tx.clone());
            out.push(ClusterMessage::PrepareVote { tx, vote });
        }
        ClusterMessage::PrepareVote { tx, vote } => {
            if vote.phase != PHASE_PREPARE || tx.digest() != vote.digest || !verify_vote_sig(&vote)
            {
                return Ok(out);
            }
            if let Some(proof) = record_vote_and_check_equivocation(
                node,
                &vote,
                tick,
                honest_nodes,
                blame_index,
                blame_proofs,
            )? {
                out.push(ClusterMessage::BlameEvidence(proof));
                return Ok(out);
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
                // PrepareQC formed: durably lock `(seq, digest)` BEFORE casting CommitVote!
                // A higher-view PrepareQC safely upgrades any older lock (Tendermint rule).
                let should_lock = match node.durable_locks.get(&vote.seq) {
                    None => true,
                    Some(prev) => {
                        vote.view > prev.view
                            || (vote.view == prev.view && prev.digest == vote.digest)
                    }
                };
                if should_lock {
                    node.durable_locks.insert(
                        vote.seq,
                        LockedSlot {
                            view: vote.view,
                            digest: vote.digest,
                            tx: tx.clone(),
                        },
                    );
                    let commit_key = (PHASE_COMMIT, vote.view, vote.seq);
                    if !node.durable_votes_cast.contains_key(&commit_key) {
                        let cv =
                            sign_vote(node.id, PHASE_COMMIT, vote.view, vote.seq, vote.digest);
                        node.durable_votes_cast.insert(commit_key, cv.clone());
                        out.push(ClusterMessage::CommitVote { tx, vote: cv });
                    }
                }
            }
        }
        ClusterMessage::CommitVote { tx, vote } => {
            if vote.phase != PHASE_COMMIT || tx.digest() != vote.digest || !verify_vote_sig(&vote) {
                return Ok(out);
            }
            if let Some(proof) = record_vote_and_check_equivocation(
                node,
                &vote,
                tick,
                honest_nodes,
                blame_index,
                blame_proofs,
            )? {
                out.push(ClusterMessage::BlameEvidence(proof));
                return Ok(out);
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
            let expected_digest =
                compute_causal_op_digest(op.origin, op.origin_seq, &op.deps, &op.tx);
            if op.digest != expected_digest
                || vote.phase != PHASE_CAUSAL
                || vote.digest != op.digest
                || vote.view != op.origin as u64
                || vote.seq != op.origin_seq
                || !verify_vote_sig(&vote)
            {
                return Ok(out);
            }
            if let Some(proof) = record_vote_and_check_equivocation(
                node,
                &vote,
                tick,
                honest_nodes,
                blame_index,
                blame_proofs,
            )? {
                out.push(ClusterMessage::BlameEvidence(proof));
                return Ok(out);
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
                out.push(ClusterMessage::CausalVote {
                    op: op.clone(),
                    vote: my_vote,
                });
            }
        }
        ClusterMessage::CausalVote { op, vote } => {
            let expected_digest =
                compute_causal_op_digest(op.origin, op.origin_seq, &op.deps, &op.tx);
            if op.digest != expected_digest
                || vote.phase != PHASE_CAUSAL
                || vote.digest != op.digest
                || vote.view != op.origin as u64
                || vote.seq != op.origin_seq
                || !verify_vote_sig(&vote)
            {
                return Ok(out);
            }
            if let Some(proof) = record_vote_and_check_equivocation(
                node,
                &vote,
                tick,
                honest_nodes,
                blame_index,
                blame_proofs,
            )? {
                out.push(ClusterMessage::BlameEvidence(proof));
                return Ok(out);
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
                && verify_causal_cert(&cert, quorum_size)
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

fn maybe_stage_ready_causal_op(node: &mut ClusterNode, tick: u64) {
    if node.pending_wal.is_some() {
        return;
    }
    let ready_id = node
        .ephemeral_causal_ready
        .iter()
        .find(|(op_id, cert)| {
            !node.durable_causal_applied_ids.contains(op_id)
                && cert
                    .op
                    .deps
                    .iter()
                    .all(|d| node.durable_causal_applied_ids.contains(d))
        })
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

fn verify_causal_cert(cert: &CausalCert, quorum_size: usize) -> bool {
    let expected = compute_causal_op_digest(
        cert.op.origin,
        cert.op.origin_seq,
        &cert.op.deps,
        &cert.op.tx,
    );
    if cert.op.digest != expected {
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

fn apply_tx_to_state(
    node: &mut ClusterNode,
    tx: &ClusterTx,
    backend: &ClusterNodeBackend,
    tick: u64,
) -> Result<(), String> {
    match backend {
        ClusterNodeBackend::BftPaymentLedger => {
            let src = tx.args[0] as usize;
            let dst = tx.args[1] as usize;
            let amt = tx.args[2];
            if src < node.durable_state.len()
                && dst < node.durable_state.len()
                && src != dst
                && amt > 0
                && node.durable_state[src] >= amt
                && node.durable_state[dst].checked_add(amt).is_some()
            {
                node.durable_state[src] -= amt;
                node.durable_state[dst] += amt;
            }
            node.live_state = node.durable_state.clone();
            Ok(())
        }
        ClusterNodeBackend::VerifiedRv64Binary {
            words,
            max_effects,
            ..
        } => {
            let pre = node.durable_state.clone();
            let out = run_verified_binary(
                words,
                &pre,
                ElfMode::Machine {
                    cmd: tx.cmd,
                    args: tx.args,
                    out_words: pre.len(),
                    max_effects: *max_effects,
                },
            )
            .map_err(|e| {
                format!(
                    "cluster node {} tick {tick} RV64IM execution failed: {e}",
                    node.id
                )
            })?;
            let VerifiedRunOutput::Machine(m) = out else {
                unreachable!();
            };
            node.binary_executions += 1;
            if m.status == 0 {
                node.durable_state = m.post_state;
            } else if m.post_state != pre {
                return Err(format!(
                    "cluster node {} tick {tick}: rejected RV64IM step mutated state",
                    node.id
                ));
            }
            node.live_state = node.durable_state.clone();
            Ok(())
        }
    }
}

fn apply_pending_wal_fsync(
    node: &mut ClusterNode,
    pending: PendingWalCommit,
    backend: &ClusterNodeBackend,
    tick: u64,
) -> Result<Option<ClusterMessage>, String> {
    match pending {
        PendingWalCommit::Linearizable { cert, .. } => {
            if cert.seq != node.durable_linear_log.len() as u64 {
                return Ok(None);
            }
            apply_tx_to_state(node, &cert.tx, backend, tick)?;
            node.durable_linear_log.push(CommittedLinearEntry {
                seq: cert.seq,
                tx_id: cert.tx.tx_id,
                digest: cert.digest,
                cert: cert.clone(),
            });
            Ok(Some(ClusterMessage::SyncCommitCert(cert)))
        }
        PendingWalCommit::Causal { cert, .. } => {
            if node.durable_causal_applied_ids.contains(&cert.op.op_id) {
                return Ok(None);
            }
            // Enforce causal readiness right at fsync barrier too!
            if !cert
                .op
                .deps
                .iter()
                .all(|d| node.durable_causal_applied_ids.contains(d))
            {
                node.ephemeral_causal_ready.insert(cert.op.op_id, cert);
                return Ok(None);
            }
            apply_tx_to_state(node, &cert.op.tx, backend, tick)?;
            for (dst_vc, &src_vc) in node
                .durable_vector_clock
                .iter_mut()
                .zip(cert.op.sender_vc.iter())
            {
                if src_vc > *dst_vc {
                    *dst_vc = src_vc;
                }
            }
            node.durable_causal_origin_digests
                .insert((cert.op.origin, cert.op.origin_seq), cert.op.digest);
            node.durable_causal_applied_ids.insert(cert.op.op_id);
            node.durable_causal_certs.insert(cert.op.op_id, cert.clone());
            node.durable_causal_log.push(cert.op.clone());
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
        } => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn verify_cluster_tick_invariants(
    tick: u64,
    honest: &[ClusterNode],
    consistency: ConsistencyModel,
    quorum_size: usize,
    honest_nodes: usize,
    backend: &ClusterNodeBackend,
    initial_sum: Option<u64>,
    blame_proofs: &[EquivocationBlameProof],
) -> Result<u64, String> {
    // 1. Every blame proof must be cryptographically valid and target ONLY a Byzantine node!
    for bp in blame_proofs {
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

    // 2. Per-node conservation & lowered domain invariants.
    for node in honest {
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
        if let ClusterNodeBackend::VerifiedRv64Binary {
            checked: Some(spec),
            ..
        } = backend
        {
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

    // 3. Cross-node consistency invariant!
    match consistency {
        ConsistencyModel::Linearizable => {
            // Every committed entry on every honest node has a valid `2f + 1` quorum certificate,
            // and ALL pairs of honest nodes agree bit-for-bit on every committed log prefix!
            for node in honest {
                for (idx, entry) in node.durable_linear_log.iter().enumerate() {
                    if entry.seq != idx as u64 {
                        return Err(format!(
                            "CLUSTER SAFETY VIOLATION at tick {tick}: node {} committed log gap at idx={idx}, seq={}",
                            node.id, entry.seq
                        ));
                    }
                    if !verify_commit_cert(&entry.cert, quorum_size) {
                        return Err(format!(
                            "CLUSTER SAFETY VIOLATION at tick {tick}: node {} seq={} lacks valid {quorum_size}-quorum cert",
                            node.id, entry.seq
                        ));
                    }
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
                                "CLUSTER LINEARIZABILITY VIOLATION at tick {tick}: honest nodes {} and {} diverged at seq {s}: ({}, {}) vs ({}, {})",
                                honest[i].id, honest[j].id, a.tx_id, a.digest, b.tx_id, b.digest
                            ));
                        }
                    }
                    if honest[i].durable_linear_log.len() == honest[j].durable_linear_log.len()
                        && honest[i].durable_state != honest[j].durable_state
                    {
                        return Err(format!(
                            "CLUSTER STATE DIVERGENCE at tick {tick}: honest nodes {} and {} have equal log len {} but differing durable_state",
                            honest[i].id,
                            honest[j].id,
                            honest[i].durable_linear_log.len()
                        ));
                    }
                }
            }
        }
        ConsistencyModel::Causal => {
            // 1. Causal `happens-before` partial order on every honest node:
            //    every dependency `dep in op.deps` must appear strictly BEFORE `op`!
            for node in honest {
                let mut pos_by_id: BTreeMap<u64, usize> = BTreeMap::new();
                for (pos, op) in node.durable_causal_log.iter().enumerate() {
                    for &dep in &op.deps {
                        match pos_by_id.get(&dep) {
                            Some(&dep_pos) if dep_pos < pos => {
                                causal_edges += 1;
                            }
                            other => {
                                return Err(format!(
                                    "CLUSTER CAUSAL VIOLATION at tick {tick}: node {} applied op {} at pos {pos} before causal dependency {dep} (dep_pos={other:?})",
                                    node.id, op.op_id
                                ));
                            }
                        }
                    }
                    if pos_by_id.insert(op.op_id, pos).is_some() {
                        return Err(format!(
                            "CLUSTER CAUSAL VIOLATION at tick {tick}: node {} applied duplicate op_id {}",
                            node.id, op.op_id
                        ));
                    }
                }
            }

            // 2. Cross-node causal conflict freedom: no two honest nodes ever apply conflicting
            //    digests for the same `(origin, origin_seq)`!
            for i in 0..honest.len() {
                for j in (i + 1)..honest.len() {
                    for (slot, &dig_a) in &honest[i].durable_causal_origin_digests {
                        if let Some(&dig_b) = honest[j].durable_causal_origin_digests.get(slot)
                            && dig_a != dig_b
                        {
                            return Err(format!(
                                "CLUSTER CAUSAL CONFLICT at tick {tick}: honest nodes {} and {} applied conflicting digests ({dig_a} vs {dig_b}) for (origin={}, seq={})",
                                honest[i].id, honest[j].id, slot.0, slot.1
                            ));
                        }
                    }
                }
            }
        }
    }

    Ok(causal_edges)
}
