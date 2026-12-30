//! Live integration, fault-injection, and measurement tests for AU-I2 (`profiles::durable`).
//!
//! Zero mocks: exercises real G4 RV64IM & Wasm binaries (`funded_ledger.bin`,
//! `rmq_pg_worker_rv64.bin`, `resident_kv_65k_rv64.bin`, `resident_kv_65k.wasm`,
//! `scale_frame_adapter.wasm`, and `secret_vault`), real `.cas/` 6/6 sandboxed verification,
//! real files with `fsync` + directory `fsync` (`DurableStateFile`, `OutboxWal`, `0600`
//! `OpaqueSecretBlob`, `ResidentDeltaStore`), real file-backed idempotent receiver state,
//! and real stalled loopback TCP sidecars.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::net::TcpListener;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use wrela_admit::cas::{
    AdmissionReceipt, CandidateIndex, CasStore, ChecksummedHead, CompositionStyle, CostBound,
    HeadSlot, InstallRecord, MapElitesArchive, ReceiptBody, ReceiptKind, ReceiptTelemetry,
    TargetDescriptor, TargetId, atomic_write, classify_rv64_niche,
};
use wrela_admit::elf::{EffectRecord, encode_program_bytes};
use wrela_admit::json::parse_json;
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};
use wrela_serve_core::profiles::durable::{
    DURABLE_DEDUP_KEY_DOMAIN, DURABLE_EFFECT_ID_DOMAIN, DURABLE_PAYLOAD_DIGEST_DOMAIN,
    DedupAssumption, DeliveryRecord, DurableEffectIdentity, DurableProfileDispatcher,
    DurableReceiver, ReceiverOutcome, ResidentDeltaOutcome,
};
use wrela_serve_core::profiles::registry::{
    BoundaryObs, BoundaryPhase, DeploymentBinding, ObligationStatus, ObservableProfileLaw,
    PortDescriptor, ProfileKind, ProfileRegistry, ProposedEffect, VisibilityClass,
};
use wrela_serve_core::*;

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn temp_dir(tag: &str) -> PathBuf {
    let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("wrela_au_i2_{tag}_{}_{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn read_rv64_words_from_bin(rel: &str) -> Vec<u32> {
    let path = repo_root().join(rel);
    let raw = fs::read(&path).unwrap_or_else(|e| panic!("missing fixture {}: {e}", path.display()));
    assert!(
        !raw.is_empty() && raw.len() % 4 == 0,
        "invalid rv64 bin length {} at {}",
        raw.len(),
        path.display()
    );
    raw.as_chunks::<4>()
        .0
        .iter()
        .map(|&c| u32::from_le_bytes(c))
        .collect()
}

fn admit_rv64_fixture(
    cas: &CasStore,
    bid: BehaviorId,
    did: DeployId,
    kid: CoreKernelId,
    words: &[u32],
    max_effects: u64,
) -> Digest {
    let bin_bytes = encode_program_bytes(words);
    let receipt = AdmissionReceipt::new(
        ReceiptBody::executable_rv64(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did),
            TargetDescriptor::rv64im_default(),
            sha256(&bin_bytes),
            bin_bytes.len() as u64,
            max_effects,
            kid,
            TargetConeId::empty(),
            Vec::new(),
            "root".into(),
            true,
            Some(sha256(b"au_i2_spec_fixture")),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 64, 0, 64, 0, 32, 0, 0),
            1,
            1,
            CompositionStyle::Standalone,
            classify_rv64_niche(words, false, CompositionStyle::Standalone),
            6,
            6,
            vec![
                "Lean default".into(),
                "Lean paranoid".into(),
                "lean4lean".into(),
                "nanoda".into(),
                "con-leche".into(),
                "con-ron".into(),
            ],
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    let write_obj = |b: &[u8]| {
        let d = sha256(b);
        atomic_write(&cas.object_path(d), b).unwrap();
        d
    };
    let write_head = |slot: &HeadSlot, target: Digest| {
        let rec = InstallRecord {
            schema_version: 1,
            kind: slot.kind(),
            slot: slot.canonical_slot_key(),
            target_digest: target,
            prev_record_digest: None,
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            reason: "au-i2 test".into(),
        };
        let rd = write_obj(&rec.to_json().to_canonical_string().into_bytes());
        atomic_write(
            &cas.head_path(slot),
            ChecksummedHead::new(&slot.canonical_slot_key(), rd)
                .to_json()
                .to_pretty_string()
                .as_bytes(),
        )
        .unwrap();
    };
    write_obj(&bin_bytes);
    write_obj(b"au_i2_spec_fixture");
    write_obj(&receipt.body.canonical_json_bytes());
    atomic_write(
        &cas.receipt_path(receipt.receipt_id),
        receipt.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();
    let mut arch = MapElitesArchive::new();
    arch.record(
        receipt.body.niche,
        receipt.body.to_candidate_metrics(receipt.receipt_id),
    );
    let ab = write_obj(&arch.to_json().to_canonical_string().into_bytes());
    write_head(&HeadSlot::Archive(bid), ab);
    let mut idx = CandidateIndex::new(bid);
    let entry = receipt
        .body
        .to_candidate_index_entry(receipt.receipt_id)
        .unwrap();
    idx.insert_candidate(entry.clone());
    idx.set_active(&entry);
    let ib = write_obj(&idx.to_json().to_canonical_string().into_bytes());
    write_head(&HeadSlot::Candidates(bid), ib);
    receipt.receipt_id
}

fn funded_ledger_meta(bid: BehaviorId, did: DeployId) -> MachineRuntimeMeta {
    MachineRuntimeMeta {
        spec_name: "funded_ledger".into(),
        behavior_id: bid,
        deploy_id: did,
        state_word_count: 4,
        durable_word_indices: vec![0, 1, 2, 3],
        default_init_words: vec![1000, 1000, 1000, 1000],
        abi_secret_indices: vec![],
        secret_mask: SecretMask::new(),
        handlers: vec![
            HandlerDesc {
                cmd_id: 0,
                name: "transfer".into(),
                arg_count: 3,
            },
            HandlerDesc {
                cmd_id: 1,
                name: "balance".into(),
                arg_count: 1,
            },
        ],
        effects: vec![EffectDesc {
            tag: 0,
            name: "transferred".into(),
            arity: 3,
        }],
        max_effects: 1,
        allow_zkr: false,
        canonical_handler_abi: false,
        schema_fields: None,
    }
}

fn rmq_pg_worker_meta(bid: BehaviorId, did: DeployId) -> MachineRuntimeMeta {
    MachineRuntimeMeta {
        spec_name: "rmq_pg_worker".into(),
        behavior_id: bid,
        deploy_id: did,
        state_word_count: 9,
        durable_word_indices: vec![0, 1, 2, 3, 4],
        default_init_words: vec![0; 9],
        abi_secret_indices: vec![],
        secret_mask: SecretMask::new(),
        handlers: vec![
            HandlerDesc {
                cmd_id: 0,
                name: "rmq_deliver".into(),
                arg_count: 3,
            },
            HandlerDesc {
                cmd_id: 1,
                name: "ack_duplicate".into(),
                arg_count: 2,
            },
            HandlerDesc {
                cmd_id: 2,
                name: "pg_commit_committed".into(),
                arg_count: 1,
            },
            HandlerDesc {
                cmd_id: 3,
                name: "drain_outbox_ack".into(),
                arg_count: 1,
            },
            HandlerDesc {
                cmd_id: 4,
                name: "pg_commit_deadlocked".into(),
                arg_count: 1,
            },
            HandlerDesc {
                cmd_id: 5,
                name: "pg_commit_timeout_ambiguous".into(),
                arg_count: 1,
            },
        ],
        effects: vec![
            EffectDesc {
                tag: 0,
                name: "worker_eff_0".into(),
                arity: 3,
            },
            EffectDesc {
                tag: 1,
                name: "worker_eff_1".into(),
                arity: 3,
            },
            EffectDesc {
                tag: 2,
                name: "worker_eff_2".into(),
                arity: 3,
            },
        ],
        max_effects: 4,
        allow_zkr: false,
        canonical_handler_abi: false,
        schema_fields: None,
    }
}

const fn enc_addi(rd: u32, rs1: u32, imm12: i32) -> u32 {
    (((imm12 as u32) & 0x0fff) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x13
}
const fn enc_ld(rd: u32, rs1: u32, imm12: i32) -> u32 {
    (((imm12 as u32) & 0x0fff) << 20)
        | ((rs1 & 0x1f) << 15)
        | (0x3 << 12)
        | ((rd & 0x1f) << 7)
        | 0x03
}
const fn enc_sd(rs1: u32, rs2: u32, imm12: i32) -> u32 {
    let u = (imm12 as u32) & 0x0fff;
    ((u >> 5) << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | (0x3 << 12)
        | ((u & 0x1f) << 7)
        | 0x23
}
const fn enc_lui(rd: u32, imm20: u32) -> u32 {
    ((imm20 & 0x000f_ffff) << 12) | ((rd & 0x1f) << 7) | 0x37
}
const fn enc_add(rd: u32, rs1: u32, rs2: u32) -> u32 {
    ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x33
}
const RET: u32 = 0x0000_8067;

/// Disjoint PUBLIC_OUT_BASE / SECRET_STATE_BASE RV64IM vault binary (G4 secret isolation fixture).
fn secret_vault_words() -> Vec<u32> {
    vec![
        enc_lui(25, (PUBLIC_OUT_BASE >> 12) as u32),
        enc_lui(26, (SECRET_STATE_BASE >> 12) as u32),
        enc_ld(6, 10, 8),    // pub_count
        enc_add(6, 6, 13),   // pub_count += delta (a3)
        enc_sd(25, 6, 0),    // PUBLIC_OUT_BASE[0] = pub_count
        enc_sd(26, 14, 0),   // SECRET_STATE_BASE[0] = new_sec (a4)
        enc_sd(17, 0, 0),    // eff0.tag = 0 ("audit")
        enc_sd(17, 14, 8),   // eff0.arg0 = new_sec (secret)
        enc_sd(17, 6, 16),   // eff0.arg1 = pub_count (public)
        enc_addi(10, 0, 0),  // status = 0
        enc_addi(11, 14, 0), // reply = new_sec (secret!)
        enc_addi(12, 0, 1),  // effect_count = 1
        RET,
    ]
}

fn secret_vault_meta(bid: BehaviorId, did: DeployId) -> MachineRuntimeMeta {
    let mut mask = SecretMask::new();
    mask.word_indices.insert(0);
    mask.handler_args.insert((0, 1));
    mask.handler_name_args.insert(("update".into(), 1));
    mask.secret_reply_cmds.insert(0);
    mask.secret_reply_handlers.insert("update".into());
    mask.secret_effect_args.insert(("audit".into(), 0));
    MachineRuntimeMeta {
        spec_name: "au_i2_secret_vault".into(),
        behavior_id: bid,
        deploy_id: did,
        state_word_count: 2,
        durable_word_indices: vec![0, 1],
        default_init_words: vec![0, 10],
        abi_secret_indices: vec![0],
        secret_mask: mask,
        handlers: vec![HandlerDesc {
            cmd_id: 0,
            name: "update".into(),
            arg_count: 2,
        }],
        effects: vec![EffectDesc {
            tag: 0,
            name: "audit".into(),
            arity: 2,
        }],
        max_effects: 4,
        allow_zkr: false,
        canonical_handler_abi: false,
        schema_fields: None,
    }
}

fn reg_durable_port(reg: &mut ProfileRegistry, port: &str, vis: VisibilityClass) {
    let mut law = ObservableProfileLaw::canonical(ProfileKind::Durable);
    law.visibility = vis;
    reg.register(PortDescriptor {
        port_name: port.into(),
        law,
        deployment: DeploymentBinding {
            label: format!("durable-{port}"),
            endpoint: format!("file://receiver/{port}"),
            buffer_capacity: 64,
            physical_sla_ticks: 100,
        },
    })
    .unwrap();
}

fn reg_best_effort_port(reg: &mut ProfileRegistry, port: &str) {
    reg.register(PortDescriptor {
        port_name: port.into(),
        law: ObservableProfileLaw::canonical(ProfileKind::BestEffort),
        deployment: DeploymentBinding {
            label: format!("best-effort-{port}"),
            endpoint: format!("udp://telemetry/{port}"),
            buffer_capacity: 8,
            physical_sla_ticks: 10,
        },
    })
    .unwrap();
}

fn make_caps(ports: &[&str]) -> CapabilityManifest {
    CapabilityManifest {
        allowed_effects: ports.iter().map(|s| (*s).into()).collect(),
        allow_tcp_send: false,
        max_timer_delay_ms: None,
        tcp_bind: None,
    }
}

fn default_obs(epoch: u64) -> Arc<Mutex<BoundaryObs>> {
    Arc::new(Mutex::new(BoundaryObs {
        owner_epoch: epoch,
        clock_epoch: 1,
        clock_tick: 10,
        authority_valid: true,
    }))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FaultAction {
    Normal,
    Unavailable,
    ApplyThenAmbiguous,
}

type DeliveredSeqLog = Arc<Mutex<Vec<(u64, String, Digest, Digest, Vec<u64>)>>>;

/// Real file-backed `fsync`ed idempotent durable receiver enforcing commit-before-dispatch
/// verification against on-disk `DurableStateFile` + `OutboxWal`.
struct DiskIdempotentReceiver {
    ledger_path: PathBuf,
    ports: BTreeSet<String>,
    verify_commit_before_dispatch: Option<(PathBuf, PathBuf, BehaviorId)>,
    fault_mode: Arc<Mutex<BTreeMap<String, Vec<FaultAction>>>>,
    stalled: Arc<AtomicBool>,
    apply_count: Arc<AtomicU64>,
    duplicate_count: Arc<AtomicU64>,
    ambiguous_count: Arc<AtomicU64>,
    delivered_seqs: DeliveredSeqLog,
}

impl DiskIdempotentReceiver {
    fn new(ledger_path: PathBuf, ports: &[&str]) -> Self {
        Self {
            ledger_path,
            ports: ports.iter().map(|s| (*s).to_string()).collect(),
            verify_commit_before_dispatch: None,
            fault_mode: Arc::new(Mutex::new(BTreeMap::new())),
            stalled: Arc::new(AtomicBool::new(false)),
            apply_count: Arc::new(AtomicU64::new(0)),
            duplicate_count: Arc::new(AtomicU64::new(0)),
            ambiguous_count: Arc::new(AtomicU64::new(0)),
            delivered_seqs: Arc::new(Mutex::new(Vec::new())),
        }
    }

    fn load_disk_keys(&self) -> BTreeMap<String, Vec<u64>> {
        let mut map = BTreeMap::new();
        let Ok(raw) = fs::read_to_string(&self.ledger_path) else {
            return map;
        };
        for line in raw.lines().filter(|l| !l.trim().is_empty()) {
            let mut parts = line.split('\t');
            let key = parts.next().unwrap().to_string();
            let args: Vec<u64> = parts
                .next()
                .unwrap_or("")
                .split(',')
                .filter(|s| !s.is_empty())
                .map(|s| s.parse::<u64>().unwrap())
                .collect();
            map.insert(key, args);
        }
        map
    }

    fn persist_disk_key(&self, dedup_hex: &str, args: &[u64]) {
        let mut f = OpenOptions::new()
            .create(true)
            .append(true)
            .open(&self.ledger_path)
            .unwrap();
        let args_s = args
            .iter()
            .map(u64::to_string)
            .collect::<Vec<_>>()
            .join(",");
        writeln!(f, "{dedup_hex}\t{args_s}").unwrap();
        f.sync_all().unwrap();
    }

    fn next_action(&self, port: &str) -> FaultAction {
        if self.stalled.load(Ordering::SeqCst) {
            return FaultAction::Unavailable;
        }
        let mut g = self.fault_mode.lock().unwrap();
        if let Some(q) = g.get_mut(port)
            && !q.is_empty()
        {
            return q.remove(0);
        }
        FaultAction::Normal
    }
}

impl DurableReceiver for DiskIdempotentReceiver {
    fn has_port(&self, port: &str) -> bool {
        self.ports.contains(port)
    }

    fn deliver(&mut self, id: &DurableEffectIdentity, eff: &DispatchedEffect) -> ReceiverOutcome {
        // Live commit-before-dispatch verification: durable state and outbox.wal MUST ALREADY
        // be persisted on disk at >= eff.seq BEFORE any external receiver sees the effect!
        if let Some((ref sf, ref ow, bid)) = self.verify_commit_before_dispatch {
            let st = DurableStateFile::load_and_verify(sf, bid)
                .expect("DurableStateFile must be persisted before dispatch");
            assert!(
                st.seq >= eff.seq,
                "COMMIT ORDER VIOLATION: DurableStateFile seq {} < dispatched effect seq {}",
                st.seq,
                eff.seq
            );
            let wal = OutboxWal::load_or_empty(ow, bid)
                .expect("OutboxWal must be persisted before dispatch");
            assert!(
                wal.entries.iter().any(|e| e.seq == eff.seq),
                "COMMIT ORDER VIOLATION: OutboxWal missing seq {} during dispatch",
                eff.seq
            );
        }

        let action = self.next_action(&eff.port);
        if action == FaultAction::Unavailable {
            return ReceiverOutcome::Unavailable;
        }

        let dk_hex = id.dedup_key.to_hex();
        let disk_keys = self.load_disk_keys();
        if disk_keys.contains_key(&dk_hex) {
            self.duplicate_count.fetch_add(1, Ordering::SeqCst);
            self.delivered_seqs.lock().unwrap().push((
                eff.seq,
                eff.port.clone(),
                id.effect_id,
                id.dedup_key,
                eff.args.clone(),
            ));
            return ReceiverOutcome::DuplicateAcked;
        }

        // Durably apply logical effect to receiver disk with real fsync.
        self.persist_disk_key(&dk_hex, &eff.args);
        self.apply_count.fetch_add(1, Ordering::SeqCst);
        self.delivered_seqs.lock().unwrap().push((
            eff.seq,
            eff.port.clone(),
            id.effect_id,
            id.dedup_key,
            eff.args.clone(),
        ));

        if action == FaultAction::ApplyThenAmbiguous {
            self.ambiguous_count.fetch_add(1, Ordering::SeqCst);
            return ReceiverOutcome::Ambiguous;
        }
        ReceiverOutcome::Applied
    }
}

fn contains_bytes(haystack: &[u8], needle: &[u8]) -> bool {
    !needle.is_empty() && haystack.windows(needle.len()).any(|w| w == needle)
}

fn assert_no_canary(label: &str, bytes: &[u8], canary: u64) {
    for (kind, pat) in [
        ("LE", canary.to_le_bytes().to_vec()),
        ("BE", canary.to_be_bytes().to_vec()),
        ("dec", canary.to_string().into_bytes()),
        ("hex_lo", format!("{canary:016x}").into_bytes()),
        ("hex_hi", format!("{canary:016X}").into_bytes()),
    ] {
        assert!(
            !contains_bytes(bytes, &pat),
            "SECRET LEAK ({kind}) detected in {label}!"
        );
    }
}

// ===========================================================================
// 1. Deterministic dispatch identity, dedup assumptions & i2/scenarios.json parity
// ===========================================================================

#[test]
fn deterministic_dispatch_identity_dedup_and_i2_scenarios_parity() {
    let raw = fs::read_to_string(repo_root().join("cas_seed/interactions/i2/scenarios.json"))
        .expect("missing cas_seed/interactions/i2/scenarios.json");
    let doc = parse_json(&raw).expect("valid scenarios.json");
    assert_eq!(
        doc.req_str("schema_version").unwrap(),
        "wrela.au.interactions.i2_scenarios.v1"
    );
    assert_eq!(doc.req_str("package_id").unwrap(), "AU-I2");
    assert_eq!(doc.req_str("design_contract").unwrap(), "D");

    let domains = doc.get("domains").unwrap();
    assert_eq!(
        domains.req_str("payload_digest").unwrap(),
        DURABLE_PAYLOAD_DIGEST_DOMAIN
    );
    assert_eq!(
        domains.req_str("effect_id").unwrap(),
        DURABLE_EFFECT_ID_DOMAIN
    );
    assert_eq!(
        domains.req_str("dedup_key").unwrap(),
        DURABLE_DEDUP_KEY_DOMAIN
    );

    let vectors = doc.req_array("identity_vectors").unwrap();
    assert_eq!(vectors.len(), 4);

    let mut derived_by_id = BTreeMap::new();
    for v in vectors {
        let vid = v.req_str("id").unwrap();
        let bid = BehaviorId::new(sha256(v.req_str("behavior_seed").unwrap().as_bytes()));
        assert_eq!(bid.to_hex(), v.req_str("behavior_id_hex").unwrap());

        let args: Vec<u64> = v
            .req_array("args")
            .unwrap()
            .iter()
            .map(|x| x.as_u64().unwrap())
            .collect();
        let eff = DispatchedEffect {
            seq: v.req_u64("seq").unwrap(),
            index: v.req_u64("index").unwrap() as usize,
            tag: v.req_u64("tag").unwrap(),
            port: v.req_str("port").unwrap().into(),
            args,
            secret_arg_mask: v.req_u64("secret_arg_mask").unwrap() as u8,
        };
        let dedup = match v.req_str("dedup_mode").unwrap() {
            "unique_effect_id" => DedupAssumption::UniqueEffectId,
            "unique_payload_arg" => DedupAssumption::UniquePayloadArg(
                v.req_str("dedup_port").unwrap().into(),
                v.req_u64("dedup_arg_index").unwrap() as usize,
            ),
            other => panic!("unexpected dedup_mode {other}"),
        };
        let id = DurableEffectIdentity::derive(bid, &eff, &dedup);
        assert_eq!(
            id.payload_digest.to_hex(),
            v.req_str("payload_digest_hex").unwrap(),
            "payload_digest mismatch for {vid}"
        );
        assert_eq!(
            id.effect_id.to_hex(),
            v.req_str("effect_id_hex").unwrap(),
            "effect_id mismatch for {vid}"
        );
        assert_eq!(
            id.dedup_key.to_hex(),
            v.req_str("dedup_key_hex").unwrap(),
            "dedup_key mismatch for {vid}"
        );
        derived_by_id.insert(vid.to_string(), id);
    }

    // Worker redelivery with fresh delivery_tag has distinct effect_id but identical dedup_key!
    let w1 = &derived_by_id["rmq_pg_worker_upsert_delivery_1"];
    let w2 = &derived_by_id["rmq_pg_worker_upsert_redelivery_2"];
    assert_ne!(w1.effect_id, w2.effect_id);
    assert_eq!(w1.dedup_key, w2.dedup_key);

    // Changing secret arg0 with secret_arg_mask == 1 MUST NOT alter payload_digest or effect_id.
    let s_bid = BehaviorId::new(sha256(b"au-i2:secret_vault"));
    let s_alt = DispatchedEffect {
        seq: 1,
        index: 0,
        tag: 0,
        port: "audit".into(),
        args: vec![0xDEAD_BEEF_1234_5678, 17],
        secret_arg_mask: 1,
    };
    let s_alt_id = DurableEffectIdentity::derive(s_bid, &s_alt, &DedupAssumption::UniqueEffectId);
    assert_eq!(
        s_alt_id,
        derived_by_id["secret_vault_audit_redacted_invariant"]
    );

    // Secret-masked argument index CANNOT be used as public UniquePayloadArg dedup key:
    // falls back safely to effect_id without hashing secret bytes!
    let s_bad_dedup = DurableEffectIdentity::derive(
        s_bid,
        &s_alt,
        &DedupAssumption::UniquePayloadArg("audit".into(), 0),
    );
    assert_eq!(s_bad_dedup.dedup_key, s_bad_dedup.effect_id);
}

// ===========================================================================
// 2. Real G4 funded_ledger through boundary + sync rejection + negative gates
// ===========================================================================

#[test]
fn funded_ledger_real_rv64_boundary_sync_rejection_and_lossy_substitute_denied() {
    let dir = temp_dir("funded_ledger_boundary");
    let cas = CasStore::new(dir.join("cas"));
    let bid = BehaviorId::new(sha256(b"au-i2:funded_ledger"));
    let did = DeployId::new(sha256(b"au-i2:funded_ledger:deploy"));
    let kid = CoreKernelId::new(sha256(b"au-i2:kernel"));
    let words = read_rv64_words_from_bin("cas_seed/corpus_core/bins/funded_ledger.bin");
    admit_rv64_fixture(&cas, bid, did, kid, &words, 1);

    let sf = dir.join("ledger.state.json");
    let ow = outbox_wal_path(&sf);
    let ledger_rx = dir.join("receiver.ledger");

    let mut reg = ProfileRegistry::default();
    reg_durable_port(&mut reg, "transferred", VisibilityClass::PublicOnly);
    let caps = make_caps(&["transferred"]);
    let obs = default_obs(7);
    let deliveries = Arc::new(Mutex::new(Vec::new()));

    let mut rx = DiskIdempotentReceiver::new(ledger_rx.clone(), &["transferred"]);
    rx.verify_commit_before_dispatch = Some((sf.clone(), ow.clone(), bid));
    let apply_count = Arc::clone(&rx.apply_count);

    let mut rt = ServeCoreRuntime::load(
        funded_ledger_meta(bid, did),
        caps.clone(),
        &cas,
        kid,
        ServeCoreConfig {
            state_file: Some(sf.clone()),
            ..ServeCoreConfig::default()
        },
    )
    .unwrap();
    rt.set_effect_dispatcher(Box::new(DurableProfileDispatcher {
        behavior_id: bid,
        owner_epoch: 7,
        registry: reg.clone(),
        dedup: DedupAssumption::UniqueEffectId,
        obs: Arc::clone(&obs),
        deliveries: Arc::clone(&deliveries),
        receiver: rx,
    }));

    // Single-authority lock prevents a second ServeCoreRuntime authority on the same state file!
    let second_auth = ServeCoreRuntime::load(
        funded_ledger_meta(bid, did),
        caps.clone(),
        &cas,
        kid,
        ServeCoreConfig {
            state_file: Some(sf.clone()),
            ..ServeCoreConfig::default()
        },
    );
    assert!(
        second_auth.is_err(),
        "second authority opening same state_file must be refused by ExclusiveFileLock"
    );

    // 1. Valid transfer(0, 1, 250): Observe -> Transition -> Commit -> Interact.
    let ok = rt.process_command(0, [0, 1, 250]).unwrap();
    match ok {
        EventOutcome::Accepted {
            reply,
            durable_seq,
            effects,
            ..
        } => {
            assert_eq!(reply, 250);
            assert_eq!(durable_seq, 1);
            assert_eq!(effects.len(), 1);
            assert_eq!(effects[0].port, "transferred");
            assert_eq!(effects[0].args, vec![0, 1, 250]);
        }
        other => panic!("expected Accepted, got {other:?}"),
    }
    assert_eq!(rt.state(), &[750, 1250, 1000, 1000]);
    assert_eq!(rt.state().iter().sum::<u64>(), 4000);
    assert!(rt.pending_outbox_entries().is_empty());
    assert_eq!(apply_count.load(Ordering::SeqCst), 1);

    // Verify 0600 permissions on durable state and outbox WAL on Unix.
    #[cfg(unix)]
    {
        assert_eq!(
            fs::metadata(&sf).unwrap().permissions().mode() & 0o777,
            0o600
        );
        assert_eq!(
            fs::metadata(&ow).unwrap().permissions().mode() & 0o777,
            0o600
        );
    }

    // Verify deterministic dispatch identity matches golden vector!
    let expected_id = DurableEffectIdentity::derive(
        bid,
        &DispatchedEffect {
            seq: 1,
            index: 0,
            tag: 0,
            port: "transferred".into(),
            args: vec![0, 1, 250],
            secret_arg_mask: 0,
        },
        &DedupAssumption::UniqueEffectId,
    );
    {
        let recs = deliveries.lock().unwrap();
        assert_eq!(recs.len(), 1);
        assert_eq!(recs[0].0, expected_id);
        assert_eq!(recs[0].1, ReceiverOutcome::Applied);
        assert!(recs[0].2);
    }

    // 2. Synchronous ledger rejections (insufficient balance, self-transfer, zero amount):
    //    MUST commit zero state mutation and emit zero external work!
    let sf_before = fs::read(&sf).unwrap();
    for bad_args in [[0, 1, 900], [1, 1, 50], [1, 2, 0]] {
        let rej = rt.process_command(0, bad_args).unwrap();
        assert_eq!(rej, EventOutcome::Rejected { durable_seq: 1 });
    }
    assert_eq!(rt.state(), &[750, 1250, 1000, 1000]);
    assert_eq!(rt.state().iter().sum::<u64>(), 4000);
    assert_eq!(fs::read(&sf).unwrap(), sf_before);
    assert!(rt.pending_outbox_entries().is_empty());
    assert_eq!(apply_count.load(Ordering::SeqCst), 1);
    assert_eq!(deliveries.lock().unwrap().len(), 1);

    // 3. Stale authority / invalid owner epoch MUST fail closed BEFORE commit!
    obs.lock().unwrap().authority_valid = false;
    let denied_auth = rt.process_command(0, [1, 2, 100]).unwrap();
    assert!(matches!(
        denied_auth,
        EventOutcome::CapabilityDenied { durable_seq: 1, .. }
    ));
    assert_eq!(rt.state(), &[750, 1250, 1000, 1000]);
    assert_eq!(apply_count.load(Ordering::SeqCst), 1);
    obs.lock().unwrap().authority_valid = true;

    // 4. Negative check: substituting a BestEffort (lossy) port for required Durable port
    //    MUST fail closed BEFORE commit with LossySubstituteForRequired!
    let mut bad_reg = ProfileRegistry::default();
    reg_best_effort_port(&mut bad_reg, "transferred");
    rt.set_effect_dispatcher(Box::new(DurableProfileDispatcher {
        behavior_id: bid,
        owner_epoch: 7,
        registry: bad_reg,
        dedup: DedupAssumption::UniqueEffectId,
        obs: Arc::clone(&obs),
        deliveries: Arc::clone(&deliveries),
        receiver: DiskIdempotentReceiver::new(ledger_rx.clone(), &["transferred"]),
    }));
    let lossy_denial = rt.process_command(0, [1, 2, 100]).unwrap();
    match lossy_denial {
        EventOutcome::CapabilityDenied {
            reason,
            durable_seq,
            ..
        } => {
            assert_eq!(durable_seq, 1);
            assert!(
                reason.contains("LossySubstituteForRequired"),
                "expected LossySubstituteForRequired, got: {reason}"
            );
        }
        other => panic!("expected CapabilityDenied, got {other:?}"),
    }
    assert_eq!(rt.state(), &[750, 1250, 1000, 1000]);
    assert_eq!(apply_count.load(Ordering::SeqCst), 1);

    // 5. Negative check: missing receiver bound for durable port fails closed BEFORE commit!
    rt.set_effect_dispatcher(Box::new(DurableProfileDispatcher {
        behavior_id: bid,
        owner_epoch: 7,
        registry: reg,
        dedup: DedupAssumption::UniqueEffectId,
        obs,
        deliveries,
        receiver: DiskIdempotentReceiver::new(ledger_rx, &[]),
    }));
    let miss_rx = rt.process_command(0, [1, 2, 100]).unwrap();
    assert!(matches!(
        miss_rx,
        EventOutcome::CapabilityDenied { durable_seq: 1, .. }
    ));
    assert_eq!(rt.state(), &[750, 1250, 1000, 1000]);

    drop(rt);
    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// 3. Fault scenarios 1 & 2: Crash before commit; crash after commit before dispatch
// ===========================================================================

#[test]
fn live_crash_before_commit_and_after_commit_before_dispatch() {
    let dir = temp_dir("crash_before_after_commit");
    let cas = CasStore::new(dir.join("cas"));
    let bid = BehaviorId::new(sha256(b"au-i2:crash_ledger"));
    let did = DeployId::new(sha256(b"au-i2:crash_ledger:deploy"));
    let kid = CoreKernelId::new(sha256(b"au-i2:kernel"));
    let words = read_rv64_words_from_bin("cas_seed/corpus_core/bins/funded_ledger.bin");
    admit_rv64_fixture(&cas, bid, did, kid, &words, 1);

    let sf = dir.join("ledger.state.json");
    let ow = outbox_wal_path(&sf);
    let rx_file = dir.join("receiver.ledger");

    let mut reg = ProfileRegistry::default();
    reg_durable_port(&mut reg, "transferred", VisibilityClass::PublicOnly);
    let caps = make_caps(&["transferred"]);

    // --- Scenario 1: Crash BEFORE commit ---
    // Durable state at seq=0, uncommitted outbox.wal entry staged at seq=1 on disk (real fsync).
    DurableStateFile {
        schema_version: 1,
        behavior_id: bid,
        seq: 0,
        durable_words: vec![1000, 1000, 1000, 1000],
    }
    .save_atomic(&sf)
    .unwrap();
    let mut staged = OutboxWal::empty(bid);
    staged.upsert_entry(OutboxEntry {
        seq: 1,
        effects: vec![DispatchedEffect {
            seq: 1,
            index: 0,
            tag: 0,
            port: "transferred".into(),
            args: vec![0, 1, 300],
            secret_arg_mask: 0,
        }],
        out_log_acked: true,
        adapter_acked_count: 0,
        adapters_required: true,
    });
    staged.save_atomic(&ow).unwrap();

    // Restart after crash-before-commit: ServeCoreRuntime::load discards uncommitted seq=1 cleanly!
    let deliveries1 = Arc::new(Mutex::new(Vec::new()));
    let rx1 = DiskIdempotentReceiver::new(rx_file.clone(), &["transferred"]);
    let apply1 = Arc::clone(&rx1.apply_count);
    let mut rt1 = ServeCoreRuntime::load(
        funded_ledger_meta(bid, did),
        caps.clone(),
        &cas,
        kid,
        ServeCoreConfig {
            state_file: Some(sf.clone()),
            ..ServeCoreConfig::default()
        },
    )
    .unwrap();
    rt1.set_effect_dispatcher(Box::new(DurableProfileDispatcher {
        behavior_id: bid,
        owner_epoch: 1,
        registry: reg.clone(),
        dedup: DedupAssumption::UniqueEffectId,
        obs: default_obs(1),
        deliveries: Arc::clone(&deliveries1),
        receiver: rx1,
    }));
    assert_eq!(rt1.durable_seq(), 0);
    assert_eq!(rt1.state(), &[1000, 1000, 1000, 1000]);
    assert!(rt1.pending_outbox_entries().is_empty());
    assert_eq!(rt1.drain_outbox().unwrap(), 0);
    assert_eq!(apply1.load(Ordering::SeqCst), 0);
    assert!(deliveries1.lock().unwrap().is_empty());
    assert!(!rx_file.exists());

    // --- Scenario 2: Crash AFTER commit BEFORE dispatch ---
    // Commit transfer(0, 1, 250) while receiver returns Unavailable (simulates crash right after
    // DurableStateFile + outbox.wal fsync before external dispatch).
    let deliveries2 = Arc::new(Mutex::new(Vec::new()));
    let rx2 = DiskIdempotentReceiver::new(rx_file.clone(), &["transferred"]);
    rx2.stalled.store(true, Ordering::SeqCst);
    let apply2 = Arc::clone(&rx2.apply_count);
    rt1.set_effect_dispatcher(Box::new(DurableProfileDispatcher {
        behavior_id: bid,
        owner_epoch: 1,
        registry: reg.clone(),
        dedup: DedupAssumption::UniqueEffectId,
        obs: default_obs(1),
        deliveries: Arc::clone(&deliveries2),
        receiver: rx2,
    }));

    let outcome = rt1.process_command(0, [0, 1, 250]).unwrap();
    assert!(matches!(
        outcome,
        EventOutcome::CommittedOutboxPending { durable_seq: 1, .. }
    ));
    assert_eq!(rt1.state(), &[750, 1250, 1000, 1000]);
    assert_eq!(rt1.pending_outbox_entries().len(), 1);
    assert_eq!(apply2.load(Ordering::SeqCst), 0);
    let pre_crash_id = {
        let recs = deliveries2.lock().unwrap();
        assert_eq!(recs.len(), 1);
        assert_eq!(recs[0].1, ReceiverOutcome::Unavailable);
        assert!(!recs[0].2);
        recs[0].0.clone()
    };
    // Simulate process crash (drop runtime without draining outbox).
    drop(rt1);

    // On-disk state & outbox MUST both be durably committed at seq=1.
    let on_disk_st = DurableStateFile::load_and_verify(&sf, bid).unwrap();
    assert_eq!(on_disk_st.seq, 1);
    assert_eq!(on_disk_st.durable_words, vec![750, 1250, 1000, 1000]);
    let on_disk_wal = OutboxWal::load_or_empty(&ow, bid).unwrap();
    assert_eq!(on_disk_wal.entries.len(), 1);
    assert_eq!(on_disk_wal.entries[0].seq, 1);

    // Restart runtime with healthy receiver and drain outbox: exact stable effect_id recovered!
    let deliveries3 = Arc::new(Mutex::new(Vec::new()));
    let mut rx3 = DiskIdempotentReceiver::new(rx_file, &["transferred"]);
    rx3.verify_commit_before_dispatch = Some((sf.clone(), ow.clone(), bid));
    let apply3 = Arc::clone(&rx3.apply_count);
    let mut rt2 = ServeCoreRuntime::load(
        funded_ledger_meta(bid, did),
        caps,
        &cas,
        kid,
        ServeCoreConfig {
            state_file: Some(sf.clone()),
            ..ServeCoreConfig::default()
        },
    )
    .unwrap();
    rt2.set_effect_dispatcher(Box::new(DurableProfileDispatcher {
        behavior_id: bid,
        owner_epoch: 1,
        registry: reg,
        dedup: DedupAssumption::UniqueEffectId,
        obs: default_obs(1),
        deliveries: Arc::clone(&deliveries3),
        receiver: rx3,
    }));
    assert_eq!(rt2.durable_seq(), 1);
    assert_eq!(rt2.state(), &[750, 1250, 1000, 1000]);
    assert_eq!(rt2.pending_outbox_entries().len(), 1);

    let drained = rt2.drain_outbox().unwrap();
    assert_eq!(drained, 1);
    assert!(rt2.pending_outbox_entries().is_empty());
    assert_eq!(apply3.load(Ordering::SeqCst), 1);
    {
        let recs = deliveries3.lock().unwrap();
        assert_eq!(recs.len(), 1);
        assert_eq!(recs[0].0, pre_crash_id);
        assert_eq!(recs[0].1, ReceiverOutcome::Applied);
        assert!(recs[0].2);
    }

    drop(rt2);
    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// 4. Fault scenarios 3 & 4: Crash after receiver action before ACK + duplicate
//    delivery + real G4 rmq_pg_worker redelivery under UniquePayloadArg(msg_id)
// ===========================================================================

#[test]
fn live_crash_after_receiver_action_before_ack_and_duplicate_delivery() {
    let dir = temp_dir("ambiguous_and_dedup");
    let cas = CasStore::new(dir.join("cas"));
    let kid = CoreKernelId::new(sha256(b"au-i2:kernel"));

    // --- Part A: funded_ledger crash after receiver commit before ACK ---
    let f_bid = BehaviorId::new(sha256(b"au-i2:ambig_ledger"));
    let f_did = DeployId::new(sha256(b"au-i2:ambig_ledger:deploy"));
    let f_words = read_rv64_words_from_bin("cas_seed/corpus_core/bins/funded_ledger.bin");
    admit_rv64_fixture(&cas, f_bid, f_did, kid, &f_words, 1);

    let f_sf = dir.join("ambig_ledger.state.json");
    let f_ow = outbox_wal_path(&f_sf);
    let f_rx_file = dir.join("ambig_ledger.receiver.log");
    let mut f_reg = ProfileRegistry::default();
    reg_durable_port(&mut f_reg, "transferred", VisibilityClass::PublicOnly);
    let f_caps = make_caps(&["transferred"]);

    let f_del1 = Arc::new(Mutex::new(Vec::new()));
    let f_rx1 = DiskIdempotentReceiver::new(f_rx_file.clone(), &["transferred"]);
    f_rx1
        .fault_mode
        .lock()
        .unwrap()
        .insert("transferred".into(), vec![FaultAction::ApplyThenAmbiguous]);
    let f_apply1 = Arc::clone(&f_rx1.apply_count);
    let f_ambig1 = Arc::clone(&f_rx1.ambiguous_count);

    let mut f_rt1 = ServeCoreRuntime::load(
        funded_ledger_meta(f_bid, f_did),
        f_caps.clone(),
        &cas,
        kid,
        ServeCoreConfig {
            state_file: Some(f_sf.clone()),
            ..ServeCoreConfig::default()
        },
    )
    .unwrap();
    f_rt1.set_effect_dispatcher(Box::new(DurableProfileDispatcher {
        behavior_id: f_bid,
        owner_epoch: 2,
        registry: f_reg.clone(),
        dedup: DedupAssumption::UniqueEffectId,
        obs: default_obs(2),
        deliveries: Arc::clone(&f_del1),
        receiver: f_rx1,
    }));

    // Receiver durably applies to disk, then returns Ambiguous (ACK lost/crashed).
    // Runtime MUST NOT treat Ambiguous as durable receiver success: keeps item in outbox.wal!
    let out1 = f_rt1.process_command(0, [0, 1, 250]).unwrap();
    assert!(matches!(
        out1,
        EventOutcome::CommittedOutboxPending { durable_seq: 1, .. }
    ));
    assert_eq!(f_apply1.load(Ordering::SeqCst), 1);
    assert_eq!(f_ambig1.load(Ordering::SeqCst), 1);
    assert_eq!(f_rt1.pending_outbox_entries().len(), 1);
    let ambig_rec = {
        let g = f_del1.lock().unwrap();
        assert_eq!(g.len(), 1);
        assert_eq!(g[0].1, ReceiverOutcome::Ambiguous);
        assert!(!g[0].2, "Ambiguous MUST NOT ack outbox!");
        g[0].clone()
    };
    drop(f_rt1);

    // Restart & replay: receiver detects dedup_key on disk -> DuplicateAcked, 0 double-apply!
    let f_del2 = Arc::new(Mutex::new(Vec::new()));
    let mut f_rx2 = DiskIdempotentReceiver::new(f_rx_file.clone(), &["transferred"]);
    f_rx2.verify_commit_before_dispatch = Some((f_sf.clone(), f_ow.clone(), f_bid));
    let f_apply2 = Arc::clone(&f_rx2.apply_count);
    let f_dup2 = Arc::clone(&f_rx2.duplicate_count);

    let mut f_rt2 = ServeCoreRuntime::load(
        funded_ledger_meta(f_bid, f_did),
        f_caps,
        &cas,
        kid,
        ServeCoreConfig {
            state_file: Some(f_sf),
            ..ServeCoreConfig::default()
        },
    )
    .unwrap();
    f_rt2.set_effect_dispatcher(Box::new(DurableProfileDispatcher {
        behavior_id: f_bid,
        owner_epoch: 2,
        registry: f_reg,
        dedup: DedupAssumption::UniqueEffectId,
        obs: default_obs(2),
        deliveries: Arc::clone(&f_del2),
        receiver: f_rx2,
    }));

    assert_eq!(f_rt2.drain_outbox().unwrap(), 1);
    assert!(f_rt2.pending_outbox_entries().is_empty());
    assert_eq!(
        f_apply2.load(Ordering::SeqCst),
        0,
        "logical effect MUST NOT be double-applied on replay!"
    );
    assert_eq!(f_dup2.load(Ordering::SeqCst), 1);
    assert_eq!(
        fs::read_to_string(&f_rx_file).unwrap().lines().count(),
        1,
        "receiver disk ledger must contain exactly 1 logical row"
    );
    {
        let g = f_del2.lock().unwrap();
        assert_eq!(g.len(), 1);
        assert_eq!(g[0].0, ambig_rec.0);
        assert_eq!(g[0].1, ReceiverOutcome::DuplicateAcked);
        assert!(g[0].2, "DuplicateAcked correlates safe outbox completion");
    }
    drop(f_rt2);

    // --- Part B: Real G4 rmq_pg_worker_rv64.bin redelivery with fresh delivery_tag ---
    // Dedup assumption: UniquePayloadArg("worker_eff_1", 1) => Postgres UNIQUE(msg_id)!
    let w_bid = BehaviorId::new(sha256(b"au-i2:rmq_pg_worker"));
    let w_did = DeployId::new(sha256(b"au-i2:rmq_pg_worker:deploy"));
    let w_words =
        read_rv64_words_from_bin("cas_seed/machines/rmq_pg_worker/rmq_pg_worker_rv64.bin");
    admit_rv64_fixture(&cas, w_bid, w_did, kid, &w_words, 4);

    let w_sf = dir.join("worker.state.json");
    let w_ow = outbox_wal_path(&w_sf);
    let w_rx_file = dir.join("worker.pg_sink.log");
    let mut w_reg = ProfileRegistry::default();
    for p in ["worker_eff_0", "worker_eff_1", "worker_eff_2"] {
        reg_durable_port(&mut w_reg, p, VisibilityClass::PublicOnly);
    }
    let w_caps = make_caps(&["worker_eff_0", "worker_eff_1", "worker_eff_2"]);
    let w_del = Arc::new(Mutex::new(Vec::new()));
    let mut w_rx = DiskIdempotentReceiver::new(
        w_rx_file.clone(),
        &["worker_eff_0", "worker_eff_1", "worker_eff_2"],
    );
    w_rx.verify_commit_before_dispatch = Some((w_sf.clone(), w_ow, w_bid));
    // First pg_commit (worker_eff_2) returns Ambiguous after disk commit, then retry succeeds!
    w_rx.fault_mode
        .lock()
        .unwrap()
        .insert("worker_eff_2".into(), vec![FaultAction::ApplyThenAmbiguous]);
    let w_dup = Arc::clone(&w_rx.duplicate_count);

    let mut w_rt = ServeCoreRuntime::load(
        rmq_pg_worker_meta(w_bid, w_did),
        w_caps,
        &cas,
        kid,
        ServeCoreConfig {
            state_file: Some(w_sf),
            ..ServeCoreConfig::default()
        },
    )
    .unwrap();
    w_rt.set_effect_dispatcher(Box::new(DurableProfileDispatcher {
        behavior_id: w_bid,
        owner_epoch: 3,
        registry: w_reg,
        dedup: DedupAssumption::UniquePayloadArg("worker_eff_1".into(), 1),
        obs: default_obs(3),
        deliveries: Arc::clone(&w_del),
        receiver: w_rx,
    }));

    // Step 1: rmq_deliver(delivery_tag=1, msg_id=7, payload=42) -> worker_eff_2 Ambiguous!
    let r1 = w_rt.process_command(0, [1, 7, 42]).unwrap();
    assert!(matches!(
        r1,
        EventOutcome::CommittedOutboxPending { durable_seq: 1, .. }
    ));
    assert_eq!(w_rt.drain_outbox().unwrap(), 1); // retries worker_eff_2 -> DuplicateAcked

    // Step 2: pg_commit_timeout_ambiguous(tx_id=1) -> emits pg_rollback(1), rmq_nack_requeue(1).
    assert!(matches!(
        w_rt.process_command(5, [1, 0, 0]).unwrap(),
        EventOutcome::Accepted { durable_seq: 2, .. }
    ));

    // Step 3: Broker redelivers msg_id=7 with FRESH delivery_tag=2!
    // worker_eff_1 has a NEW effect_id (seq=3, tag=2) but IDENTICAL dedup_key (msg_id=7)!
    assert!(matches!(
        w_rt.process_command(0, [2, 7, 42]).unwrap(),
        EventOutcome::Accepted { durable_seq: 3, .. }
    ));

    // Step 4: pg_commit_committed(2) -> drain_outbox_ack(2) -> ack_duplicate(3, 7).
    assert!(matches!(
        w_rt.process_command(2, [2, 0, 0]).unwrap(),
        EventOutcome::Accepted { durable_seq: 4, .. }
    ));
    assert!(matches!(
        w_rt.process_command(3, [2, 0, 0]).unwrap(),
        EventOutcome::Accepted { durable_seq: 5, .. }
    ));
    assert!(matches!(
        w_rt.process_command(1, [3, 7, 0]).unwrap(),
        EventOutcome::Accepted { durable_seq: 6, .. }
    ));
    // processed_mask has bit 7 set (1 << 7 = 128), committed_count == 1, has_pending_ack == 0.
    assert_eq!(w_rt.state()[0], 1u64 << 7);
    assert_eq!(w_rt.state()[1], 1);
    assert_eq!(w_rt.state()[2], 0);
    assert!(w_dup.load(Ordering::SeqCst) >= 2);

    // Inspect correlated delivery records for worker_eff_1 (index 1 on seq 1 vs seq 3):
    let upserts: Vec<DeliveryRecord> = w_del
        .lock()
        .unwrap()
        .iter()
        .filter(|r| r.0.effect_index == 1 && (r.0.commit_seq == 1 || r.0.commit_seq == 3))
        .cloned()
        .collect();
    assert_eq!(upserts.len(), 2);
    assert_ne!(upserts[0].0.effect_id, upserts[1].0.effect_id);
    assert_eq!(upserts[0].0.dedup_key, upserts[1].0.dedup_key);
    assert_eq!(upserts[0].1, ReceiverOutcome::Applied);
    assert_eq!(upserts[1].1, ReceiverOutcome::DuplicateAcked);
    assert!(upserts[1].2);

    // Disk sink holds ONLY ONE row for msg_id=7's dedup_key (zero double logical write!).
    let target_dk = upserts[0].0.dedup_key.to_hex();
    let msg7_rows = fs::read_to_string(&w_rx_file)
        .unwrap()
        .lines()
        .filter(|l| l.starts_with(&target_dk))
        .count();
    assert_eq!(msg7_rows, 1);

    drop(w_rt);
    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// 5. Fault scenario 5: Partial / torn WAL record (bounded truncation + fail-closed)
// ===========================================================================

#[test]
fn live_partial_torn_wal_fail_closed_and_bounded_truncation_recovery() {
    let dir = temp_dir("torn_wal");
    let cas_root = dir.join("cas");
    fs::create_dir_all(&cas_root).unwrap();

    // --- Part A: ResidentDeltaStore delta.wal torn trailing frame (bounded truncation) ---
    let bid = BehaviorId::new(sha256(b"au-i2:resident_torn_wal"));
    let binding = ResumeBinding {
        behavior_id: bid,
        target_id: TargetId(sha256(b"rv64im")),
        receipt_id: sha256(b"au-i2:receipt"),
        repr_id: "direct_kv_65k".into(),
        core_kernel_id: CoreKernelId(sha256(b"au-i2:kernel")),
        schema_version: RESIDENT_DEFAULT_SCHEMA_VERSION,
        epoch: 1,
    };
    let snap_path = dir.join("resident.snap");
    let wal_path = delta_wal_path(&snap_path);
    let snap = ResidentSnapshot::build(binding.clone(), 0, Vec::new(), BTreeMap::new()).unwrap();
    atomic_write_private(&snap_path, &snap.encode_bytes().unwrap()).unwrap();
    atomic_write_private(&wal_path, &[]).unwrap();

    let mut reg = ProfileRegistry::default();
    reg_durable_port(&mut reg, "kv_audit", VisibilityClass::PublicOnly);
    let caps = make_caps(&["kv_audit"]);
    let rx_file = dir.join("resident.rx.log");
    let mut disp = DurableProfileDispatcher {
        behavior_id: bid,
        owner_epoch: 1,
        registry: reg,
        dedup: DedupAssumption::UniqueEffectId,
        obs: default_obs(1),
        deliveries: Arc::new(Mutex::new(Vec::new())),
        receiver: DiskIdempotentReceiver::new(rx_file, &["kv_audit"]),
    };

    let mut store = ResidentDeltaStore::open_existing(
        &snap_path,
        &cas_root,
        binding.clone(),
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .unwrap();
    for seq in 1u64..=5 {
        let eff = ProposedEffect {
            effect_id: seq,
            port_name: "kv_audit".into(),
            record: EffectRecord {
                tag: 1,
                arg0: seq,
                arg1: seq * 100,
                arg2: 0,
            },
            payload_bytes: 16,
            initialized: true,
            epoch_deadline: None,
            secret_present: false,
            expected_law: Some(ObservableProfileLaw {
                visibility: VisibilityClass::PublicOnly,
                ..ObservableProfileLaw::canonical(ProfileKind::Durable)
            }),
        };
        let res = disp
            .commit_resident_delta(&mut store, &caps, (seq, seq * 100, vec![eff], true))
            .unwrap();
        assert!(matches!(
            res,
            ResidentDeltaOutcome::Committed(rep, ids, drops, phases)
                if rep.seq == seq
                    && rep.encoded_delta_bytes == CANONICAL_MAP_DELTA_BYTES
                    && ids.len() == 1
                    && drops.is_empty()
                    && phases == [BoundaryPhase::Observe, BoundaryPhase::Transition, BoundaryPhase::Commit, BoundaryPhase::Interact]
        ));
    }
    let valid_wal_len = fs::metadata(&wal_path).unwrap().len() as usize;

    // Commit seq=6 then simulate an OS crash tearing seq=6 mid-body (real WAL frame prefix).
    let eff6 = ProposedEffect {
        effect_id: 6,
        port_name: "kv_audit".into(),
        record: EffectRecord {
            tag: 1,
            arg0: 6,
            arg1: 600,
            arg2: 0,
        },
        payload_bytes: 16,
        initialized: true,
        epoch_deadline: None,
        secret_present: false,
        expected_law: Some(ObservableProfileLaw {
            visibility: VisibilityClass::PublicOnly,
            ..ObservableProfileLaw::canonical(ProfileKind::Durable)
        }),
    };
    let _ = disp
        .commit_resident_delta(&mut store, &caps, (6, 600, vec![eff6], true))
        .unwrap();
    drop(store);

    let full_wal_6 = fs::read(&wal_path).unwrap();
    let frame6 = &full_wal_6[valid_wal_len..];
    assert!(frame6.len() > 48);
    let torn_body_len = 40usize;
    {
        let f = OpenOptions::new().write(true).open(&wal_path).unwrap();
        f.set_len((valid_wal_len + torn_body_len) as u64).unwrap();
        f.sync_all().unwrap();
    }
    assert_eq!(
        fs::metadata(&wal_path).unwrap().len() as usize,
        valid_wal_len + torn_body_len
    );

    // Reopen: bounded truncation trims torn seq=6 cleanly, preserves exact committed prefix seq=5!
    let recovered = ResidentDeltaStore::open_existing(
        &snap_path,
        &cas_root,
        binding.clone(),
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .unwrap();
    assert_eq!(recovered.active_seq(), 5);
    assert_eq!(
        recovered.recovery_report().truncated_tail_bytes,
        torn_body_len
    );
    assert_eq!(
        fs::metadata(&wal_path).unwrap().len() as usize,
        valid_wal_len
    );
    for seq in 1u64..=5 {
        assert_eq!(recovered.get(seq), Some(seq * 100));
    }
    assert_eq!(recovered.get(6), None);
    assert_eq!(recovered.pending_outbox().len(), 5);

    // Also test torn mid-header (< 8 bytes) using real header prefix bytes!
    drop(recovered);
    {
        let mut f = OpenOptions::new().append(true).open(&wal_path).unwrap();
        f.write_all(&frame6[..3]).unwrap();
        f.sync_all().unwrap();
    }
    let mut recovered2 = ResidentDeltaStore::open_existing(
        &snap_path,
        &cas_root,
        binding.clone(),
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .unwrap();
    assert_eq!(recovered2.active_seq(), 5);
    assert_eq!(recovered2.recovery_report().truncated_tail_bytes, 3);
    // Drain outbox cleanly after torn-tail recovery!
    let drained = disp.dispatch_resident_outbox(&mut recovered2).unwrap();
    assert_eq!(drained.len(), 5);
    assert!(
        drained
            .iter()
            .all(|r| r.1 == ReceiverOutcome::Applied && r.2)
    );
    assert!(recovered2.pending_outbox().is_empty());
    drop(recovered2);

    // --- Part B: Mid-log / checksum corruption in delta.wal MUST fail closed ---
    let mut wal_bytes = fs::read(&wal_path).unwrap();
    let corrupt_idx = wal_bytes.len() / 2;
    wal_bytes[corrupt_idx] ^= 0xff;
    atomic_write_private(&wal_path, &wal_bytes).unwrap();
    let corrupt_err = ResidentDeltaStore::open_existing(
        &snap_path,
        &cas_root,
        binding,
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    );
    assert!(
        corrupt_err.is_err(),
        "mid-log checksum corruption in delta.wal must fail closed"
    );

    // --- Part C: Partial / torn JSON in ServeCoreRuntime outbox.wal MUST fail closed ---
    let cas = CasStore::new(dir.join("cas_outbox"));
    let f_bid = BehaviorId::new(sha256(b"au-i2:torn_outbox"));
    let f_did = DeployId::new(sha256(b"au-i2:torn_outbox:deploy"));
    let kid = CoreKernelId::new(sha256(b"au-i2:kernel"));
    let f_words = read_rv64_words_from_bin("cas_seed/corpus_core/bins/funded_ledger.bin");
    admit_rv64_fixture(&cas, f_bid, f_did, kid, &f_words, 1);

    let sf = dir.join("torn_outbox.state.json");
    let ow = outbox_wal_path(&sf);
    DurableStateFile {
        schema_version: 1,
        behavior_id: f_bid,
        seq: 1,
        durable_words: vec![750, 1250, 1000, 1000],
    }
    .save_atomic(&sf)
    .unwrap();
    let sf_intact = fs::read(&sf).unwrap();
    // Write a torn/truncated JSON fragment into outbox.wal.
    atomic_write_private(&ow, br#"{"schema_version":1,"behavior_id":"dead"#).unwrap();

    let load_err = ServeCoreRuntime::load(
        funded_ledger_meta(f_bid, f_did),
        make_caps(&["transferred"]),
        &cas,
        kid,
        ServeCoreConfig {
            state_file: Some(sf.clone()),
            ..ServeCoreConfig::default()
        },
    );
    assert!(
        load_err.is_err(),
        "torn outbox.wal JSON must fail closed on startup"
    );
    // Committed DurableStateFile MUST remain untouched and intact!
    assert_eq!(fs::read(&sf).unwrap(), sf_intact);

    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// 6. Fault scenario 6: Stalled adapter + FIFO zero drop + 0600 secret isolation
// ===========================================================================

#[test]
fn live_stalled_adapter_fifo_zero_drop_and_secret_0600_isolation() {
    let dir = temp_dir("stalled_secret_fifo");
    let cas = CasStore::new(dir.join("cas"));
    let bid = BehaviorId::new(sha256(b"au-i2:secret_vault"));
    let did = DeployId::new(sha256(b"au-i2:secret_vault:deploy"));
    let kid = CoreKernelId::new(sha256(b"au-i2:kernel"));
    let words = secret_vault_words();
    admit_rv64_fixture(&cas, bid, did, kid, &words, 4);

    let sf = dir.join("vault.state.json");
    let ow = outbox_wal_path(&sf);
    let sp = secret_state_path(&sf);
    let ol = dir.join("vault.out.ndjson");
    let rx_file = dir.join("vault.rx.log");

    // Start a genuinely stalled loopback TCP peer (accepts connection, sleeps unread for 1.5s).
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let sidecar_addr = listener.local_addr().unwrap();
    let peer_stop = Arc::new(AtomicBool::new(false));
    let peer_stop_c = Arc::clone(&peer_stop);
    let peer_handle = thread::spawn(move || {
        if let Ok((_sock, _)) = listener.accept() {
            while !peer_stop_c.load(Ordering::SeqCst) {
                thread::sleep(Duration::from_millis(20));
            }
        }
    });

    // Negative visibility check first: secret-bearing `audit` on `PublicOnly` MUST be denied!
    let mut bad_reg = ProfileRegistry::default();
    reg_durable_port(&mut bad_reg, "audit", VisibilityClass::PublicOnly);
    let caps = make_caps(&["audit"]);
    let mut rt = ServeCoreRuntime::load(
        secret_vault_meta(bid, did),
        caps.clone(),
        &cas,
        kid,
        ServeCoreConfig {
            state_file: Some(sf.clone()),
            out_log: Some(ol.clone()),
            ..ServeCoreConfig::default()
        },
    )
    .unwrap();
    rt.add_sidecar_sink(Box::new(
        NonBlockingTcpSink::connect_addr(sidecar_addr).unwrap(),
    ));
    rt.set_effect_dispatcher(Box::new(DurableProfileDispatcher {
        behavior_id: bid,
        owner_epoch: 5,
        registry: bad_reg,
        dedup: DedupAssumption::UniqueEffectId,
        obs: default_obs(5),
        deliveries: Arc::new(Mutex::new(Vec::new())),
        receiver: DiskIdempotentReceiver::new(rx_file.clone(), &["audit"]),
    }));
    let canary: u64 = 0x5EC7_E700_CAFE_BABE;
    let vis_denial = rt.process_command(0, [7, canary, 0]).unwrap();
    assert!(matches!(
        vis_denial,
        EventOutcome::CapabilityDenied { durable_seq: 0, .. }
    ));

    // Now configure proper `RedactedPublic` durable port with STALLED receiver (`Unavailable`).
    let mut reg = ProfileRegistry::default();
    reg_durable_port(&mut reg, "audit", VisibilityClass::RedactedPublic);
    let deliveries = Arc::new(Mutex::new(Vec::new()));
    let rx = DiskIdempotentReceiver::new(rx_file.clone(), &["audit"]);
    rx.stalled.store(true, Ordering::SeqCst);
    let stalled_flag = Arc::clone(&rx.stalled);
    let delivered_seqs = Arc::clone(&rx.delivered_seqs);
    rt.set_effect_dispatcher(Box::new(DurableProfileDispatcher {
        behavior_id: bid,
        owner_epoch: 5,
        registry: reg,
        dedup: DedupAssumption::UniqueEffectId,
        obs: default_obs(5),
        deliveries: Arc::clone(&deliveries),
        receiver: rx,
    }));

    // Commit 3 secret-bearing updates while BOTH durable adapter AND TCP sidecar are stalled!
    let t0 = Instant::now();
    for step in 1u64..=3 {
        let out = rt.process_command(0, [step * 10, canary, 0]).unwrap();
        match out {
            EventOutcome::CommittedOutboxPending {
                reply,
                reply_redacted,
                durable_seq,
                ..
            } => {
                assert_eq!(durable_seq, step);
                assert!(reply_redacted, "secret reply must be redacted!");
                assert_eq!(reply, 0, "redacted reply word must be 0, never secret!");
            }
            other => panic!("expected CommittedOutboxPending, got {other:?}"),
        }
    }
    let stalled_commit_ms = t0.elapsed().as_millis();
    assert!(
        stalled_commit_ms < 2000,
        "primary commits must not block on stalled adapter/sidecar (took {stalled_commit_ms}ms)"
    );

    // All 3 items remain safely queued in outbox.wal in strict FIFO order (zero drops!).
    let pending = rt.pending_outbox_entries();
    assert_eq!(pending.len(), 3);
    assert_eq!(
        pending.iter().map(|e| e.seq).collect::<Vec<_>>(),
        vec![1, 2, 3]
    );
    assert_eq!(rt.state(), &[0, 70]); // word 0 masked in public state, word 1 = 10 + 10 + 20 + 30 = 70

    // Verify 0600 permissions on SECRET_STATE_BASE file AND ZERO canary leaks anywhere public!
    assert!(sp.exists(), "0600 .secret_state file must exist");
    #[cfg(unix)]
    assert_eq!(
        fs::metadata(&sp).unwrap().permissions().mode() & 0o777,
        0o600
    );
    assert_no_canary("DurableStateFile", &fs::read(&sf).unwrap(), canary);
    assert_no_canary("OutboxWal", &fs::read(&ow).unwrap(), canary);
    assert_no_canary("out_log", &fs::read(&ol).unwrap(), canary);
    for rec in deliveries.lock().unwrap().iter() {
        assert_no_canary(
            "DeliveryRecord.effect_id",
            rec.0.effect_id.as_bytes(),
            canary,
        );
        assert_no_canary(
            "DeliveryRecord.payload_digest",
            rec.0.payload_digest.as_bytes(),
            canary,
        );
    }

    // Unstall durable adapter and drain outbox -> exact FIFO order seq = 1, 2, 3, zero secret leak!
    stalled_flag.store(false, Ordering::SeqCst);
    let drained = rt.drain_outbox().unwrap();
    assert_eq!(drained, 3);
    assert!(rt.pending_outbox_entries().is_empty());
    {
        let seqs = delivered_seqs.lock().unwrap();
        assert_eq!(seqs.len(), 3);
        assert_eq!(seqs.iter().map(|x| x.0).collect::<Vec<_>>(), vec![1, 2, 3]);
        // Secret arg0 was scrubbed to 0 before reaching receiver; public arg1 = 20, 40, 70.
        assert_eq!(seqs[0].4, vec![0, 20]);
        assert_eq!(seqs[1].4, vec![0, 40]);
        assert_eq!(seqs[2].4, vec![0, 70]);
    }
    assert_no_canary("receiver.ledger", &fs::read(&rx_file).unwrap(), canary);

    // Verify secret state survives restart in 0600 OpaqueSecretBlob!
    let blob = OpaqueSecretBlob::load_private_0600(&sp, 1).unwrap();
    assert!(blob.ct_eq(&OpaqueSecretBlob::from_secret_words(&[canary])));

    peer_stop.store(true, Ordering::SeqCst);
    let _ = peer_handle.join();
    drop(rt);
    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// 7. Measure & assert zero full-state copy + zero mandatory sidecar wait
//    (real warm sandboxed resident_kv_65k_rv64.bin & resident_kv_65k.wasm)
// ===========================================================================

fn spawn_warm_resident(target: ResidentTarget) -> WarmResidentRunner {
    let cfg = ResidentRunnerConfig::default();
    let scale = repo_root().join("cas_seed/scale");
    match target {
        ResidentTarget::Rv64Im => {
            let bin = fs::read(scale.join("resident_kv_65k_rv64.bin")).unwrap();
            WarmResidentRunner::spawn_rv64_unverified_harness(&bin, cfg).unwrap()
        }
        ResidentTarget::WasmInt => {
            let app = fs::read(scale.join("resident_kv_65k.wasm")).unwrap();
            let adp = fs::read(scale.join("scale_frame_adapter.wasm")).unwrap();
            WarmResidentRunner::spawn_wasm_unverified_harness(&app, &adp, cfg).unwrap()
        }
    }
}

#[test]
fn measure_zero_full_state_copy_and_zero_mandatory_sidecar_wait() {
    let cfg = ResidentRunnerConfig::default();
    assert!(
        local_rv64_resident_engine_available(&cfg),
        "bwrap + qemu-riscv64 required"
    );
    assert!(
        local_wasm_resident_engine_available(&cfg),
        "bwrap + wasmtime required"
    );

    let root = temp_dir("zero_copy_no_sidecar_wait");
    let cas_root = root.join("cas");
    fs::create_dir_all(&cas_root).unwrap();

    // Start a genuinely stalled loopback TCP peer that sleeps 2,000ms without reading.
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let stalled_addr = listener.local_addr().unwrap();
    let stop_peer = Arc::new(AtomicBool::new(false));
    let stop_peer_c = Arc::clone(&stop_peer);
    let peer = thread::spawn(move || {
        if let Ok((_conn, _)) = listener.accept() {
            let deadline = Instant::now() + Duration::from_millis(2000);
            while !stop_peer_c.load(Ordering::SeqCst) && Instant::now() < deadline {
                thread::sleep(Duration::from_millis(20));
            }
        }
    });

    // Build a SidecarSinkHub with a stalled TCP sink + saturated 1-slot channel sink.
    let mut sidecars = SidecarSinkHub::new();
    sidecars.add(Box::new(
        NonBlockingTcpSink::connect_addr(stalled_addr).unwrap(),
    ));
    let (ch_tx, _ch_rx) = std::sync::mpsc::sync_channel::<SidecarFrame>(1);
    sidecars.add(Box::new(ChannelSidecarSink::new(ch_tx)));

    let mut reg = ProfileRegistry::default();
    reg_durable_port(&mut reg, "kv_audit", VisibilityClass::PublicOnly);
    reg_best_effort_port(&mut reg, "kv_telemetry");
    let caps = make_caps(&["kv_audit", "kv_telemetry"]);

    let bid = BehaviorId::new(sha256(b"au-i2:resident_kv_65k"));
    let did = DeployId::new(sha256(b"au-i2:resident_kv_65k:deploy"));
    let kid = CoreKernelId::new(sha256(b"au-i2:kernel"));

    for target in [ResidentTarget::Rv64Im, ResidentTarget::WasmInt] {
        let mut wal_bytes_by_scale = BTreeMap::new();
        let mut full_snap_bytes_by_scale = BTreeMap::new();
        let mut wall_ms_by_scale = BTreeMap::new();

        for &n_keys in &[1024u64, 4096u64] {
            let run_dir = root.join(format!("{}_{n_keys}", target.as_str()));
            fs::create_dir_all(&run_dir).unwrap();
            let snap_path = run_dir.join("resident.snap");
            let wal_path = delta_wal_path(&snap_path);
            let rx_file = run_dir.join("rx.log");

            let binding = ResumeBinding {
                behavior_id: bid,
                target_id: TargetId(sha256(target.as_str().as_bytes())),
                receipt_id: sha256(format!("au-i2:rec:{}", target.as_str()).as_bytes()),
                repr_id: "direct_kv_65k".into(),
                core_kernel_id: kid,
                schema_version: RESIDENT_DEFAULT_SCHEMA_VERSION,
                epoch: 1,
            };

            let mut initial = BTreeMap::new();
            for k in 0..n_keys {
                initial.insert(k, 10_000 + k * 7);
            }
            let snap =
                ResidentSnapshot::build(binding.clone(), 0, Vec::new(), initial.clone()).unwrap();
            let snap_bytes = snap.encode_bytes().unwrap();
            full_snap_bytes_by_scale.insert(n_keys, snap_bytes.len());
            atomic_write_private(&snap_path, &snap_bytes).unwrap();
            atomic_write_private(&wal_path, &[]).unwrap();

            let mut store = ResidentDeltaStore::open_existing(
                &snap_path,
                &cas_root,
                binding.clone(),
                MAX_RESIDENT_KV_KEYS,
                BTreeSet::new(),
            )
            .unwrap();
            let mut guest = spawn_warm_resident(target);
            let init_kv = encode_canonical_kv_bytes(&initial).unwrap();
            guest.import_canonical_bytes(&init_kv).unwrap();
            guest.set_secret_canary(0x5EC7_E700_CAFE_BABE).unwrap();

            let mut disp = DurableProfileDispatcher {
                behavior_id: bid,
                owner_epoch: 1,
                registry: reg.clone(),
                dedup: DedupAssumption::UniqueEffectId,
                obs: default_obs(1),
                deliveries: Arc::new(Mutex::new(Vec::new())),
                receiver: DiskIdempotentReceiver::new(rx_file, &["kv_audit"]),
            };

            let mut per_commit_wal_bytes = Vec::new();
            let mut committed_ids = Vec::new();
            let t0 = Instant::now();
            const UPDATES: u64 = 32;
            for i in 0..UPDATES {
                let key = 100 + i * 7;
                let val = 0x2000_0000 + i * 997;

                // Execute real warm sandboxed guest O(1) incremental update!
                let step = guest.replace_key(key, val).unwrap();
                assert_eq!(step.touched_slots, 1);
                assert_eq!(step.delta_bytes.len(), CANONICAL_MAP_DELTA_BYTES);
                assert_eq!(step.accounting.total_transmitted(), 93);

                // Mixed effects: 1 required Durable (`kv_audit`) + 1 optional BestEffort
                // (`kv_telemetry`) with `optional_sink_ready = false` -> optional dropped with
                // accounting while required durable commit MUST succeed!
                let effs = vec![
                    ProposedEffect {
                        effect_id: i * 2,
                        port_name: "kv_audit".into(),
                        record: EffectRecord {
                            tag: 1,
                            arg0: key,
                            arg1: val,
                            arg2: 0,
                        },
                        payload_bytes: 16,
                        initialized: true,
                        epoch_deadline: None,
                        secret_present: false,
                        expected_law: Some(ObservableProfileLaw {
                            visibility: VisibilityClass::PublicOnly,
                            ..ObservableProfileLaw::canonical(ProfileKind::Durable)
                        }),
                    },
                    ProposedEffect {
                        effect_id: i * 2 + 1,
                        port_name: "kv_telemetry".into(),
                        record: EffectRecord {
                            tag: 2,
                            arg0: key,
                            arg1: val,
                            arg2: 0,
                        },
                        payload_bytes: 16,
                        initialized: true,
                        epoch_deadline: None,
                        secret_present: false,
                        expected_law: None,
                    },
                ];

                let out = disp
                    .commit_resident_delta(&mut store, &caps, (key, val, effs, false))
                    .unwrap();
                match out {
                    ResidentDeltaOutcome::Committed(rep, ids, drops, phases) => {
                        assert_eq!(rep.seq, i + 1);
                        assert_eq!(rep.encoded_delta_bytes, CANONICAL_MAP_DELTA_BYTES);
                        assert_eq!(ids.len(), 1);
                        assert_eq!(drops.len(), 1);
                        assert_eq!(drops[0].1, "kv_telemetry");
                        assert_eq!(
                            phases,
                            &[
                                BoundaryPhase::Observe,
                                BoundaryPhase::Transition,
                                BoundaryPhase::Commit,
                                BoundaryPhase::Interact,
                            ]
                        );
                        per_commit_wal_bytes.push(rep.wal_bytes_persisted);
                        committed_ids.push(ids[0].clone());
                    }
                    ResidentDeltaOutcome::Rejected(_, reason, _) => {
                        panic!("unexpected rejection on update {i}: {reason}");
                    }
                }

                // Non-blocking sidecar attempt while TCP sidecar is stalled & channel is full.
                sidecars.try_emit_all(&SidecarFrame::RunEnd {
                    spec_name: "resident_kv_65k".into(),
                    total_events: i + 1,
                    accepted_events: i + 1,
                    rejected_events: 0,
                    capability_denials: 0,
                    effects_dispatched: 0,
                    durable_seq: i + 1,
                });
            }
            let elapsed_ms = t0.elapsed().as_millis() as u64;
            wall_ms_by_scale.insert(n_keys, elapsed_ms);

            // Assert O(1) bounded WAL bytes per delta commit (independent of full state size).
            let max_wal_b = *per_commit_wal_bytes.iter().max().unwrap();
            assert!(
                max_wal_b <= 280,
                "expected bounded O(1) WAL bytes per delta commit (<= 280 B), got {:?}",
                per_commit_wal_bytes
            );
            wal_bytes_by_scale.insert(n_keys, per_commit_wal_bytes.clone());

            // Verify guest-vs-store parity on updated keys + zero canary leakage in delta.wal!
            for i in 0..UPDATES {
                let key = 100 + i * 7;
                let (present, gval, _) = guest.get_key(key).unwrap();
                assert!(present);
                assert_eq!(Some(gval), store.get(key));
            }
            assert_no_canary(
                "delta.wal",
                &fs::read(&wal_path).unwrap(),
                0x5EC7_E700_CAFE_BABE,
            );

            // Reopen store and drain all 32 durable outbox entries via dispatch_resident_outbox,
            // asserting EXACT effect_id parity with committed_ids!
            drop(store);
            let mut reopened = ResidentDeltaStore::open_existing(
                &snap_path,
                &cas_root,
                binding,
                MAX_RESIDENT_KV_KEYS,
                BTreeSet::new(),
            )
            .unwrap();
            assert_eq!(reopened.active_seq(), UPDATES);
            assert_eq!(reopened.pending_outbox().len(), UPDATES as usize);
            let dispatched = disp.dispatch_resident_outbox(&mut reopened).unwrap();
            assert_eq!(dispatched.len(), UPDATES as usize);
            for (rec, cid) in dispatched.iter().zip(committed_ids.iter()) {
                assert_eq!(&rec.0, cid);
                assert_eq!(rec.1, ReceiverOutcome::Applied);
                assert!(rec.2);
            }
            assert!(reopened.pending_outbox().is_empty());
            drop(guest);
        }

        // ZERO FULL-STATE COPY ASSERTION:
        // Per-commit WAL bytes at 4096 keys (>65 KiB snapshot) MUST be bit-for-bit IDENTICAL
        // to 1024 keys (< 1% of full snapshot bytes)!
        let wb_1k = &wal_bytes_by_scale[&1024];
        let wb_4k = &wal_bytes_by_scale[&4096];
        let max_wb_4k = *wb_4k.iter().max().unwrap();
        let snap_1k = full_snap_bytes_by_scale[&1024];
        let snap_4k = full_snap_bytes_by_scale[&4096];
        assert_eq!(
            wb_1k, wb_4k,
            "WAL bytes per commit MUST be O(1) independent of state size (1k={wb_1k:?}, 4k={wb_4k:?})"
        );
        assert!(
            max_wb_4k * 100 < snap_4k,
            "expected delta WAL record ({max_wb_4k} B) < 1% of 4096-key full snapshot ({snap_4k} B)"
        );

        // ZERO MANDATORY SIDECAR WAIT ASSERTION:
        // All 32 commits completed well under the 2,000ms stalled sidecar window!
        assert!(
            wall_ms_by_scale[&4096] < 1000,
            "32 commits on {} took {}ms (stalled sidecar must not block commits!)",
            target.as_str(),
            wall_ms_by_scale[&4096]
        );
        assert!(
            sidecars.dropped_total() > 0,
            "saturated nonblocking sidecar must drop frames without blocking commits"
        );

        println!(
            "AU_I2_METRICS target={} delta_bytes={} wal_bytes_1024_max={} wal_bytes_4096_max={} wal_bytes_identical={} full_snap_1024={} full_snap_4096={} wall_ms_1024={} wall_ms_4096={} sidecar_dropped={} deploy_id={}",
            target.as_str(),
            CANONICAL_MAP_DELTA_BYTES,
            wb_1k.iter().max().unwrap(),
            max_wb_4k,
            wb_1k == wb_4k,
            snap_1k,
            snap_4k,
            wall_ms_by_scale[&1024],
            wall_ms_by_scale[&4096],
            sidecars.dropped_total(),
            did.to_hex()
        );
    }

    stop_peer.store(true, Ordering::SeqCst);
    let _ = peer.join();
    let _ = fs::remove_dir_all(&root);
}

// ===========================================================================
// 8. Adversarial Audit Regression Probes (PROBE1..PROBE4 + Polish Items)
// ===========================================================================

fn make_resident_fixture(
    dir: &std::path::Path,
    bid: BehaviorId,
    epoch: u64,
) -> (PathBuf, PathBuf, PathBuf, ResumeBinding, ResidentDeltaStore) {
    let cas_root = dir.join("cas");
    fs::create_dir_all(&cas_root).unwrap();
    let binding = ResumeBinding {
        behavior_id: bid,
        target_id: TargetId(sha256(b"rv64im")),
        receipt_id: sha256(b"au-i2:probe:receipt"),
        repr_id: "direct_kv_65k".into(),
        core_kernel_id: CoreKernelId(sha256(b"au-i2:kernel")),
        schema_version: RESIDENT_DEFAULT_SCHEMA_VERSION,
        epoch,
    };
    let snap_path = dir.join("resident.snap");
    let wal_path = delta_wal_path(&snap_path);
    let ow_path = outbox_wal_path(&snap_path);
    let snap = ResidentSnapshot::build(binding.clone(), 0, Vec::new(), BTreeMap::new()).unwrap();
    atomic_write_private(&snap_path, &snap.encode_bytes().unwrap()).unwrap();
    atomic_write_private(&wal_path, &[]).unwrap();
    let store = ResidentDeltaStore::open_existing(
        &snap_path,
        &cas_root,
        binding.clone(),
        MAX_RESIDENT_KV_KEYS,
        BTreeSet::new(),
    )
    .unwrap();
    (snap_path, wal_path, ow_path, binding, store)
}

#[test]
fn probe1_secret_leak_rejected_pre_commit_and_subword_payload_preserved() {
    let dir = temp_dir("probe1_secret_leak");
    let bid = BehaviorId::new(sha256(b"au-i2:probe1_secret_leak"));
    let (_snap, wal_path, ow_path, _binding, mut store) = make_resident_fixture(&dir, bid, 1);
    let rx_file = dir.join("rx.log");

    let mut reg = ProfileRegistry::default();
    reg_durable_port(
        &mut reg,
        "vault_secret",
        VisibilityClass::ScopedSecretIsolated,
    );
    reg_durable_port(&mut reg, "kv_audit", VisibilityClass::PublicOnly);
    let caps = make_caps(&["vault_secret", "kv_audit"]);

    let deliveries = Arc::new(Mutex::new(Vec::new()));
    let rx = DiskIdempotentReceiver::new(rx_file.clone(), &["vault_secret", "kv_audit"]);
    let apply_count = Arc::clone(&rx.apply_count);
    let mut disp = DurableProfileDispatcher {
        behavior_id: bid,
        owner_epoch: 1,
        registry: reg,
        dedup: DedupAssumption::UniqueEffectId,
        obs: default_obs(1),
        deliveries: Arc::clone(&deliveries),
        receiver: rx,
    };

    let secret_canary: u64 = 0x5EC7_E700_DEAD_BEEF;
    let wal_len_before = fs::metadata(&wal_path).unwrap().len();
    let ow_existed_before = ow_path.exists();

    // Mixed batch containing a valid public durable effect AND a ScopedSecretIsolated durable
    // effect with secret_present = true MUST fail closed atomically pre-commit!
    let effs = vec![
        ProposedEffect {
            effect_id: 1,
            port_name: "kv_audit".into(),
            record: EffectRecord {
                tag: 1,
                arg0: 42,
                arg1: 99,
                arg2: 0,
            },
            payload_bytes: 16,
            initialized: true,
            epoch_deadline: None,
            secret_present: false,
            expected_law: None,
        },
        ProposedEffect {
            effect_id: 2,
            port_name: "vault_secret".into(),
            record: EffectRecord {
                tag: 2,
                arg0: secret_canary,
                arg1: 7,
                arg2: 0,
            },
            payload_bytes: 16,
            initialized: true,
            epoch_deadline: None,
            secret_present: true,
            expected_law: None,
        },
    ];

    let out = disp
        .commit_resident_delta(&mut store, &caps, (10, 777, effs, true))
        .unwrap();
    match out {
        ResidentDeltaOutcome::Rejected(seq, reason, phases) => {
            assert_eq!(seq, 0);
            assert!(
                reason.contains("secret") && reason.contains("vault_secret"),
                "expected secret rejection reason, got: {reason}"
            );
            assert_eq!(phases, &[BoundaryPhase::Observe, BoundaryPhase::Transition]);
        }
        other => panic!("PROBE1_SECRET_LEAK: expected Rejected, got {other:?}"),
    }

    // Zero state mutation, zero bytes written to delta.wal/outbox.wal, zero receiver calls!
    assert_eq!(store.active_seq(), 0);
    assert_eq!(store.get(10), None);
    assert!(store.pending_outbox().is_empty());
    assert_eq!(fs::metadata(&wal_path).unwrap().len(), wal_len_before);
    assert_eq!(ow_path.exists(), ow_existed_before);
    assert_no_canary("delta.wal", &fs::read(&wal_path).unwrap(), secret_canary);
    if ow_path.exists() {
        assert_no_canary("outbox.wal", &fs::read(&ow_path).unwrap(), secret_canary);
    }
    assert_eq!(apply_count.load(Ordering::SeqCst), 0);
    assert!(deliveries.lock().unwrap().is_empty());
    assert!(!rx_file.exists());

    // Polish check: sub-word payload_bytes in 1..=7 (e.g. 4 bytes) preserves arg0 via div_ceil(8)!
    let subword = vec![ProposedEffect {
        effect_id: 3,
        port_name: "kv_audit".into(),
        record: EffectRecord {
            tag: 9,
            arg0: 0xABCD_1234,
            arg1: 0x9999,
            arg2: 0,
        },
        payload_bytes: 4,
        initialized: true,
        epoch_deadline: None,
        secret_present: false,
        expected_law: None,
    }];
    let ok = disp
        .commit_resident_delta(&mut store, &caps, (10, 777, subword, true))
        .unwrap();
    assert!(
        matches!(ok, ResidentDeltaOutcome::Committed(rep, ids, _, _) if rep.seq == 1 && ids.len() == 1)
    );
    assert_eq!(store.pending_outbox().len(), 1);
    assert_eq!(
        store.pending_outbox()[0].effects[0].args,
        vec![0xABCD_1234],
        "sub-word payload_bytes=4 must retain 1 word (arg0) via div_ceil(8)"
    );
    let delivered = disp.dispatch_resident_outbox(&mut store).unwrap();
    assert_eq!(delivered.len(), 1);
    assert_eq!(apply_count.load(Ordering::SeqCst), 1);

    drop(store);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn probe2_silent_required_drop_rejected_and_optional_best_effort_accounted() {
    let dir = temp_dir("probe2_silent_required_drop");
    let bid = BehaviorId::new(sha256(b"au-i2:probe2_silent_required"));
    let (_snap, wal_path, _ow_path, _binding, mut store) = make_resident_fixture(&dir, bid, 1);
    let rx_file = dir.join("rx.log");

    let mut reg = ProfileRegistry::default();
    reg_durable_port(&mut reg, "kv_audit", VisibilityClass::PublicOnly);
    reg_best_effort_port(&mut reg, "kv_metrics");

    // Register a Required Expiring port and a Required Supersedable port.
    let exp_law = ObservableProfileLaw::canonical(ProfileKind::Expiring);
    assert_eq!(exp_law.status, ObligationStatus::Required);
    reg.register(PortDescriptor {
        port_name: "deadline_cmd".into(),
        law: exp_law,
        deployment: DeploymentBinding {
            label: "exp-deadline".into(),
            endpoint: "loopback://deadline_cmd".into(),
            buffer_capacity: 8,
            physical_sla_ticks: 16,
        },
    })
    .unwrap();
    let sup_law = ObservableProfileLaw::canonical(ProfileKind::Supersedable);
    assert_eq!(sup_law.status, ObligationStatus::Required);
    reg.register(PortDescriptor {
        port_name: "live_frame".into(),
        law: sup_law,
        deployment: DeploymentBinding {
            label: "sup-frame".into(),
            endpoint: "shm://live_frame".into(),
            buffer_capacity: 2,
            physical_sla_ticks: 16,
        },
    })
    .unwrap();

    let caps = make_caps(&["kv_audit", "kv_metrics", "deadline_cmd", "live_frame"]);
    let disp = DurableProfileDispatcher {
        behavior_id: bid,
        owner_epoch: 1,
        registry: reg,
        dedup: DedupAssumption::UniqueEffectId,
        obs: default_obs(1), // clock_epoch=1, clock_tick=10
        deliveries: Arc::new(Mutex::new(Vec::new())),
        // Even if the receiver claims to have the non-durable port names, durable dispatcher
        // MUST reject Required non-durable effects pre-commit!
        receiver: DiskIdempotentReceiver::new(rx_file, &["kv_audit", "deadline_cmd", "live_frame"]),
    };

    let wal_len_before = fs::metadata(&wal_path).unwrap().len();

    // 1. Mixed transition with Required Expiring port (valid deadline) MUST reject atomically!
    let effs_exp = vec![
        ProposedEffect {
            effect_id: 10,
            port_name: "kv_audit".into(),
            record: EffectRecord {
                tag: 1,
                arg0: 1,
                arg1: 100,
                arg2: 0,
            },
            payload_bytes: 16,
            initialized: true,
            epoch_deadline: None,
            secret_present: false,
            expected_law: None,
        },
        ProposedEffect {
            effect_id: 11,
            port_name: "deadline_cmd".into(),
            record: EffectRecord {
                tag: 2,
                arg0: 7,
                arg1: 0,
                arg2: 0,
            },
            payload_bytes: 8,
            initialized: true,
            epoch_deadline: Some((1, 20)),
            secret_present: false,
            expected_law: Some(exp_law),
        },
    ];
    let rej_exp = disp
        .commit_resident_delta(&mut store, &caps, (1, 100, effs_exp, true))
        .unwrap();
    match rej_exp {
        ResidentDeltaOutcome::Rejected(seq, reason, phases) => {
            assert_eq!(seq, 0);
            assert!(
                reason.contains("deadline_cmd"),
                "expected deadline_cmd rejection reason, got: {reason}"
            );
            assert_eq!(phases, &[BoundaryPhase::Observe, BoundaryPhase::Transition]);
        }
        other => panic!("PROBE2: expected Rejected for Required Expiring, got {other:?}"),
    }
    assert_eq!(store.active_seq(), 0);
    assert_eq!(store.get(1), None);
    assert!(store.pending_outbox().is_empty());
    assert_eq!(fs::metadata(&wal_path).unwrap().len(), wal_len_before);

    // 2. Mixed transition with Required Supersedable port MUST reject atomically!
    let effs_sup = vec![ProposedEffect {
        effect_id: 12,
        port_name: "live_frame".into(),
        record: EffectRecord {
            tag: 3,
            arg0: 5,
            arg1: 0,
            arg2: 0,
        },
        payload_bytes: 8,
        initialized: true,
        epoch_deadline: None,
        secret_present: false,
        expected_law: Some(sup_law),
    }];
    let rej_sup = disp
        .commit_resident_delta(&mut store, &caps, (1, 100, effs_sup, true))
        .unwrap();
    assert!(matches!(
        rej_sup,
        ResidentDeltaOutcome::Rejected(0, ref r, &[BoundaryPhase::Observe, BoundaryPhase::Transition])
            if r.contains("live_frame")
    ));
    assert_eq!(store.active_seq(), 0);
    assert_eq!(fs::metadata(&wal_path).unwrap().len(), wal_len_before);

    // 3. Mixed transition with Durable + Optional BestEffort commits durable work AND explicitly
    //    accounts for the dropped Optional BestEffort effect even when tx.optional_sink_ready=true!
    for (idx, opt_flag) in [(1u64, true), (2u64, false)] {
        let effs_opt = vec![
            ProposedEffect {
                effect_id: idx * 10,
                port_name: "kv_audit".into(),
                record: EffectRecord {
                    tag: 1,
                    arg0: idx,
                    arg1: idx * 50,
                    arg2: 0,
                },
                payload_bytes: 16,
                initialized: true,
                epoch_deadline: None,
                secret_present: false,
                expected_law: None,
            },
            ProposedEffect {
                effect_id: idx * 10 + 1,
                port_name: "kv_metrics".into(),
                record: EffectRecord {
                    tag: 4,
                    arg0: idx,
                    arg1: 0,
                    arg2: 0,
                },
                payload_bytes: 8,
                initialized: true,
                epoch_deadline: None,
                secret_present: false,
                expected_law: None,
            },
        ];
        let res = disp
            .commit_resident_delta(&mut store, &caps, (idx, idx * 50, effs_opt, opt_flag))
            .unwrap();
        match res {
            ResidentDeltaOutcome::Committed(rep, ids, drops, _) => {
                assert_eq!(rep.seq, idx);
                assert_eq!(ids.len(), 1);
                assert_eq!(
                    drops.len(),
                    1,
                    "Optional BestEffort must be explicitly accounted in dropped_optional (opt={opt_flag})"
                );
                assert_eq!(drops[0].0, idx * 10 + 1);
                assert_eq!(drops[0].1, "kv_metrics");
            }
            other => panic!("expected Committed with accounted optional drop, got {other:?}"),
        }
    }
    assert_eq!(store.pending_outbox().len(), 2);
    assert!(
        store
            .pending_outbox()
            .iter()
            .all(|e| e.effects.len() == 1 && e.effects[0].port == "kv_audit")
    );

    drop(store);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn probe3_tight_bound_durable_port_and_exact_denied_effect_attribution() {
    let dir = temp_dir("probe3_tight_bound");
    let cas = CasStore::new(dir.join("cas"));
    let bid = BehaviorId::new(sha256(b"au-i2:probe3_tight_bound"));
    let did = DeployId::new(sha256(b"au-i2:probe3_tight_bound:deploy"));
    let kid = CoreKernelId::new(sha256(b"au-i2:kernel"));
    let words = read_rv64_words_from_bin("cas_seed/corpus_core/bins/funded_ledger.bin");
    admit_rv64_fixture(&cas, bid, did, kid, &words, 1);

    let sf = dir.join("ledger.state.json");
    let rx_file = dir.join("receiver.log");

    // Register a tighter 256-byte durable port ("transferred") with fixed_initialized = false!
    let mut reg256 = ProfileRegistry::default();
    let mut law256 = ObservableProfileLaw::canonical(ProfileKind::Durable);
    law256.visibility = VisibilityClass::PublicOnly;
    law256.max_payload_bytes = 256;
    law256.fixed_initialized = false;
    reg256
        .register(PortDescriptor {
            port_name: "transferred".into(),
            law: law256,
            deployment: DeploymentBinding {
                label: "durable-256".into(),
                endpoint: "file://receiver/transferred".into(),
                buffer_capacity: 16,
                physical_sla_ticks: 100,
            },
        })
        .unwrap();

    let caps = make_caps(&["transferred"]);
    let obs = default_obs(9);
    let deliveries = Arc::new(Mutex::new(Vec::new()));
    let rx = DiskIdempotentReceiver::new(rx_file.clone(), &["transferred"]);
    let apply_count = Arc::clone(&rx.apply_count);

    let mut rt = ServeCoreRuntime::load(
        funded_ledger_meta(bid, did),
        caps.clone(),
        &cas,
        kid,
        ServeCoreConfig {
            state_file: Some(sf.clone()),
            ..ServeCoreConfig::default()
        },
    )
    .unwrap();
    rt.set_effect_dispatcher(Box::new(DurableProfileDispatcher {
        behavior_id: bid,
        owner_epoch: 9,
        registry: reg256,
        dedup: DedupAssumption::UniqueEffectId,
        obs: Arc::clone(&obs),
        deliveries: Arc::clone(&deliveries),
        receiver: rx,
    }));

    // Live funded_ledger.bin transfer(0, 1, 250) (3 args = 24B <= 256B) MUST succeed cleanly!
    let ok = rt.process_command(0, [0, 1, 250]).unwrap();
    match ok {
        EventOutcome::Accepted {
            reply,
            durable_seq,
            effects,
            ..
        } => {
            assert_eq!(reply, 250);
            assert_eq!(durable_seq, 1);
            assert_eq!(effects.len(), 1);
            assert_eq!(effects[0].port, "transferred");
        }
        other => panic!("PROBE3: expected Accepted on 256B durable port, got {other:?}"),
    }
    assert_eq!(rt.state(), &[750, 1250, 1000, 1000]);
    assert_eq!(apply_count.load(Ordering::SeqCst), 1);

    // Now tighten max_payload_bytes to 16B: 3-arg transfer (24B > 16B) MUST fail closed pre-commit!
    let mut reg16 = ProfileRegistry::default();
    let mut law16 = ObservableProfileLaw::canonical(ProfileKind::Durable);
    law16.visibility = VisibilityClass::PublicOnly;
    law16.max_payload_bytes = 16;
    reg16
        .register(PortDescriptor {
            port_name: "transferred".into(),
            law: law16,
            deployment: DeploymentBinding {
                label: "durable-16".into(),
                endpoint: "file://receiver/transferred".into(),
                buffer_capacity: 16,
                physical_sla_ticks: 100,
            },
        })
        .unwrap();
    rt.set_effect_dispatcher(Box::new(DurableProfileDispatcher {
        behavior_id: bid,
        owner_epoch: 9,
        registry: reg16,
        dedup: DedupAssumption::UniqueEffectId,
        obs: Arc::clone(&obs),
        deliveries: Arc::clone(&deliveries),
        receiver: DiskIdempotentReceiver::new(rx_file.clone(), &["transferred"]),
    }));
    let too_big = rt.process_command(0, [0, 1, 100]).unwrap();
    match too_big {
        EventOutcome::CapabilityDenied {
            denied_effect,
            reason,
            durable_seq,
        } => {
            assert_eq!(denied_effect, "transferred");
            assert_eq!(durable_seq, 1);
            assert!(
                reason.contains("payload exceeds bound"),
                "expected payload exceeds bound, got: {reason}"
            );
        }
        other => panic!("PROBE3: expected CapabilityDenied for 24B > 16B, got {other:?}"),
    }
    assert_eq!(rt.state(), &[750, 1250, 1000, 1000]);

    // Polish check: preflight_all attributes denied_effect to the ACTUAL offending port (2nd eff)!
    let mut multi_reg = ProfileRegistry::default();
    let mut l_ok = ObservableProfileLaw::canonical(ProfileKind::Durable);
    l_ok.visibility = VisibilityClass::PublicOnly;
    l_ok.max_payload_bytes = 256;
    let mut l_tiny = l_ok;
    l_tiny.max_payload_bytes = 16;
    for (name, law) in [
        ("port_ok", l_ok),
        ("port_tiny", l_tiny),
        ("port_no_rx", l_ok),
    ] {
        multi_reg
            .register(PortDescriptor {
                port_name: name.into(),
                law,
                deployment: DeploymentBinding {
                    label: name.into(),
                    endpoint: format!("file://{name}"),
                    buffer_capacity: 8,
                    physical_sla_ticks: 10,
                },
            })
            .unwrap();
    }
    reg_best_effort_port(&mut multi_reg, "port_lossy");
    let mut exp_1b = ObservableProfileLaw::canonical(ProfileKind::Expiring);
    exp_1b.max_payload_bytes = 1;
    multi_reg
        .register(PortDescriptor {
            port_name: "port_exp".into(),
            law: exp_1b,
            deployment: DeploymentBinding {
                label: "port_exp".into(),
                endpoint: "loopback://port_exp".into(),
                buffer_capacity: 8,
                physical_sla_ticks: 10,
            },
        })
        .unwrap();

    let multi_caps = make_caps(&[
        "port_ok",
        "port_tiny",
        "port_no_rx",
        "port_lossy",
        "port_exp",
    ]);
    let multi_disp = DurableProfileDispatcher {
        behavior_id: bid,
        owner_epoch: 9,
        registry: multi_reg,
        dedup: DedupAssumption::UniqueEffectId,
        obs,
        deliveries,
        receiver: DiskIdempotentReceiver::new(
            rx_file,
            &["port_ok", "port_tiny", "port_lossy", "port_exp"],
        ),
    };
    let ok_eff = DispatchedEffect {
        seq: 2,
        index: 0,
        tag: 0,
        port: "port_ok".into(),
        args: vec![1, 2],
        secret_arg_mask: 0,
    };
    for (bad_port, bad_args, expected_substr) in [
        ("port_tiny", vec![1, 2, 3], "payload exceeds bound"),
        ("port_lossy", vec![1], "LossySubstituteForRequired"),
        ("port_exp", vec![1], "ProfileLawMismatch"),
        ("port_no_rx", vec![1], "missing durable"),
    ] {
        let bad_eff = DispatchedEffect {
            seq: 2,
            index: 1,
            tag: 1,
            port: bad_port.into(),
            args: bad_args,
            secret_arg_mask: 0,
        };
        let err = multi_disp
            .preflight_all(&[ok_eff.clone(), bad_eff], &multi_caps)
            .expect_err("second effect must fail preflight_all");
        assert_eq!(
            err.0, bad_port,
            "denied_effect must attribute to actual offending port '{bad_port}', got {:?}",
            err
        );
        assert!(
            err.1.contains(expected_substr),
            "expected '{expected_substr}' in reason, got: {}",
            err.1
        );
    }

    drop(rt);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn probe4_bypasses_behavior_authority_epoch_uncommitted_seq_and_unregistered_port() {
    let dir = temp_dir("probe4_bypasses");
    let bid_a = BehaviorId::new(sha256(b"au-i2:probe4_behavior_a"));
    let bid_b = BehaviorId::new(sha256(b"au-i2:probe4_behavior_b"));
    let (_snap_a, wal_a, _ow_a, _bind_a, mut store_a) = make_resident_fixture(&dir, bid_a, 5);
    let dir_b = dir.join("store_b");
    fs::create_dir_all(&dir_b).unwrap();
    let (_snap_b, wal_b, _ow_b, _bind_b, mut store_b) = make_resident_fixture(&dir_b, bid_b, 5);

    let rx_file = dir.join("rx.log");
    let mut reg = ProfileRegistry::default();
    reg_durable_port(&mut reg, "kv_audit", VisibilityClass::PublicOnly);
    let caps = make_caps(&["kv_audit"]);
    let obs = default_obs(5);
    let deliveries = Arc::new(Mutex::new(Vec::new()));
    let rx = DiskIdempotentReceiver::new(rx_file.clone(), &["kv_audit"]);
    let apply_count = Arc::clone(&rx.apply_count);

    let mut disp = DurableProfileDispatcher {
        behavior_id: bid_a,
        owner_epoch: 5,
        registry: reg,
        dedup: DedupAssumption::UniqueEffectId,
        obs: Arc::clone(&obs),
        deliveries: Arc::clone(&deliveries),
        receiver: rx,
    };

    let mk_prop = |id: u64| ProposedEffect {
        effect_id: id,
        port_name: "kv_audit".into(),
        record: EffectRecord {
            tag: 1,
            arg0: id,
            arg1: 100,
            arg2: 0,
        },
        payload_bytes: 16,
        initialized: true,
        epoch_deadline: None,
        secret_present: false,
        expected_law: None,
    };
    let mk_disp_eff = |seq: u64, port: &str| DispatchedEffect {
        seq,
        index: 0,
        tag: 1,
        port: port.into(),
        args: vec![1, 2],
        secret_arg_mask: 0,
    };

    // 1. Wrong behavior_id: commit_resident_delta rejects pre-commit, dispatch_resident_outbox Err!
    let wal_b_before = fs::metadata(&wal_b).unwrap().len();
    let wrong_bid_commit = disp
        .commit_resident_delta(&mut store_b, &caps, (1, 10, vec![mk_prop(1)], false))
        .unwrap();
    assert!(matches!(
        wrong_bid_commit,
        ResidentDeltaOutcome::Rejected(0, _, &[BoundaryPhase::Observe])
    ));
    assert_eq!(store_b.active_seq(), 0);
    assert_eq!(fs::metadata(&wal_b).unwrap().len(), wal_b_before);

    // Commit a valid entry into store_b using a matching dispatcher for bid_b, then attempt to
    // dispatch store_b's outbox via bid_a's dispatcher -> MUST fail with Err and 0 deliveries!
    let mut disp_b_reg = ProfileRegistry::default();
    reg_durable_port(&mut disp_b_reg, "kv_audit", VisibilityClass::PublicOnly);
    let disp_b = DurableProfileDispatcher {
        behavior_id: bid_b,
        owner_epoch: 5,
        registry: disp_b_reg,
        dedup: DedupAssumption::UniqueEffectId,
        obs: default_obs(5),
        deliveries: Arc::new(Mutex::new(Vec::new())),
        receiver: DiskIdempotentReceiver::new(dir_b.join("rx_b.log"), &["kv_audit"]),
    };
    assert!(matches!(
        disp_b
            .commit_resident_delta(&mut store_b, &caps, (1, 10, vec![mk_prop(1)], false))
            .unwrap(),
        ResidentDeltaOutcome::Committed(..)
    ));
    assert_eq!(store_b.pending_outbox().len(), 1);
    assert!(disp.dispatch_resident_outbox(&mut store_b).is_err());
    assert_eq!(store_b.pending_outbox().len(), 1);
    assert_eq!(apply_count.load(Ordering::SeqCst), 0);

    // Commit one valid entry into store_a (active_seq = 1, 1 pending outbox entry).
    assert!(matches!(
        disp.commit_resident_delta(&mut store_a, &caps, (1, 111, vec![mk_prop(2)], false))
            .unwrap(),
        ResidentDeltaOutcome::Committed(rep, _, _, _) if rep.seq == 1
    ));
    let wal_a_after_seq1 = fs::metadata(&wal_a).unwrap().len();

    // 2. authority_valid = false: commit_resident_delta, dispatch_resident_outbox, dispatch_single
    //    MUST ALL fail closed without mutating WAL, acking outbox, or calling receiver!
    obs.lock().unwrap().authority_valid = false;
    assert!(matches!(
        disp.commit_resident_delta(&mut store_a, &caps, (2, 222, vec![mk_prop(3)], false))
            .unwrap(),
        ResidentDeltaOutcome::Rejected(1, _, &[BoundaryPhase::Observe])
    ));
    assert_eq!(fs::metadata(&wal_a).unwrap().len(), wal_a_after_seq1);
    assert!(disp.dispatch_resident_outbox(&mut store_a).is_err());
    assert_eq!(store_a.pending_outbox().len(), 1);
    assert!(disp.dispatch_single(&mk_disp_eff(1, "kv_audit")).is_err());
    assert_eq!(apply_count.load(Ordering::SeqCst), 0);
    obs.lock().unwrap().authority_valid = true;

    // 3. Wrong owner_epoch (obs.owner_epoch != disp.owner_epoch): ALL THREE fail closed!
    obs.lock().unwrap().owner_epoch = 99;
    assert!(matches!(
        disp.commit_resident_delta(&mut store_a, &caps, (2, 222, vec![mk_prop(4)], false))
            .unwrap(),
        ResidentDeltaOutcome::Rejected(1, _, &[BoundaryPhase::Observe])
    ));
    assert!(disp.dispatch_resident_outbox(&mut store_a).is_err());
    assert_eq!(store_a.pending_outbox().len(), 1);
    assert!(disp.dispatch_single(&mk_disp_eff(1, "kv_audit")).is_err());
    assert_eq!(apply_count.load(Ordering::SeqCst), 0);
    obs.lock().unwrap().owner_epoch = 5;

    // Also test store binding epoch != dispatcher owner_epoch (epoch 6 vs dispatcher epoch 5).
    let dir_ep = dir.join("store_epoch6");
    fs::create_dir_all(&dir_ep).unwrap();
    let (_snap_e, _wal_e, _ow_e, _bind_e, mut store_ep6) = make_resident_fixture(&dir_ep, bid_a, 6);
    assert!(matches!(
        disp.commit_resident_delta(&mut store_ep6, &caps, (1, 10, vec![mk_prop(5)], false))
            .unwrap(),
        ResidentDeltaOutcome::Rejected(0, _, &[BoundaryPhase::Observe])
    ));
    assert!(disp.dispatch_resident_outbox(&mut store_ep6).is_err());

    // 4. Unregistered port in dispatch_single AND in outbox entry for dispatch_resident_outbox!
    assert!(disp.dispatch_single(&mk_disp_eff(1, "ghost_port")).is_err());
    assert_eq!(apply_count.load(Ordering::SeqCst), 0);

    // Drain legitimate seq=1 cleanly first, then commit a raw delta with an unregistered port
    // directly into store_a to verify dispatch_resident_outbox refuses it without acking!
    let drained_1 = disp.dispatch_resident_outbox(&mut store_a).unwrap();
    assert_eq!(drained_1.len(), 1);
    assert!(store_a.pending_outbox().is_empty());
    assert_eq!(apply_count.load(Ordering::SeqCst), 1);

    let raw_delta =
        encode_canonical_map_delta(RESIDENT_DEFAULT_SCHEMA_VERSION, 5, 2, 2, 222).to_vec();
    store_a
        .append_delta(
            2,
            Some(222),
            None,
            raw_delta,
            vec![mk_disp_eff(2, "ghost_port")],
        )
        .unwrap();
    assert_eq!(store_a.active_seq(), 2);
    assert_eq!(store_a.pending_outbox().len(), 1);
    assert!(
        disp.dispatch_resident_outbox(&mut store_a).is_err(),
        "dispatch_resident_outbox must fail closed on unregistered port without acking"
    );
    assert_eq!(store_a.pending_outbox().len(), 1);
    assert_eq!(apply_count.load(Ordering::SeqCst), 1);
    store_a.ack_outbox_seq(2).unwrap();

    // 5. Uncommitted entry (entry.seq > store.active_seq()) MUST NEVER be dispatched or acked!
    let staged_seq = store_a
        .stage_uncommitted_outbox_for_test(vec![mk_disp_eff(3, "kv_audit")])
        .unwrap();
    assert_eq!(staged_seq, 3);
    assert_eq!(store_a.active_seq(), 2);
    assert_eq!(store_a.pending_outbox().len(), 1);
    assert!(
        disp.dispatch_resident_outbox(&mut store_a).is_err(),
        "dispatch_resident_outbox must refuse uncommitted entry.seq > active_seq"
    );
    assert_eq!(
        store_a.pending_outbox().len(),
        1,
        "uncommitted outbox entry must NOT be acked"
    );
    assert_eq!(
        apply_count.load(Ordering::SeqCst),
        1,
        "uncommitted outbox entry must NEVER be delivered to receiver"
    );

    drop(store_a);
    drop(store_b);
    drop(store_ep6);
    let _ = fs::remove_dir_all(&dir);
}
