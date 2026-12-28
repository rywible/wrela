//! Dedicated verification tests for fail-closed verified-binary Cluster DST
//! (`--require-verified-binary`, deterministic `trace_digest` with `binary_executions > 0`,
//! faulty RV64 binary detection, and non-vacuous v4 reference specs).

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::elf::encode_program_bytes;
use wrela_dst::{
    ClusterDstConfig, ClusterNodeBackend, ConsistencyModel, cmd_dst, extract_spec_cluster_topology,
    run_cluster_dst,
};
use wrela_spec::check_bytes;

const DEFAULTS: &[u8] = include_bytes!("../../../wrela/defaults.wrela");
const RET: u32 = 0x0000_8067;

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_cluster_verified_{tag}_{}_{}",
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn enc_addi(rd: u32, rs1: u32, imm: i32) -> u32 {
    (((imm as u32) & 0x0fff) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x13
}

fn enc_slli(rd: u32, rs1: u32, shamt: u32) -> u32 {
    ((shamt & 0x3f) << 20) | ((rs1 & 0x1f) << 15) | (0x1 << 12) | ((rd & 0x1f) << 7) | 0x13
}

fn enc_ld(rd: u32, rs1: u32, imm: i32) -> u32 {
    (((imm as u32) & 0x0fff) << 20) | ((rs1 & 0x1f) << 15) | (0x3 << 12) | ((rd & 0x1f) << 7) | 0x03
}

fn enc_sd(rs1: u32, rs2: u32, imm: i32) -> u32 {
    let u = (imm as u32) & 0x0fff;
    let hi = (u >> 5) & 0x7f;
    let lo = u & 0x1f;
    (hi << 25) | ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | (0x3 << 12) | (lo << 7) | 0x23
}

fn enc_add(rd: u32, rs1: u32, rs2: u32) -> u32 {
    ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x33
}

fn enc_sub(rd: u32, rs1: u32, rs2: u32) -> u32 {
    (0x20 << 25) | ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x33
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

struct MiniAsm {
    words: Vec<u32>,
    labels: BTreeMap<String, usize>,
    fixups: Vec<(usize, u32, u32, u32, String)>,
}

impl MiniAsm {
    fn new() -> Self {
        Self {
            words: Vec::new(),
            labels: BTreeMap::new(),
            fixups: Vec::new(),
        }
    }

    fn label(&mut self, name: &str) {
        self.labels.insert(name.to_string(), self.words.len());
    }

    fn emit(&mut self, w: u32) {
        self.words.push(w);
    }

    fn branch(&mut self, funct3: u32, rs1: u32, rs2: u32, target: &str) {
        let idx = self.words.len();
        self.words.push(0);
        self.fixups
            .push((idx, funct3, rs1, rs2, target.to_string()));
    }

    fn assemble(mut self) -> Vec<u32> {
        for (idx, funct3, rs1, rs2, target) in self.fixups {
            let dst = *self.labels.get(&target).expect("missing branch label");
            let off = ((dst as i32) - (idx as i32)) * 4;
            self.words[idx] = enc_b(funct3, rs1, rs2, off);
        }
        self.words
    }
}

/// Assembles a real 4-account RV64IM transfer machine binary matching the Wrela machine ABI:
/// - `x10 = IN_BASE` (4 U64 balances), `x12 = cmd`, `x13 = src`, `x14 = dst`, `x15 = amt`,
///   `x16 = OUT_BASE`, `x17 = EFFECT_BASE`.
/// - When `inflate_dst_by > 0`, deliberately adds `inflate_dst_by` extra units to `bal[dst]`,
///   violating value conservation.
/// - When `mutate_on_reject` is true, corrupts `out[0]` on a rejected transfer.
fn build_ledger_rv64_words(inflate_dst_by: i32, mutate_on_reject: bool) -> Vec<u32> {
    let mut a = MiniAsm::new();
    // Copy pre-state into OUT_BASE.
    for i in 0..4 {
        a.emit(enc_ld(5, 10, i * 8));
        a.emit(enc_sd(16, 5, i * 8));
    }
    // Only cmd == 0 (transfer) is accepted.
    a.branch(0x1, 12, 0, "reject"); // bne cmd, 0
    // Require src < 4, dst < 4, src != dst, amt > 0.
    a.emit(enc_addi(28, 0, 4));
    a.branch(0x7, 13, 28, "reject"); // bgeu src, 4
    a.branch(0x7, 14, 28, "reject"); // bgeu dst, 4
    a.branch(0x0, 13, 14, "reject"); // beq src, dst
    a.branch(0x0, 15, 0, "reject"); // beq amt, 0
    // Load bal[src] and require bal[src] >= amt.
    a.emit(enc_slli(5, 13, 3));
    a.emit(enc_add(6, 16, 5));
    a.emit(enc_ld(7, 6, 0));
    a.branch(0x6, 7, 15, "reject"); // bltu bal[src], amt
    // Debit src and credit dst (+ optional conservation fault).
    a.emit(enc_sub(7, 7, 15));
    a.emit(enc_sd(6, 7, 0));
    a.emit(enc_slli(29, 14, 3));
    a.emit(enc_add(30, 16, 29));
    a.emit(enc_ld(31, 30, 0));
    a.emit(enc_add(31, 31, 15));
    if inflate_dst_by != 0 {
        a.emit(enc_addi(31, 31, inflate_dst_by));
    }
    a.emit(enc_sd(30, 31, 0));
    // Emit 1 declared effect (tag=0, dst, new_dst_bal, amt).
    a.emit(enc_sd(17, 0, 0));
    a.emit(enc_sd(17, 14, 8));
    a.emit(enc_sd(17, 31, 16));
    a.emit(enc_sd(17, 15, 24));
    a.emit(enc_addi(10, 0, 0)); // status = ok
    a.emit(enc_addi(11, 31, 0)); // reply = new dst balance
    a.emit(enc_addi(12, 0, 1)); // effects = 1
    a.emit(RET);

    a.label("reject");
    if mutate_on_reject {
        a.emit(enc_ld(5, 16, 0));
        a.emit(enc_addi(5, 5, 1));
        a.emit(enc_sd(16, 5, 0));
    }
    a.emit(enc_addi(10, 0, 1)); // status = reject
    a.emit(enc_addi(11, 0, 0));
    a.emit(enc_addi(12, 0, 0));
    a.emit(RET);
    a.assemble()
}

const CONSERVING_LEDGER_SPEC: &str = r#"
machine verified_cluster_ledger {
  state durable bal : Array<U64>[4] = [100, 100, 100, 100]
  effect audit(dst : U64, bal_dst : U64, amt : U64)
  invariant sum(i in 0..4: bal[i]) == 400

  on transfer(src : U64, dst : U64, amt : U64) -> Result<U64, Reject> {
    require src < 4
    require dst < 4
    require src != dst
    require amt > 0
    require amt <= bal[src]
    next bal[src] = bal[src] - amt
    next bal[dst] = bal[dst] + amt
    emit audit(dst, bal[dst], amt)
    reply ok(bal[dst])
  }
}

deploy verified_cluster_ledger {
  budget steps <= 256
  budget effects <= 4
}
"#;

#[test]
fn require_verified_binary_fails_closed_without_cas_spec() {
    let dir = fresh_temp_dir("fail_closed");
    let root = repo_root();

    // 1. CLI: `--require-verified-binary` without `--spec` MUST refuse BftPaymentLedger fallback.
    let no_spec_args: Vec<String> = vec![
        "--cluster",
        "--require-verified-binary",
        "--nodes",
        "4",
        "--faulty",
        "1",
        "--ticks",
        "100",
        "--json",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    let err_no_spec = cmd_dst(&no_spec_args)
        .expect_err("--require-verified-binary without --spec must fail closed");
    assert!(
        err_no_spec.contains("--require-verified-binary")
            && err_no_spec.contains("BftPaymentLedger"),
        "expected fail-closed BftPaymentLedger refusal, got: {err_no_spec}"
    );

    // 2. CLI: `--require-verified-binary` with raw `--bin` (even with `--allow-unverified-bin`) MUST fail closed.
    let raw_bin = dir.join("raw.bin");
    fs::write(
        &raw_bin,
        encode_program_bytes(&build_ledger_rv64_words(0, false)),
    )
    .unwrap();
    let raw_bin_args: Vec<String> = vec![
        "--cluster",
        "--require-verified-binary",
        "--bin",
        raw_bin.to_str().unwrap(),
        "--allow-unverified-bin",
        "--ticks",
        "100",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    let err_raw = cmd_dst(&raw_bin_args)
        .expect_err("--require-verified-binary with raw --bin must fail closed");
    assert!(
        err_raw.contains("--require-verified-binary") && err_raw.contains("--bin"),
        "expected fail-closed raw --bin refusal, got: {err_raw}"
    );

    // 3. CLI: `--require-verified-binary=true` must be rejected as a boolean flag.
    let eq_args: Vec<String> = vec![
        "--cluster",
        "--require-verified-binary=true",
        "--spec",
        "specs/machines/echo_ledger.wrela",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    let err_eq = cmd_dst(&eq_args)
        .expect_err("--require-verified-binary=true must be rejected as bool flag");
    assert!(
        err_eq.contains("does not take a value"),
        "unexpected error: {err_eq}"
    );

    // 4. CLI: `--require-verified-binary --spec ... --cas <empty>` MUST fail closed on missing .cas/ receipt.
    let empty_cas = dir.join("empty_cas");
    let spec_path = root.join("specs/machines/echo_ledger.wrela");
    let empty_cas_args: Vec<String> = vec![
        "--cluster",
        "--require-verified-binary",
        "--spec",
        spec_path.to_str().unwrap(),
        "--cas",
        empty_cas.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--ticks",
        "100",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    let err_empty = cmd_dst(&empty_cas_args)
        .expect_err("--require-verified-binary against empty .cas/ must fail closed");
    assert!(
        err_empty.contains("failed to load verified binary"),
        "expected missing .cas/ receipt error, got: {err_empty}"
    );

    // 5. Rust API: `run_cluster_dst` MUST fail closed when a `VerifiedRv64Binary` backend completes
    //    with `binary_executions == 0`.
    let zero_exec_cfg = ClusterDstConfig {
        nodes: 4,
        faulty: 1,
        ticks: 1,
        drop_rate: 100,
        backend: ClusterNodeBackend::VerifiedRv64Binary {
            label: "zero_exec_ledger.bin".to_string(),
            words: build_ledger_rv64_words(0, false),
            init_state: vec![100, 100, 100, 100],
            max_effects: 4,
            durable_mask: vec![true; 4],
            checked: None,
            conserved_slice: Some((0, 4)),
        },
        ..ClusterDstConfig::default()
    };
    let err_zero_exec = run_cluster_dst(&zero_exec_cfg).expect_err(
        "run_cluster_dst must fail closed when VerifiedRv64Binary has binary_executions == 0",
    );
    assert!(
        err_zero_exec.contains("CLUSTER SAFETY VIOLATION")
            && err_zero_exec.contains("binary_executions == 0")
            && err_zero_exec.contains("safety_violations=1"),
        "unexpected error: {err_zero_exec}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn verified_rv64_cluster_dst_deterministic_trace_and_nonzero_executions() {
    let checked = check_bytes(CONSERVING_LEDGER_SPEC.as_bytes(), DEFAULTS).unwrap();
    let good_words = build_ledger_rv64_words(0, false);

    let lin_cfg = ClusterDstConfig {
        nodes: 4,
        faulty: 1,
        ticks: 400,
        seed: 0x2026_2E01,
        partition_rate: 15,
        drop_rate: 10,
        dup_rate: 10,
        reorder_rate: 20,
        crash_rate: 10,
        clock_skew_ms: 40,
        byzantine_rate: 35,
        consistency: ConsistencyModel::Linearizable,
        backend: ClusterNodeBackend::VerifiedRv64Binary {
            label: "verified_cluster_ledger.bin".to_string(),
            words: good_words.clone(),
            init_state: vec![100, 100, 100, 100],
            max_effects: 4,
            durable_mask: vec![true; 4],
            checked: Some(Box::new(checked.clone())),
            conserved_slice: Some((0, 4)),
        },
    };

    let rep1 =
        run_cluster_dst(&lin_cfg).expect("verified linearizable RV64 cluster DST run 1 must pass");
    let rep2 =
        run_cluster_dst(&lin_cfg).expect("verified linearizable RV64 cluster DST run 2 must pass");

    assert_eq!(rep1.trace_digest, rep2.trace_digest);
    assert_eq!(rep1, rep2);
    assert_eq!(rep1.safety_violations, 0);
    assert!(rep1.binary_sha256.is_some());
    assert!(
        rep1.binary_executions > 0,
        "expected binary_executions > 0, got {}",
        rep1.binary_executions
    );
    assert!(rep1.blame_proofs_collected > 0);
    for s in &rep1.node_summaries {
        if !s.is_byzantine {
            assert_eq!(s.final_state.iter().sum::<u64>(), 400);
        }
    }

    let causal_cfg = ClusterDstConfig {
        consistency: ConsistencyModel::Causal,
        seed: 0x2026_2E02,
        backend: ClusterNodeBackend::VerifiedRv64Binary {
            label: "verified_cluster_ledger.bin".to_string(),
            words: good_words,
            init_state: vec![100, 100, 100, 100],
            max_effects: 4,
            durable_mask: vec![true; 4],
            checked: Some(Box::new(checked)),
            conserved_slice: Some((0, 4)),
        },
        ..lin_cfg
    };
    let rep_c = run_cluster_dst(&causal_cfg).expect("verified causal RV64 cluster DST must pass");
    assert_eq!(rep_c.safety_violations, 0);
    assert!(rep_c.binary_sha256.is_some());
    assert!(
        rep_c.binary_executions > 0,
        "expected causal binary_executions > 0, got {}",
        rep_c.binary_executions
    );
    assert!(rep_c.causal_converged);
    assert!(rep_c.causal_edges_verified > 0);
    for s in &rep_c.node_summaries {
        if !s.is_byzantine {
            assert_eq!(s.final_state.iter().sum::<u64>(), 400);
        }
    }
}

#[test]
fn faulty_rv64_binary_triggers_safety_violation() {
    let dir = fresh_temp_dir("faulty_bin");
    let checked = check_bytes(CONSERVING_LEDGER_SPEC.as_bytes(), DEFAULTS).unwrap();

    // Fault 1: RV64 binary that inflates bal[dst] by +1 on every accepted transfer.
    let inflating_words = build_ledger_rv64_words(1, false);
    let faulty_sum_cfg = ClusterDstConfig {
        nodes: 4,
        faulty: 1,
        ticks: 200,
        seed: 0xBAD0_0001,
        backend: ClusterNodeBackend::VerifiedRv64Binary {
            label: "faulty_inflating_ledger.bin".to_string(),
            words: inflating_words.clone(),
            init_state: vec![100, 100, 100, 100],
            max_effects: 4,
            durable_mask: vec![true; 4],
            checked: Some(Box::new(checked.clone())),
            conserved_slice: Some((0, 4)),
        },
        ..ClusterDstConfig::default()
    };
    let err_sum = run_cluster_dst(&faulty_sum_cfg)
        .expect_err("inflating RV64 binary must trigger CLUSTER SAFETY VIOLATION");
    assert!(
        err_sum.contains("CLUSTER SAFETY VIOLATION") && err_sum.contains("safety_violations=1"),
        "expected CLUSTER SAFETY VIOLATION with safety_violations=1, got: {err_sum}"
    );

    // Fault 1b: Caught solely via spec invariant (even with conserved_slice = None).
    let faulty_inv_cfg = ClusterDstConfig {
        nodes: 4,
        faulty: 1,
        ticks: 200,
        seed: 0xBAD0_0001,
        backend: ClusterNodeBackend::VerifiedRv64Binary {
            label: "faulty_inflating_inv.bin".to_string(),
            words: inflating_words.clone(),
            init_state: vec![100, 100, 100, 100],
            max_effects: 4,
            durable_mask: vec![true; 4],
            checked: Some(Box::new(checked.clone())),
            conserved_slice: None,
        },
        ..ClusterDstConfig::default()
    };
    let err_inv = run_cluster_dst(&faulty_inv_cfg)
        .expect_err("inflating RV64 binary must violate lowered spec invariant");
    assert!(
        err_inv.contains("CLUSTER SAFETY VIOLATION") && err_inv.contains("safety_violations=1"),
        "expected domain invariant CLUSTER SAFETY VIOLATION with safety_violations=1, got: {err_inv}"
    );

    // Fault 1c: Caught live via `cmd_dst --cluster --bin faulty.bin --allow-unverified-bin`.
    let faulty_path = dir.join("faulty_inflating.bin");
    fs::write(&faulty_path, encode_program_bytes(&inflating_words)).unwrap();
    let cli_faulty_args: Vec<String> = vec![
        "--cluster",
        "--bin",
        faulty_path.to_str().unwrap(),
        "--allow-unverified-bin",
        "--nodes",
        "4",
        "--faulty",
        "1",
        "--ticks",
        "200",
        "--seed",
        "77",
        "--json",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    let err_cli = cmd_dst(&cli_faulty_args)
        .expect_err("CLI cluster DST on faulty inflating RV64 binary must fail closed");
    assert!(
        err_cli.contains("CLUSTER SAFETY VIOLATION") && err_cli.contains("safety_violations=1"),
        "expected CLI CLUSTER SAFETY VIOLATION with safety_violations=1, got: {err_cli}"
    );

    // Fault 2: RV64 binary that mutates state on a rejected transaction.
    let reject_mut_words = build_ledger_rv64_words(0, true);
    let faulty_rej_cfg = ClusterDstConfig {
        nodes: 4,
        faulty: 1,
        ticks: 200,
        seed: 0xBAD0_0002,
        backend: ClusterNodeBackend::VerifiedRv64Binary {
            label: "faulty_reject_mut.bin".to_string(),
            words: reject_mut_words,
            init_state: vec![0, 0, 0, 0], // forces every transfer to reject
            max_effects: 4,
            durable_mask: vec![true; 4],
            checked: None,
            conserved_slice: Some((0, 4)),
        },
        ..ClusterDstConfig::default()
    };
    let err_rej =
        run_cluster_dst(&faulty_rej_cfg).expect_err("reject-mutating RV64 binary must fail closed");
    assert!(
        err_rej.contains("rejected RV64IM step mutated state")
            && err_rej.contains("safety_violations=1"),
        "expected reject mutation violation with safety_violations=1, got: {err_rej}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn v4_reference_specs_are_non_vacuous_and_typecheck() {
    let root = repo_root();

    let bft_src =
        fs::read_to_string(root.join("specs/machines/bft_payment_cluster.wrela")).unwrap();
    assert!(
        !bft_src.contains("committed_digest[s] == ledger.committed_digest[s]"),
        "bft_payment_cluster.wrela must not contain vacuous self-equality tautology"
    );
    assert!(bft_src.contains("ledger.committed_digest[s] != 0"));
    assert!(bft_src.contains("popcount(ledger.slashed) <= 1"));
    let bft_checked = check_bytes(bft_src.as_bytes(), DEFAULTS)
        .expect("specs/machines/bft_payment_cluster.wrela must pass check_bytes");
    let topo = extract_spec_cluster_topology(&bft_checked);
    assert_eq!(topo.topology_nodes, Some(4));
    assert_eq!(topo.at_most_faulty, Some(1));
    assert_eq!(topo.at_most_total, Some(4));

    let optics_src = fs::read_to_string(root.join("specs/streams/optics_pbr_cel.wrela")).unwrap();
    assert!(
        !optics_src.contains("jitter_raw >= 0"),
        "optics_pbr_cel.wrela must not contain vacuous jitter_raw >= 0 tautology"
    );
    assert!(optics_src.contains("jitter_delta"));
    assert!(optics_src.contains("kajiya_radiance_bound(radiance[p], sampled_rad, RADIANCE_EPS)"));
    check_bytes(optics_src.as_bytes(), DEFAULTS)
        .expect("specs/streams/optics_pbr_cel.wrela must pass check_bytes");
}
