use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{BufRead, BufReader};
use std::net::TcpListener;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, SystemTime};

use wrela_gate::cas::{AdmissionReceipt, CasStore, ReceiptBody, ReceiptKind, ReceiptTelemetry};
use wrela_gate::elf::encode_program_bytes;
use wrela_gate::json::parse_json;
use wrela_gate::kernel_id::KernelId;
use wrela_gate::policy::{CompositionStyle, classify_rv64_niche};
use wrela_gate::zstd_codec::{is_zstd_bytes, maybe_decompress_zstd};
use wrela_serve::*;
use wrela_spec::{CheckedSpec, CostBound, CostVec, Digest, check_bytes, sha256};

static SHADOW_TEST_SEQ: AtomicU64 = AtomicU64::new(0);
const DEFAULTS: &[u8] = include_bytes!("../../../wrela/defaults.wrela");

fn temp_dir(tag: &str) -> PathBuf {
    let seq = SHADOW_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "wrela_serve_v3_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

const fn enc_add(rd: u32, rs1: u32, rs2: u32) -> u32 {
    ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x33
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

const fn enc_branch(funct3: u32, rs1: u32, rs2: u32, imm13: i32) -> u32 {
    let u = (imm13 as u32) & 0x1fff;
    let b12 = (u >> 12) & 1;
    let b10_5 = (u >> 5) & 0x3f;
    let b4_1 = (u >> 1) & 0x0f;
    let b11 = (u >> 11) & 1;
    (b12 << 31)
        | (b10_5 << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | ((funct3 & 0x7) << 12)
        | (b4_1 << 8)
        | (b11 << 7)
        | 0x63
}

const RET: u32 = 0x0000_8067;

fn admit_machine_with_cost(
    cas: &CasStore,
    checked: &CheckedSpec,
    spec_bytes: &[u8],
    words: &[u32],
    kid: KernelId,
    cost_bound: CostBound,
    rep_cost: CostVec,
) -> Digest {
    let bin_bytes = encode_program_bytes(words);
    let receipt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 2,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(checked.behavior_id),
            deploy_id: Some(checked.deploy_id),
            kernel_id: kid,
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: Some(sha256(spec_bytes)),
            bin_digest: sha256(&bin_bytes),
            challenge_export_digest: None,
            proof_export_digest: None,
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound,
            min_n: checked.size_range().0,
            representative_n: checked.representative_n(),
            representative_cost: rep_cost,
            code_bytes: bin_bytes.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(words, false, CompositionStyle::Standalone),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: vec![
                "Lean default".into(),
                "Lean paranoid".into(),
                "lean4lean".into(),
                "nanoda".into(),
                "con-leche".into(),
                "con-ron".into(),
            ],
        },
        ReceiptTelemetry::now(1),
    );
    let out = cas
        .admit_verified_app(
            &receipt,
            &[bin_bytes.as_slice(), spec_bytes],
            false,
            false,
        )
        .unwrap();
    out.receipt_id
}

const VAULT_PRIMARY_SPEC: &str = r#"
    machine vault_primary {
      state durable count : U64 = 10
      state durable vault_key : U64 = 0
      effect audit(v : U64)
      effect notify(v : U64)
      invariant count >= 0

      on bump(delta : U64, pin : U64) -> Result<U64, Reject> {
        require delta > 0
        next count = count + delta
        emit audit(count)
        reply ok(count)
      }

      budget steps <= 256
      budget effects <= 4
    }
"#;

const VAULT_SHADOW_STRICT_SPEC: &str = r#"
    machine vault_shadow_strict {
      state durable count : U64 = 10
      state durable vault_key : U64 = 0
      effect audit(v : U64)
      effect notify(v : U64)
      invariant count >= 0

      on bump(delta : U64, pin : U64) -> Result<U64, Reject> {
        require delta >= 5
        next count = count + delta
        emit audit(count)
        emit notify(count)
        reply ok(count + 1)
      }

      budget steps <= 256
      budget effects <= 4
    }
"#;

/// Builds a verified RV64IM binary for the 2-word `vault_*` machines with configurable
/// guard threshold, reply offset, optional second effect, and optional secret-word mutation.
fn build_vault_words(
    min_delta: i32,
    reply_offset: i32,
    emit_second_effect: bool,
    mutate_secret_delta: i32,
    pad_nops: usize,
) -> Vec<u32> {
    let mut w = vec![
        enc_ld(5, 10, 0), // t0 = count
        enc_ld(6, 10, 8), // t1 = vault_key
        enc_sd(16, 5, 0), // OUT[0] = count
        enc_sd(16, 6, 8), // OUT[1] = vault_key
    ];

    let br_cmd_idx = w.len();
    w.push(0); // placeholder: bne a2, x0, reject

    w.push(enc_addi(7, 0, min_delta)); // t2 = min_delta
    let br_delta_idx = w.len();
    w.push(0); // placeholder: bltu a3, t2, reject

    w.push(enc_add(5, 5, 13)); // count += delta
    if mutate_secret_delta != 0 {
        w.push(enc_addi(6, 6, mutate_secret_delta)); // vault_key += mutate_secret_delta
    }
    for _ in 0..pad_nops {
        w.push(enc_addi(0, 0, 0)); // nop (for distinct competing CAS bin_digest)
    }
    w.push(enc_sd(16, 5, 0)); // OUT[0] = new count
    w.push(enc_sd(16, 6, 8)); // OUT[1] = new vault_key

    // Effect 0: tag = 0 (audit), arg0 = count
    w.push(enc_sd(17, 0, 0));
    w.push(enc_sd(17, 5, 8));
    if emit_second_effect {
        // Effect 1: tag = 1 (notify), arg0 = count
        w.push(enc_addi(7, 0, 1));
        w.push(enc_sd(17, 7, 32));
        w.push(enc_sd(17, 5, 40));
        w.push(enc_addi(12, 0, 2)); // effect_count = 2
    } else {
        w.push(enc_addi(12, 0, 1)); // effect_count = 1
    }
    w.push(enc_addi(11, 5, reply_offset)); // reply = count + reply_offset
    w.push(enc_addi(10, 0, 0)); // status = ok
    w.push(RET);

    let reject_idx = w.len();
    w.push(enc_addi(10, 0, 1)); // status = reject
    w.push(enc_addi(11, 0, 0)); // reply = 0
    w.push(enc_addi(12, 0, 0)); // effect_count = 0
    w.push(RET);

    w[br_cmd_idx] = enc_branch(1, 12, 0, ((reject_idx - br_cmd_idx) * 4) as i32);
    w[br_delta_idx] = enc_branch(6, 13, 7, ((reject_idx - br_delta_idx) * 4) as i32);
    w
}

const RMQ_PG_WORKER_SPEC: &str = r#"
    machine rmq_pg_worker {
      state durable processed : U64 = 0
      state durable last_tx : U64 = 0
      effect pg_write(k : U64, v : U64)
      effect pg_commit(k : U64, v : U64)
      effect rmq_ack(delivery : U64)
      invariant processed >= 0

      on handle_msg(delivery : U64, payload : U64) -> Result<U64, Reject> {
        require payload > 0
        next processed = processed + 1
        next last_tx = delivery
        emit pg_write(delivery, payload)
        emit pg_commit(delivery, payload)
        emit rmq_ack(delivery)
        reply ok(processed)
      }

      budget steps <= 256
      budget effects <= 4
    }
"#;

/// Builds a verified RV64IM binary for `rmq_pg_worker` emitting strictly ordered:
/// [0] pg_write(delivery, payload), [1] pg_commit(delivery, payload), [2] rmq_ack(delivery).
fn build_rmq_pg_worker_words() -> Vec<u32> {
    let mut w = vec![
        enc_ld(5, 10, 0), // t0 = processed
        enc_ld(6, 10, 8), // t1 = last_tx
        enc_sd(16, 5, 0), // OUT[0] = processed
        enc_sd(16, 6, 8), // OUT[1] = last_tx
    ];

    let br_cmd_idx = w.len();
    w.push(0); // bne a2, x0, reject
    let br_pay_idx = w.len();
    w.push(0); // beq a4, x0, reject

    w.push(enc_addi(5, 5, 1)); // processed += 1
    w.push(enc_addi(6, 13, 0)); // last_tx = delivery (a3)
    w.push(enc_sd(16, 5, 0));
    w.push(enc_sd(16, 6, 8));

    // Effect 0: tag=0 (pg_write), arg0=delivery(a3), arg1=payload(a4)
    w.push(enc_sd(17, 0, 0));
    w.push(enc_sd(17, 13, 8));
    w.push(enc_sd(17, 14, 16));

    // Effect 1: tag=1 (pg_commit), arg0=delivery(a3), arg1=payload(a4)
    w.push(enc_addi(7, 0, 1));
    w.push(enc_sd(17, 7, 32));
    w.push(enc_sd(17, 13, 40));
    w.push(enc_sd(17, 14, 48));

    // Effect 2: tag=2 (rmq_ack), arg0=delivery(a3)
    w.push(enc_addi(7, 0, 2));
    w.push(enc_sd(17, 7, 64));
    w.push(enc_sd(17, 13, 72));

    w.push(enc_addi(10, 0, 0)); // status = ok
    w.push(enc_addi(11, 5, 0)); // reply = processed
    w.push(enc_addi(12, 0, 3)); // effect_count = 3
    w.push(RET);

    let reject_idx = w.len();
    w.push(enc_addi(10, 0, 1));
    w.push(enc_addi(11, 0, 0));
    w.push(enc_addi(12, 0, 0));
    w.push(RET);

    w[br_cmd_idx] = enc_branch(1, 12, 0, ((reject_idx - br_cmd_idx) * 4) as i32);
    w[br_pay_idx] = enc_branch(0, 14, 0, ((reject_idx - br_pay_idx) * 4) as i32);
    w
}

fn collect_all_files_recursively(root: &Path, out: &mut Vec<PathBuf>) {
    if !root.exists() {
        return;
    }
    for entry in fs::read_dir(root).unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();
        if path.is_dir() {
            collect_all_files_recursively(&path, out);
        } else if path.is_file() {
            out.push(path);
        }
    }
}

#[test]
fn live_primary_plus_two_capture_only_shadows_zero_shadow_side_effects_and_semantic_diffs() {
    let dir = temp_dir("primary_two_shadows");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = KernelId::new(sha256(b"shadow_two_kid"));

    let primary_checked = check_bytes(VAULT_PRIMARY_SPEC.as_bytes(), DEFAULTS).unwrap();
    let shadow1_checked = check_bytes(VAULT_SHADOW_STRICT_SPEC.as_bytes(), DEFAULTS).unwrap();

    // Admit primary binary (receipt 1) AND a second faster competing CAS receipt (receipt 2)
    // for the SAME `vault_primary` BehaviorId so Shadow 2 exercises `--shadow <spec>@<receipt_id>`!
    let primary_words = build_vault_words(1, 0, false, 0, 2);
    let primary_receipt = admit_machine_with_cost(
        &cas,
        &primary_checked,
        VAULT_PRIMARY_SPEC.as_bytes(),
        &primary_words,
        kid,
        CostBound::from_linear(0, 64, 0, 24, 0, 8, 0, 0),
        CostVec {
            alu: 48,
            mem: 20,
            branch: 6,
            mul_div: 0,
        },
    );

    // Competing optimized CAS implementation for `vault_primary` (strictly dominates primary_receipt,
    // so we pin primary to `primary_receipt` and shadow 2 to `competing_receipt`!).
    let shadow2_words = build_vault_words(1, 0, false, 0, 0);
    let competing_receipt = admit_machine_with_cost(
        &cas,
        &primary_checked,
        VAULT_PRIMARY_SPEC.as_bytes(),
        &shadow2_words,
        kid,
        CostBound::from_linear(0, 40, 0, 16, 0, 6, 0, 0),
        CostVec {
            alu: 30,
            mem: 12,
            branch: 4,
            mul_div: 0,
        },
    );
    assert_ne!(primary_receipt, competing_receipt);

    // Shadow 1: competing `.wrela` spec (`vault_shadow_strict`) that rejects delta < 5,
    // emits TWO effects (`audit` + `notify`), and replies `count + 1`!
    let shadow1_words = build_vault_words(5, 1, true, 0, 0);
    let shadow1_receipt = admit_machine_with_cost(
        &cas,
        &shadow1_checked,
        VAULT_SHADOW_STRICT_SPEC.as_bytes(),
        &shadow1_words,
        kid,
        CostBound::from_linear(0, 72, 0, 28, 0, 10, 0, 0),
        CostVec {
            alu: 52,
            mem: 22,
            branch: 6,
            mul_div: 0,
        },
    );

    // Verify `--shadow <spec>` and `--shadow <spec>@<receipt_id>` CLI parsing!
    let cli_args = vec![
        "--shadow".to_string(),
        "specs/vault_shadow_strict.wrela".to_string(),
        "--shadow".to_string(),
        format!("specs/vault_primary.wrela@{competing_receipt}"),
        "--telemetry-replays".to_string(),
        "on_divergence_or_reject".to_string(),
    ];
    let parsed_ext = ServeCliExtFlags::parse(&cli_args).unwrap();
    assert_eq!(parsed_ext.shadows.len(), 2);
    assert_eq!(parsed_ext.shadows[0].receipt_id, None);
    assert_eq!(parsed_ext.shadows[1].receipt_id, Some(competing_receipt));

    let state_file = dir.join("primary_state.json");
    let out_log = dir.join("primary_effects.ndjson");
    let telemetry_dir = dir.join("telemetry");

    // Primary manifest allows ONLY `audit` — deliberately forbids `notify`!
    // Shadow 1 emits BOTH `audit` and `notify` on delta >= 5, proving Shadow 1 runs
    // in zero-capability CAPTURE_ONLY mode and NEVER touches primary's effect log or caps!
    let manifest = CapabilityManifest::from_json(
        &parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap(),
    )
    .unwrap();

    let options = ServeOptions::from_config(ServeConfig {
        state_file: Some(state_file.clone()),
        init_state: None,
        out_log: Some(out_log.clone()),
        telemetry_dir: Some(telemetry_dir.clone()),
        allow_budget_mismatch: false,
    })
    .with_primary_receipt_id(primary_receipt)
    .with_shadow(
        ShadowTarget::new(shadow1_checked.clone())
            .with_id("shadow_strict")
            .with_receipt_id(shadow1_receipt),
    )
    .with_shadow(
        ShadowTarget::new(primary_checked.clone())
            .with_id("shadow_fast_cas")
            .with_receipt_id(competing_receipt),
    );

    let mut rt =
        ServeRuntime::load_with_options(primary_checked.clone(), manifest, &cas, kid, options)
            .unwrap();

    // Attach `[CRITIC]` scorer preferring lower total `CostVec` and matching `ok` decisions.
    rt.set_critic(Box::new(FnCritic(|ctx: &CriticContext<'_>| {
        let base = if ctx.decision == "ok" { 1000i64 } else { 0i64 };
        base - (ctx.cost_vec.total() as i64)
    })));

    // Event 1: delta = 2 -> Primary ACCEPTS (count=12, 1 audit effect);
    //   Shadow 1 REJECTS (requires delta >= 5 -> decision_diff + reply_diff + effect_diff + state_diff!);
    //   Shadow 2 ACCEPTS identically (zero behavioral diff, strictly better critic score due to lower CostVec!).
    let ev1 = parse_json(r#"{"handler":"bump","args":[2,0],"entropy_seed":777}"#).unwrap();
    let out1 = rt.process_event(&ev1).unwrap();
    assert!(matches!(
        out1,
        EventOutcome::Accepted {
            reply: 12,
            durable_seq: 1,
            ref effects,
        } if effects.len() == 1 && effects[0].port == "audit" && effects[0].args == vec![12]
    ));

    let diffs1 = rt.last_shadow_diffs();
    assert_eq!(diffs1.len(), 2);

    // Shadow 1 diverged across decision, reply, effect sequence, and post-state!
    assert_eq!(diffs1[0].shadow_id, "shadow_strict");
    assert_eq!(diffs1[0].shadow_mode, SHADOW_CAPTURE_ONLY_MODE);
    assert!(diffs1[0].diverged);
    assert!(diffs1[0].decision_diff);
    assert_eq!(diffs1[0].primary_decision, "ok");
    assert_eq!(diffs1[0].shadow_decision, "reject");
    assert!(diffs1[0].reply_diff);
    assert!(diffs1[0].effect_sequence_diff.diverged);
    assert!(diffs1[0].state_diff_diverged);
    assert_eq!(diffs1[0].state_diff.len(), 1);
    assert_eq!(diffs1[0].state_diff[0].word_index, 0);
    assert_eq!(diffs1[0].state_diff[0].primary_value, Some(12));
    assert_eq!(diffs1[0].state_diff[0].shadow_value, Some(10));

    // Shadow 2 matched primary behaviorally with strictly better `[CRITIC]` score (+28 from lower CostVec)!
    assert_eq!(diffs1[1].shadow_id, "shadow_fast_cas");
    assert!(!diffs1[1].diverged);
    assert!(!diffs1[1].decision_diff);
    assert!(!diffs1[1].reply_diff);
    assert!(!diffs1[1].effect_sequence_diff.diverged);
    assert!(!diffs1[1].state_diff_diverged);
    let critic2 = diffs1[1].critic_comparison.expect("critic must be computed");
    assert!(
        critic2.delta > 0,
        "faster competing CAS shadow must beat primary on critic score, got {critic2:?}"
    );

    // Event 2: delta = 6 -> Primary ACCEPTS (count=18, 1 audit effect);
    //   Shadow 1 ACCEPTS in CAPTURE_ONLY mode (count=16, reply=17, captures 2 effects: audit + notify!),
    //   proving Shadow 1 has strictly disjoint state (10+6=16 vs Primary 12+6=18) AND
    //   ZERO shadow `notify` or `audit` effects ever touch Primary's `--out-log` or WAL!
    let ev2 = parse_json(r#"{"handler":"bump","args":[6,0],"entropy_seed":888}"#).unwrap();
    let out2 = rt.process_event(&ev2).unwrap();
    assert!(matches!(
        out2,
        EventOutcome::Accepted {
            reply: 18,
            durable_seq: 2,
            ref effects,
        } if effects.len() == 1 && effects[0].port == "audit" && effects[0].args == vec![18]
    ));

    let diffs2 = rt.last_shadow_diffs();
    assert_eq!(diffs2[0].shadow_id, "shadow_strict");
    assert!(!diffs2[0].decision_diff); // both ok
    assert!(diffs2[0].reply_diff); // 18 vs 17
    assert!(diffs2[0].effect_sequence_diff.diverged); // 1 effect vs 2 captured effects
    assert_eq!(diffs2[0].effect_sequence_diff.shadow_effects.len(), 2);
    assert_eq!(diffs2[0].effect_sequence_diff.shadow_effects[1].port, "notify");

    // Verify ZERO shadow effects hit Primary's `--out-log`!
    let log_text = fs::read_to_string(&out_log).unwrap();
    let log_lines: Vec<&str> = log_text.lines().collect();
    assert_eq!(
        log_lines.len(),
        2,
        "primary effect log must contain ONLY primary's 2 audit effects, zero shadow effects"
    );
    assert!(
        !log_text.contains("notify"),
        "shadow `notify` effect must NEVER appear in primary effect log"
    );

    // Verify Primary's WAL (`--state-file`) matches ONLY Primary's durable state [18, 0] and seq=2!
    let persisted = DurableStateFile::load_and_verify(&state_file, primary_checked.behavior_id).unwrap();
    assert_eq!(persisted.seq, 2);
    assert_eq!(persisted.durable_words, vec![18, 0]);

    // Verify disjoint in-memory states across Primary, Shadow 1, and Shadow 2!
    assert_eq!(rt.state(), &[18, 0]);
    assert_eq!(rt.shadow_runtime().instances()[0].state(), &[16, 0]);
    assert_eq!(rt.shadow_runtime().instances()[1].state(), &[18, 0]);

    // Verify ShadowInstanceSummary invariants (`capture_only == true`, `external_effects_dispatched == 0`).
    let shadow_sums = rt.shadow_runtime().summaries();
    assert_eq!(shadow_sums.len(), 2);
    for s in &shadow_sums {
        assert!(s.capture_only);
        assert_eq!(s.external_effects_dispatched, 0);
        assert_eq!(s.total_events, 2);
    }
    assert_eq!(shadow_sums[0].captured_effects_total, 2);
    assert_eq!(shadow_sums[1].captured_effects_total, 2);

    // Verify Telemetry artifacts match `wrela-obs`'s exact schema:
    // 1. `runs/<run_id>.json`
    let run_id = rt.run_id().unwrap().to_string();
    let run_manifest_path = telemetry_dir.join("runs").join(format!("{run_id}.json"));
    let run_manifest = parse_json(&fs::read_to_string(&run_manifest_path).unwrap()).unwrap();
    assert_eq!(run_manifest.req_str("kernel_id").unwrap(), kid.to_hex());
    assert_eq!(
        run_manifest.req_str("primary_behavior_id").unwrap(),
        primary_checked.behavior_id.to_hex()
    );
    assert_eq!(
        run_manifest.req_str("primary_deploy_id").unwrap(),
        primary_checked.deploy_id.to_hex()
    );
    assert_eq!(run_manifest.req_array("shadows").unwrap().len(), 2);
    assert!(run_manifest.req_object("telemetry_config").is_ok());

    // 2. `metrics.zst` (real zstd compressed NDJSON!)
    let metrics_path = telemetry_dir.join("metrics.zst");
    let raw_metrics = fs::read(&metrics_path).unwrap();
    assert!(is_zstd_bytes(&raw_metrics), "metrics.zst must be zstd-compressed");
    let metrics_records = read_zst_ndjson(&metrics_path).unwrap();
    assert_eq!(metrics_records.len(), 1);
    assert_eq!(metrics_records[0].req_str("handler").unwrap(), "bump");
    assert_eq!(metrics_records[0].req_u64("ok_count").unwrap(), 2);
    assert_eq!(metrics_records[0].req_u64("outbound_effect_count").unwrap(), 2);
    assert!(metrics_records[0].req_object("cost_headroom").is_ok());

    // 3. `shadow_diffs.zst` (real zstd compressed NDJSON!)
    let diffs_path = telemetry_dir.join("shadow_diffs.zst");
    let raw_diffs = fs::read(&diffs_path).unwrap();
    assert!(is_zstd_bytes(&raw_diffs), "shadow_diffs.zst must be zstd-compressed");
    let diff_records = read_zst_ndjson(&diffs_path).unwrap();
    assert_eq!(diff_records.len(), 4); // 2 events * 2 shadows

    // 4. `replays/<sha256>` (content-addressed SHA-256 verified!)
    assert_eq!(rt.replay_digests().len(), 2);
    for &dig in rt.replay_digests() {
        let slice = read_replay_slice(&telemetry_dir, dig).unwrap();
        assert_eq!(
            slice.req_str("behavior_id").unwrap(),
            primary_checked.behavior_id.to_hex()
        );
        assert_eq!(
            slice.req_str("deploy_id").unwrap(),
            primary_checked.deploy_id.to_hex()
        );
        assert_eq!(slice.req_str("kernel_id").unwrap(), kid.to_hex());
        assert_eq!(slice.req_array("shadow_outcomes").unwrap().len(), 2);
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn core3_secret_scrubbing_explicit_and_source_detected_zero_plaintext_leaks() {
    const SENTINEL_PRIMARY: u64 = 0xDEAD_BEEF_CAFE_BABE;
    const SENTINEL_SHADOW: u64 = 0xFEED_FACE_DEAD_1234;
    const SENTINEL_ARG_PIN: u64 = 0xBADC_0FFE_1234_5678;

    let dir = temp_dir("secret_scrub");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = KernelId::new(sha256(b"secret_scrub_kid"));

    let checked = check_bytes(VAULT_PRIMARY_SPEC.as_bytes(), DEFAULTS).unwrap();
    // Primary keeps `vault_key` unchanged; Shadow mutates `vault_key` by +7 so a `state_diff`
    // is GUARANTEED to trigger on the secret word index `1`!
    let primary_words = build_vault_words(1, 0, false, 0, 0);
    let primary_receipt = admit_machine_with_cost(
        &cas,
        &checked,
        VAULT_PRIMARY_SPEC.as_bytes(),
        &primary_words,
        kid,
        CostBound::from_linear(0, 64, 0, 24, 0, 8, 0, 0),
        CostVec {
            alu: 40,
            mem: 16,
            branch: 6,
            mul_div: 0,
        },
    );

    let shadow_words = build_vault_words(1, 0, false, 7, 1);
    let shadow_receipt = admit_machine_with_cost(
        &cas,
        &checked,
        VAULT_PRIMARY_SPEC.as_bytes(),
        &shadow_words,
        kid,
        CostBound::from_linear(0, 48, 0, 20, 0, 6, 0, 0),
        CostVec {
            alu: 32,
            mem: 12,
            branch: 4,
            mul_div: 0,
        },
    );

    // 1. Test automatic Core #3 `.wrela` source detection (`state ... secret` AND `on ... secret`)
    //    while ensuring comments mentioning `secret` are NOT falsely flagged!
    let v3_annotated_source = r#"
        machine vault_primary {
          state durable count : U64 = 10 // public counter, not secret
          state durable vault_key : U64 secret = 0
          effect audit(v : U64)
          on bump(delta : U64, pin : U64 secret) -> Result<U64, Reject> {
            require delta > 0
            next count = count + delta
            emit audit(count)
            reply ok(count)
          }
        }
    "#;
    let auto_scrubber =
        SecretScrubber::from_wrela_source(v3_annotated_source, checked.state_fields(), checked.handlers());
    assert!(!auto_scrubber.is_secret_word(0), "commented count must NOT be flagged secret");
    assert!(auto_scrubber.is_secret_word(1), "state durable vault_key ... secret MUST be detected");
    assert!(
        auto_scrubber.is_secret_handler_arg(0, 1),
        "secret handler param `pin` MUST be detected"
    );
    assert!(!auto_scrubber.is_secret_handler_arg(0, 0));

    // Also verify `--secret-fields` CSV parsing works and merges cleanly.
    let csv_scrubber = SecretScrubber::from_indices_csv("1").unwrap();
    assert_eq!(csv_scrubber.secret_word_indices(), vec![1]);
    let combined_scrubber = csv_scrubber.merge(&auto_scrubber);

    let telemetry_dir = dir.join("telemetry");
    let otlp_path = dir.join("otlp_export.json");
    let prom_path = dir.join("metrics.prom");

    // Start a real loopback TCP collector listener to also verify remote `wrela_collector:` scrubbing!
    let collector_listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let collector_addr = collector_listener.local_addr().unwrap();
    let collector_thread = thread::spawn(move || {
        let mut received = Vec::new();
        for _ in 0..2 {
            let (stream, _) = collector_listener.accept().unwrap();
            let mut reader = BufReader::new(stream);
            let mut line = String::new();
            reader.read_line(&mut line).unwrap();
            received.push(line);
        }
        received
    });

    let manifest = CapabilityManifest::from_json(
        &parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap(),
    )
    .unwrap();

    // Run 1: OTLP file sink + automatic source-detected secret scrubber + ReplayCapturePolicy::Always!
    let options = ServeOptions::from_config(ServeConfig {
        state_file: None,
        init_state: Some(vec![10, SENTINEL_PRIMARY]),
        out_log: None,
        telemetry_dir: Some(telemetry_dir.clone()),
        allow_budget_mismatch: false,
    })
    .with_primary_receipt_id(primary_receipt)
    .with_primary_source(v3_annotated_source)
    .with_secret_scrubber(combined_scrubber)
    .with_telemetry_policy(TelemetryPolicy {
        retention_secs: 3600,
        max_size_bytes: 16 * 1024 * 1024,
        replays: ReplayCapturePolicy::Always,
        sink: TelemetrySink::OtlpFile(otlp_path.clone()),
    })
    .with_shadow(
        ShadowTarget::new(checked.clone())
            .with_id("shadow_secret_diverge")
            .with_receipt_id(shadow_receipt)
            .with_init_state(vec![10, SENTINEL_SHADOW]),
    );

    let mut rt =
        ServeRuntime::load_with_options(checked.clone(), manifest, &cas, kid, options).unwrap();

    // Event 1 (accepted, secret diverges between primary and shadow, secret arg passed in pin!)
    let ev1 = parse_json(&format!(
        r#"{{"handler":"bump","args":[3,{SENTINEL_ARG_PIN}],"entropy_seed":42}}"#
    ))
    .unwrap();
    let out1 = rt.process_event(&ev1).unwrap();
    assert!(matches!(out1, EventOutcome::Accepted { reply: 13, .. }));

    // Switch sink to PrometheusFile and process Event 2 (rejected!)
    rt.set_telemetry_policy(TelemetryPolicy {
        retention_secs: 3600,
        max_size_bytes: 16 * 1024 * 1024,
        replays: ReplayCapturePolicy::Always,
        sink: TelemetrySink::PrometheusFile(prom_path.clone()),
    })
    .unwrap();
    let ev2 = parse_json(&format!(
        r#"{{"handler":"bump","args":[0,{SENTINEL_ARG_PIN}],"entropy_seed":43}}"#
    ))
    .unwrap();
    let out2 = rt.process_event(&ev2).unwrap();
    assert!(matches!(out2, EventOutcome::Rejected { .. }));

    // Switch sink to live loopback `wrela_collector:<addr>` and process 2 more events!
    rt.set_telemetry_policy(TelemetryPolicy {
        retention_secs: 3600,
        max_size_bytes: 16 * 1024 * 1024,
        replays: ReplayCapturePolicy::Always,
        sink: TelemetrySink::WrelaCollector(collector_addr),
    })
    .unwrap();
    let _ = rt.process_event(&ev1).unwrap();
    let _ = rt.process_event(&ev2).unwrap();

    let collector_lines = collector_thread.join().unwrap();
    assert_eq!(collector_lines.len(), 2);

    // Exhaustively scan EVERY emitted file (runs/, metrics.zst, shadow_diffs.zst, replays/,
    // OTLP file, Prometheus file, AND collector TCP lines) BOTH raw AND decompressed!
    let mut all_files = Vec::new();
    collect_all_files_recursively(&telemetry_dir, &mut all_files);
    all_files.push(otlp_path.clone());
    all_files.push(prom_path.clone());
    assert!(
        all_files.len() >= 6,
        "expected runs/, metrics.zst, shadow_diffs.zst, replays/, otlp, prom; got {all_files:?}"
    );

    let forbidden_strings = [
        SENTINEL_PRIMARY.to_string(),
        SENTINEL_SHADOW.to_string(),
        SENTINEL_ARG_PIN.to_string(),
        (SENTINEL_SHADOW.wrapping_add(7)).to_string(),
        (SENTINEL_SHADOW.wrapping_add(14)).to_string(),
        "deadbeef".to_string(),
        "cafebabe".to_string(),
        "feedface".to_string(),
        "badc0ffe".to_string(),
    ];
    let forbidden_bytes: Vec<[u8; 8]> = vec![
        SENTINEL_PRIMARY.to_le_bytes(),
        SENTINEL_PRIMARY.to_be_bytes(),
        SENTINEL_SHADOW.to_le_bytes(),
        SENTINEL_SHADOW.to_be_bytes(),
        SENTINEL_ARG_PIN.to_le_bytes(),
        SENTINEL_ARG_PIN.to_be_bytes(),
    ];

    let mut saw_redacted_marker_in_diffs = false;
    let mut saw_redacted_marker_in_replays = false;

    for path in &all_files {
        let raw = fs::read(path).unwrap();
        let decompressed = maybe_decompress_zstd(&raw).unwrap();
        for (stage, bytes) in [("raw", raw.as_slice()), ("decompressed", decompressed.as_slice())] {
            for pat in &forbidden_bytes {
                assert!(
                    !bytes.windows(8).any(|w| w == pat),
                    "SECRET LEAK ({stage} binary) in {}",
                    path.display()
                );
            }
            let lower = String::from_utf8_lossy(bytes).to_ascii_lowercase();
            for needle in &forbidden_strings {
                assert!(
                    !lower.contains(needle),
                    "SECRET LEAK ({stage} text '{needle}') in {}",
                    path.display()
                );
            }
        }
        let decomp_str = String::from_utf8_lossy(&decompressed);
        if path.file_name().and_then(|n| n.to_str()) == Some("shadow_diffs.zst")
            && decomp_str.contains(REDACTED_SECRET_MARKER)
        {
            saw_redacted_marker_in_diffs = true;
        }
        if path.parent().and_then(|p| p.file_name()).and_then(|n| n.to_str()) == Some("replays")
            && decomp_str.contains(REDACTED_SECRET_MARKER)
        {
            saw_redacted_marker_in_replays = true;
        }
    }

    for line in &collector_lines {
        let lower = line.to_ascii_lowercase();
        for needle in &forbidden_strings {
            assert!(
                !lower.contains(needle),
                "SECRET LEAK in wrela_collector frame: {needle}"
            );
        }
        assert!(line.contains(REDACTED_SECRET_MARKER));
    }

    assert!(
        saw_redacted_marker_in_diffs,
        "shadow_diffs.zst must contain [REDACTED_SECRET] for diverging secret word"
    );
    assert!(
        saw_redacted_marker_in_replays,
        "replays/<sha256> must contain [REDACTED_SECRET] for secret state/args"
    );

    // Double-check structured state_diff entry specifically marks redacted=true and values=None.
    let diff_records = read_zst_ndjson(&telemetry_dir.join("shadow_diffs.zst")).unwrap();
    assert!(!diff_records.is_empty());
    let first_sd = diff_records[0].req_array("state_diff").unwrap();
    let secret_entry = first_sd
        .iter()
        .find(|e| e.req_u64("word_index").unwrap() == 1)
        .expect("secret word divergence must be flagged without revealing secret value");
    assert!(secret_entry.req_bool("redacted").unwrap());
    assert_eq!(secret_entry.req_str("primary").unwrap(), REDACTED_SECRET_MARKER);
    assert_eq!(secret_entry.req_str("shadow").unwrap(), REDACTED_SECRET_MARKER);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn telemetry_bounds_enforces_hard_max_size_bytes_and_retention_secs_pruning() {
    let dir = temp_dir("telemetry_bounds");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = KernelId::new(sha256(b"tel_bounds_kid"));

    let checked = check_bytes(VAULT_PRIMARY_SPEC.as_bytes(), DEFAULTS).unwrap();
    let words = build_vault_words(1, 0, false, 0, 0);
    admit_machine_with_cost(
        &cas,
        &checked,
        VAULT_PRIMARY_SPEC.as_bytes(),
        &words,
        kid,
        CostBound::from_linear(0, 64, 0, 24, 0, 8, 0, 0),
        CostVec {
            alu: 40,
            mem: 16,
            branch: 6,
            mul_div: 0,
        },
    );

    let telemetry_dir = dir.join("telemetry");
    let manifest = CapabilityManifest::from_json(
        &parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap(),
    )
    .unwrap();

    // Hard disk cap: 3500 bytes while capturing every single replay (`Always`).
    let max_cap = 3500u64;
    let options = ServeOptions::from_config(ServeConfig {
        state_file: None,
        init_state: None,
        out_log: None,
        telemetry_dir: Some(telemetry_dir.clone()),
        allow_budget_mismatch: false,
    })
    .with_telemetry_policy(TelemetryPolicy {
        retention_secs: 3600,
        max_size_bytes: max_cap,
        replays: ReplayCapturePolicy::Always,
        sink: TelemetrySink::LocalRing,
    });

    let mut rt = ServeRuntime::load_with_options(checked, manifest, &cas, kid, options).unwrap();

    // Generate 12 distinct accepted events -> 12 distinct content-addressed replay files (> 7 KB uncapped!).
    for step in 1u64..=12 {
        let ev = parse_json(&format!(
            r#"{{"handler":"bump","args":[{step},0],"entropy_seed":{}}}"#,
            1000 + step
        ))
        .unwrap();
        let _ = rt.process_event(&ev).unwrap();
        let cur_size = telemetry_dir_size_bytes(&telemetry_dir).unwrap();
        assert!(
            cur_size <= max_cap,
            "telemetry dir size ({cur_size} B) exceeded max_size_bytes ({max_cap} B) after event {step}"
        );
    }

    // Confirm older replays were actually pruned (fewer replay files on disk than total events captured).
    let surviving_replays: Vec<_> = fs::read_dir(telemetry_dir.join("replays"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    assert!(
        surviving_replays.len() < 12,
        "expected oldest replay slices to be pruned under {max_cap} B cap, found {}",
        surviving_replays.len()
    );

    // Now test `retention_secs` TTL pruning deterministically!
    let old_run = telemetry_dir.join("runs").join("run_ancient_0.json");
    fs::write(&old_run, b"{\"run_id\":\"run_ancient_0\"}").unwrap();
    let old_replay = telemetry_dir.join("replays").join(sha256(b"ancient_replay").to_hex());
    fs::write(&old_replay, b"{\"ancient\":true}").unwrap();
    let old_time = SystemTime::now() - Duration::from_secs(7200);
    File::options()
        .write(true)
        .open(&old_run)
        .unwrap()
        .set_modified(old_time)
        .unwrap();
    File::options()
        .write(true)
        .open(&old_replay)
        .unwrap()
        .set_modified(old_time)
        .unwrap();

    let retention_policy = TelemetryPolicy {
        retention_secs: 600,
        max_size_bytes: 1024 * 1024,
        replays: ReplayCapturePolicy::Always,
        sink: TelemetrySink::LocalRing,
    };
    let report =
        enforce_telemetry_bounds(&telemetry_dir, &retention_policy, rt.run_id()).unwrap();
    assert!(
        report.pruned_expired_files >= 2,
        "expected >= 2 expired files pruned, got {report:?}"
    );
    assert!(!old_run.exists(), "expired run manifest must be pruned");
    assert!(!old_replay.exists(), "expired replay slice must be pruned");

    // Also verify future-timestamp `enforce_telemetry_bounds_at` expires remaining files!
    let future = SystemTime::now() + Duration::from_secs(3600);
    let report_future =
        enforce_telemetry_bounds_at(&telemetry_dir, &retention_policy, future, None).unwrap();
    assert!(report_future.pruned_expired_files >= 1);
    assert_eq!(report_future.remaining_bytes, 0);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn extern_postgres_and_rabbitmq_adapters_exact_commit_before_ack_and_capability_rollback() {
    let dir = temp_dir("pg_rmq_adapters");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = KernelId::new(sha256(b"pg_rmq_kid"));

    let checked = check_bytes(RMQ_PG_WORKER_SPEC.as_bytes(), DEFAULTS).unwrap();
    let words = build_rmq_pg_worker_words();
    admit_machine_with_cost(
        &cas,
        &checked,
        RMQ_PG_WORKER_SPEC.as_bytes(),
        &words,
        kid,
        CostBound::from_linear(0, 80, 0, 32, 0, 8, 0, 0),
        CostVec {
            alu: 56,
            mem: 24,
            branch: 4,
            mul_div: 0,
        },
    );

    // Part A: Full capability allowlist -> exact commit-before-ACK ordering!
    let pg_journal = dir.join("pg_journal.ndjson");
    let pg_snapshot = dir.join("pg_snapshot.json");
    let rmq_journal = dir.join("rmq_journal.ndjson");
    let shared_order_log = dir.join("shared_order.ndjson");
    let state_file = dir.join("worker_state.json");

    let full_manifest = CapabilityManifest::from_json(
        &parse_json(r#"{"allowed_effects":["pg_write","pg_commit","rmq_ack"]}"#).unwrap(),
    )
    .unwrap();

    let mut rt = ServeRuntime::load(
        checked.clone(),
        full_manifest,
        &cas,
        kid,
        ServeConfig {
            state_file: Some(state_file.clone()),
            init_state: None,
            out_log: None,
            telemetry_dir: Some(dir.join("telemetry_ok")),
            allow_budget_mismatch: false,
        },
    )
    .unwrap();

    // Verify adapter rejecting `.cas/` overlap!
    let evil_pg = PostgresAdapter::new(cas.root().join("evil_pg.ndjson"));
    assert!(
        rt.register_adapter(Box::new(evil_pg))
            .unwrap_err()
            .contains("CAS")
    );

    rt.register_adapter(Box::new(
        PostgresAdapter::new(&pg_journal)
            .with_snapshot_path(&pg_snapshot)
            .with_shared_order_log(&shared_order_log),
    ))
    .unwrap();
    rt.register_adapter(Box::new(
        RabbitMqAdapter::new(&rmq_journal).with_shared_order_log(&shared_order_log),
    ))
    .unwrap();

    let ev_ok = parse_json(r#"{"handler":"handle_msg","args":[101,555]}"#).unwrap();
    let out_ok = rt.process_event(&ev_ok).unwrap();
    assert!(matches!(
        out_ok,
        EventOutcome::Accepted {
            reply: 1,
            durable_seq: 1,
            ref effects,
        } if effects.len() == 3
    ));

    // Assert exact commit-before-ACK ordering in adapter receipts!
    let receipts = rt.last_adapter_receipts();
    assert_eq!(receipts.len(), 3);
    assert_eq!(receipts[0].adapter, "postgres");
    assert_eq!(receipts[0].port, "pg_write");
    assert_eq!(receipts[1].adapter, "postgres");
    assert_eq!(receipts[1].port, "pg_commit");
    assert_eq!(receipts[2].adapter, "rabbitmq");
    assert_eq!(receipts[2].port, "rmq_ack");
    assert!(
        receipts[0].dispatch_order < receipts[1].dispatch_order
            && receipts[1].dispatch_order < receipts[2].dispatch_order,
        "pg_write < pg_commit < rmq_ack ordering violated: {receipts:?}"
    );

    // Assert exact on-disk ordering in `shared_order.ndjson` AND committed row in `pg_snapshot.json`!
    let order_lines: Vec<_> = fs::read_to_string(&shared_order_log)
        .unwrap()
        .lines()
        .map(|l| parse_json(l).unwrap())
        .collect();
    assert_eq!(order_lines.len(), 3);
    assert_eq!(order_lines[0].req_str("port").unwrap(), "pg_write");
    assert_eq!(order_lines[1].req_str("port").unwrap(), "pg_commit");
    assert!(order_lines[1].req_bool("committed").unwrap());
    assert_eq!(order_lines[2].req_str("port").unwrap(), "rmq_ack");
    assert!(
        order_lines[1].req_u64("dispatch_order").unwrap()
            < order_lines[2].req_u64("dispatch_order").unwrap()
    );

    let snap_json = parse_json(&fs::read_to_string(&pg_snapshot).unwrap()).unwrap();
    assert_eq!(snap_json.req_object("rows").unwrap().req_u64("101").unwrap(), 555);

    // Rejected event (`payload == 0`): ZERO additional adapter writes!
    let ev_rej = parse_json(r#"{"handler":"handle_msg","args":[102,0]}"#).unwrap();
    let out_rej = rt.process_event(&ev_rej).unwrap();
    assert_eq!(out_rej, EventOutcome::Rejected { durable_seq: 1 });
    assert_eq!(rt.last_adapter_receipts().len(), 0);
    assert_eq!(
        fs::read_to_string(&shared_order_log).unwrap().lines().count(),
        3
    );

    // Part B: Capability denial on `rmq_ack` rolls back ENTIRE transaction (ZERO Postgres writes AND ZERO RabbitMQ ACKs)!
    let pg_denied_journal = dir.join("pg_denied.ndjson");
    let pg_denied_snap = dir.join("pg_denied_snap.json");
    let rmq_denied_journal = dir.join("rmq_denied.ndjson");
    let denied_state_file = dir.join("denied_state.json");

    let no_ack_manifest = CapabilityManifest::from_json(
        &parse_json(r#"{"allowed_effects":["pg_write","pg_commit"]}"#).unwrap(),
    )
    .unwrap();
    let mut rt_denied = ServeRuntime::load(
        checked,
        no_ack_manifest,
        &cas,
        kid,
        ServeConfig {
            state_file: Some(denied_state_file.clone()),
            init_state: None,
            out_log: None,
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .unwrap();
    rt_denied
        .register_adapter(Box::new(
            PostgresAdapter::new(&pg_denied_journal).with_snapshot_path(&pg_denied_snap),
        ))
        .unwrap();
    rt_denied
        .register_adapter(Box::new(RabbitMqAdapter::new(&rmq_denied_journal)))
        .unwrap();

    let out_denied = rt_denied.process_event(&ev_ok).unwrap();
    assert!(matches!(
        out_denied,
        EventOutcome::CapabilityDenied {
            ref denied_effect,
            durable_seq: 0,
            ..
        } if denied_effect == "rmq_ack"
    ));
    assert_eq!(rt_denied.state(), &[0, 0]);
    assert_eq!(rt_denied.durable_seq(), 0);
    assert_eq!(rt_denied.all_adapter_receipts().len(), 0);
    assert!(!pg_denied_journal.exists(), "pg_write/pg_commit MUST NOT fire when rmq_ack is denied");
    assert!(!pg_denied_snap.exists(), "pg snapshot MUST NOT be written on capability denial rollback");
    assert!(!rmq_denied_journal.exists(), "rmq_ack MUST NOT fire when denied");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn telemetry_dir_and_sinks_inside_cas_rejected_and_topology_binding_validated() {
    let dir = temp_dir("cas_reject_and_topology");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = KernelId::new(sha256(b"topo_cas_kid"));

    let checked = check_bytes(VAULT_PRIMARY_SPEC.as_bytes(), DEFAULTS).unwrap();
    let words = build_vault_words(1, 0, false, 0, 0);
    admit_machine_with_cost(
        &cas,
        &checked,
        VAULT_PRIMARY_SPEC.as_bytes(),
        &words,
        kid,
        CostBound::from_linear(0, 64, 0, 24, 0, 8, 0, 0),
        CostVec {
            alu: 40,
            mem: 16,
            branch: 6,
            mul_div: 0,
        },
    );

    let manifest = CapabilityManifest::from_json(
        &parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap(),
    )
    .unwrap();

    // 1. `--telemetry-dir` inside `.cas/`, equal to `.cas/`, or ancestor of `.cas/` strictly rejected!
    for bad_tdir in [
        cas.root().join("telemetry"),
        cas.root().to_path_buf(),
        dir.clone(),
    ] {
        let err = ServeRuntime::load_with_options(
            checked.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeOptions::from_config(ServeConfig {
                state_file: None,
                init_state: None,
                out_log: None,
                telemetry_dir: Some(bad_tdir.clone()),
                allow_budget_mismatch: false,
            }),
        )
        .err()
        .unwrap_or_else(|| panic!("expected CAS overlap rejection for {}", bad_tdir.display()));
        assert!(err.contains("CAS"), "got: {err}");
    }

    // 2. Remote sink files (`otlp_file:` / `prometheus_file:`) inside `.cas/` strictly rejected!
    let bad_sink_opts = ServeOptions::from_config(ServeConfig {
        state_file: None,
        init_state: None,
        out_log: None,
        telemetry_dir: Some(dir.join("valid_tel")),
        allow_budget_mismatch: false,
    })
    .with_telemetry_policy(TelemetryPolicy {
        sink: TelemetrySink::OtlpFile(cas.root().join("leak_otlp.json")),
        ..TelemetryPolicy::default()
    });
    let err_sink =
        ServeRuntime::load_with_options(checked.clone(), manifest.clone(), &cas, kid, bad_sink_opts)
            .err()
            .expect("otlp_file sink inside .cas/ must be rejected");
    assert!(err_sink.contains("CAS"), "got: {err_sink}");

    // 3. `deploy topology` placement, failure domains, and transport resolution!
    let mut replicas = BTreeMap::new();
    replicas.insert("seats".to_string(), 3);
    replicas.insert("ledger".to_string(), 5);
    let topo = TopologyBinding {
        cluster_name: "PaymentCluster".to_string(),
        nodes: 5,
        replicas,
        failure_domains: FailureDomainPolicy::DistinctZones { min_zones: 3 },
        placement: vec![
            PlacementRule {
                service: "ledger".to_string(),
                target_isa: "rv64im_zbb".to_string(),
                durable_wal: true,
                colocate_with: None,
                zone: Some("us-central1-a".to_string()),
            },
            PlacementRule {
                service: "scorer".to_string(),
                target_isa: "rv64im_rvv".to_string(),
                durable_wal: false,
                colocate_with: Some("ledger".to_string()),
                zone: None,
            },
        ],
        transport: TransportBinding {
            colocated: TransportKind::SharedMemOrFused,
            cross_node: TransportKind::QuicMtls {
                max_rtt_ms: Some(40),
            },
        },
        local_node_id: Some("node-0".to_string()),
    };
    topo.validate().unwrap();
    assert!(topo.are_colocated("scorer", "ledger"));
    assert!(!topo.are_colocated("seats", "ledger"));
    assert_eq!(
        topo.resolve_transport("scorer", "ledger"),
        TransportKind::SharedMemOrFused
    );
    assert_eq!(
        topo.resolve_transport("seats", "ledger"),
        TransportKind::QuicMtls {
            max_rtt_ms: Some(40)
        }
    );
    assert!(topo.requires_durable_wal("ledger"));
    assert!(!topo.requires_durable_wal("scorer"));

    // JSON roundtrip!
    let roundtrip = TopologyBinding::from_json(&topo.to_json()).unwrap();
    assert_eq!(roundtrip, topo);

    // Invalid topologies rejected: min_zones > nodes, and colocation cycles!
    let mut bad_zones = topo.clone();
    bad_zones.failure_domains = FailureDomainPolicy::DistinctZones { min_zones: 6 };
    assert!(bad_zones.validate().is_err());

    let mut bad_cycle = topo.clone();
    bad_cycle.placement[0].colocate_with = Some("scorer".to_string());
    assert!(bad_cycle.validate().unwrap_err().contains("cycle"));

    // Attach valid topology to `ServeRuntime` and verify it is persisted in `runs/<run_id>.json`!
    let tel_dir = dir.join("topo_tel");
    let rt = ServeRuntime::load_with_options(
        checked,
        manifest,
        &cas,
        kid,
        ServeOptions::from_config(ServeConfig {
            state_file: None,
            init_state: None,
            out_log: None,
            telemetry_dir: Some(tel_dir.clone()),
            allow_budget_mismatch: false,
        })
        .with_topology(topo.clone()),
    )
    .unwrap();
    assert_eq!(rt.topology(), Some(&topo));
    let run_path = tel_dir
        .join("runs")
        .join(format!("{}.json", rt.run_id().unwrap()));
    let run_doc = parse_json(&fs::read_to_string(&run_path).unwrap()).unwrap();
    assert_eq!(
        run_doc
            .req_object("topology")
            .unwrap()
            .req_str("cluster_name")
            .unwrap(),
        "PaymentCluster"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn loopback_tcp_adapter_and_multiword_compose_secret_source_detection() {
    let dir = temp_dir("tcp_adapter_and_compose_secret");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = KernelId::new(sha256(b"tcp_adapter_kid"));

    // 1. Non-loopback endpoint rejected by LoopbackTcpAdapter!
    assert!(LoopbackTcpAdapter::new("10.0.0.5:9000").is_err());

    // 2. Live loopback TCP adapter delivery + allow_tcp_send gating!
    let tcp_spec = r#"
        machine net_notifier {
          state durable sent : U64 = 0
          effect tcp_send(dst : U64, val : U64)
          invariant sent >= 0
          on push(dst : U64, val : U64) -> Result<U64, Reject> {
            require val > 0
            next sent = sent + 1
            emit tcp_send(dst, val)
            reply ok(sent)
          }
          budget steps <= 256
          budget effects <= 4
        }
    "#;
    let checked = check_bytes(tcp_spec.as_bytes(), DEFAULTS).unwrap();
    let mut words = vec![enc_ld(5, 10, 0), enc_sd(16, 5, 0)];
    let br_cmd = words.len();
    words.push(0);
    let br_val = words.len();
    words.push(0);
    words.push(enc_addi(5, 5, 1));
    words.push(enc_sd(16, 5, 0));
    words.push(enc_sd(17, 0, 0)); // tag = 0 (tcp_send)
    words.push(enc_sd(17, 13, 8)); // arg0 = dst
    words.push(enc_sd(17, 14, 16)); // arg1 = val
    words.push(enc_addi(10, 0, 0));
    words.push(enc_addi(11, 5, 0));
    words.push(enc_addi(12, 0, 1));
    words.push(RET);
    let rej = words.len();
    words.push(enc_addi(10, 0, 1));
    words.push(enc_addi(11, 0, 0));
    words.push(enc_addi(12, 0, 0));
    words.push(RET);
    words[br_cmd] = enc_branch(1, 12, 0, ((rej - br_cmd) * 4) as i32);
    words[br_val] = enc_branch(0, 14, 0, ((rej - br_val) * 4) as i32);

    admit_machine_with_cost(
        &cas,
        &checked,
        tcp_spec.as_bytes(),
        &words,
        kid,
        CostBound::from_linear(0, 48, 0, 16, 0, 4, 0, 0),
        CostVec {
            alu: 32,
            mem: 12,
            branch: 4,
            mul_div: 0,
        },
    );

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let peer_addr = listener.local_addr().unwrap();
    let recv_handle = thread::spawn(move || {
        let (stream, _) = listener.accept().unwrap();
        let mut reader = BufReader::new(stream);
        let mut line = String::new();
        reader.read_line(&mut line).unwrap();
        line
    });

    let allow_manifest = CapabilityManifest::from_json(
        &parse_json(r#"{"allowed_effects":["tcp_send"],"allow_tcp_send":true}"#).unwrap(),
    )
    .unwrap();
    let mut rt = ServeRuntime::load(
        checked,
        allow_manifest,
        &cas,
        kid,
        ServeConfig {
            state_file: None,
            init_state: None,
            out_log: None,
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .unwrap();
    rt.register_adapter(Box::new(
        LoopbackTcpAdapter::new(&peer_addr.to_string()).unwrap(),
    ))
    .unwrap();

    let out = rt
        .process_event(&parse_json(r#"{"handler":"push","args":[7,99]}"#).unwrap())
        .unwrap();
    assert!(matches!(out, EventOutcome::Accepted { reply: 1, .. }));
    let received_line = recv_handle.join().unwrap();
    let received_json = parse_json(received_line.trim()).unwrap();
    assert_eq!(received_json.req_str("adapter").unwrap(), "loopback_tcp");
    assert_eq!(received_json.req_str("port").unwrap(), "tcp_send");

    // 3. Multi-word `Array<U64>[2]` secret field & compose `alias.field` detection!
    let compose_v2 = r#"
        machine c_auth {
          state durable keys : Array<U64>[2]
          state durable public_cnt : U64 = 0
          invariant public_cnt >= 0
          on touch(x : U64) -> Result<U64, Reject> {
            next public_cnt = public_cnt + x
            reply ok(public_cnt)
          }
        }
        compose c_sys {
          use auth : c_auth
          expose on ping(x : U64) -> auth.touch(x)
          budget steps <= 256
        }
    "#;
    let compose_v3_src = r#"
        machine c_auth {
          state durable keys : Array<U64>[2] secret
          state durable public_cnt : U64 = 0
          on touch(x : U64 secret) -> Result<U64, Reject> {
            next public_cnt = public_cnt + x
            reply ok(public_cnt)
          }
        }
        compose c_sys {
          use auth : c_auth
          expose on ping(x : U64) -> auth.touch(x)
        }
    "#;
    let comp_checked = check_bytes(compose_v2.as_bytes(), DEFAULTS).unwrap();
    let scrubber = SecretScrubber::from_wrela_source(
        compose_v3_src,
        comp_checked.state_fields(),
        comp_checked.handlers(),
    );
    assert!(scrubber.is_secret_word(0), "auth.keys[0] must be redacted");
    assert!(scrubber.is_secret_word(1), "auth.keys[1] must be redacted");
    assert!(!scrubber.is_secret_word(2), "auth.public_cnt must remain public");
    let scrubbed_state = scrubber.scrub_state_slice(&[0xDEAD_BEEF, 0xCAFE_BABE, 42]);
    let arr = scrubbed_state.as_array().unwrap();
    assert_eq!(arr[0].as_str(), Some(REDACTED_SECRET_MARKER));
    assert_eq!(arr[1].as_str(), Some(REDACTED_SECRET_MARKER));
    assert_eq!(arr[2].as_u64(), Some(42));

    let _ = fs::remove_dir_all(&dir);
}
