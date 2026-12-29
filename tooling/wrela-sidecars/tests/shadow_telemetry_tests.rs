use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{BufRead, BufReader, Read};
use std::net::TcpListener;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, SystemTime};

use wrela_admit::cas::{
    AdmissionReceipt, AxisBound as AdmitAxisBound, CasStore, CompositionStyle,
    CostBound as AdmitCostBound, CostVec as AdmitCostVec, ReceiptBody, ReceiptKind,
    ReceiptTelemetry, classify_rv64_niche, is_zstd_bytes, maybe_decompress_zstd, zstd_compress,
};
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::json::parse_json;
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId};
use wrela_admit::sha256::{
    BehaviorId as AdmitBehaviorId, DeployId as AdmitDeployId, Digest as AdmitDigest,
    sha256 as admit_sha256,
};
use wrela_sidecars::*;
use wrela_spec::{CheckedSpec, CostBound, CostVec, Digest, check_bytes, sha256};

const fn to_admit_bound(b: CostBound) -> AdmitCostBound {
    AdmitCostBound {
        alu: AdmitAxisBound {
            lin_num: b.alu.lin_num,
            lin_den: b.alu.lin_den,
            log_mul: b.alu.log_mul,
            quad_mul: b.alu.quad_mul,
            const_val: b.alu.const_val,
        },
        mem: AdmitAxisBound {
            lin_num: b.mem.lin_num,
            lin_den: b.mem.lin_den,
            log_mul: b.mem.log_mul,
            quad_mul: b.mem.quad_mul,
            const_val: b.mem.const_val,
        },
        branch: AdmitAxisBound {
            lin_num: b.branch.lin_num,
            lin_den: b.branch.lin_den,
            log_mul: b.branch.log_mul,
            quad_mul: b.branch.quad_mul,
            const_val: b.branch.const_val,
        },
        mul_div: AdmitAxisBound {
            lin_num: b.mul_div.lin_num,
            lin_den: b.mul_div.lin_den,
            log_mul: b.mul_div.log_mul,
            quad_mul: b.mul_div.quad_mul,
            const_val: b.mul_div.const_val,
        },
    }
}

const fn to_admit_cost(c: CostVec) -> AdmitCostVec {
    AdmitCostVec {
        alu: c.alu,
        mem: c.mem,
        branch: c.branch,
        mul_div: c.mul_div,
    }
}

static SHADOW_TEST_SEQ: AtomicU64 = AtomicU64::new(0);
const DEFAULTS: &[u8] = include_bytes!("../../../wrela/defaults.wrela");

fn temp_dir(tag: &str) -> PathBuf {
    let seq = SHADOW_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("wrela_serve_v3_{tag}_{}_{seq}", std::process::id()));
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

const fn enc_lui(rd: u32, imm20: u32) -> u32 {
    ((imm20 & 0x000f_ffff) << 12) | ((rd & 0x1f) << 7) | 0x37
}

const RET: u32 = 0x0000_8067;

fn admit_machine_with_cost(
    cas: &CasStore,
    checked: &CheckedSpec,
    spec_bytes: &[u8],
    words: &[u32],
    kid: CoreKernelId,
    cost_bound: CostBound,
    rep_cost: CostVec,
) -> Digest {
    let bin_bytes = encode_program_bytes(words);
    let mut body = ReceiptBody::executable_rv64(
        ReceiptKind::AppAdmission,
        Some(AdmitBehaviorId::new(AdmitDigest(checked.behavior_id.0.0))),
        Some(AdmitDeployId::new(AdmitDigest(checked.deploy_id.0.0))),
        wrela_admit::cas::TargetDescriptor::rv64im_default(),
        admit_sha256(&bin_bytes),
        bin_bytes.len() as u64,
        checked.max_effects(),
        kid,
        TargetConeId::empty(),
        Vec::new(),
        "root".to_string(),
        true,
        Some(admit_sha256(spec_bytes)),
        None,
        None,
        None,
        Vec::new(),
        to_admit_bound(cost_bound),
        checked.size_range().0,
        checked.representative_n(),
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
    );
    body.representative_cost = to_admit_cost(rep_cost);
    let receipt = AdmissionReceipt::new(body, ReceiptTelemetry::now(1));
    let write_obj = |b: &[u8]| {
        let d = admit_sha256(b);
        wrela_admit::cas::atomic_write(&cas.object_path(d), b).unwrap();
        d
    };
    let write_head = |slot: &wrela_admit::cas::HeadSlot,
                      target: AdmitDigest,
                      prev: Option<AdmitDigest>,
                      reason: &str| {
        let rec = wrela_admit::cas::InstallRecord {
            schema_version: 1,
            kind: slot.kind(),
            slot: slot.canonical_slot_key(),
            target_digest: target,
            prev_record_digest: prev,
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            reason: reason.into(),
        };
        let rd = write_obj(&rec.to_json().to_canonical_string().into_bytes());
        wrela_admit::cas::atomic_write(
            &cas.head_path(slot),
            wrela_admit::cas::ChecksummedHead::new(&slot.canonical_slot_key(), rd)
                .to_json()
                .to_pretty_string()
                .as_bytes(),
        )
        .unwrap();
    };
    write_obj(bin_bytes.as_slice());
    write_obj(spec_bytes);
    write_obj(&receipt.body.canonical_json_bytes());
    wrela_admit::cas::atomic_write(
        &cas.receipt_path(receipt.receipt_id),
        receipt.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();
    let bid = receipt.body.behavior_id.unwrap();
    let arch_slot = wrela_admit::cas::HeadSlot::Archive(bid);
    let (prev_a, mut arch) = match cas.read_head(&arch_slot).unwrap() {
        Some(h) => {
            let t = cas
                .verify_install_chain(&arch_slot, h.record_digest)
                .unwrap()[0]
                .1
                .target_digest;
            (
                Some(h.record_digest),
                wrela_admit::cas::MapElitesArchive::from_json(
                    &cas.get_verified_json_object(t).unwrap(),
                )
                .unwrap(),
            )
        }
        None => (None, wrela_admit::cas::MapElitesArchive::new()),
    };
    arch.record(
        receipt.body.niche,
        receipt.body.to_candidate_metrics(receipt.receipt_id),
    );
    let ab = write_obj(&arch.to_json().to_canonical_string().into_bytes());
    write_head(&arch_slot, ab, prev_a, "fixture archive");
    let cand_slot = wrela_admit::cas::HeadSlot::Candidates(bid);
    let (prev_idx, mut idx) = match cas.read_candidate_index(bid).unwrap() {
        Some((rd, _, idx)) => (Some(rd), idx),
        None => (None, wrela_admit::cas::CandidateIndex::new(bid)),
    };
    let entry = receipt
        .body
        .to_candidate_index_entry(receipt.receipt_id)
        .unwrap();
    idx.insert_candidate(entry.clone());
    if idx.active_for_scope(&entry.scope_key()).is_none() {
        idx.set_active(&entry);
    }
    let ib = write_obj(&idx.to_json().to_canonical_string().into_bytes());
    write_head(&cand_slot, ib, prev_idx, "fixture candidates");
    Digest(receipt.receipt_id.0)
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
    let kid = CoreKernelId::new(admit_sha256(b"shadow_two_kid"));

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
    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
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
    rt.flush_shadows().unwrap();
    assert!(matches!(
        out1,
        EventOutcome::Accepted {
            reply: 12,
            durable_seq: 1,
            ref effects,
            ..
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
    let critic2 = diffs1[1]
        .critic_comparison
        .expect("critic must be computed");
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
    let _ = rt.flush_telemetry().unwrap();
    assert!(matches!(
        out2,
        EventOutcome::Accepted {
            reply: 18,
            durable_seq: 2,
            ref effects,
            ..
        } if effects.len() == 1 && effects[0].port == "audit" && effects[0].args == vec![18]
    ));

    let diffs2 = rt.last_shadow_diffs();
    assert_eq!(diffs2[0].shadow_id, "shadow_strict");
    assert!(!diffs2[0].decision_diff); // both ok
    assert!(diffs2[0].reply_diff); // 18 vs 17
    assert!(diffs2[0].effect_sequence_diff.diverged); // 1 effect vs 2 captured effects
    assert_eq!(diffs2[0].effect_sequence_diff.shadow_effects.len(), 2);
    assert_eq!(
        diffs2[0].effect_sequence_diff.shadow_effects[1].port,
        "notify"
    );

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
    let persisted = DurableStateFile::load_and_verify(
        &state_file,
        AdmitBehaviorId::new(AdmitDigest(primary_checked.behavior_id.0.0)),
    )
    .unwrap();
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
    assert!(
        is_zstd_bytes(&raw_metrics),
        "metrics.zst must be zstd-compressed"
    );
    let metrics_records = read_zst_ndjson(&metrics_path).unwrap();
    assert_eq!(metrics_records.len(), 1);
    assert_eq!(metrics_records[0].req_str("handler").unwrap(), "bump");
    assert_eq!(metrics_records[0].req_u64("ok_count").unwrap(), 2);
    assert_eq!(
        metrics_records[0].req_u64("outbound_effect_count").unwrap(),
        2
    );
    assert!(metrics_records[0].req_object("cost_headroom").is_ok());

    // 3. `shadow_diffs.zst` (real zstd compressed NDJSON!)
    let diffs_path = telemetry_dir.join("shadow_diffs.zst");
    let raw_diffs = fs::read(&diffs_path).unwrap();
    assert!(
        is_zstd_bytes(&raw_diffs),
        "shadow_diffs.zst must be zstd-compressed"
    );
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
    let kid = CoreKernelId::new(admit_sha256(b"secret_scrub_kid"));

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

    // 1. Test automatic typed Core #3 `CheckedSpec` detection (`state ... secret` AND `on ... secret`)
    //    while ensuring comments mentioning `secret` are NOT falsely flagged!
    let ext_annotated_source = r#"
        machine vault_primary {
          state durable count : U64 = 10 // public counter, not secret
          state durable vault_key : U64 secret = 0
          effect audit(v : U64)
          invariant count >= 0
          on bump(delta : U64, pin : U64 secret) -> Result<U64, Reject> {
            require delta > 0
            next count = count + delta
            emit audit(count)
            reply ok(count)
          }
          budget steps <= 256
          budget effects <= 4
        }
    "#;
    let sec_checked = check_bytes(ext_annotated_source.as_bytes(), DEFAULTS).unwrap();
    let auto_scrubber = SecretScrubber::from_checked_spec(&sec_checked, None);
    assert!(
        !auto_scrubber.is_secret_word(0),
        "commented count must NOT be flagged secret"
    );
    assert!(
        auto_scrubber.is_secret_word(1),
        "state durable vault_key ... secret MUST be detected"
    );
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
        &parse_json(r#"{"allowed_effects":["audit"],"allow_tcp_send":true}"#).unwrap(),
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
    .with_primary_source(ext_annotated_source)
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
    let _ = rt.flush_telemetry().unwrap();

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
    let _ = rt.flush_telemetry().unwrap();

    // Switch sink to live loopback `wrela_collector:<addr>` and process 2 more events!
    rt.set_telemetry_policy(TelemetryPolicy {
        retention_secs: 3600,
        max_size_bytes: 16 * 1024 * 1024,
        replays: ReplayCapturePolicy::Always,
        sink: TelemetrySink::WrelaCollector(collector_addr),
    })
    .unwrap();
    let _ = rt.process_event(&ev1).unwrap();
    let _ = rt.flush_telemetry().unwrap();
    let _ = rt.process_event(&ev2).unwrap();
    let _ = rt.flush_telemetry().unwrap();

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
        for (stage, bytes) in [
            ("raw", raw.as_slice()),
            ("decompressed", decompressed.as_slice()),
        ] {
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
        if path
            .parent()
            .and_then(|p| p.file_name())
            .and_then(|n| n.to_str())
            == Some("replays")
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
    assert_eq!(
        secret_entry.req_str("primary").unwrap(),
        REDACTED_SECRET_MARKER
    );
    assert_eq!(
        secret_entry.req_str("shadow").unwrap(),
        REDACTED_SECRET_MARKER
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn telemetry_bounds_enforces_hard_max_size_bytes_and_retention_secs_pruning() {
    let dir = temp_dir("telemetry_bounds");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(admit_sha256(b"tel_bounds_kid"));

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
    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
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
    let old_replay = telemetry_dir
        .join("replays")
        .join(sha256(b"ancient_replay").to_hex());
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
    let report = enforce_telemetry_bounds(&telemetry_dir, &retention_policy, rt.run_id()).unwrap();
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
    let kid = CoreKernelId::new(admit_sha256(b"pg_rmq_kid"));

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
            ..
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
    assert_eq!(
        snap_json
            .req_object("rows")
            .unwrap()
            .req_u64("101")
            .unwrap(),
        555
    );

    // Rejected event (`payload == 0`): ZERO additional adapter writes!
    let ev_rej = parse_json(r#"{"handler":"handle_msg","args":[102,0]}"#).unwrap();
    let out_rej = rt.process_event(&ev_rej).unwrap();
    assert_eq!(out_rej, EventOutcome::Rejected { durable_seq: 1 });
    assert_eq!(rt.last_adapter_receipts().len(), 0);
    assert_eq!(
        fs::read_to_string(&shared_order_log)
            .unwrap()
            .lines()
            .count(),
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
    assert!(
        !pg_denied_journal.exists(),
        "pg_write/pg_commit MUST NOT fire when rmq_ack is denied"
    );
    assert!(
        !pg_denied_snap.exists(),
        "pg snapshot MUST NOT be written on capability denial rollback"
    );
    assert!(
        !rmq_denied_journal.exists(),
        "rmq_ack MUST NOT fire when denied"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn telemetry_dir_and_sinks_inside_cas_rejected_and_topology_binding_validated() {
    let dir = temp_dir("cas_reject_and_topology");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(admit_sha256(b"topo_cas_kid"));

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

    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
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
    let err_sink = ServeRuntime::load_with_options(
        checked.clone(),
        manifest.clone(),
        &cas,
        kid,
        bad_sink_opts,
    )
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
    let kid = CoreKernelId::new(admit_sha256(b"tcp_adapter_kid"));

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
    let compose_base = r#"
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
    let compose_ext_src = r#"
        machine c_auth {
          state durable keys : Array<U64>[2] secret
          state durable public_cnt : U64 = 0
          invariant public_cnt >= 0
          on touch(x : U64 secret) -> Result<U64, Reject> {
            next keys[0] = x
            next public_cnt = public_cnt + 1
            reply ok(public_cnt)
          }
        }
        compose c_sys {
          use auth : c_auth
          expose on ping(x : U64 secret) -> auth.touch(x)
          budget steps <= 256
        }
    "#;
    let _ = compose_base;
    let comp_checked = check_bytes(compose_ext_src.as_bytes(), DEFAULTS).unwrap();
    let scrubber = SecretScrubber::from_checked_spec(&comp_checked, None);
    assert!(scrubber.is_secret_word(0), "auth.keys[0] must be redacted");
    assert!(scrubber.is_secret_word(1), "auth.keys[1] must be redacted");
    assert!(
        !scrubber.is_secret_word(2),
        "auth.public_cnt must remain public"
    );
    let scrubbed_state = scrubber.scrub_state_slice(&[0xDEAD_BEEF, 0xCAFE_BABE, 42]);
    let arr = scrubbed_state.as_array().unwrap();
    assert_eq!(arr[0].as_str(), Some(REDACTED_SECRET_MARKER));
    assert_eq!(arr[1].as_str(), Some(REDACTED_SECRET_MARKER));
    assert_eq!(arr[2].as_u64(), Some(42));
    assert!(
        scrubber.is_secret_handler_arg(0, 0),
        "child secret param `touch(x: U64 secret)` must propagate onto compose `expose on ping(x)`"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn c1_c2_c3_producer_wire_alignment_and_ttl_boundary() {
    let dir = temp_dir("c1_c2_c3_wire_align");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(admit_sha256(b"c1_c2_c3_kid"));

    let checked = check_bytes(VAULT_PRIMARY_SPEC.as_bytes(), DEFAULTS).unwrap();
    let words = build_vault_words(1, 0, false, 0, 0);
    let receipt_id = admit_machine_with_cost(
        &cas,
        &checked,
        VAULT_PRIMARY_SPEC.as_bytes(),
        &words,
        kid,
        CostBound::from_linear(0, 64, 0, 24, 0, 8, 0, 2),
        CostVec {
            alu: 40,
            mem: 16,
            branch: 6,
            mul_div: 0,
        },
    );

    let ext_src = r#"
        machine vault_primary {
          state durable count : U64 = 10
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

    let telemetry_dir = dir.join("telemetry");
    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
            .unwrap();

    let mut wire_scrubber = SecretScrubber::from_indices([1]);
    wire_scrubber.add_handler_arg(0, 1);
    let options = ServeOptions::from_config(ServeConfig {
        state_file: None,
        init_state: Some(vec![10, 0xCAFE_BABE]),
        out_log: None,
        telemetry_dir: Some(telemetry_dir.clone()),
        allow_budget_mismatch: false,
    })
    .with_primary_receipt_id(receipt_id)
    .with_primary_source(ext_src)
    .with_secret_scrubber(wire_scrubber)
    .with_telemetry_policy(TelemetryPolicy {
        retention_secs: 600,
        max_size_bytes: 16 * 1024 * 1024,
        replays: ReplayCapturePolicy::Always,
        sink: TelemetrySink::LocalRing,
    });

    let mut rt =
        ServeRuntime::load_with_options(checked.clone(), manifest, &cas, kid, options).unwrap();
    let ev = parse_json(r#"{"handler":"bump","args":[4,999999],"entropy_seed":1234}"#).unwrap();
    let out = rt.process_event(&ev).unwrap();
    assert!(matches!(out, EventOutcome::Accepted { reply: 14, .. }));
    let _ = rt.flush_telemetry().unwrap();

    // 1. Verify `runs/<run_id>.json` contains 4-axis `cost_bound` (`{alu, mem, branch, mul_div, total}`) and `timestamp_unix_secs`.
    let run_id = rt.run_id().unwrap().to_string();
    let run_doc = parse_json(
        &fs::read_to_string(telemetry_dir.join("runs").join(format!("{run_id}.json"))).unwrap(),
    )
    .unwrap();
    let cb = run_doc.req_object("cost_bound").unwrap();
    assert_eq!(cb.req_u64("alu").unwrap(), 64);
    assert_eq!(cb.req_u64("mem").unwrap(), 24);
    assert_eq!(cb.req_u64("branch").unwrap(), 8);
    assert_eq!(cb.req_u64("mul_div").unwrap(), 2);
    assert_eq!(cb.req_u64("total").unwrap(), 98);
    assert!(run_doc.req_u64("timestamp_unix_secs").unwrap() > 0);

    // 2. Verify `metrics.zst` keeps required fields AND includes bounded `latency_samples_us` / `fsync_samples_us`.
    let metrics = read_zst_ndjson(&telemetry_dir.join("metrics.zst")).unwrap();
    assert_eq!(metrics.len(), 1);
    let m0 = &metrics[0];
    assert!(m0.req_u64("timestamp_unix_secs").unwrap() > 0);
    assert_eq!(m0.req_u64("outbound_effect_count").unwrap(), 1);
    let ch = m0.req_object("cost_headroom").unwrap();
    assert!(ch.req_object("cost_vec").is_ok());
    assert_eq!(
        ch.req_object("cost_bound")
            .unwrap()
            .req_u64("total")
            .unwrap(),
        98
    );
    assert!(m0.req_u64("latency_p50_us").is_ok());
    assert!(m0.req_u64("latency_p99_us").is_ok());
    assert!(m0.req_u64("latency_max_us").is_ok());
    assert!(m0.req_u64("fsync_p50_us").is_ok());
    assert!(m0.req_u64("fsync_p99_us").is_ok());
    assert_eq!(m0.req_array("latency_samples_us").unwrap().len(), 1);
    assert_eq!(m0.req_array("fsync_samples_us").unwrap().len(), 1);

    // 3. Verify `replays/<sha256>` emits plural `events` with `recorded`, `pre_state`,
    //    `redacted_word_indices`, `redacted_arg_indices`, `spec_name`, `behavior_id`,
    //    `receipt_id`, preserves `primary_outcome`, AND omits wall-clock `timestamp_unix_secs`
    //    so identical replay slices deduplicate to the exact same content-addressed SHA-256!
    let dig = rt.last_replay_digest().unwrap();
    let slice = read_replay_slice(&telemetry_dir, dig).unwrap();
    assert_eq!(slice.req_str("spec_name").unwrap(), "vault_primary");
    assert_eq!(
        slice.req_str("behavior_id").unwrap(),
        checked.behavior_id.to_hex()
    );
    assert_eq!(slice.req_str("receipt_id").unwrap(), receipt_id.to_hex());
    assert!(
        slice.get("timestamp_unix_secs").is_none(),
        "content-addressed replay slices must omit wall-clock timestamp_unix_secs for dedup"
    );
    let pre = slice.req_array("pre_state").unwrap();
    assert_eq!(pre[0].as_u64(), Some(10));
    assert_eq!(pre[1].as_str(), Some(REDACTED_SECRET_MARKER));
    let rwi: Vec<u64> = slice
        .req_array("redacted_word_indices")
        .unwrap()
        .iter()
        .map(|v| v.as_u64().unwrap())
        .collect();
    assert_eq!(rwi, vec![1]);
    let rai: Vec<u64> = slice
        .req_array("redacted_arg_indices")
        .unwrap()
        .iter()
        .map(|v| v.as_u64().unwrap())
        .collect();
    assert_eq!(rai, vec![1]);

    let events = slice.req_array("events").unwrap();
    assert_eq!(events.len(), 1);
    assert_eq!(events[0].req_u64("cmd").unwrap(), 0);
    assert_eq!(events[0].req_str("handler").unwrap(), "bump");
    let ev_args = events[0].req_array("args").unwrap();
    assert_eq!(ev_args[0].as_u64(), Some(4));
    assert_eq!(ev_args[1].as_str(), Some(REDACTED_SECRET_MARKER));
    assert_eq!(
        events[0].get("recorded").unwrap().to_canonical_string(),
        slice.get("primary_outcome").unwrap().to_canonical_string()
    );

    // 4. Verify exact TTL boundary `age >= retention_secs` (600s).
    let ts_file = telemetry_dir
        .join("replays")
        .join(sha256(b"boundary_test").to_hex());
    let base_secs = run_doc.req_u64("timestamp_unix_secs").unwrap();
    fs::write(
        &ts_file,
        format!(r#"{{"timestamp_unix_secs":{base_secs}}}"#),
    )
    .unwrap();
    let base_time = SystemTime::UNIX_EPOCH + Duration::from_secs(base_secs);
    let policy_600 = TelemetryPolicy {
        retention_secs: 600,
        max_size_bytes: 16 * 1024 * 1024,
        replays: ReplayCapturePolicy::Always,
        sink: TelemetrySink::LocalRing,
    };
    // age == 599 < 600 => NOT expired!
    let rep_before = enforce_telemetry_bounds_at(
        &telemetry_dir,
        &policy_600,
        base_time + Duration::from_secs(599),
        Some(&run_id),
    )
    .unwrap();
    assert!(
        ts_file.exists(),
        "age == retention_secs - 1 must NOT expire"
    );
    assert_eq!(rep_before.pruned_expired_files, 0);

    // age == 600 >= 600 => EXPIRED!
    let rep_at = enforce_telemetry_bounds_at(
        &telemetry_dir,
        &policy_600,
        base_time + Duration::from_secs(600),
        Some(&run_id),
    )
    .unwrap();
    assert!(!ts_file.exists(), "age == retention_secs MUST expire");
    assert!(rep_at.pruned_expired_files >= 1);

    let _ = fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn c4_symlinked_replays_to_cas_objects_fails_closed_without_touching_cas() {
    use std::os::unix::fs::symlink;

    let dir = temp_dir("c4_symlink_cas_escape");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(admit_sha256(b"c4_symlink_kid"));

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

    let cas_objects_dir = cas.root().join("objects");
    assert!(cas_objects_dir.is_dir());
    let mut cas_snapshot_before: BTreeMap<PathBuf, Vec<u8>> = BTreeMap::new();
    let mut obj_files = Vec::new();
    collect_all_files_recursively(&cas_objects_dir, &mut obj_files);
    assert!(
        !obj_files.is_empty(),
        "CAS objects must exist before attack"
    );
    for p in &obj_files {
        cas_snapshot_before.insert(p.clone(), fs::read(p).unwrap());
    }

    // Attack 1: `<telemetry_dir>/replays` symlink -> `<cas>/objects`!
    let telemetry_dir = dir.join("evil_telemetry");
    fs::create_dir_all(&telemetry_dir).unwrap();
    symlink(&cas_objects_dir, telemetry_dir.join("replays")).unwrap();

    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
            .unwrap();

    // 1a. `ServeRuntime::load_with_options` MUST fail closed without writing to `.cas/objects/`.
    let load_err = ServeRuntime::load_with_options(
        checked.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeOptions::from_config(ServeConfig {
            state_file: None,
            init_state: None,
            out_log: None,
            telemetry_dir: Some(telemetry_dir.clone()),
            allow_budget_mismatch: false,
        }),
    )
    .err()
    .expect("ServeRuntime must refuse symlinked <telemetry_dir>/replays -> .cas/objects");
    assert!(
        load_err.contains("symlink"),
        "expected symlink rejection, got: {load_err}"
    );

    // 1b. Direct `TelemetryWriter::initialize` MUST fail closed!
    let init_err = TelemetryWriter::initialize(TelemetryInitConfig {
        dir: telemetry_dir.clone(),
        cas_root: Some(cas.root()),
        allow_collector_tcp: false,
        run_id: "run_evil_0".to_string(),
        started_unix_secs: 1_700_000_000,
        policy: TelemetryPolicy::default(),
        scrubber: SecretScrubber::new(),
        primary: PrimaryTelemetryMeta {
            spec_name: checked.name().to_string(),
            kernel_id: kid,
            behavior_id: checked.behavior_id,
            deploy_id: checked.deploy_id,
            receipt_id: sha256(b"dummy_receipt"),
            bin_digest: sha256(b"dummy_bin"),
            headroom: CostHeadroom::compute(
                CostVec::default(),
                CostBound::from_linear(0, 64, 0, 24, 0, 8, 0, 0),
                2,
                checked.budget_expr(),
            ),
        },
        shadows_meta: &[],
        topology: None,
    })
    .err()
    .expect("TelemetryWriter::initialize must refuse symlinked replays/");
    assert!(init_err.contains("symlink"), "got: {init_err}");

    // 1c. `enforce_telemetry_bounds_at` with retention=0, max_size=0 MUST fail closed
    //     WITHOUT deleting a SINGLE file in `.cas/objects/`!
    let prune_err = enforce_telemetry_bounds_at(
        &telemetry_dir,
        &TelemetryPolicy {
            retention_secs: 0,
            max_size_bytes: 0,
            replays: ReplayCapturePolicy::Always,
            sink: TelemetrySink::LocalRing,
        },
        SystemTime::now() + Duration::from_secs(3600),
        None,
    )
    .expect_err("enforce_telemetry_bounds_at must refuse symlinked replays/");
    assert!(prune_err.contains("symlink"), "got: {prune_err}");

    // 1d. `telemetry_dir_size_bytes` and `read_replay_slice` MUST refuse the symlinked dir!
    assert!(telemetry_dir_size_bytes(&telemetry_dir).is_err());
    assert!(read_replay_slice(&telemetry_dir, sha256(b"any")).is_err());

    // Attack 2: symlinked `metrics.zst` and symlinked file inside `runs/` -> `.cas/objects/<obj>`!
    let telemetry_dir2 = dir.join("evil_telemetry_file");
    fs::create_dir_all(telemetry_dir2.join("runs")).unwrap();
    let victim_obj = &obj_files[0];
    symlink(victim_obj, telemetry_dir2.join("metrics.zst")).unwrap();
    assert!(
        read_zst_ndjson(&telemetry_dir2.join("metrics.zst"))
            .unwrap_err()
            .contains("symlink")
    );
    assert!(
        enforce_telemetry_bounds_at_with_cas(
            &telemetry_dir2,
            &TelemetryPolicy {
                retention_secs: 0,
                max_size_bytes: 0,
                replays: ReplayCapturePolicy::Always,
                sink: TelemetrySink::LocalRing,
            },
            SystemTime::now() + Duration::from_secs(3600),
            None,
            Some(cas.root()),
        )
        .is_err()
    );

    let telemetry_dir3 = dir.join("evil_telemetry_run_file");
    fs::create_dir_all(telemetry_dir3.join("runs")).unwrap();
    symlink(victim_obj, telemetry_dir3.join("runs").join("old.json")).unwrap();
    assert!(
        enforce_telemetry_bounds_at_with_cas(
            &telemetry_dir3,
            &TelemetryPolicy {
                retention_secs: 0,
                max_size_bytes: 0,
                replays: ReplayCapturePolicy::Always,
                sink: TelemetrySink::LocalRing,
            },
            SystemTime::now() + Duration::from_secs(3600),
            None,
            Some(cas.root()),
        )
        .is_err()
    );

    // Assert ZERO files were written, modified, or deleted in `.cas/objects/`!
    let mut obj_files_after = Vec::new();
    collect_all_files_recursively(&cas_objects_dir, &mut obj_files_after);
    let mut cas_snapshot_after: BTreeMap<PathBuf, Vec<u8>> = BTreeMap::new();
    for p in &obj_files_after {
        cas_snapshot_after.insert(p.clone(), fs::read(p).unwrap());
    }
    assert_eq!(
        cas_snapshot_before, cas_snapshot_after,
        "TCB VIOLATION: .cas/objects/ was modified or deleted via telemetry symlink!"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn c5_hostile_unterminated_utf8_in_scrub_never_panics() {
    let checked = check_bytes(VAULT_PRIMARY_SPEC.as_bytes(), DEFAULTS).unwrap();
    let hostile_inputs = [
        "/*é",
        "/*\u{1F600}",
        "/*a*é",
        "/*",
        "/* *",
        "\"\\é",
        "\"é",
        "//é",
        "#é",
        "machine vault_primary { /*é",
        "/* café */ state durable vault_key : U64 secret = 0 /* unterminated é",
    ];
    for input in hostile_inputs {
        let s = SecretScrubber::from_checked_spec(&checked, Some(input));
        assert!(
            s.is_empty(),
            "wrela-serve must never parse raw .wrela source text at runtime"
        );
    }
}

#[test]
fn h1_m4_core3_secret_scrubbing_bypasses_all_closed() {
    let dir = temp_dir("h1_m4_secret_bypasses");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(admit_sha256(b"h1_m4_kid"));

    // 1. Typed `compose` + `expose on` + multi-line `state` + multi-line `on` + reordered `arg_map`!
    let compose_typed_ext = r#"
        machine c_auth {
          state durable
            keys : Array<U64>[2] secret
          state durable public_cnt : U64 = 0
          invariant public_cnt >= 0
          on touch(
            sec_arg : U64 secret,
            pub_arg : U64
          ) -> Result<U64, Reject> {
            next keys[0] = sec_arg
            next public_cnt = public_cnt + pub_arg
            reply ok(public_cnt)
          }
          on touch_both(
            sec_a : U64 secret,
            sec_b : U64 secret
          ) -> Result<U64, Reject> {
            next keys[0] = sec_a
            next keys[1] = sec_b
            reply ok(public_cnt)
          }
        }
        compose c_sys {
          use auth : c_auth
          expose on ping(
            pub_x : U64,
            sec_y : U64 secret
          ) -> auth.touch(sec_y, pub_x)
          expose on direct_sec(
            tok : U64 secret,
            other : U64
          ) -> auth.touch_both(other, tok)
          budget steps <= 256
        }
    "#;
    let comp_checked = check_bytes(compose_typed_ext.as_bytes(), DEFAULTS).unwrap();
    let comp_checked_scrubber = SecretScrubber::from_checked_spec(&comp_checked, None);
    assert!(comp_checked_scrubber.is_secret_word(0));
    assert!(comp_checked_scrubber.is_secret_word(1));
    assert!(!comp_checked_scrubber.is_secret_word(2));
    // Reordered `ping(pub_x, sec_y) -> auth.touch(sec_y, pub_x)` MUST scrub arg 1 (`sec_y`), NOT arg 0!
    assert!(!comp_checked_scrubber.is_secret_handler_arg(0, 0));
    assert!(comp_checked_scrubber.is_secret_handler_arg(0, 1));
    assert!(comp_checked_scrubber.is_secret_handler_arg_for(99, "ping", 1));
    // Direct `expose on direct_sec(tok : U64 secret, other : U64)` MUST scrub BOTH arg 0 (direct) AND arg 1 (`other` forwarded to `touch`'s secret arg 0)!
    assert!(comp_checked_scrubber.is_secret_handler_arg(1, 0));
    assert!(comp_checked_scrubber.is_secret_handler_arg(1, 1));

    // 2. Disjoint `ServeRunRegions` / `OpaqueSecretBlob` opacity & masking!
    let regs = ServeRunRegions::split_state(&[0xDEAD_1111, 0xBEEF_2222, 42], &[0, 1]);
    assert_eq!(regs.public_out.words(), &[42]);
    assert_eq!(regs.public_state_masked(3, &[0, 1]), vec![0, 0, 42]);
    let dbg_blob = format!("{:?}", regs.secret_state);
    assert!(!dbg_blob.contains("DEAD") && !dbg_blob.contains("BEEF"));

    // 3. `ServeRuntime::load` (primary_source: None!) auto-populates ABI secrecy strictly from
    //    typed `CheckedSpec` (`PUBLIC_OUT_BASE` / `SECRET_STATE_BASE`) without source parsing!
    const CAS_AUTO_SPEC: &str = r#"
        machine cas_auto_vault {
          state durable count : U64 = 10
          state durable secret_token : U64 secret = 0
          effect audit(v : U64)
          invariant count >= 0
          on bump(delta : U64, pin : U64 secret) -> Result<U64, Reject> {
            require delta > 0
            next count = count + delta
            emit audit(count)
            reply ok(count)
          }
          budget steps <= 256
          budget effects <= 4
        }
    "#;
    let cas_auto_checked = check_bytes(CAS_AUTO_SPEC.as_bytes(), DEFAULTS).unwrap();
    let cas_auto_words = vec![
        enc_lui(25, (PUBLIC_OUT_BASE >> 12) as u32),
        enc_lui(26, (SECRET_STATE_BASE >> 12) as u32),
        enc_ld(5, 10, 0),   // count
        enc_ld(6, 10, 8),   // secret_token
        enc_add(5, 5, 13),  // count += delta
        enc_sd(25, 5, 0),   // PUBLIC_OUT_BASE[0] = count
        enc_sd(26, 6, 0),   // SECRET_STATE_BASE[0] = secret_token
        enc_sd(17, 0, 0),   // eff0.tag = 0
        enc_sd(17, 5, 8),   // eff0.arg0 = count
        enc_addi(10, 0, 0), // status = 0
        enc_addi(11, 5, 0), // reply = count
        enc_addi(12, 0, 1), // effect_count = 1
        RET,
    ];
    admit_machine_with_cost(
        &cas,
        &cas_auto_checked,
        CAS_AUTO_SPEC.as_bytes(),
        &cas_auto_words,
        kid,
        CostBound::from_linear(0, 64, 0, 24, 0, 8, 0, 0),
        CostVec {
            alu: 40,
            mem: 16,
            branch: 6,
            mul_div: 0,
        },
    );

    let auto_tel_dir = dir.join("auto_cas_tel");
    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
            .unwrap();
    let mut rt_auto = ServeRuntime::load_with_options(
        cas_auto_checked.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeOptions::from_config(ServeConfig {
            state_file: None,
            init_state: Some(vec![10, 0xCAFE_1234_5678]),
            out_log: None,
            telemetry_dir: Some(auto_tel_dir.clone()),
            allow_budget_mismatch: false,
        })
        .with_telemetry_policy(TelemetryPolicy {
            replays: ReplayCapturePolicy::Always,
            ..TelemetryPolicy::default()
        }),
    )
    .unwrap();
    assert!(
        rt_auto.secret_scrubber().is_secret_word(1),
        "typed secret state field `secret_token` must be auto-marked secret on ServeRuntime::load"
    );
    assert!(
        rt_auto.secret_scrubber().is_secret_handler_arg(0, 1),
        "typed secret handler param `pin` must be auto-detected when primary_source is None"
    );
    let _ = rt_auto
        .process_event(&parse_json(r#"{"handler":"bump","args":[2,777888999]}"#).unwrap())
        .unwrap();
    let auto_slice =
        read_replay_slice(&auto_tel_dir, rt_auto.last_replay_digest().unwrap()).unwrap();
    assert_eq!(
        auto_slice.req_array("pre_state").unwrap()[1].as_str(),
        Some(REDACTED_SECRET_MARKER)
    );
    assert_eq!(
        auto_slice.req_array("events").unwrap()[0]
            .req_array("args")
            .unwrap()[1]
            .as_str(),
        Some(REDACTED_SECRET_MARKER)
    );
    // ServeSummary::to_json automatically scrubs secret words in final_state!
    let sum_json = rt_auto.summary().to_json(None);
    assert_eq!(
        sum_json.req_array("final_state").unwrap()[1].as_str(),
        Some(REDACTED_SECRET_MARKER)
    );

    // 4. Shadow with DIFFERENT `cmd_id` for handler `"bump"` (cmd_id=1 vs primary cmd_id=0)
    //    AND shadow has typed secret field `auth_pin` at word 1 while primary has public `slot_b`!
    const PRIM_PUBLIC_SPEC: &str = r#"
        machine prim_public {
          state durable count : U64 = 10
          state durable slot_b : U64 = 0
          effect audit(v : U64)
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
    const SHADOW_SHIFTED_CMD_SPEC: &str = r#"
        machine shadow_shifted {
          state durable count : U64 = 10
          state durable auth_pin : U64 secret = 0
          effect audit(v : U64)
          invariant count >= 0
          on noop(x : U64) -> Result<U64, Reject> {
            require x > 0
            reply ok(count)
          }
          on bump(delta : U64, pin : U64 secret) -> Result<U64, Reject> {
            require delta > 0
            next count = count + delta
            emit audit(count)
            reply ok(count)
          }
          budget steps <= 256
          budget effects <= 4
        }
    "#;
    let prim_pub_checked = check_bytes(PRIM_PUBLIC_SPEC.as_bytes(), DEFAULTS).unwrap();
    let shad_shift_checked = check_bytes(SHADOW_SHIFTED_CMD_SPEC.as_bytes(), DEFAULTS).unwrap();
    assert_eq!(prim_pub_checked.handlers()[0].cmd_id, 0);
    assert_eq!(shad_shift_checked.handlers()[1].name, "bump");
    assert_eq!(shad_shift_checked.handlers()[1].cmd_id, 1);

    // Primary binary handles cmd=0; Shadow binary handles cmd=1 (writes count -> PUBLIC_OUT_BASE, auth_pin -> SECRET_STATE_BASE).
    let prim_words = build_vault_words(1, 0, false, 0, 0);
    let mut shad_words = vec![
        enc_lui(25, (PUBLIC_OUT_BASE >> 12) as u32),
        enc_lui(26, (SECRET_STATE_BASE >> 12) as u32),
        enc_ld(5, 10, 0),
        enc_ld(6, 10, 8),
        enc_sd(25, 5, 0),
        enc_sd(26, 6, 0),
        enc_addi(7, 0, 1), // expect cmd == 1
    ];
    let br_cmd = shad_words.len();
    shad_words.push(0); // bne a2, t2, reject
    shad_words.push(enc_add(5, 5, 13));
    shad_words.push(enc_addi(6, 6, 5)); // mutate word 1 (`auth_pin`) so state_diff triggers!
    shad_words.push(enc_sd(25, 5, 0));
    shad_words.push(enc_sd(26, 6, 0));
    shad_words.push(enc_sd(17, 0, 0));
    shad_words.push(enc_sd(17, 5, 8));
    shad_words.push(enc_addi(10, 0, 0));
    shad_words.push(enc_addi(11, 5, 0));
    shad_words.push(enc_addi(12, 0, 1));
    shad_words.push(RET);
    let rej_idx = shad_words.len();
    shad_words.push(enc_addi(10, 0, 1));
    shad_words.push(enc_addi(11, 0, 0));
    shad_words.push(enc_addi(12, 0, 0));
    shad_words.push(RET);
    shad_words[br_cmd] = enc_branch(1, 12, 7, ((rej_idx - br_cmd) * 4) as i32);

    admit_machine_with_cost(
        &cas,
        &prim_pub_checked,
        PRIM_PUBLIC_SPEC.as_bytes(),
        &prim_words,
        kid,
        CostBound::from_linear(0, 64, 0, 24, 0, 8, 0, 0),
        CostVec {
            alu: 40,
            mem: 16,
            branch: 6,
            mul_div: 0,
        },
    );
    admit_machine_with_cost(
        &cas,
        &shad_shift_checked,
        SHADOW_SHIFTED_CMD_SPEC.as_bytes(),
        &shad_words,
        kid,
        CostBound::from_linear(0, 64, 0, 24, 0, 8, 0, 0),
        CostVec {
            alu: 40,
            mem: 16,
            branch: 6,
            mul_div: 0,
        },
    );

    let shift_tel = dir.join("shift_tel");
    let mut rt_shift = ServeRuntime::load_with_options(
        prim_pub_checked,
        manifest,
        &cas,
        kid,
        ServeOptions::from_config(ServeConfig {
            state_file: None,
            init_state: Some(vec![10, 111_222]),
            out_log: None,
            telemetry_dir: Some(shift_tel.clone()),
            allow_budget_mismatch: false,
        })
        .with_telemetry_policy(TelemetryPolicy {
            replays: ReplayCapturePolicy::Always,
            ..TelemetryPolicy::default()
        })
        .with_shadow(
            ShadowTarget::new(shad_shift_checked)
                .with_id("shadow_shifted_cmd")
                .with_init_state(vec![10, 333_444]),
        ),
    )
    .unwrap();

    let _ = rt_shift
        .process_event(&parse_json(r#"{"handler":"bump","args":[3,555666777]}"#).unwrap())
        .unwrap();
    rt_shift.flush_shadows().unwrap();

    // State diff MUST redact word 1 even though Primary calls it public `slot_b` (Shadow calls it `auth_pin`)!
    let diffs = rt_shift.last_shadow_diffs();
    assert_eq!(diffs.len(), 1);
    let wd1 = diffs[0]
        .state_diff
        .iter()
        .find(|d| d.word_index == 1)
        .expect("word 1 divergence must be recorded");
    assert!(
        wd1.redacted,
        "shadow secret field at word 1 must force redaction"
    );
    assert_eq!(wd1.primary_value, None);
    assert_eq!(wd1.shadow_value, None);

    // Replay slice MUST scrub `args[1]` by handler name `"bump"` even though Primary cmd_id=0 != Shadow cmd_id=1!
    let shift_slice =
        read_replay_slice(&shift_tel, rt_shift.last_replay_digest().unwrap()).unwrap();
    let shift_str = shift_slice.to_canonical_string();
    assert!(
        !shift_str.contains("555666777"),
        "secret handler arg from shadow with shifted cmd_id leaked into replay slice!"
    );
    assert_eq!(
        shift_slice.req_array("events").unwrap()[0]
            .req_array("args")
            .unwrap()[1]
            .as_str(),
        Some(REDACTED_SECRET_MARKER)
    );
    let shift_rai: Vec<u64> = shift_slice
        .req_array("redacted_arg_indices")
        .unwrap()
        .iter()
        .map(|v| v.as_u64().unwrap())
        .collect();
    assert_eq!(shift_rai, vec![1]);

    // 5. `validate_field_type_bounds` redacts raw secret values in error messages!
    const BOOL_BITSET_SECRET_SPEC: &str = r#"
        machine typed_secret_bounds {
          state durable secret_flag : Bool secret = false
          state durable token_bits : Bitset<4> secret = 0
          state durable public_flag : Bool = false
          invariant public_flag == false || public_flag == true
          on noop() -> Result<U64, Reject> {
            reply ok(0)
          }
          budget steps <= 64
          budget effects <= 1
        }
    "#;
    let typed_checked = check_bytes(BOOL_BITSET_SECRET_SPEC.as_bytes(), DEFAULTS).unwrap();
    let typed_scrubber = SecretScrubber::from_checked_spec(&typed_checked, None);
    // Secret Bool (`secret_flag`) with invalid value 0x1337_9999 -> MUST NOT print raw value!
    let err_bool = validate_state_domain_with_scrubber(
        &typed_checked.lowered,
        &[987_654_321, 0, 0],
        &typed_scrubber,
    )
    .unwrap_err();
    assert!(err_bool.contains(REDACTED_SECRET_MARKER), "got: {err_bool}");
    assert!(
        !err_bool.contains("987654321"),
        "raw secret Bool leaked: {err_bool}"
    );

    // Secret Bitset<4> (`token_bits`, word idx 1) with invalid value 0xBEEF -> MUST NOT print hex value!
    let err_bs = validate_state_domain_with_scrubber(
        &typed_checked.lowered,
        &[0, 0xBEEF, 0],
        &typed_scrubber,
    )
    .unwrap_err();
    assert!(err_bs.contains(REDACTED_SECRET_MARKER), "got: {err_bs}");
    assert!(
        !err_bs.to_ascii_lowercase().contains("beef"),
        "raw secret Bitset leaked: {err_bs}"
    );

    // Public Bool (`public_flag`) still shows diagnostic value.
    let err_pub =
        validate_state_domain_with_scrubber(&typed_checked.lowered, &[0, 0, 77], &typed_scrubber)
            .unwrap_err();
    assert!(err_pub.contains("77"), "got: {err_pub}");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn h3_no_resurrection_after_ring_trim_record_ttl_and_sink_overlap() {
    let dir = temp_dir("h3_no_resurrection_and_ttl");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(admit_sha256(b"h3_kid"));

    let primary_checked = check_bytes(VAULT_PRIMARY_SPEC.as_bytes(), DEFAULTS).unwrap();
    let shadow_checked = check_bytes(VAULT_SHADOW_STRICT_SPEC.as_bytes(), DEFAULTS).unwrap();

    let primary_words = build_vault_words(1, 0, false, 0, 0);
    let shadow_words = build_vault_words(5, 1, true, 0, 0);

    admit_machine_with_cost(
        &cas,
        &primary_checked,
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
    admit_machine_with_cost(
        &cas,
        &shadow_checked,
        VAULT_SHADOW_STRICT_SPEC.as_bytes(),
        &shadow_words,
        kid,
        CostBound::from_linear(0, 72, 0, 28, 0, 10, 0, 0),
        CostVec {
            alu: 52,
            mem: 22,
            branch: 6,
            mul_div: 0,
        },
    );

    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
            .unwrap();

    // 1. Reject remote file sinks (`otlp_file`, `prometheus_file`) overlapping `--telemetry-dir`!
    let tel_overlap = dir.join("tel_overlap");
    for bad_sink in [
        TelemetrySink::OtlpFile(tel_overlap.join("otlp.json")),
        TelemetrySink::PrometheusFile(tel_overlap.join("runs").join("metrics.prom")),
    ] {
        let err = ServeRuntime::load_with_options(
            primary_checked.clone(),
            manifest.clone(),
            &cas,
            kid,
            ServeOptions::from_config(ServeConfig {
                state_file: None,
                init_state: None,
                out_log: None,
                telemetry_dir: Some(tel_overlap.clone()),
                allow_budget_mismatch: false,
            })
            .with_telemetry_policy(TelemetryPolicy {
                sink: bad_sink,
                ..TelemetryPolicy::default()
            }),
        )
        .err()
        .expect("sink overlapping --telemetry-dir must be rejected");
        assert!(err.contains("telemetry-dir"), "got: {err}");
    }

    // 2. No resurrection after Stage 3 ring-trim of `shadow_diffs.zst`!
    let tel_trim = dir.join("tel_trim");
    let mut rt = ServeRuntime::load_with_options(
        primary_checked.clone(),
        manifest.clone(),
        &cas,
        kid,
        ServeOptions::from_config(ServeConfig {
            state_file: None,
            init_state: None,
            out_log: None,
            telemetry_dir: Some(tel_trim.clone()),
            allow_budget_mismatch: false,
        })
        .with_telemetry_policy(TelemetryPolicy {
            retention_secs: 3600,
            max_size_bytes: 16 * 1024 * 1024,
            replays: ReplayCapturePolicy::Never,
            sink: TelemetrySink::LocalRing,
        })
        .with_shadow(ShadowTarget::new(shadow_checked).with_id("shad_trim")),
    )
    .unwrap();

    // Emit 25 divergent events so `shadow_diffs.zst` grows well beyond 1 record.
    for step in 1u64..=25 {
        let ev = parse_json(&format!(r#"{{"handler":"bump","args":[{step},0]}}"#)).unwrap();
        let _ = rt.process_event(&ev).unwrap();
    }
    let _ = rt.flush_telemetry().unwrap();
    let diffs_path = tel_trim.join("shadow_diffs.zst");
    let before_trim_recs = read_zst_ndjson(&diffs_path).unwrap();
    assert_eq!(before_trim_recs.len(), 25);

    // Tighten cap so Stage 3 ring-trims `shadow_diffs.zst` (leaving fewer than 25 records while keeping > 0).
    let run_manifest_size = fs::metadata(
        tel_trim
            .join("runs")
            .join(format!("{}.json", rt.run_id().unwrap())),
    )
    .unwrap()
    .len();
    let metrics_size = fs::metadata(tel_trim.join("metrics.zst")).unwrap().len();
    let events_size = fs::metadata(tel_trim.join("events.zst"))
        .map(|m| m.len())
        .unwrap_or(0);
    let diffs_size = fs::metadata(&diffs_path).unwrap().len();
    assert!(diffs_size > 200);
    // Pick a tight budget that leaves room for run manifest + metrics + events + roughly 2/3 of diffs.
    let tight_cap = run_manifest_size + metrics_size + events_size + (diffs_size * 2 / 3);
    rt.set_telemetry_policy(TelemetryPolicy {
        retention_secs: 3600,
        max_size_bytes: tight_cap,
        replays: ReplayCapturePolicy::Never,
        sink: TelemetrySink::LocalRing,
    })
    .unwrap();
    let _ = rt.flush_telemetry().unwrap().unwrap();

    let after_trim_recs = read_zst_ndjson(&diffs_path).unwrap();
    assert!(
        after_trim_recs.len() < 25,
        "expected Stage 3 ring-trim to drop oldest shadow diffs (remaining={})",
        after_trim_recs.len()
    );
    let min_surviving_seq = after_trim_recs
        .first()
        .map(|r| r.req_u64("event_seq").unwrap());

    // Now RAISE `max_size_bytes` to 16 MiB and process 1 more event -> pruned old diffs MUST NEVER resurrect!
    rt.set_telemetry_policy(TelemetryPolicy {
        retention_secs: 3600,
        max_size_bytes: 16 * 1024 * 1024,
        replays: ReplayCapturePolicy::Never,
        sink: TelemetrySink::LocalRing,
    })
    .unwrap();
    let _ = rt
        .process_event(&parse_json(r#"{"handler":"bump","args":[26,0]}"#).unwrap())
        .unwrap();
    let _ = rt.flush_telemetry().unwrap();

    let post_flush_recs = read_zst_ndjson(&diffs_path).unwrap();
    assert_eq!(
        post_flush_recs.len(),
        after_trim_recs.len() + 1,
        "pruned shadow diff records resurrected after flush!"
    );
    let seqs: Vec<u64> = post_flush_recs
        .iter()
        .map(|r| r.req_u64("event_seq").unwrap())
        .collect();
    assert!(
        !seqs.contains(&1),
        "pruned event_seq=1 must NEVER resurrect!"
    );
    if let Some(min_seq) = min_surviving_seq {
        assert_eq!(seqs[0], min_seq);
    }
    assert_eq!(*seqs.last().unwrap(), 26);

    // 3. Record-level TTL filtering (`age >= retention_secs`) inside `TelemetryWriter::flush_at`!
    let tel_ttl = dir.join("tel_record_ttl");
    fs::create_dir_all(&tel_ttl).unwrap();
    let now_secs = 2_000_000_000u64;
    let now_time = SystemTime::UNIX_EPOCH + Duration::from_secs(now_secs);
    let expired_ts = now_secs - 600; // age == retention_secs (600) => EXPIRED!
    let fresh_ts = now_secs - 100; // age == 100 < 600 => SURVIVES!
    let seed_diffs = format!(
        "{{\"run_id\":\"old\",\"event_seq\":1,\"timestamp_unix_secs\":{expired_ts}}}\n\
         {{\"run_id\":\"old\",\"event_seq\":2,\"timestamp_unix_secs\":{fresh_ts}}}\n"
    );
    fs::write(
        tel_ttl.join("shadow_diffs.zst"),
        zstd_compress(seed_diffs.as_bytes()).unwrap(),
    )
    .unwrap();
    let seed_metrics = format!(
        "{{\"run_id\":\"old\",\"handler\":\"bump\",\"timestamp_unix_secs\":{expired_ts}}}\n\
         {{\"run_id\":\"old\",\"handler\":\"bump\",\"timestamp_unix_secs\":{fresh_ts}}}\n"
    );
    fs::write(
        tel_ttl.join("metrics.zst"),
        zstd_compress(seed_metrics.as_bytes()).unwrap(),
    )
    .unwrap();

    let mut writer = TelemetryWriter::initialize(TelemetryInitConfig {
        dir: tel_ttl.clone(),
        cas_root: Some(cas.root()),
        allow_collector_tcp: false,
        run_id: "run_ttl_check".to_string(),
        started_unix_secs: now_secs - 50,
        policy: TelemetryPolicy {
            retention_secs: 600,
            max_size_bytes: 16 * 1024 * 1024,
            replays: ReplayCapturePolicy::Never,
            sink: TelemetrySink::LocalRing,
        },
        scrubber: SecretScrubber::new(),
        primary: PrimaryTelemetryMeta {
            spec_name: primary_checked.name().to_string(),
            kernel_id: kid,
            behavior_id: primary_checked.behavior_id,
            deploy_id: primary_checked.deploy_id,
            receipt_id: sha256(b"ttl_receipt"),
            bin_digest: sha256(b"ttl_bin"),
            headroom: CostHeadroom::compute(
                CostVec::default(),
                CostBound::from_linear(0, 64, 0, 24, 0, 8, 0, 0),
                2,
                primary_checked.budget_expr(),
            ),
        },
        shadows_meta: &[],
        topology: None,
    })
    .unwrap();

    let _ = writer.flush_at(now_time).unwrap();
    let kept_diffs = read_zst_ndjson(&tel_ttl.join("shadow_diffs.zst")).unwrap();
    assert_eq!(kept_diffs.len(), 1);
    assert_eq!(kept_diffs[0].req_u64("event_seq").unwrap(), 2);

    let kept_metrics = read_zst_ndjson(&tel_ttl.join("metrics.zst")).unwrap();
    assert_eq!(kept_metrics.len(), 1);
    assert_eq!(
        kept_metrics[0].req_u64("timestamp_unix_secs").unwrap(),
        fresh_ts
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn m3_l3_corrupt_zst_error_collector_cap_gate_prom_escape_and_hardening() {
    let dir = temp_dir("m3_l3_hardening");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(admit_sha256(b"m3_l3_kid"));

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

    let manifest_no_tcp = CapabilityManifest::from_json(
        &parse_json(r#"{"allowed_effects":["audit"],"allow_tcp_send":false}"#).unwrap(),
    )
    .unwrap();
    let manifest_with_tcp = CapabilityManifest::from_json(
        &parse_json(r#"{"allowed_effects":["audit"],"allow_tcp_send":true}"#).unwrap(),
    )
    .unwrap();

    // 1. M3: Corrupted `metrics.zst` MUST propagate error and NEVER be silently overwritten!
    let corrupt_tel = dir.join("corrupt_metrics_tel");
    fs::create_dir_all(&corrupt_tel).unwrap();
    let corrupt_bytes = b"\x28\xb5\x2f\xfdCORRUPT_ZSTD_PAYLOAD".to_vec();
    fs::write(corrupt_tel.join("metrics.zst"), &corrupt_bytes).unwrap();

    let corrupt_err = ServeRuntime::load_with_options(
        checked.clone(),
        manifest_no_tcp.clone(),
        &cas,
        kid,
        ServeOptions::from_config(ServeConfig {
            state_file: None,
            init_state: None,
            out_log: None,
            telemetry_dir: Some(corrupt_tel.clone()),
            allow_budget_mismatch: false,
        }),
    )
    .err()
    .expect("corrupted metrics.zst MUST fail closed on initialize");
    assert!(
        corrupt_err.contains("decompress") || corrupt_err.contains("metrics.zst"),
        "got: {corrupt_err}"
    );
    assert_eq!(
        fs::read(corrupt_tel.join("metrics.zst")).unwrap(),
        corrupt_bytes,
        "corrupted metrics.zst must NOT be overwritten"
    );

    // Also test malformed NDJSON in `shadow_diffs.zst`!
    let corrupt_diffs_tel = dir.join("corrupt_diffs_tel");
    fs::create_dir_all(&corrupt_diffs_tel).unwrap();
    fs::write(
        corrupt_diffs_tel.join("shadow_diffs.zst"),
        b"{not valid json\n",
    )
    .unwrap();
    assert!(
        ServeRuntime::load_with_options(
            checked.clone(),
            manifest_no_tcp.clone(),
            &cas,
            kid,
            ServeOptions::from_config(ServeConfig {
                state_file: None,
                init_state: None,
                out_log: None,
                telemetry_dir: Some(corrupt_diffs_tel),
                allow_budget_mismatch: false,
            }),
        )
        .is_err()
    );

    // 2. M3: Collector capability gate (`allow_tcp_send` AND loopback-only)!
    let loop_collector: std::net::SocketAddr = "127.0.0.1:19876".parse().unwrap();
    let remote_collector: std::net::SocketAddr = "10.0.0.5:19876".parse().unwrap();

    // 2a. `allow_tcp_send: false` MUST refuse loopback `WrelaCollector` on load AND set_telemetry_policy!
    let cap_err = ServeRuntime::load_with_options(
        checked.clone(),
        manifest_no_tcp.clone(),
        &cas,
        kid,
        ServeOptions::from_config(ServeConfig {
            state_file: None,
            init_state: None,
            out_log: None,
            telemetry_dir: Some(dir.join("tel_cap_denied")),
            allow_budget_mismatch: false,
        })
        .with_telemetry_policy(TelemetryPolicy {
            sink: TelemetrySink::WrelaCollector(loop_collector),
            ..TelemetryPolicy::default()
        }),
    )
    .err()
    .expect("WrelaCollector MUST be refused when allow_tcp_send=false");
    assert!(cap_err.contains("allow_tcp_send"), "got: {cap_err}");

    let mut rt_no_tcp = ServeRuntime::load_with_options(
        checked.clone(),
        manifest_no_tcp,
        &cas,
        kid,
        ServeOptions::from_config(ServeConfig {
            state_file: None,
            init_state: None,
            out_log: None,
            telemetry_dir: Some(dir.join("tel_cap_denied_2")),
            allow_budget_mismatch: false,
        }),
    )
    .unwrap();
    let set_err = rt_no_tcp
        .set_telemetry_policy(TelemetryPolicy {
            sink: TelemetrySink::WrelaCollector(loop_collector),
            ..TelemetryPolicy::default()
        })
        .unwrap_err();
    assert!(set_err.contains("allow_tcp_send"), "got: {set_err}");

    // 2b. Even with `allow_tcp_send: true`, non-loopback `WrelaCollector` MUST be refused!
    let non_loop_err = ServeRuntime::load_with_options(
        checked.clone(),
        manifest_with_tcp.clone(),
        &cas,
        kid,
        ServeOptions::from_config(ServeConfig {
            state_file: None,
            init_state: None,
            out_log: None,
            telemetry_dir: Some(dir.join("tel_non_loop")),
            allow_budget_mismatch: false,
        })
        .with_telemetry_policy(TelemetryPolicy {
            sink: TelemetrySink::WrelaCollector(remote_collector),
            ..TelemetryPolicy::default()
        }),
    )
    .err()
    .expect("non-loopback WrelaCollector MUST be refused");
    assert!(non_loop_err.contains("loopback"), "got: {non_loop_err}");

    // 3. M3: `prom_escape` escapes `\`, `"`, `\n`, `\r`!
    assert_eq!(prom_escape("a\\b\"c\nd\re"), "a\\\\b\\\"c\\nd\\re");

    // 4. L3: `extract_durable_words` bounds-checks short slices without panicking!
    assert_eq!(
        extract_durable_words(&[], checked.state_fields()),
        Vec::<u64>::new()
    );
    assert_eq!(
        extract_durable_words(&[42], checked.state_fields()),
        vec![42]
    );

    // 5. L3: Phase-2 eviction NEVER whole-file deletes `metrics.zst`/`shadow_diffs.zst` when
    //    `protected_run_id` is `None` (Stage 3 ring-trims them so surviving suffix remains!).
    let tel_p2 = dir.join("tel_phase2_zst");
    fs::create_dir_all(&tel_p2).unwrap();
    let now_secs = SystemTime::now()
        .duration_since(SystemTime::UNIX_EPOCH)
        .unwrap()
        .as_secs();
    let mut big_ndjson = String::new();
    for i in 0..40u64 {
        big_ndjson.push_str(&format!(
            "{{\"run_id\":\"r\",\"event_seq\":{i},\"timestamp_unix_secs\":{now_secs},\"payload\":\"{:0>64}\"}}\n",
            i
        ));
    }
    let zst_bytes = zstd_compress(big_ndjson.as_bytes()).unwrap();
    let orig_len = zst_bytes.len() as u64;
    fs::write(tel_p2.join("shadow_diffs.zst"), &zst_bytes).unwrap();
    // Cap is strictly smaller than `orig_len` but large enough for a non-empty trimmed suffix!
    let cap_for_suffix = (orig_len * 3) / 4;
    let p2_rep = enforce_telemetry_bounds(
        &tel_p2,
        &TelemetryPolicy {
            retention_secs: 3600,
            max_size_bytes: cap_for_suffix,
            replays: ReplayCapturePolicy::Never,
            sink: TelemetrySink::LocalRing,
        },
        None,
    )
    .unwrap();
    assert!(p2_rep.within_cap);
    let trimmed_recs = read_zst_ndjson(&tel_p2.join("shadow_diffs.zst")).unwrap();
    assert!(
        !trimmed_recs.is_empty() && trimmed_recs.len() < 40,
        "expected Stage 3 ring-trim to retain newest suffix rather than Stage 2 whole-file deleting (kept={})",
        trimmed_recs.len()
    );
    assert_eq!(
        trimmed_recs.last().unwrap().req_u64("event_seq").unwrap(),
        39
    );

    // 6. L3: `ServeSummary::to_json_scrubbed(&scrubber)` redacts secret words cleanly!
    let rt_sum = ServeRuntime::load_with_options(
        checked,
        manifest_with_tcp,
        &cas,
        kid,
        ServeOptions::from_config(ServeConfig {
            state_file: None,
            init_state: Some(vec![10, 0xDEAD_BEEF]),
            out_log: None,
            telemetry_dir: None,
            allow_budget_mismatch: false,
        }),
    )
    .unwrap();
    let summary = rt_sum.summary();
    let unredacted = summary.to_json(None);
    assert_eq!(
        unredacted.req_array("final_state").unwrap()[1].as_u64(),
        Some(0xDEAD_BEEF)
    );
    let scrubbed = summary.to_json_scrubbed(&SecretScrubber::from_indices([1]));
    assert_eq!(
        scrubbed.req_array("final_state").unwrap()[1].as_str(),
        Some(REDACTED_SECRET_MARKER)
    );
    assert_eq!(
        scrubbed.req_array("final_state").unwrap()[0].as_u64(),
        Some(10)
    );

    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// Audit Closure Regression Tests (Items 7, 8, 9, 10)
// ===========================================================================

#[test]
fn async_shadows_restart_sync_capability_denied_replay_digest_and_dedup() {
    let dir = temp_dir("async_shadow_sync_dedup");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(admit_sha256(b"async_shadow_kid"));

    let primary_checked = check_bytes(VAULT_PRIMARY_SPEC.as_bytes(), DEFAULTS).unwrap();
    let shadow_checked = check_bytes(VAULT_SHADOW_STRICT_SPEC.as_bytes(), DEFAULTS).unwrap();
    let primary_words = build_vault_words(1, 0, false, 0, 0);
    let shadow_words = build_vault_words(5, 1, true, 0, 0);

    admit_machine_with_cost(
        &cas,
        &primary_checked,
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
    admit_machine_with_cost(
        &cas,
        &shadow_checked,
        VAULT_SHADOW_STRICT_SPEC.as_bytes(),
        &shadow_words,
        kid,
        CostBound::from_linear(0, 72, 0, 28, 0, 10, 0, 0),
        CostVec {
            alu: 52,
            mem: 22,
            branch: 6,
            mul_div: 0,
        },
    );

    let state_file = dir.join("vault.state.json");
    let tel_dir = dir.join("telemetry");
    let manifest_ok =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
            .unwrap();

    // 1. Run 2 events -> `flush_telemetry()` writes replay slice BEFORE `shadow_diffs.zst` so
    //    `shadow_diffs.zst` carries REAL non-empty `replay_digest` AND persists `<state_file>.shadows.json`!
    {
        let mut rt = ServeRuntime::load_with_options(
            primary_checked.clone(),
            manifest_ok.clone(),
            &cas,
            kid,
            ServeOptions::from_config(ServeConfig {
                state_file: Some(state_file.clone()),
                init_state: None,
                out_log: None,
                telemetry_dir: Some(tel_dir.clone()),
                allow_budget_mismatch: false,
            })
            .with_telemetry_policy(TelemetryPolicy {
                replays: ReplayCapturePolicy::OnDivergenceOrReject,
                ..TelemetryPolicy::default()
            })
            .with_shadow(ShadowTarget::new(shadow_checked.clone()).with_id("shad_sync")),
        )
        .unwrap();

        let _ = rt
            .process_event(&parse_json(r#"{"handler":"bump","args":[6,0]}"#).unwrap())
            .unwrap();
        let _ = rt.flush_telemetry().unwrap();
        assert_eq!(rt.state()[0], 16);
        assert_eq!(rt.shadow_runtime().instances()[0].state()[0], 16);

        let diffs = read_zst_ndjson(&tel_dir.join("shadow_diffs.zst")).unwrap();
        assert_eq!(diffs.len(), 1);
        let rd = diffs[0]
            .req_str("replay_digest")
            .expect("shadow_diffs.zst MUST carry real non-empty replay_digest!");
        assert_eq!(rd.len(), 64);
        let dig = Digest::from_hex(rd).unwrap();
        assert!(read_replay_slice(&tel_dir, dig).is_ok());

        let sp = shadow_state_path(&state_file);
        assert!(sp.is_file(), "<state_file>.shadows.json must be persisted");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = fs::metadata(&sp).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode, 0o600);
        }
    }

    // 2. Restart `ServeRuntime`: shadow MUST resume at persisted state `[16, 0]`, NOT reset to `[10, 0]`!
    {
        let rt_restarted = ServeRuntime::load_with_options(
            primary_checked.clone(),
            manifest_ok.clone(),
            &cas,
            kid,
            ServeOptions::from_config(ServeConfig {
                state_file: Some(state_file.clone()),
                init_state: None,
                out_log: None,
                telemetry_dir: None,
                allow_budget_mismatch: false,
            })
            .with_shadow(ShadowTarget::new(shadow_checked.clone()).with_id("shad_sync")),
        )
        .unwrap();
        assert_eq!(rt_restarted.state()[0], 16);
        assert_eq!(
            rt_restarted.shadow_runtime().instances()[0].state()[0],
            16,
            "shadow state MUST stay synchronized across restart!"
        );
    }

    // 3. Primary `CapabilityDenied`: shadow reports `decision_diff` AND rolls back its own state
    //    so it does NOT stay permanently desynced on subsequent events!
    {
        let manifest_deny =
            CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":[]}"#).unwrap())
                .unwrap();
        let mut rt_cap = ServeRuntime::load_with_options(
            primary_checked.clone(),
            manifest_deny,
            &cas,
            kid,
            ServeOptions::from_config(ServeConfig {
                state_file: None,
                init_state: Some(vec![10, 0]),
                out_log: None,
                telemetry_dir: None,
                allow_budget_mismatch: false,
            })
            .with_shadow(
                ShadowTarget::new(shadow_checked.clone())
                    .with_id("shad_cap")
                    .with_init_state(vec![10, 0]),
            ),
        )
        .unwrap();
        let out = rt_cap
            .process_event(&parse_json(r#"{"handler":"bump","args":[6,0]}"#).unwrap())
            .unwrap();
        assert!(matches!(out, EventOutcome::CapabilityDenied { .. }));
        rt_cap.flush_shadows().unwrap();
        let diffs = rt_cap.last_shadow_diffs();
        assert_eq!(diffs.len(), 1);
        assert!(diffs[0].decision_diff);
        assert_eq!(diffs[0].primary_decision, "capability_denied");
        assert_eq!(diffs[0].shadow_decision, "ok");
        assert_eq!(rt_cap.state(), &[10, 0]);
        assert_eq!(
            rt_cap.shadow_runtime().instances()[0].state(),
            &[10, 0],
            "shadow state must roll back on primary CapabilityDenied to avoid permanent desync"
        );
    }

    // 4. Content-addressed replay deduplication: two identical events at different times produce
    //    the EXACT SAME SHA-256 replay slice digest (zero wall-clock timestamp in hash)!
    {
        let tel_dedup = dir.join("tel_dedup");
        let run_once = |tel_path: &Path| -> Digest {
            let mut rt = ServeRuntime::load_with_options(
                primary_checked.clone(),
                manifest_ok.clone(),
                &cas,
                kid,
                ServeOptions::from_config(ServeConfig {
                    state_file: None,
                    init_state: Some(vec![10, 0]),
                    out_log: None,
                    telemetry_dir: Some(tel_path.to_path_buf()),
                    allow_budget_mismatch: false,
                })
                .with_telemetry_policy(TelemetryPolicy {
                    replays: ReplayCapturePolicy::Always,
                    ..TelemetryPolicy::default()
                }),
            )
            .unwrap();
            let _ = rt
                .process_event(
                    &parse_json(r#"{"handler":"bump","args":[3,0],"entropy_seed":99}"#).unwrap(),
                )
                .unwrap();
            let _ = rt.flush_telemetry().unwrap();
            rt.last_replay_digest().unwrap()
        };
        let dig1 = run_once(&tel_dedup);
        let dig2 = run_once(&tel_dedup);
        assert_eq!(
            dig1, dig2,
            "identical replay slices MUST deduplicate to the exact same content-addressed SHA-256!"
        );
    }

    // 5. Non-blocking bounded async shadow queue overflow:
    //    Block shadow worker on event #0 until primary submits `SHADOW_QUEUE_CAPACITY + 10` events ->
    //    primary MUST NEVER stall, and overflow MUST increment `shadow_dropped_events() >= 1`!
    {
        use std::sync::{
            Arc,
            atomic::{AtomicBool, Ordering as AtomicOrd},
        };
        let release = Arc::new(AtomicBool::new(false));
        let release_c = Arc::clone(&release);
        let blocked_once = Arc::new(AtomicBool::new(false));
        let mut rt_ovf = ServeRuntime::load_with_options(
            primary_checked,
            manifest_ok,
            &cas,
            kid,
            ServeOptions::from_config(ServeConfig {
                state_file: None,
                init_state: Some(vec![10, 0]),
                out_log: None,
                telemetry_dir: None,
                allow_budget_mismatch: false,
            })
            .with_shadow(
                ShadowTarget::new(shadow_checked)
                    .with_id("shad_overflow")
                    .with_init_state(vec![10, 0]),
            ),
        )
        .unwrap();
        rt_ovf.set_critic(Box::new(FnCritic(move |_ctx: &CriticContext<'_>| {
            if !blocked_once.swap(true, AtomicOrd::AcqRel) {
                let start = std::time::Instant::now();
                while !release_c.load(AtomicOrd::Acquire)
                    && start.elapsed() < Duration::from_secs(30)
                {
                    thread::sleep(Duration::from_millis(5));
                }
            }
            0
        })));

        let ev = parse_json(r#"{"handler":"bump","args":[1,0]}"#).unwrap();
        let burst = SHADOW_QUEUE_CAPACITY + 10;
        for _ in 0..burst {
            let _ = rt_ovf.process_event(&ev).unwrap();
        }
        assert!(
            rt_ovf.shadow_dropped_events() >= 1,
            "exceeding SHADOW_QUEUE_CAPACITY ({SHADOW_QUEUE_CAPACITY}) while worker is busy MUST drop non-blockingly and increment shadow_dropped_events"
        );
        release.store(true, AtomicOrd::Release);
        rt_ovf.flush_shadows().unwrap();
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn secret_scrubbing_completeness_zero_1bit_oracle_and_topology_preservation() {
    const SECRET_A: u64 = 0x1122_3344_5566_7788;
    const SECRET_B: u64 = 0x99AA_BBCC_DDEE_FF00;

    let dir = temp_dir("secret_oracle_and_taint");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(admit_sha256(b"secret_oracle_kid"));

    // 1. Zero 1-bit secret equality oracle in `state_diff`:
    //    Equal secret words vs unequal secret words MUST produce byte-for-byte identical
    //    `state_diff`, `state_diff_diverged == false`, and `diverged == false`!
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

    let run_shadow_compare = |shadow_secret: u64| -> (bool, bool, String) {
        let manifest =
            CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
                .unwrap();
        let scrubber = SecretScrubber::from_indices([1]);
        let mut rt = ServeRuntime::load_with_options(
            checked.clone(),
            manifest,
            &cas,
            kid,
            ServeOptions::from_config(ServeConfig {
                state_file: None,
                init_state: Some(vec![10, SECRET_A]),
                out_log: None,
                telemetry_dir: None,
                allow_budget_mismatch: false,
            })
            .with_secret_scrubber(scrubber.clone())
            .with_shadow(
                ShadowTarget::new(checked.clone())
                    .with_id("shad_oracle")
                    .with_init_state(vec![10, shadow_secret]),
            ),
        )
        .unwrap();
        let _ = rt
            .process_event(&parse_json(r#"{"handler":"bump","args":[2,0]}"#).unwrap())
            .unwrap();
        rt.flush_shadows().unwrap();
        let d = &rt.last_shadow_diffs()[0];
        let sd_json = d
            .to_json(&scrubber)
            .get("state_diff")
            .unwrap()
            .to_canonical_string();
        (d.diverged, d.state_diff_diverged, sd_json)
    };

    let (eq_div, eq_sdiv, eq_sd_json) = run_shadow_compare(SECRET_A);
    let (neq_div, neq_sdiv, neq_sd_json) = run_shadow_compare(SECRET_B);
    assert!(
        !eq_div && !neq_div,
        "secret-only equality must NOT flip `diverged`"
    );
    assert!(
        !eq_sdiv && !neq_sdiv,
        "secret-only equality must NOT flip `state_diff_diverged`"
    );
    assert_eq!(
        eq_sd_json, neq_sd_json,
        "1-BIT ORACLE LEAK: state_diff differed between equal and unequal secret words!"
    );
    assert!(eq_sd_json.contains(REDACTED_SECRET_MARKER));
    assert!(eq_sd_json.contains("\"diverged\":null"));

    // 2. Secret-tainted `reply`, `effects[*].args`, `EffectSequenceDiff.reason`, `--out-log`,
    //    AND adapter journals MUST ALL be scrubbed!
    const TAINTED_REPLY_EFFECT_SPEC: &str = r#"
machine tainted_vault {
  state durable count : U64 = 10
  state durable secret_key : U64 secret = 0
  effect audit(v : U64 secret)
  invariant count >= 0

  on leak_test(delta : U64) -> Result<U64 secret, Reject> {
    require delta > 0
    next count = count + delta
    emit audit(secret_key)
    reply ok(secret_key)
  }

  budget steps <= 256
  budget effects <= 4
}
"#;
    let tainted_checked = check_bytes(TAINTED_REPLY_EFFECT_SPEC.as_bytes(), DEFAULTS).unwrap();
    // Binary writes public count to PUBLIC_OUT_BASE, secret_key to SECRET_STATE_BASE,
    // emits audit(secret_key), and replies ok(secret_key)!
    let build_tainted_words = |mutate_eff_arg: bool| -> Vec<u32> {
        let mut w = vec![
            enc_lui(25, (PUBLIC_OUT_BASE >> 12) as u32),
            enc_lui(26, (SECRET_STATE_BASE >> 12) as u32),
            enc_ld(5, 10, 0),  // t0 = count
            enc_ld(6, 10, 8),  // t1 = secret_key
            enc_add(5, 5, 13), // count += delta
            enc_sd(25, 5, 0),  // PUBLIC_OUT_BASE[0] = count
            enc_sd(26, 6, 0),  // SECRET_STATE_BASE[0] = secret_key
            enc_sd(17, 0, 0),  // eff0.tag = 0 (audit)
        ];
        if mutate_eff_arg {
            // Mutate eff0.arg0 slightly so EffectSequenceDiff triggers a `reason` string!
            w.push(enc_addi(7, 6, 1)); // t2 = secret_key + 1
            w.push(enc_sd(17, 7, 8)); // eff0.arg0 = secret_key + 1
        } else {
            w.push(enc_sd(17, 6, 8)); // eff0.arg0 = secret_key
        }
        w.push(enc_addi(10, 0, 0)); // status = 0
        w.push(enc_addi(11, 6, 0)); // reply = secret_key
        w.push(enc_addi(12, 0, 1)); // effect_count = 1
        w.push(RET);
        w
    };
    let p_taint_words = build_tainted_words(false);
    let s_taint_words = build_tainted_words(true);
    let tainted_shadow_spec =
        TAINTED_REPLY_EFFECT_SPEC.replace("machine tainted_vault", "machine tainted_vault_shadow");
    let tainted_shadow_checked = check_bytes(tainted_shadow_spec.as_bytes(), DEFAULTS).unwrap();
    let p_taint_rcpt = admit_machine_with_cost(
        &cas,
        &tainted_checked,
        TAINTED_REPLY_EFFECT_SPEC.as_bytes(),
        &p_taint_words,
        kid,
        CostBound::from_linear(0, 64, 0, 24, 0, 8, 0, 0),
        CostVec {
            alu: 24,
            mem: 10,
            branch: 4,
            mul_div: 0,
        },
    );
    let s_taint_rcpt = admit_machine_with_cost(
        &cas,
        &tainted_shadow_checked,
        tainted_shadow_spec.as_bytes(),
        &s_taint_words,
        kid,
        CostBound::from_linear(0, 64, 0, 24, 0, 8, 0, 0),
        CostVec {
            alu: 18,
            mem: 8,
            branch: 2,
            mul_div: 0,
        },
    );

    let out_log = dir.join("tainted_out.ndjson");
    let pg_journal = dir.join("tainted_pg.ndjson");
    let tel_taint = dir.join("tel_taint");
    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
            .unwrap();
    let mut rt_taint = ServeRuntime::load_with_options(
        tainted_checked.clone(),
        manifest,
        &cas,
        kid,
        ServeOptions::from_config(ServeConfig {
            state_file: None,
            init_state: Some(vec![10, SECRET_A]),
            out_log: Some(out_log.clone()),
            telemetry_dir: Some(tel_taint.clone()),
            allow_budget_mismatch: false,
        })
        .with_primary_receipt_id(p_taint_rcpt)
        .with_primary_source(TAINTED_REPLY_EFFECT_SPEC)
        .with_telemetry_policy(TelemetryPolicy {
            replays: ReplayCapturePolicy::Always,
            ..TelemetryPolicy::default()
        })
        .with_shadow(
            ShadowTarget::new(tainted_shadow_checked)
                .with_id("shad_taint")
                .with_receipt_id(s_taint_rcpt)
                .with_init_state(vec![10, SECRET_A]),
        ),
    )
    .unwrap();
    rt_taint
        .register_adapter(Box::new(
            PostgresAdapter::new(&pg_journal).with_ports(vec!["audit".to_string()]),
        ))
        .unwrap();

    let taint_outcome = rt_taint
        .process_event(&parse_json(r#"{"handler":"leak_test","args":[1]}"#).unwrap())
        .unwrap();
    let taint_outcome_json = taint_outcome.to_json().to_canonical_string();
    let _ = rt_taint.flush_telemetry().unwrap();

    let secret_a_str = SECRET_A.to_string();
    let secret_a_plus1_str = SECRET_A.wrapping_add(1).to_string();
    assert!(
        !taint_outcome_json.contains(&secret_a_str)
            && !taint_outcome_json.contains(&secret_a_plus1_str),
        "EventOutcome::to_json() leaked SECRET_A: {taint_outcome_json}"
    );
    let mut check_paths = vec![out_log, pg_journal];
    collect_all_files_recursively(&tel_taint, &mut check_paths);
    for p in &check_paths {
        let raw = fs::read(p).unwrap();
        let decomp = maybe_decompress_zstd(&raw).unwrap();
        let text = String::from_utf8_lossy(&decomp);
        assert!(
            !text.contains(&secret_a_str) && !text.contains(&secret_a_plus1_str),
            "SECRET LEAK in {}:\n{text}",
            p.display()
        );
    }

    // 3. Non-secret topology service names (`"token"`, `"auth_service"`) MUST NOT be corrupted
    //    when serialized in `runs/*.json` (zero heuristic regex JSON key scrubbing!).
    let topo = TopologyBinding::from_json(
        &parse_json(
            r#"{
                "cluster_name": "prod",
                "nodes": 5,
                "replicas": {"token": 2, "auth_service": 3},
                "failure_domains": {"policy": "single_zone"},
                "placement": [
                    {"service": "token", "target_isa": "rv64im", "zone": "us-east-1a"},
                    {"service": "auth_service", "target_isa": "rv64im", "zone": "us-east-1a"}
                ]
            }"#,
        )
        .unwrap(),
    )
    .unwrap();
    let topo_doc = topo.to_json();
    let topo_replicas = topo_doc.req_object("replicas").unwrap();
    assert_eq!(topo_replicas.req_u64("token").unwrap(), 2);
    assert_eq!(topo_replicas.req_u64("auth_service").unwrap(), 3);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn telemetry_cardinality_cap_batched_zstd_otlp_schema_and_hardened_adapters_topology() {
    let dir = temp_dir("cardinality_batch_otlp_adapters");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(admit_sha256(b"card_batch_kid"));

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
        &parse_json(r#"{"allowed_effects":["audit","pg_commit","rmq_ack"],"allow_tcp_send":true}"#)
            .unwrap(),
    )
    .unwrap();

    // 1. Batched zstd (0 mid-stream flushes for 20 events < batch size 32) + cardinality cap (<= 256)
    //    + valid OTLP `resourceMetrics` JSON schema!
    let tel_dir = dir.join("tel_batch");
    let otlp_path = dir.join("otlp_valid.json");
    let mut rt = ServeRuntime::load_with_options(
        checked,
        manifest.clone(),
        &cas,
        kid,
        ServeOptions::from_config(ServeConfig {
            state_file: None,
            init_state: None,
            out_log: None,
            telemetry_dir: Some(tel_dir.clone()),
            allow_budget_mismatch: false,
        })
        .with_telemetry_policy(TelemetryPolicy {
            sink: TelemetrySink::OtlpFile(otlp_path.clone()),
            ..TelemetryPolicy::default()
        }),
    )
    .unwrap();

    // 20 normal events -> 0 zstd flushes mid-stream!
    for i in 1..=20u64 {
        let _ = rt
            .process_event(&parse_json(&format!(r#"{{"handler":"bump","args":[{i},0]}}"#)).unwrap())
            .unwrap();
    }
    assert_eq!(
        rt.telemetry_zstd_flush_count(),
        0,
        "20 events (< batch size 32) MUST perform 0 mid-stream zstd spawns!"
    );

    // Flood 320 unknown numeric cmd IDs -> handler cardinality MUST stay <= 256 (`__unknown__` bucket)!
    for cmd_id in 1000..1320u64 {
        let _ = rt.process_command(cmd_id, [1, 0, 0]).unwrap();
    }
    assert!(
        rt.telemetry_handler_count() <= MAX_TELEMETRY_HANDLERS,
        "handler cardinality exceeded cap: {}",
        rt.telemetry_handler_count()
    );

    let _ = rt.flush_telemetry().unwrap();
    assert!(rt.telemetry_zstd_flush_count() >= 1);

    // Verify valid OTLP/JSON `resourceMetrics` schema!
    let otlp_doc = parse_json(&fs::read_to_string(&otlp_path).unwrap()).unwrap();
    let rm = otlp_doc
        .req_array("resourceMetrics")
        .expect("OTLP export must contain top-level `resourceMetrics`");
    assert_eq!(rm.len(), 1);
    assert!(
        rm[0]
            .req_object("resource")
            .unwrap()
            .req_array("attributes")
            .is_ok()
    );
    let sm = rm[0].req_array("scopeMetrics").unwrap();
    assert_eq!(sm.len(), 1);
    let otlp_metrics = sm[0].req_array("metrics").unwrap();
    assert!(!otlp_metrics.is_empty());
    let first_m = &otlp_metrics[0];
    assert!(first_m.req_str("name").is_ok());
    let dps = first_m
        .get("sum")
        .or_else(|| first_m.get("gauge"))
        .expect("OTLP metric must carry sum or gauge")
        .req_array("dataPoints")
        .unwrap();
    assert!(!dps.is_empty());
    assert!(dps[0].req_str("timeUnixNano").is_ok());
    assert!(dps[0].req_str("asInt").is_ok());

    // 2. `PostgresAdapter`: persists `committed_rows` across restart AND emits real PG v3 TCP frames!
    let pg_listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let pg_addr = pg_listener.local_addr().unwrap();
    let pg_server = thread::spawn(move || {
        let (mut s, _) = pg_listener.accept().unwrap();
        let mut buf = Vec::new();
        let _ = s.read_to_end(&mut buf);
        buf
    });
    let pg_journal = dir.join("pg_persist.ndjson");
    let eff_pg = DispatchedEffect {
        seq: 1,
        index: 0,
        tag: 0,
        port: "pg_commit".to_string(),
        args: vec![42, 777, 0],
        secret_arg_mask: 0,
    };
    {
        let mut pg = PostgresAdapter::new(&pg_journal)
            .with_loopback_endpoint(&pg_addr.to_string())
            .unwrap();
        pg.preflight(&eff_pg, &manifest).unwrap();
        pg.dispatch(&eff_pg, 1).unwrap();
        assert_eq!(pg.committed_rows().get(&42), Some(&777));
    }
    let pg_wire = pg_server.join().unwrap();
    // PG v3 StartupMessage protocol version 0x00030000 at bytes 4..8, followed by 'Q' SimpleQuery and 'X' Terminate!
    assert!(pg_wire.len() >= 13);
    assert_eq!(&pg_wire[4..8], &196_608u32.to_be_bytes());
    assert!(
        pg_wire.contains(&b'Q'),
        "PG v3 SimpleQuery ('Q') frame missing"
    );
    assert!(
        pg_wire.ends_with(&[b'X', 0, 0, 0, 4]),
        "PG v3 Terminate ('X') frame missing"
    );

    // Reload PostgresAdapter from disk on restart -> `committed_rows` preserved!
    let pg_reloaded = PostgresAdapter::new(&pg_journal);
    assert_eq!(
        pg_reloaded.committed_rows().get(&42),
        Some(&777),
        "PostgresAdapter must reload committed_rows across restart!"
    );

    // 3. `RabbitMqAdapter`: bounded `acked_deliveries` ring + real AMQP 0-9-1 wire frames!
    let rmq_listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let rmq_addr = rmq_listener.local_addr().unwrap();
    let rmq_server = thread::spawn(move || {
        let (mut s, _) = rmq_listener.accept().unwrap();
        let mut buf = Vec::new();
        let _ = s.read_to_end(&mut buf);
        buf
    });
    let mut rmq = RabbitMqAdapter::new(dir.join("rmq_ring.ndjson"))
        .with_max_acked_ring(4)
        .with_loopback_endpoint(&rmq_addr.to_string())
        .unwrap();
    let eff_rmq = DispatchedEffect {
        seq: 1,
        index: 0,
        tag: 1,
        port: "rmq_ack".to_string(),
        args: vec![101, 0, 0],
        secret_arg_mask: 0,
    };
    rmq.preflight(&eff_rmq, &manifest).unwrap();
    rmq.dispatch(&eff_rmq, 1).unwrap();
    let rmq_wire = rmq_server.join().unwrap();
    assert!(
        rmq_wire.starts_with(b"AMQP\x00\x00\x09\x01"),
        "AMQP 0-9-1 protocol header missing"
    );
    assert_eq!(rmq_wire[8], 1, "AMQP Method frame type (1) missing");
    assert_eq!(
        *rmq_wire.last().unwrap(),
        0xCE,
        "AMQP frame-end octet (0xCE) missing"
    );

    let mut rmq_mem = RabbitMqAdapter::new(dir.join("rmq_ring2.ndjson")).with_max_acked_ring(4);
    for seq in 1..=10u64 {
        rmq_mem
            .dispatch(
                &DispatchedEffect {
                    seq,
                    index: 0,
                    tag: 1,
                    port: "rmq_ack".to_string(),
                    args: vec![100 + seq, 0, 0],
                    secret_arg_mask: 0,
                },
                seq,
            )
            .unwrap();
    }
    assert_eq!(rmq_mem.total_acked_count(), 10);
    assert_eq!(
        rmq_mem.acked_deliveries().len(),
        4,
        "RabbitMqAdapter acked_deliveries ring MUST stay bounded!"
    );
    assert_eq!(rmq_mem.acked_deliveries(), &[107, 108, 109, 110]);

    // 4. `TopologyBinding` zone count validation against `min_zones`, `SingleZone`, colocation,
    //    AND `deploy_topology`!
    let bad_min_zones = TopologyBinding::from_json(
        &parse_json(
            r#"{
                "cluster_name": "prod",
                "nodes": 3,
                "replicas": {"api": 1, "db": 1, "cache": 1},
                "failure_domains": {"policy": "distinct_zones", "min_zones": 3},
                "placement": [
                    {"service": "api", "target_isa": "rv64im", "zone": "az-1"},
                    {"service": "db", "target_isa": "rv64im", "zone": "az-1"},
                    {"service": "cache", "target_isa": "rv64im", "zone": "az-2"}
                ]
            }"#,
        )
        .unwrap(),
    )
    .expect_err("2 explicit zones MUST fail distinct_zones: 3");
    assert!(
        bad_min_zones.contains("distinct_zones(min=3)") || bad_min_zones.contains("min_zones"),
        "got: {bad_min_zones}"
    );

    let bad_single_zone = TopologyBinding::from_json(
        &parse_json(
            r#"{
                "cluster_name": "prod",
                "nodes": 2,
                "replicas": {"api": 1, "db": 1},
                "failure_domains": {"policy": "single_zone"},
                "placement": [
                    {"service": "api", "target_isa": "rv64im", "zone": "az-1"},
                    {"service": "db", "target_isa": "rv64im", "zone": "az-2"}
                ]
            }"#,
        )
        .unwrap(),
    )
    .expect_err("2 explicit zones MUST fail single_zone");
    assert!(
        bad_single_zone.contains("single_zone"),
        "got: {bad_single_zone}"
    );

    let bad_colocate_zone = TopologyBinding::from_json(
        &parse_json(
            r#"{
                "cluster_name": "prod",
                "nodes": 2,
                "replicas": {"api": 1, "db": 1},
                "failure_domains": {"policy": "single_zone"},
                "placement": [
                    {"service": "api", "target_isa": "rv64im", "colocate_with": "db", "zone": "az-1"},
                    {"service": "db", "target_isa": "rv64im", "zone": "az-2"}
                ]
            }"#,
        )
        .unwrap(),
    )
    .expect_err("colocated services in different zones MUST fail");
    assert!(
        bad_colocate_zone.contains("colocated") || bad_colocate_zone.contains("single_zone"),
        "got: {bad_colocate_zone}"
    );

    let topo_no_wal = TopologyBinding::from_json(
        &parse_json(
            r#"{
                "cluster_name": "prod",
                "nodes": 1,
                "replicas": {"api": 1},
                "failure_domains": {"policy": "single_zone"},
                "placement": [{"service": "api", "target_isa": "rv64im", "zone": "az-1", "durable_wal": false}]
            }"#,
        )
        .unwrap(),
    )
    .unwrap();
    let deploy_req = wrela_spec::DeployTopologyConfig {
        nodes: None,
        replicas: vec![("api".to_string(), 1)],
        failure_domains: Some("distinct_zones".to_string()),
        placements: vec![("api".to_string(), "durable_wal".to_string())],
        transports: Vec::new(),
        coord: None,
        neighborhood: None,
        max_wire_length: None,
    };
    let deploy_err = topo_no_wal
        .validate_against_deploy_topology(&deploy_req)
        .expect_err("topology mismatching deploy_topology MUST fail validation");
    assert!(
        deploy_err.contains("failure_domains") || deploy_err.contains("durable_wal"),
        "got: {deploy_err}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn audit_j2_h2_secret_args_do_not_leak_into_entropy_seed() {
    let dir = temp_dir("audit_j2_h2_secret_seed");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(admit_sha256(b"audit_j2_h2_kid"));

    let checked = check_bytes(VAULT_PRIMARY_SPEC.as_bytes(), DEFAULTS).unwrap();
    let words = build_vault_words(1, 0, false, 0, 0);
    let receipt_id = admit_machine_with_cost(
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

    let ext_src = r#"
        machine vault_primary {
          state durable count : U64 = 10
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

    let telemetry_dir = dir.join("telemetry");
    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
            .unwrap();
    let mut wire_scrubber = SecretScrubber::from_indices([1]);
    wire_scrubber.add_handler_arg(0, 1);
    let options = ServeOptions::from_config(ServeConfig {
        state_file: None,
        init_state: Some(vec![10, 0xCAFE_BABE]),
        out_log: None,
        telemetry_dir: Some(telemetry_dir.clone()),
        allow_budget_mismatch: false,
    })
    .with_primary_receipt_id(receipt_id)
    .with_primary_source(ext_src)
    .with_secret_scrubber(wire_scrubber)
    .with_telemetry_policy(TelemetryPolicy {
        retention_secs: 600,
        max_size_bytes: 16 * 1024 * 1024,
        replays: ReplayCapturePolicy::Always,
        sink: TelemetrySink::LocalRing,
    });

    let mut rt = ServeRuntime::load_with_options(checked, manifest, &cas, kid, options).unwrap();

    // Two invocations with identical public arg `delta=4` but DIFFERENT secret `pin` values
    // (and NO explicit `entropy_seed`) MUST produce the EXACT same `entropy_seed`!
    let ev_a = parse_json(r#"{"handler":"bump","args":[4,111111111]}"#).unwrap();
    let out_a = rt.process_event(&ev_a).unwrap();
    assert!(matches!(out_a, EventOutcome::Accepted { reply: 14, .. }));
    let dig_a = rt.last_replay_digest().expect("replay digest A");
    let slice_a = read_replay_slice(&telemetry_dir, dig_a).unwrap();
    let seed_a = slice_a.req_u64("entropy_seed").unwrap();

    let ev_b = parse_json(r#"{"handler":"bump","args":[4,999999999]}"#).unwrap();
    let out_b = rt.process_event(&ev_b).unwrap();
    assert!(matches!(out_b, EventOutcome::Accepted { reply: 18, .. }));
    let dig_b = rt.last_replay_digest().expect("replay digest B");
    let slice_b = read_replay_slice(&telemetry_dir, dig_b).unwrap();
    let seed_b = slice_b.req_u64("entropy_seed").unwrap();

    assert_eq!(
        seed_a, seed_b,
        "H-2 regression: different secret arg values produced different replay entropy_seed ({seed_a} != {seed_b})"
    );

    // Changing the PUBLIC arg `delta=5` still changes `entropy_seed` deterministically.
    let ev_c = parse_json(r#"{"handler":"bump","args":[5,111111111]}"#).unwrap();
    let out_c = rt.process_event(&ev_c).unwrap();
    assert!(matches!(out_c, EventOutcome::Accepted { reply: 23, .. }));
    let dig_c = rt.last_replay_digest().expect("replay digest C");
    let slice_c = read_replay_slice(&telemetry_dir, dig_c).unwrap();
    let seed_c = slice_c.req_u64("entropy_seed").unwrap();
    assert_ne!(
        seed_a, seed_c,
        "public argument change should still yield a distinct deterministic replay entropy_seed"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn audit_j2_m2_tcp_blank_line_slowloris_and_outbox_fifo_committed_status() {
    use std::io::Write;
    use std::net::{SocketAddr, TcpStream};
    use std::sync::atomic::AtomicBool;
    use std::sync::{Arc, Mutex, mpsc};
    use std::time::Instant;

    let dir = temp_dir("audit_j2_m2_tcp_outbox");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(admit_sha256(b"audit_j2_m2_kid"));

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

    // -----------------------------------------------------------------------
    // Part A: TCP blank-line Slowloris cap + idle-without-valid-event deadline
    // -----------------------------------------------------------------------
    let tcp_manifest = CapabilityManifest::from_json(
        &parse_json(r#"{"allowed_effects":["audit"],"tcp_bind":"127.0.0.1:0"}"#).unwrap(),
    )
    .unwrap();
    let mut rt_tcp = ServeRuntime::load(
        checked.clone(),
        tcp_manifest,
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

    let (addr_tx, addr_rx) = mpsc::channel::<SocketAddr>();
    let server = thread::spawn(move || {
        rt_tcp
            .run_tcp_server("127.0.0.1:0".parse().unwrap(), Some(1), |addr| {
                addr_tx.send(addr).unwrap();
                Ok(())
            })
            .unwrap();
        rt_tcp
    });
    let addr = addr_rx.recv().unwrap();

    // Attacker #1: trickles `MAX_CONSECUTIVE_BLANK_LINES + 1` blank lines -> MUST be closed!
    let mut blank_attacker = TcpStream::connect(addr).unwrap();
    blank_attacker
        .set_read_timeout(Some(Duration::from_secs(2)))
        .unwrap();
    for _ in 0..=MAX_CONSECUTIVE_BLANK_LINES {
        blank_attacker.write_all(b"   \n").unwrap();
    }
    blank_attacker.flush().unwrap();
    let mut blank_reader = BufReader::new(blank_attacker);
    let mut err_line = String::new();
    let n_read = blank_reader.read_line(&mut err_line).unwrap();
    assert!(
        n_read > 0,
        "server must emit JSON error before dropping blank-line flooder"
    );
    let err_doc = parse_json(err_line.trim()).unwrap();
    assert_eq!(err_doc.req_str("status").unwrap(), "error");
    assert!(
        err_doc.req_str("error").unwrap().contains("blank lines"),
        "expected blank-lines disconnect reason, got: {err_line}"
    );
    let mut eof_line = String::new();
    let n_eof = blank_reader.read_line(&mut eof_line).unwrap();
    assert_eq!(
        n_eof, 0,
        "blank-line attacker socket MUST be closed after cap"
    );

    // Attacker #2: sends malformed JSON every 250ms (bypassing blank-line count) -> MUST be
    // disconnected once `TCP_IDLE_WITHOUT_VALID_EVENT_TIMEOUT` elapses!
    let mut malformed_attacker = TcpStream::connect(addr).unwrap();
    malformed_attacker
        .set_read_timeout(Some(Duration::from_secs(1)))
        .unwrap();
    let mut malformed_reader = BufReader::new(malformed_attacker.try_clone().unwrap());
    let attack_start = Instant::now();
    let mut disconnected_for_idle = false;
    while attack_start.elapsed() < Duration::from_secs(4) {
        if malformed_attacker.write_all(b"not-json\n").is_err() {
            disconnected_for_idle = true;
            break;
        }
        let _ = malformed_attacker.flush();
        let mut resp = String::new();
        match malformed_reader.read_line(&mut resp) {
            Ok(0) => {
                disconnected_for_idle = true;
                break;
            }
            Ok(_) => {
                if resp.contains("idle without valid event") {
                    disconnected_for_idle = true;
                    break;
                }
            }
            Err(_) => {
                disconnected_for_idle = true;
                break;
            }
        }
        thread::sleep(Duration::from_millis(250));
    }
    assert!(
        disconnected_for_idle,
        "malformed-line idle trickler MUST be disconnected by TCP_IDLE_WITHOUT_VALID_EVENT_TIMEOUT"
    );

    // Legitimate client completes its event cleanly!
    let mut ok_client = TcpStream::connect(addr).unwrap();
    ok_client
        .set_read_timeout(Some(Duration::from_secs(2)))
        .unwrap();
    ok_client
        .write_all(b"{\"handler\":\"bump\",\"args\":[7,0]}\n")
        .unwrap();
    ok_client.flush().unwrap();
    let mut ok_reader = BufReader::new(ok_client);
    let mut ok_line = String::new();
    ok_reader.read_line(&mut ok_line).unwrap();
    let ok_doc = parse_json(ok_line.trim()).unwrap();
    assert_eq!(ok_doc.req_str("status").unwrap(), "ok");
    assert_eq!(ok_doc.req_u64("reply").unwrap(), 17);
    let rt_tcp_done = server.join().unwrap();
    assert_eq!(rt_tcp_done.summary().total_events, 1);

    // -----------------------------------------------------------------------
    // Part B: Mid-batch OutboxWal strict-FIFO ordering & CommittedOutboxPending
    // -----------------------------------------------------------------------
    type DispatchEntry = (u64, usize, u64, Vec<u64>);
    type DispatchLog = Arc<Mutex<Vec<DispatchEntry>>>;

    struct FlakyOrderAdapter {
        ports: Vec<String>,
        should_fail: Arc<AtomicBool>,
        dispatched: DispatchLog,
    }
    impl ExternAdapter for FlakyOrderAdapter {
        fn name(&self) -> &str {
            "flaky_order"
        }
        fn handled_ports(&self) -> &[String] {
            &self.ports
        }
        fn preflight(
            &self,
            _effect: &DispatchedEffect,
            _manifest: &CapabilityManifest,
        ) -> Result<(), String> {
            Ok(())
        }
        fn dispatch(
            &mut self,
            effect: &DispatchedEffect,
            dispatch_order: u64,
        ) -> Result<AdapterReceipt, String> {
            if self.should_fail.load(Ordering::Acquire) {
                return Err("transient downstream outage".to_string());
            }
            self.dispatched.lock().unwrap().push((
                effect.seq,
                effect.index,
                dispatch_order,
                effect.args.clone(),
            ));
            Ok(AdapterReceipt {
                adapter: self.name().to_string(),
                port: effect.port.clone(),
                seq: effect.seq,
                effect_index: effect.index,
                dispatch_order,
                detail: "delivered".to_string(),
            })
        }
    }

    let state_file = dir.join("fifo_state.json");
    let out_log = dir.join("fifo_effects.ndjson");
    let manifest =
        CapabilityManifest::from_json(&parse_json(r#"{"allowed_effects":["audit"]}"#).unwrap())
            .unwrap();
    let mut rt = ServeRuntime::load(
        checked.clone(),
        manifest,
        &cas,
        kid,
        ServeConfig {
            state_file: Some(state_file.clone()),
            init_state: None,
            out_log: Some(out_log.clone()),
            telemetry_dir: None,
            allow_budget_mismatch: false,
        },
    )
    .unwrap();

    let should_fail = Arc::new(AtomicBool::new(true));
    let dispatched_log: DispatchLog = Arc::new(Mutex::new(Vec::new()));
    rt.register_adapter(Box::new(FlakyOrderAdapter {
        ports: vec!["audit".to_string()],
        should_fail: Arc::clone(&should_fail),
        dispatched: Arc::clone(&dispatched_log),
    }))
    .unwrap();

    // Event 1 while adapter is failing: state commits durably (`seq=1`, count=13), MUST NOT
    // return `Err(...)` — returns `CommittedOutboxPending` with distinct JSON status/warning!
    let ev1 = parse_json(r#"{"handler":"bump","args":[3,0]}"#).unwrap();
    let out1 = rt
        .process_event(&ev1)
        .expect("committed tx MUST return Ok(CommittedOutboxPending), NEVER Err");
    let json1 = out1.to_json();
    assert_eq!(json1.req_str("status").unwrap(), "committed_outbox_pending");
    assert!(json1.req_bool("committed").unwrap());
    assert!(json1.req_bool("outbox_pending").unwrap());
    assert_eq!(json1.req_u64("durable_seq").unwrap(), 1);
    assert_eq!(json1.req_u64("reply").unwrap(), 13);
    assert_eq!(json1.req_u64("pending_outbox_entries").unwrap(), 1);
    assert!(
        json1
            .req_str("warning")
            .unwrap()
            .contains("transient downstream outage")
    );
    assert!(dispatched_log.lock().unwrap().is_empty());
    let persisted1 = DurableStateFile::load_and_verify(
        &state_file,
        AdmitBehaviorId::new(AdmitDigest(checked.behavior_id.0.0)),
    )
    .unwrap();
    assert_eq!(persisted1.seq, 1);
    assert_eq!(persisted1.durable_words[0], 13);

    // Event 2 while adapter is STILL failing: queues behind seq=1 (strict FIFO, 0 out-of-order!).
    let ev2 = parse_json(r#"{"handler":"bump","args":[5,0]}"#).unwrap();
    let out2 = rt
        .process_event(&ev2)
        .expect("second committed tx MUST return Ok(CommittedOutboxPending)");
    let json2 = out2.to_json();
    assert_eq!(json2.req_str("status").unwrap(), "committed_outbox_pending");
    assert_eq!(json2.req_u64("durable_seq").unwrap(), 2);
    assert_eq!(json2.req_u64("pending_outbox_entries").unwrap(), 2);
    assert!(dispatched_log.lock().unwrap().is_empty());

    // Adapter recovers! Event 3 MUST drain seq=1, THEN seq=2, THEN seq=3 in strict FIFO order!
    should_fail.store(false, Ordering::Release);
    let ev3 = parse_json(r#"{"handler":"bump","args":[2,0]}"#).unwrap();
    let out3 = rt.process_event(&ev3).unwrap();
    assert!(
        matches!(
            out3,
            EventOutcome::Accepted {
                reply: 20,
                durable_seq: 3,
                ..
            }
        ),
        "expected Accepted after FIFO recovery drain, got: {out3:?}"
    );
    assert!(rt.pending_outbox_entries().is_empty());

    let log = dispatched_log.lock().unwrap().clone();
    assert_eq!(
        log,
        vec![
            (1, 0, 1, vec![13]),
            (2, 0, 2, vec![18]),
            (3, 0, 3, vec![20]),
        ],
        "OutboxWal MUST drain pending entries BEFORE new effects in strict FIFO seq order!"
    );

    let _ = fs::remove_dir_all(&dir);
}
