use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::cas::{
    AdmissionReceipt, CandidateIndex, CasError, CasStore, ChecksummedHead, ComponentBinding,
    ComponentRole, CompositionStyle, CostBound, EXEC_PLAN_KIND_INDEPENDENT,
    EXEC_PLAN_KIND_PARTITIONED, EXEC_PLAN_KIND_SERIAL, EXEC_PLAN_KIND_SPLIT_JOIN,
    ExecutionPlanDescriptor, ExecutionPlanMode, HeadSlot, HostCapabilities, InstallRecord,
    ParallelBudgetBounds, PartitionedContract, ReceiptBody, ReceiptKind, ReceiptTelemetry,
    RejectionReason, SelectionConstraints, SplitJoinContract, TargetDescriptor, atomic_write,
    classify_rv64_niche, classify_wasm_niche, classify_wasm_simd_niche,
};
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::kernel_id::{
    CoreKernelId, TargetConeId, core_kernel_identity_digest, target_cone_identity_digest,
};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};

static DAG_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn temp_dir(tag: &str) -> PathBuf {
    let seq = DAG_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "wrela_exec_plan_dag_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn kernel_names_6() -> Vec<String> {
    vec![
        "Lean default".into(),
        "Lean paranoid".into(),
        "lean4lean".into(),
        "nanoda".into(),
        "con-leche".into(),
        "con-ron".into(),
    ]
}

fn wasm_scalar_modules() -> Vec<String> {
    vec![
        "WrelaTargets.Isa.Wasm".into(),
        "WrelaTargets.Isa.WasmTarget".into(),
    ]
}

fn wasm_simd_modules() -> Vec<String> {
    vec![
        "WrelaTargets.Isa.Wasm".into(),
        "WrelaTargets.Isa.WasmTarget".into(),
        "WrelaTargets.Isa.WasmSeqTarget".into(),
        "WrelaTargets.Isa.WasmSimd".into(),
        "WrelaTargets.Isa.WasmSimdTarget".into(),
    ]
}

fn write_cas_obj(cas: &CasStore, bytes: &[u8]) -> Digest {
    let d = sha256(bytes);
    atomic_write(&cas.object_path(d), bytes).unwrap();
    d
}

fn write_cas_head(
    cas: &CasStore,
    slot: &HeadSlot,
    target_digest: Digest,
    kid: CoreKernelId,
    cone: TargetConeId,
    reason: &str,
) {
    let prev = cas.read_head(slot).unwrap().map(|h| h.record_digest);
    let rec = InstallRecord {
        schema_version: 1,
        kind: slot.kind(),
        slot: slot.canonical_slot_key(),
        target_digest,
        prev_record_digest: prev,
        core_kernel_id: kid,
        target_cone_id: cone,
        reason: reason.into(),
    };
    let rd = write_cas_obj(cas, &rec.to_json().to_canonical_string().into_bytes());
    atomic_write(
        &cas.head_path(slot),
        ChecksummedHead::new(&slot.canonical_slot_key(), rd)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();
}

fn store_receipt_and_index(
    cas: &CasStore,
    bid: BehaviorId,
    kid: CoreKernelId,
    cone: TargetConeId,
    receipt: &AdmissionReceipt,
    bin_bytes: &[u8],
    set_active: bool,
) -> Digest {
    write_cas_obj(cas, bin_bytes);
    write_cas_obj(cas, b"exec_plan_dag_spec");
    write_cas_obj(cas, &receipt.body.canonical_json_bytes());
    atomic_write(
        &cas.receipt_path(receipt.receipt_id),
        receipt.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();

    let lock = cas.lock_exclusive().unwrap();
    let mut arch = cas
        .read_archive_with_lock(&lock, bid)
        .unwrap()
        .map(|(_, a)| a)
        .unwrap_or_default();
    drop(lock);
    arch.record(
        receipt.body.niche,
        receipt.body.to_candidate_metrics(receipt.receipt_id),
    );
    let ab = write_cas_obj(cas, &arch.to_json().to_canonical_string().into_bytes());
    write_cas_head(
        cas,
        &HeadSlot::Archive(bid),
        ab,
        kid,
        cone,
        "update archive",
    );

    let mut idx = cas
        .read_candidate_index(bid)
        .unwrap()
        .map(|(_, _, i)| i)
        .unwrap_or_else(|| CandidateIndex::new(bid));
    let entry = receipt
        .body
        .to_candidate_index_entry(receipt.receipt_id)
        .unwrap();
    idx.insert_candidate(entry.clone());
    if set_active {
        idx.set_active(&entry);
    }
    let ib = write_cas_obj(cas, &idx.to_json().to_canonical_string().into_bytes());
    write_cas_head(
        cas,
        &HeadSlot::Candidates(bid),
        ib,
        kid,
        cone,
        "index execution plan candidate",
    );
    receipt.receipt_id
}

fn rv64_add_words() -> Vec<u32> {
    vec![0x00b5_0533, 0x0000_8067] // add a0, a0, a1; ret
}

fn real_dot_scalar_wasm() -> Vec<u8> {
    fs::read(repo_root().join("cas_seed/targets/wasm/simd_workloads/dot_product_u16_scalar.wasm"))
        .expect("dot_product_u16_scalar.wasm must exist")
}

fn real_dot_simd_wasm() -> Vec<u8> {
    fs::read(repo_root().join("cas_seed/targets/wasm/simd_workloads/dot_product_u16_simd.wasm"))
        .expect("dot_product_u16_simd.wasm must exist")
}

#[allow(clippy::too_many_arguments)]
fn install_serial_component(
    cas: &CasStore,
    root: &std::path::Path,
    bid: BehaviorId,
    did: DeployId,
    kid: CoreKernelId,
    target_name: &str,
    bin_bytes: &[u8],
    sandboxed: bool,
    kernels_ok: u64,
) -> (Digest, TargetDescriptor, TargetConeId) {
    let td = TargetDescriptor::for_registered_target(target_name).unwrap();
    let (mods, cone, niche) = match target_name {
        "wasm_int" => {
            let m = wasm_scalar_modules();
            let c = target_cone_identity_digest(root, &m).unwrap();
            (
                m,
                c,
                classify_wasm_niche(bin_bytes, false, CompositionStyle::Standalone),
            )
        }
        "wasm_simd128" => {
            let m = wasm_simd_modules();
            let c = target_cone_identity_digest(root, &m).unwrap();
            (
                m,
                c,
                classify_wasm_simd_niche(bin_bytes, false, CompositionStyle::Standalone),
            )
        }
        _ => (
            Vec::new(),
            TargetConeId::empty(),
            classify_rv64_niche(&rv64_add_words(), false, CompositionStyle::Standalone),
        ),
    };
    let receipt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did),
            td.clone(),
            sha256(bin_bytes),
            bin_bytes.len() as u64,
            0,
            kid,
            cone,
            mods,
            "root".into(),
            sandboxed,
            Some(sha256(b"exec_plan_dag_spec")),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 32, 0, 8, 0, 4, 0, 0),
            1,
            64,
            CompositionStyle::Standalone,
            niche,
            kernels_ok,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    let rid = store_receipt_and_index(cas, bid, kid, cone, &receipt, bin_bytes, true);
    (rid, td, cone)
}

#[test]
fn composite_execution_plan_descriptor_modes_hashing_and_fail_closed_validation() {
    let td = TargetDescriptor::wasm_simd128_default();
    let art = sha256(b"composite_artifact");
    let worker_rid = sha256(b"worker_receipt");
    let joiner_rid = sha256(b"joiner_receipt");

    // 1. Serial remains strict default.
    let serial = ExecutionPlanDescriptor::serial_for_target(&td, art, 0);
    assert!(serial.is_supported_serial());
    assert!(!serial.is_parallel());
    assert_eq!(serial.mode().unwrap(), ExecutionPlanMode::Serial);
    assert_eq!(
        serial.validate_checked(td.target_id(), art, &td).unwrap(),
        ExecutionPlanMode::Serial
    );

    let budget = ParallelBudgetBounds {
        max_total_work: 100_000,
        max_span: 30_000,
        max_aggregate_memory_bytes: td.max_mem_bytes * 4,
        max_total_messages: 128,
        max_cross_partition_effects: 0,
    };

    // 2. All three parallel modes validate cleanly and round-trip JSON with deterministic IDs.
    let indep = ExecutionPlanDescriptor::independent_for_target(
        &td,
        art,
        vec![ComponentBinding {
            receipt_id: worker_rid,
            role: ComponentRole::Worker,
        }],
        1,
        4,
        1,
        0,
        budget,
    );
    assert_eq!(indep.kind, EXEC_PLAN_KIND_INDEPENDENT);
    assert_eq!(
        indep.validate_checked(td.target_id(), art, &td).unwrap(),
        ExecutionPlanMode::Independent
    );
    assert_eq!(
        ExecutionPlanDescriptor::from_json(&indep.to_json()).unwrap(),
        indep
    );

    let part = ExecutionPlanDescriptor::partitioned_for_target(
        &td,
        art,
        vec![ComponentBinding {
            receipt_id: worker_rid,
            role: ComponentRole::Owner,
        }],
        1,
        4,
        0,
        4,
        budget,
    );
    assert_eq!(part.kind, EXEC_PLAN_KIND_PARTITIONED);
    assert_eq!(
        part.validate_checked(td.target_id(), art, &td).unwrap(),
        ExecutionPlanMode::Partitioned
    );
    assert_eq!(
        ExecutionPlanDescriptor::from_json(&part.to_json()).unwrap(),
        part
    );

    let sj = ExecutionPlanDescriptor::split_join_for_target(
        &td,
        art,
        vec![
            ComponentBinding {
                receipt_id: worker_rid,
                role: ComponentRole::Mapper,
            },
            ComponentBinding {
                receipt_id: joiner_rid,
                role: ComponentRole::Joiner,
            },
        ],
        1,
        4,
        1,
        0,
        budget,
    );
    assert_eq!(sj.kind, EXEC_PLAN_KIND_SPLIT_JOIN);
    assert_eq!(
        sj.validate_checked(td.target_id(), art, &td).unwrap(),
        ExecutionPlanMode::SplitJoin
    );
    assert_eq!(
        ExecutionPlanDescriptor::from_json(&sj.to_json()).unwrap(),
        sj
    );

    // Distinct modes produce distinct ExecutionPlanIds.
    let ids = [
        serial.execution_plan_id(),
        indep.execution_plan_id(),
        part.execution_plan_id(),
        sj.execution_plan_id(),
    ];
    for i in 0..ids.len() {
        for j in (i + 1)..ids.len() {
            assert_ne!(ids[i], ids[j]);
        }
    }

    // 3. Fail-closed rejections on malformed plans.
    // Unknown plan kind.
    let mut bad_kind = sj.clone();
    bad_kind.kind = "parallel".into();
    assert!(bad_kind.validate_checked(td.target_id(), art, &td).is_err());

    // Invalid worker range (min == 0 or min > max).
    let mut zero_min = sj.clone();
    zero_min.worker_min = 0;
    assert!(zero_min.validate_checked(td.target_id(), art, &td).is_err());
    let mut inverted_range = sj.clone();
    inverted_range.worker_min = 5;
    inverted_range.worker_max = 4;
    assert!(
        inverted_range
            .validate_checked(td.target_id(), art, &td)
            .is_err()
    );

    // Non-zero cross_partition_effects rejected!
    let mut bad_xpart = part.clone();
    bad_xpart
        .parallel_budget
        .as_mut()
        .unwrap()
        .max_cross_partition_effects = 1;
    assert!(
        bad_xpart
            .validate_checked(td.target_id(), art, &td)
            .is_err()
    );

    // Span > total_work rejected!
    let mut bad_span = sj.clone();
    bad_span.parallel_budget.as_mut().unwrap().max_span = 200_000;
    assert!(bad_span.validate_checked(td.target_id(), art, &td).is_err());

    // Aggregate memory below worker_min * per_worker_mem rejected!
    let mut bad_mem = sj.clone();
    bad_mem.worker_min = 2;
    bad_mem
        .parallel_budget
        .as_mut()
        .unwrap()
        .max_aggregate_memory_bytes = td.max_mem_bytes; // only enough for 1 worker, not 2!
    assert!(bad_mem.validate_checked(td.target_id(), art, &td).is_err());

    // Split-join contract violations rejected!
    let mut no_ordered_gather = sj.clone();
    no_ordered_gather.split_join = Some(SplitJoinContract {
        ordered_gather: false,
        allow_uneven_splits: true,
        allow_more_slots_than_items: true,
    });
    assert!(
        no_ordered_gather
            .validate_checked(td.target_id(), art, &td)
            .is_err()
    );
    let mut no_uneven = sj.clone();
    no_uneven.split_join = Some(SplitJoinContract {
        ordered_gather: true,
        allow_uneven_splits: false,
        allow_more_slots_than_items: true,
    });
    assert!(
        no_uneven
            .validate_checked(td.target_id(), art, &td)
            .is_err()
    );
    let mut no_extra_slots = sj.clone();
    no_extra_slots.split_join = Some(SplitJoinContract {
        ordered_gather: true,
        allow_uneven_splits: true,
        allow_more_slots_than_items: false,
    });
    assert!(
        no_extra_slots
            .validate_checked(td.target_id(), art, &td)
            .is_err()
    );

    // Partitioned contract violations rejected!
    let mut no_same_key = part.clone();
    no_same_key.partitioned = Some(PartitionedContract {
        same_key_serialized: false,
        cross_partition_effects_forbidden: true,
    });
    assert!(
        no_same_key
            .validate_checked(td.target_id(), art, &td)
            .is_err()
    );
    let mut allow_xpart_contract = part.clone();
    allow_xpart_contract.partitioned = Some(PartitionedContract {
        same_key_serialized: true,
        cross_partition_effects_forbidden: false,
    });
    assert!(
        allow_xpart_contract
            .validate_checked(td.target_id(), art, &td)
            .is_err()
    );

    // Substituted ExecutionPlanId in JSON fails closed!
    let mut json_str = sj.to_json().to_canonical_string();
    json_str = json_str.replace(
        &sj.execution_plan_id().to_hex(),
        &serial.execution_plan_id().to_hex(),
    );
    let parsed = wrela_admit::json::parse_json(&json_str).unwrap();
    assert!(ExecutionPlanDescriptor::from_json(&parsed).is_err());
}

#[test]
fn cas_dag_verification_and_capability_aware_fallback_for_parallel_plans() {
    let root = repo_root();
    let dir = temp_dir("dag_verify");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    let bid = BehaviorId::new(sha256(b"dot_product_parallel_bid"));
    let did = DeployId::new(sha256(b"dot_product_parallel_did"));

    let rv64_bin = encode_program_bytes(&rv64_add_words());
    let scalar_bin = real_dot_scalar_wasm();
    let simd_bin = real_dot_simd_wasm();

    let (rv64_comp_rid, rv64_td, _) =
        install_serial_component(&cas, &root, bid, did, kid, "rv64im", &rv64_bin, true, 6);
    let (scalar_comp_rid, scalar_td, scalar_cone) =
        install_serial_component(&cas, &root, bid, did, kid, "wasm_int", &scalar_bin, true, 6);
    let (simd_comp_rid, simd_td, simd_cone) = install_serial_component(
        &cas,
        &root,
        bid,
        did,
        kid,
        "wasm_simd128",
        &simd_bin,
        true,
        6,
    );

    // 1. Build verified composite split_join plans for BOTH scalar wasm_int and SIMD wasm_simd128.
    let simd_budget = ParallelBudgetBounds {
        max_total_work: 500_000,
        max_span: 150_000,
        max_aggregate_memory_bytes: simd_td.max_mem_bytes * 4,
        max_total_messages: 64,
        max_cross_partition_effects: 0,
    };
    let simd_plan = ExecutionPlanDescriptor::split_join_for_target(
        &simd_td,
        sha256(&simd_bin),
        vec![ComponentBinding {
            receipt_id: simd_comp_rid,
            role: ComponentRole::Mapper,
        }],
        2,
        4,
        1,
        0,
        simd_budget,
    );
    let simd_plan_receipt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did),
            simd_td.clone(),
            sha256(&simd_bin),
            simd_bin.len() as u64,
            0,
            kid,
            simd_cone,
            wasm_simd_modules(),
            "root".into(),
            true,
            Some(sha256(b"exec_plan_dag_spec")),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 16, 0, 4, 0, 2, 0, 0),
            1,
            64,
            CompositionStyle::Modular,
            classify_wasm_simd_niche(&simd_bin, false, CompositionStyle::Modular),
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        )
        .with_execution_plan(simd_plan.clone()),
        ReceiptTelemetry::now(1),
    );
    simd_plan_receipt.body.validate_for_admission().unwrap();
    let simd_plan_rid = store_receipt_and_index(
        &cas,
        bid,
        kid,
        simd_cone,
        &simd_plan_receipt,
        &simd_bin,
        true,
    );

    let scalar_plan = ExecutionPlanDescriptor::split_join_for_target(
        &scalar_td,
        sha256(&scalar_bin),
        vec![ComponentBinding {
            receipt_id: scalar_comp_rid,
            role: ComponentRole::Mapper,
        }],
        1,
        4,
        1,
        0,
        simd_budget,
    );
    let scalar_plan_receipt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did),
            scalar_td.clone(),
            sha256(&scalar_bin),
            scalar_bin.len() as u64,
            0,
            kid,
            scalar_cone,
            wasm_scalar_modules(),
            "root".into(),
            true,
            Some(sha256(b"exec_plan_dag_spec")),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 32, 0, 8, 0, 4, 0, 0),
            1,
            64,
            CompositionStyle::Modular,
            classify_wasm_niche(&scalar_bin, false, CompositionStyle::Modular),
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        )
        .with_execution_plan(scalar_plan.clone()),
        ReceiptTelemetry::now(1),
    );
    scalar_plan_receipt.body.validate_for_admission().unwrap();
    let scalar_plan_rid = store_receipt_and_index(
        &cas,
        bid,
        kid,
        scalar_cone,
        &scalar_plan_receipt,
        &scalar_bin,
        true,
    );

    // 2. Host WITH simd128 and 4 workers selects verified SIMD split_join plan cleanly.
    let mut simd_host = HostCapabilities::wasm_simd_default();
    simd_host.max_workers = Some(4);
    let sel_simd = cas
        .select_candidate(
            bid,
            &SelectionConstraints {
                execution_plan_kind: Some(EXEC_PLAN_KIND_SPLIT_JOIN.into()),
                target_name: Some("wasm_simd128".into()),
                requested_workers: Some(4),
                ..Default::default()
            },
            Some(&simd_host),
            kid,
            Some(&root),
        )
        .unwrap();
    assert_eq!(sel_simd.selected.receipt_id, simd_plan_rid);
    assert_eq!(
        sel_simd.selected.execution_plan_id,
        simd_plan.execution_plan_id()
    );

    // 3. Host WITHOUT simd128:
    //    (a) Mandatory wasm_simd128 split_join plan FAILS CLOSED!
    let mut scalar_only_host = HostCapabilities::wasm_private_default();
    scalar_only_host.max_workers = Some(4);
    let err = cas
        .select_candidate(
            bid,
            &SelectionConstraints {
                execution_plan_kind: Some(EXEC_PLAN_KIND_SPLIT_JOIN.into()),
                target_name: Some("wasm_simd128".into()),
                requested_workers: Some(4),
                ..Default::default()
            },
            Some(&scalar_only_host),
            kid,
            Some(&root),
        )
        .unwrap_err();
    assert!(matches!(err, CasError::SelectionFailed { .. }));

    //    (b) Auto target selection (no target pin) selects verified scalar wasm_int split_join fallback!
    let sel_fallback = cas
        .select_candidate(
            bid,
            &SelectionConstraints {
                execution_plan_kind: Some(EXEC_PLAN_KIND_SPLIT_JOIN.into()),
                requested_workers: Some(4),
                ..Default::default()
            },
            Some(&scalar_only_host),
            kid,
            Some(&root),
        )
        .unwrap();
    assert_eq!(sel_fallback.selected.receipt_id, scalar_plan_rid);
    assert_eq!(sel_fallback.selected.isa_profile, "wasm_int");

    // 4. Hard min_workers > host_workers FAILS CLOSED!
    let err_workers = cas
        .select_candidate(
            bid,
            &SelectionConstraints {
                pinned_receipt_id: Some(simd_plan_rid),
                requested_workers: Some(1), // simd_plan requires worker_min == 2!
                ..Default::default()
            },
            Some(&simd_host),
            kid,
            Some(&root),
        )
        .unwrap_err();
    match err_workers {
        CasError::SelectionFailed { rejected, .. } => {
            assert!(rejected.iter().any(|r| {
                r.receipt_id == simd_plan_rid
                    && matches!(
                        r.reason,
                        RejectionReason::InsufficientWorkers {
                            required: 2,
                            available: 1
                        }
                    )
            }));
        }
        other => panic!("expected InsufficientWorkers, got {other:?}"),
    }

    // 5. Missing component receipt FAILS CLOSED!
    let missing_plan = ExecutionPlanDescriptor::independent_for_target(
        &rv64_td,
        sha256(&rv64_bin),
        vec![ComponentBinding {
            receipt_id: sha256(b"does_not_exist_in_cas"),
            role: ComponentRole::Worker,
        }],
        1,
        2,
        0,
        0,
        ParallelBudgetBounds {
            max_total_work: 1000,
            max_span: 500,
            max_aggregate_memory_bytes: rv64_td.max_mem_bytes * 2,
            max_total_messages: 16,
            max_cross_partition_effects: 0,
        },
    );
    let dag_res = cas
        .verify_execution_plan_dag(&missing_plan, None, kid, None, Some(2), Some(&root))
        .unwrap();
    assert!(matches!(
        dag_res,
        Err(RejectionReason::MissingComponentReceipt(_))
    ));

    // 6. Unverified (<6 kernels or non-sandboxed) component receipt FAILS CLOSED!
    let (bad_comp_rid, _, _) = install_serial_component(
        &cas,
        &root,
        BehaviorId::new(sha256(b"unverified_comp_bid")),
        did,
        kid,
        "rv64im",
        &rv64_bin,
        false, // sandboxed == false!
        5,     // only 5/6 kernels!
    );
    let bad_comp_plan = ExecutionPlanDescriptor::independent_for_target(
        &rv64_td,
        sha256(&rv64_bin),
        vec![ComponentBinding {
            receipt_id: bad_comp_rid,
            role: ComponentRole::Worker,
        }],
        1,
        2,
        0,
        0,
        ParallelBudgetBounds {
            max_total_work: 1000,
            max_span: 500,
            max_aggregate_memory_bytes: rv64_td.max_mem_bytes * 2,
            max_total_messages: 16,
            max_cross_partition_effects: 0,
        },
    );
    let dag_bad =
        cas.verify_execution_plan_dag(&bad_comp_plan, None, kid, None, Some(2), Some(&root));
    assert!(
        matches!(
            dag_bad,
            Err(CasError::CorruptReceipt { .. })
                | Ok(Err(RejectionReason::IncompatibleComponentReceipt { .. }))
        ),
        "unverified/non-sandboxed component receipt must fail closed, got {dag_bad:?}"
    );

    // 7. Self-referencing cycle in execution plan DAG FAILS CLOSED!
    let self_ref_plan = ExecutionPlanDescriptor::independent_for_target(
        &rv64_td,
        sha256(&rv64_bin),
        vec![ComponentBinding {
            receipt_id: rv64_comp_rid,
            role: ComponentRole::Worker,
        }],
        1,
        2,
        0,
        0,
        ParallelBudgetBounds {
            max_total_work: 1000,
            max_span: 500,
            max_aggregate_memory_bytes: rv64_td.max_mem_bytes * 2,
            max_total_messages: 16,
            max_cross_partition_effects: 0,
        },
    );
    let dag_cycle = cas
        .verify_execution_plan_dag(
            &self_ref_plan,
            Some(rv64_comp_rid), // root == component -> cycle!
            kid,
            None,
            Some(2),
            Some(&root),
        )
        .unwrap();
    assert!(matches!(
        dag_cycle,
        Err(RejectionReason::ExecutionPlanCycle(d)) if d == rv64_comp_rid
    ));

    // 8. Aggregate memory exceeded for requested worker count FAILS CLOSED!
    let tight_mem_plan = ExecutionPlanDescriptor::independent_for_target(
        &rv64_td,
        sha256(&rv64_bin),
        vec![ComponentBinding {
            receipt_id: rv64_comp_rid,
            role: ComponentRole::Worker,
        }],
        1,
        4,
        0,
        0,
        ParallelBudgetBounds {
            max_total_work: 1000,
            max_span: 500,
            max_aggregate_memory_bytes: rv64_td.max_mem_bytes * 2, // only fits 2 workers, NOT 4!
            max_total_messages: 16,
            max_cross_partition_effects: 0,
        },
    );
    // 2 workers fits:
    assert!(
        cas.verify_execution_plan_dag(&tight_mem_plan, None, kid, None, Some(2), Some(&root))
            .unwrap()
            .is_ok()
    );
    // 4 workers exceeds aggregate memory ceiling -> REJECTED!
    let dag_oom = cas
        .verify_execution_plan_dag(&tight_mem_plan, None, kid, None, Some(4), Some(&root))
        .unwrap();
    assert!(matches!(
        dag_oom,
        Err(RejectionReason::ParallelBudgetExceeded(_))
    ));

    // 9. Serial remains default when requesting execution_plan_kind = "serial".
    let sel_serial = cas
        .select_candidate(
            bid,
            &SelectionConstraints {
                execution_plan_kind: Some(EXEC_PLAN_KIND_SERIAL.into()),
                target_name: Some("wasm_int".into()),
                ..Default::default()
            },
            Some(&scalar_only_host),
            kid,
            Some(&root),
        )
        .unwrap();
    assert_eq!(sel_serial.selected.receipt_id, scalar_comp_rid);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn audit_hardening_validate_checked_rejects_non_canonical_kind_duplicates_and_disallowed_roles() {
    let td = TargetDescriptor::wasm_simd128_default();
    let art = sha256(b"hardened_plan_artifact");
    let r1 = sha256(b"comp_receipt_1");
    let r2 = sha256(b"comp_receipt_2");
    let budget = ParallelBudgetBounds {
        max_total_work: 100_000,
        max_span: 50_000,
        max_aggregate_memory_bytes: td.max_mem_bytes * 4,
        max_total_messages: 64,
        max_cross_partition_effects: 0,
    };

    // 1. Whitespace-padded kind must be rejected fail-closed!
    for padded in [
        " independent ",
        "independent ",
        " partitioned",
        " split_join ",
        " serial ",
    ] {
        let mut plan = ExecutionPlanDescriptor::independent_for_target(
            &td,
            art,
            vec![ComponentBinding {
                receipt_id: r1,
                role: ComponentRole::Worker,
            }],
            1,
            4,
            0,
            0,
            budget,
        );
        plan.kind = padded.into();
        assert!(
            plan.validate_checked(td.target_id(), art, &td).is_err(),
            "whitespace-padded kind '{padded}' must fail validate_checked"
        );
    }

    // 2. Duplicate ComponentRole rejected fail-closed!
    let dup_role = ExecutionPlanDescriptor::independent_for_target(
        &td,
        art,
        vec![
            ComponentBinding {
                receipt_id: r1,
                role: ComponentRole::Worker,
            },
            ComponentBinding {
                receipt_id: r2,
                role: ComponentRole::Worker,
            },
        ],
        1,
        4,
        0,
        0,
        budget,
    );
    assert!(
        dup_role.validate_checked(td.target_id(), art, &td).is_err(),
        "duplicate ComponentRole must be rejected"
    );

    // 3. Duplicate receipt_id across distinct roles rejected fail-closed!
    let dup_receipt = ExecutionPlanDescriptor::split_join_for_target(
        &td,
        art,
        vec![
            ComponentBinding {
                receipt_id: r1,
                role: ComponentRole::Mapper,
            },
            ComponentBinding {
                receipt_id: r1,
                role: ComponentRole::Joiner,
            },
        ],
        1,
        4,
        0,
        0,
        budget,
    );
    assert!(
        dup_receipt
            .validate_checked(td.target_id(), art, &td)
            .is_err(),
        "duplicate component receipt_id must be rejected"
    );

    // 4. Mode-specific role allowlists strictly enforced!
    // Independent forbids Owner, Mapper, Reducer, Joiner (only Worker allowed).
    for bad_role in [
        ComponentRole::Owner,
        ComponentRole::Mapper,
        ComponentRole::Reducer,
        ComponentRole::Joiner,
    ] {
        let plan = ExecutionPlanDescriptor::independent_for_target(
            &td,
            art,
            vec![
                ComponentBinding {
                    receipt_id: r1,
                    role: ComponentRole::Worker,
                },
                ComponentBinding {
                    receipt_id: r2,
                    role: bad_role,
                },
            ],
            1,
            4,
            0,
            0,
            budget,
        );
        assert!(
            plan.validate_checked(td.target_id(), art, &td).is_err(),
            "independent plan must reject role {:?}",
            bad_role
        );
    }

    // Partitioned forbids Mapper, Reducer, Joiner (only Owner, Worker allowed).
    for bad_role in [
        ComponentRole::Mapper,
        ComponentRole::Reducer,
        ComponentRole::Joiner,
    ] {
        let plan = ExecutionPlanDescriptor::partitioned_for_target(
            &td,
            art,
            vec![
                ComponentBinding {
                    receipt_id: r1,
                    role: ComponentRole::Owner,
                },
                ComponentBinding {
                    receipt_id: r2,
                    role: bad_role,
                },
            ],
            1,
            4,
            0,
            4,
            budget,
        );
        assert!(
            plan.validate_checked(td.target_id(), art, &td).is_err(),
            "partitioned plan must reject role {:?}",
            bad_role
        );
    }

    // SplitJoin forbids Owner (only Worker, Mapper, Reducer, Joiner allowed).
    let sj_with_owner = ExecutionPlanDescriptor::split_join_for_target(
        &td,
        art,
        vec![
            ComponentBinding {
                receipt_id: r1,
                role: ComponentRole::Mapper,
            },
            ComponentBinding {
                receipt_id: r2,
                role: ComponentRole::Owner,
            },
        ],
        1,
        4,
        0,
        0,
        budget,
    );
    assert!(
        sj_with_owner
            .validate_checked(td.target_id(), art, &td)
            .is_err(),
        "split_join plan must reject Owner role"
    );
}

#[test]
fn audit_hardening_dag_and_admission_reject_untrusted_checker_compiler_component_malformed_plan_and_non_app_parallel()
 {
    let root = repo_root();
    let dir = temp_dir("audit_hardening_dag");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();
    let bid = BehaviorId::new(sha256(b"audit_hardening_bid"));
    let did = DeployId::new(sha256(b"audit_hardening_did"));
    let rv64_bin = encode_program_bytes(&rv64_add_words());
    let rv64_td = TargetDescriptor::rv64im_default();
    let rv64_niche = classify_rv64_niche(&rv64_add_words(), false, CompositionStyle::Standalone);
    let budget = ParallelBudgetBounds {
        max_total_work: 1000,
        max_span: 500,
        max_aggregate_memory_bytes: rv64_td.max_mem_bytes * 4,
        max_total_messages: 32,
        max_cross_partition_effects: 0,
    };

    // 1. Component receipt with untrusted checker_mode MUST fail closed in verify_execution_plan_dag!
    write_cas_obj(&cas, &rv64_bin);
    write_cas_obj(&cas, b"exec_plan_dag_spec");
    let untrusted_checker_rcpt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did),
            rv64_td.clone(),
            sha256(&rv64_bin),
            rv64_bin.len() as u64,
            0,
            kid,
            TargetConeId::empty(),
            Vec::new(),
            "forged_untrusted_checker".into(),
            true,
            Some(sha256(b"exec_plan_dag_spec")),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 10, 0, 2, 0, 1, 0, 0),
            1,
            16,
            CompositionStyle::Standalone,
            rv64_niche,
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    write_cas_obj(&cas, &untrusted_checker_rcpt.body.canonical_json_bytes());
    atomic_write(
        &cas.receipt_path(untrusted_checker_rcpt.receipt_id),
        untrusted_checker_rcpt
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();
    let untrusted_plan = ExecutionPlanDescriptor::independent_for_target(
        &rv64_td,
        sha256(&rv64_bin),
        vec![ComponentBinding {
            receipt_id: untrusted_checker_rcpt.receipt_id,
            role: ComponentRole::Worker,
        }],
        1,
        2,
        0,
        0,
        budget,
    );
    let untrusted_res =
        cas.verify_execution_plan_dag(&untrusted_plan, None, kid, None, Some(2), Some(&root));
    assert!(
        matches!(untrusted_res, Err(CasError::CorruptReceipt { .. })),
        "untrusted checker_mode component receipt must fail closed, got {untrusted_res:?}"
    );

    // 2. CompilerAdmission receipt used as a worker component MUST fail closed in verify_execution_plan_dag!
    let compiler_rcpt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::CompilerAdmission,
            None,
            None,
            rv64_td.clone(),
            sha256(&rv64_bin),
            rv64_bin.len() as u64,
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
            CostBound::from_linear(0, 10, 0, 2, 0, 1, 0, 0),
            1,
            16,
            CompositionStyle::Standalone,
            rv64_niche,
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    write_cas_obj(&cas, &compiler_rcpt.body.canonical_json_bytes());
    atomic_write(
        &cas.receipt_path(compiler_rcpt.receipt_id),
        compiler_rcpt.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();
    let compiler_comp_plan = ExecutionPlanDescriptor::independent_for_target(
        &rv64_td,
        sha256(&rv64_bin),
        vec![ComponentBinding {
            receipt_id: compiler_rcpt.receipt_id,
            role: ComponentRole::Worker,
        }],
        1,
        2,
        0,
        0,
        budget,
    );
    let compiler_comp_res = cas
        .verify_execution_plan_dag(&compiler_comp_plan, None, kid, None, Some(2), Some(&root))
        .unwrap();
    assert!(
        matches!(
            compiler_comp_res,
            Err(RejectionReason::IncompatibleComponentReceipt { .. })
        ),
        "CompilerAdmission receipt as worker component must be rejected, got {compiler_comp_res:?}"
    );

    // 3. Direct malformed plans passed straight to verify_execution_plan_dag MUST NOT panic or bypass!
    let (valid_comp_rid, _, _) =
        install_serial_component(&cas, &root, bid, did, kid, "rv64im", &rv64_bin, true, 6);

    // 3a. worker_min > worker_max (would panic on clamp if unchecked!)
    let mut inverted_workers = ExecutionPlanDescriptor::independent_for_target(
        &rv64_td,
        sha256(&rv64_bin),
        vec![ComponentBinding {
            receipt_id: valid_comp_rid,
            role: ComponentRole::Worker,
        }],
        4,
        2,
        0,
        0,
        budget,
    );
    let inv_res = cas
        .verify_execution_plan_dag(&inverted_workers, None, kid, None, Some(4), Some(&root))
        .unwrap();
    assert!(matches!(
        inv_res,
        Err(RejectionReason::UnsupportedExecutionPlan(_))
    ));

    // 3b. Empty component_roles bypass attempt!
    inverted_workers.worker_min = 1;
    inverted_workers.worker_max = 2;
    inverted_workers.component_roles.clear();
    let empty_roles_res = cas
        .verify_execution_plan_dag(&inverted_workers, None, kid, None, Some(2), Some(&root))
        .unwrap();
    assert!(matches!(
        empty_roles_res,
        Err(RejectionReason::UnsupportedExecutionPlan(_))
    ));

    // 3c. Both component_receipts and component_roles empty!
    inverted_workers.component_receipts.clear();
    let empty_both_res = cas
        .verify_execution_plan_dag(&inverted_workers, None, kid, None, Some(2), Some(&root))
        .unwrap();
    assert!(matches!(
        empty_both_res,
        Err(RejectionReason::UnsupportedExecutionPlan(_))
    ));

    // 3d. Invalid budget (span > total_work) passed directly to verify_execution_plan_dag!
    let bad_budget_plan = ExecutionPlanDescriptor::independent_for_target(
        &rv64_td,
        sha256(&rv64_bin),
        vec![ComponentBinding {
            receipt_id: valid_comp_rid,
            role: ComponentRole::Worker,
        }],
        1,
        2,
        0,
        0,
        ParallelBudgetBounds {
            max_total_work: 100,
            max_span: 200, // span > total_work!
            max_aggregate_memory_bytes: rv64_td.max_mem_bytes * 2,
            max_total_messages: 16,
            max_cross_partition_effects: 0,
        },
    );
    let bad_budget_res = cas
        .verify_execution_plan_dag(&bad_budget_plan, None, kid, None, Some(2), Some(&root))
        .unwrap();
    assert!(matches!(
        bad_budget_res,
        Err(RejectionReason::ParallelBudgetExceeded(_))
    ));

    // 4. Parallel execution plan on non-AppAdmission receipts MUST fail validate_for_admission!
    let valid_indep = ExecutionPlanDescriptor::independent_for_target(
        &rv64_td,
        sha256(&rv64_bin),
        vec![ComponentBinding {
            receipt_id: valid_comp_rid,
            role: ComponentRole::Worker,
        }],
        1,
        2,
        0,
        0,
        budget,
    );
    for non_app_kind in [
        ReceiptKind::CompilerAdmission,
        ReceiptKind::CheckerAdmission,
    ] {
        let non_app_body = ReceiptBody::executable(
            non_app_kind,
            None,
            None,
            rv64_td.clone(),
            sha256(&rv64_bin),
            rv64_bin.len() as u64,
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
            CostBound::from_linear(0, 10, 0, 2, 0, 1, 0, 0),
            1,
            16,
            CompositionStyle::Standalone,
            rv64_niche,
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        )
        .with_execution_plan(valid_indep.clone());
        assert!(
            non_app_body.validate_for_admission().is_err(),
            "parallel execution plan must be rejected on {:?}",
            non_app_kind
        );
    }

    // AdapterAdmission with a parallel plan must also fail validate_for_admission!
    let adp_td = TargetDescriptor::wasm_frame_adapter();
    let adp_bin = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
    let adp_mods = wasm_scalar_modules();
    let adp_cone = target_cone_identity_digest(&root, &adp_mods).unwrap();
    let adp_par_plan = ExecutionPlanDescriptor::independent_for_target(
        &adp_td,
        sha256(&adp_bin),
        vec![ComponentBinding {
            receipt_id: valid_comp_rid,
            role: ComponentRole::Worker,
        }],
        1,
        2,
        0,
        0,
        ParallelBudgetBounds {
            max_total_work: 1000,
            max_span: 500,
            max_aggregate_memory_bytes: adp_td.max_mem_bytes * 2,
            max_total_messages: 16,
            max_cross_partition_effects: 0,
        },
    );
    let adp_body = ReceiptBody::executable(
        ReceiptKind::AdapterAdmission,
        None,
        None,
        adp_td,
        sha256(&adp_bin),
        adp_bin.len() as u64,
        0,
        kid,
        adp_cone,
        adp_mods,
        "root".into(),
        true,
        None,
        None,
        None,
        None,
        Vec::new(),
        CostBound::from_linear(0, 1, 0, 0, 0, 0, 0, 0),
        1,
        1,
        CompositionStyle::Standalone,
        classify_wasm_niche(&adp_bin, false, CompositionStyle::Standalone),
        6,
        6,
        kernel_names_6(),
        None,
        None,
        None,
    )
    .with_execution_plan(adp_par_plan);
    assert!(
        adp_body.validate_for_admission().is_err(),
        "parallel execution plan must be rejected on AdapterAdmission"
    );

    let _ = fs::remove_dir_all(&dir);
}
