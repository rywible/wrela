//! Comprehensive Tier 0A tests for TargetId, ExecutionPlanId, MemoryMode,
//! generic artifact binding, compatibility-aware candidate selection,
//! concurrent promotion, rollback, orphan GC safety, prooflib vs trusted
//! target-cone invalidation, and populated-archive selection latency.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::Instant;

use wrela_admit::cas::*;
use wrela_admit::elf::{
    ElfMode, Rv64ElfProfile, VerifiedRunOutput, encode_program_bytes,
    run_verified_binary_for_profile,
};
use wrela_admit::json::parse_json;
use wrela_admit::kernel_id::{
    CoreKernelId, TargetConeId, core_kernel_identity_digest, target_cone_identity_digest,
};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};

static TARGET_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn temp_dir(tag: &str) -> PathBuf {
    let seq = TARGET_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_target_sel_{tag}_{}_{}",
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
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

fn enc_addi(rd: u32, rs1: u32, imm12: i32) -> u32 {
    (((imm12 as u32) & 0x0fff) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x13
}

fn enc_add(rd: u32, rs1: u32, rs2: u32) -> u32 {
    ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x33
}

const NOP: u32 = 0x0000_0013;
const RET: u32 = 0x0000_8067;

/// Pure RV64 program returning `a + b` (a1 + a2 -> a0, status a1 = 0), optionally padded
/// with `nop_pad` leading NOP instructions to exceed the 64 KiB (1020-word) limit.
fn pure_add_words(nop_pad: usize) -> Vec<u32> {
    let mut words = Vec::with_capacity(nop_pad + 3);
    words.resize(nop_pad, NOP);
    words.push(enc_add(10, 11, 12)); // a0 = a1 + a2
    words.push(enc_addi(11, 0, 0)); // status = 0
    words.push(RET);
    words
}

fn fix_put_obj(store: &CasStore, bytes: &[u8]) -> Digest {
    let d = sha256(bytes);
    atomic_write(&store.object_path(d), bytes).unwrap();
    d
}

fn fix_put_export(store: &CasStore, raw: &[u8]) -> Digest {
    let d = CasStore::uncompressed_export_digest(raw).unwrap();
    let enc = CasStore::encode_export_for_storage(raw).unwrap();
    atomic_write(&store.object_path(d), &enc).unwrap();
    d
}

fn fix_put_receipt(store: &CasStore, r: &AdmissionReceipt) -> Digest {
    let canon = r.body.canonical_json_bytes();
    fix_put_obj(store, &canon);
    atomic_write(
        &store.receipt_path(r.receipt_id),
        r.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();
    r.receipt_id
}

fn fix_write_head(
    store: &CasStore,
    slot: &HeadSlot,
    target: Digest,
    prev: Option<Digest>,
    kid: CoreKernelId,
    cone: TargetConeId,
    reason: &str,
) -> Digest {
    let rec = InstallRecord {
        schema_version: 1,
        kind: slot.kind(),
        slot: slot.canonical_slot_key(),
        target_digest: target,
        prev_record_digest: prev,
        core_kernel_id: kid,
        target_cone_id: cone,
        reason: reason.into(),
    };
    let rd = fix_put_obj(store, &rec.to_json().to_canonical_string().into_bytes());
    atomic_write(
        &store.head_path(slot),
        ChecksummedHead::new(&slot.canonical_slot_key(), rd)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();
    rd
}

#[allow(clippy::too_many_arguments)]
fn build_app_receipt(
    bid: BehaviorId,
    did: DeployId,
    target_name: &str,
    words: &[u32],
    spec_bytes: &[u8],
    chal_bytes: &[u8],
    sol_bytes: &[u8],
    cost_const: u64,
    kid: CoreKernelId,
    target_cone_id: TargetConeId,
    target_cone_modules: Vec<String>,
    prooflib_deps: Vec<Digest>,
) -> (AdmissionReceipt, Vec<u8>) {
    let bin = encode_program_bytes(words);
    let target = TargetDescriptor::for_registered_target(target_name).unwrap();
    let mut body = ReceiptBody::executable_rv64(
        ReceiptKind::AppAdmission,
        Some(bid),
        Some(did),
        target,
        sha256(&bin),
        bin.len() as u64,
        (words.len() * 4) as u64,
        kid,
        target_cone_id,
        target_cone_modules,
        "root".into(),
        true,
        Some(sha256(spec_bytes)),
        Some(sha256(chal_bytes)),
        Some(sha256(sol_bytes)),
        None,
        prooflib_deps,
        CostBound::from_linear(0, cost_const, 0, 0, 0, 1, 0, 0),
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
    body.solution_source_digest = Some(sha256(&[b"src:".as_slice(), sol_bytes].concat()));
    (AdmissionReceipt::new(body, ReceiptTelemetry::now(1)), bin)
}

fn fix_index_candidate(
    store: &CasStore,
    r: &AdmissionReceipt,
    bin: &[u8],
    spec: &[u8],
    chal: &[u8],
    sol: &[u8],
    set_active: bool,
) -> Digest {
    fix_put_obj(store, bin);
    fix_put_obj(store, spec);
    fix_put_obj(store, &[b"src:".as_slice(), sol].concat());
    fix_put_export(store, chal);
    fix_put_export(store, sol);
    let rid = fix_put_receipt(store, r);
    let bid = r.body.behavior_id.unwrap();

    let arch_slot = HeadSlot::Archive(bid);
    let (prev_a, mut arch) = match store.read_head(&arch_slot).unwrap() {
        Some(h) => {
            let t = store
                .verify_install_chain(&arch_slot, h.record_digest)
                .unwrap()[0]
                .1
                .target_digest;
            (
                Some(h.record_digest),
                MapElitesArchive::from_json(&store.get_verified_json_object(t).unwrap()).unwrap(),
            )
        }
        None => (None, MapElitesArchive::new()),
    };
    arch.record(r.body.niche, r.body.to_candidate_metrics(rid));
    let ab = fix_put_obj(store, &arch.to_json().to_canonical_string().into_bytes());
    fix_write_head(
        store,
        &arch_slot,
        ab,
        prev_a,
        r.body.core_kernel_id,
        TargetConeId::empty(),
        "index archive",
    );

    let cand_slot = HeadSlot::Candidates(bid);
    let (prev_c, mut idx) = match store.read_candidate_index(bid).unwrap() {
        Some((rd, _, idx)) => (Some(rd), idx),
        None => (None, CandidateIndex::new(bid)),
    };
    let entry = r.body.to_candidate_index_entry(rid).unwrap();
    idx.insert_candidate(entry.clone());
    if set_active || idx.active_for_scope(&entry.scope_key()).is_none() {
        idx.set_active(&entry);
    }
    let ib = fix_put_obj(store, &idx.to_json().to_canonical_string().into_bytes());
    fix_write_head(
        store,
        &cand_slot,
        ib,
        prev_c,
        r.body.core_kernel_id,
        r.body.target_cone_id,
        "index candidate",
    );
    rid
}

#[test]
fn target_id_execution_plan_id_and_memory_mode_contracts() {
    // 1. Canonical TargetId determinism and distinctness across registered profiles.
    let t_64k = TargetDescriptor::for_registered_target("rv64im").unwrap();
    let t_16m = TargetDescriptor::for_registered_target("rv64im_standard_16m").unwrap();
    let t_64m = TargetDescriptor::for_registered_target("rv64im_bulk_64m").unwrap();
    let t_zbb = TargetDescriptor::for_registered_target("rv64im_zbb").unwrap();
    let t_rvv = TargetDescriptor::for_registered_target("rv64imv").unwrap();
    let t_zkr = TargetDescriptor::for_registered_target("rv64ima_zkr").unwrap();

    assert_eq!(t_64k.target_id(), t_64k.target_id());
    let ids = [
        t_64k.target_id(),
        t_16m.target_id(),
        t_64m.target_id(),
        t_zbb.target_id(),
        t_rvv.target_id(),
        t_zkr.target_id(),
    ];
    for i in 0..ids.len() {
        for j in (i + 1)..ids.len() {
            assert_ne!(
                ids[i], ids[j],
                "registered targets must have distinct TargetIds"
            );
        }
    }
    assert_eq!(
        TargetDescriptor::from_json(&t_16m.to_json()).unwrap(),
        t_16m
    );
    assert_eq!(
        t_16m.validate_registered().unwrap(),
        Rv64ElfProfile::Standard16m
    );
    assert_eq!(
        t_64m.validate_registered().unwrap(),
        Rv64ElfProfile::Bulk64m
    );

    // 2. Unrecognized or restricted targets fail closed.
    for bad in [
        "wasm_frame_adapter",
        "wasm_relaxed_simd",
        "x86_64",
        "unknown_target",
        "rv64im_unknown",
    ] {
        assert!(
            TargetDescriptor::for_registered_target(bad).is_err(),
            "unrecognized or restricted target '{bad}' must fail closed"
        );
    }

    // 3. MemoryMode permits "private" and checked Level 3 "shared_regions"; unknowns fail closed.
    assert_eq!(MemoryMode::parse("private").unwrap(), MemoryMode::Private);
    assert_eq!(MemoryMode::Private.as_str(), "private");
    assert_eq!(
        MemoryMode::parse("shared_regions").unwrap(),
        MemoryMode::SharedRegions
    );
    assert_eq!(MemoryMode::SharedRegions.as_str(), "shared_regions");
    for bad in ["shared", "private_legacy", ""] {
        assert!(
            MemoryMode::parse(bad).is_err(),
            "memory mode '{bad}' must fail closed"
        );
    }

    // 4. ExecutionPlanDescriptor serial base case vs non-serial / missing / substituted plans.
    let art = sha256(b"artifact_bytes_a");
    let art_b = sha256(b"artifact_bytes_b");
    let plan = ExecutionPlanDescriptor::serial_for_target(&t_16m, art, 0);
    assert!(plan.is_supported_serial());
    assert_eq!(plan.kind, EXEC_PLAN_KIND_SERIAL);
    assert_eq!((plan.worker_min, plan.worker_max), (1, 1));
    assert!(plan.component_receipts.is_empty());
    plan.validate_serial(t_16m.target_id(), art, &t_16m)
        .unwrap();
    assert_eq!(
        ExecutionPlanDescriptor::from_json(&plan.to_json()).unwrap(),
        plan
    );

    let mut parallel_plan = plan.clone();
    parallel_plan.kind = "parallel".into();
    assert!(
        parallel_plan
            .validate_serial(t_16m.target_id(), art, &t_16m)
            .is_err()
    );

    let mut multi_worker = plan.clone();
    multi_worker.worker_max = 4;
    assert!(
        multi_worker
            .validate_serial(t_16m.target_id(), art, &t_16m)
            .is_err()
    );

    let mut with_comp = plan.clone();
    with_comp
        .component_receipts
        .push(sha256(b"missing_component"));
    assert!(
        with_comp
            .validate_serial(t_16m.target_id(), art, &t_16m)
            .is_err()
    );

    // Substituted target or artifact digest fails closed.
    assert!(
        plan.validate_serial(t_64k.target_id(), art, &t_64k)
            .is_err()
    );
    assert!(
        plan.validate_serial(t_16m.target_id(), art_b, &t_16m)
            .is_err()
    );
}

#[test]
fn two_rv64_profiles_one_behavior_live_execution_and_large_16m_64m_decode() {
    let dir = temp_dir("multi_profile_exec");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&repo_root()).unwrap();
    let bid = BehaviorId::new(sha256(b"shared_behavior_add_two"));
    let did_64k = DeployId::new(sha256(b"deploy_64k"));
    let did_16m = DeployId::new(sha256(b"deploy_16m"));
    let did_64m = DeployId::new(sha256(b"deploy_64m"));

    // Three real RV64 profiles for ONE BehaviorId:
    // - rv64im: 3 words (fits in 64 KiB)
    // - rv64im_standard_16m: 1203 words (> 1020 words, requires Standard16m decode & ELF layout!)
    // - rv64im_bulk_64m: 1403 words (> 1020 words, requires Bulk64m decode & ELF layout!)
    let w_64k = pure_add_words(0);
    let w_16m = pure_add_words(1200);
    let w_64m = pure_add_words(1400);
    assert!(w_16m.len() > wrela_admit::elf::MAX_PROGRAM_WORDS);
    assert!(w_64m.len() > wrela_admit::elf::MAX_PROGRAM_WORDS);

    let (r_64k, b_64k) = build_app_receipt(
        bid,
        did_64k,
        "rv64im",
        &w_64k,
        b"spec_64k",
        b"chal_64k",
        b"sol_64k",
        10,
        kid,
        TargetConeId::empty(),
        Vec::new(),
        Vec::new(),
    );
    let (r_16m, b_16m) = build_app_receipt(
        bid,
        did_16m,
        "rv64im_standard_16m",
        &w_16m,
        b"spec_16m",
        b"chal_16m",
        b"sol_16m",
        1210,
        kid,
        TargetConeId::empty(),
        Vec::new(),
        Vec::new(),
    );
    let (r_64m, b_64m) = build_app_receipt(
        bid,
        did_64m,
        "rv64im_bulk_64m",
        &w_64m,
        b"spec_64m",
        b"chal_64m",
        b"sol_64m",
        1410,
        kid,
        TargetConeId::empty(),
        Vec::new(),
        Vec::new(),
    );

    let rid_64k = fix_index_candidate(
        &cas,
        &r_64k,
        &b_64k,
        b"spec_64k",
        b"chal_64k",
        b"sol_64k",
        true,
    );
    let rid_16m = fix_index_candidate(
        &cas,
        &r_16m,
        &b_16m,
        b"spec_16m",
        b"chal_16m",
        b"sol_16m",
        true,
    );
    let rid_64m = fix_index_candidate(
        &cas,
        &r_64m,
        &b_64m,
        b"spec_64m",
        b"chal_64m",
        b"sol_64m",
        true,
    );

    // Candidate index holds ALL 3 profiles simultaneously with 3 distinct active scopes.
    let (_, _, idx) = cas.read_candidate_index(bid).unwrap().unwrap();
    assert_eq!(idx.candidates.len(), 3);
    assert_eq!(idx.active_scopes.len(), 3);

    // Load and execute ALL THREE live under bwrap + seccomp + qemu-riscv64!
    for (target_name, expected_rid, expected_profile, expected_words, a, b) in [
        (
            "rv64im",
            rid_64k,
            Rv64ElfProfile::Standard64k,
            w_64k.len(),
            19u64,
            23u64,
        ),
        (
            "rv64im_standard_16m",
            rid_16m,
            Rv64ElfProfile::Standard16m,
            w_16m.len(),
            100u64,
            250u64,
        ),
        (
            "rv64im_bulk_64m",
            rid_64m,
            Rv64ElfProfile::Bulk64m,
            w_64m.len(),
            777u64,
            333u64,
        ),
    ] {
        let constraints = SelectionConstraints {
            target_name: Some(target_name.into()),
            ..Default::default()
        };
        let (raw_bytes, td, body) = cas
            .load_verified_executable(bid, &constraints, kid, Some(&repo_root()))
            .unwrap();
        assert_eq!(body.target_id, Some(td.target_id()));
        assert_eq!(body.memory_mode, MemoryMode::Private);
        assert_eq!(body.target_arch, "rv64");
        assert_eq!(body.isa_profile, td.isa_profile);
        assert_eq!(body.mem_profile, td.mem_profile);
        assert_eq!(body.artifact_format, "rv64_raw_words");
        assert_eq!(body.artifact_len as usize, raw_bytes.len());
        assert_eq!(body.artifact_sha256, sha256(&raw_bytes));

        let exec = cas
            .select_and_load_verified_executable(bid, &constraints, None, kid, Some(&repo_root()))
            .unwrap();
        assert_eq!(exec.receipt.receipt_id, expected_rid);
        let (exec_profile, exec_words) = exec.rv64_parts().unwrap();
        assert_eq!(exec_profile, expected_profile);
        assert_eq!(exec_words.len(), expected_words);

        let VerifiedRunOutput::Pure(out) = run_verified_binary_for_profile(
            exec_profile,
            exec_words,
            &[],
            ElfMode::Pure {
                meta_args: [a, b, 0, 0, 0],
                out_words: 0,
                out_is_array: false,
            },
            exec.target.allows_zkr(),
        )
        .unwrap() else {
            panic!("expected Pure output");
        };
        assert_eq!(out.scalar, a + b, "{target_name} return mismatch");
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn fail_closed_selection_refusals_and_pinned_receipt_compatibility() {
    let dir = temp_dir("refusals");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&repo_root()).unwrap();
    let bid = BehaviorId::new(sha256(b"behavior_refusals"));
    let did = DeployId::new(sha256(b"deploy_refusals"));

    let w_64k = pure_add_words(0);
    let w_zbb = pure_add_words(1);
    let w_16m = pure_add_words(1200);

    let (r_64k, b_64k) = build_app_receipt(
        bid,
        did,
        "rv64im",
        &w_64k,
        b"spec_a",
        b"chal_a",
        b"sol_a",
        50,
        kid,
        TargetConeId::empty(),
        Vec::new(),
        Vec::new(),
    );
    let (r_zbb, b_zbb) = build_app_receipt(
        bid,
        did,
        "rv64im_zbb",
        &w_zbb,
        b"spec_b",
        b"chal_b",
        b"sol_b",
        20,
        kid,
        TargetConeId::empty(),
        Vec::new(),
        Vec::new(),
    );
    let (r_16m, b_16m) = build_app_receipt(
        bid,
        did,
        "rv64im_standard_16m",
        &w_16m,
        b"spec_c",
        b"chal_c",
        b"sol_c",
        100,
        kid,
        TargetConeId::empty(),
        Vec::new(),
        Vec::new(),
    );

    let rid_64k = fix_index_candidate(&cas, &r_64k, &b_64k, b"spec_a", b"chal_a", b"sol_a", true);
    let rid_zbb = fix_index_candidate(&cas, &r_zbb, &b_zbb, b"spec_b", b"chal_b", b"sol_b", true);
    let rid_16m = fix_index_candidate(&cas, &r_16m, &b_16m, b"spec_c", b"chal_c", b"sol_c", true);

    // 1. Unsupported ABI fails closed with UnsupportedAbi.
    let err = cas
        .select_candidate(
            bid,
            &SelectionConstraints {
                guest_abi: Some("wasm_c_abi".into()),
                ..Default::default()
            },
            None,
            kid,
            Some(&repo_root()),
        )
        .unwrap_err();
    match err {
        CasError::SelectionFailed { rejected, .. } => {
            assert_eq!(rejected.len(), 3);
            assert!(
                rejected
                    .iter()
                    .all(|r| matches!(r.reason, RejectionReason::UnsupportedAbi { .. }))
            );
        }
        other => panic!("expected SelectionFailed(UnsupportedAbi), got {other:?}"),
    }

    // 2. Host capability probe rejects incompatible candidate (and can NEVER upgrade a receipt).
    let mut host_no_zbb = HostCapabilities::rv64_default();
    host_no_zbb.supported_features = ["rv64im"].into_iter().map(String::from).collect();
    host_no_zbb.max_mem_bytes = Some(65_536);
    let err = cas
        .select_candidate(
            bid,
            &SelectionConstraints {
                target_name: Some("rv64im_zbb".into()),
                ..Default::default()
            },
            Some(&host_no_zbb),
            kid,
            Some(&repo_root()),
        )
        .unwrap_err();
    match err {
        CasError::SelectionFailed { rejected, .. } => {
            assert!(rejected.iter().any(|r| r.receipt_id == rid_zbb
                && matches!(r.reason, RejectionReason::HostCapabilityRejected(_))));
        }
        other => panic!("expected HostCapabilityRejected, got {other:?}"),
    }

    // 3. Missing ISA feature constraint rejects zbb candidate cleanly.
    let err = cas
        .select_candidate(
            bid,
            &SelectionConstraints {
                target_name: Some("rv64im_zbb".into()),
                supported_features: Some(BTreeSet::from(["rv64im".to_string()])),
                ..Default::default()
            },
            None,
            kid,
            Some(&repo_root()),
        )
        .unwrap_err();
    match err {
        CasError::SelectionFailed { rejected, .. } => {
            assert!(rejected.iter().any(|r| r.receipt_id == rid_zbb
                && matches!(r.reason, RejectionReason::MissingIsaFeature { .. })));
        }
        other => panic!("expected MissingIsaFeature, got {other:?}"),
    }

    // 4. Unsupported memory mode ("shared_regions") fails closed.
    let err = cas
        .select_candidate(
            bid,
            &SelectionConstraints {
                memory_mode: Some("shared_regions".into()),
                ..Default::default()
            },
            None,
            kid,
            Some(&repo_root()),
        )
        .unwrap_err();
    match err {
        CasError::SelectionFailed { rejected, .. } => {
            assert!(
                rejected
                    .iter()
                    .all(|r| matches!(r.reason, RejectionReason::UnsupportedMemoryMode(_)))
            );
        }
        other => panic!("expected UnsupportedMemoryMode, got {other:?}"),
    }

    // 5. Unknown/parallel ExecutionPlanKind and unknown ExecutionPlanId fail closed.
    let err = cas
        .select_candidate(
            bid,
            &SelectionConstraints {
                execution_plan_kind: Some("parallel".into()),
                ..Default::default()
            },
            None,
            kid,
            Some(&repo_root()),
        )
        .unwrap_err();
    match err {
        CasError::SelectionFailed { rejected, .. } => {
            assert!(
                rejected
                    .iter()
                    .all(|r| matches!(r.reason, RejectionReason::UnsupportedExecutionPlan(_)))
            );
        }
        other => panic!("expected UnsupportedExecutionPlan, got {other:?}"),
    }
    let unknown_plan_id = ExecutionPlanId::new(sha256(b"unknown_parallel_plan"));
    let err = cas
        .select_candidate(
            bid,
            &SelectionConstraints {
                execution_plan_id: Some(unknown_plan_id),
                ..Default::default()
            },
            None,
            kid,
            Some(&repo_root()),
        )
        .unwrap_err();
    assert!(matches!(err, CasError::SelectionFailed { .. }));

    // 6. Unrecognized target fails closed.
    let err = cas
        .select_candidate(
            bid,
            &SelectionConstraints {
                target_name: Some("wasm_relaxed_simd".into()),
                ..Default::default()
            },
            None,
            kid,
            Some(&repo_root()),
        )
        .unwrap_err();
    match err {
        CasError::SelectionFailed { rejected, .. } => {
            assert!(
                rejected
                    .iter()
                    .all(|r| matches!(r.reason, RejectionReason::UnrecognizedTarget(_)))
            );
        }
        other => panic!("expected UnrecognizedTarget, got {other:?}"),
    }

    // 7. Exceeded budget fails closed.
    let err = cas
        .select_candidate(
            bid,
            &SelectionConstraints {
                max_total_steps: Some(5),
                ..Default::default()
            },
            None,
            kid,
            Some(&repo_root()),
        )
        .unwrap_err();
    match err {
        CasError::SelectionFailed { rejected, .. } => {
            assert!(
                rejected
                    .iter()
                    .all(|r| matches!(r.reason, RejectionReason::BudgetExceeded { .. }))
            );
        }
        other => panic!("expected BudgetExceeded, got {other:?}"),
    }

    // 8. Pinned --receipt succeeds when compatible and FAILS CLOSED when incompatible.
    let pinned_ok = cas
        .select_candidate(
            bid,
            &SelectionConstraints {
                pinned_receipt_id: Some(rid_16m),
                target_name: Some("rv64im_standard_16m".into()),
                ..Default::default()
            },
            None,
            kid,
            Some(&repo_root()),
        )
        .unwrap();
    assert_eq!(pinned_ok.selected.receipt_id, rid_16m);

    // Pinning rid_16m while requiring rv64im MUST fail closed (pinning never bypasses compatibility!).
    assert!(
        cas.select_candidate(
            bid,
            &SelectionConstraints {
                pinned_receipt_id: Some(rid_16m),
                target_name: Some("rv64im".into()),
                ..Default::default()
            },
            None,
            kid,
            Some(&repo_root()),
        )
        .is_err()
    );
    // Pinning rid_16m under host_no_zbb (max_mem_bytes = 64 KiB) MUST fail closed!
    assert!(
        cas.select_candidate(
            bid,
            &SelectionConstraints {
                pinned_receipt_id: Some(rid_16m),
                ..Default::default()
            },
            Some(&host_no_zbb),
            kid,
            Some(&repo_root()),
        )
        .is_err()
    );

    // 9. Missing component receipt & substituted execution plan rejected at receipt validation & selection!
    let mut bad_comp_body = r_64k.body.clone();
    if let Some(ref mut ep) = bad_comp_body.execution_plan {
        ep.component_receipts.push(sha256(b"nonexistent_component"));
        bad_comp_body.execution_plan_id = Some(ep.execution_plan_id());
    }
    assert!(
        bad_comp_body.validate_for_admission().is_err(),
        "non-empty component_receipts must fail admission validation"
    );
    // Even if somehow indexed directly in .cas/, `select_candidate` refuses it fail-closed with MissingComponentReceipt!
    let bad_comp_rcpt = AdmissionReceipt::new(bad_comp_body, ReceiptTelemetry::now(2));
    let bad_comp_rid = fix_index_candidate(
        &cas,
        &bad_comp_rcpt,
        &b_64k,
        b"spec_a",
        b"chal_a",
        b"sol_a",
        false,
    );
    let comp_err = cas
        .select_candidate(
            bid,
            &SelectionConstraints {
                pinned_receipt_id: Some(bad_comp_rid),
                ..Default::default()
            },
            None,
            kid,
            Some(&repo_root()),
        )
        .unwrap_err();
    match comp_err {
        CasError::SelectionFailed { rejected, .. } => {
            assert!(
                rejected.iter().any(|r| r.receipt_id == bad_comp_rid
                    && matches!(r.reason, RejectionReason::MissingComponentReceipt(_))),
                "expected MissingComponentReceipt, got {rejected:?}"
            );
        }
        other => panic!("expected SelectionFailed(MissingComponentReceipt), got {other:?}"),
    }

    let mut subst_plan_body = r_64k.body.clone();
    if let Some(ref mut ep) = subst_plan_body.execution_plan {
        ep.artifact_digest = sha256(b"substituted_other_binary");
        subst_plan_body.execution_plan_id = Some(ep.execution_plan_id());
    }
    assert!(
        subst_plan_body.validate_bindings().is_err(),
        "substituted execution plan artifact_digest must fail receipt validation"
    );
    assert!(
        subst_plan_body.validate_for_admission().is_err(),
        "substituted execution plan artifact_digest must fail admission validation"
    );

    // 10. Tampered artifact blob fails closed IMMEDIATELY with CorruptObject (never silently falls back!).
    let mut tampered = b_64k.clone();
    tampered[0] ^= 0xff;
    atomic_write(&cas.object_path(r_64k.body.artifact_sha256), &tampered).unwrap();
    let corrupt_err = cas
        .select_candidate(
            bid,
            &SelectionConstraints {
                pinned_receipt_id: Some(rid_64k),
                ..Default::default()
            },
            None,
            kid,
            Some(&repo_root()),
        )
        .unwrap_err();
    assert!(
        matches!(corrupt_err, CasError::CorruptObject { .. }),
        "tampered artifact must fail closed with CorruptObject, got {corrupt_err:?}"
    );

    // Restore artifact, then tamper receipt file directly -> CorruptReceipt!
    atomic_write(&cas.object_path(r_64k.body.artifact_sha256), &b_64k).unwrap();
    let mut bad_rcpt = fs::read(cas.receipt_path(rid_64k)).unwrap();
    bad_rcpt.push(b' ');
    bad_rcpt.extend_from_slice(b"corrupt");
    atomic_write(&cas.receipt_path(rid_64k), &bad_rcpt).unwrap();
    let corrupt_rcpt_err = cas
        .select_candidate(
            bid,
            &SelectionConstraints {
                pinned_receipt_id: Some(rid_64k),
                ..Default::default()
            },
            None,
            kid,
            Some(&repo_root()),
        )
        .unwrap_err();
    assert!(
        matches!(corrupt_rcpt_err, CasError::CorruptReceipt { .. }),
        "tampered receipt must fail closed with CorruptReceipt, got {corrupt_rcpt_err:?}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn concurrent_promotion_rollback_and_orphan_recovery() {
    let dir = temp_dir("concurrent_promote");
    let cas = CasStore::new(dir.join(".cas"));
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).unwrap();
    let bid = BehaviorId::new(sha256(b"behavior_concurrent_promote"));
    let did = DeployId::new(sha256(b"deploy_concurrent_promote"));
    let admit_bin = env!("CARGO_BIN_EXE_wrela-admit");

    // Seed 2 candidates (slower genesis + faster promotable candidate) across 5 distinct target scopes
    // PLUS 4 progressively faster candidates in `rv64im` so we stress BOTH lock-protected multi-scope
    // concurrent promotions (all 5 sibling scopes MUST succeed with zero lost updates) AND concurrent
    // monotone-dominance races within one scope!
    let sibling_targets = [
        "rv64im_standard_16m",
        "rv64im_bulk_64m",
        "rv64im_zbb",
        "rv64imv",
        "rv64ima_zkr",
    ];
    let mut rv64_rids = Vec::new();
    for i in 0u64..4 {
        let w = pure_add_words(i as usize);
        let spec = format!("spec_rv64_{i}").into_bytes();
        let chal = format!("chal_rv64_{i}").into_bytes();
        let sol = format!("sol_rv64_{i}").into_bytes();
        let (r, b) = build_app_receipt(
            bid,
            did,
            "rv64im",
            &w,
            &spec,
            &chal,
            &sol,
            100 - i * 5,
            kid,
            TargetConeId::empty(),
            Vec::new(),
            Vec::new(),
        );
        let rid = fix_index_candidate(&cas, &r, &b, &spec, &chal, &sol, i == 0);
        rv64_rids.push(rid);
    }

    let mut sibling_promoted_rids = Vec::new();
    for (ti, tname) in sibling_targets.iter().enumerate() {
        let base_pad = if *tname == "rv64im_standard_16m" || *tname == "rv64im_bulk_64m" {
            1200
        } else {
            10 + ti * 2
        };
        for step in 0u64..2 {
            let w = pure_add_words(base_pad + step as usize);
            let spec = format!("spec_{tname}_{step}").into_bytes();
            let chal = format!("chal_{tname}_{step}").into_bytes();
            let sol = format!("sol_{tname}_{step}").into_bytes();
            let (r, b) = build_app_receipt(
                bid,
                did,
                tname,
                &w,
                &spec,
                &chal,
                &sol,
                200 - step * 10,
                kid,
                TargetConeId::empty(),
                Vec::new(),
                Vec::new(),
            );
            let rid = fix_index_candidate(&cas, &r, &b, &spec, &chal, &sol, step == 0);
            if step == 1 {
                sibling_promoted_rids.push((*tname, rid));
            }
        }
    }
    let m16_promoted_rid = sibling_promoted_rids[0].1;

    let (_, lineage_before, _) = cas.read_candidate_index(bid).unwrap().unwrap();

    // Concurrent multi-threaded promotions via the real Tier 0A `wrela-admit promote` binary!
    let mut sibling_handles = Vec::new();
    for &(tname, rid) in &sibling_promoted_rids {
        let cas_root = cas.root().to_path_buf();
        let repo = root.clone();
        let bin = admit_bin.to_string();
        let bid_hex = bid.to_hex();
        let rid_hex = rid.to_hex();
        sibling_handles.push(thread::spawn(move || {
            let out = Command::new(&bin)
                .args([
                    "promote",
                    "--behavior-id",
                    &bid_hex,
                    "--receipt",
                    &rid_hex,
                    "--cas",
                    cas_root.to_str().unwrap(),
                    "--root",
                    repo.to_str().unwrap(),
                ])
                .output()
                .unwrap();
            assert!(
                out.status.success(),
                "concurrent sibling promote failed for {tname} ({rid_hex}): {}",
                String::from_utf8_lossy(&out.stderr)
            );
        }));
    }

    // Simultaneously race 3 competing promotions in the `rv64im` scope: every thread must either
    // succeed monotonically or receive a clean dominance rejection (ZERO lock/corruption errors!).
    let mut race_handles = Vec::new();
    for &rid in &rv64_rids[1..] {
        let cas_root = cas.root().to_path_buf();
        let repo = root.clone();
        let bin = admit_bin.to_string();
        let bid_hex = bid.to_hex();
        let rid_hex = rid.to_hex();
        race_handles.push(thread::spawn(move || {
            let out = Command::new(&bin)
                .args([
                    "promote",
                    "--behavior-id",
                    &bid_hex,
                    "--receipt",
                    &rid_hex,
                    "--cas",
                    cas_root.to_str().unwrap(),
                    "--root",
                    repo.to_str().unwrap(),
                ])
                .output()
                .unwrap();
            if out.status.success() {
                true
            } else {
                let err = String::from_utf8_lossy(&out.stderr);
                assert!(
                    err.contains("promotion rejected") || err.contains("dominate"),
                    "unexpected non-dominance error during concurrent race for {rid_hex}: {err}"
                );
                false
            }
        }));
    }
    for h in sibling_handles {
        h.join().unwrap();
    }
    let mut rv64_succeeded = 0usize;
    for h in race_handles {
        if h.join().unwrap() {
            rv64_succeeded += 1;
        }
    }
    assert!(
        rv64_succeeded >= 1,
        "at least the strictly best rv64im candidate must win the concurrent race"
    );

    // Zero lost updates, zero torn files, full hash-chained lineage!
    let (_, lineage_after, idx_after) = cas.read_candidate_index(bid).unwrap().unwrap();
    assert_eq!(idx_after.candidates.len(), 14);
    assert_eq!(idx_after.active_scopes.len(), 6);
    assert_eq!(
        lineage_after,
        lineage_before + sibling_promoted_rids.len() + rv64_succeeded,
        "every accepted concurrent promotion must append to the InstallRecord chain with zero lost updates"
    );

    let rv64_scope = CandidateScopeKey {
        target_id: TargetDescriptor::for_registered_target("rv64im")
            .unwrap()
            .target_id(),
        plan_kind: EXEC_PLAN_KIND_SERIAL.into(),
        memory_mode: MemoryMode::Private,
    };
    let m16_scope = CandidateScopeKey {
        target_id: TargetDescriptor::for_registered_target("rv64im_standard_16m")
            .unwrap()
            .target_id(),
        plan_kind: EXEC_PLAN_KIND_SERIAL.into(),
        memory_mode: MemoryMode::Private,
    };
    let rv64_active_before_rb = idx_after
        .active_for_scope(&rv64_scope)
        .unwrap()
        .active_receipt_id;
    assert_eq!(
        rv64_active_before_rb, rv64_rids[3],
        "strictly best rv64im candidate must be active after concurrent race"
    );
    let rv64_prev_expected = idx_after
        .active_for_scope(&rv64_scope)
        .unwrap()
        .history
        .iter()
        .rev()
        .skip(1)
        .copied()
        .find(|&h| h != rv64_active_before_rb)
        .unwrap();
    let m16_active_before_rb = idx_after
        .active_for_scope(&m16_scope)
        .unwrap()
        .active_receipt_id;
    assert_eq!(m16_active_before_rb, m16_promoted_rid);

    // Rollback rv64im scope by `--target rv64im` -> reverts rv64im, leaves 16m untouched, grows lineage!
    let rb_out = Command::new(admit_bin)
        .args([
            "rollback",
            "--behavior-id",
            &bid.to_hex(),
            "--target",
            "rv64im",
            "--cas",
            cas.root().to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--reason",
            "regression rollback test",
        ])
        .output()
        .unwrap();
    assert!(
        rb_out.status.success(),
        "rollback failed: {}",
        String::from_utf8_lossy(&rb_out.stderr)
    );
    let rb_json = parse_json(std::str::from_utf8(&rb_out.stdout).unwrap()).unwrap();
    assert_eq!(
        rb_json.get("active_receipt_id").unwrap().as_str().unwrap(),
        rv64_prev_expected.to_hex()
    );
    assert_eq!(
        rb_json
            .get("previous_receipt_id")
            .unwrap()
            .as_str()
            .unwrap(),
        rv64_active_before_rb.to_hex()
    );
    assert_eq!(
        rb_json.get("lineage_len").unwrap().as_u64().unwrap() as usize,
        lineage_after + 1
    );

    // Sibling 16m scope must be completely untouched, while rv64im selects the rolled-back receipt!
    let sel_rv64 = cas
        .select_candidate(
            bid,
            &SelectionConstraints {
                target_name: Some("rv64im".into()),
                ..Default::default()
            },
            None,
            kid,
            Some(&root),
        )
        .unwrap();
    assert_eq!(sel_rv64.selected.receipt_id, rv64_prev_expected);

    let sel_16m = cas
        .select_candidate(
            bid,
            &SelectionConstraints {
                target_name: Some("rv64im_standard_16m".into()),
                ..Default::default()
            },
            None,
            kid,
            Some(&root),
        )
        .unwrap();
    assert_eq!(sel_16m.selected.receipt_id, m16_promoted_rid);

    // Rollback explicitly to rv64_rids[0] by `--receipt`.
    let rb_explicit = Command::new(admit_bin)
        .args([
            "rollback",
            "--behavior-id",
            &bid.to_hex(),
            "--receipt",
            &rv64_rids[0].to_hex(),
            "--cas",
            cas.root().to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        rb_explicit.status.success(),
        "explicit receipt rollback failed: {}",
        String::from_utf8_lossy(&rb_explicit.stderr)
    );
    let sel_rv64_0 = cas
        .select_candidate(
            bid,
            &SelectionConstraints {
                target_name: Some("rv64im".into()),
                ..Default::default()
            },
            None,
            kid,
            Some(&root),
        )
        .unwrap();
    assert_eq!(sel_rv64_0.selected.receipt_id, rv64_rids[0]);

    // Orphan detection: deleting heads/candidates/<bid> MUST trigger RecoveryRequired,
    // and `wrela-admit recover` restores ALL indexed candidates!
    fs::remove_file(cas.head_path(&HeadSlot::Candidates(bid))).unwrap();
    let orphan_err = cas
        .select_candidate(
            bid,
            &SelectionConstraints::default(),
            None,
            kid,
            Some(&root),
        )
        .unwrap_err();
    assert!(
        matches!(orphan_err, CasError::RecoveryRequired { .. }),
        "missing candidate index head with verified receipts must fail with RecoveryRequired, got {orphan_err:?}"
    );

    let rec_out = Command::new(admit_bin)
        .args([
            "recover",
            "--behavior-id",
            &bid.to_hex(),
            "--receipt",
            &rv64_rids[0].to_hex(),
            "--cas",
            cas.root().to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        rec_out.status.success(),
        "recover failed: {}",
        String::from_utf8_lossy(&rec_out.stderr)
    );
    let (_, _, recovered_idx) = cas.read_candidate_index(bid).unwrap().unwrap();
    assert_eq!(
        recovered_idx.candidates.len(),
        14,
        "recover must re-index all 14 verified candidate receipts"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn prooflib_head_edit_preserves_receipts_while_trusted_target_cone_edit_invalidates() {
    let dir = temp_dir("prooflib_vs_cone");
    let fake_repo = dir.join("repo");
    let q_rel = "lean/targets/WrelaTargets/Domain/Quantum.lean";
    let q_path = fake_repo.join(q_rel);
    fs::create_dir_all(q_path.parent().unwrap()).unwrap();
    fs::write(&q_path, "-- quantum target original\n").unwrap();

    let cas = CasStore::new(dir.join(".cas"));
    let kid = CoreKernelId::new(sha256(b"test_core_kernel_id"));
    let cone_modules = vec!["WrelaTargets.Domain.Quantum".to_string()];
    let cone_id = target_cone_identity_digest(&fake_repo, &cone_modules).unwrap();

    // Seed two prooflib receipts and point heads/prooflib at prooflib_1.
    let pl1_obj = fix_put_obj(&cas, b"prooflib_bundle_a");
    let pl2_obj = fix_put_obj(&cas, b"prooflib_bundle_b");
    let mk_prooflib_rcpt = |obj: Digest, len: u64, ts: u64| {
        AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 1,
                kind: ReceiptKind::ProoflibAdmission,
                behavior_id: None,
                deploy_id: None,
                target_id: None,
                target_descriptor: None,
                execution_plan_id: None,
                execution_plan: None,
                memory_mode: MemoryMode::Private,
                target_arch: "lean".into(),
                isa_profile: "lean".into(),
                mem_profile: "none".into(),
                artifact_format: "prooflib_manifest".into(),
                artifact_sha256: obj,
                artifact_len: len,
                core_kernel_id: kid,
                target_cone_id: TargetConeId::empty(),
                target_modules: Vec::new(),
                checker_mode: "root".into(),
                sandboxed: true,
                spec_digest: None,
                challenge_export_digest: None,
                proof_export_digest: None,
                solution_source_digest: None,
                stdlib_digest: None,
                prooflib_deps: Vec::new(),
                cost_bound: CostBound::zero(),
                min_n: 0,
                representative_n: 0,
                representative_cost: CostVec {
                    alu: 0,
                    mem: 0,
                    branch: 0,
                    mul_div: 0,
                },
                composition_style: CompositionStyle::Standalone,
                niche: classify_rv64_niche(&[RET], false, CompositionStyle::Standalone),
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: six_kernels(),
                source_authority: None,
                checker_version: None,
                authored_provenance: None,
            },
            ReceiptTelemetry::now(ts),
        )
    };
    let pl1_rcpt = mk_prooflib_rcpt(pl1_obj, b"prooflib_bundle_a".len() as u64, 1);
    let pl2_rcpt = mk_prooflib_rcpt(pl2_obj, b"prooflib_bundle_b".len() as u64, 2);
    let pl1_id = fix_put_receipt(&cas, &pl1_rcpt);
    let pl2_id = fix_put_receipt(&cas, &pl2_rcpt);
    let pl_head_1 = fix_write_head(
        &cas,
        &HeadSlot::Prooflib,
        pl1_id,
        None,
        kid,
        TargetConeId::empty(),
        "install prooflib a",
    );

    // Admit two behaviors:
    // - bid_target: uses prooflib_1 provenance AND depends on WrelaTargets/Domain/Quantum.lean
    // - bid_plain: uses prooflib_1 provenance AND has empty target cone (plain RV64IM)
    let bid_target = BehaviorId::new(sha256(b"behavior_quantum_dep"));
    let bid_plain = BehaviorId::new(sha256(b"behavior_plain_rv64"));
    let did = DeployId::new(sha256(b"deploy_cone_test"));
    let words = pure_add_words(0);

    let (r_target, b_target) = build_app_receipt(
        bid_target,
        did,
        "rv64im",
        &words,
        b"spec_q",
        b"chal_q",
        b"sol_q",
        10,
        kid,
        cone_id,
        cone_modules.clone(),
        vec![pl1_id],
    );
    let (r_plain, b_plain) = build_app_receipt(
        bid_plain,
        did,
        "rv64im",
        &words,
        b"spec_p",
        b"chal_p",
        b"sol_p",
        10,
        kid,
        TargetConeId::empty(),
        Vec::new(),
        vec![pl1_id],
    );
    let rid_target = fix_index_candidate(
        &cas, &r_target, &b_target, b"spec_q", b"chal_q", b"sol_q", true,
    );
    let rid_plain = fix_index_candidate(
        &cas, &r_plain, &b_plain, b"spec_p", b"chal_p", b"sol_p", true,
    );

    // 1. Editing `.cas/heads/prooflib` to pl2_id MUST leave BOTH prior admitted receipts valid!
    fix_write_head(
        &cas,
        &HeadSlot::Prooflib,
        pl2_id,
        Some(pl_head_1),
        kid,
        TargetConeId::empty(),
        "update prooflib head to b",
    );
    let sel_t = cas
        .select_candidate(
            bid_target,
            &SelectionConstraints::default(),
            None,
            kid,
            Some(&fake_repo),
        )
        .unwrap();
    assert_eq!(sel_t.selected.receipt_id, rid_target);
    let sel_p = cas
        .select_candidate(
            bid_plain,
            &SelectionConstraints::default(),
            None,
            kid,
            Some(&fake_repo),
        )
        .unwrap();
    assert_eq!(sel_p.selected.receipt_id, rid_plain);

    // 2. Editing the trusted target dependency file MUST invalidate bid_target (TargetConeIdMismatch)
    //    while leaving bid_plain 100% VALID!
    fs::write(&q_path, "-- quantum target edited!\n").unwrap();
    let err_t = cas
        .select_candidate(
            bid_target,
            &SelectionConstraints::default(),
            None,
            kid,
            Some(&fake_repo),
        )
        .unwrap_err();
    match err_t {
        CasError::SelectionFailed { rejected, .. } => {
            assert!(
                rejected
                    .iter()
                    .any(|r| matches!(r.reason, RejectionReason::TargetConeIdMismatch { .. })),
                "expected TargetConeIdMismatch rejection, got {rejected:?}"
            );
        }
        CasError::TargetConeIdMismatch { .. } => {}
        other => panic!("expected TargetConeIdMismatch, got {other:?}"),
    }

    let sel_p_still_ok = cas
        .select_candidate(
            bid_plain,
            &SelectionConstraints::default(),
            None,
            kid,
            Some(&fake_repo),
        )
        .unwrap();
    assert_eq!(sel_p_still_ok.selected.receipt_id, rid_plain);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn populated_archive_selection_latency_benchmark() {
    let dir = temp_dir("selection_bench");
    let cas = CasStore::new(dir.join(".cas"));
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).unwrap();
    let bid = BehaviorId::new(sha256(b"behavior_populated_archive_bench"));
    let did = DeployId::new(sha256(b"deploy_populated_archive_bench"));

    let targets = [
        "rv64im",
        "rv64im_standard_16m",
        "rv64im_bulk_64m",
        "rv64im_zbb",
        "rv64imv",
        "rv64ima_zkr",
    ];

    // Populate 100 indexed candidates across all 6 RV64 targets with varying costs.
    let mut best_16m_rid = None;
    let mut best_16m_cost = u64::MAX;
    for i in 0usize..100 {
        let tname = targets[i % targets.len()];
        let pad = if tname == "rv64im_standard_16m" || tname == "rv64im_bulk_64m" {
            1024 + (i % 16)
        } else {
            i % 16
        };
        let words = pure_add_words(pad);
        let cost = 500u64 - ((i as u64) * 3) % 400;
        let spec = format!("bench_spec_{i}").into_bytes();
        let chal = format!("bench_chal_{i}").into_bytes();
        let sol = format!("bench_sol_{i}").into_bytes();
        let (r, b) = build_app_receipt(
            bid,
            did,
            tname,
            &words,
            &spec,
            &chal,
            &sol,
            cost,
            kid,
            TargetConeId::empty(),
            Vec::new(),
            Vec::new(),
        );
        let is_best_16m = tname == "rv64im_standard_16m" && cost < best_16m_cost;
        let rid = fix_index_candidate(&cas, &r, &b, &spec, &chal, &sol, is_best_16m);
        if is_best_16m {
            best_16m_cost = cost;
            best_16m_rid = Some(rid);
        }
    }
    let expected_16m = best_16m_rid.unwrap();

    // Verify all 100 candidates are indexed.
    let (_, _, idx) = cas.read_candidate_index(bid).unwrap().unwrap();
    assert_eq!(idx.candidates.len(), 100);

    // Warm-up + 200 timed selections across the 100-candidate populated archive.
    let constraints = SelectionConstraints {
        target_name: Some("rv64im_standard_16m".into()),
        max_total_steps: Some(600),
        ..Default::default()
    };
    let warm = cas
        .select_candidate(bid, &constraints, None, kid, Some(&root))
        .unwrap();
    assert_eq!(warm.selected.receipt_id, expected_16m);
    assert_eq!(warm.evaluated_count, 100);

    let mut samples_us = Vec::with_capacity(200);
    for _ in 0..200 {
        let t0 = Instant::now();
        let sel = cas
            .select_candidate(bid, &constraints, None, kid, Some(&root))
            .unwrap();
        let dt_us = t0.elapsed().as_micros() as u64;
        assert_eq!(sel.selected.receipt_id, expected_16m);
        samples_us.push(dt_us);
    }
    samples_us.sort_unstable();
    let median_us = samples_us[samples_us.len() / 2];
    let p95_us = samples_us[(samples_us.len() * 95) / 100];
    println!(
        "SELECTION_BENCH_100_CANDIDATES: iterations=200 candidates=100 median_us={median_us} p95_us={p95_us} min_us={} max_us={}",
        samples_us[0],
        samples_us[samples_us.len() - 1]
    );
    assert!(
        p95_us < 100_000,
        "100-candidate selection p95 latency ({p95_us} us) unexpectedly slow"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn missing_winner_artifact_or_receipt_fails_closed_without_downgrade() {
    let dir = temp_dir("no_silent_downgrade");
    let cas = CasStore::new(dir.join(".cas"));
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).unwrap();
    let bid = BehaviorId::new(sha256(b"behavior_no_silent_downgrade"));
    let did = DeployId::new(sha256(b"deploy_no_silent_downgrade"));

    let w_old = pure_add_words(2);
    let w_new = pure_add_words(0);
    let (r_old, b_old) = build_app_receipt(
        bid,
        did,
        "rv64im",
        &w_old,
        b"spec_old",
        b"chal_old",
        b"sol_old",
        100,
        kid,
        TargetConeId::empty(),
        Vec::new(),
        Vec::new(),
    );
    let (r_new, b_new) = build_app_receipt(
        bid,
        did,
        "rv64im",
        &w_new,
        b"spec_new",
        b"chal_new",
        b"sol_new",
        50,
        kid,
        TargetConeId::empty(),
        Vec::new(),
        Vec::new(),
    );

    // Promote R_old then R_new for the same behavior + rv64im target.
    let _rid_old = fix_index_candidate(
        &cas,
        &r_old,
        &b_old,
        b"spec_old",
        b"chal_old",
        b"sol_old",
        true,
    );
    let rid_new = fix_index_candidate(
        &cas,
        &r_new,
        &b_new,
        b"spec_new",
        b"chal_new",
        b"sol_new",
        true,
    );

    // Baseline unpinned selection selects R_new.
    let baseline = cas
        .select_candidate(
            bid,
            &SelectionConstraints::default(),
            None,
            kid,
            Some(&root),
        )
        .unwrap();
    assert_eq!(baseline.selected.receipt_id, rid_new);

    // 1. Delete `.cas/objects/<R_new.artifact_sha256>` -> unpinned select_candidate MUST return Err (NEVER downgrade to R_old!).
    let art_path = cas.object_path(r_new.body.artifact_sha256);
    let saved_art = fs::read(&art_path).unwrap();
    fs::remove_file(&art_path).unwrap();
    let missing_art_err = cas
        .select_candidate(
            bid,
            &SelectionConstraints::default(),
            None,
            kid,
            Some(&root),
        )
        .unwrap_err();
    assert!(
        matches!(missing_art_err, CasError::NotFound { .. }),
        "deleted winner artifact must fail closed with NotFound, got {missing_art_err:?}"
    );

    // Restore artifact, then delete `.cas/receipts/<R_new>.json` -> MUST return Err (NEVER downgrade to R_old!).
    atomic_write(&art_path, &saved_art).unwrap();
    let rcpt_path = cas.receipt_path(rid_new);
    fs::remove_file(&rcpt_path).unwrap();
    let missing_rcpt_err = cas
        .select_candidate(
            bid,
            &SelectionConstraints::default(),
            None,
            kid,
            Some(&root),
        )
        .unwrap_err();
    assert!(
        matches!(missing_rcpt_err, CasError::NotFound { .. }),
        "deleted winner receipt must fail closed with NotFound, got {missing_rcpt_err:?}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn spoofed_candidate_index_entry_and_mismatched_active_scope_fail_closed() {
    let dir = temp_dir("spoofed_index_entry");
    let cas = CasStore::new(dir.join(".cas"));
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).unwrap();
    let bid = BehaviorId::new(sha256(b"behavior_spoofed_index"));
    let did = DeployId::new(sha256(b"deploy_spoofed_index"));

    let w_a = pure_add_words(0);
    let w_b = pure_add_words(1);
    let (r_a, b_a) = build_app_receipt(
        bid,
        did,
        "rv64im",
        &w_a,
        b"spec_a",
        b"chal_a",
        b"sol_a",
        50,
        kid,
        TargetConeId::empty(),
        Vec::new(),
        Vec::new(),
    );
    let (r_b, b_b) = build_app_receipt(
        bid,
        did,
        "rv64im",
        &w_b,
        b"spec_b",
        b"chal_b",
        b"sol_b",
        100,
        kid,
        TargetConeId::empty(),
        Vec::new(),
        Vec::new(),
    );
    let rid_a = fix_index_candidate(&cas, &r_a, &b_a, b"spec_a", b"chal_a", b"sol_a", true);
    let _rid_b = fix_index_candidate(&cas, &r_b, &b_b, b"spec_b", b"chal_b", b"sol_b", false);

    // 1. Spoof CandidateIndexEntry (mutate representative_cost & cost_bound) and install cleanly hashed head ->
    //    select_candidate MUST fail closed with CorruptRecord!
    let (prev_rd, _, mut spoofed_idx) = cas.read_candidate_index(bid).unwrap().unwrap();
    {
        let entry = spoofed_idx.candidates.get_mut(&rid_a).unwrap();
        entry.cost_bound = CostBound::from_linear(0, 1, 0, 0, 0, 0, 0, 0);
        entry.representative_cost = entry.cost_bound.eval(entry.representative_n);
    }
    let spoofed_blob = fix_put_obj(
        &cas,
        &spoofed_idx.to_json().to_canonical_string().into_bytes(),
    );
    let spoofed_rd = fix_write_head(
        &cas,
        &HeadSlot::Candidates(bid),
        spoofed_blob,
        Some(prev_rd),
        kid,
        TargetConeId::empty(),
        "spoofed candidate index entry",
    );
    let spoof_err = cas
        .select_candidate(
            bid,
            &SelectionConstraints::default(),
            None,
            kid,
            Some(&root),
        )
        .unwrap_err();
    assert!(
        matches!(spoof_err, CasError::CorruptRecord { digest, .. } if digest == spoofed_blob),
        "spoofed CandidateIndexEntry must fail closed with CorruptRecord(index_digest), got {spoof_err:?}"
    );

    // 2. Mismatched ActiveCandidateScope in CandidateIndex JSON -> rejected both by from_json and select_candidate!
    let mut bad_scope_idx = spoofed_idx.clone();
    bad_scope_idx
        .candidates
        .insert(rid_a, r_a.body.to_candidate_index_entry(rid_a).unwrap());
    bad_scope_idx
        .active_scopes
        .values_mut()
        .next()
        .unwrap()
        .target_id = TargetDescriptor::for_registered_target("rv64im_standard_16m")
        .unwrap()
        .target_id();
    let bad_scope_json = bad_scope_idx.to_json();
    assert!(
        CandidateIndex::from_json(&bad_scope_json).is_err(),
        "CandidateIndex::from_json must reject mismatched ActiveCandidateScope"
    );
    let bad_scope_blob = fix_put_obj(&cas, &bad_scope_json.to_canonical_string().into_bytes());
    fix_write_head(
        &cas,
        &HeadSlot::Candidates(bid),
        bad_scope_blob,
        Some(spoofed_rd),
        kid,
        TargetConeId::empty(),
        "mismatched active scope",
    );
    let bad_scope_err = cas
        .select_candidate(
            bid,
            &SelectionConstraints::default(),
            None,
            kid,
            Some(&root),
        )
        .unwrap_err();
    assert!(
        matches!(bad_scope_err, CasError::CorruptRecord { digest, .. } if digest == bad_scope_blob),
        "mismatched ActiveCandidateScope must fail closed with CorruptRecord, got {bad_scope_err:?}"
    );

    // 3. CLI hygiene: conflicting --target and --target-id must fail closed on both select and rollback!
    let admit_bin = env!("CARGO_BIN_EXE_wrela-admit");
    let m16_tid = TargetDescriptor::for_registered_target("rv64im_standard_16m")
        .unwrap()
        .target_id()
        .to_hex();
    for subcmd in ["select", "rollback"] {
        let out = Command::new(admit_bin)
            .args([
                subcmd,
                "--behavior-id",
                &bid.to_hex(),
                "--target",
                "rv64im",
                "--target-id",
                &m16_tid,
                "--cas",
                cas.root().to_str().unwrap(),
                "--root",
                root.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert!(
            !out.status.success(),
            "wrela-admit {subcmd} must fail closed on conflicting --target and --target-id"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("conflicting --target"),
            "expected conflicting --target error for {subcmd}, got: {stderr}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
