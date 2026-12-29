//! Test-only raw `.cas/` fixture helpers for `wrela-cli` integration tests.
//! `wrela_admit::cas` is strictly read-only; live admissions go through `wrela-admit`.
#![allow(dead_code)]

use std::fs;

use wrela_admit::cas::{
    AdmissionReceipt, CandidateIndex, CasStore, ChecksummedHead, CompositionStyle, ControlStyle,
    CostBound, CostVec, HeadSlot, InstallRecord, IsaProfile, MapElitesArchive, MemoryMode,
    NicheKey, PROOFLIB_MANIFEST_SCHEMA_KIND, PROOFLIB_MANIFEST_SCHEMA_VERSION, ProoflibManifest,
    ProoflibModuleEntry, ProoflibProvenance, ReceiptBody, ReceiptKind, ReceiptTelemetry,
    ReuseBucket, SizeBucket, atomic_write, is_zstd_bytes,
};
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId};
use wrela_admit::sha256::{BehaviorId, Digest, sha256};

pub fn fix_ensure_layout(cas: &CasStore) {
    for d in [
        cas.objects_dir(),
        cas.receipts_dir(),
        cas.heads_dir().join("candidates"),
        cas.heads_dir().join("archive"),
        cas.heads_dir().join("checker"),
    ] {
        fs::create_dir_all(&d).unwrap();
    }
}

pub fn fix_put_obj(cas: &CasStore, bytes: &[u8]) -> Digest {
    let d = sha256(bytes);
    atomic_write(&cas.object_path(d), bytes).unwrap();
    d
}

pub fn fix_put_export(cas: &CasStore, raw_or_zst: &[u8]) -> Digest {
    let d = CasStore::uncompressed_export_digest(raw_or_zst).unwrap();
    let enc = CasStore::encode_export_for_storage(raw_or_zst).unwrap();
    atomic_write(&cas.object_path(d), &enc).unwrap();
    d
}

pub fn fix_put_receipt(cas: &CasStore, r: &AdmissionReceipt) -> Digest {
    fix_put_obj(cas, &r.body.canonical_json_bytes());
    atomic_write(
        &cas.receipt_path(r.receipt_id),
        r.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();
    r.receipt_id
}

pub fn fix_write_head(
    cas: &CasStore,
    slot: &HeadSlot,
    target: Digest,
    prev: Option<Digest>,
    kid: CoreKernelId,
    cone: TargetConeId,
    reason: &str,
) -> Digest {
    fix_ensure_layout(cas);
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
    let rd = fix_put_obj(cas, &rec.to_json().to_canonical_string().into_bytes());
    atomic_write(
        &cas.head_path(slot),
        ChecksummedHead::new(&slot.canonical_slot_key(), rd)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();
    rd
}

pub fn fix_admit_app(cas: &CasStore, r: &AdmissionReceipt, blobs: &[&[u8]]) -> Digest {
    let exps = r.body.export_object_digests();
    for &b in blobs {
        if is_zstd_bytes(b) || exps.contains(&sha256(b)) {
            fix_put_export(cas, b);
        } else {
            fix_put_obj(cas, b);
        }
    }
    let rid = fix_put_receipt(cas, r);
    let bid = r.body.behavior_id.unwrap();
    let arch_slot = HeadSlot::Archive(bid);
    let (prev_a, mut arch) = match cas.read_head(&arch_slot).unwrap() {
        Some(h) => {
            let t = cas
                .verify_install_chain(&arch_slot, h.record_digest)
                .unwrap()[0]
                .1
                .target_digest;
            (
                Some(h.record_digest),
                MapElitesArchive::from_json(&cas.get_verified_json_object(t).unwrap()).unwrap(),
            )
        }
        None => (None, MapElitesArchive::new()),
    };
    arch.record(r.body.niche, r.body.to_candidate_metrics(rid));
    let ab = fix_put_obj(cas, &arch.to_json().to_canonical_string().into_bytes());
    fix_write_head(
        cas,
        &arch_slot,
        ab,
        prev_a,
        r.body.core_kernel_id,
        TargetConeId::empty(),
        "fixture archive",
    );
    let cand_slot = HeadSlot::Candidates(bid);
    let (prev_idx, mut idx) = match cas.read_candidate_index(bid).unwrap() {
        Some((rd, _, idx)) => (Some(rd), idx),
        None => (None, CandidateIndex::new(bid)),
    };
    let entry = r.body.to_candidate_index_entry(rid).unwrap();
    idx.insert_candidate(entry.clone());
    if idx.active_for_scope(&entry.scope_key()).is_none() {
        idx.set_active(&entry);
    }
    let ib = fix_put_obj(cas, &idx.to_json().to_canonical_string().into_bytes());
    fix_write_head(
        cas,
        &cand_slot,
        ib,
        prev_idx,
        r.body.core_kernel_id,
        r.body.target_cone_id,
        "fixture candidates",
    );
    rid
}

pub fn fix_admit_checker(cas: &CasStore, r: &AdmissionReceipt, blobs: &[&[u8]]) -> Digest {
    let exps = r.body.export_object_digests();
    for &b in blobs {
        if is_zstd_bytes(b) || exps.contains(&sha256(b)) {
            fix_put_export(cas, b);
        } else {
            fix_put_obj(cas, b);
        }
    }
    let rid = fix_put_receipt(cas, r);
    let slot = HeadSlot::Checker(r.body.artifact_sha256);
    let prev = cas.read_head(&slot).unwrap().map(|h| h.record_digest);
    fix_write_head(
        cas,
        &slot,
        rid,
        prev,
        r.body.core_kernel_id,
        r.body.target_cone_id,
        "fixture checker",
    )
}

pub fn fix_admit_compiler(
    cas: &CasStore,
    r: &AdmissionReceipt,
    blobs: &[&[u8]],
    reason: &str,
) -> Digest {
    let exps = r.body.export_object_digests();
    for &b in blobs {
        if is_zstd_bytes(b) || exps.contains(&sha256(b)) {
            fix_put_export(cas, b);
        } else {
            fix_put_obj(cas, b);
        }
    }
    let rid = fix_put_receipt(cas, r);
    let prev = cas
        .read_head(&HeadSlot::Compiler)
        .unwrap()
        .map(|h| h.record_digest);
    fix_write_head(
        cas,
        &HeadSlot::Compiler,
        rid,
        prev,
        r.body.core_kernel_id,
        r.body.target_cone_id,
        reason,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn fix_install_prooflib(
    cas: &CasStore,
    module_name: &str,
    source_bytes: &[u8],
    olean_bytes: &[u8],
    export_bytes: &[u8],
    const_names: Vec<String>,
    deps: Vec<String>,
    library_size: u64,
    spec_behavior_ids: Vec<BehaviorId>,
    mdl_before: u64,
    mdl_after: u64,
    mdl_saved: u64,
    kernel_names: Vec<String>,
    kid: CoreKernelId,
    cone_id: TargetConeId,
    target_modules: Vec<String>,
) -> (Digest, Digest) {
    let sd = fix_put_obj(cas, source_bytes);
    let od = fix_put_obj(cas, olean_bytes);
    let ed = fix_put_export(cas, export_bytes);
    let prev = cas
        .read_head(&HeadSlot::Prooflib)
        .unwrap()
        .map(|h| h.record_digest);
    let man = ProoflibManifest {
        schema_version: PROOFLIB_MANIFEST_SCHEMA_VERSION,
        schema_kind: PROOFLIB_MANIFEST_SCHEMA_KIND.into(),
        modules: vec![ProoflibModuleEntry {
            module_name: module_name.into(),
            source_digest: sd,
            olean_digest: od,
            export_digest: ed,
            const_names,
            deps,
            library_size,
            core_kernel_id: kid,
            target_cone_id: cone_id,
            target_modules: target_modules.clone(),
        }],
        core_kernel_id: kid,
        target_cone_id: cone_id,
        target_modules: target_modules.clone(),
        provenance: ProoflibProvenance {
            label: module_name.into(),
            spec_behavior_ids,
            mdl_before_total: mdl_before,
            mdl_after_total: mdl_after,
            mdl_saved_units: mdl_saved,
        },
    };
    let md = fix_put_obj(cas, &man.to_json().to_canonical_string().into_bytes());
    let k = kernel_names.len() as u64;
    let body = ReceiptBody {
        schema_version: 1,
        kind: ReceiptKind::ProoflibAdmission,
        behavior_id: None,
        deploy_id: None,
        target_id: None,
        target_descriptor: None,
        execution_plan_id: None,
        execution_plan: None,
        memory_mode: MemoryMode::Private,
        target_arch: String::new(),
        isa_profile: String::new(),
        mem_profile: String::new(),
        artifact_format: "lean_prooflib".into(),
        artifact_sha256: sd,
        artifact_len: source_bytes.len() as u64,
        core_kernel_id: kid,
        target_cone_id: cone_id,
        target_modules,
        checker_mode: "root".into(),
        sandboxed: true,
        spec_digest: None,
        challenge_export_digest: None,
        proof_export_digest: Some(ed),
        solution_source_digest: Some(sd),
        stdlib_digest: Some(md),
        prooflib_deps: Vec::new(),
        cost_bound: CostBound::zero(),
        min_n: 1,
        representative_n: 1,
        representative_cost: CostVec::default(),
        composition_style: CompositionStyle::Standalone,
        niche: NicheKey {
            control_style: ControlStyle::Branchless,
            isa_profile: IsaProfile::Rv64I,
            size_bucket: SizeBucket::Tiny,
            reuse_bucket: ReuseBucket::StdlibBacked,
            composition_style: CompositionStyle::Standalone,
        },
        kernels_ok: k,
        kernels_total: k,
        kernel_names,
        source_authority: None,
        checker_version: None,
        authored_provenance: None,
    };
    let rid = fix_put_receipt(cas, &AdmissionReceipt::new(body, ReceiptTelemetry::now(0)));
    let rd = fix_write_head(
        cas,
        &HeadSlot::Prooflib,
        rid,
        prev,
        kid,
        cone_id,
        "fixture prooflib",
    );
    (rd, rid)
}
