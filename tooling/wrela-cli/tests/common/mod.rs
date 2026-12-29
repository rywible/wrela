//! Test-only raw `.cas/` fixture helpers for `wrela-cli` integration tests.
//! `wrela_admit::cas` is strictly read-only; live admissions go through `wrela-admit`.
#![allow(dead_code)]

use std::fs;

use wrela_admit::cas::{
    AdmissionReceipt, CasStore, ChecksummedHead, CompositionStyle, ControlStyle, CostBound,
    CostVec, HeadSlot, InstallKind, InstallRecord, IsaProfile, LiftReceipt, MapElitesArchive,
    NicheKey, PROOFLIB_MANIFEST_SCHEMA_KIND, PROOFLIB_MANIFEST_SCHEMA_VERSION, ProoflibManifest,
    ProoflibModuleEntry, ProoflibProvenance, ReceiptBody, ReceiptKind, ReceiptTelemetry,
    ReuseBucket, SizeBucket, StdlibManifest, StdlibModuleEntry, atomic_write, is_zstd_bytes,
};
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId};
use wrela_admit::sha256::{BehaviorId, Digest, sha256};

pub fn fix_ensure_layout(cas: &CasStore) {
    for d in [
        cas.objects_dir(),
        cas.receipts_dir(),
        cas.heads_dir().join("app"),
        cas.heads_dir().join("archive"),
        cas.heads_dir().join("refutation"),
        cas.heads_dir().join("lift"),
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
        schema_version: 2,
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
    let app_slot = HeadSlot::App(bid);
    if cas.read_head(&app_slot).unwrap().is_none() {
        fix_write_head(
            cas,
            &app_slot,
            rid,
            None,
            r.body.core_kernel_id,
            r.body.target_cone_id,
            "fixture app",
        );
    }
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
    let slot = HeadSlot::Checker(r.body.bin_digest);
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

pub fn fix_admit_lift(
    cas: &CasStore,
    r: &AdmissionReceipt,
    m: &LiftReceipt,
    blobs: &[&[u8]],
    reason: &str,
) -> Digest {
    fix_put_obj(cas, &m.canonical_json_bytes());
    let mut exps = r.body.export_object_digests();
    exps.extend(m.export_object_digests());
    for &b in blobs {
        if is_zstd_bytes(b) || exps.contains(&sha256(b)) {
            fix_put_export(cas, b);
        } else {
            fix_put_obj(cas, b);
        }
    }
    let rid = fix_put_receipt(cas, r);
    let slot = HeadSlot::Lift(m.behavior_id);
    let prev = cas.read_head(&slot).unwrap().map(|h| h.record_digest);
    fix_write_head(
        cas,
        &slot,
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
    let (leg_rec_opt, leg_rcpt_opt, leg_man_opt) = if let Some(prev_rd) = prev {
        let chain = cas
            .verify_install_chain(&HeadSlot::Prooflib, prev_rd)
            .unwrap();
        if let Some((leg_rd, leg_rec)) = chain
            .iter()
            .find(|(_, rec)| rec.kind == InstallKind::Stdlib)
        {
            let leg_rcpt = cas.get_verified_receipt(leg_rec.target_digest).unwrap();
            (
                Some(*leg_rd),
                Some(leg_rec.target_digest),
                leg_rcpt.body.stdlib_digest,
            )
        } else {
            (None, None, None)
        }
    } else {
        (None, None, None)
    };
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
            migrated_from_legacy_receipt: leg_rcpt_opt,
            migrated_from_legacy_manifest: leg_man_opt,
            migrated_from_legacy_record: leg_rec_opt,
        },
    };
    let md = fix_put_obj(cas, &man.to_json().to_canonical_string().into_bytes());
    let k = kernel_names.len() as u64;
    let body = ReceiptBody {
        schema_version: 3,
        kind: ReceiptKind::ProoflibAdmission,
        behavior_id: None,
        deploy_id: None,
        core_kernel_id: kid,
        target_cone_id: cone_id,
        target_modules,
        checker_mode: "root".into(),
        sandboxed: true,
        spec_digest: None,
        bin_digest: sd,
        challenge_export_digest: None,
        proof_export_digest: Some(ed),
        solution_source_digest: Some(sd),
        stdlib_digest: Some(md),
        cost_bound: CostBound::zero(),
        min_n: 1,
        representative_n: 1,
        representative_cost: CostVec::default(),
        code_bytes: source_bytes.len() as u64,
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

#[allow(clippy::too_many_arguments)]
pub fn fix_install_legacy_stdlib(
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
) -> (Digest, Digest, Digest) {
    let sd = fix_put_obj(cas, source_bytes);
    let od = fix_put_obj(cas, olean_bytes);
    let ed = fix_put_export(cas, export_bytes);
    let man = StdlibManifest {
        schema_version: 2,
        modules: vec![StdlibModuleEntry {
            module_name: module_name.into(),
            source_digest: sd,
            olean_digest: od,
            export_digest: ed,
            const_names,
            deps,
            library_size,
        }],
        spec_behavior_ids,
        mdl_before_total: mdl_before,
        mdl_after_total: mdl_after,
        mdl_saved_units: mdl_saved,
    };
    let md = fix_put_obj(cas, &man.to_json().to_canonical_string().into_bytes());
    let k = kernel_names.len() as u64;
    let body = ReceiptBody {
        schema_version: 3,
        kind: ReceiptKind::StdlibAdmission,
        behavior_id: None,
        deploy_id: None,
        core_kernel_id: kid,
        target_cone_id: cone_id,
        target_modules,
        checker_mode: "root".into(),
        sandboxed: true,
        spec_digest: None,
        bin_digest: sd,
        challenge_export_digest: None,
        proof_export_digest: Some(ed),
        solution_source_digest: Some(sd),
        stdlib_digest: Some(md),
        cost_bound: CostBound::zero(),
        min_n: 1,
        representative_n: 1,
        representative_cost: CostVec::default(),
        code_bytes: source_bytes.len() as u64,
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
    let prev = cas
        .read_head(&HeadSlot::Stdlib)
        .unwrap()
        .map(|h| h.record_digest);
    let rec = InstallRecord {
        schema_version: 2,
        kind: InstallKind::Stdlib,
        slot: "stdlib".into(),
        target_digest: rid,
        prev_record_digest: prev,
        core_kernel_id: kid,
        target_cone_id: cone_id,
        reason: "fixture legacy stdlib".into(),
    };
    let rd = fix_put_obj(cas, &rec.to_json().to_canonical_string().into_bytes());
    atomic_write(
        &cas.head_path(&HeadSlot::Stdlib),
        ChecksummedHead::new("stdlib", rd)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();
    (rd, rid, md)
}
