//! Binary-private Tier 0A `.cas/` admission, monotone promotion, stdlib installation,
//! and operator head recovery writers. Never exported from `wrela_admit::cas` (`lib.rs`).

use std::collections::BTreeMap;
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};
use std::{fs, thread};

use wrela_admit::cas::{
    AdmissionReceipt, ArchiveInsertOutcome, CasError, CasLockGuard, CasStore, ChecksummedHead,
    CompositionStyle, ControlStyle, CostBound, CostVec, DominanceVerdict, HeadSlot, InstallKind,
    InstallRecord, IsaProfile, LiftReceipt, MIN_PARANOID_KERNELS, MapElitesArchive, MigrationPhase,
    NicheKey, OfficialPublisherAuth, OfficialPublisherPolicy, PROOFLIB_MANIFEST_SCHEMA_KIND,
    PROOFLIB_MANIFEST_SCHEMA_VERSION, ProoflibManifest, ProoflibModuleEntry, ProoflibProvenance,
    ReceiptBody, ReceiptKind, ReceiptTelemetry, ReuseBucket, SPEC_STDLIB_CHECKER_MODE, SizeBucket,
    SpecStdlibDepPin, SpecStdlibManifest, SpecStdlibPackageEntry, SpecStdlibProvenance,
    StdlibHeadStatus, StdlibMigrationJournal, atomic_write, compare_5d_cost_bound_range,
    compare_cost_bound_range_with_rep, compute_official_auth_tag,
    compute_spec_package_semantic_digest, is_zstd_bytes, sync_dir, validate_spec_package_name,
    validate_spec_version, validate_stdlib_module_name, zstd_decompress,
};
use wrela_admit::elf::{decode_program_bytes, decode_program_bytes_with_zkr};
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId, target_cone_identity_digest};
use wrela_admit::sha256::{BehaviorId, Digest, sha256};

pub struct ProoflibModulePayload<'a> {
    pub module_name: &'a str,
    pub source_bytes: &'a [u8],
    pub olean_bytes: &'a [u8],
    pub export_bytes: &'a [u8],
    pub const_names: Vec<String>,
    pub deps: Vec<String>,
    pub library_size: u64,
}

pub struct SpecStdlibPackagePayload<'a> {
    pub package_name: &'a str,
    pub version: &'a str,
    pub source_bytes: &'a [u8],
    pub deps: Vec<String>,
    pub author: &'a str,
    pub origin: &'a str,
    pub claim_official_namespace: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[allow(dead_code, clippy::enum_variant_names)]
pub enum MigrationCrashPoint {
    AfterValidatedLegacy,
    AfterProoflibInstalled,
    AfterLegacyRetired,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MigrationOutcome {
    pub status: String,
    pub migrated: bool,
    pub recovered_from_phase: Option<MigrationPhase>,
    pub legacy_head_record_digest: Option<Digest>,
    pub legacy_receipt_id: Option<Digest>,
    pub legacy_manifest_digest: Option<Digest>,
    pub prooflib_record_digest: Option<Digest>,
    pub prooflib_receipt_id: Option<Digest>,
    pub prooflib_manifest_digest: Option<Digest>,
    pub module_count: usize,
    pub lineage_len: usize,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AppAdmissionOutcome {
    pub receipt_id: Digest,
    pub archive_outcome: ArchiveInsertOutcome,
    pub promoted_head_record: Option<Digest>,
    pub was_genesis: bool,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RefutationAdmissionOutcome {
    pub receipt_id: Digest,
    pub record_digest: Digest,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LiftAdmissionOutcome {
    pub receipt_id: Digest,
    pub lift_manifest_digest: Digest,
    pub record_digest: Digest,
}

fn ensure_layout(cas: &CasStore) -> Result<(), CasError> {
    for d in [
        cas.objects_dir(),
        cas.receipts_dir(),
        cas.heads_dir().join("app"),
        cas.heads_dir().join("archive"),
        cas.heads_dir().join("refutation"),
        cas.heads_dir().join("lift"),
        cas.heads_dir().join("checker"),
    ] {
        fs::create_dir_all(&d).map_err(|e| CasError::Io {
            path: d,
            message: e.to_string(),
        })?;
    }
    Ok(())
}
fn put_obj(cas: &CasStore, bytes: &[u8]) -> Result<Digest, CasError> {
    let d = sha256(bytes);
    let p = cas.object_path(d);
    if p.exists() {
        let _ = cas.get_verified_object(d)?;
        return Ok(d);
    }
    atomic_write(&p, bytes)?;
    Ok(d)
}
fn put_exp(cas: &CasStore, bytes: &[u8], known: Option<Digest>) -> Result<Digest, CasError> {
    let (rd, stored) = if is_zstd_bytes(bytes) {
        (
            sha256(&zstd_decompress(bytes).map_err(CasError::InvalidInput)?),
            bytes.to_vec(),
        )
    } else {
        (
            known.unwrap_or_else(|| sha256(bytes)),
            CasStore::encode_export_for_storage(bytes)?,
        )
    };
    let p = cas.object_path(rd);
    if p.exists() {
        cas.verify_export_object_integrity(rd)?;
        return Ok(rd);
    }
    atomic_write(&p, &stored)?;
    Ok(rd)
}
fn put_blobs(cas: &CasStore, exports: &[Digest], blobs: &[&[u8]]) -> Result<(), CasError> {
    let one = |b: &[u8]| -> Result<(), CasError> {
        if is_zstd_bytes(b) {
            let _ = put_exp(cas, b, None)?;
        } else {
            let d = sha256(b);
            if exports.contains(&d) {
                let _ = put_exp(cas, b, Some(d))?;
            } else {
                let _ = put_obj(cas, b)?;
            }
        }
        Ok(())
    };
    if blobs.len() <= 1 {
        for &b in blobs {
            one(b)?;
        }
        return Ok(());
    }
    thread::scope(|s| {
        let hs: Vec<_> = blobs.iter().map(|&b| s.spawn(move || one(b))).collect();
        for h in hs {
            h.join()
                .map_err(|_| CasError::InvalidInput("blob writer panicked".into()))??;
        }
        Ok(())
    })
}
fn put_receipt(cas: &CasStore, r: &AdmissionReceipt) -> Result<Digest, CasError> {
    r.body
        .validate_target_cone_fields()
        .map_err(CasError::InvalidInput)?;
    let canon = r.body.canonical_json_bytes();
    let id = sha256(&canon);
    if id != r.receipt_id {
        return Err(CasError::InvalidInput(format!(
            "receipt_id mismatch: {} vs {id}",
            r.receipt_id
        )));
    }
    put_obj(cas, &canon)?;
    let p = cas.receipt_path(id);
    if !p.exists() {
        atomic_write(&p, r.to_json().to_pretty_string().as_bytes())?;
    } else {
        let _ = cas.get_verified_receipt(id)?;
    }
    Ok(id)
}
fn write_head(
    cas: &CasStore,
    slot: &HeadSlot,
    target: Digest,
    prev: Option<Digest>,
    kid: CoreKernelId,
    cone: TargetConeId,
    reason: impl Into<String>,
) -> Result<Digest, CasError> {
    ensure_layout(cas)?;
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
    let rd = put_obj(cas, &rec.to_json().to_canonical_string().into_bytes())?;
    atomic_write(
        &cas.head_path(slot),
        ChecksummedHead::new(&slot.canonical_slot_key(), rd)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )?;
    Ok(rd)
}
fn check_healthy_recover(
    cas: &CasStore,
    slot: &HeadSlot,
    force: bool,
) -> Result<Option<Digest>, CasError> {
    match cas.read_head(slot) {
        Ok(Some(h)) if cas.verify_install_chain(slot, h.record_digest).is_ok() => {
            if force {
                Ok(Some(h.record_digest))
            } else {
                Err(CasError::InvalidInput(format!(
                    "head {} is healthy; pass --force-rollback to overwrite",
                    slot.canonical_slot_key()
                )))
            }
        }
        _ => Ok(None),
    }
}
fn check_promo(
    cas: &CasStore,
    bid: BehaviorId,
    cur: &ChecksummedHead,
    cand: &AdmissionReceipt,
    root: Option<&Path>,
    strict_5d: bool,
) -> Result<(Digest, bool), CasError> {
    let old_id = cas.verify_install_chain(&HeadSlot::App(bid), cur.record_digest)?[0]
        .1
        .target_digest;
    let old = cas.get_verified_receipt(old_id)?;
    let stale = old.body.core_kernel_id != cand.body.core_kernel_id
        || (!old.body.target_cone_id.is_empty()
            && root.is_some_and(|r| {
                target_cone_identity_digest(r, &old.body.target_modules)
                    .map(|l| l != old.body.target_cone_id)
                    .unwrap_or(true)
            }));
    if stale {
        return Ok((old_id, true));
    }
    if cand.body.min_n > cand.body.representative_n || old.body.min_n > old.body.representative_n {
        return Err(CasError::InvalidInput(
            "invalid receipt size range: min_n > representative_n".into(),
        ));
    }
    let (lo, hi) = (
        cand.body.min_n.min(old.body.min_n),
        cand.body.representative_n.max(old.body.representative_n),
    );
    let v = if strict_5d {
        compare_5d_cost_bound_range(
            &cand.body.cost_bound,
            cand.body.code_bytes as usize,
            &old.body.cost_bound,
            old.body.code_bytes as usize,
            lo,
            hi,
            hi,
        )
    } else {
        compare_cost_bound_range_with_rep(&cand.body.cost_bound, &old.body.cost_bound, lo, hi, hi)
    };
    if v != DominanceVerdict::Dominates {
        return Err(CasError::PromotionRejected {
            verdict: v,
            reason: format!("candidate does not strictly dominate active head {old_id}"),
        });
    }
    Ok((old_id, false))
}
fn promote_locked(
    cas: &CasStore,
    bid: BehaviorId,
    cur: ChecksummedHead,
    cand: &AdmissionReceipt,
    root: Option<&Path>,
    strict_5d: bool,
) -> Result<Digest, CasError> {
    let (old_id, up) = check_promo(cas, bid, &cur, cand, root, strict_5d)?;
    let reason = if up {
        format!("epoch upgrade replacing stale head {old_id}")
    } else {
        format!("monotone promotion over {old_id} (strict_5d={strict_5d})")
    };
    write_head(
        cas,
        &HeadSlot::App(bid),
        cand.receipt_id,
        Some(cur.record_digest),
        cand.body.core_kernel_id,
        cand.body.target_cone_id,
        reason,
    )
}

pub fn admit_verified_app_with_repo_root(
    cas: &CasStore,
    r: &AdmissionReceipt,
    blobs: &[&[u8]],
    promote: bool,
    strict_5d: bool,
    root: Option<&Path>,
) -> Result<AppAdmissionOutcome, CasError> {
    let l = cas.lock_exclusive()?;
    ensure_layout(cas)?;
    r.body
        .validate_target_cone_fields()
        .map_err(CasError::InvalidInput)?;
    if r.body.min_n > r.body.representative_n {
        return Err(CasError::InvalidInput(format!(
            "invalid receipt size range: min_n ({}) > representative_n ({})",
            r.body.min_n, r.body.representative_n
        )));
    }
    let bid = r
        .body
        .behavior_id
        .ok_or_else(|| CasError::InvalidInput("AppAdmission missing behavior_id".into()))?;
    if r.body.kind != ReceiptKind::AppAdmission {
        return Err(CasError::InvalidInput("expected AppAdmission".into()));
    }
    cas.verify_receipt_checker_trust(r, None)?;
    cas.check_app_head_not_orphaned_with_lock(&l, bid)?;
    let app_slot = HeadSlot::App(bid);
    let existing = cas.read_head(&app_slot)?;
    if let Some(ref cur) = existing
        && promote
    {
        let _ = check_promo(cas, bid, cur, r, root, strict_5d)?;
    }
    put_blobs(cas, &r.body.export_object_digests(), blobs)?;
    cas.verify_receipt_objects(&r.body)?;
    let _ = decode_program_bytes_with_zkr(
        &cas.get_verified_object(r.body.bin_digest)?,
        r.body.niche.isa_profile == IsaProfile::Rv64ImaZkr,
    )
    .map_err(|e| CasError::InvalidInput(format!("invalid RV64 binary: {e}")))?;
    let rid = put_receipt(cas, r)?;
    let (prev_a, mut arch) = cas
        .read_archive_with_lock(&l, bid)?
        .map_or((None, MapElitesArchive::new()), |(d, a)| (Some(d), a));
    let aout = arch.record(r.body.niche, r.body.to_candidate_metrics(rid));
    let ablob = put_obj(cas, &arch.to_json().to_canonical_string().into_bytes())?;
    let _ = write_head(
        cas,
        &HeadSlot::Archive(bid),
        ablob,
        prev_a,
        r.body.core_kernel_id,
        TargetConeId::empty(),
        format!("archive admission {rid} ({aout:?})"),
    )?;
    let (was_genesis, promoted_head_record) = match existing {
        None => (
            true,
            Some(write_head(
                cas,
                &app_slot,
                rid,
                None,
                r.body.core_kernel_id,
                r.body.target_cone_id,
                format!("genesis verified admission {rid}"),
            )?),
        ),
        Some(cur) if promote => (
            false,
            Some(promote_locked(cas, bid, cur, r, root, strict_5d)?),
        ),
        Some(_) => (false, None),
    };
    Ok(AppAdmissionOutcome {
        receipt_id: rid,
        archive_outcome: aout,
        promoted_head_record,
        was_genesis,
    })
}

pub fn promote_verified_app(
    cas: &CasStore,
    bid: BehaviorId,
    rid: Digest,
    kid: CoreKernelId,
    root: Option<&Path>,
    strict_5d: bool,
) -> Result<Digest, CasError> {
    let l = cas.lock_exclusive()?;
    cas.check_app_head_not_orphaned_with_lock(&l, bid)?;
    let r = cas.get_verified_receipt(rid)?;
    if r.body.kind != ReceiptKind::AppAdmission || r.body.behavior_id != Some(bid) {
        return Err(CasError::InvalidInput("receipt behavior mismatch".into()));
    }
    if r.body.core_kernel_id != kid {
        return Err(CasError::CoreKernelIdMismatch {
            expected: kid,
            actual: r.body.core_kernel_id,
            context: "promote".into(),
        });
    }
    cas.verify_receipt_target_cone(&r, root, "promote")?;
    cas.verify_receipt_checker_trust(&r, Some(kid))?;
    cas.verify_receipt_objects(&r.body)?;
    cas.verify_receipt_canonical_copy(&r)?;
    let cur = cas
        .read_head(&HeadSlot::App(bid))?
        .ok_or_else(|| CasError::NotFound {
            what: format!("app head {bid}"),
        })?;
    promote_locked(cas, bid, cur, &r, root, strict_5d)
}

#[allow(clippy::too_many_arguments)]
fn admit_simple(
    cas: &CasStore,
    l: &CasLockGuard,
    slot: &HeadSlot,
    r: &AdmissionReceipt,
    blobs: &[&[u8]],
    decode_bin: bool,
    pred: impl Fn(&AdmissionReceipt) -> bool,
    bid: Option<BehaviorId>,
    reason: impl Into<String>,
) -> Result<(Digest, Digest), CasError> {
    ensure_layout(cas)?;
    r.body
        .validate_target_cone_fields()
        .map_err(CasError::InvalidInput)?;
    cas.verify_receipt_checker_trust(r, None)?;
    cas.check_slot_not_orphaned_with_lock(Some(l), slot, r.body.kind, pred, bid)?;
    let prev = match cas.read_head(slot)? {
        Some(h) => {
            let _ = cas.verify_install_chain(slot, h.record_digest)?;
            Some(h.record_digest)
        }
        None => None,
    };
    put_blobs(cas, &r.body.export_object_digests(), blobs)?;
    cas.verify_receipt_objects(&r.body)?;
    if decode_bin {
        let _ = decode_program_bytes(&cas.get_verified_object(r.body.bin_digest)?)
            .map_err(|e| CasError::InvalidInput(e.to_string()))?;
    }
    let rid = put_receipt(cas, r)?;
    Ok((
        rid,
        write_head(
            cas,
            slot,
            rid,
            prev,
            r.body.core_kernel_id,
            r.body.target_cone_id,
            reason,
        )?,
    ))
}
pub fn admit_verified_refutation(
    cas: &CasStore,
    r: &AdmissionReceipt,
    blobs: &[&[u8]],
    reason: impl Into<String>,
) -> Result<RefutationAdmissionOutcome, CasError> {
    let l = cas.lock_exclusive()?;
    let bid = r
        .body
        .behavior_id
        .ok_or_else(|| CasError::InvalidInput("RefutationAdmission missing behavior_id".into()))?;
    if r.body.kind != ReceiptKind::RefutationAdmission
        || r.body.spec_digest.is_none()
        || r.body.challenge_export_digest.is_none()
        || r.body.proof_export_digest.is_none()
    {
        return Err(CasError::InvalidInput("invalid RefutationAdmission".into()));
    }
    let (receipt_id, record_digest) = admit_simple(
        cas,
        &l,
        &HeadSlot::Refutation(bid),
        r,
        blobs,
        false,
        |x| x.body.behavior_id == Some(bid),
        Some(bid),
        reason,
    )?;
    Ok(RefutationAdmissionOutcome {
        receipt_id,
        record_digest,
    })
}
pub fn admit_verified_checker(
    cas: &CasStore,
    r: &AdmissionReceipt,
    blobs: &[&[u8]],
) -> Result<Digest, CasError> {
    let l = cas.lock_exclusive()?;
    if r.body.kind != ReceiptKind::CheckerAdmission
        || r.body.checker_mode != "root"
        || !r.body.target_cone_id.is_empty()
        || r.body.challenge_export_digest.is_none()
        || r.body.proof_export_digest.is_none()
    {
        return Err(CasError::InvalidInput("invalid CheckerAdmission".into()));
    }
    Ok(admit_simple(
        cas,
        &l,
        &HeadSlot::Checker(r.body.bin_digest),
        r,
        blobs,
        true,
        |x| x.body.bin_digest == r.body.bin_digest,
        None,
        format!("verified K1 checker admission {}", r.receipt_id),
    )?
    .1)
}
pub fn admit_verified_compiler(
    cas: &CasStore,
    r: &AdmissionReceipt,
    blobs: &[&[u8]],
    reason: impl Into<String>,
) -> Result<Digest, CasError> {
    let l = cas.lock_exclusive()?;
    if r.body.kind != ReceiptKind::CompilerAdmission
        || r.body.checker_mode != "root"
        || !r.body.target_cone_id.is_empty()
        || r.body.challenge_export_digest.is_none()
        || r.body.proof_export_digest.is_none()
    {
        return Err(CasError::InvalidInput("invalid CompilerAdmission".into()));
    }
    Ok(admit_simple(
        cas,
        &l,
        &HeadSlot::Compiler,
        r,
        blobs,
        true,
        |_| true,
        None,
        reason,
    )?
    .1)
}
pub fn admit_verified_lift(
    cas: &CasStore,
    r: &AdmissionReceipt,
    m: &LiftReceipt,
    blobs: &[&[u8]],
    reason: impl Into<String>,
) -> Result<LiftAdmissionOutcome, CasError> {
    let l = cas.lock_exclusive()?;
    ensure_layout(cas)?;
    r.body
        .validate_target_cone_fields()
        .map_err(CasError::InvalidInput)?;
    let (bid, slot) = (m.behavior_id, HeadSlot::Lift(m.behavior_id));
    cas.check_slot_not_orphaned_with_lock(
        Some(&l),
        &slot,
        ReceiptKind::LiftAdmission,
        |x| x.body.behavior_id == Some(bid),
        Some(bid),
    )?;
    let src = cas.verify_source_app_for_lift_with_lock(&l, bid, m.source_receipt_id)?;
    let (mb, md) = (m.canonical_json_bytes(), m.digest());
    cas.check_lift_manifest(r, m, md, &src)?;
    let prev = match cas.read_head(&slot)? {
        Some(h) => {
            let _ = cas.verify_install_chain(&slot, h.record_digest)?;
            Some(h.record_digest)
        }
        None => None,
    };
    let _ = put_obj(cas, &mb)?;
    let mut exps = r.body.export_object_digests();
    exps.extend(m.export_object_digests());
    put_blobs(cas, &exps, blobs)?;
    cas.verify_receipt_objects(&r.body)?;
    for o in m.non_export_object_digests() {
        let _ = cas.get_verified_object(o)?;
    }
    let _ = decode_program_bytes(&cas.get_verified_object(m.bin_digest)?)
        .map_err(|e| CasError::InvalidInput(e.to_string()))?;
    let rid = put_receipt(cas, r)?;
    Ok(LiftAdmissionOutcome {
        receipt_id: rid,
        lift_manifest_digest: md,
        record_digest: write_head(
            cas,
            &slot,
            rid,
            prev,
            r.body.core_kernel_id,
            r.body.target_cone_id,
            reason,
        )?,
    })
}

fn now_unix_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

fn ensure_no_legacy_stdlib_blocker(cas: &CasStore, l: &CasLockGuard) -> Result<(), CasError> {
    cas.ensure_no_pending_migration_journal()?;
    match cas.inspect_stdlib_head_status_with_lock(l)? {
        StdlibHeadStatus::LegacyProofHead {
            record_digest,
            receipt_id,
        } => Err(CasError::MigrationRequired {
            head_path: cas.head_path(&HeadSlot::Stdlib),
            legacy_record_digest: record_digest,
            legacy_receipt_id: Some(receipt_id),
            reason: "legacy proof library head at `.cas/heads/stdlib` must be migrated before installing split stdlib/prooflib heads".into(),
        }),
        StdlibHeadStatus::MigrationInProgress {
            phase,
            legacy_record_digest,
        } => Err(CasError::MigrationRequired {
            head_path: cas.migration_journal_path(),
            legacy_record_digest,
            legacy_receipt_id: None,
            reason: format!("interrupted migration journal in phase '{}'", phase.as_str()),
        }),
        StdlibHeadStatus::Absent | StdlibHeadStatus::CuratedSpecStdlib { .. } => Ok(()),
    }
}

pub fn verify_parent_prooflib_locked(
    cas: &CasStore,
    l: &CasLockGuard,
    kid: CoreKernelId,
    root: Option<&Path>,
) -> Result<Option<(Digest, AdmissionReceipt, ProoflibManifest)>, CasError> {
    let Some(rec) = cas.verify_prooflib_head_with_lock(l, Some(kid), root)? else {
        return Ok(None);
    };
    let pr = cas.get_verified_receipt(rec.receipt_id)?;
    Ok(Some((rec.record_digest, pr, rec.manifest)))
}

#[allow(clippy::too_many_arguments)]
pub fn install_verified_prooflib(
    cas: &CasStore,
    module: ProoflibModulePayload<'_>,
    mut bids: Vec<BehaviorId>,
    lib_label: &str,
    mdl_before: u64,
    mdl_after: u64,
    mdl_saved: u64,
    kernel_names: Vec<String>,
    kid: CoreKernelId,
    cone_id: TargetConeId,
    mut target_modules: Vec<String>,
    root: Option<&Path>,
    append: bool,
    exp_parent: Option<Digest>,
) -> Result<(Digest, Digest, ProoflibManifest), CasError> {
    validate_stdlib_module_name(module.module_name).map_err(CasError::InvalidInput)?;
    if kernel_names.len() < MIN_PARANOID_KERNELS {
        return Err(CasError::InvalidInput(
            "insufficient kernels for prooflib".into(),
        ));
    }
    let l = cas.lock_exclusive()?;
    ensure_layout(cas)?;
    ensure_no_legacy_stdlib_blocker(cas, &l)?;
    let slot = HeadSlot::Prooflib;
    cas.check_slot_not_orphaned_with_lock(
        Some(&l),
        &slot,
        ReceiptKind::ProoflibAdmission,
        |_| true,
        None,
    )?;
    let (sd, od, ed) = (
        sha256(module.source_bytes),
        sha256(module.olean_bytes),
        CasStore::uncompressed_export_digest(module.export_bytes)?,
    );
    let (mut consts, mut deps) = (module.const_names, module.deps);
    consts.sort();
    consts.dedup();
    deps.sort();
    deps.dedup();
    target_modules.sort();
    target_modules.dedup();
    let entry = ProoflibModuleEntry {
        module_name: module.module_name.into(),
        source_digest: sd,
        olean_digest: od,
        export_digest: ed,
        const_names: consts,
        deps,
        library_size: module.library_size,
        core_kernel_id: kid,
        target_cone_id: cone_id,
        target_modules: target_modules.clone(),
    };
    let mut modules = Vec::new();
    let mut migrated_from_legacy_receipt = None;
    let mut migrated_from_legacy_manifest = None;
    let mut migrated_from_legacy_record = None;
    let prev =
        if append {
            let parent = verify_parent_prooflib_locked(cas, &l, kid, root)?;
            let actual = parent.as_ref().map(|(rd, _, _)| *rd);
            if actual != exp_parent {
                return Err(CasError::InvalidInput(
                    "concurrent modification on heads/prooflib during --append".into(),
                ));
            }
            if let Some((_, _, ex)) = parent {
                if ex
                    .modules
                    .iter()
                    .any(|m| m.module_name == entry.module_name)
                {
                    return Err(CasError::InvalidInput(format!(
                        "duplicate prooflib module '{}'",
                        entry.module_name
                    )));
                }
                modules.extend(ex.modules);
                bids.extend(ex.provenance.spec_behavior_ids);
                migrated_from_legacy_receipt = ex.provenance.migrated_from_legacy_receipt;
                migrated_from_legacy_manifest = ex.provenance.migrated_from_legacy_manifest;
                migrated_from_legacy_record = ex.provenance.migrated_from_legacy_record;
            }
            actual
        } else {
            match cas.read_head(&slot)? {
                Some(h) => {
                    let prev_chain = cas.verify_install_chain(&slot, h.record_digest)?;
                    if let Some((leg_rd, leg_rec)) = prev_chain
                        .iter()
                        .find(|(_, rec)| rec.kind == InstallKind::Stdlib)
                    {
                        let leg_rcpt = cas.get_verified_receipt(leg_rec.target_digest)?;
                        let leg_md = leg_rcpt.body.stdlib_digest.ok_or_else(|| {
                            CasError::CorruptReceipt {
                                path: cas.receipt_path(leg_rcpt.receipt_id),
                                reason:
                                    "migrated legacy StdlibAdmission receipt missing stdlib_digest"
                                        .into(),
                            }
                        })?;
                        migrated_from_legacy_record = Some(*leg_rd);
                        migrated_from_legacy_receipt = Some(leg_rec.target_digest);
                        migrated_from_legacy_manifest = Some(leg_md);
                    }
                    Some(h.record_digest)
                }
                None => None,
            }
        };
    modules.push(entry);
    bids.sort();
    bids.dedup();
    let man = ProoflibManifest {
        schema_version: PROOFLIB_MANIFEST_SCHEMA_VERSION,
        schema_kind: PROOFLIB_MANIFEST_SCHEMA_KIND.to_string(),
        modules,
        core_kernel_id: kid,
        target_cone_id: cone_id,
        target_modules: target_modules.clone(),
        provenance: ProoflibProvenance {
            label: lib_label.to_string(),
            spec_behavior_ids: bids,
            mdl_before_total: mdl_before,
            mdl_after_total: mdl_after,
            mdl_saved_units: mdl_saved,
            migrated_from_legacy_receipt,
            migrated_from_legacy_manifest,
            migrated_from_legacy_record,
        },
    };
    man.validate_dag().map_err(CasError::InvalidInput)?;
    let _ = put_obj(cas, module.source_bytes)?;
    let _ = put_obj(cas, module.olean_bytes)?;
    let _ = put_exp(cas, module.export_bytes, Some(ed))?;
    let md = put_obj(cas, &man.to_json().to_canonical_string().into_bytes())?;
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
        code_bytes: module.source_bytes.len() as u64,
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
    let rid = put_receipt(cas, &AdmissionReceipt::new(body, ReceiptTelemetry::now(0)))?;
    let rd = write_head(
        cas,
        &slot,
        rid,
        prev,
        kid,
        cone_id,
        format!(
            "prooflib distill '{lib_label}' (append={append}, modules={}) saved {mdl_saved} units (receipt {rid})",
            man.modules.len()
        ),
    )?;
    Ok((rd, rid, man))
}

/// Atomically installs curated official `std.*` or user-published non-`std.*` `.wrela` spec
/// packages into `.cas/heads/stdlib` (`SpecStdlibManifest`, `ReceiptKind::SpecStdlibAdmission`).
#[allow(clippy::too_many_arguments)]
pub fn install_verified_spec_stdlib(
    cas: &CasStore,
    payloads: &[SpecStdlibPackagePayload<'_>],
    official_policy: Option<&OfficialPublisherPolicy>,
    official_key_bytes: Option<&[u8]>,
    kid: CoreKernelId,
    append: bool,
    exp_parent: Option<Digest>,
) -> Result<(Digest, Digest, Digest, SpecStdlibManifest), CasError> {
    if payloads.is_empty() {
        return Err(CasError::InvalidInput(
            "install_verified_spec_stdlib requires at least one package".into(),
        ));
    }
    let l = cas.lock_exclusive()?;
    ensure_layout(cas)?;
    ensure_no_legacy_stdlib_blocker(cas, &l)?;
    let slot = HeadSlot::Stdlib;
    cas.check_slot_not_orphaned_with_lock(
        Some(&l),
        &slot,
        ReceiptKind::SpecStdlibAdmission,
        |_| true,
        None,
    )?;
    cas.check_no_orphaned_legacy_stdlib_with_lock(Some(&l))?;

    let existing = cas.verify_spec_stdlib_head_with_lock(&l, None)?;
    let actual_parent = existing.as_ref().map(|r| r.record_digest);
    if append && actual_parent != exp_parent {
        return Err(CasError::InvalidInput(format!(
            "stale parent record on heads/stdlib during --append (expected {exp_parent:?}, found {actual_parent:?})"
        )));
    }
    if !append
        && let Some(exp) = exp_parent
        && actual_parent != Some(exp)
    {
        return Err(CasError::InvalidInput(format!(
            "stale --expected-parent-record on heads/stdlib (expected {exp}, found {actual_parent:?})"
        )));
    }

    let mut existing_map: BTreeMap<String, SpecStdlibPackageEntry> = BTreeMap::new();
    if append && let Some(ref ex) = existing {
        for p in &ex.manifest.packages {
            existing_map.insert(p.package_name.clone(), p.clone());
        }
    }

    // Validate all incoming payloads first (names, versions, namespace auth, uniqueness).
    let mut incoming_by_name: BTreeMap<String, usize> = BTreeMap::new();
    for (idx, p) in payloads.iter().enumerate() {
        let is_official =
            validate_spec_package_name(p.package_name).map_err(CasError::InvalidInput)?;
        validate_spec_version(p.version).map_err(CasError::InvalidInput)?;
        if !is_official && p.claim_official_namespace {
            return Err(CasError::UnauthorizedNamespace {
                package_name: p.package_name.into(),
                reason: "non-std.* package cannot claim official_namespace=true".into(),
            });
        }
        if is_official {
            let Some(policy) = official_policy else {
                return Err(CasError::UnauthorizedNamespace {
                    package_name: p.package_name.into(),
                    reason: "official `std` / `std.*` namespace requires a trusted --official-policy and --official-publisher-key".into(),
                });
            };
            let Some(key) = official_key_bytes else {
                return Err(CasError::UnauthorizedNamespace {
                    package_name: p.package_name.into(),
                    reason: "official `std` / `std.*` namespace requires --official-publisher-key"
                        .into(),
                });
            };
            policy
                .authorize_key(key)
                .map_err(|reason| CasError::UnauthorizedNamespace {
                    package_name: p.package_name.into(),
                    reason,
                })?;
        }
        if incoming_by_name
            .insert(p.package_name.to_string(), idx)
            .is_some()
        {
            return Err(CasError::InvalidInput(format!(
                "duplicate spec package '{}' in install batch",
                p.package_name
            )));
        }
    }

    // Topologically order incoming payloads (detecting cycles & missing deps across existing + incoming).
    let mut color: BTreeMap<String, u8> = BTreeMap::new();
    let mut topo_incoming: Vec<usize> = Vec::with_capacity(payloads.len());
    fn topo_visit(
        name: &str,
        payloads: &[SpecStdlibPackagePayload<'_>],
        incoming_by_name: &BTreeMap<String, usize>,
        existing_map: &BTreeMap<String, SpecStdlibPackageEntry>,
        color: &mut BTreeMap<String, u8>,
        out: &mut Vec<usize>,
    ) -> Result<(), CasError> {
        let Some(&idx) = incoming_by_name.get(name) else {
            if existing_map.contains_key(name) {
                return Ok(());
            }
            return Err(CasError::InvalidInput(format!(
                "unverified or missing spec dependency '{name}'"
            )));
        };
        match color.get(name).copied().unwrap_or(0) {
            1 => {
                return Err(CasError::InvalidInput(format!(
                    "cyclic spec stdlib dependency involving '{name}'"
                )));
            }
            2 => return Ok(()),
            _ => {}
        }
        color.insert(name.to_string(), 1);
        let mut deps = payloads[idx].deps.clone();
        deps.sort();
        deps.dedup();
        for dep in deps {
            if dep == name {
                return Err(CasError::InvalidInput(format!(
                    "cyclic spec stdlib dependency: '{name}' depends on itself"
                )));
            }
            topo_visit(&dep, payloads, incoming_by_name, existing_map, color, out)?;
        }
        color.insert(name.to_string(), 2);
        out.push(idx);
        Ok(())
    }
    for name in incoming_by_name.keys() {
        topo_visit(
            name,
            payloads,
            &incoming_by_name,
            &existing_map,
            &mut color,
            &mut topo_incoming,
        )?;
    }

    // Refuse unauthorized eviction of existing official `std` / `std.*` packages on replace (!append).
    if !append && let Some(ref ex) = existing {
        for p in &ex.manifest.packages {
            if p.official_namespace && !incoming_by_name.contains_key(&p.package_name) {
                let Some(policy) = official_policy else {
                    return Err(CasError::UnauthorizedNamespace {
                        package_name: p.package_name.clone(),
                        reason: "refusing to evict official `std` / `std.*` package without a trusted --official-policy and --official-publisher-key".into(),
                    });
                };
                let Some(key) = official_key_bytes else {
                    return Err(CasError::UnauthorizedNamespace {
                        package_name: p.package_name.clone(),
                        reason: "refusing to evict official `std` / `std.*` package without --official-publisher-key".into(),
                    });
                };
                policy
                    .authorize_key(key)
                    .map_err(|reason| CasError::UnauthorizedNamespace {
                        package_name: p.package_name.clone(),
                        reason,
                    })?;
            }
        }
    }

    let mut combined: BTreeMap<String, SpecStdlibPackageEntry> = existing_map;
    let now = now_unix_secs();
    for idx in topo_incoming {
        let p = &payloads[idx];
        let is_official =
            validate_spec_package_name(p.package_name).map_err(CasError::InvalidInput)?;
        let mut dep_names = p.deps.clone();
        dep_names.sort();
        dep_names.dedup();
        let mut dep_pins = Vec::with_capacity(dep_names.len());
        for dn in dep_names {
            let target = combined.get(&dn).ok_or_else(|| {
                CasError::InvalidInput(format!(
                    "spec package '{}' depends on missing package '{dn}'",
                    p.package_name
                ))
            })?;
            dep_pins.push(SpecStdlibDepPin {
                package_name: target.package_name.clone(),
                version: target.version.clone(),
                semantic_digest: target.semantic_digest,
            });
        }
        let raw_source_digest = sha256(p.source_bytes);
        let semantic_digest = compute_spec_package_semantic_digest(p.source_bytes, &dep_pins)
            .map_err(CasError::InvalidInput)?;
        let official_auth = if is_official {
            let policy = official_policy.unwrap();
            let key = official_key_bytes.unwrap();
            let key_sha256 = sha256(key);
            let auth_tag = compute_official_auth_tag(
                key,
                &policy.publisher_id,
                p.package_name,
                p.version,
                raw_source_digest,
                semantic_digest,
            );
            Some(OfficialPublisherAuth {
                publisher_id: policy.publisher_id.clone(),
                key_sha256,
                auth_tag,
            })
        } else {
            None
        };
        let entry = SpecStdlibPackageEntry {
            package_name: p.package_name.to_string(),
            version: p.version.to_string(),
            official_namespace: is_official,
            raw_source_digest,
            semantic_digest,
            deps: dep_pins,
            provenance: SpecStdlibProvenance {
                author: p.author.to_string(),
                origin: p.origin.to_string(),
                published_unix_secs: now,
                official_auth,
            },
        };
        combined.insert(entry.package_name.clone(), entry);
    }

    let manifest = SpecStdlibManifest::new(combined.into_values().collect())
        .map_err(CasError::InvalidInput)?;
    for p in payloads {
        let _ = put_obj(cas, p.source_bytes)?;
    }
    let manifest_bytes = manifest.to_json().to_canonical_string().into_bytes();
    let manifest_digest = put_obj(cas, &manifest_bytes)?;
    let total_bytes: u64 = payloads.iter().fold(0u64, |acc, p| {
        acc.saturating_add(p.source_bytes.len() as u64)
    });
    let body = ReceiptBody {
        schema_version: 3,
        kind: ReceiptKind::SpecStdlibAdmission,
        behavior_id: None,
        deploy_id: None,
        core_kernel_id: kid,
        target_cone_id: TargetConeId::empty(),
        target_modules: Vec::new(),
        checker_mode: SPEC_STDLIB_CHECKER_MODE.into(),
        sandboxed: false,
        spec_digest: Some(manifest_digest),
        bin_digest: manifest_digest,
        challenge_export_digest: None,
        proof_export_digest: None,
        solution_source_digest: Some(manifest_digest),
        stdlib_digest: Some(manifest_digest),
        cost_bound: CostBound::zero(),
        min_n: 1,
        representative_n: 1,
        representative_cost: CostVec::default(),
        code_bytes: total_bytes,
        composition_style: CompositionStyle::Standalone,
        niche: NicheKey {
            control_style: ControlStyle::Branchless,
            isa_profile: IsaProfile::Rv64I,
            size_bucket: SizeBucket::Tiny,
            reuse_bucket: ReuseBucket::Standalone,
            composition_style: CompositionStyle::Standalone,
        },
        kernels_ok: 0,
        kernels_total: 0,
        kernel_names: Vec::new(),
        source_authority: None,
        checker_version: None,
        authored_provenance: None,
    };
    let rid = put_receipt(cas, &AdmissionReceipt::new(body, ReceiptTelemetry::now(0)))?;
    let rd = write_head(
        cas,
        &slot,
        rid,
        actual_parent,
        kid,
        TargetConeId::empty(),
        format!(
            "curated spec stdlib install (append={append}, packages={}, manifest={manifest_digest})",
            manifest.packages.len()
        ),
    )?;
    Ok((rd, rid, manifest_digest, manifest))
}

fn write_migration_journal(
    cas: &CasStore,
    journal: &StdlibMigrationJournal,
) -> Result<(), CasError> {
    atomic_write(
        &cas.migration_journal_path(),
        journal.to_json().to_pretty_string().as_bytes(),
    )
}

struct MigratedProoflibArtifacts {
    manifest_bytes: Vec<u8>,
    manifest_digest: Digest,
    prooflib_rcpt: AdmissionReceipt,
    install_rec: InstallRecord,
    rec_digest: Digest,
}

fn build_migrated_prooflib_artifacts(
    cas: &CasStore,
    legacy: &wrela_admit::cas::VerifiedLegacyStdlibRecord,
) -> Result<MigratedProoflibArtifacts, CasError> {
    let legacy_rcpt = cas.get_verified_receipt(legacy.receipt_id)?;
    let prooflib_manifest = ProoflibManifest::from_legacy(
        &legacy.manifest,
        legacy.core_kernel_id,
        legacy.target_cone_id,
        legacy.target_modules.clone(),
        legacy.receipt_id,
        legacy.manifest_digest,
        legacy.record_digest,
    )
    .map_err(CasError::InvalidInput)?;
    let manifest_bytes = prooflib_manifest
        .to_json()
        .to_canonical_string()
        .into_bytes();
    let manifest_digest = sha256(&manifest_bytes);
    let mut new_body = legacy_rcpt.body.clone();
    new_body.kind = ReceiptKind::ProoflibAdmission;
    new_body.stdlib_digest = Some(manifest_digest);
    let prooflib_rcpt = AdmissionReceipt::new(new_body, legacy_rcpt.telemetry.clone());
    let install_rec = InstallRecord {
        schema_version: 2,
        kind: InstallKind::Prooflib,
        slot: HeadSlot::Prooflib.canonical_slot_key(),
        target_digest: prooflib_rcpt.receipt_id,
        prev_record_digest: Some(legacy.record_digest),
        core_kernel_id: legacy.core_kernel_id,
        target_cone_id: legacy.target_cone_id,
        reason: format!(
            "migrated legacy stdlib proof head {} (receipt {}, manifest {}) to prooflib",
            legacy.record_digest, legacy.receipt_id, legacy.manifest_digest
        ),
    };
    let rec_digest = sha256(&install_rec.to_json().to_canonical_string().into_bytes());
    Ok(MigratedProoflibArtifacts {
        manifest_bytes,
        manifest_digest,
        prooflib_rcpt,
        install_rec,
        rec_digest,
    })
}

/// Locked, crash-recoverable migration moving a legacy proof head at `.cas/heads/stdlib`
/// (`InstallKind::Stdlib`, `ReceiptKind::StdlibAdmission`) to `.cas/heads/prooflib`
/// (`InstallKind::Prooflib`, `ReceiptKind::ProoflibAdmission`, `ProoflibManifest`) with full
/// cryptographic lineage preservation.
pub fn migrate_stdlib_heads(
    cas: &CasStore,
    root: Option<&Path>,
) -> Result<MigrationOutcome, CasError> {
    migrate_stdlib_heads_with_crash_point(cas, root, None)
}

pub fn migrate_stdlib_heads_with_crash_point(
    cas: &CasStore,
    root: Option<&Path>,
    crash_at: Option<MigrationCrashPoint>,
) -> Result<MigrationOutcome, CasError> {
    let l = cas.lock_exclusive()?;
    ensure_layout(cas)?;

    let journal_path = cas.migration_journal_path();
    let existing_journal = cas.read_migration_journal()?;
    let recovered_from_phase = existing_journal.as_ref().map(|j| j.phase);

    let (mut journal, maybe_artifacts) = if let Some(j) = existing_journal {
        // Validate on-disk state matches the recorded journal phase before resuming.
        match j.phase {
            MigrationPhase::ValidatedLegacy => {
                let legacy = cas
                    .verify_legacy_stdlib_head_with_lock(&l, Some(j.core_kernel_id), root)?
                    .ok_or_else(|| CasError::CorruptHead {
                        path: journal_path.clone(),
                        reason: "migration journal in ValidatedLegacy but legacy heads/stdlib is missing".into(),
                    })?;
                if legacy.record_digest != j.legacy_head_record_digest
                    || legacy.receipt_id != j.legacy_receipt_id
                    || legacy.manifest_digest != j.legacy_manifest_digest
                {
                    return Err(CasError::CorruptHead {
                        path: journal_path.clone(),
                        reason:
                            "migration journal legacy digests do not match current heads/stdlib"
                                .into(),
                    });
                }
                let arts = build_migrated_prooflib_artifacts(cas, &legacy)?;
                if arts.manifest_digest != j.target_prooflib_manifest_digest
                    || arts.prooflib_rcpt.receipt_id != j.target_prooflib_receipt_id
                    || arts.rec_digest != j.target_prooflib_record_digest
                {
                    return Err(CasError::CorruptHead {
                        path: journal_path.clone(),
                        reason:
                            "migration journal target digests diverge from deterministic artifacts"
                                .into(),
                    });
                }
                (j, Some((legacy, arts)))
            }
            MigrationPhase::ProoflibInstalled => {
                let phead =
                    cas.read_head(&HeadSlot::Prooflib)?
                        .ok_or_else(|| {
                            CasError::CorruptHead {
                        path: journal_path.clone(),
                        reason:
                            "migration journal in ProoflibInstalled but heads/prooflib is missing"
                                .into(),
                    }
                        })?;
                if phead.record_digest != j.target_prooflib_record_digest {
                    return Err(CasError::CorruptHead {
                        path: journal_path.clone(),
                        reason: format!(
                            "heads/prooflib record {} != journal target {}",
                            phead.record_digest, j.target_prooflib_record_digest
                        ),
                    });
                }
                let _ = cas.verify_install_chain(&HeadSlot::Prooflib, phead.record_digest)?;
                if let Some(shead) = cas.read_head(&HeadSlot::Stdlib)?
                    && shead.record_digest != j.legacy_head_record_digest
                {
                    return Err(CasError::MixedHeadKind {
                        path: cas.head_path(&HeadSlot::Stdlib),
                        expected_kind: InstallKind::Stdlib.as_str().into(),
                        actual_kind: format!("record {}", shead.record_digest),
                        reason:
                            "heads/stdlib changed unexpectedly during ProoflibInstalled recovery"
                                .into(),
                    });
                }
                (j, None)
            }
            MigrationPhase::LegacyRetired | MigrationPhase::Completed => {
                let phead =
                    cas.read_head(&HeadSlot::Prooflib)?
                        .ok_or_else(|| CasError::CorruptHead {
                            path: journal_path.clone(),
                            reason: format!(
                                "migration journal in {} but heads/prooflib is missing",
                                j.phase.as_str()
                            ),
                        })?;
                if phead.record_digest != j.target_prooflib_record_digest {
                    return Err(CasError::CorruptHead {
                        path: journal_path.clone(),
                        reason: format!(
                            "heads/prooflib record {} != journal target {}",
                            phead.record_digest, j.target_prooflib_record_digest
                        ),
                    });
                }
                let _ = cas.verify_install_chain(&HeadSlot::Prooflib, phead.record_digest)?;
                if let Some(shead) = cas.read_head(&HeadSlot::Stdlib)?
                    && shead.record_digest == j.legacy_head_record_digest
                {
                    return Err(CasError::CorruptHead {
                        path: journal_path.clone(),
                        reason: "migration journal claims LegacyRetired/Completed but legacy heads/stdlib still exists".into(),
                    });
                }
                (j, None)
            }
        }
    } else {
        // Fresh migration check.
        let has_prooflib = cas.head_path(&HeadSlot::Prooflib).is_file();
        let Some(shead) = cas.read_head(&HeadSlot::Stdlib)? else {
            if has_prooflib {
                let prooflib = cas
                    .verify_prooflib_head_with_lock(&l, None, root)?
                    .ok_or_else(|| CasError::NotFound {
                        what: "heads/prooflib".into(),
                    })?;
                return Ok(MigrationOutcome {
                    status: "already_migrated".into(),
                    migrated: false,
                    recovered_from_phase: None,
                    legacy_head_record_digest: prooflib
                        .manifest
                        .provenance
                        .migrated_from_legacy_record,
                    legacy_receipt_id: prooflib.manifest.provenance.migrated_from_legacy_receipt,
                    legacy_manifest_digest: prooflib
                        .manifest
                        .provenance
                        .migrated_from_legacy_manifest,
                    prooflib_record_digest: Some(prooflib.record_digest),
                    prooflib_receipt_id: Some(prooflib.receipt_id),
                    prooflib_manifest_digest: Some(prooflib.manifest_digest),
                    module_count: prooflib.modules.len(),
                    lineage_len: prooflib.lineage_len,
                });
            }
            // Check if orphaned legacy StdlibAdmission receipts exist with neither head!
            cas.check_slot_not_orphaned_with_lock(
                Some(&l),
                &HeadSlot::Stdlib,
                ReceiptKind::StdlibAdmission,
                |_| true,
                None,
            )?;
            return Ok(MigrationOutcome {
                status: "nothing_to_migrate".into(),
                migrated: false,
                recovered_from_phase: None,
                legacy_head_record_digest: None,
                legacy_receipt_id: None,
                legacy_manifest_digest: None,
                prooflib_record_digest: None,
                prooflib_receipt_id: None,
                prooflib_manifest_digest: None,
                module_count: 0,
                lineage_len: 0,
            });
        };

        let top = InstallRecord::from_json(&cas.get_verified_json_object(shead.record_digest)?)
            .map_err(|reason| CasError::CorruptRecord {
                digest: shead.record_digest,
                reason,
            })?;
        if top.slot != "stdlib" {
            return Err(CasError::MixedHeadKind {
                path: cas.head_path(&HeadSlot::Stdlib),
                expected_kind: InstallKind::Stdlib.as_str().into(),
                actual_kind: format!("{}/{}", top.slot, top.kind.as_str()),
                reason: "heads/stdlib points to record with wrong slot".into(),
            });
        }
        match top.kind {
            InstallKind::SpecStdlib => {
                // Already migrated to curated spec stdlib!
                let _ = cas.verify_spec_stdlib_head_with_lock(&l, None)?;
                let prooflib = cas.verify_prooflib_head_with_lock(&l, None, root)?;
                return Ok(MigrationOutcome {
                    status: "already_migrated".into(),
                    migrated: false,
                    recovered_from_phase: None,
                    legacy_head_record_digest: prooflib
                        .as_ref()
                        .and_then(|p| p.manifest.provenance.migrated_from_legacy_record),
                    legacy_receipt_id: prooflib
                        .as_ref()
                        .and_then(|p| p.manifest.provenance.migrated_from_legacy_receipt),
                    legacy_manifest_digest: prooflib
                        .as_ref()
                        .and_then(|p| p.manifest.provenance.migrated_from_legacy_manifest),
                    prooflib_record_digest: prooflib.as_ref().map(|p| p.record_digest),
                    prooflib_receipt_id: prooflib.as_ref().map(|p| p.receipt_id),
                    prooflib_manifest_digest: prooflib.as_ref().map(|p| p.manifest_digest),
                    module_count: prooflib.as_ref().map_or(0, |p| p.modules.len()),
                    lineage_len: prooflib.as_ref().map_or(0, |p| p.lineage_len),
                });
            }
            InstallKind::Stdlib => {
                if has_prooflib {
                    return Err(CasError::MixedHeadKind {
                        path: cas.head_path(&HeadSlot::Stdlib),
                        expected_kind: InstallKind::SpecStdlib.as_str().into(),
                        actual_kind: InstallKind::Stdlib.as_str().into(),
                        reason: "both legacy heads/stdlib (stdlib_head) and active heads/prooflib exist without a migration journal".into(),
                    });
                }
            }
            other => {
                return Err(CasError::MixedHeadKind {
                    path: cas.head_path(&HeadSlot::Stdlib),
                    expected_kind: InstallKind::Stdlib.as_str().into(),
                    actual_kind: other.as_str().into(),
                    reason: "heads/stdlib carries unexpected InstallKind".into(),
                });
            }
        }

        let legacy = cas
            .verify_legacy_stdlib_head_with_lock(&l, None, root)?
            .ok_or_else(|| CasError::NotFound {
                what: "legacy heads/stdlib".into(),
            })?;
        let arts = build_migrated_prooflib_artifacts(cas, &legacy)?;
        let now = now_unix_secs();
        let j = StdlibMigrationJournal::new(
            MigrationPhase::ValidatedLegacy,
            legacy.record_digest,
            legacy.receipt_id,
            legacy.manifest_digest,
            arts.manifest_digest,
            arts.prooflib_rcpt.receipt_id,
            arts.rec_digest,
            legacy.core_kernel_id,
            legacy.target_cone_id,
            now,
            now,
        );
        // Phase 1 commit boundary: fsynced ValidatedLegacy journal.
        write_migration_journal(cas, &j)?;
        if crash_at == Some(MigrationCrashPoint::AfterValidatedLegacy) {
            return Err(CasError::Io {
                path: journal_path,
                message: "simulated crash after ValidatedLegacy phase".into(),
            });
        }
        (j, Some((legacy, arts)))
    };

    // Phase 2: ProoflibInstalled
    if journal.phase == MigrationPhase::ValidatedLegacy {
        let (_legacy, arts) = maybe_artifacts.ok_or_else(|| {
            CasError::InvalidInput("missing migration artifacts for Phase 2".into())
        })?;
        let _ = put_obj(cas, &arts.manifest_bytes)?;
        let _ = put_receipt(cas, &arts.prooflib_rcpt)?;
        let stored_rd = put_obj(
            cas,
            &arts
                .install_rec
                .to_json()
                .to_canonical_string()
                .into_bytes(),
        )?;
        if stored_rd != arts.rec_digest {
            return Err(CasError::CorruptRecord {
                digest: stored_rd,
                reason: "install record digest mismatch during migration".into(),
            });
        }
        atomic_write(
            &cas.head_path(&HeadSlot::Prooflib),
            ChecksummedHead::new(&HeadSlot::Prooflib.canonical_slot_key(), stored_rd)
                .to_json()
                .to_pretty_string()
                .as_bytes(),
        )?;
        journal = journal.with_phase(MigrationPhase::ProoflibInstalled);
        write_migration_journal(cas, &journal)?;
        if crash_at == Some(MigrationCrashPoint::AfterProoflibInstalled) {
            return Err(CasError::Io {
                path: journal_path,
                message: "simulated crash after ProoflibInstalled phase".into(),
            });
        }
    }

    // Phase 3: LegacyRetired
    if journal.phase == MigrationPhase::ProoflibInstalled {
        // Re-verify heads/prooflib, its receipt, manifest, lineage, and all module objects
        // BEFORE unlinking legacy `.cas/heads/stdlib`.
        let phead = cas
            .read_head(&HeadSlot::Prooflib)?
            .ok_or_else(|| CasError::CorruptHead {
                path: cas.head_path(&HeadSlot::Prooflib),
                reason: "heads/prooflib missing before LegacyRetired".into(),
            })?;
        if phead.record_digest != journal.target_prooflib_record_digest {
            return Err(CasError::CorruptHead {
                path: cas.head_path(&HeadSlot::Prooflib),
                reason: "heads/prooflib diverged from migration journal".into(),
            });
        }
        let pchain = cas.verify_install_chain(&HeadSlot::Prooflib, phead.record_digest)?;
        if pchain[0].1.target_digest != journal.target_prooflib_receipt_id {
            return Err(CasError::CorruptHead {
                path: cas.head_path(&HeadSlot::Prooflib),
                reason: "heads/prooflib receipt target diverged from migration journal".into(),
            });
        }
        let pr = cas.get_verified_receipt(journal.target_prooflib_receipt_id)?;
        cas.verify_receipt_canonical_copy(&pr)?;
        if pr.body.kind != ReceiptKind::ProoflibAdmission || pr.body.checker_mode != "root" {
            return Err(CasError::MixedHeadKind {
                path: cas.receipt_path(pr.receipt_id),
                expected_kind: ReceiptKind::ProoflibAdmission.as_str().into(),
                actual_kind: pr.body.kind.as_str().into(),
                reason: "migrated prooflib target is not a root ProoflibAdmission receipt".into(),
            });
        }
        if pr.body.core_kernel_id != journal.core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: journal.core_kernel_id,
                actual: pr.body.core_kernel_id,
                context: "Phase 3 migrated prooflib receipt".into(),
            });
        }
        if pr.body.target_cone_id != journal.target_cone_id {
            return Err(CasError::TargetConeIdMismatch {
                expected: journal.target_cone_id,
                actual: pr.body.target_cone_id,
                target_modules: pr.body.target_modules.clone(),
                context: "Phase 3 migrated prooflib receipt".into(),
            });
        }
        cas.verify_receipt_checker_trust(&pr, Some(journal.core_kernel_id))?;
        if pr.body.stdlib_digest != Some(journal.target_prooflib_manifest_digest) {
            return Err(CasError::CorruptReceipt {
                path: cas.receipt_path(pr.receipt_id),
                reason: "Phase 3 migrated prooflib receipt stdlib_digest mismatch".into(),
            });
        }
        let pm = ProoflibManifest::from_json(
            &cas.get_verified_json_object(journal.target_prooflib_manifest_digest)?,
        )
        .map_err(|reason| CasError::CorruptRecord {
            digest: journal.target_prooflib_manifest_digest,
            reason,
        })?;
        if pm.core_kernel_id != pr.body.core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: pr.body.core_kernel_id,
                actual: pm.core_kernel_id,
                context: "Phase 3 migrated prooflib manifest".into(),
            });
        }
        if pm.target_cone_id != pr.body.target_cone_id {
            return Err(CasError::TargetConeIdMismatch {
                expected: pr.body.target_cone_id,
                actual: pm.target_cone_id,
                target_modules: pm.target_modules.clone(),
                context: "Phase 3 migrated prooflib manifest".into(),
            });
        }
        cas.verify_prooflib_legacy_lineage(
            &pchain,
            &pm,
            journal.target_prooflib_manifest_digest,
            root,
        )?;
        for entry in &pm.modules {
            let _ = cas.get_verified_object(entry.source_digest)?;
            let _ = cas.get_verified_object(entry.olean_digest)?;
            cas.verify_export_object_integrity(entry.export_digest)?;
        }
        cas.verify_receipt_objects(&pr.body)?;

        let legacy_head_path = cas.head_path(&HeadSlot::Stdlib);
        if legacy_head_path.is_file() {
            fs::remove_file(&legacy_head_path).map_err(|e| CasError::Io {
                path: legacy_head_path.clone(),
                message: e.to_string(),
            })?;
            sync_dir(&cas.heads_dir())?;
        }
        journal = journal.with_phase(MigrationPhase::LegacyRetired);
        write_migration_journal(cas, &journal)?;
        if crash_at == Some(MigrationCrashPoint::AfterLegacyRetired) {
            return Err(CasError::Io {
                path: journal_path,
                message: "simulated crash after LegacyRetired phase".into(),
            });
        }
    }

    // Phase 4: Completed & atomic journal cleanup
    if journal.phase == MigrationPhase::LegacyRetired {
        journal = journal.with_phase(MigrationPhase::Completed);
        write_migration_journal(cas, &journal)?;
    }
    if journal.phase == MigrationPhase::Completed && journal_path.is_file() {
        fs::remove_file(&journal_path).map_err(|e| CasError::Io {
            path: journal_path.clone(),
            message: e.to_string(),
        })?;
        sync_dir(&cas.heads_dir())?;
    }

    // Final end-to-end verification of the migrated prooflib head and lineage.
    let verified = cas
        .verify_prooflib_head_with_lock(&l, None, root)?
        .ok_or_else(|| CasError::CorruptHead {
            path: cas.head_path(&HeadSlot::Prooflib),
            reason: "post-migration heads/prooflib missing".into(),
        })?;

    Ok(MigrationOutcome {
        status: if recovered_from_phase.is_some() {
            "recovered".into()
        } else {
            "migrated".into()
        },
        migrated: true,
        recovered_from_phase,
        legacy_head_record_digest: Some(journal.legacy_head_record_digest),
        legacy_receipt_id: Some(journal.legacy_receipt_id),
        legacy_manifest_digest: Some(journal.legacy_manifest_digest),
        prooflib_record_digest: Some(verified.record_digest),
        prooflib_receipt_id: Some(verified.receipt_id),
        prooflib_manifest_digest: Some(verified.manifest_digest),
        module_count: verified.modules.len(),
        lineage_len: verified.lineage_len,
    })
}

fn load_recover_receipt(
    cas: &CasStore,
    rid: Digest,
    kind: ReceiptKind,
    bid: Option<BehaviorId>,
    kid: CoreKernelId,
    root: Option<&Path>,
    ctx: &str,
) -> Result<AdmissionReceipt, CasError> {
    let r = cas.get_verified_receipt(rid)?;
    if r.body.kind != kind || (bid.is_some() && r.body.behavior_id != bid) {
        return Err(CasError::InvalidInput(format!(
            "receipt mismatch for {ctx}"
        )));
    }
    if r.body.core_kernel_id != kid {
        return Err(CasError::CoreKernelIdMismatch {
            expected: kid,
            actual: r.body.core_kernel_id,
            context: ctx.into(),
        });
    }
    cas.verify_receipt_target_cone(&r, root, ctx)?;
    Ok(r)
}
pub fn recover_app_head(
    cas: &CasStore,
    bid: BehaviorId,
    rid: Digest,
    kid: CoreKernelId,
    root: Option<&Path>,
    reason: impl Into<String>,
    force: bool,
) -> Result<Digest, CasError> {
    let l = cas.lock_exclusive()?;
    let r = load_recover_receipt(
        cas,
        rid,
        ReceiptKind::AppAdmission,
        Some(bid),
        kid,
        root,
        "recover_app_head",
    )?;
    cas.verify_receipt_checker_trust(&r, Some(kid))?;
    cas.verify_receipt_objects(&r.body)?;
    let _ = put_receipt(cas, &r)?;
    cas.verify_receipt_canonical_copy(&r)?;
    let app_slot = HeadSlot::App(bid);
    let arch_ok = matches!(cas.read_archive_with_lock(&l, bid), Ok(Some(_)));
    let (skip_app, prev) = match cas.read_head(&app_slot) {
        Ok(Some(h)) => match cas.verify_install_chain(&app_slot, h.record_digest) {
            Ok(_) if arch_ok && !force => {
                return Err(CasError::InvalidInput(
                    "app head healthy; pass --force-rollback".into(),
                ));
            }
            Ok(c) if !arch_ok && !force => {
                if c[0].1.target_digest != rid {
                    return Err(CasError::InvalidInput(
                        "refusing rollback while recovering archive without --force-rollback"
                            .into(),
                    ));
                } else {
                    (true, Some(h.record_digest))
                }
            }
            Ok(_) => (false, Some(h.record_digest)),
            Err(_) => (false, None),
        },
        _ => (false, None),
    };
    let rs = reason.into();
    let app_rd = if skip_app {
        prev.unwrap()
    } else {
        write_head(
            cas,
            &app_slot,
            rid,
            prev,
            kid,
            r.body.target_cone_id,
            rs.clone(),
        )?
    };
    let (pa, mut arch) = match cas.read_archive_with_lock(&l, bid) {
        Ok(Some((d, a))) => (Some(d), a),
        _ => (None, MapElitesArchive::new()),
    };
    arch.record(r.body.niche, r.body.to_candidate_metrics(rid));
    let ab = put_obj(cas, &arch.to_json().to_canonical_string().into_bytes())?;
    let ard = write_head(
        cas,
        &HeadSlot::Archive(bid),
        ab,
        pa,
        kid,
        TargetConeId::empty(),
        if skip_app {
            rs
        } else {
            "recover archive head".into()
        },
    )?;
    Ok(if skip_app { ard } else { app_rd })
}
pub fn recover_refutation_head(
    cas: &CasStore,
    bid: BehaviorId,
    rid: Digest,
    kid: CoreKernelId,
    root: Option<&Path>,
    reason: impl Into<String>,
    force: bool,
) -> Result<Digest, CasError> {
    let _l = cas.lock_exclusive()?;
    let r = load_recover_receipt(
        cas,
        rid,
        ReceiptKind::RefutationAdmission,
        Some(bid),
        kid,
        root,
        "recover_refutation",
    )?;
    if r.body.spec_digest.is_none()
        || r.body.challenge_export_digest.is_none()
        || r.body.proof_export_digest.is_none()
    {
        return Err(CasError::InvalidInput("invalid refutation receipt".into()));
    }
    cas.verify_receipt_checker_trust(&r, Some(kid))?;
    cas.verify_receipt_objects(&r.body)?;
    let _ = put_receipt(cas, &r)?;
    cas.verify_receipt_canonical_copy(&r)?;
    let slot = HeadSlot::Refutation(bid);
    write_head(
        cas,
        &slot,
        rid,
        check_healthy_recover(cas, &slot, force)?,
        kid,
        r.body.target_cone_id,
        reason,
    )
}
pub fn recover_lift_head(
    cas: &CasStore,
    bid: BehaviorId,
    rid: Digest,
    kid: CoreKernelId,
    root: Option<&Path>,
    reason: impl Into<String>,
    force: bool,
) -> Result<Digest, CasError> {
    let l = cas.lock_exclusive()?;
    let r = load_recover_receipt(
        cas,
        rid,
        ReceiptKind::LiftAdmission,
        Some(bid),
        kid,
        root,
        "recover_lift",
    )?;
    let md = r
        .body
        .solution_source_digest
        .ok_or_else(|| CasError::CorruptReceipt {
            path: cas.receipt_path(rid),
            reason: "missing lift manifest".into(),
        })?;
    let m = LiftReceipt::from_json(&cas.get_verified_json_object(md)?)
        .map_err(|reason| CasError::CorruptRecord { digest: md, reason })?;
    let src = cas.verify_source_app_for_lift_with_lock(&l, bid, m.source_receipt_id)?;
    cas.check_lift_manifest(&r, &m, md, &src)?;
    cas.verify_receipt_objects(&r.body)?;
    for o in m.non_export_object_digests() {
        let _ = cas.get_verified_object(o)?;
    }
    let _ = decode_program_bytes(&cas.get_verified_object(m.bin_digest)?)
        .map_err(|e| CasError::InvalidInput(e.to_string()))?;
    let _ = put_receipt(cas, &r)?;
    cas.verify_receipt_canonical_copy(&r)?;
    let slot = HeadSlot::Lift(bid);
    write_head(
        cas,
        &slot,
        rid,
        check_healthy_recover(cas, &slot, force)?,
        kid,
        r.body.target_cone_id,
        reason,
    )
}
pub fn recover_prooflib_head(
    cas: &CasStore,
    rid: Digest,
    kid: CoreKernelId,
    root: Option<&Path>,
    reason: impl Into<String>,
    force: bool,
) -> Result<Digest, CasError> {
    let l = cas.lock_exclusive()?;
    ensure_no_legacy_stdlib_blocker(cas, &l)?;
    let r = load_recover_receipt(
        cas,
        rid,
        ReceiptKind::ProoflibAdmission,
        None,
        kid,
        root,
        "recover_prooflib",
    )?;
    cas.verify_receipt_checker_trust(&r, Some(kid))?;
    let md = r
        .body
        .stdlib_digest
        .ok_or_else(|| CasError::CorruptReceipt {
            path: cas.receipt_path(rid),
            reason: "ProoflibAdmission missing stdlib_digest (manifest digest)".into(),
        })?;
    let m = ProoflibManifest::from_json(&cas.get_verified_json_object(md)?)
        .map_err(|reason| CasError::CorruptRecord { digest: md, reason })?;
    if m.core_kernel_id != r.body.core_kernel_id {
        return Err(CasError::CoreKernelIdMismatch {
            expected: r.body.core_kernel_id,
            actual: m.core_kernel_id,
            context: "recover_prooflib manifest".into(),
        });
    }
    if m.target_cone_id != r.body.target_cone_id {
        return Err(CasError::TargetConeIdMismatch {
            expected: r.body.target_cone_id,
            actual: m.target_cone_id,
            target_modules: m.target_modules.clone(),
            context: "recover_prooflib manifest".into(),
        });
    }
    for e in &m.modules {
        let _ = cas.get_verified_object(e.source_digest)?;
        let _ = cas.get_verified_object(e.olean_digest)?;
        cas.verify_export_object_integrity(e.export_digest)?;
    }
    cas.verify_receipt_objects(&r.body)?;
    let _ = put_receipt(cas, &r)?;
    cas.verify_receipt_canonical_copy(&r)?;
    let mut prev = check_healthy_recover(cas, &HeadSlot::Prooflib, force)?;
    if let Some(prev_rd) = prev {
        let prev_chain = cas.verify_install_chain(&HeadSlot::Prooflib, prev_rd)?;
        cas.verify_prooflib_legacy_lineage(&prev_chain, &m, md, root)?;
    } else if let Some(leg_rd) = m.provenance.migrated_from_legacy_record {
        let leg_chain = cas.verify_legacy_stdlib_install_chain(leg_rd)?;
        cas.verify_prooflib_legacy_lineage(&leg_chain, &m, md, root)?;
        prev = Some(leg_rd);
    }
    write_head(
        cas,
        &HeadSlot::Prooflib,
        rid,
        prev,
        kid,
        r.body.target_cone_id,
        reason,
    )
}
pub fn recover_stdlib_head(
    cas: &CasStore,
    rid: Digest,
    kid: CoreKernelId,
    root: Option<&Path>,
    reason: impl Into<String>,
    force: bool,
) -> Result<Digest, CasError> {
    let l = cas.lock_exclusive()?;
    ensure_no_legacy_stdlib_blocker(cas, &l)?;
    let raw_r = cas.get_verified_receipt(rid)?;
    if raw_r.body.kind == ReceiptKind::StdlibAdmission {
        return Err(CasError::MixedHeadKind {
            path: cas.head_path(&HeadSlot::Stdlib),
            expected_kind: ReceiptKind::SpecStdlibAdmission.as_str().into(),
            actual_kind: ReceiptKind::StdlibAdmission.as_str().into(),
            reason: "refusing to install legacy proof StdlibAdmission receipt onto curated spec stdlib `.cas/heads/stdlib`; migrate legacy proof libraries to `.cas/heads/prooflib`".into(),
        });
    }
    let r = load_recover_receipt(
        cas,
        rid,
        ReceiptKind::SpecStdlibAdmission,
        None,
        kid,
        root,
        "recover_stdlib",
    )?;
    cas.verify_spec_stdlib_receipt_attestation(&r)?;
    let md = r
        .body
        .stdlib_digest
        .ok_or_else(|| CasError::CorruptReceipt {
            path: cas.receipt_path(rid),
            reason: "SpecStdlibAdmission missing stdlib_digest".into(),
        })?;
    let m = SpecStdlibManifest::from_json(&cas.get_verified_json_object(md)?)
        .map_err(|reason| CasError::CorruptRecord { digest: md, reason })?;
    for pkg in &m.packages {
        let raw_bytes = cas.get_verified_object(pkg.raw_source_digest)?;
        let recomputed =
            compute_spec_package_semantic_digest(&raw_bytes, &pkg.deps).map_err(|reason| {
                CasError::CorruptRecord {
                    digest: pkg.raw_source_digest,
                    reason,
                }
            })?;
        if recomputed != pkg.semantic_digest {
            return Err(CasError::CorruptRecord {
                digest: pkg.raw_source_digest,
                reason: format!(
                    "spec package '{}' semantic_digest mismatch during recovery",
                    pkg.package_name
                ),
            });
        }
    }
    cas.verify_receipt_objects(&r.body)?;
    let _ = put_receipt(cas, &r)?;
    cas.verify_receipt_canonical_copy(&r)?;
    write_head(
        cas,
        &HeadSlot::Stdlib,
        rid,
        check_healthy_recover(cas, &HeadSlot::Stdlib, force)?,
        kid,
        r.body.target_cone_id,
        reason,
    )
}
pub fn recover_compiler_head(
    cas: &CasStore,
    rid: Digest,
    kid: CoreKernelId,
    reason: impl Into<String>,
    force: bool,
) -> Result<Digest, CasError> {
    let _l = cas.lock_exclusive()?;
    let r = cas.get_verified_receipt(rid)?;
    let _ = cas.verify_root_stage2_receipt(
        &r,
        ReceiptKind::CompilerAdmission,
        Some(kid),
        "compiler receipt",
    )?;
    let _ = put_receipt(cas, &r)?;
    write_head(
        cas,
        &HeadSlot::Compiler,
        rid,
        check_healthy_recover(cas, &HeadSlot::Compiler, force)?,
        kid,
        r.body.target_cone_id,
        reason,
    )
}

#[cfg(test)]
mod px10_crash_migration_tests {
    use super::*;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};
    use wrela_admit::cas::{StdlibManifest, StdlibModuleEntry};
    use wrela_admit::elf::encode_program_bytes;

    static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

    fn temp_cas(tag: &str) -> (PathBuf, CasStore) {
        let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "wrela_px10_cas_write_{tag}_{}_{}",
            std::process::id(),
            seq
        ));
        let _ = fs::remove_dir_all(&dir);
        (dir.clone(), CasStore::new(&dir))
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

    /// Populates a legacy proof store with a 2-step `stdlib_head` lineage at `.cas/heads/stdlib`.
    fn seed_legacy_proof_store(cas: &CasStore, kid: CoreKernelId) -> (Digest, Digest, Digest) {
        ensure_layout(cas).unwrap();
        let src1 = b"namespace LegacyOne\ntheorem t1 : True := trivial\nend LegacyOne\n";
        let ol1 = b"LEGACY_OLEAN_1";
        let exp1 = b"{\"mod\":\"LegacyOne\"}\n";
        let (sd1, od1, ed1) = (
            put_obj(cas, src1).unwrap(),
            put_obj(cas, ol1).unwrap(),
            put_exp(cas, exp1, None).unwrap(),
        );
        let m1 = StdlibManifest {
            schema_version: 2,
            modules: vec![StdlibModuleEntry {
                module_name: "LegacyOne".into(),
                source_digest: sd1,
                olean_digest: od1,
                export_digest: ed1,
                const_names: vec!["LegacyOne.t1".into()],
                deps: Vec::new(),
                library_size: 12,
            }],
            spec_behavior_ids: vec![BehaviorId::new(sha256(b"legacy_bid_1"))],
            mdl_before_total: 200,
            mdl_after_total: 120,
            mdl_saved_units: 80,
        };
        let md1 = put_obj(cas, &m1.to_json().to_canonical_string().into_bytes()).unwrap();
        let r1 = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 3,
                kind: ReceiptKind::StdlibAdmission,
                behavior_id: None,
                deploy_id: None,
                core_kernel_id: kid,
                target_cone_id: TargetConeId::empty(),
                target_modules: Vec::new(),
                checker_mode: "root".into(),
                sandboxed: true,
                spec_digest: None,
                bin_digest: sd1,
                challenge_export_digest: None,
                proof_export_digest: Some(ed1),
                solution_source_digest: Some(sd1),
                stdlib_digest: Some(md1),
                cost_bound: CostBound::zero(),
                min_n: 1,
                representative_n: 1,
                representative_cost: CostVec::default(),
                code_bytes: src1.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: NicheKey {
                    control_style: ControlStyle::Branchless,
                    isa_profile: IsaProfile::Rv64I,
                    size_bucket: SizeBucket::Tiny,
                    reuse_bucket: ReuseBucket::StdlibBacked,
                    composition_style: CompositionStyle::Standalone,
                },
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: six_kernels(),
                source_authority: None,
                checker_version: None,
                authored_provenance: None,
            },
            ReceiptTelemetry::now(0),
        );
        let rid1 = put_receipt(cas, &r1).unwrap();
        let rec1 = InstallRecord {
            schema_version: 2,
            kind: InstallKind::Stdlib,
            slot: "stdlib".into(),
            target_digest: rid1,
            prev_record_digest: None,
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            reason: "legacy v1".into(),
        };
        let rd1 = put_obj(cas, &rec1.to_json().to_canonical_string().into_bytes()).unwrap();

        let src2 = b"import LegacyOne\nnamespace LegacyTwo\ntheorem t2 : True := LegacyOne.t1\nend LegacyTwo\n";
        let ol2 = b"LEGACY_OLEAN_2";
        let exp2 = b"{\"mod\":\"LegacyTwo\"}\n";
        let (sd2, od2, ed2) = (
            put_obj(cas, src2).unwrap(),
            put_obj(cas, ol2).unwrap(),
            put_exp(cas, exp2, None).unwrap(),
        );
        let m2 = StdlibManifest {
            schema_version: 2,
            modules: vec![
                m1.modules[0].clone(),
                StdlibModuleEntry {
                    module_name: "LegacyTwo".into(),
                    source_digest: sd2,
                    olean_digest: od2,
                    export_digest: ed2,
                    const_names: vec!["LegacyTwo.t2".into()],
                    deps: vec!["LegacyOne".into()],
                    library_size: 16,
                },
            ],
            spec_behavior_ids: vec![
                BehaviorId::new(sha256(b"legacy_bid_1")),
                BehaviorId::new(sha256(b"legacy_bid_2")),
            ],
            mdl_before_total: 400,
            mdl_after_total: 220,
            mdl_saved_units: 180,
        };
        let md2 = put_obj(cas, &m2.to_json().to_canonical_string().into_bytes()).unwrap();
        let r2 = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 3,
                kind: ReceiptKind::StdlibAdmission,
                behavior_id: None,
                deploy_id: None,
                core_kernel_id: kid,
                target_cone_id: TargetConeId::empty(),
                target_modules: Vec::new(),
                checker_mode: "root".into(),
                sandboxed: true,
                spec_digest: None,
                bin_digest: sd2,
                challenge_export_digest: None,
                proof_export_digest: Some(ed2),
                solution_source_digest: Some(sd2),
                stdlib_digest: Some(md2),
                cost_bound: CostBound::zero(),
                min_n: 1,
                representative_n: 1,
                representative_cost: CostVec::default(),
                code_bytes: src2.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: NicheKey {
                    control_style: ControlStyle::Branchless,
                    isa_profile: IsaProfile::Rv64I,
                    size_bucket: SizeBucket::Tiny,
                    reuse_bucket: ReuseBucket::StdlibBacked,
                    composition_style: CompositionStyle::Standalone,
                },
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: six_kernels(),
                source_authority: None,
                checker_version: None,
                authored_provenance: None,
            },
            ReceiptTelemetry::now(0),
        );
        let rid2 = put_receipt(cas, &r2).unwrap();
        let rec2 = InstallRecord {
            schema_version: 2,
            kind: InstallKind::Stdlib,
            slot: "stdlib".into(),
            target_digest: rid2,
            prev_record_digest: Some(rd1),
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            reason: "legacy v2".into(),
        };
        let rd2 = put_obj(cas, &rec2.to_json().to_canonical_string().into_bytes()).unwrap();
        atomic_write(
            &cas.head_path(&HeadSlot::Stdlib),
            ChecksummedHead::new("stdlib", rd2)
                .to_json()
                .to_pretty_string()
                .as_bytes(),
        )
        .unwrap();
        (rd2, rid2, md2)
    }

    #[test]
    fn crash_injection_at_every_commit_boundary_recovers_deterministically_and_rejects_tampered_journal()
     {
        let kid = CoreKernelId::new(sha256(b"px10_kid"));
        let crash_points = [
            (
                "phase1_validated",
                MigrationCrashPoint::AfterValidatedLegacy,
                MigrationPhase::ValidatedLegacy,
            ),
            (
                "phase2_installed",
                MigrationCrashPoint::AfterProoflibInstalled,
                MigrationPhase::ProoflibInstalled,
            ),
            (
                "phase3_retired",
                MigrationCrashPoint::AfterLegacyRetired,
                MigrationPhase::LegacyRetired,
            ),
        ];

        let mut expected_prooflib_record: Option<Digest> = None;
        for (tag, cp, expected_phase) in crash_points {
            let (dir, cas) = temp_cas(tag);
            let (leg_rd, leg_rid, leg_md) = seed_legacy_proof_store(&cas, kid);

            // Before migration, reading curated stdlib or prooflib MUST fail closed with MigrationRequired!
            assert!(matches!(
                cas.verify_spec_stdlib_head(Some(kid)),
                Err(CasError::MigrationRequired { .. })
            ));
            assert!(matches!(
                cas.verify_prooflib_head(Some(kid), None),
                Err(CasError::MigrationRequired { .. })
            ));
            assert!(matches!(
                cas.check_recovery_invariant(),
                Err(CasError::MigrationRequired { .. })
            ));

            // Inject crash at the exact commit boundary.
            let err = migrate_stdlib_heads_with_crash_point(&cas, None, Some(cp))
                .expect_err("crash point must abort migration");
            assert!(err.to_string().contains("simulated crash"));

            // Verify journal exists on disk in the exact expected phase, and normal reads fail closed.
            let j = cas.read_migration_journal().unwrap().unwrap();
            assert_eq!(j.phase, expected_phase);
            assert!(matches!(
                cas.verify_spec_stdlib_head(Some(kid)),
                Err(CasError::MigrationRequired { .. })
            ));
            assert!(matches!(
                cas.verify_prooflib_head(Some(kid), None),
                Err(CasError::MigrationRequired { .. })
            ));

            // Tampering 1 byte of the journal MUST fail closed immediately!
            let jp = cas.migration_journal_path();
            let orig_journal = fs::read(&jp).unwrap();
            let mut tampered = orig_journal.clone();
            let pos = tampered
                .windows(5)
                .position(|w| w == b"phase")
                .expect("journal has phase");
            tampered[pos] = b'P';
            fs::write(&jp, &tampered).unwrap();
            assert!(matches!(
                migrate_stdlib_heads(&cas, None),
                Err(CasError::CorruptHead { .. })
            ));
            fs::write(&jp, &orig_journal).unwrap();

            // Restart migration -> deterministic idempotent recovery!
            let out = migrate_stdlib_heads(&cas, None).expect("recovery must succeed");
            assert_eq!(out.status, "recovered");
            assert!(out.migrated);
            assert_eq!(out.recovered_from_phase, Some(expected_phase));
            assert_eq!(out.legacy_head_record_digest, Some(leg_rd));
            assert_eq!(out.legacy_receipt_id, Some(leg_rid));
            assert_eq!(out.legacy_manifest_digest, Some(leg_md));
            assert_eq!(out.module_count, 2);
            // Complete legacy history preserved: prooflib tip -> legacy v2 -> legacy v1 (len = 3)!
            assert_eq!(out.lineage_len, 3);
            assert!(!cas.migration_journal_path().exists());
            assert!(!cas.head_path(&HeadSlot::Stdlib).exists());
            assert!(cas.head_path(&HeadSlot::Prooflib).is_file());

            // Deterministic digest across all 3 crash recovery paths!
            if let Some(prev) = expected_prooflib_record {
                assert_eq!(out.prooflib_record_digest, Some(prev));
            } else {
                expected_prooflib_record = out.prooflib_record_digest;
            }

            // Re-running migration again is cleanly idempotent.
            let again = migrate_stdlib_heads(&cas, None).unwrap();
            assert_eq!(again.status, "already_migrated");
            assert!(!again.migrated);
            assert_eq!(again.prooflib_record_digest, out.prooflib_record_digest);

            // Recovery invariant is now healthy, prooflib verifies, curated stdlib is empty (no aliasing!).
            cas.check_recovery_invariant().unwrap();
            let pf = cas.verify_prooflib_head(Some(kid), None).unwrap().unwrap();
            assert_eq!(pf.modules.len(), 2);
            assert_eq!(pf.lineage_len, 3);
            assert_eq!(
                pf.manifest.provenance.migrated_from_legacy_receipt,
                Some(leg_rid)
            );
            assert!(cas.verify_spec_stdlib_head(Some(kid)).unwrap().is_none());

            let _ = fs::remove_dir_all(&dir);
        }
    }

    #[test]
    fn prooflib_update_does_not_invalidate_prior_app_receipt_and_official_namespace_enforced() {
        let (dir, cas) = temp_cas("prooflib_update_and_ns");
        let kid = CoreKernelId::new(sha256(b"px10_kid2"));

        // 1. Install Prooflib v1.
        let (pf1_rd, pf1_rid, _) = install_verified_prooflib(
            &cas,
            ProoflibModulePayload {
                module_name: "LibOne",
                source_bytes: b"namespace LibOne\ntheorem a : True := trivial\nend LibOne\n",
                olean_bytes: b"OL1",
                export_bytes: b"{\"mod\":\"LibOne\"}\n",
                const_names: vec!["LibOne.a".into()],
                deps: Vec::new(),
                library_size: 10,
            },
            Vec::new(),
            "LibOne",
            100,
            50,
            50,
            six_kernels(),
            kid,
            TargetConeId::empty(),
            Vec::new(),
            None,
            false,
            None,
        )
        .unwrap();

        // 2. Admit an App referencing Prooflib v1 receipt digest.
        let bid = BehaviorId::new(sha256(b"app_behavior"));
        let bin = encode_program_bytes(&[0x0000_0513, 0x0000_8067]);
        let spec_bytes = b"spec ok {}";
        let ch_exp = b"{\"ch\":1}\n";
        let pf_exp = b"{\"pf\":1}\n";
        let app_rcpt = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 3,
                kind: ReceiptKind::AppAdmission,
                behavior_id: Some(bid),
                deploy_id: None,
                core_kernel_id: kid,
                target_cone_id: TargetConeId::empty(),
                target_modules: Vec::new(),
                checker_mode: "root".into(),
                sandboxed: true,
                spec_digest: Some(sha256(spec_bytes)),
                bin_digest: sha256(&bin),
                challenge_export_digest: Some(sha256(ch_exp)),
                proof_export_digest: Some(sha256(pf_exp)),
                solution_source_digest: None,
                stdlib_digest: Some(pf1_rid),
                cost_bound: CostBound::from_linear(0, 2, 0, 0, 0, 0, 0, 0),
                min_n: 1,
                representative_n: 1,
                representative_cost: CostVec {
                    alu: 2,
                    mem: 0,
                    branch: 0,
                    mul_div: 0,
                },
                code_bytes: bin.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: NicheKey {
                    control_style: ControlStyle::Branchless,
                    isa_profile: IsaProfile::Rv64I,
                    size_bucket: SizeBucket::Tiny,
                    reuse_bucket: ReuseBucket::StdlibBacked,
                    composition_style: CompositionStyle::Standalone,
                },
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: six_kernels(),
                source_authority: None,
                checker_version: None,
                authored_provenance: None,
            },
            ReceiptTelemetry::now(0),
        );
        admit_verified_app_with_repo_root(
            &cas,
            &app_rcpt,
            &[spec_bytes, &bin, ch_exp, pf_exp],
            true,
            false,
            None,
        )
        .unwrap();

        // 3. Update `.cas/heads/prooflib` (append LibTwo) AND replace with LibThree.
        let (_, _, man2) = install_verified_prooflib(
            &cas,
            ProoflibModulePayload {
                module_name: "LibTwo",
                source_bytes:
                    b"import LibOne\nnamespace LibTwo\ntheorem b : True := LibOne.a\nend LibTwo\n",
                olean_bytes: b"OL2",
                export_bytes: b"{\"mod\":\"LibTwo\"}\n",
                const_names: vec!["LibTwo.b".into()],
                deps: vec!["LibOne".into()],
                library_size: 12,
            },
            Vec::new(),
            "LibTwo",
            200,
            100,
            100,
            six_kernels(),
            kid,
            TargetConeId::empty(),
            Vec::new(),
            None,
            true,
            Some(pf1_rd),
        )
        .unwrap();
        assert_eq!(man2.modules.len(), 2);

        // Prior admitted app MUST remain 100% valid!
        let resolved = cas
            .resolve_verified_app_binary(bid, Some(app_rcpt.receipt_id), kid, None)
            .expect("prooflib update must NEVER invalidate prior app receipt");
        assert_eq!(resolved.receipt.receipt_id, app_rcpt.receipt_id);

        // 4. Unauthorized official `std.core` rejected; user package `acme.math` allowed; authorized `std` allowed.
        let std_payload = [SpecStdlibPackagePayload {
            package_name: "std",
            version: "1.0.0",
            source_bytes: b"vocab StdCore { def id(x : U64) -> U64 = x }",
            deps: Vec::new(),
            author: "eve",
            origin: "evil",
            claim_official_namespace: true,
        }];
        assert!(matches!(
            install_verified_spec_stdlib(&cas, &std_payload, None, None, kid, false, None),
            Err(CasError::UnauthorizedNamespace { .. })
        ));

        let user_payload = [SpecStdlibPackagePayload {
            package_name: "acme.math",
            version: "1.0.0",
            source_bytes: b"vocab AcmeMath { def inc(x : U64) -> U64 = x + 1 }",
            deps: Vec::new(),
            author: "acme",
            origin: "acme/specs",
            claim_official_namespace: false,
        }];
        let (u_rd, _, _, u_man) =
            install_verified_spec_stdlib(&cas, &user_payload, None, None, kid, false, None)
                .expect("non-std user package must be permitted");
        assert_eq!(u_man.packages.len(), 1);
        assert!(!u_man.packages[0].official_namespace);

        // Stale parent rejected on --append!
        let stale_parent = sha256(b"wrong_parent");
        let user_payload2 = [SpecStdlibPackagePayload {
            package_name: "acme.extra",
            version: "1.0.0",
            source_bytes: b"vocab AcmeExtra { def z() -> U64 = 0 }",
            deps: vec!["acme.math".into()],
            author: "acme",
            origin: "acme/specs",
            claim_official_namespace: false,
        }];
        assert!(matches!(
            install_verified_spec_stdlib(
                &cas,
                &user_payload2,
                None,
                None,
                kid,
                true,
                Some(stale_parent)
            ),
            Err(CasError::InvalidInput(_))
        ));

        // Valid parent succeeds!
        let (_, _, _, man_both) =
            install_verified_spec_stdlib(&cas, &user_payload2, None, None, kid, true, Some(u_rd))
                .unwrap();
        assert_eq!(man_both.packages.len(), 2);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn blocking1_spec_stdlib_receipt_uses_honest_non_lean_attestation_and_rejects_faked_lean_quorum()
     {
        let (dir, cas) = temp_cas("blocking1_honest_attestation");
        let kid = CoreKernelId::new(sha256(b"b1_kid"));

        let payload = [SpecStdlibPackagePayload {
            package_name: "acme.honest",
            version: "1.0.0",
            source_bytes: b"vocab AcmeHonest { def x() -> U64 = 1 }",
            deps: Vec::new(),
            author: "acme",
            origin: "acme/specs",
            claim_official_namespace: false,
        }];
        let (_rd, rid, md, _man) =
            install_verified_spec_stdlib(&cas, &payload, None, None, kid, false, None).unwrap();

        let rcpt = cas.get_verified_receipt(rid).unwrap();
        assert_eq!(rcpt.body.kind, ReceiptKind::SpecStdlibAdmission);
        assert_eq!(rcpt.body.checker_mode, SPEC_STDLIB_CHECKER_MODE);
        assert!(!rcpt.body.sandboxed);
        assert_eq!(rcpt.body.kernels_ok, 0);
        assert_eq!(rcpt.body.kernels_total, 0);
        assert!(rcpt.body.kernel_names.is_empty());
        assert!(cas.verify_spec_stdlib_head(Some(kid)).unwrap().is_some());
        assert!(cas.verify_receipt_checker_trust(&rcpt, Some(kid)).is_ok());

        // Adversarial: craft a tampered SpecStdlibAdmission receipt claiming 6 Lean kernels + checker_mode="root".
        let mut fake_body = rcpt.body.clone();
        fake_body.checker_mode = "root".into();
        fake_body.sandboxed = true;
        fake_body.kernels_ok = 6;
        fake_body.kernels_total = 6;
        fake_body.kernel_names = six_kernels();
        let fake_rcpt = AdmissionReceipt::new(fake_body, ReceiptTelemetry::now(0));
        let fake_rid = put_receipt(&cas, &fake_rcpt).unwrap();

        // Must be rejected by verify_receipt_checker_trust, verify_spec_stdlib_receipt_attestation,
        // recover_stdlib_head, and verify_spec_stdlib_head!
        assert!(matches!(
            cas.verify_receipt_checker_trust(&fake_rcpt, Some(kid)),
            Err(CasError::CorruptReceipt { .. })
        ));
        assert!(matches!(
            cas.verify_spec_stdlib_receipt_attestation(&fake_rcpt),
            Err(CasError::CorruptReceipt { .. })
        ));
        fs::remove_file(cas.head_path(&HeadSlot::Stdlib)).unwrap();
        assert!(matches!(
            recover_stdlib_head(&cas, fake_rid, kid, None, "forged recover", false),
            Err(CasError::CorruptReceipt { .. })
        ));

        // Point heads/stdlib directly at the forged 6-kernel SpecStdlibAdmission receipt -> verify MUST reject!
        let _ = write_head(
            &cas,
            &HeadSlot::Stdlib,
            fake_rid,
            None,
            kid,
            TargetConeId::empty(),
            "forged head",
        )
        .unwrap();
        assert!(matches!(
            cas.verify_spec_stdlib_head(Some(kid)),
            Err(CasError::CorruptReceipt { .. })
        ));

        // Adversarial: craft a ProoflibAdmission receipt trying to claim checker_mode="spec_stdlib_manifest"
        // with 0 kernels -> MUST be rejected!
        let mut fake_pf_body = rcpt.body.clone();
        fake_pf_body.kind = ReceiptKind::ProoflibAdmission;
        fake_pf_body.stdlib_digest = Some(md);
        let fake_pf = AdmissionReceipt::new(fake_pf_body, ReceiptTelemetry::now(0));
        assert!(matches!(
            cas.verify_receipt_checker_trust(&fake_pf, Some(kid)),
            Err(CasError::CorruptReceipt { .. })
        ));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn blocking2_orphaned_legacy_stdlib_receipt_blocks_spec_install_prooflib_and_recovery_invariant()
     {
        let (dir, cas) = temp_cas("blocking2_orphaned_legacy");
        let kid = CoreKernelId::new(sha256(b"b2_kid"));
        let (_leg_rd, leg_rid, _leg_md) = seed_legacy_proof_store(&cas, kid);

        // Delete legacy `.cas/heads/stdlib` while `.cas/heads/prooflib` does NOT exist.
        fs::remove_file(cas.head_path(&HeadSlot::Stdlib)).unwrap();

        // 1. `install_verified_spec_stdlib` MUST fail closed with RecoveryRequired!
        let payload = [SpecStdlibPackagePayload {
            package_name: "acme.intruder",
            version: "1.0.0",
            source_bytes: b"vocab AcmeIntruder { def x() -> U64 = 1 }",
            deps: Vec::new(),
            author: "acme",
            origin: "acme/specs",
            claim_official_namespace: false,
        }];
        let err = install_verified_spec_stdlib(&cas, &payload, None, None, kid, false, None)
            .expect_err("installing curated spec stdlib over orphaned legacy receipt must fail");
        assert!(
            matches!(err, CasError::RecoveryRequired { ref orphan_receipts, .. } if orphan_receipts.contains(&leg_rid)),
            "expected RecoveryRequired containing legacy receipt, got: {err:?}"
        );

        // 2. `verify_prooflib_head` MUST fail closed with RecoveryRequired!
        assert!(matches!(
            cas.verify_prooflib_head(Some(kid), None),
            Err(CasError::RecoveryRequired { .. })
        ));

        // 3. Even if an attacker manually seeds a valid curated SpecStdlib head at `.cas/heads/stdlib`,
        //    `check_recovery_invariant()` MUST STILL fail closed with RecoveryRequired!
        let raw = b"vocab ManualCurated { def x() -> U64 = 7 }";
        let raw_d = put_obj(&cas, raw).unwrap();
        let sem_d = compute_spec_package_semantic_digest(raw, &[]).unwrap();
        let man = SpecStdlibManifest::new(vec![SpecStdlibPackageEntry {
            package_name: "acme.manual".into(),
            version: "1.0.0".into(),
            official_namespace: false,
            raw_source_digest: raw_d,
            semantic_digest: sem_d,
            deps: Vec::new(),
            provenance: SpecStdlibProvenance {
                author: "a".into(),
                origin: "o".into(),
                published_unix_secs: 1,
                official_auth: None,
            },
        }])
        .unwrap();
        let md = put_obj(&cas, &man.to_json().to_canonical_string().into_bytes()).unwrap();
        let r = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 3,
                kind: ReceiptKind::SpecStdlibAdmission,
                behavior_id: None,
                deploy_id: None,
                core_kernel_id: kid,
                target_cone_id: TargetConeId::empty(),
                target_modules: Vec::new(),
                checker_mode: SPEC_STDLIB_CHECKER_MODE.into(),
                sandboxed: false,
                spec_digest: Some(md),
                bin_digest: md,
                challenge_export_digest: None,
                proof_export_digest: None,
                solution_source_digest: Some(md),
                stdlib_digest: Some(md),
                cost_bound: CostBound::zero(),
                min_n: 1,
                representative_n: 1,
                representative_cost: CostVec::default(),
                code_bytes: raw.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: NicheKey {
                    control_style: ControlStyle::Branchless,
                    isa_profile: IsaProfile::Rv64I,
                    size_bucket: SizeBucket::Tiny,
                    reuse_bucket: ReuseBucket::Standalone,
                    composition_style: CompositionStyle::Standalone,
                },
                kernels_ok: 0,
                kernels_total: 0,
                kernel_names: Vec::new(),
                source_authority: None,
                checker_version: None,
                authored_provenance: None,
            },
            ReceiptTelemetry::now(0),
        );
        let rid = put_receipt(&cas, &r).unwrap();
        let _ = write_head(
            &cas,
            &HeadSlot::Stdlib,
            rid,
            None,
            kid,
            TargetConeId::empty(),
            "manual curated stdlib",
        )
        .unwrap();

        let inv_err = cas
            .check_recovery_invariant()
            .expect_err("check_recovery_invariant must catch orphaned legacy receipt even with curated heads/stdlib");
        assert!(
            matches!(inv_err, CasError::RecoveryRequired { ref orphan_receipts, .. } if orphan_receipts.contains(&leg_rid)),
            "expected RecoveryRequired containing legacy receipt, got: {inv_err:?}"
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn blocking5_prooflib_cross_verifies_one_way_legacy_lineage_and_rejects_forgeries() {
        let (dir, cas) = temp_cas("blocking5_legacy_lineage");
        let kid = CoreKernelId::new(sha256(b"b5_kid"));

        let src = b"namespace Forged\ntheorem f : True := trivial\nend Forged\n";
        let ol = b"FORGED_OL";
        let exp = b"{\"mod\":\"Forged\"}\n";
        let (sd, od, ed) = (
            put_obj(&cas, src).unwrap(),
            put_obj(&cas, ol).unwrap(),
            put_exp(&cas, exp, None).unwrap(),
        );
        let make_pf_receipt = |md: Digest| {
            AdmissionReceipt::new(
                ReceiptBody {
                    schema_version: 3,
                    kind: ReceiptKind::ProoflibAdmission,
                    behavior_id: None,
                    deploy_id: None,
                    core_kernel_id: kid,
                    target_cone_id: TargetConeId::empty(),
                    target_modules: Vec::new(),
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
                    code_bytes: src.len() as u64,
                    composition_style: CompositionStyle::Standalone,
                    niche: NicheKey {
                        control_style: ControlStyle::Branchless,
                        isa_profile: IsaProfile::Rv64I,
                        size_bucket: SizeBucket::Tiny,
                        reuse_bucket: ReuseBucket::StdlibBacked,
                        composition_style: CompositionStyle::Standalone,
                    },
                    kernels_ok: 6,
                    kernels_total: 6,
                    kernel_names: six_kernels(),
                    source_authority: None,
                    checker_version: None,
                    authored_provenance: None,
                },
                ReceiptTelemetry::now(0),
            )
        };
        let make_pf_manifest = |prov: ProoflibProvenance| ProoflibManifest {
            schema_version: PROOFLIB_MANIFEST_SCHEMA_VERSION,
            schema_kind: PROOFLIB_MANIFEST_SCHEMA_KIND.into(),
            modules: vec![ProoflibModuleEntry {
                module_name: "Forged".into(),
                source_digest: sd,
                olean_digest: od,
                export_digest: ed,
                const_names: vec!["Forged.f".into()],
                deps: Vec::new(),
                library_size: 10,
                core_kernel_id: kid,
                target_cone_id: TargetConeId::empty(),
                target_modules: Vec::new(),
            }],
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            provenance: prov,
        };

        // Case A: Forged `migrated_from_legacy_*` on a prooflib head with NO legacy boundary record in chain.
        let fake_dig = sha256(b"nonexistent_legacy");
        let man_forged_prov = make_pf_manifest(ProoflibProvenance {
            label: "forged_prov".into(),
            spec_behavior_ids: Vec::new(),
            mdl_before_total: 10,
            mdl_after_total: 5,
            mdl_saved_units: 5,
            migrated_from_legacy_receipt: Some(fake_dig),
            migrated_from_legacy_manifest: Some(fake_dig),
            migrated_from_legacy_record: Some(fake_dig),
        });
        let md_a = put_obj(
            &cas,
            &man_forged_prov.to_json().to_canonical_string().into_bytes(),
        )
        .unwrap();
        let rid_a = put_receipt(&cas, &make_pf_receipt(md_a)).unwrap();
        let _ = write_head(
            &cas,
            &HeadSlot::Prooflib,
            rid_a,
            None,
            kid,
            TargetConeId::empty(),
            "forged prov",
        )
        .unwrap();
        assert!(matches!(
            cas.verify_prooflib_head(Some(kid), None),
            Err(CasError::CorruptRecord { .. })
        ));

        // Case B: Forged legacy boundary record in chain (points to non-StdlibAdmission target) + matching provenance.
        let forged_leg_rec = InstallRecord {
            schema_version: 2,
            kind: InstallKind::Stdlib,
            slot: "stdlib".into(),
            target_digest: rid_a, // NOT a StdlibAdmission receipt!
            prev_record_digest: None,
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            reason: "forged legacy boundary".into(),
        };
        let forged_leg_rd = put_obj(
            &cas,
            &forged_leg_rec.to_json().to_canonical_string().into_bytes(),
        )
        .unwrap();
        let man_b = make_pf_manifest(ProoflibProvenance {
            label: "forged_boundary".into(),
            spec_behavior_ids: Vec::new(),
            mdl_before_total: 10,
            mdl_after_total: 5,
            mdl_saved_units: 5,
            migrated_from_legacy_receipt: Some(rid_a),
            migrated_from_legacy_manifest: Some(md_a),
            migrated_from_legacy_record: Some(forged_leg_rd),
        });
        let md_b = put_obj(&cas, &man_b.to_json().to_canonical_string().into_bytes()).unwrap();
        let rid_b = put_receipt(&cas, &make_pf_receipt(md_b)).unwrap();
        let _ = write_head(
            &cas,
            &HeadSlot::Prooflib,
            rid_b,
            Some(forged_leg_rd),
            kid,
            TargetConeId::empty(),
            "forged boundary head",
        )
        .unwrap();
        assert!(matches!(
            cas.verify_prooflib_head(Some(kid), None),
            Err(CasError::MixedHeadKind { .. })
        ));

        // Case C: Real migrated store, then a prooflib head chains onto the real legacy boundary
        //         but OMITS migrated_from_legacy_* in its ProoflibManifest -> MUST be rejected!
        let (dir_c, cas_c) = temp_cas("blocking5_omit_prov");
        let (leg_rd, _leg_rid, _leg_md) = seed_legacy_proof_store(&cas_c, kid);
        let _ = migrate_stdlib_heads(&cas_c, None).unwrap();
        let (sd_c, od_c, ed_c) = (
            put_obj(&cas_c, src).unwrap(),
            put_obj(&cas_c, ol).unwrap(),
            put_exp(&cas_c, exp, None).unwrap(),
        );
        let man_omit = ProoflibManifest {
            schema_version: PROOFLIB_MANIFEST_SCHEMA_VERSION,
            schema_kind: PROOFLIB_MANIFEST_SCHEMA_KIND.into(),
            modules: vec![ProoflibModuleEntry {
                module_name: "Forged".into(),
                source_digest: sd_c,
                olean_digest: od_c,
                export_digest: ed_c,
                const_names: vec!["Forged.f".into()],
                deps: Vec::new(),
                library_size: 10,
                core_kernel_id: kid,
                target_cone_id: TargetConeId::empty(),
                target_modules: Vec::new(),
            }],
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            provenance: ProoflibProvenance {
                label: "omitted_prov".into(),
                spec_behavior_ids: Vec::new(),
                mdl_before_total: 10,
                mdl_after_total: 5,
                mdl_saved_units: 5,
                migrated_from_legacy_receipt: None,
                migrated_from_legacy_manifest: None,
                migrated_from_legacy_record: None,
            },
        };
        let md_c = put_obj(
            &cas_c,
            &man_omit.to_json().to_canonical_string().into_bytes(),
        )
        .unwrap();
        let rcpt_c = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 3,
                kind: ReceiptKind::ProoflibAdmission,
                behavior_id: None,
                deploy_id: None,
                core_kernel_id: kid,
                target_cone_id: TargetConeId::empty(),
                target_modules: Vec::new(),
                checker_mode: "root".into(),
                sandboxed: true,
                spec_digest: None,
                bin_digest: sd_c,
                challenge_export_digest: None,
                proof_export_digest: Some(ed_c),
                solution_source_digest: Some(sd_c),
                stdlib_digest: Some(md_c),
                cost_bound: CostBound::zero(),
                min_n: 1,
                representative_n: 1,
                representative_cost: CostVec::default(),
                code_bytes: src.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: NicheKey {
                    control_style: ControlStyle::Branchless,
                    isa_profile: IsaProfile::Rv64I,
                    size_bucket: SizeBucket::Tiny,
                    reuse_bucket: ReuseBucket::StdlibBacked,
                    composition_style: CompositionStyle::Standalone,
                },
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: six_kernels(),
                source_authority: None,
                checker_version: None,
                authored_provenance: None,
            },
            ReceiptTelemetry::now(0),
        );
        let rid_c = put_receipt(&cas_c, &rcpt_c).unwrap();
        let _ = write_head(
            &cas_c,
            &HeadSlot::Prooflib,
            rid_c,
            Some(leg_rd),
            kid,
            TargetConeId::empty(),
            "missing provenance",
        )
        .unwrap();
        assert!(matches!(
            cas_c.verify_prooflib_head(Some(kid), None),
            Err(CasError::CorruptRecord { .. })
        ));

        let _ = fs::remove_dir_all(&dir);
        let _ = fs::remove_dir_all(&dir_c);
    }

    #[test]
    fn defense6_phase3_verifies_prooflib_objects_before_unlinking_legacy_head() {
        let (dir, cas) = temp_cas("defense6_phase3_order");
        let kid = CoreKernelId::new(sha256(b"d6_kid"));
        let (_leg_rd, _leg_rid, _leg_md) = seed_legacy_proof_store(&cas, kid);

        // Crash right after Phase 2 (`ProoflibInstalled`), while legacy `heads/stdlib` still exists.
        let _ = migrate_stdlib_heads_with_crash_point(
            &cas,
            None,
            Some(MigrationCrashPoint::AfterProoflibInstalled),
        )
        .unwrap_err();
        assert!(cas.head_path(&HeadSlot::Stdlib).is_file());
        assert!(cas.head_path(&HeadSlot::Prooflib).is_file());

        // Corrupt the migrated prooflib manifest object before Phase 3 runs.
        let j = cas.read_migration_journal().unwrap().unwrap();
        let man_path = cas.object_path(j.target_prooflib_manifest_digest);
        let orig_man = fs::read(&man_path).unwrap();
        fs::write(&man_path, b"CORRUPTED_MANIFEST").unwrap();

        // Resuming migration MUST fail BEFORE unlinking legacy `.cas/heads/stdlib`!
        let err = migrate_stdlib_heads(&cas, None)
            .expect_err("Phase 3 must fail when prooflib manifest is corrupt");
        assert!(matches!(err, CasError::CorruptObject { .. }));
        assert!(
            cas.head_path(&HeadSlot::Stdlib).is_file(),
            "legacy heads/stdlib MUST NOT be unlinked before Phase 3 verifies prooflib artifacts!"
        );

        // Restoring the manifest lets recovery finish cleanly.
        fs::write(&man_path, &orig_man).unwrap();
        let out = migrate_stdlib_heads(&cas, None).unwrap();
        assert_eq!(out.status, "recovered");
        assert!(!cas.head_path(&HeadSlot::Stdlib).exists());

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn defense7_official_package_eviction_requires_auth_and_read_policy_verification() {
        let (dir, cas) = temp_cas("defense7_eviction_and_policy");
        let kid = CoreKernelId::new(sha256(b"d7_kid"));

        let key = b"official-eviction-test-key";
        let policy = OfficialPublisherPolicy {
            schema_version: 1,
            publisher_id: "wrela-official".into(),
            authorized_key_sha256s: vec![sha256(key)],
        };
        let other_policy = OfficialPublisherPolicy {
            schema_version: 1,
            publisher_id: "other-publisher".into(),
            authorized_key_sha256s: vec![sha256(b"other-key")],
        };

        let std_pkg = [SpecStdlibPackagePayload {
            package_name: "std",
            version: "1.0.0",
            source_bytes: b"vocab Std { def id(x : U64) -> U64 = x }",
            deps: Vec::new(),
            author: "wrela",
            origin: "official",
            claim_official_namespace: true,
        }];
        let _ = install_verified_spec_stdlib(
            &cas,
            &std_pkg,
            Some(&policy),
            Some(key),
            kid,
            false,
            None,
        )
        .unwrap();

        // Read with matching policy succeeds; read with wrong policy fails with UnauthorizedNamespace!
        assert!(
            cas.verify_spec_stdlib_head_with_policy(Some(kid), Some(&policy))
                .unwrap()
                .is_some()
        );
        assert!(matches!(
            cas.verify_spec_stdlib_head_with_policy(Some(kid), Some(&other_policy)),
            Err(CasError::UnauthorizedNamespace { .. })
        ));

        // Non-`--append` replace with a user package MUST fail closed without official auth!
        let user_pkg = [SpecStdlibPackagePayload {
            package_name: "acme.evictor",
            version: "1.0.0",
            source_bytes: b"vocab AcmeEvictor { def z() -> U64 = 0 }",
            deps: Vec::new(),
            author: "eve",
            origin: "evil",
            claim_official_namespace: false,
        }];
        assert!(matches!(
            install_verified_spec_stdlib(&cas, &user_pkg, None, None, kid, false, None),
            Err(CasError::UnauthorizedNamespace { .. })
        ));
        // Wrong key also rejected!
        assert!(matches!(
            install_verified_spec_stdlib(
                &cas,
                &user_pkg,
                Some(&policy),
                Some(b"wrong-key"),
                kid,
                false,
                None
            ),
            Err(CasError::UnauthorizedNamespace { .. })
        ));
        // Authorized official key CAN perform the replacement.
        assert!(
            install_verified_spec_stdlib(
                &cas,
                &user_pkg,
                Some(&policy),
                Some(key),
                kid,
                false,
                None
            )
            .is_ok()
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn defense9_recover_prooflib_verifies_manifest_core_kernel_and_target_cone_ids() {
        let (dir, cas) = temp_cas("defense9_recover_prooflib");
        let kid = CoreKernelId::new(sha256(b"d9_kid"));
        let wrong_kid = CoreKernelId::new(sha256(b"d9_wrong_kid"));

        let src = b"namespace BadMan\ntheorem t : True := trivial\nend BadMan\n";
        let ol = b"OL_D9";
        let exp = b"{\"mod\":\"BadMan\"}\n";
        let (sd, od, ed) = (
            put_obj(&cas, src).unwrap(),
            put_obj(&cas, ol).unwrap(),
            put_exp(&cas, exp, None).unwrap(),
        );
        let bad_man = ProoflibManifest {
            schema_version: PROOFLIB_MANIFEST_SCHEMA_VERSION,
            schema_kind: PROOFLIB_MANIFEST_SCHEMA_KIND.into(),
            modules: vec![ProoflibModuleEntry {
                module_name: "BadMan".into(),
                source_digest: sd,
                olean_digest: od,
                export_digest: ed,
                const_names: vec!["BadMan.t".into()],
                deps: Vec::new(),
                library_size: 10,
                core_kernel_id: wrong_kid,
                target_cone_id: TargetConeId::empty(),
                target_modules: Vec::new(),
            }],
            core_kernel_id: wrong_kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            provenance: ProoflibProvenance {
                label: "bad".into(),
                spec_behavior_ids: Vec::new(),
                mdl_before_total: 10,
                mdl_after_total: 5,
                mdl_saved_units: 5,
                migrated_from_legacy_receipt: None,
                migrated_from_legacy_manifest: None,
                migrated_from_legacy_record: None,
            },
        };
        let md = put_obj(&cas, &bad_man.to_json().to_canonical_string().into_bytes()).unwrap();
        let r = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 3,
                kind: ReceiptKind::ProoflibAdmission,
                behavior_id: None,
                deploy_id: None,
                core_kernel_id: kid,
                target_cone_id: TargetConeId::empty(),
                target_modules: Vec::new(),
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
                code_bytes: src.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: NicheKey {
                    control_style: ControlStyle::Branchless,
                    isa_profile: IsaProfile::Rv64I,
                    size_bucket: SizeBucket::Tiny,
                    reuse_bucket: ReuseBucket::StdlibBacked,
                    composition_style: CompositionStyle::Standalone,
                },
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: six_kernels(),
                source_authority: None,
                checker_version: None,
                authored_provenance: None,
            },
            ReceiptTelemetry::now(0),
        );
        let rid = put_receipt(&cas, &r).unwrap();

        assert!(matches!(
            recover_prooflib_head(&cas, rid, kid, None, "recover bad manifest", false),
            Err(CasError::CoreKernelIdMismatch { .. })
        ));

        let _ = fs::remove_dir_all(&dir);
    }
}
