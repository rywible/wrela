//! Binary-private Tier 0A `.cas/` admission, monotone promotion, stdlib installation,
//! and operator head recovery writers. Never exported from `wrela_admit::cas` (`lib.rs`).

use std::path::Path;
use std::{fs, thread};

use wrela_admit::cas::{
    AdmissionReceipt, ArchiveInsertOutcome, CasError, CasLockGuard, CasStore, ChecksummedHead,
    CompositionStyle, ControlStyle, CostBound, CostVec, DominanceVerdict, HeadSlot, InstallRecord,
    IsaProfile, LiftReceipt, MIN_PARANOID_KERNELS, MapElitesArchive, NicheKey, ReceiptBody,
    ReceiptKind, ReceiptTelemetry, ReuseBucket, SizeBucket, StdlibManifest, StdlibModuleEntry,
    atomic_write, compare_5d_cost_bound_range, compare_cost_bound_range_with_rep, is_zstd_bytes,
    validate_stdlib_module_name, zstd_decompress,
};
use wrela_admit::elf::{decode_program_bytes, decode_program_bytes_with_zkr};
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId, target_cone_identity_digest};
use wrela_admit::sha256::{BehaviorId, Digest, sha256};

pub struct StdlibModulePayload<'a> {
    pub module_name: &'a str,
    pub source_bytes: &'a [u8],
    pub olean_bytes: &'a [u8],
    pub export_bytes: &'a [u8],
    pub const_names: Vec<String>,
    pub deps: Vec<String>,
    pub library_size: u64,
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

pub fn verify_parent_stdlib_locked(
    cas: &CasStore,
    l: &CasLockGuard,
    kid: CoreKernelId,
    root: Option<&Path>,
) -> Result<Option<(Digest, AdmissionReceipt, StdlibManifest)>, CasError> {
    let slot = HeadSlot::Stdlib;
    cas.check_slot_not_orphaned_with_lock(
        Some(l),
        &slot,
        ReceiptKind::StdlibAdmission,
        |_| true,
        None,
    )?;
    let Some(head) = cas.read_head(&slot)? else {
        return Ok(None);
    };
    let hr = &cas.verify_install_chain(&slot, head.record_digest)?[0].1;
    if hr.core_kernel_id != kid {
        return Err(CasError::CoreKernelIdMismatch {
            expected: kid,
            actual: hr.core_kernel_id,
            context: "stdlib --append".into(),
        });
    }
    let pr = cas.get_verified_receipt(hr.target_digest)?;
    cas.verify_receipt_canonical_copy(&pr)?;
    if pr.body.kind != ReceiptKind::StdlibAdmission || pr.body.checker_mode != "root" {
        return Err(CasError::CorruptReceipt {
            path: cas.receipt_path(pr.receipt_id),
            reason: "parent stdlib receipt invalid".into(),
        });
    }
    if pr.body.core_kernel_id != hr.core_kernel_id {
        return Err(CasError::CoreKernelIdMismatch {
            expected: hr.core_kernel_id,
            actual: pr.body.core_kernel_id,
            context: "stdlib --append".into(),
        });
    }
    if pr.body.target_cone_id != hr.target_cone_id {
        return Err(CasError::TargetConeIdMismatch {
            expected: hr.target_cone_id,
            actual: pr.body.target_cone_id,
            target_modules: pr.body.target_modules.clone(),
            context: "stdlib --append".into(),
        });
    }
    cas.verify_receipt_target_cone(&pr, root, "stdlib --append")?;
    cas.verify_receipt_checker_trust(&pr, Some(kid))?;
    let md = pr
        .body
        .stdlib_digest
        .ok_or_else(|| CasError::CorruptReceipt {
            path: cas.receipt_path(pr.receipt_id),
            reason: "missing stdlib_digest".into(),
        })?;
    let man = StdlibManifest::from_json(&cas.get_verified_json_object(md)?)
        .map_err(|reason| CasError::CorruptRecord { digest: md, reason })?;
    for pm in &man.modules {
        let _ = cas.get_verified_object(pm.source_digest)?;
        let _ = cas.get_verified_object(pm.olean_digest)?;
        cas.verify_export_object_integrity(pm.export_digest)?;
    }
    Ok(Some((head.record_digest, pr, man)))
}

#[allow(clippy::too_many_arguments)]
pub fn install_verified_stdlib(
    cas: &CasStore,
    module: StdlibModulePayload<'_>,
    mut bids: Vec<BehaviorId>,
    lib_label: &str,
    mdl_before: u64,
    mdl_after: u64,
    mdl_saved: u64,
    kernel_names: Vec<String>,
    kid: CoreKernelId,
    cone_id: TargetConeId,
    target_modules: Vec<String>,
    root: Option<&Path>,
    append: bool,
    exp_parent: Option<Digest>,
) -> Result<(Digest, Digest, StdlibManifest), CasError> {
    validate_stdlib_module_name(module.module_name).map_err(CasError::InvalidInput)?;
    if kernel_names.len() < MIN_PARANOID_KERNELS {
        return Err(CasError::InvalidInput(
            "insufficient kernels for stdlib".into(),
        ));
    }
    let l = cas.lock_exclusive()?;
    ensure_layout(cas)?;
    let slot = HeadSlot::Stdlib;
    cas.check_slot_not_orphaned_with_lock(
        Some(&l),
        &slot,
        ReceiptKind::StdlibAdmission,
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
    let entry = StdlibModuleEntry {
        module_name: module.module_name.into(),
        source_digest: sd,
        olean_digest: od,
        export_digest: ed,
        const_names: consts,
        deps,
        library_size: module.library_size,
    };
    let mut modules = Vec::new();
    let prev = if append {
        let parent = verify_parent_stdlib_locked(cas, &l, kid, root)?;
        let actual = parent.as_ref().map(|(rd, _, _)| *rd);
        if actual != exp_parent {
            return Err(CasError::InvalidInput(
                "concurrent modification on heads/stdlib during --append".into(),
            ));
        }
        if let Some((_, _, ex)) = parent {
            if ex
                .modules
                .iter()
                .any(|m| m.module_name == entry.module_name)
            {
                return Err(CasError::InvalidInput(format!(
                    "duplicate stdlib module '{}'",
                    entry.module_name
                )));
            }
            modules.extend(ex.modules);
            bids.extend(ex.spec_behavior_ids);
        }
        actual
    } else {
        match cas.read_head(&slot)? {
            Some(h) => {
                let _ = cas.verify_install_chain(&slot, h.record_digest)?;
                Some(h.record_digest)
            }
            None => None,
        }
    };
    modules.push(entry);
    bids.sort();
    bids.dedup();
    let man = StdlibManifest {
        schema_version: 2,
        modules,
        spec_behavior_ids: bids,
        mdl_before_total: mdl_before,
        mdl_after_total: mdl_after,
        mdl_saved_units: mdl_saved,
    };
    man.validate_dag().map_err(CasError::InvalidInput)?;
    let _ = put_obj(cas, module.source_bytes)?;
    let _ = put_obj(cas, module.olean_bytes)?;
    let _ = put_exp(cas, module.export_bytes, Some(ed))?;
    let md = put_obj(cas, &man.to_json().to_canonical_string().into_bytes())?;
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
            "MDL distill '{lib_label}' (append={append}, modules={}) saved {mdl_saved} units (receipt {rid})",
            man.modules.len()
        ),
    )?;
    Ok((rd, rid, man))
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
pub fn recover_stdlib_head(
    cas: &CasStore,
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
        ReceiptKind::StdlibAdmission,
        None,
        kid,
        root,
        "recover_stdlib",
    )?;
    cas.verify_receipt_checker_trust(&r, Some(kid))?;
    let md = r
        .body
        .stdlib_digest
        .ok_or_else(|| CasError::CorruptReceipt {
            path: cas.receipt_path(rid),
            reason: "missing stdlib_digest".into(),
        })?;
    let m = StdlibManifest::from_json(&cas.get_verified_json_object(md)?)
        .map_err(|reason| CasError::CorruptRecord { digest: md, reason })?;
    for e in &m.modules {
        let _ = cas.get_verified_object(e.source_digest)?;
        let _ = cas.get_verified_object(e.olean_digest)?;
        cas.verify_export_object_integrity(e.export_digest)?;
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
