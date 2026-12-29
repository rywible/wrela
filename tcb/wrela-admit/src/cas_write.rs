//! Binary-private Tier 0A `.cas/` admission, monotone promotion, stdlib installation,
//! and operator head recovery writers. Never exported from `wrela_admit::cas` (`lib.rs`).

use std::collections::BTreeMap;
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};
use std::{fs, thread};

use wrela_admit::cas::{
    AdmissionReceipt, ArchiveInsertOutcome, CandidateIndex, CandidateScopeKey, CasError,
    CasLockGuard, CasStore, ChecksummedHead, CompositionStyle, ControlStyle, CostBound, CostVec,
    DominanceVerdict, EXEC_PLAN_KIND_SERIAL, HeadSlot, InstallRecord, IsaProfile,
    MIN_PARANOID_KERNELS, MapElitesArchive, MemoryMode, NicheKey, OfficialPublisherAuth,
    OfficialPublisherPolicy, PROOFLIB_MANIFEST_SCHEMA_KIND, PROOFLIB_MANIFEST_SCHEMA_VERSION,
    ProoflibManifest, ProoflibModuleEntry, ProoflibProvenance, ReceiptBody, ReceiptKind,
    ReceiptTelemetry, ReuseBucket, SPEC_STDLIB_CHECKER_MODE, SizeBucket, SpecStdlibDepPin,
    SpecStdlibManifest, SpecStdlibPackageEntry, SpecStdlibProvenance, TargetId, atomic_write,
    compare_5d_cost_bound_range, compare_cost_bound_range_with_rep, compute_official_auth_tag,
    compute_spec_package_semantic_digest, is_zstd_bytes, validate_spec_package_name,
    validate_spec_version, validate_stdlib_module_name, zstd_decompress,
};
use wrela_admit::elf::decode_program_bytes;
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

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AppAdmissionOutcome {
    pub receipt_id: Digest,
    pub archive_outcome: ArchiveInsertOutcome,
    pub index_record_digest: Digest,
    pub promoted_head_record: Option<Digest>,
    pub was_genesis: bool,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RollbackOutcome {
    pub behavior_id: BehaviorId,
    pub target_id: TargetId,
    pub active_receipt_id: Digest,
    pub previous_receipt_id: Digest,
    pub install_record_digest: Digest,
    pub lineage_len: usize,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RefutationAdmissionOutcome {
    pub receipt_id: Digest,
    pub record_digest: Digest,
}
fn ensure_layout(cas: &CasStore) -> Result<(), CasError> {
    for d in [
        cas.objects_dir(),
        cas.receipts_dir(),
        cas.heads_dir().join("candidates"),
        cas.heads_dir().join("archive"),
        cas.heads_dir().join("refutation"),
        cas.heads_dir().join("checker"),
        cas.heads_dir().join("adapter"),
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
        .validate_for_admission()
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
        schema_version: 1,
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
fn check_scoped_promo(
    cas: &CasStore,
    old_id: Digest,
    cand: &AdmissionReceipt,
    root: Option<&Path>,
    strict_5d: bool,
) -> Result<bool, CasError> {
    let old = cas.get_verified_receipt(old_id)?;
    let stale = old.body.core_kernel_id != cand.body.core_kernel_id
        || (!old.body.target_cone_id.is_empty()
            && root.is_some_and(|r| {
                target_cone_identity_digest(r, &old.body.target_modules)
                    .map(|l| l != old.body.target_cone_id)
                    .unwrap_or(true)
            }));
    if stale {
        return Ok(true);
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
            cand.body.artifact_len as usize,
            &old.body.cost_bound,
            old.body.artifact_len as usize,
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
            reason: format!("candidate does not strictly dominate active scoped winner {old_id}"),
        });
    }
    Ok(false)
}

fn write_candidate_index_head(
    cas: &CasStore,
    bid: BehaviorId,
    index: &CandidateIndex,
    prev: Option<Digest>,
    kid: CoreKernelId,
    cone: TargetConeId,
    reason: impl Into<String>,
) -> Result<Digest, CasError> {
    let blob = put_obj(cas, &index.to_json().to_canonical_string().into_bytes())?;
    write_head(
        cas,
        &HeadSlot::Candidates(bid),
        blob,
        prev,
        kid,
        cone,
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
        .validate_for_admission()
        .map_err(CasError::InvalidInput)?;
    let bid = r
        .body
        .behavior_id
        .ok_or_else(|| CasError::InvalidInput("AppAdmission missing behavior_id".into()))?;
    if r.body.kind != ReceiptKind::AppAdmission {
        return Err(CasError::InvalidInput("expected AppAdmission".into()));
    }
    cas.verify_receipt_checker_trust(r, None)?;
    cas.check_app_head_not_orphaned_with_lock(&l, bid)?;

    let existing = cas.read_candidate_index_with_lock(&l, bid)?;
    let (prev_idx_rec, mut index) = match existing {
        Some((rd, _, idx)) => (Some(rd), idx),
        None => (None, CandidateIndex::new(bid)),
    };
    let entry = r
        .body
        .to_candidate_index_entry(r.receipt_id)
        .map_err(CasError::InvalidInput)?;
    let scope_key = entry.scope_key();
    let existing_scope_active = index
        .active_for_scope(&scope_key)
        .map(|s| s.active_receipt_id);

    // Pre-check scoped promotion BEFORE writing any blobs (fail-closed!).
    let promo_upgrade = if let Some(old_id) = existing_scope_active
        && promote
        && old_id != r.receipt_id
    {
        Some((old_id, check_scoped_promo(cas, old_id, r, root, strict_5d)?))
    } else {
        None
    };

    put_blobs(cas, &r.body.export_object_digests(), blobs)?;
    cas.verify_receipt_objects(&r.body)?;
    let artifact_bytes = cas.get_verified_object(r.body.artifact_sha256)?;
    if artifact_bytes.len() as u64 != r.body.artifact_len {
        return Err(CasError::InvalidInput(format!(
            "artifact byte length ({}) != receipt artifact_len ({})",
            artifact_bytes.len(),
            r.body.artifact_len
        )));
    }
    let td =
        r.body.target_descriptor.as_ref().ok_or_else(|| {
            CasError::InvalidInput("AppAdmission missing target_descriptor".into())
        })?;
    let _ = td
        .validate_raw_artifact(&artifact_bytes)
        .map_err(CasError::InvalidInput)?;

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

    index.insert_candidate(entry.clone());
    let (was_genesis, activated, reason) = match existing_scope_active {
        None => {
            index.set_active(&entry);
            (
                true,
                true,
                format!(
                    "genesis scoped admission {rid} (target={}/{}, mode={})",
                    entry.isa_profile, entry.mem_profile, entry.memory_mode
                ),
            )
        }
        Some(old_id) if promote && old_id != rid => {
            let up = promo_upgrade.is_some_and(|(_, u)| u);
            index.set_active(&entry);
            (
                false,
                true,
                if up {
                    format!("scoped epoch upgrade {rid} replacing stale {old_id}")
                } else {
                    format!("scoped monotone promotion {rid} over {old_id} (strict_5d={strict_5d})")
                },
            )
        }
        Some(_) => (
            false,
            false,
            format!(
                "indexed verified candidate {rid} (target={}/{}, mode={})",
                entry.isa_profile, entry.mem_profile, entry.memory_mode
            ),
        ),
    };
    let index_record_digest = write_candidate_index_head(
        cas,
        bid,
        &index,
        prev_idx_rec,
        r.body.core_kernel_id,
        r.body.target_cone_id,
        reason,
    )?;
    Ok(AppAdmissionOutcome {
        receipt_id: rid,
        archive_outcome: aout,
        index_record_digest,
        promoted_head_record: activated.then_some(index_record_digest),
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
    r.body
        .validate_for_admission()
        .map_err(CasError::InvalidInput)?;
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

    let (prev_rd, _, mut index) =
        cas.read_candidate_index_with_lock(&l, bid)?
            .ok_or_else(|| CasError::NotFound {
                what: format!("candidate index for behavior {bid}"),
            })?;
    let entry = r
        .body
        .to_candidate_index_entry(rid)
        .map_err(CasError::InvalidInput)?;
    let scope_key = entry.scope_key();
    let reason = match index
        .active_for_scope(&scope_key)
        .map(|s| s.active_receipt_id)
    {
        Some(old_id) if old_id == rid => {
            return Err(CasError::PromotionRejected {
                verdict: DominanceVerdict::Equal,
                reason: format!(
                    "receipt {rid} is already the active winner in its compatibility scope"
                ),
            });
        }
        Some(old_id) => {
            let up = check_scoped_promo(cas, old_id, &r, root, strict_5d)?;
            if up {
                format!("scoped epoch upgrade {rid} replacing stale {old_id}")
            } else {
                format!("scoped monotone promotion {rid} over {old_id} (strict_5d={strict_5d})")
            }
        }
        None => format!("scoped activation of verified candidate {rid}"),
    };
    index.insert_candidate(entry.clone());
    index.set_active(&entry);
    write_candidate_index_head(
        cas,
        bid,
        &index,
        Some(prev_rd),
        r.body.core_kernel_id,
        r.body.target_cone_id,
        reason,
    )
}

/// Scoped rollback preserving full hash-chained install history.
///
/// - If `target_receipt_id` is `Some(rid)`: verifies `rid` in the index and activates it for its
///   own `(TargetId, plan_kind, MemoryMode)` scope.
/// - Otherwise (`target_id` is `Some(tid)`): reverts `(tid, "serial", Private)` to the most recent
///   distinct prior receipt in that scope's activation history.
#[allow(clippy::too_many_arguments)]
pub fn rollback_verified_app(
    cas: &CasStore,
    bid: BehaviorId,
    target_id: Option<TargetId>,
    target_receipt_id: Option<Digest>,
    kid: CoreKernelId,
    root: Option<&Path>,
    reason: impl Into<String>,
) -> Result<RollbackOutcome, CasError> {
    if target_id.is_none() && target_receipt_id.is_none() {
        return Err(CasError::InvalidInput(
            "rollback requires either --target / --target-id or --receipt".into(),
        ));
    }
    let l = cas.lock_exclusive()?;
    cas.check_app_head_not_orphaned_with_lock(&l, bid)?;
    let (prev_rd, prev_len, mut index) =
        cas.read_candidate_index_with_lock(&l, bid)?
            .ok_or_else(|| CasError::NotFound {
                what: format!("candidate index for behavior {bid}"),
            })?;

    let (chosen_rid, prev_active_rid) = if let Some(rid) = target_receipt_id {
        let Some(entry) = index.candidates.get(&rid) else {
            return Err(CasError::NotFound {
                what: format!("receipt {rid} in candidate index for behavior {bid}"),
            });
        };
        if let Some(tid) = target_id
            && entry.target_id != tid
        {
            return Err(CasError::InvalidInput(format!(
                "rollback receipt {rid} target_id ({}) != requested --target ({tid})",
                entry.target_id
            )));
        }
        let scope_key = entry.scope_key();
        let cur_active = index
            .active_for_scope(&scope_key)
            .map(|s| s.active_receipt_id)
            .unwrap_or(rid);
        (rid, cur_active)
    } else {
        let tid = target_id.unwrap();
        let scope_key = CandidateScopeKey {
            target_id: tid,
            plan_kind: EXEC_PLAN_KIND_SERIAL.into(),
            memory_mode: MemoryMode::Private,
        };
        let scope = index
            .active_for_scope(&scope_key)
            .ok_or_else(|| CasError::NotFound {
                what: format!("active compatibility scope for behavior {bid} target {tid}"),
            })?;
        let cur_active = scope.active_receipt_id;
        let prev = scope
            .history
            .iter()
            .rev()
            .skip(1)
            .copied()
            .find(|&h| h != cur_active)
            .ok_or_else(|| {
                CasError::InvalidInput(format!(
                    "no prior receipt in rollback history for behavior {bid} target {tid}"
                ))
            })?;
        (prev, cur_active)
    };

    let r = cas.get_verified_receipt(chosen_rid)?;
    r.body
        .validate_for_admission()
        .map_err(CasError::InvalidInput)?;
    if r.body.kind != ReceiptKind::AppAdmission || r.body.behavior_id != Some(bid) {
        return Err(CasError::InvalidInput("rollback receipt mismatch".into()));
    }
    if r.body.core_kernel_id != kid {
        return Err(CasError::CoreKernelIdMismatch {
            expected: kid,
            actual: r.body.core_kernel_id,
            context: "rollback".into(),
        });
    }
    cas.verify_receipt_target_cone(&r, root, "rollback")?;
    cas.verify_receipt_checker_trust(&r, Some(kid))?;
    cas.verify_receipt_objects(&r.body)?;
    cas.verify_receipt_canonical_copy(&r)?;

    let entry = r
        .body
        .to_candidate_index_entry(chosen_rid)
        .map_err(CasError::InvalidInput)?;
    let chosen_tid = entry.target_id;
    if let Some(tid) = target_id
        && chosen_tid != tid
    {
        return Err(CasError::InvalidInput(format!(
            "verified rollback receipt {chosen_rid} target_id ({chosen_tid}) != requested --target ({tid})"
        )));
    }
    index.insert_candidate(entry.clone());
    index.set_active(&entry);

    let full_reason = format!(
        "rollback target={chosen_tid} from {prev_active_rid} to {chosen_rid}: {}",
        reason.into()
    );
    let install_record_digest = write_candidate_index_head(
        cas,
        bid,
        &index,
        Some(prev_rd),
        r.body.core_kernel_id,
        r.body.target_cone_id,
        full_reason,
    )?;
    Ok(RollbackOutcome {
        behavior_id: bid,
        target_id: chosen_tid,
        active_receipt_id: chosen_rid,
        previous_receipt_id: prev_active_rid,
        install_record_digest,
        lineage_len: prev_len + 1,
    })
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
        let _ = decode_program_bytes(&cas.get_verified_object(r.body.artifact_sha256)?)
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
pub fn admit_verified_adapter(
    cas: &CasStore,
    r: &AdmissionReceipt,
    blobs: &[&[u8]],
    reason: impl Into<String>,
) -> Result<Digest, CasError> {
    let l = cas.lock_exclusive()?;
    ensure_layout(cas)?;
    if r.body.kind != ReceiptKind::AdapterAdmission
        || r.body.checker_mode != "root"
        || r.body.target_cone_id.is_empty()
        || !r
            .body
            .target_modules
            .iter()
            .any(|m| m == "WrelaTargets.Isa.WasmTarget")
        || r.body.challenge_export_digest.is_none()
        || r.body.proof_export_digest.is_none()
    {
        return Err(CasError::InvalidInput(
            "invalid AdapterAdmission receipt".into(),
        ));
    }
    r.body
        .validate_for_admission()
        .map_err(CasError::InvalidInput)?;
    cas.verify_receipt_checker_trust(r, None)?;
    let slot = HeadSlot::Adapter(r.body.artifact_sha256);
    cas.check_slot_not_orphaned_with_lock(
        Some(&l),
        &slot,
        ReceiptKind::AdapterAdmission,
        |x| x.body.artifact_sha256 == r.body.artifact_sha256,
        None,
    )?;
    let prev = match cas.read_head(&slot)? {
        Some(h) => {
            let _ = cas.verify_install_chain(&slot, h.record_digest)?;
            Some(h.record_digest)
        }
        None => None,
    };
    put_blobs(cas, &r.body.export_object_digests(), blobs)?;
    cas.verify_receipt_objects(&r.body)?;
    let artifact_bytes = cas.get_verified_object(r.body.artifact_sha256)?;
    if artifact_bytes.len() as u64 != r.body.artifact_len {
        return Err(CasError::InvalidInput(format!(
            "adapter byte length ({}) != receipt artifact_len ({})",
            artifact_bytes.len(),
            r.body.artifact_len
        )));
    }
    let td = r.body.target_descriptor.as_ref().ok_or_else(|| {
        CasError::InvalidInput("AdapterAdmission missing target_descriptor".into())
    })?;
    td.validate_adapter_artifact(&artifact_bytes)
        .map_err(CasError::InvalidInput)?;
    let rid = put_receipt(cas, r)?;
    write_head(
        cas,
        &slot,
        rid,
        prev,
        r.body.core_kernel_id,
        r.body.target_cone_id,
        reason,
    )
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
        &HeadSlot::Checker(r.body.artifact_sha256),
        r,
        blobs,
        true,
        |x| x.body.artifact_sha256 == r.body.artifact_sha256,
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
fn now_unix_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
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
    let prev = if append {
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
        },
    };
    man.validate_dag().map_err(CasError::InvalidInput)?;
    let _ = put_obj(cas, module.source_bytes)?;
    let _ = put_obj(cas, module.olean_bytes)?;
    let _ = put_exp(cas, module.export_bytes, Some(ed))?;
    let md = put_obj(cas, &man.to_json().to_canonical_string().into_bytes())?;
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
        artifact_len: module.source_bytes.len() as u64,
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
    let slot = HeadSlot::Stdlib;
    cas.check_slot_not_orphaned_with_lock(
        Some(&l),
        &slot,
        ReceiptKind::SpecStdlibAdmission,
        |_| true,
        None,
    )?;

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
        schema_version: 1,
        kind: ReceiptKind::SpecStdlibAdmission,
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
        artifact_format: "spec_stdlib".into(),
        artifact_sha256: manifest_digest,
        artifact_len: total_bytes,
        core_kernel_id: kid,
        target_cone_id: TargetConeId::empty(),
        target_modules: Vec::new(),
        checker_mode: SPEC_STDLIB_CHECKER_MODE.into(),
        sandboxed: false,
        spec_digest: Some(manifest_digest),
        challenge_export_digest: None,
        proof_export_digest: None,
        solution_source_digest: Some(manifest_digest),
        stdlib_digest: Some(manifest_digest),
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
    r.body
        .validate_for_admission()
        .map_err(CasError::InvalidInput)?;
    cas.verify_receipt_checker_trust(&r, Some(kid))?;
    cas.verify_receipt_objects(&r.body)?;
    let _ = put_receipt(cas, &r)?;
    cas.verify_receipt_canonical_copy(&r)?;
    let cand_slot = HeadSlot::Candidates(bid);
    let arch_ok = matches!(cas.read_archive_with_lock(&l, bid), Ok(Some(_)));
    let entry = r
        .body
        .to_candidate_index_entry(rid)
        .map_err(CasError::InvalidInput)?;
    let scope_key = entry.scope_key();
    let (skip_cand, prev, existing_idx) = match cas.read_candidate_index_with_lock(&l, bid) {
        Ok(Some((rd, _, idx))) => {
            if arch_ok && !force {
                return Err(CasError::InvalidInput(
                    "candidate index head healthy; pass --force-rollback".into(),
                ));
            }
            if !arch_ok && !force {
                let cur_active = idx
                    .active_for_scope(&scope_key)
                    .map(|s| s.active_receipt_id);
                if cur_active != Some(rid) {
                    return Err(CasError::InvalidInput(
                        "refusing rollback while recovering archive without --force-rollback"
                            .into(),
                    ));
                }
                (true, Some(rd), Some(idx))
            } else {
                (false, Some(rd), Some(idx))
            }
        }
        _ => (false, None, None),
    };
    let rs = reason.into();
    let mut idx = existing_idx.unwrap_or_else(|| CandidateIndex::new(bid));
    // Re-index all verified receipts for this behavior so recovery never drops sibling targets.
    if let Ok(all) = cas.list_verified_receipts_with_lock(&l) {
        for cand_r in all {
            if cand_r.body.kind == ReceiptKind::AppAdmission
                && cand_r.body.behavior_id == Some(bid)
                && cand_r.body.validate_for_admission().is_ok()
                && let Ok(e) = cand_r.body.to_candidate_index_entry(cand_r.receipt_id)
            {
                let sk = e.scope_key();
                idx.insert_candidate(e.clone());
                if idx.active_for_scope(&sk).is_none() && cand_r.receipt_id != rid {
                    idx.set_active(&e);
                }
            }
        }
    }
    idx.insert_candidate(entry.clone());
    idx.set_active(&entry);

    let app_rd = if skip_cand {
        prev.unwrap()
    } else {
        write_candidate_index_head(cas, bid, &idx, prev, kid, r.body.target_cone_id, rs.clone())?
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
        if skip_cand {
            rs
        } else {
            "recover archive head".into()
        },
    )?;
    let _ = cand_slot;
    Ok(if skip_cand { ard } else { app_rd })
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
pub fn recover_prooflib_head(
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
    let prev = check_healthy_recover(cas, &HeadSlot::Prooflib, force)?;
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
    let _l = cas.lock_exclusive()?;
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
pub fn recover_adapter_head(
    cas: &CasStore,
    adapter_digest: Digest,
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
        ReceiptKind::AdapterAdmission,
        None,
        kid,
        root,
        "recover_adapter_head",
    )?;
    if r.body.artifact_sha256 != adapter_digest {
        return Err(CasError::InvalidInput(format!(
            "adapter receipt artifact_sha256 ({}) != requested digest ({adapter_digest})",
            r.body.artifact_sha256
        )));
    }
    r.body
        .validate_for_admission()
        .map_err(CasError::InvalidInput)?;
    cas.verify_receipt_checker_trust(&r, Some(kid))?;
    cas.verify_receipt_objects(&r.body)?;
    let _ = put_receipt(cas, &r)?;
    cas.verify_receipt_canonical_copy(&r)?;
    let slot = HeadSlot::Adapter(adapter_digest);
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
mod split_library_write_tests {
    use super::*;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};
    use wrela_admit::elf::encode_program_bytes;

    static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

    fn temp_cas(tag: &str) -> (PathBuf, CasStore) {
        let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "wrela_cas_write_{tag}_{}_{}",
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

    #[test]
    fn prooflib_update_does_not_invalidate_prior_app_receipt_and_official_namespace_enforced() {
        let (dir, cas) = temp_cas("prooflib_update_and_ns");
        let kid = CoreKernelId::new(sha256(b"split_kid"));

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

        let bid = BehaviorId::new(sha256(b"app_behavior"));
        let bin = encode_program_bytes(&[0x0000_0513, 0x0000_8067]);
        let spec_bytes = b"spec ok {}";
        let ch_exp = b"{\"ch\":1}\n";
        let pf_exp = b"{\"pf\":1}\n";
        let app_rcpt = AdmissionReceipt::new(
            ReceiptBody::executable_rv64(
                ReceiptKind::AppAdmission,
                Some(bid),
                None,
                wrela_admit::cas::TargetDescriptor::rv64im_default(),
                sha256(&bin),
                bin.len() as u64,
                0,
                kid,
                TargetConeId::empty(),
                Vec::new(),
                "root".into(),
                true,
                Some(sha256(spec_bytes)),
                Some(sha256(ch_exp)),
                Some(sha256(pf_exp)),
                None,
                vec![pf1_rid],
                CostBound::from_linear(0, 2, 0, 0, 0, 0, 0, 0),
                1,
                1,
                CompositionStyle::Standalone,
                NicheKey {
                    control_style: ControlStyle::Branchless,
                    isa_profile: IsaProfile::Rv64I,
                    size_bucket: SizeBucket::Tiny,
                    reuse_bucket: ReuseBucket::StdlibBacked,
                    composition_style: CompositionStyle::Standalone,
                },
                6,
                6,
                six_kernels(),
                None,
                None,
                None,
            ),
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

        let resolved = cas
            .resolve_verified_app_binary(bid, Some(app_rcpt.receipt_id), kid, None)
            .expect("prooflib update must NEVER invalidate prior app receipt");
        assert_eq!(resolved.receipt.receipt_id, app_rcpt.receipt_id);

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

        let (_, _, _, man_both) =
            install_verified_spec_stdlib(&cas, &user_payload2, None, None, kid, true, Some(u_rd))
                .unwrap();
        assert_eq!(man_both.packages.len(), 2);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn spec_stdlib_receipt_uses_honest_non_lean_attestation_and_rejects_faked_lean_quorum() {
        let (dir, cas) = temp_cas("honest_attestation");
        let kid = CoreKernelId::new(sha256(b"honest_kid"));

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

        let mut fake_body = rcpt.body.clone();
        fake_body.checker_mode = "root".into();
        fake_body.sandboxed = true;
        fake_body.kernels_ok = 6;
        fake_body.kernels_total = 6;
        fake_body.kernel_names = six_kernels();
        let fake_rcpt = AdmissionReceipt::new(fake_body, ReceiptTelemetry::now(0));
        let fake_rid = put_receipt(&cas, &fake_rcpt).unwrap();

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
    fn official_package_eviction_requires_auth_and_read_policy_verification() {
        let (dir, cas) = temp_cas("eviction_and_policy");
        let kid = CoreKernelId::new(sha256(b"evict_kid"));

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

        assert!(
            cas.verify_spec_stdlib_head_with_policy(Some(kid), Some(&policy))
                .unwrap()
                .is_some()
        );
        assert!(matches!(
            cas.verify_spec_stdlib_head_with_policy(Some(kid), Some(&other_policy)),
            Err(CasError::UnauthorizedNamespace { .. })
        ));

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
    fn recover_prooflib_verifies_manifest_core_kernel_and_target_cone_ids() {
        let (dir, cas) = temp_cas("recover_prooflib");
        let kid = CoreKernelId::new(sha256(b"rec_kid"));
        let wrong_kid = CoreKernelId::new(sha256(b"rec_wrong_kid"));

        let src = b"namespace BadMan\ntheorem t : True := trivial\nend BadMan\n";
        let ol = b"OL_REC";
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
            },
        };
        let md = put_obj(&cas, &bad_man.to_json().to_canonical_string().into_bytes()).unwrap();
        let r = AdmissionReceipt::new(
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
                target_arch: String::new(),
                isa_profile: String::new(),
                mem_profile: String::new(),
                artifact_format: "lean_prooflib".into(),
                artifact_sha256: sd,
                artifact_len: src.len() as u64,
                core_kernel_id: kid,
                target_cone_id: TargetConeId::empty(),
                target_modules: Vec::new(),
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
