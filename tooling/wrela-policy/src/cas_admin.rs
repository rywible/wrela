//! Non-TCB CAS read-only inspection, archive/compiler/stdlib/refutation queries, and
//! canonical blob-traced garbage collection (`CasAdminExt`).

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::path::Path;

use wrela_admit::cas::{
    AdmissionReceipt, CasError, CasStore, CostBound, HeadSlot, InstallRecord, LiftReceipt,
    MapElitesArchive, ReceiptBody, ReceiptKind, StdlibManifest, StdlibModuleEntry, sync_dir,
};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId, target_cone_identity_digest};
use wrela_admit::sha256::{BehaviorId, Digest};

/// One resolved, SHA-256 verified stdlib module from `.cas/objects/`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedStdlibModule {
    pub entry: StdlibModuleEntry,
    pub source_bytes: Vec<u8>,
    pub olean_bytes: Vec<u8>,
    pub export_bytes: Vec<u8>,
}

/// Resolved verified stdlib DAG record with its head `(core_kernel_id, target_cone_id)` and receipt.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedStdlibRecord {
    pub record_digest: Digest,
    pub receipt_id: Digest,
    pub core_kernel_id: CoreKernelId,
    pub target_cone_id: TargetConeId,
    pub target_modules: Vec<String>,
    pub manifest: StdlibManifest,
    pub modules: Vec<VerifiedStdlibModule>,
}

/// Optional Stage-2 formally proved compiler manifest stored in `.cas/objects/<digest>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedCompilerManifest {
    pub schema_version: u64,
    pub name: String,
    pub bin_digest: Digest,
    pub proof_export_digest: Option<Digest>,
    pub cost_bound: CostBound,
}

impl VerifiedCompilerManifest {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("record_type", JsonValue::from("verified_compiler_manifest")),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("name", JsonValue::from(self.name.as_str())),
            ("bin_digest", JsonValue::Str(self.bin_digest.to_hex())),
            (
                "proof_export_digest",
                match self.proof_export_digest {
                    Some(d) => JsonValue::Str(d.to_hex()),
                    None => JsonValue::Null,
                },
            ),
            ("cost_bound_csv", JsonValue::Str(self.cost_bound.to_csv())),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        if val.req_str("record_type")? != "verified_compiler_manifest" {
            return Err("not a verified_compiler_manifest".to_string());
        }
        let proof_export_digest = match val.get("proof_export_digest") {
            None | Some(JsonValue::Null) => None,
            Some(JsonValue::Str(s)) => {
                Some(Digest::from_hex(s).map_err(|e| format!("invalid proof_export_digest: {e}"))?)
            }
            Some(_) => return Err("proof_export_digest must be string or null".to_string()),
        };
        let cost_bound = match val.get("cost_bound_csv").and_then(JsonValue::as_str) {
            Some(s) => CostBound::parse(s).map_err(|e| format!("invalid cost_bound_csv: {e}"))?,
            None => CostBound::zero(),
        };
        Ok(Self {
            schema_version: val.req_u64("schema_version")?,
            name: val.req_str("name")?.to_string(),
            bin_digest: Digest::from_hex(val.req_str("bin_digest")?)
                .map_err(|e| format!("invalid bin_digest: {e}"))?,
            proof_export_digest,
            cost_bound,
        })
    }
}

/// Resolved & cryptographically verified Stage-2 compiler record from `.cas/heads/compiler`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedCompilerRecord {
    pub record_digest: Digest,
    pub lineage_len: usize,
    pub name: String,
    pub receipt: AdmissionReceipt,
    pub binary_bytes: Vec<u8>,
    pub words: Vec<u32>,
}

/// Active verified compiler dispatch target resolved from `.cas/heads/compiler`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ActiveCompiler {
    VerifiedStage2 {
        record_digest: Digest,
        manifest: VerifiedCompilerManifest,
        receipt: AdmissionReceipt,
        binary_bytes: Vec<u8>,
    },
}

/// Summary report returned by canonical blob-traced `CasAdminExt::gc`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GcReport {
    pub live_objects: usize,
    pub deleted_objects: usize,
    pub deleted_receipts: usize,
    pub reclaimed_bytes: u64,
    pub dry_run: bool,
}

/// Resolved & cryptographically verified CAS refutation record from `.cas/heads/refutation/<bid>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedRefutationRecord {
    pub record_digest: Digest,
    pub lineage_len: usize,
    pub receipt: AdmissionReceipt,
    pub spec_bytes: Option<Vec<u8>>,
    pub challenge_export: Option<Vec<u8>>,
    pub proof_export: Option<Vec<u8>>,
    pub solution_source: Option<Vec<u8>>,
}

fn extract_compiler_name(reason: &str, bin_digest: Digest) -> String {
    if let Some(after_quote) = reason.split('\'').nth(1) {
        let trimmed = after_quote.trim();
        if !trimmed.is_empty() {
            return trimmed.to_string();
        }
    }
    format!("compiler_{}", &bin_digest.to_hex()[..12])
}

/// Extracts all referenced non-export and export object digests from a canonical JSON blob.
pub fn extract_canonical_blob_references(bytes: &[u8]) -> (Vec<Digest>, Vec<Digest>) {
    let Ok(text) = std::str::from_utf8(bytes) else {
        return (Vec::new(), Vec::new());
    };
    let Ok(val) = parse_json(text) else {
        return (Vec::new(), Vec::new());
    };
    if let Ok(rec) = InstallRecord::from_json(&val) {
        let mut refs = vec![rec.target_digest];
        if let Some(prev) = rec.prev_record_digest {
            refs.push(prev);
        }
        return (refs, Vec::new());
    }
    if let Ok(body) = ReceiptBody::from_json(&val) {
        return (
            body.non_export_object_digests(),
            body.export_object_digests(),
        );
    }
    if let Ok(archive) = MapElitesArchive::from_json(&val) {
        return (archive.referenced_receipts(), Vec::new());
    }
    if let Ok(stdlib) = StdlibManifest::from_json(&val) {
        return (
            stdlib.non_export_blob_digests(),
            stdlib.export_blob_digests(),
        );
    }
    if let Ok(lift) = LiftReceipt::from_json(&val) {
        return (
            lift.non_export_object_digests().to_vec(),
            lift.export_object_digests().to_vec(),
        );
    }
    if let Ok(comp) = VerifiedCompilerManifest::from_json(&val) {
        let mut exports = Vec::new();
        if let Some(p) = comp.proof_export_digest {
            exports.push(p);
        }
        return (vec![comp.bin_digest], exports);
    }
    (Vec::new(), Vec::new())
}

/// Non-TCB administrative read/query/GC extension trait for `wrela_admit::cas::CasStore`.
pub trait CasAdminExt {
    fn read_archive(
        &self,
        behavior_id: BehaviorId,
    ) -> Result<Option<(Digest, MapElitesArchive)>, CasError>;
    fn verify_refutation_head(
        &self,
        behavior_id: BehaviorId,
        expected_core_kernel_id: Option<CoreKernelId>,
        repo_root: Option<&Path>,
    ) -> Result<VerifiedRefutationRecord, CasError>;
    fn read_verified_stdlib_with_kernel(&self) -> Result<Option<VerifiedStdlibRecord>, CasError>;
    fn read_verified_stdlib(&self) -> Result<Option<VerifiedStdlibRecord>, CasError>;
    fn verify_verified_stdlib(
        &self,
        expected_core_kernel_id: CoreKernelId,
        repo_root: Option<&Path>,
    ) -> Result<Option<VerifiedStdlibRecord>, CasError>;
    fn verify_compiler_head(
        &self,
        expected_core_kernel_id: CoreKernelId,
    ) -> Result<VerifiedCompilerRecord, CasError>;
    fn resolve_active_compiler(
        &self,
        expected_core_kernel_id: Option<CoreKernelId>,
    ) -> Result<ActiveCompiler, CasError>;
    fn gc(&self, dry_run: bool) -> Result<GcReport, CasError>;
}

impl CasAdminExt for CasStore {
    fn read_archive(
        &self,
        behavior_id: BehaviorId,
    ) -> Result<Option<(Digest, MapElitesArchive)>, CasError> {
        let _lock = self.lock_shared()?;
        let slot = HeadSlot::Archive(behavior_id);
        let Some(head) = self.read_head(&slot)? else {
            return Ok(None);
        };
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let target = chain[0].1.target_digest;
        let val = self.get_verified_json_object(target)?;
        let archive =
            MapElitesArchive::from_json(&val).map_err(|reason| CasError::CorruptRecord {
                digest: target,
                reason,
            })?;
        Ok(Some((head.record_digest, archive)))
    }

    fn verify_refutation_head(
        &self,
        behavior_id: BehaviorId,
        expected_core_kernel_id: Option<CoreKernelId>,
        repo_root: Option<&Path>,
    ) -> Result<VerifiedRefutationRecord, CasError> {
        let lock = self.lock_shared()?;
        let slot = HeadSlot::Refutation(behavior_id);
        self.check_slot_not_orphaned_with_lock(
            lock.as_ref(),
            &slot,
            ReceiptKind::RefutationAdmission,
            |r| r.body.behavior_id == Some(behavior_id),
            Some(behavior_id),
        )?;
        let head = self.read_head(&slot)?.ok_or_else(|| CasError::NotFound {
            what: format!("verified refutation head for behavior {behavior_id}"),
        })?;
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let head_rec = &chain[0].1;
        if let Some(expected) = expected_core_kernel_id
            && head_rec.core_kernel_id != expected
        {
            return Err(CasError::CoreKernelIdMismatch {
                expected,
                actual: head_rec.core_kernel_id,
                context: format!("verified refutation head {behavior_id}"),
            });
        }
        let receipt_id = head_rec.target_digest;
        let receipt = self.get_verified_receipt(receipt_id)?;
        self.verify_receipt_canonical_copy(&receipt)?;
        if receipt.body.kind != ReceiptKind::RefutationAdmission
            || receipt.body.behavior_id != Some(behavior_id)
        {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: format!("refutation receipt {receipt_id} kind/behavior mismatch"),
            });
        }
        if receipt.body.core_kernel_id != head_rec.core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: head_rec.core_kernel_id,
                actual: receipt.body.core_kernel_id,
                context: format!("refutation receipt {receipt_id}"),
            });
        }
        if receipt.body.target_cone_id != head_rec.target_cone_id {
            return Err(CasError::TargetConeIdMismatch {
                expected: head_rec.target_cone_id,
                actual: receipt.body.target_cone_id,
                target_modules: receipt.body.target_modules.clone(),
                context: format!("refutation receipt {receipt_id}"),
            });
        }
        self.verify_receipt_target_cone(
            &receipt,
            repo_root,
            &format!("refutation receipt {receipt_id}"),
        )?;
        self.verify_receipt_checker_trust(&receipt, expected_core_kernel_id)?;

        let spec_digest = receipt
            .body
            .spec_digest
            .ok_or_else(|| CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: "RefutationAdmission receipt missing spec_digest".to_string(),
            })?;
        let ch_digest =
            receipt
                .body
                .challenge_export_digest
                .ok_or_else(|| CasError::CorruptReceipt {
                    path: self.receipt_path(receipt_id),
                    reason: "RefutationAdmission receipt missing challenge_export_digest"
                        .to_string(),
                })?;
        let sol_digest =
            receipt
                .body
                .proof_export_digest
                .ok_or_else(|| CasError::CorruptReceipt {
                    path: self.receipt_path(receipt_id),
                    reason: "RefutationAdmission receipt missing proof_export_digest".to_string(),
                })?;
        self.verify_receipt_objects(&receipt.body)?;
        let spec_bytes = Some(self.get_verified_object(spec_digest)?);
        let challenge_export = Some(self.get_verified_export_object(ch_digest)?);
        let proof_export = Some(self.get_verified_export_object(sol_digest)?);
        let solution_source = match receipt.body.solution_source_digest {
            Some(d) => Some(self.get_verified_object(d)?),
            None => None,
        };
        Ok(VerifiedRefutationRecord {
            record_digest: head.record_digest,
            lineage_len: chain.len(),
            receipt,
            spec_bytes,
            challenge_export,
            proof_export,
            solution_source,
        })
    }

    fn read_verified_stdlib_with_kernel(&self) -> Result<Option<VerifiedStdlibRecord>, CasError> {
        let lock = self.lock_shared()?;
        let slot = HeadSlot::Stdlib;
        self.check_slot_not_orphaned_with_lock(
            lock.as_ref(),
            &slot,
            ReceiptKind::StdlibAdmission,
            |_| true,
            None,
        )?;
        let Some(head) = self.read_head(&slot)? else {
            return Ok(None);
        };
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let head_rec = &chain[0].1;
        let receipt_id = head_rec.target_digest;
        let receipt = self.get_verified_receipt(receipt_id)?;
        self.verify_receipt_canonical_copy(&receipt)?;
        if receipt.body.kind != ReceiptKind::StdlibAdmission {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: format!("stdlib head target {receipt_id} is not a StdlibAdmission receipt"),
            });
        }
        if receipt.body.core_kernel_id != head_rec.core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: head_rec.core_kernel_id,
                actual: receipt.body.core_kernel_id,
                context: format!("stdlib receipt {receipt_id}"),
            });
        }
        if receipt.body.target_cone_id != head_rec.target_cone_id {
            return Err(CasError::TargetConeIdMismatch {
                expected: head_rec.target_cone_id,
                actual: receipt.body.target_cone_id,
                target_modules: receipt.body.target_modules.clone(),
                context: format!("stdlib receipt {receipt_id}"),
            });
        }
        self.verify_receipt_checker_trust(&receipt, Some(head_rec.core_kernel_id))?;

        let man_digest = receipt
            .body
            .stdlib_digest
            .ok_or_else(|| CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: "StdlibAdmission receipt missing stdlib_digest".to_string(),
            })?;
        let val = self.get_verified_json_object(man_digest)?;
        let manifest =
            StdlibManifest::from_json(&val).map_err(|reason| CasError::CorruptRecord {
                digest: man_digest,
                reason,
            })?;

        let mut modules = Vec::with_capacity(manifest.modules.len());
        for entry in &manifest.modules {
            let source_bytes = self.get_verified_object(entry.source_digest)?;
            let olean_bytes = self.get_verified_object(entry.olean_digest)?;
            let export_bytes = self.get_verified_export_object(entry.export_digest)?;
            modules.push(VerifiedStdlibModule {
                entry: entry.clone(),
                source_bytes,
                olean_bytes,
                export_bytes,
            });
        }
        Ok(Some(VerifiedStdlibRecord {
            record_digest: head.record_digest,
            receipt_id,
            core_kernel_id: head_rec.core_kernel_id,
            target_cone_id: head_rec.target_cone_id,
            target_modules: receipt.body.target_modules,
            manifest,
            modules,
        }))
    }

    fn read_verified_stdlib(&self) -> Result<Option<VerifiedStdlibRecord>, CasError> {
        self.read_verified_stdlib_with_kernel()
    }

    fn verify_verified_stdlib(
        &self,
        expected_core_kernel_id: CoreKernelId,
        repo_root: Option<&Path>,
    ) -> Result<Option<VerifiedStdlibRecord>, CasError> {
        let Some(rec) = self.read_verified_stdlib_with_kernel()? else {
            return Ok(None);
        };
        if rec.core_kernel_id != expected_core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: expected_core_kernel_id,
                actual: rec.core_kernel_id,
                context: "verified stdlib head".to_string(),
            });
        }
        if !rec.target_cone_id.is_empty() {
            let root = repo_root.ok_or_else(|| {
                CasError::InvalidInput(format!(
                    "cannot verify non-empty stdlib target_cone_id {} without repo_root",
                    rec.target_cone_id
                ))
            })?;
            let live_cone =
                target_cone_identity_digest(root, &rec.target_modules).map_err(|e| {
                    CasError::InvalidInput(format!(
                        "failed to recompute stdlib target_cone_id: {e}"
                    ))
                })?;
            if live_cone != rec.target_cone_id {
                return Err(CasError::TargetConeIdMismatch {
                    expected: live_cone,
                    actual: rec.target_cone_id,
                    target_modules: rec.target_modules.clone(),
                    context: "verified stdlib head".to_string(),
                });
            }
        }
        Ok(Some(rec))
    }

    fn verify_compiler_head(
        &self,
        expected_core_kernel_id: CoreKernelId,
    ) -> Result<VerifiedCompilerRecord, CasError> {
        let lock = self.lock_shared()?;
        let slot = HeadSlot::Compiler;
        self.check_slot_not_orphaned_with_lock(
            lock.as_ref(),
            &slot,
            ReceiptKind::CompilerAdmission,
            |_| true,
            None,
        )?;
        let head = self.read_head(&slot)?.ok_or(CasError::MissingCompiler)?;
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let head_rec = &chain[0].1;
        if head_rec.core_kernel_id != expected_core_kernel_id {
            return Err(CasError::CoreKernelIdMismatch {
                expected: expected_core_kernel_id,
                actual: head_rec.core_kernel_id,
                context: "verified Stage-2 compiler head".to_string(),
            });
        }
        let receipt = self.get_verified_receipt(head_rec.target_digest)?;
        let (binary_bytes, words) = self.verify_root_stage2_receipt(
            &receipt,
            ReceiptKind::CompilerAdmission,
            Some(expected_core_kernel_id),
            "compiler",
        )?;
        let name = extract_compiler_name(&head_rec.reason, receipt.body.bin_digest);
        Ok(VerifiedCompilerRecord {
            record_digest: head.record_digest,
            lineage_len: chain.len(),
            name,
            receipt,
            binary_bytes,
            words,
        })
    }

    fn resolve_active_compiler(
        &self,
        expected_core_kernel_id: Option<CoreKernelId>,
    ) -> Result<ActiveCompiler, CasError> {
        let lock = self.lock_shared()?;
        let slot = HeadSlot::Compiler;
        self.check_slot_not_orphaned_with_lock(
            lock.as_ref(),
            &slot,
            ReceiptKind::CompilerAdmission,
            |_| true,
            None,
        )?;
        let head = self.read_head(&slot)?.ok_or(CasError::MissingCompiler)?;
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let head_rec = &chain[0].1;
        if let Some(expected) = expected_core_kernel_id
            && head_rec.core_kernel_id != expected
        {
            return Err(CasError::CoreKernelIdMismatch {
                expected,
                actual: head_rec.core_kernel_id,
                context: "verified Stage-2 compiler head".to_string(),
            });
        }
        let receipt = self.get_verified_receipt(head_rec.target_digest)?;
        let (binary_bytes, _) = self.verify_root_stage2_receipt(
            &receipt,
            ReceiptKind::CompilerAdmission,
            Some(head_rec.core_kernel_id),
            "compiler",
        )?;
        let manifest = VerifiedCompilerManifest {
            schema_version: 2,
            name: extract_compiler_name(&head_rec.reason, receipt.body.bin_digest),
            bin_digest: receipt.body.bin_digest,
            proof_export_digest: receipt.body.proof_export_digest,
            cost_bound: receipt.body.cost_bound,
        };
        Ok(ActiveCompiler::VerifiedStage2 {
            record_digest: head.record_digest,
            manifest,
            receipt,
            binary_bytes,
        })
    }

    fn gc(&self, dry_run: bool) -> Result<GcReport, CasError> {
        let lock = self.lock_exclusive()?;
        self.check_recovery_invariant_with_lock(&lock)?;

        let heads = self.list_verified_heads_with_lock(&lock)?;
        let mut live: BTreeSet<Digest> = BTreeSet::new();
        let mut live_exports: BTreeSet<Digest> = BTreeSet::new();
        let mut queue: VecDeque<Digest> = VecDeque::new();
        let mut healthy_app: BTreeMap<BehaviorId, (CoreKernelId, TargetConeId)> = BTreeMap::new();
        let mut healthy_ref: BTreeMap<BehaviorId, (CoreKernelId, TargetConeId)> = BTreeMap::new();
        let mut healthy_lift: BTreeMap<BehaviorId, (CoreKernelId, TargetConeId)> = BTreeMap::new();
        let mut healthy_chk: BTreeMap<Digest, CoreKernelId> = BTreeMap::new();
        let mut healthy_cmp: Option<CoreKernelId> = None;
        let mut healthy_std: Option<(CoreKernelId, TargetConeId)> = None;
        let mut live_stdlib_targets: BTreeSet<Digest> = BTreeSet::new();

        for (slot, head) in &heads {
            let chain = self.verify_install_chain(slot, head.record_digest)?;
            let hk = chain[0].1.core_kernel_id;
            let hc = chain[0].1.target_cone_id;
            match slot {
                HeadSlot::App(bid) => {
                    healthy_app.insert(*bid, (hk, hc));
                }
                HeadSlot::Refutation(bid) => {
                    healthy_ref.insert(*bid, (hk, hc));
                }
                HeadSlot::Lift(bid) => {
                    healthy_lift.insert(*bid, (hk, hc));
                }
                HeadSlot::Checker(bin) => {
                    healthy_chk.insert(*bin, hk);
                }
                HeadSlot::Compiler => {
                    healthy_cmp = Some(hk);
                }
                HeadSlot::Stdlib => {
                    healthy_std = Some((hk, hc));
                    for (_, rec) in &chain {
                        live_stdlib_targets.insert(rec.target_digest);
                    }
                }
                HeadSlot::Archive(_) => {}
            }
            if live.insert(head.record_digest) {
                queue.push_back(head.record_digest);
            }
        }

        let all_receipts = self.list_verified_receipts_with_lock(&lock)?;
        for r in &all_receipts {
            let rid_pair = (r.body.core_kernel_id, r.body.target_cone_id);
            let keep = match r.body.kind {
                ReceiptKind::AppAdmission => r
                    .body
                    .behavior_id
                    .and_then(|b| healthy_app.get(&b).copied())
                    .is_some_and(|h| rid_pair != h),
                ReceiptKind::RefutationAdmission => r
                    .body
                    .behavior_id
                    .and_then(|b| healthy_ref.get(&b).copied())
                    .is_some_and(|h| rid_pair != h),
                ReceiptKind::LiftAdmission => r
                    .body
                    .behavior_id
                    .and_then(|b| healthy_lift.get(&b).copied())
                    .is_some_and(|h| rid_pair != h),
                ReceiptKind::CheckerAdmission => healthy_chk
                    .get(&r.body.bin_digest)
                    .copied()
                    .is_some_and(|h| r.body.core_kernel_id != h),
                ReceiptKind::CompilerAdmission => {
                    healthy_cmp.is_some_and(|h| r.body.core_kernel_id != h)
                }
                ReceiptKind::StdlibAdmission => {
                    let anchored = live_stdlib_targets.contains(&r.receipt_id)
                        || r.body
                            .stdlib_digest
                            .is_some_and(|m| live_stdlib_targets.contains(&m));
                    let cross = healthy_std.is_some_and(|h| rid_pair != h);
                    anchored || cross
                }
            };
            if keep && live.insert(r.receipt_id) {
                queue.push_back(r.receipt_id);
            }
        }

        loop {
            while let Some(digest) = queue.pop_front() {
                if live_exports.contains(&digest) {
                    self.verify_export_object_integrity(digest)?;
                    continue;
                }
                let bytes = self.get_verified_object(digest)?;
                let (non_export_refs, export_refs) = extract_canonical_blob_references(&bytes);
                for exp in export_refs {
                    live_exports.insert(exp);
                    if live.insert(exp) {
                        queue.push_back(exp);
                    }
                }
                for child in non_export_refs {
                    if live.insert(child) {
                        queue.push_back(child);
                    }
                }
            }
            let mut added_transitive = false;
            for r in &all_receipts {
                if r.body.kind != ReceiptKind::AppAdmission || !live.contains(&r.receipt_id) {
                    continue;
                }
                if let Some(hex) = r.body.checker_mode.strip_prefix("compiler:")
                    && let Ok(comp_bin) = Digest::from_hex(hex)
                {
                    for cr in &all_receipts {
                        if cr.body.kind == ReceiptKind::CompilerAdmission
                            && cr.body.bin_digest == comp_bin
                            && cr.body.core_kernel_id == r.body.core_kernel_id
                            && live.insert(cr.receipt_id)
                        {
                            queue.push_back(cr.receipt_id);
                            added_transitive = true;
                        }
                    }
                } else if let Some(hex) = r.body.checker_mode.strip_prefix("k1:")
                    && let Ok(k1_bin) = Digest::from_hex(hex)
                {
                    for kr in &all_receipts {
                        if kr.body.kind == ReceiptKind::CheckerAdmission
                            && kr.body.bin_digest == k1_bin
                            && kr.body.core_kernel_id == r.body.core_kernel_id
                            && live.insert(kr.receipt_id)
                        {
                            queue.push_back(kr.receipt_id);
                            added_transitive = true;
                        }
                    }
                }
            }
            if !added_transitive {
                break;
            }
        }

        let mut deleted_objects = 0usize;
        let mut reclaimed_bytes = 0u64;
        let obj_dir = self.objects_dir();
        if obj_dir.is_dir() {
            let mut entries = Vec::new();
            for entry_res in fs::read_dir(&obj_dir).map_err(|e| CasError::Io {
                path: obj_dir.clone(),
                message: e.to_string(),
            })? {
                let entry = entry_res.map_err(|e| CasError::Io {
                    path: obj_dir.clone(),
                    message: e.to_string(),
                })?;
                let path = entry.path();
                if !path.is_file() {
                    continue;
                }
                let name = entry.file_name().to_string_lossy().into_owned();
                if name.ends_with(".tmp") {
                    continue;
                }
                entries.push((name, path));
            }
            entries.sort_by(|a, b| a.0.cmp(&b.0));

            for (name, path) in entries {
                let is_live = Digest::from_hex(&name)
                    .map(|d| live.contains(&d))
                    .unwrap_or(false);
                if !is_live {
                    let size = fs::metadata(&path).map(|m| m.len()).unwrap_or(0);
                    if !dry_run {
                        fs::remove_file(&path).map_err(|e| CasError::Io {
                            path: path.clone(),
                            message: e.to_string(),
                        })?;
                    }
                    deleted_objects += 1;
                    reclaimed_bytes = reclaimed_bytes.saturating_add(size);
                }
            }
            if !dry_run && deleted_objects > 0 {
                sync_dir(&obj_dir)?;
            }
        }

        let mut deleted_receipts = 0usize;
        for r in all_receipts {
            if live.contains(&r.receipt_id) {
                continue;
            }
            let head_healthy = match r.body.kind {
                ReceiptKind::AppAdmission => r
                    .body
                    .behavior_id
                    .is_some_and(|b| healthy_app.contains_key(&b)),
                ReceiptKind::RefutationAdmission => r
                    .body
                    .behavior_id
                    .is_some_and(|b| healthy_ref.contains_key(&b)),
                ReceiptKind::LiftAdmission => r
                    .body
                    .behavior_id
                    .is_some_and(|b| healthy_lift.contains_key(&b)),
                ReceiptKind::CheckerAdmission => healthy_chk.contains_key(&r.body.bin_digest),
                ReceiptKind::CompilerAdmission => healthy_cmp.is_some(),
                ReceiptKind::StdlibAdmission => healthy_std.is_some(),
            };
            if head_healthy {
                let rpath = self.receipt_path(r.receipt_id);
                let size = fs::metadata(&rpath).map(|m| m.len()).unwrap_or(0);
                if !dry_run {
                    fs::remove_file(&rpath).map_err(|e| CasError::Io {
                        path: rpath.clone(),
                        message: e.to_string(),
                    })?;
                }
                deleted_receipts += 1;
                reclaimed_bytes = reclaimed_bytes.saturating_add(size);
            }
        }
        if !dry_run && deleted_receipts > 0 {
            sync_dir(&self.receipts_dir())?;
        }

        Ok(GcReport {
            live_objects: live.len(),
            deleted_objects,
            deleted_receipts,
            reclaimed_bytes,
            dry_run,
        })
    }
}
