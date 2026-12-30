//! Tier 2A untrusted reverse dependency and invalidation index for the canonical evidence graph (`AU-E2`).
//!
//! Strictly non-TCB: this index accelerates impact analysis and rebuild scheduling only.
//! Dropping or maliciously corrupting this index MUST NEVER alter Tier 0A forward admission
//! or invalidation verdicts (`wrela_admit::evidence::validator`).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use wrela_admit::evidence::{
    AdmissionRootId, EvidenceError, EvidenceId, EvidenceObject, EvidenceStore, GraphLimits,
    RecordKind, TrustedBasis, ValidatedClosure, validate_admission_root, verify_and_decode_object,
};
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId};
use wrela_admit::sha256::Digest;

/// Untrusted invalidation trigger queried against the Tier 2A reverse index.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidationTrigger {
    /// Global `CoreKernelId` change: every node/root not bound to `new_core_kernel_id` is impacted.
    CoreKernelChanged { new_core_kernel_id: CoreKernelId },
    /// Scoped Tier 0B target module change (e.g. `WrelaTargets.Isa.WasmSimd`).
    TargetModuleChanged { module_name: String },
    /// Scoped Tier 0B cone digest change for a canonical module set.
    TargetConeChanged {
        target_cone_modules: Vec<String>,
        new_target_cone_id: TargetConeId,
    },
    /// Scoped `prooflib` module change (all consumers if `new_digest` is `None`, or those with a different digest).
    ProoflibChanged {
        module_name: String,
        new_digest: Option<Digest>,
    },
    /// Scoped tool soundness artifact change (`K1.bin`, `C.bin`, elaborator, adapter).
    ToolArtifactChanged { tool_artifact_digest: Digest },
    /// Direct invalidation of one `EvidenceId`.
    EvidenceNodeChanged { evidence_id: EvidenceId },
}

/// Fast impact summary returned by the Tier 2A untrusted reverse index.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ImpactReport {
    pub invalidated_evidence: BTreeSet<EvidenceId>,
    pub invalidated_roots: BTreeSet<AdmissionRootId>,
    pub unaffected_roots: BTreeSet<AdmissionRootId>,
}

/// Tier 2A untrusted reverse index over canonical evidence graph records.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ReverseEvidenceIndex {
    pub indexed_roots: BTreeSet<AdmissionRootId>,
    pub root_core_kernel: BTreeMap<AdmissionRootId, CoreKernelId>,
    pub root_target_cones: BTreeMap<AdmissionRootId, (Vec<String>, TargetConeId)>,
    pub evidence_core_kernel: BTreeMap<EvidenceId, CoreKernelId>,
    pub evidence_target_cones: BTreeMap<EvidenceId, (Vec<String>, TargetConeId)>,
    /// Child `EvidenceId` -> direct parent `EvidenceId`s (across premises, `prooflib_deps`, and `tool_evidence`).
    pub evidence_dependents: BTreeMap<EvidenceId, BTreeSet<EvidenceId>>,
    /// Entry goal-slot `EvidenceId` -> `AdmissionRootId`s referencing it.
    pub root_dependents: BTreeMap<EvidenceId, BTreeSet<AdmissionRootId>>,
    /// Tier 0B module name -> evidence nodes directly declaring that module.
    pub evidence_by_target_module: BTreeMap<String, BTreeSet<EvidenceId>>,
    /// Tier 0B module name -> roots directly declaring that module.
    pub roots_by_target_module: BTreeMap<String, BTreeSet<AdmissionRootId>>,
    /// Canonical sorted module set -> evidence nodes using that cone.
    pub evidence_by_target_cone: BTreeMap<Vec<String>, BTreeSet<EvidenceId>>,
    /// Canonical sorted module set -> roots using that cone.
    pub roots_by_target_cone: BTreeMap<Vec<String>, BTreeSet<AdmissionRootId>>,
    /// `prooflib` module name -> `(module_digest, consumer_evidence_id, dep_evidence_id)`.
    pub by_prooflib: BTreeMap<String, BTreeSet<(Digest, EvidenceId, EvidenceId)>>,
    /// Tool artifact digest -> `(consumer_evidence_id, tool_evidence_id)`.
    pub by_tool_artifact: BTreeMap<Digest, BTreeSet<(EvidenceId, EvidenceId)>>,
}

impl ReverseEvidenceIndex {
    /// Build a fresh untrusted reverse index by reading canonical records from `store`.
    #[allow(clippy::result_large_err)]
    pub fn build(
        store: &impl EvidenceStore,
        roots: &[AdmissionRootId],
        limits: &GraphLimits,
    ) -> Result<Self, EvidenceError> {
        limits.validate()?;
        let mut idx = Self::default();
        let mut visited_ev = BTreeSet::new();
        let mut queue = VecDeque::new();

        for &root_id in roots {
            let raw = store
                .load_object(root_id.0)
                .map_err(|s| EvidenceError::StoreIo(root_id.0, s))?
                .ok_or(EvidenceError::MissingObject(
                    root_id.0,
                    RecordKind::AdmissionRoot,
                ))?;
            let EvidenceObject::AdmissionRoot(root) =
                verify_and_decode_object(root_id.0, RecordKind::AdmissionRoot, &raw, limits)?
            else {
                unreachable!();
            };

            idx.indexed_roots.insert(root_id);
            idx.root_core_kernel.insert(root_id, root.core_kernel_id);
            idx.root_target_cones.insert(
                root_id,
                (root.target_cone_modules.clone(), root.target_cone_id),
            );
            idx.roots_by_target_cone
                .entry(root.target_cone_modules.clone())
                .or_default()
                .insert(root_id);
            for module in &root.target_cone_modules {
                idx.roots_by_target_module
                    .entry(module.clone())
                    .or_default()
                    .insert(root_id);
            }
            for goal in &root.goal_slots {
                idx.root_dependents
                    .entry(goal.evidence_id)
                    .or_default()
                    .insert(root_id);
                if visited_ev.insert(goal.evidence_id) {
                    queue.push_back(goal.evidence_id);
                }
            }
        }

        while let Some(ev_id) = queue.pop_front() {
            let raw = store
                .load_object(ev_id.0)
                .map_err(|s| EvidenceError::StoreIo(ev_id.0, s))?
                .ok_or(EvidenceError::MissingObject(ev_id.0, RecordKind::Evidence))?;
            let EvidenceObject::Evidence(ev) =
                verify_and_decode_object(ev_id.0, RecordKind::Evidence, &raw, limits)?
            else {
                unreachable!();
            };

            idx.evidence_core_kernel.insert(ev_id, ev.core_kernel_id);
            idx.evidence_target_cones
                .insert(ev_id, (ev.target_cone_modules.clone(), ev.target_cone_id));
            idx.evidence_by_target_cone
                .entry(ev.target_cone_modules.clone())
                .or_default()
                .insert(ev_id);
            for module in &ev.target_cone_modules {
                idx.evidence_by_target_module
                    .entry(module.clone())
                    .or_default()
                    .insert(ev_id);
            }

            for premise in &ev.premises {
                idx.evidence_dependents
                    .entry(premise.evidence_id)
                    .or_default()
                    .insert(ev_id);
                if visited_ev.insert(premise.evidence_id) {
                    queue.push_back(premise.evidence_id);
                }
            }
            for dep in &ev.prooflib_deps {
                idx.evidence_dependents
                    .entry(dep.evidence_id)
                    .or_default()
                    .insert(ev_id);
                idx.by_prooflib
                    .entry(dep.module_name.clone())
                    .or_default()
                    .insert((dep.module_digest, ev_id, dep.evidence_id));
                if visited_ev.insert(dep.evidence_id) {
                    queue.push_back(dep.evidence_id);
                }
            }
            for tool in &ev.tool_evidence {
                idx.evidence_dependents
                    .entry(tool.evidence_id)
                    .or_default()
                    .insert(ev_id);
                idx.by_tool_artifact
                    .entry(tool.tool_artifact_digest)
                    .or_default()
                    .insert((ev_id, tool.evidence_id));
                if visited_ev.insert(tool.evidence_id) {
                    queue.push_back(tool.evidence_id);
                }
            }
        }

        Ok(idx)
    }

    /// Compute impacted evidence nodes and admission roots for `trigger` via reverse BFS.
    pub fn invalidated_by(&self, trigger: &InvalidationTrigger) -> ImpactReport {
        let mut seed_ev = BTreeSet::new();
        let mut invalidated_roots = BTreeSet::new();

        match trigger {
            InvalidationTrigger::CoreKernelChanged { new_core_kernel_id } => {
                for (&ev_id, &ck) in &self.evidence_core_kernel {
                    if ck != *new_core_kernel_id {
                        seed_ev.insert(ev_id);
                    }
                }
                for (&root_id, &ck) in &self.root_core_kernel {
                    if ck != *new_core_kernel_id {
                        invalidated_roots.insert(root_id);
                    }
                }
            }
            InvalidationTrigger::TargetModuleChanged { module_name } => {
                if let Some(evs) = self.evidence_by_target_module.get(module_name) {
                    seed_ev.extend(evs.iter().copied());
                }
                if let Some(roots) = self.roots_by_target_module.get(module_name) {
                    invalidated_roots.extend(roots.iter().copied());
                }
            }
            InvalidationTrigger::TargetConeChanged {
                target_cone_modules,
                new_target_cone_id,
            } => {
                let mut key = target_cone_modules.clone();
                key.sort();
                key.dedup();
                if let Some(evs) = self.evidence_by_target_cone.get(&key) {
                    for &ev_id in evs {
                        if self
                            .evidence_target_cones
                            .get(&ev_id)
                            .is_some_and(|(_, cid)| cid != new_target_cone_id)
                        {
                            seed_ev.insert(ev_id);
                        }
                    }
                }
                if let Some(roots) = self.roots_by_target_cone.get(&key) {
                    for &root_id in roots {
                        if self
                            .root_target_cones
                            .get(&root_id)
                            .is_some_and(|(_, cid)| cid != new_target_cone_id)
                        {
                            invalidated_roots.insert(root_id);
                        }
                    }
                }
            }
            InvalidationTrigger::ProoflibChanged {
                module_name,
                new_digest,
            } => {
                if let Some(entries) = self.by_prooflib.get(module_name) {
                    for &(digest, consumer, provider) in entries {
                        if new_digest.is_none_or(|d| d != digest) {
                            seed_ev.insert(consumer);
                            seed_ev.insert(provider);
                        }
                    }
                }
            }
            InvalidationTrigger::ToolArtifactChanged {
                tool_artifact_digest,
            } => {
                if let Some(entries) = self.by_tool_artifact.get(tool_artifact_digest) {
                    for &(consumer, tool_ev) in entries {
                        seed_ev.insert(consumer);
                        seed_ev.insert(tool_ev);
                    }
                }
            }
            InvalidationTrigger::EvidenceNodeChanged { evidence_id } => {
                seed_ev.insert(*evidence_id);
            }
        }

        let mut invalidated_evidence = BTreeSet::new();
        let mut worklist: VecDeque<EvidenceId> = seed_ev.into_iter().collect();
        while let Some(ev_id) = worklist.pop_front() {
            if !invalidated_evidence.insert(ev_id) {
                continue;
            }
            if let Some(roots) = self.root_dependents.get(&ev_id) {
                invalidated_roots.extend(roots.iter().copied());
            }
            if let Some(parents) = self.evidence_dependents.get(&ev_id) {
                for &parent in parents {
                    if !invalidated_evidence.contains(&parent) {
                        worklist.push_back(parent);
                    }
                }
            }
        }

        let unaffected_roots = self
            .indexed_roots
            .difference(&invalidated_roots)
            .copied()
            .collect();

        ImpactReport {
            invalidated_evidence,
            invalidated_roots,
            unaffected_roots,
        }
    }

    /// Adversarial helper: wipe the reverse index completely (simulating dropped/empty index).
    pub fn corrupt_clear(&mut self) {
        self.root_core_kernel.clear();
        self.root_target_cones.clear();
        self.evidence_core_kernel.clear();
        self.evidence_target_cones.clear();
        self.evidence_dependents.clear();
        self.root_dependents.clear();
        self.evidence_by_target_module.clear();
        self.roots_by_target_module.clear();
        self.evidence_by_target_cone.clear();
        self.roots_by_target_cone.clear();
        self.by_prooflib.clear();
        self.by_tool_artifact.clear();
    }

    /// Adversarial helper: maliciously strip indirect reverse edges and `prooflib`/tool lookups
    /// so the untrusted index falsely claims dependents are unaffected.
    pub fn corrupt_drop_indirect_edges(&mut self) {
        for entries in self.by_prooflib.values() {
            for &(_, consumer, provider) in entries {
                if let Some(parents) = self.evidence_dependents.get_mut(&provider) {
                    parents.remove(&consumer);
                }
            }
        }
        for entries in self.by_tool_artifact.values() {
            for &(consumer, tool_ev) in entries {
                if let Some(parents) = self.evidence_dependents.get_mut(&tool_ev) {
                    parents.remove(&consumer);
                }
            }
        }
        self.by_prooflib.clear();
        self.by_tool_artifact.clear();
    }

    /// Adversarial helper: maliciously hide a Tier 0B module from all reverse lookup tables.
    pub fn corrupt_hide_target_module(&mut self, module_name: &str) {
        self.evidence_by_target_module.remove(module_name);
        self.roots_by_target_module.remove(module_name);
        self.evidence_by_target_cone
            .retain(|mods, _| !mods.iter().any(|m| m == module_name));
        self.roots_by_target_cone
            .retain(|mods, _| !mods.iter().any(|m| m == module_name));
    }
}

/// Authoritative validation entry point: always delegates every root directly to Tier 0A
/// forward closure validation regardless of whether an untrusted Tier 2A reverse index is
/// present, absent, or maliciously corrupted.
pub fn validate_roots_authoritatively(
    store: &impl EvidenceStore,
    roots: &[AdmissionRootId],
    limits: &GraphLimits,
    basis: &TrustedBasis,
    _untrusted_index: Option<&ReverseEvidenceIndex>,
) -> BTreeMap<AdmissionRootId, Result<ValidatedClosure, EvidenceError>> {
    roots
        .iter()
        .map(|&root_id| {
            (
                root_id,
                validate_admission_root(store, root_id, limits, basis),
            )
        })
        .collect()
}
