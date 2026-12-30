//! Tier 0A bounded read-only forward dependency closure validator (`AU-E2`).

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::mem::size_of;

use crate::evidence::codec::{chk_lim, req, verify_and_decode_object};
use crate::evidence::records::{
    ClaimKind as CK, EvidenceError as E, GoalSlot as GS, LimitKind as L, RecordKind as RK,
    SubjectKind as SK, *,
};
use crate::kernel_id::{CoreKernelId, RuntimeId, TargetConeId, validate_target_module_name};
use crate::sha256::{Digest, Hasher, ct_eq_digest, hmac_sha256};

type Res<T = ()> = Result<T, E>;
macro_rules! load_as {
    ($s:expr, $id:expr, $v:ident) => {
        match $s.load($id, RK::$v)? {
            EvidenceObject::$v(x) => x,
            _ => unreachable!(),
        }
    };
}
macro_rules! pub_structs { ($(#[$m:meta] $n:ident { $($f:ident : $t:ty),+ });+ $(;)?) => {$( #[$m] pub struct $n { $(pub $f: $t),+ } )+}; }

pub trait EvidenceStore {
    fn load_object(&self, id: Digest) -> Result<Option<Cow<'_, [u8]>>, String>;
}
impl EvidenceStore for BTreeMap<Digest, Vec<u8>> {
    fn load_object(&self, id: Digest) -> Result<Option<Cow<'_, [u8]>>, String> {
        Ok(self.get(&id).map(|b| Cow::Borrowed(b.as_slice())))
    }
}
fn hash_map(h: &mut Hasher, m: &BTreeMap<String, Digest>) {
    h.update(&(m.len() as u64).to_be_bytes());
    for (k, v) in m {
        h.update_len_prefixed(k.as_bytes());
        h.update(v.as_bytes());
    }
}
fn subj(r: &str, k: SK, d: Digest) -> SubjectRef {
    SubjectRef {
        role: r.into(),
        kind: k,
        digest: d,
    }
}
fn chk_claim(p: EvidenceId, sl: &str, c: &ClaimRecord, k: Option<CK>, qs: &[&SubjectRef]) -> Res {
    let pl_ok = EdgeKind::ProoflibDependency.is_compatible_claim_kind(c.kind);
    let ok = k.map_or(pl_ok, |x| c.kind == x);
    let ek = k.unwrap_or(CK::Composition);
    let err = || E::PremiseClaimKindMismatch(p, sl.into(), ek, c.kind);
    req(ok, err)?;
    for &s in qs {
        let has = c.subjects.binary_search(s).is_ok();
        let serr = || E::PremiseSubjectMismatch(p, sl.into(), s.clone());
        req(has, serr)?;
    }
    Ok(())
}

pub_structs!(
    #[derive(Debug, Clone, PartialEq, Eq)] AuthenticatedConeManifest { core_kernel_id: CoreKernelId, target_cone_modules: Vec<String>, target_cone_id: TargetConeId, olean_digests: BTreeMap<String, Digest>, hmac_sha256: Digest };
    #[derive(Debug, Clone, PartialEq, Eq)] TrustedBasis { core_kernel_id: CoreKernelId, runtime_id: Option<RuntimeId>, hmac_key: Vec<u8>, target_cones: BTreeMap<Vec<String>, AuthenticatedConeManifest>, pinned_snapshots: BTreeMap<String, Digest> };
    #[derive(Debug, Clone, PartialEq, Eq, Default)] ValidationMetrics { unique_records_loaded: usize, evidence_nodes_visited: usize, claims_verified: usize, realizations_verified: usize, edge_checks: usize, total_decoded_bytes: usize, max_depth_observed: usize, peak_stack_depth: usize, peak_working_set_bytes: usize };
    #[derive(Debug, Clone, PartialEq, Eq)] ValidatedClosure { root_id: Option<AdmissionRootId>, entry_evidence_ids: Vec<EvidenceId>, contract_id: Option<ContractId>, realization_id: Option<RealizationId>, core_kernel_id: CoreKernelId, target_cone_modules: BTreeSet<String>, target_cone_ids: BTreeSet<TargetConeId>, topological_evidence_order: Vec<EvidenceId>, claim_ids: BTreeSet<ClaimId>, prooflib_modules: BTreeSet<(String, Digest)>, tool_artifacts: BTreeMap<Digest, EvidenceId>, pinned_snapshots_digest: Digest, metrics: ValidationMetrics };
);
impl AuthenticatedConeManifest {
    fn preimage(&self) -> [u8; 32] {
        let mut h = Hasher::new();
        h.update_domain(DOMAIN_OLEAN_MANIFEST);
        h.update(self.core_kernel_id.0.as_bytes());
        h.update(self.target_cone_id.0.as_bytes());
        h.update(&(self.target_cone_modules.len() as u64).to_be_bytes());
        for m in &self.target_cone_modules {
            h.update_len_prefixed(m.as_bytes());
        }
        hash_map(&mut h, &self.olean_digests);
        h.finalize().0
    }
    pub fn sign(
        ck: CoreKernelId,
        mut ms: Vec<String>,
        tc: TargetConeId,
        o: BTreeMap<String, Digest>,
        key: &[u8],
    ) -> Self {
        ms.sort();
        ms.dedup();
        let mut m = Self {
            core_kernel_id: ck,
            target_cone_modules: ms,
            target_cone_id: tc,
            olean_digests: o,
            hmac_sha256: Digest([0; 32]),
        };
        m.hmac_sha256 = hmac_sha256(key, &m.preimage());
        m
    }
    pub fn verify(&self, key: &[u8]) -> Res {
        let (ms, o) = (&self.target_cone_modules, &self.olean_digests);
        let sorted = !ms.windows(2).any(|w| w[0] >= w[1]);
        let m_ok = |m: &String| validate_target_module_name(m).is_ok() && o.contains_key(m);
        let k_ok = |k: &String| {
            k == "WrelaCore" || k.starts_with("WrelaCore.") || ms.binary_search(k).is_ok()
        };
        let keys_ok = sorted && o.contains_key("WrelaCore") && o.keys().all(k_ok);
        let mac = ct_eq_digest(hmac_sha256(key, &self.preimage()), self.hmac_sha256);
        let ok = !key.is_empty()
            && ms.is_empty() == self.target_cone_id.is_empty()
            && ms.iter().all(m_ok)
            && keys_ok
            && mac;
        let err = || E::InvalidOleanManifest(ms.clone(), "invalid .olean manifest".into());
        req(ok, err)
    }
}
impl TrustedBasis {
    pub fn pinned_snapshots_digest(&self) -> Digest {
        let mut h = Hasher::new();
        h.update_domain(DOMAIN_SNAPSHOT_PIN);
        hash_map(&mut h, &self.pinned_snapshots);
        h.finalize()
    }
}

#[derive(Clone, Copy)]
enum Visit {
    Active,
    Done(ClaimId, usize),
}
type Edge = (EvidenceId, String, Option<CK>, Option<ClaimId>, SubjectRef);
type Frame = (EvidenceId, ClaimId, usize, usize, Vec<Edge>);
const BASE_GOALS: &[GS] = &[
    GS::SourceCorrespondence,
    GS::Refinement,
    GS::CostBound,
    GS::BudgetComparison,
];

#[derive(Default)]
struct Visited {
    cones: BTreeMap<Vec<String>, TargetConeId>,
    claims: BTreeMap<ClaimId, ClaimRecord>,
    ev: BTreeMap<EvidenceId, Visit>,
    mem: usize,
}
struct Validator<'a, S: EvidenceStore> {
    store: &'a S,
    lim: GraphLimits,
    basis: &'a TrustedBasis,
    v: Visited,
    out: ValidatedClosure,
}

impl<'a, S: EvidenceStore> Validator<'a, S> {
    fn new(store: &'a S, lim: GraphLimits, basis: &'a TrustedBasis) -> Res<Self> {
        lim.validate()?;
        let err = || E::InvalidOleanManifest(vec![], "empty key".into());
        req(!basis.hmac_key.is_empty(), err)?;
        Ok(Self {
            store,
            lim,
            basis,
            v: Visited::default(),
            out: ValidatedClosure {
                root_id: None,
                entry_evidence_ids: vec![],
                contract_id: None,
                realization_id: None,
                core_kernel_id: basis.core_kernel_id,
                target_cone_modules: BTreeSet::new(),
                target_cone_ids: BTreeSet::new(),
                topological_evidence_order: vec![],
                claim_ids: BTreeSet::new(),
                prooflib_modules: BTreeSet::new(),
                tool_artifacts: BTreeMap::new(),
                pinned_snapshots_digest: basis.pinned_snapshots_digest(),
                metrics: ValidationMetrics::default(),
            },
        })
    }
    fn lim(&self, k: L, n: usize, id: Digest) -> Res {
        let cap = match k {
            L::RecordBytes => self.lim.max_record_bytes,
            L::NodeCount => self.lim.max_nodes,
            L::Fanout => self.lim.max_fanout,
            L::Depth => self.lim.max_depth,
            L::TotalDecodedBytes => self.lim.max_total_decoded_bytes,
        };
        chk_lim(k, n, cap, Some(id))
    }
    fn note_mem(&mut self, add: usize) {
        self.v.mem = self.v.mem.saturating_add(add);
        let p = &mut self.out.metrics.peak_working_set_bytes;
        *p = (*p).max(self.v.mem);
    }
    fn load(&mut self, id: Digest, kind: RK) -> Res<EvidenceObject> {
        let opt = self.store.load_object(id).map_err(|s| E::StoreIo(id, s))?;
        let raw = opt.ok_or(E::MissingObject(id, kind))?;
        self.lim(L::RecordBytes, raw.len(), id)?;
        let m = &mut self.out.metrics;
        let nb = m.total_decoded_bytes.saturating_add(raw.len());
        self.lim(L::TotalDecodedBytes, nb, id)?;
        let obj = verify_and_decode_object(id, kind, &raw, &self.lim)?;
        self.out.metrics.total_decoded_bytes = nb;
        self.out.metrics.unique_records_loaded += 1;
        Ok(obj)
    }
    fn trust(&mut self, id: Digest, ck: CoreKernelId, ms: &[String], tc: TargetConeId) -> Res {
        let ek = self.basis.core_kernel_id;
        req(ck == ek, || E::CoreKernelMismatch(id, ek, ck))?;
        let exp = if let Some(&c) = self.v.cones.get(ms) {
            c
        } else {
            let err = || E::UnknownTargetCone(id, ms.to_vec());
            let m = self.basis.target_cones.get(ms).ok_or_else(err)?;
            let (km, cm) = (m.target_cone_modules == ms, m.core_kernel_id == ek);
            req(km, || E::InvalidOleanManifest(ms.to_vec(), "key".into()))?;
            req(cm, || E::CoreKernelMismatch(id, ek, m.core_kernel_id))?;
            m.verify(&self.basis.hmac_key)?;
            self.v.cones.insert(ms.to_vec(), m.target_cone_id);
            m.target_cone_id
        };
        let err = || E::TargetConeMismatch(id, ms.to_vec(), exp, tc);
        req(tc == exp, err)?;
        self.out.target_cone_modules.extend(ms.iter().cloned());
        self.out.target_cone_ids.insert(tc);
        Ok(())
    }
    fn chk_edge(&self, p: EvidenceId, e: &Edge, cid: ClaimId) -> Res {
        if let Some(exp) = e.3 {
            let err = || E::PremiseClaimIdMismatch(p, e.1.clone(), exp, cid);
            req(cid == exp, err)?;
        }
        chk_claim(p, &e.1, &self.v.claims[&cid], e.2, &[&e.4])
    }
    fn open(&mut self, id: EvidenceId, depth: usize) -> Res<Frame> {
        let (d0, nn) = (id.0, self.out.metrics.evidence_nodes_visited + 1);
        self.lim(L::Depth, depth, d0)?;
        self.lim(L::NodeCount, nn, d0)?;
        let ev = load_as!(self, d0, Evidence);
        let rv = ev.rule_version;
        let rerr = || E::UnsupportedRuleVersion(d0, rv);
        req(rv == SUPPORTED_RULE_VERSION, rerr)?;
        let a = &ev.attestation;
        let q = a.sandboxed
            && a.kernel_ids.len() >= usize::from(MIN_QUORUM_KERNELS)
            && a.kernels_ok >= MIN_QUORUM_KERNELS
            && a.kernels_ok == a.kernels_total;
        let qerr = || E::InsufficientQuorum(d0, a.kernels_ok, a.kernels_total, a.sandboxed);
        req(q, qerr)?;
        let ms = &ev.target_cone_modules;
        self.trust(d0, ev.core_kernel_id, ms, ev.target_cone_id)?;
        if !self.v.claims.contains_key(&ev.claim_id) {
            let c = load_as!(self, ev.claim_id.0, Claim);
            let pv = c.proposition_version;
            let perr = || E::UnsupportedPropositionVersion(ev.claim_id, pv);
            req(pv == SUPPORTED_PROPOSITION_VERSION, perr)?;
            self.out.metrics.claims_verified += 1;
            self.out.claim_ids.insert(ev.claim_id);
            let sz = size_of::<ClaimId>()
                + size_of::<ClaimRecord>()
                + c.subjects.len() * size_of::<SubjectRef>();
            self.note_mem(sz);
            self.v.claims.insert(ev.claim_id, c);
        }
        let (pl, tl) = (&mut self.out.prooflib_modules, &mut self.out.tool_artifacts);
        let mut es = Vec::new();
        for p in ev.premises {
            let (k, cid) = (Some(p.expected_claim_kind), p.expected_claim_id);
            es.push((p.evidence_id, p.slot_name, k, cid, p.expected_subject));
        }
        for d in ev.prooflib_deps {
            let s = subj("prooflib", SK::ProoflibModule, d.module_digest);
            let sl = format!("prooflib:{}", d.module_name);
            es.push((d.evidence_id, sl, None, None, s));
            pl.insert((d.module_name, d.module_digest));
        }
        for t in ev.tool_evidence {
            let s = subj("tool", SK::ToolArtifact, t.tool_artifact_digest);
            let sl = format!("tool:{:?}", t.tool_kind);
            es.push((t.evidence_id, sl, Some(CK::ToolSoundness), None, s));
            if let Some(prev) = tl.insert(t.tool_artifact_digest, t.evidence_id) {
                let err = || E::InvalidRecord("conflicting tool_evidence binding".into());
                req(prev == t.evidence_id, err)?;
            }
        }
        self.lim(L::Fanout, es.len(), d0)?;
        es.reverse();
        self.out.metrics.evidence_nodes_visited = nn;
        self.v.ev.insert(id, Visit::Active);
        self.note_mem(size_of::<EvidenceId>() + size_of::<Visit>());
        Ok((id, ev.claim_id, depth, 0, es))
    }
    fn traverse(&mut self, entry: EvidenceId) -> Res<ClaimId> {
        match self.v.ev.get(&entry).copied() {
            Some(Visit::Active) => return Err(E::CycleDetected(entry.0)),
            Some(Visit::Done(cid, h)) => {
                self.lim(L::Depth, h, entry.0)?;
                return Ok(cid);
            }
            None => {}
        }
        let first = self.open(entry, 0)?;
        let (entry_cid, mut st) = (first.1, vec![first]);
        self.out.metrics.peak_stack_depth = self.out.metrics.peak_stack_depth.max(1);
        while let Some(top) = st.last_mut() {
            let Some(edge) = top.4.pop() else {
                let (id, cid, d, mh, _) = st.pop().unwrap();
                let m = &mut self.out.metrics;
                m.max_depth_observed = m.max_depth_observed.max(d + mh);
                self.v.ev.insert(id, Visit::Done(cid, mh));
                self.out.topological_evidence_order.push(id);
                if let Some(p) = st.last_mut() {
                    p.3 = p.3.max(1 + mh);
                }
                continue;
            };
            let (pid, cd, tid) = (top.0, top.2 + 1, edge.0);
            self.out.metrics.edge_checks += 1;
            self.lim(L::Depth, cd, tid.0)?;
            match self.v.ev.get(&tid).copied() {
                Some(Visit::Active) => return Err(E::CycleDetected(tid.0)),
                Some(Visit::Done(cid, h)) => {
                    self.lim(L::Depth, cd + h, tid.0)?;
                    let m = &mut self.out.metrics;
                    m.max_depth_observed = m.max_depth_observed.max(cd + h);
                    top.3 = top.3.max(1 + h);
                    self.chk_edge(pid, &edge, cid)?;
                }
                None => {
                    let ch = self.open(tid, cd)?;
                    self.chk_edge(pid, &edge, ch.1)?;
                    st.push(ch);
                    let (n, m) = (st.len(), &mut self.out.metrics);
                    m.peak_stack_depth = m.peak_stack_depth.max(n);
                    let ws = self.v.mem.saturating_add(n * size_of::<Frame>());
                    m.peak_working_set_bytes = m.peak_working_set_bytes.max(ws);
                }
            }
        }
        Ok(entry_cid)
    }
    fn walk_real(&mut self, root: RealizationId) -> Res<RealizationRecord> {
        let rec = load_as!(self, root.0, Realization);
        let mut init = rec.structural_plan.components.clone();
        init.reverse();
        let mut seen = BTreeMap::from([(root, None::<usize>)]);
        let mut st = vec![(root, 0usize, init, 0usize)];
        self.out.metrics.realizations_verified += 1;
        while let Some(top) = st.last_mut() {
            let Some(c) = top.2.pop() else {
                let (id, _, _, h) = st.pop().unwrap();
                seen.insert(id, Some(h));
                if let Some(p) = st.last_mut() {
                    p.3 = p.3.max(1 + h);
                }
                continue;
            };
            let (cid, cd) = (c.realization_id, top.1 + 1);
            self.out.metrics.edge_checks += 1;
            self.lim(L::Depth, cd, cid.0)?;
            if let Some(v) = seen.get(&cid).copied() {
                let h = v.ok_or(E::CycleDetected(cid.0))?;
                self.lim(L::Depth, cd + h, cid.0)?;
                top.3 = top.3.max(1 + h);
            } else {
                let nr = self.out.metrics.realizations_verified + 1;
                self.lim(L::NodeCount, nr, cid.0)?;
                let mut cr = load_as!(self, cid.0, Realization)
                    .structural_plan
                    .components;
                cr.reverse();
                seen.insert(cid, None);
                self.out.metrics.realizations_verified = nr;
                st.push((cid, cd, cr, 0));
            }
        }
        Ok(rec)
    }
    fn walk_root(&mut self, rid: AdmissionRootId) -> Res<(AdmissionRootRecord, RealizationRecord)> {
        let r = load_as!(self, rid.0, AdmissionRoot);
        let (ck, ms, tc) = (r.core_kernel_id, &r.target_cone_modules, r.target_cone_id);
        self.trust(rid.0, ck, ms, tc)?;
        let c = load_as!(self, r.contract_id.0, Contract);
        if let Some(&pin) = self.basis.pinned_snapshots.get("defaults") {
            let err = || E::SnapshotPinMismatch("defaults".into(), pin, c.defaults_digest);
            req(c.defaults_digest == pin, err)?;
        }
        let real = self.walk_real(r.realization_id)?;
        let rbm = |f| E::RootBindingMismatch(rid, f);
        let ok_t = real.target_descriptor_digest == r.target_descriptor_digest;
        req(ok_t, || rbm("target_descriptor_digest"))?;
        let ok_p = real.structural_plan_digest(&self.lim)? == r.structural_plan_digest;
        req(ok_p, || rbm("structural_plan_digest"))?;
        let slots: BTreeSet<GS> = r.goal_slots.iter().map(|g| g.slot).collect();
        let refut = slots.contains(&GS::Refutation);
        for &g in if refut { &BASE_GOALS[..1] } else { BASE_GOALS } {
            req(slots.contains(&g), || E::MissingGoalSlot(rid, g))?;
        }
        let m_err = || rbm("mixed_refutation_goals");
        req(!refut || r.goal_slots.len() == 2, m_err)?;
        let ser = real.structural_plan.kind == PlanKind::Serial;
        let ps = refut || ser || slots.contains(&GS::PlanSoundness);
        req(ps, || E::MissingGoalSlot(rid, GS::PlanSoundness))?;
        let sc = subj("contract", SK::Contract, r.contract_id.0);
        let sr = subj("realization", SK::Realization, r.realization_id.0);
        let ss = subj("source", SK::SourceArtifact, r.source_digest);
        let sd = subj("deploy", SK::DeployArtifact, r.deploy_id.0);
        for g in &r.goal_slots {
            self.out.metrics.edge_checks += 1;
            let cid = self.traverse(g.evidence_id)?;
            let (ek, qs): (CK, &[&SubjectRef]) = match g.slot {
                GS::SourceCorrespondence => (CK::SourceCorrespondence, &[&sc, &ss]),
                GS::Refinement => (CK::Refinement, &[&sc, &sr]),
                GS::CostBound => (CK::CostBound, &[&sr]),
                GS::BudgetComparison => (CK::BudgetComparison, &[&sd, &sr]),
                GS::PlanSoundness => (CK::Composition, &[&sr]),
                GS::SupplierDischarge => (CK::SupplierDischarge, &[&sc]),
                GS::Handoff => (CK::Handoff, &[&sr]),
                GS::Refutation => (CK::Refutation, &[&sc]),
            };
            let (ev, sl) = (g.evidence_id, format!("goal:{:?}", g.slot));
            chk_claim(ev, &sl, &self.v.claims[&cid], Some(ek), qs)?;
            self.out.entry_evidence_ids.push(ev);
        }
        for m in &self.out.target_cone_modules {
            let ok = ms.binary_search(m).is_ok();
            req(ok, || E::UndeclaredTargetModule(rid, m.clone()))?;
        }
        self.out.root_id = Some(rid);
        self.out.contract_id = Some(r.contract_id);
        self.out.realization_id = (!refut).then_some(r.realization_id);
        Ok((r, real))
    }
}

pub fn validate_evidence_node<S: EvidenceStore>(
    s: &S,
    id: EvidenceId,
    l: &GraphLimits,
    b: &TrustedBasis,
) -> Result<ValidatedClosure, E> {
    let mut v = Validator::new(s, *l, b)?;
    v.traverse(id)?;
    v.out.entry_evidence_ids.push(id);
    Ok(v.out)
}
pub fn validate_admission_root<S: EvidenceStore>(
    s: &S,
    id: AdmissionRootId,
    l: &GraphLimits,
    b: &TrustedBasis,
) -> Result<ValidatedClosure, E> {
    let mut v = Validator::new(s, *l, b)?;
    v.walk_root(id)?;
    Ok(v.out)
}
pub fn validate_activation<S: EvidenceStore>(
    s: &S,
    id: ActivationId,
    l: &GraphLimits,
    b: &TrustedBasis,
) -> Result<ValidatedClosure, E> {
    let mut v = Validator::new(s, *l, b)?;
    let no_rt = || E::InvalidRecord("missing runtime_id in trusted basis".into());
    let exp_rt = b.runtime_id.ok_or_else(no_rt)?;
    let act = load_as!(v, id.0, Activation);
    let rt_err = || E::RuntimeIdMismatch(exp_rt, act.runtime_id);
    req(act.runtime_id == exp_rt, rt_err)?;
    let (mut seen, mut cur, mut d) = (BTreeSet::from([id]), act.parent_activation_id, 0usize);
    while let Some(pid) = cur {
        d += 1;
        v.lim(L::Depth, d, pid.0)?;
        req(seen.insert(pid), || E::CycleDetected(pid.0))?;
        v.lim(L::NodeCount, seen.len(), pid.0)?;
        cur = load_as!(v, pid.0, Activation).parent_activation_id;
    }
    let (root, real) = v.walk_root(act.admission_root_id)?;
    let rbm = |f| E::RootBindingMismatch(act.admission_root_id, f);
    let has_refut = root.goal_slots.iter().any(|g| g.slot == GS::Refutation);
    req(!has_refut, || rbm("refutation_root"))?;
    req(act.schema_digest == real.state_schema_digest, || {
        rbm("schema_digest")
    })?;
    if let Some(hev) = act.handoff_judgment_id {
        v.out.metrics.edge_checks += 1;
        let cid = v.traverse(hev)?;
        let sr = subj("realization", SK::Realization, root.realization_id.0);
        let cl = &v.v.claims[&cid];
        chk_claim(hev, "activation:handoff", cl, Some(CK::Handoff), &[&sr])?;
        v.out.entry_evidence_ids.push(hev);
    }
    Ok(v.out)
}

#[cfg(test)]
mod cycle_defense_tests {
    use super::*;
    use crate::sha256::sha256;

    fn d(tag: &str) -> Digest {
        sha256(tag.as_bytes())
    }

    fn basis_and_limits() -> (TrustedBasis, GraphLimits) {
        let ck = CoreKernelId(d("cycle-core-kernel"));
        let hmac_key = b"cycle-test-hmac-key".to_vec();
        let mut oleans = BTreeMap::new();
        oleans.insert("WrelaCore".into(), d("olean-core"));
        let manifest =
            AuthenticatedConeManifest::sign(ck, vec![], TargetConeId::empty(), oleans, &hmac_key);
        let mut target_cones = BTreeMap::new();
        target_cones.insert(vec![], manifest);
        let basis = TrustedBasis {
            core_kernel_id: ck,
            runtime_id: None,
            hmac_key,
            target_cones,
            pinned_snapshots: BTreeMap::new(),
        };
        (basis, GraphLimits::default())
    }

    fn put_claim(
        store: &mut BTreeMap<Digest, Vec<u8>>,
        tag: &str,
        lim: &GraphLimits,
    ) -> (ClaimId, SubjectRef) {
        let sub = SubjectRef {
            role: "contract".into(),
            kind: SubjectKind::Contract,
            digest: d(tag),
        };
        let claim = ClaimRecord {
            proposition_version: SUPPORTED_PROPOSITION_VERSION,
            kind: ClaimKind::Refinement,
            subjects: vec![sub.clone()],
            quantified_domain_digest: d("dom"),
            observation_model_digest: d("obs"),
            assumption_digests: vec![],
            conclusion_digest: d(&format!("conc:{tag}")),
        };
        let bytes = claim.encode(lim).unwrap();
        let id = ClaimId(sha256(&bytes));
        store.insert(id.0, bytes);
        (id, sub)
    }

    fn put_ev(
        store: &mut BTreeMap<Digest, Vec<u8>>,
        ck: CoreKernelId,
        claim_id: ClaimId,
        premises: Vec<PremiseSlot>,
        tag: &str,
        lim: &GraphLimits,
    ) -> EvidenceId {
        let ev = EvidenceRecord {
            claim_id,
            rule_version: SUPPORTED_RULE_VERSION,
            lean_export_digest: d(&format!("lean:{tag}")),
            proof_dependency_digests: vec![],
            premises,
            prooflib_deps: vec![],
            tool_evidence: vec![],
            attestation: KernelAttestation {
                kernels_ok: 6,
                kernels_total: 6,
                kernel_ids: CANONICAL_KERNEL_IDS.iter().map(|s| (*s).into()).collect(),
                sandboxed: true,
                transcript_digest: d(&format!("tx:{tag}")),
            },
            core_kernel_id: ck,
            target_cone_modules: vec![],
            target_cone_id: TargetConeId::empty(),
        };
        let bytes = ev.encode(lim).unwrap();
        let id = EvidenceId(sha256(&bytes));
        store.insert(id.0, bytes);
        id
    }

    #[test]
    fn active_dfs_back_edge_detects_self_2cycle_and_deep_diamond_cycles() {
        let (basis, lim) = basis_and_limits();
        let ck = basis.core_kernel_id;
        let mut store = BTreeMap::new();
        let (c_leaf, s_leaf) = put_claim(&mut store, "leaf", &lim);
        let (c_mid, s_mid) = put_claim(&mut store, "mid", &lim);
        let (c_top, _) = put_claim(&mut store, "top", &lim);

        let leaf = put_ev(&mut store, ck, c_leaf, vec![], "leaf", &lim);
        let slot_leaf = |name: &str| PremiseSlot {
            slot_name: name.into(),
            edge_kind: EdgeKind::Refinement,
            evidence_id: leaf,
            expected_claim_kind: ClaimKind::Refinement,
            expected_subject: s_leaf.clone(),
            expected_claim_id: Some(c_leaf),
        };
        let mid_l = put_ev(&mut store, ck, c_mid, vec![slot_leaf("p0")], "mid_l", &lim);
        let mid_r = put_ev(&mut store, ck, c_mid, vec![slot_leaf("p0")], "mid_r", &lim);
        let top = put_ev(
            &mut store,
            ck,
            c_top,
            vec![
                PremiseSlot {
                    slot_name: "left".into(),
                    edge_kind: EdgeKind::Refinement,
                    evidence_id: mid_l,
                    expected_claim_kind: ClaimKind::Refinement,
                    expected_subject: s_mid.clone(),
                    expected_claim_id: Some(c_mid),
                },
                PremiseSlot {
                    slot_name: "right".into(),
                    edge_kind: EdgeKind::Refinement,
                    evidence_id: mid_r,
                    expected_claim_kind: ClaimKind::Refinement,
                    expected_subject: s_mid,
                    expected_claim_id: Some(c_mid),
                },
            ],
            "top",
            &lim,
        );

        // 1) Direct self-loop: entry node already active on DFS stack.
        let mut v_self = Validator::new(&store, lim, &basis).unwrap();
        v_self.v.ev.insert(leaf, Visit::Active);
        assert_eq!(v_self.traverse(leaf), Err(E::CycleDetected(leaf.0)));

        // 2) 2-cycle: mid_l -> leaf where leaf is already an active ancestor.
        let mut v_two = Validator::new(&store, lim, &basis).unwrap();
        v_two.v.ev.insert(leaf, Visit::Active);
        assert_eq!(v_two.traverse(mid_l), Err(E::CycleDetected(leaf.0)));

        // 3) Deep diamond cycle: top -> (mid_l, mid_r) -> leaf where leaf is active.
        let mut v_diamond = Validator::new(&store, lim, &basis).unwrap();
        v_diamond.v.ev.insert(leaf, Visit::Active);
        assert_eq!(v_diamond.traverse(top), Err(E::CycleDetected(leaf.0)));
    }
}
