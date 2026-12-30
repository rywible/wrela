//! Deterministic domain-separated binary TLV codec for Tier 0A evidence graph records (`AU-E1`).

use crate::evidence::records::{EvidenceError as E, EvidenceObject as O, LimitKind as L, *};
use crate::kernel_id::{CoreKernelId, RuntimeId, TargetConeId, validate_target_module_name};
use crate::sha256::{BehaviorId, DeployId, Digest, sha256};

type Res<T = ()> = Result<T, E>;
const fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
pub(crate) fn req(c: bool, f: impl FnOnce() -> E) -> Res {
    if c { Ok(()) } else { Err(f()) }
}
pub(crate) fn chk_lim(k: L, n: usize, cap: usize, s: Option<Digest>) -> Res {
    req(n <= cap, || E::LimitExceeded(k, cap, n, s))
}
fn ok(c: bool, m: &'static str) -> Res {
    req(c, || E::InvalidRecord(m.into()))
}
fn chk_s(s: &str, m: &'static str) -> Res {
    let v = !s.is_empty() && s.len() <= MAX_STRING_BYTES && !s.contains('\0');
    ok(v, m)
}
fn chk_by<'a, T, K: Ord>(xs: &'a [T], mf: usize, f: &'static str, k: impl Fn(&'a T) -> K) -> Res {
    chk_lim(L::Fanout, xs.len(), mf, None)?;
    let bad = xs.windows(2).any(|w| k(&w[0]) >= k(&w[1]));
    req(!bad, || E::NonCanonicalOrder(f))
}
fn chk_ord<T: Ord>(xs: &[T], mf: usize, f: &'static str) -> Res {
    chk_by(xs, mf, f, |x| x)
}
fn chk_mods(ms: &[String], cone: TargetConeId, mf: usize) -> Res {
    chk_ord(ms, mf, "target_cone_modules")?;
    for m in ms {
        chk_s(m, "target_cone_module")?;
        validate_target_module_name(m).map_err(|e| E::InvalidRecord(e.to_string()))?;
    }
    ok(ms.is_empty() == cone.is_empty(), "cone emptiness mismatch")
}
fn is_ident(s: &str) -> bool {
    let b = s.as_bytes();
    !b.is_empty()
        && b[0].is_ascii_alphabetic()
        && b.iter().all(|c| c.is_ascii_alphanumeric() || *c == b'_')
}

fn validate_plan(p: &StructuralPlan, mf: usize) -> Res {
    ok(p.worker_min >= 1 && p.worker_max >= p.worker_min, "workers")?;
    chk_ord(&p.components, mf, "structural_plan.components")?;
    let pm = p.memory_mode == MemoryMode::Private;
    match (p.kind, &p.region_contract) {
        (PlanKind::Serial, None) => {
            let s = pm && p.worker_min == 1 && p.worker_max == 1 && p.components.is_empty();
            ok(s, "serial")
        }
        (PlanKind::SharedRegions, Some(rc)) if !pm => {
            let v = rc.shared_import == "env.memory"
                && (1..=MAX_SHARED_REGION_PAGES).contains(&rc.shared_pages)
                && rc.entry_arity >= 1
                && rc.layout_fn == "matrix_balanced_host_partition"
                && rc.flags == REGION_FLAGS_CANONICAL;
            ok(v, "shared_regions")
        }
        (PlanKind::Independent | PlanKind::Partitioned | PlanKind::SplitJoin, None) => {
            ok(pm, "priv")
        }
        _ => Err(E::InvalidRecord("plan/memory_mode/region mismatch".into())),
    }
}

fn validate_object(obj: &O, l: &GraphLimits) -> Res {
    l.validate()?;
    let mf = l.max_fanout;
    match obj {
        O::Contract(c) => {
            ok(c.canonical_behavior_len >= 1, "behavior_len")?;
            chk_ord(&c.imported_semantic_closure, mf, "imported_closure")
        }
        O::Realization(r) => {
            ok(r.executable_len >= 1, "executable_len")?;
            chk_s(&r.entry_symbol, "entry_symbol")?;
            validate_plan(&r.structural_plan, mf)
        }
        O::Claim(c) => {
            ok(
                c.proposition_version >= 1 && !c.subjects.is_empty(),
                "claim",
            )?;
            c.subjects.iter().try_for_each(|s| chk_s(&s.role, "role"))?;
            chk_ord(&c.subjects, mf, "claim.subjects")?;
            chk_ord(&c.assumption_digests, mf, "claim.assumption_digests")
        }
        O::Evidence(e) => {
            let a = &e.attestation;
            let k_ok = e.rule_version >= 1
                && a.kernels_ok <= a.kernels_total
                && !a.kernel_ids.is_empty()
                && a.kernel_ids.len() == usize::from(a.kernels_total);
            ok(k_ok, "ev")?;
            chk_ord(&a.kernel_ids, 255, "attestation.kernel_ids")?;
            let id_ok = |k: &String| CANONICAL_KERNEL_IDS.binary_search(&k.as_str()).is_ok();
            ok(a.kernel_ids.iter().all(id_ok), "kernel_id")?;
            let fan = e.premises.len() + e.prooflib_deps.len() + e.tool_evidence.len();
            chk_lim(L::Fanout, fan, mf, None)?;
            chk_ord(&e.proof_dependency_digests, mf, "proof_dependency_digests")?;
            chk_by(&e.premises, mf, "premises", |p| p.slot_name.as_str())?;
            for p in &e.premises {
                chk_s(&p.slot_name, "premise.slot")?;
                chk_s(&p.expected_subject.role, "premise.role")?;
                let c = p.edge_kind != EdgeKind::ProoflibDependency
                    && (p.edge_kind as u8) == (p.expected_claim_kind as u8);
                ok(c, "edge/claim")?;
            }
            let pl = &e.prooflib_deps;
            chk_by(pl, mf, "prooflib_deps", |d| d.module_name.as_str())?;
            for d in pl {
                chk_s(&d.module_name, "prooflib.name")?;
                ok(d.module_name.split('.').all(is_ident), "prooflib.ident")?;
            }
            let tl = &e.tool_evidence;
            chk_by(tl, mf, "tool_evidence", |t| t.tool_artifact_digest)?;
            chk_mods(&e.target_cone_modules, e.target_cone_id, mf)
        }
        O::AdmissionRoot(r) => {
            ok(
                !r.goal_slots.is_empty() && !r.cost_axes.is_empty(),
                "goals/axes",
            )?;
            chk_by(&r.goal_slots, mf, "goal_slots", |g| g.slot)?;
            chk_s(&r.cost_model, "cost_model")?;
            chk_by(&r.cost_axes, mf, "cost_axes", |a| a.axis.as_str())?;
            for a in &r.cost_axes {
                chk_s(&a.axis, "cost_axis")?;
                let g1 = a.lin_num != 0 && gcd(a.lin_num, a.lin_den) == 1;
                let r_ok = a.lin_den >= 1 && (a.lin_num == 0 && a.lin_den == 1 || g1);
                ok(r_ok, "rational")?;
            }
            chk_ord(&r.unresolved_assumptions, mf, "unresolved_assumptions")?;
            chk_mods(&r.target_cone_modules, r.target_cone_id, mf)
        }
        O::Activation(a) => ok(
            a.owner_epoch >= 1 && a.snapshot_version >= 1,
            "epoch/snapshot",
        ),
    }
}

struct Enc(Vec<u8>);
struct Dec<'a>(&'a [u8], usize);
impl Enc {
    fn fld<T: Wire>(&mut self, tag: u16, val: &T) {
        let mut sub = Self(Vec::new());
        val.enc(&mut sub);
        tag.enc(self);
        (sub.0.len() as u32).enc(self);
        self.0.extend_from_slice(&sub.0);
    }
}
impl<'a> Dec<'a> {
    fn exact(&mut self, n: usize) -> Res<&'a [u8]> {
        let end = self.1.checked_add(n).filter(|&e| e <= self.0.len());
        let end = end.ok_or_else(|| E::MalformedEncoding("truncated".into()))?;
        let s = &self.0[self.1..end];
        self.1 = end;
        Ok(s)
    }
    fn finish(&self, ctx: &'static str) -> Res {
        let rem = self.0.len() - self.1;
        req(rem == 0, || E::TrailingBytes(ctx, rem))
    }
}

trait Wire: Sized {
    fn enc(&self, e: &mut Enc);
    fn dec(d: &mut Dec<'_>, mf: usize) -> Res<Self>;
}
macro_rules! wire_int { ($($t:ty : $n:expr);+) => {$(impl Wire for $t { fn enc(&self, e: &mut Enc) { e.0.extend_from_slice(&self.to_be_bytes()); } fn dec(d: &mut Dec<'_>, _: usize) -> Res<Self> { Ok(Self::from_be_bytes(d.exact($n)?.try_into().unwrap())) } })+}; }
macro_rules! wire_u8 { ($($t:ty);+) => {$(impl Wire for $t { fn enc(&self, e: &mut Enc) { (*self as u8).enc(e); } fn dec(d: &mut Dec<'_>, mf: usize) -> Res<Self> { Self::from_u8(u8::dec(d, mf)?) } })+}; }
macro_rules! wire_dig { ($($t:ty);+) => {$(impl Wire for $t { fn enc(&self, e: &mut Enc) { self.0.enc(e); } fn dec(d: &mut Dec<'_>, mf: usize) -> Res<Self> { Ok(Self(Digest::dec(d, mf)?)) } })+}; }
macro_rules! wire_struct { ($($t:ident $(@ $cap:literal)? { $($f:ident : $ty:ty),+ });+ $(;)?) => {$(impl Wire for $t { fn enc(&self, e: &mut Enc) { $(self.$f.enc(e);)+ } fn dec(d: &mut Dec<'_>, mf: usize) -> Res<Self> { let lim = [$($cap,)? mf][0]; Ok(Self { $($f: <$ty as Wire>::dec(d, lim)?,)+ }) } })+}; }
macro_rules! tlv_record { ($($t:ident ($n:expr) { $($tag:expr => $f:ident : $ty:ty),+ });+ $(;)?) => {$(impl $t { fn enc_tlv(&self, e: &mut Enc) { ($n as u16).enc(e); $(e.fld($tag, &self.$f);)+ } fn dec_tlv(d: &mut Dec<'_>, mf: usize) -> Res<Self> { let f = read_tlv_fields(d, $n, mf)?; Ok(Self { $($f: fld::<$ty>(f[$tag - 1], mf)?,)+ }) } })+}; }

wire_int!(u8: 1; u16: 2; u32: 4; u64: 8);
wire_u8!(PlanKind; MemoryMode; ComponentRole; ClaimKind; SubjectKind; EdgeKind; ToolKind; GoalSlot);
wire_dig!(BehaviorId; DeployId; CoreKernelId; TargetConeId; RuntimeId; ContractId; RealizationId; ClaimId; EvidenceId; AdmissionRootId; ActivationId);
impl Wire for bool {
    fn enc(&self, e: &mut Enc) {
        u8::from(*self).enc(e);
    }
    fn dec(d: &mut Dec<'_>, mf: usize) -> Res<Self> {
        match u8::dec(d, mf)? {
            0 => Ok(false),
            1 => Ok(true),
            b => Err(E::MalformedEncoding(format!("bool {b}"))),
        }
    }
}
impl Wire for Digest {
    fn enc(&self, e: &mut Enc) {
        e.0.extend_from_slice(self.as_bytes());
    }
    fn dec(d: &mut Dec<'_>, _: usize) -> Res<Self> {
        Ok(Digest(d.exact(32)?.try_into().unwrap()))
    }
}
impl Wire for String {
    fn enc(&self, e: &mut Enc) {
        (self.len() as u32).enc(e);
        e.0.extend_from_slice(self.as_bytes());
    }
    fn dec(d: &mut Dec<'_>, mf: usize) -> Res<Self> {
        let n = u32::dec(d, mf)? as usize;
        req(n <= MAX_STRING_BYTES, || {
            E::MalformedEncoding("str len".into())
        })?;
        let raw = d.exact(n)?;
        std::str::from_utf8(raw)
            .map(str::to_owned)
            .map_err(|_| E::MalformedEncoding("UTF-8".into()))
    }
}
impl<T: Wire> Wire for Option<T> {
    fn enc(&self, e: &mut Enc) {
        if let Some(v) = self {
            1u8.enc(e);
            v.enc(e);
        } else {
            0u8.enc(e);
        }
    }
    fn dec(d: &mut Dec<'_>, mf: usize) -> Res<Self> {
        match u8::dec(d, mf)? {
            0 => Ok(None),
            1 => Ok(Some(T::dec(d, mf)?)),
            b => Err(E::MalformedEncoding(format!("opt {b}"))),
        }
    }
}
impl<T: Wire> Wire for Vec<T> {
    fn enc(&self, e: &mut Enc) {
        (self.len() as u32).enc(e);
        self.iter().for_each(|x| x.enc(e));
    }
    fn dec(d: &mut Dec<'_>, mf: usize) -> Res<Self> {
        let n = u32::dec(d, mf)? as usize;
        chk_lim(L::Fanout, n, mf, None)?;
        (0..n).map(|_| T::dec(d, mf)).collect()
    }
}
wire_struct!(
    ComponentRealizationRef { role: ComponentRole, realization_id: RealizationId };
    RegionContract { shared_import: String, shared_pages: u32, entry_arity: u32, layout_fn: String, flags: u8 };
    StructuralPlan { kind: PlanKind, memory_mode: MemoryMode, worker_min: u32, worker_max: u32, components: Vec<ComponentRealizationRef>, ownership_contract_digest: Digest, region_contract: Option<RegionContract> };
    SubjectRef { role: String, kind: SubjectKind, digest: Digest };
    PremiseSlot { slot_name: String, edge_kind: EdgeKind, evidence_id: EvidenceId, expected_claim_kind: ClaimKind, expected_subject: SubjectRef, expected_claim_id: Option<ClaimId> };
    ProoflibDepRef { module_name: String, module_digest: Digest, evidence_id: EvidenceId };
    ToolEvidenceRef { tool_kind: ToolKind, tool_artifact_digest: Digest, evidence_id: EvidenceId };
    KernelAttestation @ 255 { kernels_ok: u8, kernels_total: u8, kernel_ids: Vec<String>, sandboxed: bool, transcript_digest: Digest };
    GoalBinding { slot: GoalSlot, evidence_id: EvidenceId };
    CostAxisBound { axis: String, lin_num: u64, lin_den: u64, log_mul: u64, quad_mul: u64, const_val: u64 };
);
tlv_record!(
    ContractRecord (8) { 1 => behavior_id: BehaviorId, 2 => canonical_behavior_digest: Digest, 3 => canonical_behavior_len: u64, 4 => defaults_digest: Digest, 5 => imported_semantic_closure: Vec<Digest>, 6 => environment_semantics_digest: Digest, 7 => interaction_semantics_digest: Digest, 8 => release_semantics_digest: Digest };
    RealizationRecord (8) { 1 => executable_digest: Digest, 2 => executable_len: u64, 3 => target_descriptor_digest: Digest, 4 => entry_symbol: String, 5 => entry_offset: u64, 6 => external_schema_digest: Digest, 7 => state_schema_digest: Digest, 8 => structural_plan: StructuralPlan };
    ClaimRecord (7) { 1 => proposition_version: u16, 2 => kind: ClaimKind, 3 => subjects: Vec<SubjectRef>, 4 => quantified_domain_digest: Digest, 5 => observation_model_digest: Digest, 6 => assumption_digests: Vec<Digest>, 7 => conclusion_digest: Digest };
    EvidenceRecord (11) { 1 => claim_id: ClaimId, 2 => rule_version: u16, 3 => lean_export_digest: Digest, 4 => proof_dependency_digests: Vec<Digest>, 5 => premises: Vec<PremiseSlot>, 6 => prooflib_deps: Vec<ProoflibDepRef>, 7 => tool_evidence: Vec<ToolEvidenceRef>, 8 => attestation: KernelAttestation, 9 => core_kernel_id: CoreKernelId, 10 => target_cone_modules: Vec<String>, 11 => target_cone_id: TargetConeId };
    AdmissionRootRecord (13) { 1 => source_digest: Digest, 2 => contract_id: ContractId, 3 => deploy_id: DeployId, 4 => target_descriptor_digest: Digest, 5 => structural_plan_digest: Digest, 6 => realization_id: RealizationId, 7 => goal_slots: Vec<GoalBinding>, 8 => core_kernel_id: CoreKernelId, 9 => target_cone_modules: Vec<String>, 10 => target_cone_id: TargetConeId, 11 => cost_model: String, 12 => cost_axes: Vec<CostAxisBound>, 13 => unresolved_assumptions: Vec<Digest> };
    ActivationRecord (11) { 1 => admission_root_id: AdmissionRootId, 2 => parent_activation_id: Option<ActivationId>, 3 => host_engine_digest: Digest, 4 => runtime_id: RuntimeId, 5 => accepted_residual_policy_digest: Digest, 6 => capability_scope_digest: Digest, 7 => handoff_judgment_id: Option<EvidenceId>, 8 => schema_digest: Digest, 9 => owner_epoch: u64, 10 => sequence: u64, 11 => snapshot_version: u64 };
);

pub(crate) fn encode_structural_plan(plan: &StructuralPlan, l: &GraphLimits) -> Res<Vec<u8>> {
    l.validate()?;
    validate_plan(plan, l.max_fanout)?;
    let mut e = Enc(Vec::new());
    plan.enc(&mut e);
    chk_lim(L::RecordBytes, e.0.len(), l.max_record_bytes, None)?;
    Ok(e.0)
}
pub fn encode_object(obj: &O, l: &GraphLimits) -> Result<Vec<u8>, E> {
    validate_object(obj, l)?;
    let k = obj.kind();
    let mut e = Enc(EVIDENCE_TLV_MAGIC.to_vec());
    EVIDENCE_TLV_VERSION.enc(&mut e);
    (k as u8).enc(&mut e);
    k.domain().to_owned().enc(&mut e);
    match obj {
        O::Contract(v) => v.enc_tlv(&mut e),
        O::Realization(v) => v.enc_tlv(&mut e),
        O::Claim(v) => v.enc_tlv(&mut e),
        O::Evidence(v) => v.enc_tlv(&mut e),
        O::AdmissionRoot(v) => v.enc_tlv(&mut e),
        O::Activation(v) => v.enc_tlv(&mut e),
    }
    chk_lim(L::RecordBytes, e.0.len(), l.max_record_bytes, None)?;
    Ok(e.0)
}
fn read_tlv_fields<'a>(d: &mut Dec<'a>, expected: u16, mf: usize) -> Res<Vec<&'a [u8]>> {
    let (n, mut fields, mut prev) = (u16::dec(d, mf)?, vec![None; expected as usize], 0u16);
    for _ in 0..n {
        let (tag, len) = (u16::dec(d, mf)?, u32::dec(d, mf)? as usize);
        let payload = d.exact(len)?;
        req((1..=expected).contains(&tag), || E::UnknownField(tag))?;
        let slot = &mut fields[(tag - 1) as usize];
        req(slot.is_none(), || E::DuplicateField(tag))?;
        req(tag >= prev, || E::NonCanonicalFieldOrder(prev, tag))?;
        prev = tag;
        *slot = Some(payload);
    }
    d.finish("record")?;
    let mut out = Vec::with_capacity(expected as usize);
    for (i, v) in fields.into_iter().enumerate() {
        out.push(v.ok_or(E::MissingField(i as u16 + 1))?);
    }
    Ok(out)
}
fn fld<T: Wire>(bytes: &[u8], mf: usize) -> Res<T> {
    let mut d = Dec(bytes, 0);
    let v = T::dec(&mut d, mf)?;
    d.finish("field")?;
    Ok(v)
}
pub fn decode_object(bytes: &[u8], l: &GraphLimits) -> Result<O, E> {
    l.validate()?;
    chk_lim(L::RecordBytes, bytes.len(), l.max_record_bytes, None)?;
    let (mf, mut d) = (l.max_fanout, Dec(bytes, 0));
    let m_ok = d.exact(EVIDENCE_TLV_MAGIC.len())? == EVIDENCE_TLV_MAGIC;
    req(m_ok, || E::MalformedEncoding("bad magic".into()))?;
    let (ver, ev) = (u16::dec(&mut d, mf)?, EVIDENCE_TLV_VERSION);
    req(ver == ev, || E::UnsupportedVersion(ev, ver))?;
    let rk = u8::dec(&mut d, mf)?;
    let k = RecordKind::from_u8(rk).map_err(|_| E::UnknownRecordKind(rk))?;
    let dom = String::dec(&mut d, mf)?;
    req(dom == k.domain(), || E::DomainMismatch(k.domain(), dom))?;
    let obj = match k {
        RecordKind::Contract => O::Contract(ContractRecord::dec_tlv(&mut d, mf)?),
        RecordKind::Realization => O::Realization(RealizationRecord::dec_tlv(&mut d, mf)?),
        RecordKind::Claim => O::Claim(ClaimRecord::dec_tlv(&mut d, mf)?),
        RecordKind::Evidence => O::Evidence(EvidenceRecord::dec_tlv(&mut d, mf)?),
        RecordKind::AdmissionRoot => O::AdmissionRoot(AdmissionRootRecord::dec_tlv(&mut d, mf)?),
        RecordKind::Activation => O::Activation(ActivationRecord::dec_tlv(&mut d, mf)?),
    };
    validate_object(&obj, l)?;
    Ok(obj)
}
pub fn verify_and_decode_object(id: Digest, k: RecordKind, b: &[u8], l: &GraphLimits) -> Res<O> {
    l.validate()?;
    chk_lim(L::RecordBytes, b.len(), l.max_record_bytes, Some(id))?;
    let actual = sha256(b);
    req(actual == id, || E::DigestMismatch(id, actual))?;
    let obj = decode_object(b, l)?;
    req(obj.kind() == k, || E::RecordKindMismatch(k, obj.kind()))?;
    Ok(obj)
}
