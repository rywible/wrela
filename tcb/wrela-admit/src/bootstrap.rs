//! Tier 0A explicit bootstrap provenance and checker-to-source binding (`AU-T3`).
use crate::cas::{AdmissionReceipt, CostBound, MIN_PARANOID_KERNELS, ReceiptKind};
use crate::kernel_id::{CoreKernelId, TargetConeId, validate_target_module_name};
use crate::sha256::{BehaviorId, DeployId, Digest, Hasher};
use std::collections::{BTreeMap, BTreeSet};
pub const BOOTSTRAP_CHAIN_DOMAIN: &str = "wrela.bootstrap.chain_root";
pub const GRAMMAR_EPOCH_DOMAIN: &str = "wrela.bootstrap.grammar_epoch";
pub const DEPLOY_TOKENS_DOMAIN: &str = "wrela.bootstrap.deploy_tokens";
macro_rules! bs {
    (req $($c:expr => $e:expr);+ $(;)?) => { $(if !($c) { return Err($e); })+ };
    (set $xs:expr) => { $xs.iter().map(String::as_str).collect::<BTreeSet<_>>() };
    (hdr $r:expr, $n:expr) => {{ let mut h = Hasher::new(); h.update_domain(BOOTSTRAP_CHAIN_DOMAIN); h.update_len_prefixed($r.as_bytes()); h.update(&[0x02]); h.update(&($n as u64).to_le_bytes()); h }};
    (feed $h:expr; $($b:expr),+; lp $($s:expr),+; set $($xs:expr),+; opt $o:expr) => { $($h.update($b);)+ $($h.update_len_prefixed($s);)+ $($h.update(&($xs.len() as u64).to_le_bytes()); for s in $xs { $h.update_len_prefixed(s.as_bytes()); })+ if let Some(c) = $o { $h.update(c.as_bytes()); } };
    (cone $w:expr, $tc:expr, $m:expr, $mf:expr, $t:expr) => {{ let ms = bs!(set $m); bs!(req ms.len() == $m.len() && $tc.is_empty() == ms.is_empty() && ms.iter().all(|x| validate_target_module_name(x).is_ok()) => BootstrapError::InvalidBootstrap($w.into()); $mf != Digest([0; 32]) && $t.authenticated_olean_manifests.get(&$tc) == Some(&$mf) && ($tc.is_empty() || $t.authenticated_target_cones.get(&$tc).is_some_and(|am| am.len() == ms.len() && am.iter().all(|x| ms.contains(x.as_str())))) => BootstrapError::UnauthenticatedTargetCache($w.into(), $tc)); ms }};
    (rcpts $b:expr, $t:expr, $k0:expr, $cs:expr) => {{ let chk = |d: Digest| -> Result<&AdmissionReceipt, BootstrapError> { let Some(r) = $t.authenticated_receipts.get(&d) else { return Err(BootstrapError::InvalidBootstrap($cs.into())); }; bs!(req d != Digest([0; 32]) && r.receipt_id == d && r.body.receipt_id() == d && r.body.validate_for_admission().is_ok() && r.body.sandboxed && r.body.kernels_ok >= MIN_PARANOID_KERNELS as u64 && r.body.kernels_ok == r.body.kernels_total && bs!(set r.body.kernel_names).len() as u64 == r.body.kernels_ok => BootstrapError::InvalidBootstrap($cs.into()); r.body.core_kernel_id == $k0 => BootstrapError::CoreKernelIdMismatch($cs.into())); Ok(r) }; (chk($b.checker_receipt_digest)?, chk($b.consumer_receipt_digest)?) }};
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BootstrapStepKind {
    InitialTrustedBasis = 1,
    GrammarEpoch = 2,
    HelperProoflib = 3,
    VmAndSemantics = 4,
    CheckerBinary = 5,
    SourceEvidenceConsumer = 6,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BootstrapNode {
    pub step_id: String,
    pub kind: BootstrapStepKind,
    pub parent_step_ids: Vec<String>,
    pub artifact_sha256: Digest,
    pub core_kernel_id: CoreKernelId,
    pub target_cone_id: TargetConeId,
    pub target_modules: Vec<String>,
    pub grammar_epoch_digest: Digest,
    pub olean_manifest_digest: Digest,
    pub cost_bound: CostBound,
    pub executable_words: u64,
    pub executable_bytes: u64,
    pub certified_by_receipt: Option<Digest>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BootstrapProvenanceChain {
    pub root_step_id: String,
    pub nodes: Vec<BootstrapNode>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TrustContext {
    pub core_kernel_id: CoreKernelId,
    pub grammar_epoch_digest: Digest,
    pub authenticated_olean_manifests: BTreeMap<TargetConeId, Digest>,
    pub authenticated_target_cones: BTreeMap<TargetConeId, BTreeSet<String>>,
    pub authenticated_receipts: BTreeMap<Digest, AdmissionReceipt>,
}
pub type SourceTokens = (Digest, BehaviorId, DeployId, Digest);
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckerSourceBinding {
    pub chain_root_digest: Digest,
    pub checker_step_id: String,
    pub checker_receipt_digest: Digest,
    pub consumer_receipt_digest: Digest,
    pub source_tokens: SourceTokens,
    pub core_kernel_id: CoreKernelId,
    pub grammar_epoch_digest: Digest,
    pub consumer_target_cone_id: TargetConeId,
    pub consumer_modules: Vec<String>,
    pub consumer_olean_manifest_digest: Digest,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TrustedConeClosure {
    pub chain_root_digest: Digest,
    pub core_kernel_id: CoreKernelId,
    pub target_cones: BTreeSet<TargetConeId>,
    pub target_modules: BTreeSet<String>,
    pub topological_order: Vec<String>,
    pub rv64_bootstrap_provenance: bool,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BootstrapError {
    InvalidBootstrap(String),
    MissingIntermediate(String),
    CycleDetected(String),
    CheckerSelfDependency(String),
    CoreKernelIdMismatch(String),
    GrammarEpochMismatch(String),
    UnauthenticatedTargetCache(String, TargetConeId),
    DeployTokenMismatch(String),
}
impl std::fmt::Display for BootstrapError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(self, f)
    }
}
impl std::error::Error for BootstrapError {}
pub type BootstrapResult = Result<TrustedConeClosure, BootstrapError>;
type Map<'a> = BTreeMap<&'a str, &'a BootstrapNode>;
type Dfs<'a> = (BTreeSet<&'a str>, Vec<&'a str>, Vec<String>);
type Bind<'a> = Option<(&'a CheckerSourceBinding, SourceTokens)>;
pub fn domain_digest(domain: &str, parts: &[&[u8]]) -> Digest {
    let mut h = Hasher::new();
    h.update_domain(domain);
    parts.iter().for_each(|p| h.update_len_prefixed(p));
    h.finalize()
}
fn visit<'a>(id: &'a str, by: &Map<'a>, st: &mut Dfs<'a>) -> Result<(), BootstrapError> {
    if !st.0.contains(id) {
        bs!(req !st.1.contains(&id) => { let p = st.1.iter().position(|&s| s == id).unwrap_or(0); if st.1[p..].iter().any(|&s| by[s].kind == BootstrapStepKind::CheckerBinary) { BootstrapError::CheckerSelfDependency(id.into()) } else { BootstrapError::CycleDetected(id.into()) } });
        st.1.push(id);
        for p in bs!(set by[id].parent_step_ids) {
            bs!(req by.contains_key(p) => BootstrapError::MissingIntermediate(format!("{id}->{p}")));
            visit(p, by, st)?;
            bs!(req (by[p].kind as u8) < (by[id].kind as u8) => if by[id].kind == BootstrapStepKind::CheckerBinary && by[p].kind == BootstrapStepKind::SourceEvidenceConsumer { BootstrapError::CheckerSelfDependency(format!("{id}->{p}")) } else { BootstrapError::InvalidBootstrap(format!("{id}->{p}")) });
        }
        st.1.pop();
        st.0.insert(id);
        st.2.push(id.into());
    }
    Ok(())
}
fn check(c: &BootstrapProvenanceChain, t: &TrustContext, bind: Bind<'_>) -> BootstrapResult {
    use {BootstrapError::*, BootstrapStepKind::*};
    let (k0, g0) = (t.core_kernel_id, t.grammar_epoch_digest);
    let (root, z) = (c.root_step_id.as_str(), Digest([0; 32]));
    let (mut by, mut st) = (Map::new(), Dfs::default());
    bs!(req k0.0 != z && g0 != z && !c.nodes.is_empty() => InvalidBootstrap("empty".into()));
    for n in &c.nodes {
        let s = n.step_id.as_str();
        bs!(req !s.is_empty() && n.artifact_sha256 != z && n.certified_by_receipt != Some(z) && n.cost_bound.is_valid() && bs!(set n.parent_step_ids).len() == n.parent_step_ids.len() && (n.kind == InitialTrustedBasis) == n.parent_step_ids.is_empty() && (n.kind != CheckerBinary || n.executable_words > 0 && n.executable_words.checked_mul(4).is_some_and(|w| n.executable_bytes >= w)) => InvalidBootstrap(s.into()); n.core_kernel_id == k0 => CoreKernelIdMismatch(s.into()); n.grammar_epoch_digest == g0 => GrammarEpochMismatch(s.into()); by.insert(s, n).is_none() => InvalidBootstrap(s.into()));
        let _ = bs!(cone s, n.target_cone_id, n.target_modules, n.olean_manifest_digest, t);
    }
    bs!(req by.contains_key(root) => MissingIntermediate(format!("<root>->{root}")); matches!(by[root].kind, CheckerBinary | SourceEvidenceConsumer) => InvalidBootstrap(root.into()));
    visit(root, &by, &mut st)?;
    bs!(req st.0.len() == by.len() => InvalidBootstrap("unreachable".into()));
    let (mut ancs, mut cones, mut mods) = (BTreeMap::new(), BTreeSet::new(), BTreeSet::new());
    let (mut rv64, mut h) = (false, bs!(hdr root, st.2.len()));
    for id in &st.2 {
        let n = by[id.as_str()];
        let (ps, ms) = (bs!(set n.parent_step_ids), bs!(set n.target_modules));
        let mut a = ps.clone();
        ps.iter().for_each(|p| a.extend(&ancs[p]));
        bs!(req n.kind != CheckerBinary || [InitialTrustedBasis, GrammarEpoch, HelperProoflib, VmAndSemantics].iter().all(|&rk| a.iter().any(|&s| by[s].kind == rk)) => MissingIntermediate(id.clone()); n.kind != CheckerBinary || (n.certified_by_receipt != Some(n.artifact_sha256) && !a.iter().any(|&s| by[s].kind == SourceEvidenceConsumer || (by[s].kind == CheckerBinary && by[s].artifact_sha256 == n.artifact_sha256))) => CheckerSelfDependency(id.clone()));
        rv64 |= matches!(n.kind, VmAndSemantics | CheckerBinary) && n.target_cone_id.is_empty();
        cones.insert(n.target_cone_id);
        mods.extend(ms.iter().map(|&m| m.to_owned()));
        bs!(feed h; &[n.kind as u8, u8::from(n.certified_by_receipt.is_some())], n.artifact_sha256.as_bytes(), n.core_kernel_id.0.as_bytes(), n.target_cone_id.0.as_bytes(), n.grammar_epoch_digest.as_bytes(), n.olean_manifest_digest.as_bytes(), &n.executable_words.to_le_bytes(), &n.executable_bytes.to_le_bytes(); lp n.step_id.as_bytes(), n.cost_bound.to_csv().as_bytes(); set &ps, &ms; opt n.certified_by_receipt);
        ancs.insert(n.step_id.as_str(), a);
    }
    bs!(req by[root].kind != SourceEvidenceConsumer || ancs[root].iter().any(|&s| by[s].kind == CheckerBinary) => MissingIntermediate(root.into()));
    let cr = h.finalize();
    if let Some((b, exp)) = bind {
        let (cs, ct) = (b.checker_step_id.as_str(), b.consumer_target_cone_id);
        let cm = bs!(cone "consumer", ct, b.consumer_modules, b.consumer_olean_manifest_digest, t);
        bs!(req by.contains_key(cs) => InvalidBootstrap(cs.into()); b.core_kernel_id == k0 => CoreKernelIdMismatch(cs.into()); b.grammar_epoch_digest == g0 => GrammarEpochMismatch(cs.into()); b.source_tokens.0 != z && b.source_tokens.1.0 != z && b.source_tokens.2.0 != z && b.source_tokens.3 != z && b.source_tokens == exp => DeployTokenMismatch(cs.into()); b.checker_receipt_digest != z && b.consumer_receipt_digest != z => InvalidBootstrap(cs.into()); b.checker_receipt_digest != b.consumer_receipt_digest && !std::iter::once(cs).chain(ancs[cs].iter().copied()).any(|i| [b.checker_receipt_digest, b.consumer_receipt_digest].into_iter().any(|d| by[i].certified_by_receipt == Some(d) || by[i].artifact_sha256 == d)) => CheckerSelfDependency(cs.into()));
        let (cn, (rc, ra)) = (by[cs], bs!(rcpts b, t, k0, cs));
        bs!(req b.chain_root_digest == cr && cn.kind == CheckerBinary && (cs == root || ancs[root].contains(cs)) && rc.body.kind == ReceiptKind::CheckerAdmission && rc.body.artifact_sha256 == cn.artifact_sha256 && rc.body.artifact_len == cn.executable_bytes && rc.body.target_cone_id == cn.target_cone_id && rc.body.target_modules.len() == cn.target_modules.len() && bs!(set rc.body.target_modules) == bs!(set cn.target_modules) && rc.body.cost_bound == cn.cost_bound && ra.body.kind == ReceiptKind::AppAdmission && ra.body.target_cone_id == ct && ra.body.target_modules.len() == cm.len() && bs!(set ra.body.target_modules) == cm => InvalidBootstrap(cs.into()); ra.body.behavior_id == Some(b.source_tokens.1) && ra.body.deploy_id == Some(b.source_tokens.2) && ra.body.spec_digest.is_none_or(|d| d == b.source_tokens.0) => DeployTokenMismatch(cs.into()));
        cones.insert(ct);
        mods.extend(cm.into_iter().map(str::to_owned));
    }
    Ok(TrustedConeClosure {
        chain_root_digest: cr,
        core_kernel_id: k0,
        target_cones: cones,
        target_modules: mods,
        topological_order: st.2,
        rv64_bootstrap_provenance: rv64,
    })
}
pub fn validate_bootstrap_chain(c: &BootstrapProvenanceChain, t: &TrustContext) -> BootstrapResult {
    check(c, t, None)
}
pub fn validate_checker_source_binding(
    c: &BootstrapProvenanceChain,
    b: &CheckerSourceBinding,
    t: &TrustContext,
    e: SourceTokens,
) -> BootstrapResult {
    check(c, t, Some((b, e)))
}
