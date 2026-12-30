//! Tier 0A explicit bootstrap provenance and checker-to-source binding (`AU-T3`).
use crate::cas::CostBound;
use crate::kernel_id::{CoreKernelId, TargetConeId};
use crate::sha256::{BehaviorId, DeployId, Digest, Hasher};
use std::collections::{BTreeMap, BTreeSet};
pub const BOOTSTRAP_CHAIN_DOMAIN: &str = "wrela.bootstrap.chain_root";
pub const GRAMMAR_EPOCH_DOMAIN: &str = "wrela.bootstrap.grammar_epoch";
pub const DEPLOY_TOKENS_DOMAIN: &str = "wrela.bootstrap.deploy_tokens";
macro_rules! bs {
    (req $($c:expr => $e:expr);+ $(;)?) => { $(if !($c) { return Err($e); })+ };
    (feed $h:expr; $($b:expr),+; lp $($s:expr),+; vec $($xs:expr),+; opt $o:expr) => { $($h.update($b);)+ $($h.update_len_prefixed($s);)+ $($h.update(&($xs.len() as u64).to_le_bytes()); $xs.iter().for_each(|s| $h.update_len_prefixed(s.as_bytes()));)+ if let Some(c) = $o { $h.update(c.as_bytes()); } };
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
pub fn domain_digest(domain: &str, parts: &[&[u8]]) -> Digest {
    let mut h = Hasher::new();
    h.update_domain(domain);
    parts.iter().for_each(|p| h.update_len_prefixed(p));
    h.finalize()
}
fn visit<'a>(id: &'a str, by: &Map<'a>, st: &mut Dfs<'a>) -> Result<(), BootstrapError> {
    if st.0.contains(id) {
        return Ok(());
    }
    bs!(req !st.1.contains(&id) => { let p = st.1.iter().position(|&s| s == id).unwrap_or(0); if st.1[p..].iter().any(|&s| by[s].kind == BootstrapStepKind::CheckerBinary) { BootstrapError::CheckerSelfDependency(id.into()) } else { BootstrapError::CycleDetected(id.into()) } });
    st.1.push(id);
    for p in &by[id].parent_step_ids {
        bs!(req by.contains_key(p.as_str()) => BootstrapError::MissingIntermediate(format!("{id}->{p}")));
        visit(p, by, st)?;
    }
    st.1.pop();
    st.0.insert(id);
    st.2.push(id.into());
    Ok(())
}
fn check(
    c: &BootstrapProvenanceChain,
    t: &TrustContext,
    bind: Option<(&CheckerSourceBinding, SourceTokens)>,
) -> BootstrapResult {
    use {BootstrapError::*, BootstrapStepKind::*};
    let (k0, g0) = (t.core_kernel_id, t.grammar_epoch_digest);
    let (root, z) = (c.root_step_id.as_str(), Digest([0; 32]));
    let (mut by, mut st) = (Map::new(), Dfs::default());
    let ok_c = |tc, d| d != z && t.authenticated_olean_manifests.get(&tc) == Some(&d);
    for n in &c.nodes {
        let (s, tc) = (n.step_id.as_str(), n.target_cone_id);
        bs!(req !s.is_empty() && n.artifact_sha256 != z && n.cost_bound.is_valid() && (n.kind == InitialTrustedBasis) == n.parent_step_ids.is_empty() && (n.kind != CheckerBinary || (n.executable_bytes > 0 && n.executable_bytes >= n.executable_words.saturating_mul(4))) => InvalidBootstrap(s.into()); n.core_kernel_id == k0 => CoreKernelIdMismatch(s.into()); n.grammar_epoch_digest == g0 => GrammarEpochMismatch(s.into()); ok_c(tc, n.olean_manifest_digest) => UnauthenticatedTargetCache(s.into(), tc); by.insert(s, n).is_none() => InvalidBootstrap(s.into()));
    }
    bs!(req !c.nodes.is_empty() => InvalidBootstrap("empty".into()); by.contains_key(root) => MissingIntermediate(format!("<root>->{root}")));
    by.keys().try_for_each(|&id| visit(id, &by, &mut st))?;
    let (mut ancs, mut cones, mut mods) = (BTreeMap::new(), BTreeSet::new(), BTreeSet::new());
    let (mut rv64, mut h) = (false, Hasher::new());
    h.update_domain(BOOTSTRAP_CHAIN_DOMAIN);
    h.update_len_prefixed(root.as_bytes());
    for id in &st.2 {
        let (n, ps) = (by[id.as_str()], &by[id.as_str()].parent_step_ids);
        let mut a: BTreeSet<&str> = ps.iter().map(String::as_str).collect();
        ps.iter().for_each(|p| a.extend(&ancs[p.as_str()]));
        bs!(req n.kind != CheckerBinary || [InitialTrustedBasis, GrammarEpoch, HelperProoflib, VmAndSemantics].iter().all(|&rk| a.iter().any(|&s| by[s].kind == rk)) => MissingIntermediate(id.clone()); n.kind != CheckerBinary || (n.certified_by_receipt != Some(n.artifact_sha256) && !a.iter().any(|&s| by[s].kind == SourceEvidenceConsumer || (by[s].kind == CheckerBinary && by[s].artifact_sha256 == n.artifact_sha256))) => CheckerSelfDependency(id.clone()));
        rv64 |= matches!(n.kind, VmAndSemantics | CheckerBinary) && n.target_cone_id.is_empty();
        cones.insert(n.target_cone_id);
        mods.extend(n.target_modules.iter().cloned());
        bs!(feed h; &[n.kind as u8, u8::from(n.certified_by_receipt.is_some())], n.artifact_sha256.as_bytes(), n.core_kernel_id.0.as_bytes(), n.target_cone_id.0.as_bytes(), n.grammar_epoch_digest.as_bytes(), n.olean_manifest_digest.as_bytes(), &n.executable_words.to_le_bytes(), &n.executable_bytes.to_le_bytes(); lp n.step_id.as_bytes(), n.cost_bound.to_csv().as_bytes(); vec n.parent_step_ids, n.target_modules; opt n.certified_by_receipt);
        ancs.insert(n.step_id.as_str(), a);
    }
    let cr = h.finalize();
    if let Some((b, exp)) = bind {
        let (cs, ct) = (b.checker_step_id.as_str(), b.consumer_target_cone_id);
        bs!(req b.chain_root_digest == cr && by.get(cs).is_some_and(|n| n.kind == CheckerBinary) && (cs == root || ancs[root].contains(cs)) && b.checker_receipt_digest != z && b.consumer_receipt_digest != z => InvalidBootstrap(cs.into()); b.core_kernel_id == k0 => CoreKernelIdMismatch(cs.into()); b.grammar_epoch_digest == g0 => GrammarEpochMismatch(cs.into()); b.checker_receipt_digest != b.consumer_receipt_digest && !std::iter::once(cs).chain(ancs[cs].iter().copied()).any(|i| by[i].certified_by_receipt == Some(b.checker_receipt_digest) || by[i].artifact_sha256 == b.checker_receipt_digest) => CheckerSelfDependency(cs.into()); b.source_tokens.0 != z && b.source_tokens.3 != z && b.source_tokens == exp => DeployTokenMismatch(cs.into()); ok_c(ct, b.consumer_olean_manifest_digest) => UnauthenticatedTargetCache("consumer".into(), ct));
        cones.insert(ct);
        mods.extend(b.consumer_modules.iter().cloned());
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
