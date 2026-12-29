use std::collections::{HashMap, HashSet};
use std::fmt::Write;
use std::path::PathBuf;

use crate::ast::{
    AssumeClause, BinOp, BudgetClause, BudgetDim, BudgetExprAst, BudgetTerm, ChannelMode,
    ChunkStmt, ComposeEnsureClause, ComposeSpec, CrnSpec, DeadlineClause, DefDecl, DefaultKind,
    DefaultsBlock, DeployBlock, DeployMetricValue, DimExpr, Durability, EntropyDecl, EnumDecl,
    Expr, ExternPortDecl, FaultModel, HandlerStmt, HyperBody, HyperClause, HyperpropertyBlock,
    InductiveDecl, LValue, LValueSegment, MachineSpec, NetworkModel, OnHandler, ParamDecl,
    PickTiePolicy, ProtocolBlock, PureSpec, PureTiePolicy, RelateSpec, ReplyKind, Secrecy, Spanned,
    SpecError, SpecFile, StateDecl, StreamSpec, StructDecl, TargetClause, TargetOpt,
    TargetOptValue, TopItem, TypeExpr, UseVocabDecl, VocabBlock, VocabItem, WithinStepsBound,
};
use crate::checker::{
    BudgetExpr, DeployBudgetSpec, DeployTelemetryConfig, EffectMeta, ExtendedSpecKind,
    ExtendedSpecMeta, ExternPortMeta, HandlerMeta, LoweredExtendedSpec, LoweredSpec,
    StateFieldMeta, gcd_u128,
};
use crate::lean_emit::{
    CostBound, emit_challenge_lean, emit_ext_challenge_lean, emit_ext_deploy_budget_lean,
    emit_ext_refute_challenge_lean, emit_ext_spec_lean, emit_wrela_spec_lean,
    encode_behavior_wire_tlv_with_vocabs, encode_deploy_wire,
};
use crate::sha256::{BehaviorId, DeployId, Hasher};
use crate::vocab::resolve_vocabs_for_file;

const BEHAVIOR_DOMAIN_TAG: &str = "wrela.behavior.base";
const DEPLOY_DOMAIN_TAG: &str = "wrela.deploy.base";
const BEHAVIOR_EXT_DOMAIN_TAG: &str = "wrela.behavior.ext";
const DEPLOY_EXT_DOMAIN_TAG: &str = "wrela.deploy.ext";

/// Zoom level for Controlled-English specification audit projection (`wrela/GRAMMAR.md` §8).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AuditZoom {
    /// Zoom Level 0: Executive contract summary grouped by `[PROVED]`, `[ASSUMED]`, and `[CRITIC]`
    /// evidence badges and `vocab` boundaries.
    Summary,
    /// Zoom Level 1: Full expanded specification with every clause, handler, expression,
    /// and deployment contract.
    Full,
}

/// Fully validated Wrela specification with canonical serializations,
/// strictly separated `BehaviorId` and `DeployId` digests, direct open-world Lean lowering,
/// typed v3+ metadata (`ExtendedSpecMeta`), and deterministic Zoomable Controlled-English audit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedSpec {
    pub ast: SpecFile,
    pub lowered: LoweredSpec,
    pub behavior_id: BehaviorId,
    pub deploy_id: DeployId,
    pub canonical_behavior: String,
    pub canonical_deploy: String,
    pub english_audit: String,
    pub explicit_step_budget: Option<BudgetExprAst>,
    pub spec_meta: ExtendedSpecMeta,
    pub lowered_spec: Option<LoweredExtendedSpec>,
    pub deploy_budget: Option<DeployBudgetSpec>,
    pub external_vocabs: Vec<VocabBlock>,
    pub vocab_source_paths: Vec<PathBuf>,
}

impl CheckedSpec {
    /// Returns the name of the primary `spec`, `machine`, `stream`, `relate`, `protocol`,
    /// `compose`, `crn`, or `vocab` block.
    pub fn name(&self) -> &str {
        self.lowered.name()
    }

    /// Representative size `n`: `max_len` of first input array (or `1`) for pure specs;
    /// flattened `state_word_count` for machines and compositions.
    pub fn representative_n(&self) -> u64 {
        self.lowered.representative_n()
    }

    /// Size range `(min_n, max_n)` over which `WithinBudget` and monotone dominance are evaluated.
    pub fn size_range(&self) -> (u64, u64) {
        self.lowered.size_range()
    }

    pub const fn budget_expr(&self) -> BudgetExpr {
        self.lowered.budget_expr()
    }

    pub const fn max_effects(&self) -> u64 {
        self.lowered.max_effects()
    }

    pub fn state_fields(&self) -> &[StateFieldMeta] {
        self.lowered.state_fields()
    }

    pub fn effect_decls(&self) -> &[EffectMeta] {
        self.lowered.effect_decls()
    }

    pub fn handlers(&self) -> &[HandlerMeta] {
        self.lowered.handlers()
    }

    pub fn secret_fields(&self) -> &[String] {
        &self.spec_meta.secret_fields
    }

    pub fn secret_word_indices(&self) -> &[usize] {
        &self.spec_meta.secret_word_indices
    }

    pub fn deploy_telemetry(&self) -> Option<&DeployTelemetryConfig> {
        self.spec_meta.deploy_telemetry.as_ref()
    }

    /// Renders Zoomable Controlled-English audit output at `AuditZoom::Summary` (Level 0)
    /// or `AuditZoom::Full` (Level 1) with `[PROVED]`, `[ASSUMED]`, and `[CRITIC]` badges.
    pub fn render_english_audit_zoomed(&self, zoom: AuditZoom) -> String {
        render_english_audit_zoomed(
            &self.ast,
            &self.lowered,
            self.explicit_step_budget.as_ref(),
            zoom,
        )
    }

    /// Encodes behavioral semantics structurally as TLV strictly without `budget`, numeric
    /// `within B steps`, or `deploy`, including resolved external `vocab` blocks in topological order.
    pub fn encode_behavior_wire(&self) -> Vec<u64> {
        let (child_bids, max_hops): (&[(String, BehaviorId)], Option<u64>) = match &self.lowered {
            LoweredSpec::Compose(c) => (&c.child_behavior_ids, Some(c.max_hops)),
            _ => (&[], None),
        };
        encode_behavior_wire_tlv_with_vocabs(
            &self.ast,
            &self.spec_meta,
            child_bids,
            max_hops,
            &self.external_vocabs,
        )
    }

    /// Encodes `(alias, behavior_wire_tlv)` for every `use`/`spawn` child machine in a `compose`
    /// specification so Tier 0A `lex_roundtrip.rs` can verify child `BehaviorId` commitments.
    pub fn encode_compose_child_behavior_wires(&self) -> Vec<(String, Vec<u64>)> {
        let Some(compose) = self.ast.items.iter().find_map(|item| match item {
            TopItem::Compose(c) => Some(c),
            _ => None,
        }) else {
            return Vec::new();
        };
        encode_compose_child_wires(&self.ast, compose, &self.external_vocabs)
    }

    /// Encodes all deployment, budget, numeric `within B steps`, topology, telemetry, and critic clauses.
    pub fn encode_deploy_wire(&self) -> Vec<u64> {
        encode_deploy_wire(&self.ast, &self.lowered, &self.spec_meta)
    }

    /// Emits the canonical `WrelaCore.Semantics.WrelaSpec` Lean 4.37.1 term.
    pub fn emit_wrela_spec_lean(&self) -> String {
        emit_wrela_spec_lean(&self.lowered)
    }

    /// Emits a `Challenge.lean` file binding `words` and `cost` to this specification.
    pub fn emit_challenge_lean(
        &self,
        words: &[u32],
        cost: &CostBound,
    ) -> Result<String, SpecError> {
        emit_challenge_lean(&self.lowered, words, cost)
    }

    /// Emits the canonical lossless `WrelaCore.Constitution.ExtendedSpec.ExtSpec` Lean 4 term
    /// for executable extended specifications (rejects pure v2 and vocab-only files cleanly).
    pub fn emit_ext_spec_lean(&self) -> Result<String, SpecError> {
        let Some(ref v3) = self.lowered_spec else {
            return Err(SpecError::VacuousSpec {
                span: crate::token::Span::new(1, 1, 0, 0),
                message: format!(
                    "specification '{}' has no executable v3+ behavioral lowering",
                    self.name()
                ),
            });
        };
        Ok(emit_ext_spec_lean(v3))
    }

    /// Emits the canonical `WrelaCore.Constitution.ExtendedSpec.DeployBudgetExtSpec` Lean 4 term
    /// for executable extended specifications.
    pub fn emit_ext_deploy_budget_lean(&self) -> Result<String, SpecError> {
        let Some(ref deploy) = self.deploy_budget else {
            return Err(SpecError::VacuousSpec {
                span: crate::token::Span::new(1, 1, 0, 0),
                message: format!(
                    "specification '{}' has no executable v3+ deploy budget lowering",
                    self.name()
                ),
            });
        };
        Ok(emit_ext_deploy_budget_lean(deploy))
    }

    /// Emits a lossless extended `Challenge.lean` file targeting `WrelaCore.Constitution.ExtendedSpec`
    /// (rejects pure v2 and vocab-only libraries cleanly).
    pub fn emit_ext_challenge_lean(
        &self,
        words: &[u32],
        cost: &CostBound,
    ) -> Result<String, SpecError> {
        let (Some(v3), Some(deploy)) = (&self.lowered_spec, &self.deploy_budget) else {
            return Err(SpecError::VacuousSpec {
                span: crate::token::Span::new(1, 1, 0, 0),
                message: format!(
                    "specification '{}' cannot emit v3 Challenge.lean (no executable v3+ spec)",
                    self.name()
                ),
            });
        };
        emit_ext_challenge_lean(v3, deploy, words, cost)
    }

    /// Emits a lossless extended refutation `Challenge.lean` file targeting
    /// `WrelaCore.Constitution.ExtendedSpec.SpecImpossibleExt`.
    pub fn emit_ext_refute_challenge_lean(&self) -> Result<String, SpecError> {
        let Some(ref v3) = self.lowered_spec else {
            return Err(SpecError::VacuousSpec {
                span: crate::token::Span::new(1, 1, 0, 0),
                message: format!(
                    "specification '{}' cannot emit v3 refute Challenge.lean (no executable v3+ spec)",
                    self.name()
                ),
            });
        };
        Ok(emit_ext_refute_challenge_lean(v3))
    }
}

/// Computes v2 `BehaviorId` from raw `defaults.wrela` bytes and canonical behavior serialization.
pub fn compute_behavior_id(defaults_bytes: &[u8], canonical_behavior: &str) -> BehaviorId {
    let mut hasher = Hasher::new();
    hasher.update_domain(BEHAVIOR_DOMAIN_TAG);
    hasher.update_len_prefixed(defaults_bytes);
    hasher.update_len_prefixed(canonical_behavior.as_bytes());
    BehaviorId(hasher.finalize())
}

/// Computes extended `BehaviorId` using `"wrela.behavior.ext"` over `defaults_bytes` and
/// split behavioral wire words (`encode_behavior_wire`), strictly excluding all `deploy` fields.
pub fn compute_behavior_id_ext(defaults_bytes: &[u8], behavior_wire: &[u64]) -> BehaviorId {
    let mut hasher = Hasher::new();
    hasher.update_domain(BEHAVIOR_EXT_DOMAIN_TAG);
    hasher.update_len_prefixed(defaults_bytes);
    let mut wire_bytes = Vec::with_capacity(behavior_wire.len() * 8);
    for &w in behavior_wire {
        wire_bytes.extend_from_slice(&w.to_le_bytes());
    }
    hasher.update_len_prefixed(&wire_bytes);
    BehaviorId(hasher.finalize())
}

/// Computes v2 `DeployId` from `BehaviorId` and canonical deploy/budget serialization.
pub fn compute_deploy_id(behavior_id: BehaviorId, canonical_deploy: &str) -> DeployId {
    let mut hasher = Hasher::new();
    hasher.update_domain(DEPLOY_DOMAIN_TAG);
    hasher.update_len_prefixed(behavior_id.as_bytes());
    hasher.update_len_prefixed(canonical_deploy.as_bytes());
    DeployId(hasher.finalize())
}

/// Computes `DeployId` strictly from `BehaviorId` and split deployment wire words
/// (`encode_deploy_wire`), matching Tier 0A `lex_roundtrip.rs` bit-for-bit.
pub fn compute_deploy_id_ext(
    behavior_id: BehaviorId,
    _canonical_deploy: &str,
    deploy_wire: &[u64],
) -> DeployId {
    compute_deploy_id_tlv(behavior_id, deploy_wire, deploy_wire.len(), false)
}

/// Computes `DeployId` purely from `(behavior_id, deploy_wire)` using `"wrela.deploy.ext"`.
/// When `is_base_only` is true (pure v2 `budget steps`/`budget effects` with no v3 deploy clauses),
/// hashes the normalized budget prefix (`deploy_wire[..prefix_len]`) so inline and `deploy`-block
/// v2 budgets with equal normalized forms yield identical `DeployId`s.
pub fn compute_deploy_id_tlv(
    behavior_id: BehaviorId,
    deploy_wire: &[u64],
    prefix_len: usize,
    is_base_only: bool,
) -> DeployId {
    let slice = if is_base_only && prefix_len <= deploy_wire.len() {
        &deploy_wire[..prefix_len]
    } else {
        deploy_wire
    };
    let mut hasher = Hasher::new();
    hasher.update_domain(DEPLOY_EXT_DOMAIN_TAG);
    hasher.update_len_prefixed(behavior_id.as_bytes());
    let mut wire_bytes = Vec::with_capacity(slice.len() * 8);
    for &w in slice {
        wire_bytes.extend_from_slice(&w.to_le_bytes());
    }
    hasher.update_len_prefixed(&wire_bytes);
    DeployId(hasher.finalize())
}

/// Returns `(budget_prefix_len, is_base_only)` matching Tier 0A `lex_roundtrip.rs`.
pub fn deploy_wire_base_prefix_info(
    file: &SpecFile,
    lowered: &LoweredSpec,
    spec_meta: &ExtendedSpecMeta,
) -> (usize, bool) {
    let prefix_len = match lowered {
        LoweredSpec::Compose(c) => 8 + 1 + 8 * c.children.len(),
        _ => 8,
    };
    let primary_name = lowered.name();
    let has_finite_stream = file.items.iter().any(|item| {
        matches!(
            item,
            TopItem::Stream(s)
                if matches!(
                    s.within_steps.as_ref().map(|ws| &ws.bound),
                    Some(WithinStepsBound::Finite(_))
                )
        )
    });
    let has_inline_block = file.items.iter().any(|item| {
        let (name, budgets) = match item {
            TopItem::Pure(p) => (p.name.node.as_str(), p.budgets.as_slice()),
            TopItem::Machine(m) => (m.name.node.as_str(), m.budgets.as_slice()),
            TopItem::Compose(c) => (c.name.node.as_str(), c.budgets.as_slice()),
            _ => return false,
        };
        budgets.iter().any(BudgetClause::is_extended)
            || (name != primary_name && !budgets.is_empty())
    });
    let deploys: Vec<&DeployBlock> = file
        .items
        .iter()
        .filter_map(|i| match i {
            TopItem::Deploy(d) => Some(d),
            _ => None,
        })
        .collect();
    let deploys_base_only = deploys.is_empty()
        || (deploys.len() == 1
            && deploys[0].name.node == primary_name
            && deploys[0].targets.is_empty()
            && deploys[0].optimizes.is_empty()
            && deploys[0].critics.is_empty()
            && deploys[0].requires.is_empty()
            && deploys[0].telemetry.is_none()
            && deploys[0].deadlines.is_empty()
            && deploys[0].topology.is_none()
            && deploys[0]
                .budgets
                .iter()
                .all(|b| matches!(b, BudgetClause::Steps { .. } | BudgetClause::Effects { .. })));
    let is_base_only = spec_meta.stream_within_steps.is_none()
        && !has_finite_stream
        && !has_inline_block
        && deploys_base_only;
    (prefix_len, is_base_only)
}

fn type_is_secret_with_structs(
    ty: &TypeExpr,
    structs: &HashMap<&str, &StructDecl>,
    memo: &mut HashMap<String, bool>,
    visiting: &mut HashSet<String>,
) -> bool {
    if ty.is_secret() {
        return true;
    }
    match ty {
        TypeExpr::Graded { inner, .. } => {
            type_is_secret_with_structs(&inner.node, structs, memo, visiting)
        }
        TypeExpr::Array { elem, .. } | TypeExpr::Set { elem, .. } | TypeExpr::Chan { elem } => {
            type_is_secret_with_structs(&elem.node, structs, memo, visiting)
        }
        TypeExpr::Map { key, val, .. } => {
            type_is_secret_with_structs(&key.node, structs, memo, visiting)
                || type_is_secret_with_structs(&val.node, structs, memo, visiting)
        }
        TypeExpr::Option { inner } | TypeExpr::Dist { inner } => {
            type_is_secret_with_structs(&inner.node, structs, memo, visiting)
        }
        TypeExpr::Result { ok, err } => {
            type_is_secret_with_structs(&ok.node, structs, memo, visiting)
                || err
                    .as_ref()
                    .is_some_and(|e| type_is_secret_with_structs(&e.node, structs, memo, visiting))
        }
        TypeExpr::Named(name) => {
            if let Some(&cached) = memo.get(name.as_str()) {
                return cached;
            }
            if !visiting.insert(name.clone()) {
                return false;
            }
            let res = structs.get(name.as_str()).is_some_and(|st| {
                st.fields
                    .iter()
                    .any(|f| type_is_secret_with_structs(&f.ty.node, structs, memo, visiting))
            });
            visiting.remove(name.as_str());
            memo.insert(name.clone(), res);
            res
        }
        _ => false,
    }
}

fn stmts_have_persist_barrier(stmts: &[HandlerStmt]) -> bool {
    for stmt in stmts {
        match stmt {
            HandlerStmt::PersistBarrier { .. } => return true,
            HandlerStmt::If {
                then_body,
                else_body,
                ..
            } if stmts_have_persist_barrier(then_body)
                || else_body
                    .as_ref()
                    .is_some_and(|eb| stmts_have_persist_barrier(eb)) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn push_unique_str(list: &mut Vec<String>, item: &str) {
    if !list.iter().any(|x| x == item) {
        list.push(item.to_string());
    }
}

fn build_child_machine_slice(file: &SpecFile, m: &MachineSpec) -> SpecFile {
    let mut items = Vec::new();
    for item in &file.items {
        match item {
            TopItem::Import(_)
            | TopItem::UseVocab(_)
            | TopItem::Stratified(_)
            | TopItem::Param(_)
            | TopItem::Principal(_)
            | TopItem::Vocab(_)
            | TopItem::ExternPort(_)
            | TopItem::Struct(_)
            | TopItem::Enum(_)
            | TopItem::Def(_)
            | TopItem::Inductive(_) => items.push(item.clone()),
            TopItem::Hyperproperty(hp) if hp.target.node == m.name.node => {
                items.push(item.clone());
            }
            TopItem::Machine(cand) if cand.name.node == m.name.node => {
                items.push(item.clone());
            }
            _ => {}
        }
    }
    SpecFile { items }
}

fn compute_child_machine_ext_meta(child_file: &SpecFile, m: &MachineSpec) -> ExtendedSpecMeta {
    let mut strat_level = 0u64;
    let mut structs: HashMap<&str, &StructDecl> = HashMap::new();
    let mut linear_structs: HashSet<&str> = HashSet::new();
    let mut has_top_hyper = false;
    let mut linear_types: Vec<String> = Vec::new();
    let mut extern_ports: Vec<ExternPortMeta> = Vec::new();

    for item in &child_file.items {
        match item {
            TopItem::Stratified(s) => strat_level = s.level,
            TopItem::Struct(st) => {
                structs.insert(st.name.node.as_str(), st);
                if st.is_linear {
                    linear_structs.insert(st.name.node.as_str());
                    push_unique_str(&mut linear_types, &st.name.node);
                }
            }
            TopItem::ExternPort(ep) => {
                extern_ports.push(ExternPortMeta {
                    name: ep.name.node.clone(),
                    effects: ep.effects.iter().map(|e| e.name.node.clone()).collect(),
                    events: ep.events.iter().map(|e| e.name.node.clone()).collect(),
                    assumptions: ep
                        .assumes
                        .iter()
                        .map(|a| canonical_expr_string(&a.expr.node))
                        .collect(),
                });
            }
            TopItem::Vocab(vb) => {
                for vi in &vb.items {
                    match vi {
                        VocabItem::Struct(st) => {
                            structs.insert(st.name.node.as_str(), st);
                            if st.is_linear {
                                linear_structs.insert(st.name.node.as_str());
                                push_unique_str(&mut linear_types, &st.name.node);
                            }
                        }
                        VocabItem::ExternPort(ep) => {
                            extern_ports.push(ExternPortMeta {
                                name: ep.name.node.clone(),
                                effects: ep.effects.iter().map(|e| e.name.node.clone()).collect(),
                                events: ep.events.iter().map(|e| e.name.node.clone()).collect(),
                                assumptions: ep
                                    .assumes
                                    .iter()
                                    .map(|a| canonical_expr_string(&a.expr.node))
                                    .collect(),
                            });
                        }
                        _ => {}
                    }
                }
            }
            TopItem::Hyperproperty(_) => has_top_hyper = true,
            _ => {}
        }
    }

    let mut meta = ExtendedSpecMeta {
        is_extended: true,
        has_extended_behavior: true,
        spec_kind: ExtendedSpecKind::Machine,
        stratification_level: strat_level,
        recover_steps: m.recovers.iter().map(|r| r.steps).min(),
        has_hyperproperty: has_top_hyper || !m.hypers.is_empty(),
        has_persist_barrier: m
            .handlers
            .iter()
            .any(|h| stmts_have_persist_barrier(&h.body)),
        has_ode: !m.odes.is_empty(),
        linear_types,
        extern_ports,
        ..ExtendedSpecMeta::default()
    };

    let mut secret_memo: HashMap<String, bool> = HashMap::new();
    let mut visiting: HashSet<String> = HashSet::new();
    for st in &m.states {
        if type_is_secret_with_structs(&st.ty.node, &structs, &mut secret_memo, &mut visiting) {
            push_unique_str(&mut meta.secret_fields, &st.name.node);
        }
    }

    let record_linear = |ty: &TypeExpr, out: &mut Vec<String>| {
        if let TypeExpr::Named(n) = ty.strip_grade()
            && (ty.is_linear() || linear_structs.contains(n.as_str()))
        {
            push_unique_str(out, n);
        }
    };
    for st in &m.states {
        record_linear(&st.ty.node, &mut meta.linear_types);
    }
    for eff in &m.effects {
        for p in &eff.params {
            record_linear(&p.ty.node, &mut meta.linear_types);
        }
    }
    for h in &m.handlers {
        record_linear(&h.ok_type.node, &mut meta.linear_types);
        for p in &h.params {
            record_linear(&p.ty.node, &mut meta.linear_types);
        }
    }

    for ep in &m.extern_ports {
        meta.extern_ports.push(ExternPortMeta {
            name: ep.name.node.clone(),
            effects: ep.effects.iter().map(|e| e.name.node.clone()).collect(),
            events: ep.events.iter().map(|e| e.name.node.clone()).collect(),
            assumptions: ep
                .assumes
                .iter()
                .map(|a| canonical_expr_string(&a.expr.node))
                .collect(),
        });
    }
    if !m.assumes.is_empty() {
        meta.extern_ports.push(ExternPortMeta {
            name: format!("{}_assumptions", m.name.node),
            effects: Vec::new(),
            events: Vec::new(),
            assumptions: m
                .assumes
                .iter()
                .map(|a| canonical_expr_string(&a.expr.node))
                .collect(),
        });
    }

    meta
}

fn encode_child_machine_wire(
    file: &SpecFile,
    m: &MachineSpec,
    external_vocabs: &[VocabBlock],
) -> Vec<u64> {
    let child_file = build_child_machine_slice(file, m);
    let mut child_meta = compute_child_machine_ext_meta(&child_file, m);
    for vb in external_vocabs {
        for vi in &vb.items {
            match vi {
                VocabItem::Struct(st) if st.is_linear => {
                    push_unique_str(&mut child_meta.linear_types, &st.name.node);
                }
                VocabItem::ExternPort(ep)
                    if !child_meta
                        .extern_ports
                        .iter()
                        .any(|x| x.name == ep.name.node) =>
                {
                    child_meta.extern_ports.push(ExternPortMeta {
                        name: ep.name.node.clone(),
                        effects: ep.effects.iter().map(|e| e.name.node.clone()).collect(),
                        events: ep.events.iter().map(|e| e.name.node.clone()).collect(),
                        assumptions: ep
                            .assumes
                            .iter()
                            .map(|a| canonical_expr_string(&a.expr.node))
                            .collect(),
                    });
                }
                _ => {}
            }
        }
    }
    encode_behavior_wire_tlv_with_vocabs(&child_file, &child_meta, &[], None, external_vocabs)
}

pub(crate) fn encode_compose_child_wires(
    file: &SpecFile,
    compose: &ComposeSpec,
    external_vocabs: &[VocabBlock],
) -> Vec<(String, Vec<u64>)> {
    let machines: HashMap<&str, &MachineSpec> = file
        .items
        .iter()
        .filter_map(|item| match item {
            TopItem::Machine(m) => Some((m.name.node.as_str(), m)),
            _ => None,
        })
        .collect();
    let mut out = Vec::with_capacity(compose.uses.len() + compose.spawns.len());
    for u in &compose.uses {
        if let Some(&m) = machines.get(u.machine.node.as_str()) {
            out.push((
                u.alias.node.clone(),
                encode_child_machine_wire(file, m, external_vocabs),
            ));
        }
    }
    for sp in &compose.spawns {
        if let Some(&m) = machines.get(sp.machine.node.as_str()) {
            out.push((
                sp.alias.node.clone(),
                encode_child_machine_wire(file, m, external_vocabs),
            ));
        }
    }
    out
}

fn compute_child_machine_behavior_id(
    file: &SpecFile,
    m: &MachineSpec,
    defaults_bytes: &[u8],
    external_vocabs: &[VocabBlock],
) -> BehaviorId {
    let beh_wire = encode_child_machine_wire(file, m, external_vocabs);
    compute_behavior_id_ext(defaults_bytes, &beh_wire)
}

/// Computes `(alias, BehaviorId)` pairs for every `use alias : MachineName` and
/// `spawn alias : MachineName(...)` in a `ComposeSpec` using the unified TLV behavioral wire.
pub fn compute_compose_child_behavior_ids(
    file: &SpecFile,
    compose: &ComposeSpec,
    defaults_bytes: &[u8],
) -> Vec<(String, BehaviorId)> {
    compute_compose_child_behavior_ids_with_vocabs(file, compose, defaults_bytes, &[])
}

pub fn compute_compose_child_behavior_ids_with_vocabs(
    file: &SpecFile,
    compose: &ComposeSpec,
    defaults_bytes: &[u8],
    external_vocabs: &[VocabBlock],
) -> Vec<(String, BehaviorId)> {
    let machines: HashMap<&str, &MachineSpec> = file
        .items
        .iter()
        .filter_map(|item| match item {
            TopItem::Machine(m) => Some((m.name.node.as_str(), m)),
            _ => None,
        })
        .collect();

    let mut out = Vec::with_capacity(compose.uses.len() + compose.spawns.len());
    for u in &compose.uses {
        if let Some(&m) = machines.get(u.machine.node.as_str()) {
            let bid = compute_child_machine_behavior_id(file, m, defaults_bytes, external_vocabs);
            out.push((u.alias.node.clone(), bid));
        }
    }
    for sp in &compose.spawns {
        if let Some(&m) = machines.get(sp.machine.node.as_str()) {
            let bid = compute_child_machine_behavior_id(file, m, defaults_bytes, external_vocabs);
            out.push((sp.alias.node.clone(), bid));
        }
    }
    out
}

/// Serializes the semantic behavior of a `SpecFile` canonically, strictly excluding
/// comments, whitespace, `label` strings, `budget` clauses, numeric `within B steps`,
/// and `deploy` blocks.
///
/// For pure v2 files (`!file.has_extended_behavior()`), output is 100% bit-for-bit identical
/// to Wrela.
pub fn canonicalize_behavior(
    file: &SpecFile,
    defaults_bytes: &[u8],
    effective_max_hops: Option<u64>,
) -> String {
    let mut out = String::new();

    if !file.has_extended_behavior() {
        if let Some(compose) = file.items.iter().find_map(|item| match item {
            TopItem::Compose(c) => Some(c),
            _ => None,
        }) {
            let child_bids = compute_compose_child_behavior_ids(file, compose, defaults_bytes);
            write_canonical_compose(&mut out, compose, &child_bids, effective_max_hops);
            return out;
        }
        for item in &file.items {
            match item {
                TopItem::Pure(p) => write_canonical_pure(&mut out, p),
                TopItem::Machine(m) => write_canonical_machine(&mut out, m),
                _ => {}
            }
        }
        return out;
    }

    // Unified extended canonical behavioral serialization (strictly excluding ALL deploy/budget/within-numeric/label).
    // Hash EVERY TopItem::Machine not already hashed via `compose.uses` (so spawned or auxiliary
    // machines always contribute to `BehaviorId`).
    let compose_used_machines: HashSet<&str> = file
        .items
        .iter()
        .filter_map(|i| match i {
            TopItem::Compose(c) => Some(c),
            _ => None,
        })
        .flat_map(|c| c.uses.iter().map(|u| u.machine.node.as_str()))
        .collect();

    for item in &file.items {
        match item {
            TopItem::Import(imp) => {
                let _ = write!(out, "import {}", imp.name.node);
                if let Some(ref a) = imp.alias {
                    let _ = write!(out, " as {}", a.node);
                }
                out.push('\n');
            }
            TopItem::UseVocab(uv) => write_canonical_use_vocab(&mut out, uv, ""),
            TopItem::Stratified(s) => {
                let _ = writeln!(out, "stratified level {}", s.level);
            }
            TopItem::Param(p) => write_canonical_param(&mut out, p, ""),
            TopItem::Principal(pr) => {
                let _ = write!(out, "principal {}", pr.name.node);
                if let Some(ref c) = pr.count {
                    out.push('[');
                    write_canonical_dim(&mut out, &c.node);
                    out.push(']');
                }
                out.push('\n');
            }
            TopItem::Vocab(vb) => write_canonical_vocab(&mut out, vb),
            TopItem::ExternPort(ep) => write_canonical_extern_port(&mut out, ep, ""),
            TopItem::Struct(st) => write_canonical_struct(&mut out, st, ""),
            TopItem::Enum(en) => write_canonical_enum(&mut out, en, ""),
            TopItem::Def(d) => write_canonical_def(&mut out, d, ""),
            TopItem::Inductive(ind) => write_canonical_inductive(&mut out, ind, ""),
            TopItem::Pure(p) => write_canonical_pure(&mut out, p),
            TopItem::Relate(r) => write_canonical_relate(&mut out, r),
            TopItem::Stream(s) => write_canonical_stream(&mut out, s),
            TopItem::Machine(m) => {
                if !compose_used_machines.contains(m.name.node.as_str()) {
                    write_canonical_machine(&mut out, m);
                }
            }
            TopItem::Protocol(pr) => write_canonical_protocol(&mut out, pr),
            TopItem::Compose(c) => {
                let child_bids = compute_compose_child_behavior_ids(file, c, defaults_bytes);
                write_canonical_compose(&mut out, c, &child_bids, effective_max_hops);
            }
            TopItem::Crn(crn) => write_canonical_crn(&mut out, crn),
            TopItem::Hyperproperty(hp) => write_canonical_hyperproperty(&mut out, hp),
            TopItem::Defaults(d) => write_canonical_defaults(&mut out, d),
            TopItem::Deploy(_) => {
                // STRICTLY EXCLUDED from BehaviorId!
            }
        }
    }
    out
}

/// Serializes the effective v2 deployment constraints canonically from the normalized
/// `BudgetExpr` and `max_effects`, strictly excluding comments, whitespace, and `label` strings.
pub fn canonicalize_deploy(
    lowered: &LoweredSpec,
    _explicit_step_budget: Option<&BudgetExprAst>,
) -> String {
    let norm = lowered.budget_expr().normalize();
    let max_effects = lowered.max_effects();

    let mut out = String::new();
    let _ = writeln!(
        out,
        "budget steps <= {}/{}*n+{}*log2(n)+{}*n^2+{}",
        norm.lin_num, norm.lin_den, norm.log_mul, norm.quad_mul, norm.const_val
    );
    let _ = writeln!(out, "budget effects <= {max_effects}");
    if let LoweredSpec::Compose(comp) = lowered {
        for (i, child) in comp.children.iter().enumerate() {
            let alias = comp
                .child_aliases
                .get(i)
                .map_or(child.name.as_str(), String::as_str);
            let c_norm = child.budget.normalize();
            let _ = writeln!(
                out,
                "child {alias} budget steps <= {}/{}*n+{}*log2(n)+{}*n^2+{}",
                c_norm.lin_num, c_norm.lin_den, c_norm.log_mul, c_norm.quad_mul, c_norm.const_val
            );
            let _ = writeln!(out, "child {alias} budget effects <= {}", child.max_effects);
        }
    }
    out
}

/// Serializes ALL deployment clauses (v2 normalized budgets + inline v3 budgets + numeric
/// `within B steps`, deadlines, targets, topology, telemetry, optimize, critics, deploy requires),
/// excluding labels/comments.
pub fn canonicalize_deploy_ext(
    file: &SpecFile,
    lowered: &LoweredSpec,
    explicit_step_budget: Option<&BudgetExprAst>,
) -> String {
    let mut out = canonicalize_deploy(lowered, explicit_step_budget);

    // Numeric stream `within B steps` lives strictly in DeployId.
    for item in &file.items {
        if let TopItem::Stream(s) = item
            && let Some(ref ws) = s.within_steps
            && let WithinStepsBound::Finite(ref expr) = ws.bound
        {
            let _ = write!(out, "stream_within_steps {} ", s.name.node);
            write_canonical_budget_expr(&mut out, expr);
            out.push('\n');
        }
    }

    // Inline v3 budgets on behavioral blocks live strictly in DeployId.
    for item in &file.items {
        let (target_name, budgets): (&str, &[BudgetClause]) = match item {
            TopItem::Pure(p) => (p.name.node.as_str(), &p.budgets),
            TopItem::Machine(m) => (m.name.node.as_str(), &m.budgets),
            TopItem::Compose(c) => (c.name.node.as_str(), &c.budgets),
            _ => continue,
        };
        let has_extra = budgets.iter().any(BudgetClause::is_extended)
            || (target_name != lowered.name() && !budgets.is_empty());
        if has_extra {
            let _ = writeln!(out, "inline_budgets {target_name} {{");
            for b in budgets {
                write_canonical_budget_clause(&mut out, b, "  ");
            }
            out.push_str("}\n");
        }
    }

    for item in &file.items {
        if let TopItem::Deploy(d) = item {
            write_canonical_deploy_block(&mut out, d);
        }
    }
    out
}

fn write_canonical_budget_clause(out: &mut String, b: &BudgetClause, indent: &str) {
    match b {
        BudgetClause::Steps { expr, .. } => {
            let _ = write!(out, "{indent}budget steps <= ");
            write_canonical_budget_expr(out, expr);
            out.push('\n');
        }
        BudgetClause::Effects { max_effects, .. } => {
            let _ = writeln!(out, "{indent}budget effects <= {max_effects}");
        }
        BudgetClause::DirSteps { dir, expr, .. } => {
            let _ = write!(out, "{indent}budget {}.steps <= ", dir.node);
            write_canonical_budget_expr(out, expr);
            out.push('\n');
        }
        BudgetClause::ExpectedSteps { expr, .. } => {
            let _ = write!(out, "{indent}budget expected_steps <= ");
            write_canonical_budget_expr(out, expr);
            out.push('\n');
        }
        BudgetClause::DeltaLen { name, max_len, .. } => {
            let _ = writeln!(out, "{indent}budget len({}) <= {max_len}", name.node);
        }
        BudgetClause::Queries { max_queries, .. } => {
            let _ = writeln!(out, "{indent}budget queries <= {max_queries}");
        }
        BudgetClause::ErasedBits {
            max_erased_bits, ..
        } => {
            let _ = writeln!(out, "{indent}budget erased_bits <= {max_erased_bits}");
        }
    }
}

fn write_canonical_deploy_block(out: &mut String, d: &DeployBlock) {
    let _ = writeln!(out, "deploy {} {{", d.name.node);
    for b in &d.budgets {
        write_canonical_budget_clause(out, b, "  ");
    }
    for dl in &d.deadlines {
        match dl {
            DeadlineClause::Within { duration, .. } => {
                let _ = writeln!(out, "  within {} ns", duration.to_ns().unwrap_or(u64::MAX));
            }
            DeadlineClause::Jitter { duration, .. } => {
                let _ = writeln!(
                    out,
                    "  jitter <= {} ns",
                    duration.to_ns().unwrap_or(u64::MAX)
                );
            }
        }
    }
    for t in &d.targets {
        out.push_str("  ");
        write_canonical_target(out, t);
        out.push('\n');
    }
    for o in &d.optimizes {
        out.push_str("  optimize ");
        if o.is_pareto {
            out.push_str("pareto(");
        }
        for (i, g) in o.goals.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            let _ = write!(out, "{} {}", g.dir.as_str(), g.metric.node);
        }
        if o.is_pareto {
            out.push(')');
        }
        out.push('\n');
    }
    for c in &d.critics {
        let _ = writeln!(out, "  critic {} {{", c.name.node);
        if let Some(ref ds) = c.dataset {
            let _ = writeln!(out, "    dataset = {:?}", ds.node);
        }
        if let Some(ms) = c.min_samples {
            let _ = writeln!(out, "    min_samples = {ms}");
        }
        if let Some(ref conf) = c.confidence {
            let (n, den) = conf.normalized_parts();
            let _ = writeln!(out, "    confidence >= {n}/{den}");
        }
        for m in &c.metrics {
            let _ = write!(out, "    metric {} = ", m.name.node);
            write_canonical_expr(out, &m.expr.node);
            out.push('\n');
        }
        out.push_str("  }\n");
    }
    for req in &d.requires {
        let _ = write!(out, "  require {} {} ", req.metric.node, binop_sym(req.op));
        match &req.value {
            DeployMetricValue::Duration(dl) => {
                let _ = write!(out, "{} ns", dl.to_ns().unwrap_or(u64::MAX));
            }
            DeployMetricValue::Size(sz) => {
                let _ = write!(out, "{} B", sz.to_bytes().unwrap_or(u64::MAX));
            }
            DeployMetricValue::Rat(r) => {
                let (n, den) = r.normalized_parts();
                let _ = write!(out, "{n}/{den}");
            }
        }
        if let Some(ref conf) = req.confidence {
            let (n, den) = conf.normalized_parts();
            let _ = write!(out, " with confidence >= {n}/{den}");
        }
        if let Some(ref u) = req.under {
            let _ = write!(out, " under {}", u.node);
        }
        out.push('\n');
    }
    if let Some(ref topo) = d.topology {
        out.push_str("  topology {\n");
        if let Some(n) = topo.nodes {
            let _ = writeln!(out, "    nodes = {n}");
        }
        if !topo.replicas.is_empty() {
            out.push_str("    replicas = {");
            for (i, (k, v)) in topo.replicas.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "{}: {v}", k.node);
            }
            out.push_str("}\n");
        }
        if let Some((ref fd, ref opts)) = topo.failure_domains {
            let _ = write!(out, "    failure_domains = {}", fd.node);
            if !opts.is_empty() {
                out.push('(');
                write_canonical_target_opts(out, opts);
                out.push(')');
            }
            out.push('\n');
        }
        for p in &topo.placements {
            let _ = write!(out, "    placement {} -> ", p.role.node);
            write_canonical_target(out, &p.target);
            out.push('\n');
        }
        for tr in &topo.transports {
            let _ = write!(
                out,
                "    transport {} -> {}",
                tr.scope.node, tr.protocol.node
            );
            if !tr.options.is_empty() {
                out.push('(');
                write_canonical_target_opts(out, &tr.options);
                out.push(')');
            }
            out.push('\n');
        }
        if let Some((x, y)) = topo.coord {
            let _ = writeln!(out, "    coord = ({x}, {y})");
        }
        if let Some(r) = topo.neighborhood {
            let _ = writeln!(out, "    neighborhood({r})");
        }
        if let Some(mw) = topo.max_wire_length {
            let _ = writeln!(out, "    max_wire_length = {mw}");
        }
        out.push_str("  }\n");
    }
    if let Some(ref tel) = d.telemetry {
        out.push_str("  telemetry {\n");
        if let Some(r) = tel.retention {
            let _ = writeln!(out, "    retention = {} ns", r.to_ns().unwrap_or(u64::MAX));
        }
        if let Some(sz) = tel.max_size {
            let _ = writeln!(
                out,
                "    max_size = {} B",
                sz.to_bytes().unwrap_or(u64::MAX)
            );
        }
        if let Some(ref rp) = tel.replays {
            let _ = writeln!(out, "    replays = {}", rp.node);
        }
        if let Some(ref sk) = tel.sink {
            let _ = write!(out, "    sink = {}", sk.node);
            if let Some(ref ep) = tel.sink_endpoint {
                let _ = write!(out, "({:?})", ep.node);
            }
            out.push('\n');
        }
        out.push_str("  }\n");
    }
    out.push_str("}\n");
}

fn write_canonical_target(out: &mut String, t: &TargetClause) {
    let _ = write!(out, "target({}", t.name.node);
    if !t.options.is_empty() {
        out.push_str(", ");
        write_canonical_target_opts(out, &t.options);
    }
    out.push(')');
}

fn write_canonical_target_opts(out: &mut String, opts: &[TargetOpt]) {
    for (i, opt) in opts.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{}=", opt.key.node);
        match &opt.value {
            TargetOptValue::Str(s) => {
                let _ = write!(out, "{s:?}");
            }
            TargetOptValue::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            TargetOptValue::Ident(s) => out.push_str(s),
            TargetOptValue::Duration(d) => {
                let _ = write!(out, "{}ns", d.to_ns().unwrap_or(u64::MAX));
            }
            TargetOptValue::Size(s) => {
                let _ = write!(out, "{}B", s.to_bytes().unwrap_or(u64::MAX));
            }
            TargetOptValue::Int(v) => {
                let _ = write!(out, "{v}");
            }
        }
    }
}

pub(crate) fn canonical_expr_string(expr: &Expr) -> String {
    let mut out = String::new();
    write_canonical_expr(&mut out, expr);
    out
}

fn normalize_budget_rat(num: u64, den: u64) -> (u64, u64) {
    if den == 0 {
        return (num, 0);
    }
    if num == 0 {
        return (0, 1);
    }
    let g = gcd_u128(u128::from(num), u128::from(den)) as u64;
    (num / g, den / g)
}

pub(crate) fn write_canonical_budget_expr(out: &mut String, expr: &BudgetExprAst) {
    for (i, term) in expr.terms.iter().enumerate() {
        if i > 0 {
            out.push_str(" + ");
        }
        match &term.node {
            BudgetTerm::Linear { num, den, array } => {
                let (rn, rd) = normalize_budget_rat(*num, *den);
                let _ = write!(out, "{rn}/{rd}*len({})", array.node);
            }
            BudgetTerm::Quadratic {
                coeff,
                array1,
                array2,
            } => {
                let _ = write!(out, "{coeff}*len({})*len({})", array1.node, array2.node);
            }
            BudgetTerm::Log2 { coeff, array } => {
                let _ = write!(out, "{coeff}*log2(len({}))", array.node);
            }
            BudgetTerm::Const(c) => {
                let _ = write!(out, "{c}");
            }
            BudgetTerm::DimLinear { num, den, dim } => {
                let (rn, rd) = normalize_budget_rat(*num, *den);
                let _ = write!(out, "{rn}/{rd}*");
                write_canonical_budget_dim(out, dim);
            }
            BudgetTerm::DimQuadratic { coeff, dim1, dim2 } => {
                let _ = write!(out, "{coeff}*");
                write_canonical_budget_dim(out, dim1);
                out.push('*');
                write_canonical_budget_dim(out, dim2);
            }
            BudgetTerm::DimLog2 { coeff, dim } => {
                let _ = write!(out, "{coeff}*log2(");
                write_canonical_budget_dim(out, dim);
                out.push(')');
            }
            BudgetTerm::NLogN {
                num,
                den,
                dim1,
                dim2,
            } => {
                let (rn, rd) = normalize_budget_rat(*num, *den);
                let _ = write!(out, "{rn}/{rd}*");
                write_canonical_budget_dim(out, dim1);
                out.push_str("*log2(");
                write_canonical_budget_dim(out, dim2);
                out.push(')');
            }
        }
    }
}

fn write_canonical_defaults(out: &mut String, d: &DefaultsBlock) {
    let _ = writeln!(out, "defaults {} {{", d.name.node);
    for e in &d.entries {
        let kind = match e.kind {
            DefaultKind::Core => "core",
            DefaultKind::Default => "default",
        };
        let val = if e.value { "true" } else { "false" };
        let _ = writeln!(out, "  {kind} {} = {val}", e.name.node);
    }
    out.push_str("}\n");
}

fn write_canonical_budget_dim(out: &mut String, dim: &BudgetDim) {
    match dim {
        BudgetDim::Len(a) => {
            let _ = write!(out, "len({})", a.node);
        }
        BudgetDim::Param(p) => out.push_str(&p.node),
    }
}

// ---------------------------------------------------------------------------
// Canonical Behavioral Writers (v2 preserved verbatim + extended extensions)
// ---------------------------------------------------------------------------

fn write_canonical_param(out: &mut String, p: &ParamDecl, indent: &str) {
    if p.is_base_u64_lit() {
        let _ = writeln!(out, "{indent}param {}: U64 = {}", p.name.node, p.value);
    } else {
        let _ = write!(out, "{indent}param {}: ", p.name.node);
        write_canonical_type(out, &p.ty.node);
        out.push_str(" = ");
        write_canonical_expr(out, &p.expr.node);
        out.push('\n');
    }
}

fn write_canonical_struct(out: &mut String, st: &StructDecl, indent: &str) {
    let lin = if st.is_linear { "linear " } else { "" };
    let _ = writeln!(out, "{indent}{lin}struct {} {{", st.name.node);
    for f in &st.fields {
        let _ = write!(out, "{indent}  {}: ", f.name.node);
        write_canonical_type(out, &f.ty.node);
        out.push('\n');
    }
    let _ = writeln!(out, "{indent}}}");
}

fn write_canonical_enum(out: &mut String, en: &EnumDecl, indent: &str) {
    let _ = writeln!(out, "{indent}enum {} {{", en.name.node);
    for v in &en.variants {
        let _ = write!(out, "{indent}  {}", v.name.node);
        if !v.payload_types.is_empty() {
            out.push('(');
            for (i, pt) in v.payload_types.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                write_canonical_type(out, &pt.node);
            }
            out.push(')');
        }
        out.push('\n');
    }
    let _ = writeln!(out, "{indent}}}");
}

fn write_canonical_def(out: &mut String, d: &DefDecl, indent: &str) {
    let _ = write!(out, "{indent}def {}(", d.name.node);
    for (i, p) in d.params.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{}: ", p.name.node);
        write_canonical_type(out, &p.ty.node);
    }
    out.push_str(") -> ");
    write_canonical_type(out, &d.ret_ty.node);
    out.push_str(" = ");
    write_canonical_expr(out, &d.body.node);
    out.push('\n');
}

fn write_canonical_inductive(out: &mut String, ind: &InductiveDecl, indent: &str) {
    let _ = write!(out, "{indent}inductive {}(", ind.name.node);
    for (i, p) in ind.params.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{}: ", p.name.node);
        write_canonical_type(out, &p.ty.node);
    }
    out.push_str(") {\n");
    for r in &ind.rules {
        let _ = write!(out, "{indent}  case {}: ", r.name.node);
        write_canonical_expr(out, &r.body.node);
        out.push('\n');
    }
    let _ = writeln!(out, "{indent}}}");
}

fn write_canonical_assume(out: &mut String, a: &AssumeClause, indent: &str) {
    let _ = write!(out, "{indent}assume ");
    write_canonical_expr(out, &a.expr.node);
    out.push('\n');
}

fn write_canonical_extern_port(out: &mut String, ep: &ExternPortDecl, indent: &str) {
    let _ = writeln!(out, "{indent}extern port {} {{", ep.name.node);
    for eff in &ep.effects {
        let _ = write!(out, "{indent}  effect {}(", eff.name.node);
        for (i, p) in eff.params.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            let _ = write!(out, "{}: ", p.name.node);
            write_canonical_type(out, &p.ty.node);
        }
        out.push_str(")\n");
    }
    for ev in &ep.events {
        let _ = write!(out, "{indent}  event {}(", ev.name.node);
        for (i, p) in ev.params.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            let _ = write!(out, "{}: ", p.name.node);
            write_canonical_type(out, &p.ty.node);
        }
        out.push_str(")\n");
    }
    for a in &ep.assumes {
        write_canonical_assume(out, a, &format!("{indent}  "));
    }
    let _ = writeln!(out, "{indent}}}");
}

fn write_canonical_use_vocab(out: &mut String, uv: &UseVocabDecl, indent: &str) {
    let _ = write!(out, "{indent}use vocab {}", uv.name.node);
    if let Some(ref a) = uv.alias {
        let _ = write!(out, " as {}", a.node);
    }
    out.push('\n');
}

fn write_canonical_entropy(out: &mut String, ent: &EntropyDecl, indent: &str) {
    let _ = write!(out, "{indent}entropy {}: Entropy", ent.name.node);
    if let Some(ref l) = ent.len {
        out.push('[');
        write_canonical_dim(out, &l.node);
        out.push(']');
    }
    out.push('\n');
}

fn write_canonical_vocab(out: &mut String, vb: &VocabBlock) {
    let _ = writeln!(out, "vocab {} {{", vb.name.node);
    for vi in &vb.items {
        match vi {
            VocabItem::UseVocab(uv) => write_canonical_use_vocab(out, uv, "  "),
            VocabItem::Param(p) => write_canonical_param(out, p, "  "),
            VocabItem::Struct(st) => write_canonical_struct(out, st, "  "),
            VocabItem::Enum(en) => write_canonical_enum(out, en, "  "),
            VocabItem::Def(d) => write_canonical_def(out, d, "  "),
            VocabItem::Inductive(ind) => write_canonical_inductive(out, ind, "  "),
            VocabItem::ExternPort(ep) => write_canonical_extern_port(out, ep, "  "),
            VocabItem::Assume(a) => write_canonical_assume(out, a, "  "),
            VocabItem::Invariant(inv) => {
                out.push_str("  invariant ");
                write_canonical_expr(out, &inv.node);
                out.push('\n');
            }
            VocabItem::Label(_) => {}
        }
    }
    out.push_str("}\n");
}

fn write_canonical_hyper_body(out: &mut String, body: &HyperBody) {
    match body {
        HyperBody::ForallRuns { run1, run2, body } => {
            let _ = write!(out, "forall {}, {}: ", run1.node, run2.node);
            write_canonical_expr(out, &body.node);
        }
        HyperBody::ConstantTime => out.push_str("constant_time"),
        HyperBody::DiffPrivate(r) => {
            let (n, den) = r.normalized_parts();
            let _ = write!(out, "diff_private({n}/{den})");
        }
    }
}

fn write_canonical_hyper(out: &mut String, h: &HyperClause, indent: &str) {
    let _ = write!(out, "{indent}hyper ");
    write_canonical_hyper_body(out, &h.body);
    out.push('\n');
}

fn write_canonical_hyperproperty(out: &mut String, hp: &HyperpropertyBlock) {
    let _ = writeln!(
        out,
        "hyperproperty {} on {} {{",
        hp.name.node, hp.target.node
    );
    out.push_str("  ");
    write_canonical_hyper_body(out, &hp.body);
    out.push_str("\n}\n");
}

fn write_canonical_state(out: &mut String, s: &StateDecl, indent: &str) {
    let dur = match s.durability {
        Durability::Durable => "durable",
        Durability::Ephemeral => "ephemeral",
    };
    let _ = write!(out, "{indent}state {dur} {}: ", s.name.node);
    write_canonical_type(out, &s.ty.node);
    if let Some(ref init) = s.init {
        out.push_str(" = ");
        write_canonical_expr(out, &init.node);
    }
    out.push('\n');
}

fn write_canonical_pure(out: &mut String, spec: &PureSpec) {
    let _ = writeln!(out, "spec {} {{", spec.name.node);
    for uv in &spec.vocab_uses {
        write_canonical_use_vocab(out, uv, "  ");
    }
    for p in &spec.params {
        write_canonical_param(out, p, "  ");
    }
    for inp in &spec.inputs {
        let _ = write!(out, "  input {}: ", inp.name.node);
        write_canonical_type(out, &inp.ty.node);
        out.push('\n');
    }
    for ent in &spec.entropies {
        write_canonical_entropy(out, ent, "  ");
    }
    for o in &spec.outputs {
        let _ = write!(out, "  output {}: ", o.name.node);
        write_canonical_type(out, &o.ty.node);
        out.push('\n');
    }
    for req in &spec.requires {
        out.push_str("  require ");
        write_canonical_expr(out, &req.node);
        out.push('\n');
    }
    for e in &spec.ensures {
        out.push_str("  ensure ");
        write_canonical_expr(out, &e.node);
        out.push('\n');
    }
    for h in &spec.hypers {
        write_canonical_hyper(out, h, "  ");
    }
    let effective_tie = match spec.ties.first().map(|t| t.node) {
        None | Some(PureTiePolicy::Any) => "any",
        Some(PureTiePolicy::SmallestIndex) => "smallest_index",
        Some(PureTiePolicy::LargestIndex) => "largest_index",
    };
    let _ = writeln!(out, "  tie {effective_tie}");
    out.push_str("}\n");
}

fn write_canonical_relate(out: &mut String, spec: &RelateSpec) {
    let _ = write!(out, "relate {}({}: ", spec.name.node, spec.lhs.name.node);
    write_canonical_type(out, &spec.lhs.ty.node);
    let _ = write!(out, ", {}: ", spec.rhs.name.node);
    write_canonical_type(out, &spec.rhs.ty.node);
    out.push_str(") {\n");
    for uv in &spec.vocab_uses {
        write_canonical_use_vocab(out, uv, "  ");
    }
    for p in &spec.params {
        write_canonical_param(out, p, "  ");
    }
    for req in &spec.requires {
        out.push_str("  require ");
        write_canonical_expr(out, &req.node);
        out.push('\n');
    }
    for e in &spec.ensures {
        out.push_str("  ensure ");
        write_canonical_expr(out, &e.node);
        out.push('\n');
    }
    for rt in &spec.roundtrips {
        let _ = write!(out, "  roundtrip {}: ", rt.name.node);
        write_canonical_expr(out, &rt.expr.node);
        out.push('\n');
    }
    for h in &spec.hypers {
        write_canonical_hyper(out, h, "  ");
    }
    out.push_str("}\n");
}

fn write_canonical_stream(out: &mut String, spec: &StreamSpec) {
    let _ = writeln!(out, "stream {} {{", spec.name.node);
    for uv in &spec.vocab_uses {
        write_canonical_use_vocab(out, uv, "  ");
    }
    for p in &spec.params {
        write_canonical_param(out, p, "  ");
    }
    for s in &spec.states {
        write_canonical_state(out, s, "  ");
    }
    for inp in &spec.inputs {
        let _ = write!(out, "  input {}: ", inp.name.node);
        write_canonical_type(out, &inp.ty.node);
        out.push('\n');
    }
    for ent in &spec.entropies {
        write_canonical_entropy(out, ent, "  ");
    }
    for o in &spec.outputs {
        let _ = write!(out, "  output {}: ", o.name.node);
        write_canonical_type(out, &o.ty.node);
        out.push('\n');
    }
    for inv in &spec.invariants {
        out.push_str("  invariant ");
        write_canonical_expr(out, &inv.node);
        out.push('\n');
    }
    for req in &spec.requires {
        out.push_str("  require ");
        write_canonical_expr(out, &req.node);
        out.push('\n');
    }
    for e in &spec.ensures {
        out.push_str("  ensure ");
        write_canonical_expr(out, &e.node);
        out.push('\n');
    }
    if let Some(ref chunk) = spec.chunk {
        out.push_str("  on chunk {\n");
        for stmt in &chunk.body {
            match stmt {
                ChunkStmt::Require(e) => {
                    out.push_str("    require ");
                    write_canonical_expr(out, &e.node);
                    out.push('\n');
                }
                ChunkStmt::Let { name, value, .. } => {
                    let _ = write!(out, "    let {} = ", name.node);
                    write_canonical_expr(out, &value.node);
                    out.push('\n');
                }
                ChunkStmt::Next { target, value, .. } => {
                    out.push_str("    next ");
                    write_canonical_lvalue(out, target);
                    out.push_str(" = ");
                    write_canonical_expr(out, &value.node);
                    out.push('\n');
                }
                ChunkStmt::Ensure(e) => {
                    out.push_str("    ensure ");
                    write_canonical_expr(out, &e.node);
                    out.push('\n');
                }
                ChunkStmt::Emit { port, args, .. } => {
                    let _ = write!(out, "    emit {}(", port.node);
                    for (i, a) in args.iter().enumerate() {
                        if i > 0 {
                            out.push_str(", ");
                        }
                        write_canonical_expr(out, &a.node);
                    }
                    out.push_str(")\n");
                }
                ChunkStmt::Reply { value, .. } => {
                    out.push_str("    reply ");
                    write_canonical_expr(out, &value.node);
                    out.push('\n');
                }
                ChunkStmt::Label(_) => {}
            }
        }
        out.push_str("  }\n");
    }
    // STRICT BehaviorId separation: ONLY boolean existence flag (`productive = true`),
    // NEVER the numeric bound `B` from `within B steps`!
    if matches!(
        spec.within_steps.as_ref().map(|w| &w.bound),
        Some(WithinStepsBound::Finite(_))
    ) {
        out.push_str("  productive true\n");
    }
    for h in &spec.hypers {
        write_canonical_hyper(out, h, "  ");
    }
    out.push_str("}\n");
}

fn write_canonical_machine(out: &mut String, spec: &MachineSpec) {
    let _ = writeln!(out, "machine {} {{", spec.name.node);
    for uv in &spec.vocab_uses {
        write_canonical_use_vocab(out, uv, "  ");
    }
    for p in &spec.params {
        write_canonical_param(out, p, "  ");
    }
    for s in &spec.states {
        write_canonical_state(out, s, "  ");
    }
    for ent in &spec.entropies {
        write_canonical_entropy(out, ent, "  ");
    }
    for eff in &spec.effects {
        let _ = write!(out, "  effect {}(", eff.name.node);
        for (i, p) in eff.params.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            let _ = write!(out, "{}: ", p.name.node);
            write_canonical_type(out, &p.ty.node);
        }
        out.push_str(")\n");
    }
    for ep in &spec.extern_ports {
        write_canonical_extern_port(out, ep, "  ");
    }
    for a in &spec.assumes {
        write_canonical_assume(out, a, "  ");
    }
    for ode in &spec.odes {
        let _ = write!(out, "  ode d({}) / dt == ", ode.var.node);
        write_canonical_expr(out, &ode.rhs.node);
        out.push('\n');
    }
    for rec in &spec.recovers {
        let _ = write!(out, "  recover within {} steps", rec.steps);
        if let Some(ref v) = rec.via_handler {
            let _ = write!(out, " via {}()", v.node);
        }
        out.push('\n');
    }
    for inv in &spec.invariants {
        out.push_str("  invariant ");
        write_canonical_expr(out, &inv.node);
        out.push('\n');
    }
    for h in &spec.hypers {
        write_canonical_hyper(out, h, "  ");
    }
    for h in &spec.handlers {
        write_canonical_handler(out, h);
    }
    out.push_str("}\n");
}

fn write_canonical_protocol(out: &mut String, pr: &ProtocolBlock) {
    let _ = writeln!(out, "protocol {} {{", pr.name.node);
    for uv in &pr.vocab_uses {
        write_canonical_use_vocab(out, uv, "  ");
    }
    for p in &pr.params {
        write_canonical_param(out, p, "  ");
    }
    for r in &pr.roles {
        let _ = writeln!(out, "  role {}", r.node);
    }
    for s in &pr.states {
        write_canonical_state(out, s, "  ");
    }
    for eff in &pr.effects {
        let _ = write!(out, "  effect {}(", eff.name.node);
        for (i, p) in eff.params.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            let _ = write!(out, "{}: ", p.name.node);
            write_canonical_type(out, &p.ty.node);
        }
        out.push_str(")\n");
    }
    for inv in &pr.invariants {
        out.push_str("  invariant ");
        write_canonical_expr(out, &inv.node);
        out.push('\n');
    }
    for h in &pr.hypers {
        write_canonical_hyper(out, h, "  ");
    }
    for step in &pr.steps {
        let tos = step
            .to_roles
            .iter()
            .map(|r| r.node.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let _ = write!(
            out,
            "  step {} from {} to {tos}(",
            step.name.node, step.from_role.node
        );
        for (i, p) in step.params.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            let _ = write!(out, "{}: ", p.name.node);
            write_canonical_type(out, &p.ty.node);
        }
        out.push_str(") -> Result<");
        write_canonical_type(out, &step.ok_type.node);
        out.push_str(", Reject> {\n");
        for w in &step.whens {
            out.push_str("    when ");
            write_canonical_expr(out, &w.node);
            out.push('\n');
        }
        write_canonical_handler_stmts(out, &step.body, "    ");
        out.push_str("  }\n");
    }
    out.push_str("}\n");
}

fn write_canonical_crn(out: &mut String, crn: &CrnSpec) {
    let _ = writeln!(out, "crn {} {{", crn.name.node);
    for uv in &crn.vocab_uses {
        write_canonical_use_vocab(out, uv, "  ");
    }
    for p in &crn.params {
        write_canonical_param(out, p, "  ");
    }
    for en in &crn.enums {
        write_canonical_enum(out, en, "  ");
    }
    for pop in &crn.populations {
        let _ = write!(
            out,
            "  population {}: Bag<{}>",
            pop.name.node, pop.species.node
        );
        if let Some(ref c) = pop.cap {
            out.push('[');
            write_canonical_dim(out, &c.node);
            out.push(']');
        }
        out.push('\n');
    }
    for s in &crn.states {
        write_canonical_state(out, s, "  ");
    }
    for rule in &crn.rules {
        let lhs = rule
            .reactants
            .iter()
            .map(|r| r.node.as_str())
            .collect::<Vec<_>>()
            .join(" + ");
        let rhs = rule
            .products
            .iter()
            .map(|p| p.node.as_str())
            .collect::<Vec<_>>()
            .join(" + ");
        let (rn, rden) = rule.rate.normalized_parts();
        let _ = writeln!(
            out,
            "  rule {}: {lhs} -> {rhs} rate {rn}/{rden}",
            rule.name.node
        );
    }
    for inv in &crn.invariants {
        out.push_str("  invariant ");
        write_canonical_expr(out, &inv.node);
        out.push('\n');
    }
    for e in &crn.ensures {
        out.push_str("  ensure ");
        write_canonical_expr(out, &e.node);
        out.push('\n');
    }
    for h in &crn.handlers {
        write_canonical_handler(out, h);
    }
    out.push_str("}\n");
}

fn write_canonical_compose(
    out: &mut String,
    spec: &ComposeSpec,
    child_bids: &[(String, BehaviorId)],
    effective_max_hops: Option<u64>,
) {
    let prefix = if spec.is_async { "async " } else { "" };
    let _ = writeln!(out, "{prefix}compose {} {{", spec.name.node);
    for uv in &spec.vocab_uses {
        write_canonical_use_vocab(out, uv, "  ");
    }
    let use_count = spec.uses.len().min(child_bids.len());
    for (alias, bid) in &child_bids[..use_count] {
        let _ = writeln!(out, "  use {alias}: behavior({})", bid.to_hex());
    }
    let spawn_bids: HashMap<&str, BehaviorId> = child_bids[use_count..]
        .iter()
        .map(|(a, b)| (a.as_str(), *b))
        .collect();
    for pr in &spec.principals {
        let _ = write!(out, "  principal {}", pr.name.node);
        if let Some(ref c) = pr.count {
            out.push('[');
            write_canonical_dim(out, &c.node);
            out.push(']');
        }
        out.push('\n');
    }
    for ch in &spec.channels {
        let a = if ch.is_async { "async " } else { "" };
        let _ = write!(out, "  channel {}: {a}Chan<", ch.name.node);
        write_canonical_type(out, &ch.elem_ty.node);
        out.push('>');
        for m in &ch.modes {
            let ms = match m {
                ChannelMode::Lossy => "lossy",
                ChannelMode::Duplicating => "duplicating",
                ChannelMode::Reordering => "reordering",
                ChannelMode::Reliable => "reliable",
            };
            let _ = write!(out, " {ms}");
        }
        out.push('\n');
    }
    for nch in &spec.new_channels {
        let _ = write!(out, "  new {}: Chan<", nch.name.node);
        write_canonical_type(out, &nch.elem_ty.node);
        out.push_str(">\n");
    }
    for sp in &spec.spawns {
        let _ = write!(out, "  spawn {}: {}", sp.alias.node, sp.machine.node);
        if let Some(bid) = spawn_bids.get(sp.alias.node.as_str()) {
            let _ = write!(out, " behavior({})", bid.to_hex());
        }
        out.push('(');
        for (i, a) in sp.args.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            write_canonical_expr(out, &a.node);
        }
        out.push_str(")\n");
    }
    if let Some(ref fm) = spec.fault_model {
        let s = match fm.node {
            FaultModel::CrashStop => "crash_stop",
            FaultModel::CrashRecovery => "crash_recovery",
            FaultModel::Byzantine => "byzantine",
        };
        let _ = writeln!(out, "  fault_model {s}");
    }
    if let Some(ref nm) = spec.network_model {
        let s = match nm.node {
            NetworkModel::Synchronous => "synchronous",
            NetworkModel::PartialSynchrony => "partial_synchrony",
            NetworkModel::Asynchronous => "asynchronous",
        };
        let _ = writeln!(out, "  network_model {s}");
    }
    for am in &spec.at_most {
        let _ = write!(out, "  at_most {} of {} faulty", am.faulty, am.total);
        if let Some(ref p) = am.among {
            let _ = write!(out, " among {}", p.node);
        }
        out.push('\n');
    }
    for r in &spec.routes {
        let src_p = r
            .src_params
            .iter()
            .map(|p| p.node.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let dst_a = r
            .dst_args
            .iter()
            .map(|a| a.node.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(
            out,
            "  route {}.{}({src_p}) -> {}.{}({dst_a})",
            r.src_alias.node, r.src_effect.node, r.dst_alias.node, r.dst_handler.node
        );
    }
    for eh in &spec.exposed_handlers {
        let _ = write!(out, "  expose on {}(", eh.name.node);
        for (i, p) in eh.params.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            let _ = write!(out, "{}: ", p.name.node);
            write_canonical_type(out, &p.ty.node);
        }
        let dst_a = eh
            .dst_args
            .iter()
            .map(|a| a.node.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(
            out,
            ") -> {}.{}({dst_a})",
            eh.dst_alias.node, eh.dst_handler.node
        );
    }
    for ee in &spec.exposed_effects {
        let ext = ee
            .external_name
            .as_ref()
            .map_or(ee.src_effect.node.as_str(), |s| s.node.as_str());
        let _ = writeln!(
            out,
            "  expose effect {}.{} as {ext}",
            ee.src_alias.node, ee.src_effect.node
        );
    }
    for u in &spec.utilities {
        let _ = write!(out, "  utility {}(", u.principal.node);
        for (i, p) in u.params.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            let _ = write!(out, "{}: ", p.name.node);
            write_canonical_type(out, &p.ty.node);
        }
        out.push_str(") = ");
        write_canonical_expr(out, &u.expr.node);
        out.push('\n');
    }
    for ens in &spec.ensures {
        match ens {
            ComposeEnsureClause::IncentiveCompatible { principal, .. } => {
                let _ = writeln!(out, "  ensure incentive_compatible({})", principal.node);
            }
            ComposeEnsureClause::NashEquilibrium { .. } => {
                out.push_str("  ensure nash_equilibrium\n");
            }
            ComposeEnsureClause::Accountable {
                principal, pred, ..
            } => {
                let _ = write!(out, "  ensure accountable({}, ", principal.node);
                write_canonical_expr(out, &pred.node);
                out.push_str(")\n");
            }
            ComposeEnsureClause::Expr(e) => {
                out.push_str("  ensure ");
                write_canonical_expr(out, &e.node);
                out.push('\n');
            }
        }
    }
    for rf in &spec.refines {
        let _ = writeln!(out, "  refines {}", rf.node);
    }
    for inv in &spec.invariants {
        out.push_str("  invariant ");
        write_canonical_expr(out, &inv.node);
        out.push('\n');
    }
    for h in &spec.hypers {
        write_canonical_hyper(out, h, "  ");
    }
    if let Some(mh) = effective_max_hops.or_else(|| spec.max_hops.first().map(|m| m.node)) {
        let _ = writeln!(out, "  max_hops {mh}");
    }
    out.push_str("}\n");
}

fn write_canonical_lvalue(out: &mut String, target: &LValue) {
    match target {
        LValue::Var(v) => out.push_str(&v.node),
        LValue::Index { array, index, .. } => {
            out.push_str(&array.node);
            out.push('[');
            write_canonical_expr(out, &index.node);
            out.push(']');
        }
        LValue::Chain { base, segments, .. } => {
            out.push_str(&base.node);
            for seg in segments {
                match seg {
                    LValueSegment::Field(f) => {
                        out.push('.');
                        out.push_str(&f.node);
                    }
                    LValueSegment::Index(idx) => {
                        out.push('[');
                        write_canonical_expr(out, &idx.node);
                        out.push(']');
                    }
                }
            }
        }
    }
}

fn write_canonical_handler(out: &mut String, h: &OnHandler) {
    let _ = write!(out, "  on {}(", h.name.node);
    for (i, p) in h.params.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{}: ", p.name.node);
        write_canonical_type(out, &p.ty.node);
    }
    out.push_str(") -> Result<");
    write_canonical_type(out, &h.ok_type.node);
    out.push_str(", Reject> {\n");
    write_canonical_handler_stmts(out, &h.body, "    ");
    out.push_str("  }\n");
}

fn write_canonical_handler_stmts(out: &mut String, stmts: &[HandlerStmt], indent: &str) {
    for stmt in stmts {
        match stmt {
            HandlerStmt::Require(e) => {
                let _ = write!(out, "{indent}require ");
                write_canonical_expr(out, &e.node);
                out.push('\n');
            }
            HandlerStmt::Ensure(e) => {
                let _ = write!(out, "{indent}ensure ");
                write_canonical_expr(out, &e.node);
                out.push('\n');
            }
            HandlerStmt::Let { name, value, .. } => {
                let _ = write!(out, "{indent}let {} = ", name.node);
                write_canonical_expr(out, &value.node);
                out.push('\n');
            }
            HandlerStmt::Pick {
                var,
                lo,
                hi,
                pred,
                tie,
                ..
            } => {
                let _ = write!(out, "{indent}pick {} in ", var.node);
                write_canonical_expr(out, &lo.node);
                out.push_str("..");
                write_canonical_expr(out, &hi.node);
                out.push_str(" where ");
                write_canonical_expr(out, &pred.node);
                let effective_tie = match tie {
                    None | Some(PickTiePolicy::Any) => "any",
                    Some(PickTiePolicy::Smallest) => "smallest",
                    Some(PickTiePolicy::Largest) => "largest",
                };
                let _ = writeln!(out, " tie {effective_tie}");
            }
            HandlerStmt::Declassify {
                expr,
                to_principal,
                when_cond,
                ..
            } => {
                let _ = write!(out, "{indent}declassify ");
                write_canonical_expr(out, &expr.node);
                if let Some(p) = to_principal {
                    let _ = write!(out, " to {}", p.node);
                }
                if let Some(w) = when_cond {
                    out.push_str(" when ");
                    write_canonical_expr(out, &w.node);
                }
                out.push('\n');
            }
            HandlerStmt::PersistBarrier { .. } => {
                let _ = writeln!(out, "{indent}persist_barrier");
            }
            HandlerStmt::Next { target, value, .. } => {
                let _ = write!(out, "{indent}next ");
                write_canonical_lvalue(out, target);
                out.push_str(" = ");
                write_canonical_expr(out, &value.node);
                out.push('\n');
            }
            HandlerStmt::Emit { port, args, .. } => {
                let _ = write!(out, "{indent}emit {}(", port.node);
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    write_canonical_expr(out, &a.node);
                }
                out.push_str(")\n");
            }
            HandlerStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let _ = write!(out, "{indent}if ");
                write_canonical_expr(out, &cond.node);
                out.push_str(" {\n");
                let sub = format!("{indent}  ");
                write_canonical_handler_stmts(out, then_body, &sub);
                if let Some(eb) = else_body {
                    let _ = writeln!(out, "{indent}}} else {{");
                    write_canonical_handler_stmts(out, eb, &sub);
                }
                let _ = writeln!(out, "{indent}}}");
            }
            HandlerStmt::Reply { kind, .. } => match kind {
                ReplyKind::Ok(e) => {
                    let _ = write!(out, "{indent}reply ok(");
                    write_canonical_expr(out, &e.node);
                    out.push_str(")\n");
                }
                ReplyKind::Reject => {
                    let _ = writeln!(out, "{indent}reply reject");
                }
            },
            HandlerStmt::Label(_) => {}
        }
    }
}

fn write_canonical_dim(out: &mut String, dim: &DimExpr) {
    match dim {
        DimExpr::Lit(v) => {
            let _ = write!(out, "{v}");
        }
        DimExpr::Param(name) => out.push_str(name),
    }
}

pub(crate) fn canonical_type_string(ty: &TypeExpr) -> String {
    let mut out = String::new();
    write_canonical_type(&mut out, ty);
    out
}

fn write_canonical_type(out: &mut String, ty: &TypeExpr) {
    match ty {
        TypeExpr::U64 => out.push_str("U64"),
        TypeExpr::Bool => out.push_str("Bool"),
        TypeExpr::Unit => out.push_str("Unit"),
        TypeExpr::U8 => out.push_str("U8"),
        TypeExpr::I64 => out.push_str("I64"),
        TypeExpr::Rat => out.push_str("Rat"),
        TypeExpr::Real { eps: None } => out.push_str("Real"),
        TypeExpr::Real { eps: Some(r) } => {
            let (n, den) = r.normalized_parts();
            let _ = write!(out, "Real +- {n}/{den}");
        }
        TypeExpr::Fixed { scale } => {
            let _ = write!(out, "Fixed<{scale}>");
        }
        TypeExpr::Entropy => out.push_str("Entropy"),
        TypeExpr::Bytes { min_len, max_len } => {
            out.push_str("Bytes");
            if let Some(mn) = min_len {
                out.push('[');
                write_canonical_dim(out, &mn.node);
                if let Some(mx) = max_len
                    && mx.node != mn.node
                {
                    out.push_str("..");
                    write_canonical_dim(out, &mx.node);
                }
                out.push(']');
            }
        }
        TypeExpr::ArrayU64 { min_len, max_len } => {
            out.push_str("Array<U64>[");
            write_canonical_dim(out, &min_len.node);
            if min_len.node != max_len.node {
                out.push_str("..");
                write_canonical_dim(out, &max_len.node);
            }
            out.push(']');
        }
        TypeExpr::Array {
            elem,
            min_len,
            max_len,
        } => {
            out.push_str("Array<");
            write_canonical_type(out, &elem.node);
            out.push_str(">[");
            write_canonical_dim(out, &min_len.node);
            if min_len.node != max_len.node {
                out.push_str("..");
                write_canonical_dim(out, &max_len.node);
            }
            out.push(']');
        }
        TypeExpr::Bitset { width } => {
            out.push_str("Bitset<");
            write_canonical_dim(out, &width.node);
            out.push('>');
        }
        TypeExpr::Map { key, val, cap } => {
            out.push_str("Map<");
            write_canonical_type(out, &key.node);
            out.push_str(", ");
            write_canonical_type(out, &val.node);
            out.push('>');
            if let Some(c) = cap {
                out.push('[');
                write_canonical_dim(out, &c.node);
                out.push(']');
            }
        }
        TypeExpr::Set { elem, cap } => {
            out.push_str("Set<");
            write_canonical_type(out, &elem.node);
            out.push('>');
            if let Some(c) = cap {
                out.push('[');
                write_canonical_dim(out, &c.node);
                out.push(']');
            }
        }
        TypeExpr::Option { inner } => {
            out.push_str("Option<");
            write_canonical_type(out, &inner.node);
            out.push('>');
        }
        TypeExpr::Result { ok, err } => {
            out.push_str("Result<");
            write_canonical_type(out, &ok.node);
            out.push_str(", ");
            if let Some(e) = err {
                write_canonical_type(out, &e.node);
            } else {
                out.push_str("Reject");
            }
            out.push('>');
        }
        TypeExpr::Dist { inner } => {
            out.push_str("Dist<");
            write_canonical_type(out, &inner.node);
            out.push('>');
        }
        TypeExpr::Bag { species, cap } => {
            let _ = write!(out, "Bag<{}>", species.node);
            if let Some(c) = cap {
                out.push('[');
                write_canonical_dim(out, &c.node);
                out.push(']');
            }
        }
        TypeExpr::Chan { elem } => {
            out.push_str("Chan<");
            write_canonical_type(out, &elem.node);
            out.push('>');
        }
        TypeExpr::Spec { level } => {
            out.push_str("Spec");
            if let Some(l) = level {
                let _ = write!(out, "<{l}>");
            }
        }
        TypeExpr::Cert => out.push_str("Cert"),
        TypeExpr::Named(n) => out.push_str(n),
        TypeExpr::Graded {
            linear,
            inner,
            secrecy,
        } => {
            if *linear {
                out.push_str("linear ");
            }
            write_canonical_type(out, &inner.node);
            if let Some(sec) = secrecy {
                match sec {
                    Secrecy::Secret => out.push_str(" secret"),
                    Secrecy::Public => out.push_str(" public"),
                }
            }
        }
    }
}

const fn binop_sym(op: BinOp) -> &'static str {
    match op {
        BinOp::Iff => "<->",
        BinOp::Implies => "->",
        BinOp::Or => "||",
        BinOp::And => "&&",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        BinOp::BitAnd => "&",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Mod => "%",
    }
}

pub(crate) fn write_canonical_expr(out: &mut String, expr: &Expr) {
    match expr {
        Expr::Int(v) => {
            let _ = write!(out, "{v}");
        }
        Expr::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Expr::Unit => out.push_str("()"),
        Expr::Var(v) => out.push_str(v),
        Expr::FieldAccess { alias, field } => {
            let _ = write!(out, "{}.{}", alias.node, field.node);
        }
        Expr::Index { array, index } => {
            out.push_str(&array.node);
            out.push('[');
            write_canonical_expr(out, &index.node);
            out.push(']');
        }
        Expr::FieldIndex {
            alias,
            field,
            index,
        } => {
            let _ = write!(out, "{}.{}[", alias.node, field.node);
            write_canonical_expr(out, &index.node);
            out.push(']');
        }
        Expr::Len(a) => {
            let _ = write!(out, "len({})", a.node);
        }
        Expr::LenExpr(e) => {
            out.push_str("len(");
            write_canonical_expr(out, &e.node);
            out.push(')');
        }
        Expr::OldVar(v) => {
            let _ = write!(out, "old({})", v.node);
        }
        Expr::OldField { alias, field } => {
            let _ = write!(out, "old({}.{})", alias.node, field.node);
        }
        Expr::OldIndex { array, index } => {
            let _ = write!(out, "old({}[", array.node);
            write_canonical_expr(out, &index.node);
            out.push_str("])");
        }
        Expr::OldFieldIndex {
            alias,
            field,
            index,
        } => {
            let _ = write!(out, "old({}.{}[", alias.node, field.node);
            write_canonical_expr(out, &index.node);
            out.push_str("])");
        }
        Expr::OldExpr(e) => {
            out.push_str("old(");
            write_canonical_expr(out, &e.node);
            out.push(')');
        }
        Expr::Sum(a) => {
            let _ = write!(out, "sum({})", a.node);
        }
        Expr::SumField { alias, field } => {
            let _ = write!(out, "sum({}.{})", alias.node, field.node);
        }
        Expr::SumExpr(e) => {
            out.push_str("sum(");
            write_canonical_expr(out, &e.node);
            out.push(')');
        }
        Expr::SumRange { var, lo, hi, body } => {
            let _ = write!(out, "sum({} in ", var.node);
            write_canonical_expr(out, &lo.node);
            out.push_str("..");
            write_canonical_expr(out, &hi.node);
            out.push_str(": ");
            write_canonical_expr(out, &body.node);
            out.push(')');
        }
        Expr::Bit { target, index } => {
            out.push_str("bit(");
            write_canonical_expr(out, &target.node);
            out.push_str(", ");
            write_canonical_expr(out, &index.node);
            out.push(')');
        }
        Expr::SetBit { target, index } => {
            out.push_str("set_bit(");
            write_canonical_expr(out, &target.node);
            out.push_str(", ");
            write_canonical_expr(out, &index.node);
            out.push(')');
        }
        Expr::ClearBit { target, index } => {
            out.push_str("clear_bit(");
            write_canonical_expr(out, &target.node);
            out.push_str(", ");
            write_canonical_expr(out, &index.node);
            out.push(')');
        }
        Expr::Popcount(target) => {
            out.push_str("popcount(");
            write_canonical_expr(out, &target.node);
            out.push(')');
        }
        Expr::Min { lhs, rhs } => {
            out.push_str("min(");
            write_canonical_expr(out, &lhs.node);
            out.push_str(", ");
            write_canonical_expr(out, &rhs.node);
            out.push(')');
        }
        Expr::Max { lhs, rhs } => {
            out.push_str("max(");
            write_canonical_expr(out, &lhs.node);
            out.push_str(", ");
            write_canonical_expr(out, &rhs.node);
            out.push(')');
        }
        Expr::Log2(inner) => {
            out.push_str("log2(");
            write_canonical_expr(out, &inner.node);
            out.push(')');
        }
        Expr::Count { var, lo, hi, body } => {
            let _ = write!(out, "count({} in ", var.node);
            write_canonical_expr(out, &lo.node);
            out.push_str("..");
            write_canonical_expr(out, &hi.node);
            out.push_str(": ");
            write_canonical_expr(out, &body.node);
            out.push(')');
        }
        Expr::Not(inner) => {
            out.push_str("(!");
            write_canonical_expr(out, &inner.node);
            out.push(')');
        }
        Expr::Neg(inner) => {
            out.push_str("(-");
            write_canonical_expr(out, &inner.node);
            out.push(')');
        }
        Expr::BitNot(inner) => {
            out.push_str("(~");
            write_canonical_expr(out, &inner.node);
            out.push(')');
        }
        Expr::ArrayLit(elems) => {
            out.push('[');
            for (i, e) in elems.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                write_canonical_expr(out, &e.node);
            }
            out.push(']');
        }
        Expr::StructLit { name, fields } => {
            let _ = write!(out, "{} {{", name.node);
            for (i, (k, v)) in fields.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "{}: ", k.node);
                write_canonical_expr(out, &v.node);
            }
            out.push('}');
        }
        Expr::EnumVariant {
            enum_name,
            variant,
            args,
        } => {
            let _ = write!(out, "{}::{}", enum_name.node, variant.node);
            if !args.is_empty() {
                out.push('(');
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    write_canonical_expr(out, &a.node);
                }
                out.push(')');
            }
        }
        Expr::Call { name, args } => {
            let _ = write!(out, "{}(", name.node);
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                write_canonical_expr(out, &a.node);
            }
            out.push(')');
        }
        Expr::PostfixField { base, field } => {
            write_canonical_expr(out, &base.node);
            let _ = write!(out, ".{}", field.node);
        }
        Expr::PostfixIndex { base, index } => {
            write_canonical_expr(out, &base.node);
            out.push('[');
            write_canonical_expr(out, &index.node);
            out.push(']');
        }
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => {
            out.push_str("(if ");
            write_canonical_expr(out, &cond.node);
            out.push_str(" then ");
            write_canonical_expr(out, &then_branch.node);
            out.push_str(" else ");
            write_canonical_expr(out, &else_branch.node);
            out.push(')');
        }
        Expr::Let { var, value, body } => {
            let _ = write!(out, "(let {} = ", var.node);
            write_canonical_expr(out, &value.node);
            out.push_str(" in ");
            write_canonical_expr(out, &body.node);
            out.push(')');
        }
        Expr::Forall { var, lo, hi, body } => {
            let _ = write!(out, "(forall {} in ", var.node);
            write_canonical_expr(out, &lo.node);
            out.push_str("..");
            write_canonical_expr(out, &hi.node);
            out.push_str(": ");
            write_canonical_expr(out, &body.node);
            out.push(')');
        }
        Expr::Exists { var, lo, hi, body } => {
            let _ = write!(out, "(exists {} in ", var.node);
            write_canonical_expr(out, &lo.node);
            out.push_str("..");
            write_canonical_expr(out, &hi.node);
            out.push_str(": ");
            write_canonical_expr(out, &body.node);
            out.push(')');
        }
        Expr::ForallTyped { binders, body } => {
            out.push_str("(forall ");
            for (i, (v, t)) in binders.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "{}: ", v.node);
                write_canonical_type(out, &t.node);
            }
            out.push_str(": ");
            write_canonical_expr(out, &body.node);
            out.push(')');
        }
        Expr::ExistsTyped { binders, body } => {
            out.push_str("(exists ");
            for (i, (v, t)) in binders.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "{}: ", v.node);
                write_canonical_type(out, &t.node);
            }
            out.push_str(": ");
            write_canonical_expr(out, &body.node);
            out.push(')');
        }
        Expr::NewChan(ty) => {
            out.push_str("new Chan<");
            write_canonical_type(out, &ty.node);
            out.push('>');
        }
        Expr::Prob(e) => {
            out.push_str("prob(");
            write_canonical_expr(out, &e.node);
            out.push(')');
        }
        Expr::Expected(e) => {
            out.push_str("expected(");
            write_canonical_expr(out, &e.node);
            out.push(')');
        }
        Expr::DistOver { target, over } => {
            out.push_str("Dist(");
            write_canonical_expr(out, &target.node);
            out.push_str(" over ");
            for (i, o) in over.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                write_canonical_expr(out, &o.node);
            }
            out.push(')');
        }
        Expr::DoIntervene { run, var, value } => {
            out.push_str("do(");
            if let Some(r) = run {
                let _ = write!(out, "{}, ", r.node);
            }
            let _ = write!(out, "{} = ", var.node);
            write_canonical_expr(out, &value.node);
            out.push(')');
        }
        Expr::HappensBefore { first, second } => {
            out.push_str("happens_before(");
            write_canonical_expr(out, &first.node);
            out.push_str(", ");
            write_canonical_expr(out, &second.node);
            out.push(')');
        }
        Expr::Always(e) => {
            out.push_str("always(");
            write_canonical_expr(out, &e.node);
            out.push(')');
        }
        Expr::Eventually(e) => {
            out.push_str("eventually(");
            write_canonical_expr(out, &e.node);
            out.push(')');
        }
        Expr::Until { lhs, rhs } => {
            out.push_str("until(");
            write_canonical_expr(out, &lhs.node);
            out.push_str(", ");
            write_canonical_expr(out, &rhs.node);
            out.push(')');
        }
        Expr::Fair(e) => {
            out.push_str("fair(");
            write_canonical_expr(out, &e.node);
            out.push(')');
        }
        Expr::Knows { principal, pred } => {
            let _ = write!(out, "knows({}, ", principal.node);
            write_canonical_expr(out, &pred.node);
            out.push(')');
        }
        Expr::CommonKnowledge(e) => {
            out.push_str("common_knowledge(");
            write_canonical_expr(out, &e.node);
            out.push(')');
        }
        Expr::FrameOwns(e) => {
            out.push_str("owns(");
            write_canonical_expr(out, &e.node);
            out.push(')');
        }
        Expr::FrameRegion { base, len } => {
            out.push_str("region(");
            write_canonical_expr(out, &base.node);
            out.push_str(", ");
            write_canonical_expr(out, &len.node);
            out.push(')');
        }
        Expr::FrameEmp => out.push_str("emp"),
        Expr::FrameDisjoint { lhs, rhs } => {
            out.push_str("disjoint(");
            write_canonical_expr(out, &lhs.node);
            out.push_str(", ");
            write_canonical_expr(out, &rhs.node);
            out.push(')');
        }
        Expr::Binary { op, lhs, rhs } => {
            let sym = binop_sym(*op);
            out.push('(');
            write_canonical_expr(out, &lhs.node);
            let _ = write!(out, " {sym} ");
            write_canonical_expr(out, &rhs.node);
            out.push(')');
        }
    }
}

// ---------------------------------------------------------------------------
// Deterministic Zoomable Controlled-English Audit Projection
// (`[PROVED]` / `[ASSUMED]` / `[CRITIC]` badges)
// ---------------------------------------------------------------------------

/// Renders a deterministic, human-auditable controlled-English reading (`AuditZoom::Full`)
/// derived solely from the formal specification clauses (strictly ignoring comments and
/// untrusted `label` prose), tagged with `[PROVED]`, `[ASSUMED]`, and `[CRITIC]` badges.
pub fn render_english_audit(
    file: &SpecFile,
    lowered: &LoweredSpec,
    explicit_step_budget: Option<&BudgetExprAst>,
) -> String {
    render_english_audit_zoomed(file, lowered, explicit_step_budget, AuditZoom::Full)
}

/// Renders Zoomable Controlled-English audit output at `AuditZoom::Summary` (Zoom Level 0:
/// concise executive contract grouped by `[PROVED]`/`[ASSUMED]`/`[CRITIC]` badges and `vocab`
/// boundaries) or `AuditZoom::Full` (Zoom Level 1: full expanded mathematical clauses).
pub fn render_english_audit_zoomed(
    file: &SpecFile,
    lowered: &LoweredSpec,
    explicit_step_budget: Option<&BudgetExprAst>,
    zoom: AuditZoom,
) -> String {
    match zoom {
        AuditZoom::Summary => render_summary_english(file, lowered, explicit_step_budget),
        AuditZoom::Full => render_full_english(file, lowered, explicit_step_budget),
    }
}

/// Escapes an untrusted user string onto a single safe line so no string literal
/// (e.g. `critic.dataset`, `sink_endpoint`) can inject fake audit lines or `[PROVED]` badges.
fn escape_audit_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for b in s.bytes() {
        match b {
            b'\\' => out.push_str("\\\\"),
            b'"' => out.push_str("\\\""),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            0x20..=0x7e => out.push(b as char),
            other => {
                let _ = write!(out, "\\x{other:02x}");
            }
        }
    }
    out
}

fn describe_deploy_metric_value(val: &DeployMetricValue) -> String {
    match val {
        DeployMetricValue::Duration(dl) => format!("{} {}", dl.value, dl.unit.as_str()),
        DeployMetricValue::Size(sz) => format!("{} {}", sz.value, sz.unit.as_str()),
        DeployMetricValue::Rat(r) => {
            let (n, den) = r.normalized_parts();
            format!("{n}/{den}")
        }
    }
}

fn render_summary_english(
    file: &SpecFile,
    lowered: &LoweredSpec,
    explicit_step_budget: Option<&BudgetExprAst>,
) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "=== Executive Contract Summary (Zoom Level 0): \"{}\" ===",
        lowered.name()
    );

    // Collect vocab imports, extern ports / assumptions, proved counts, critic objectives, SLA reqs.
    let mut vocabs: Vec<String> = Vec::new();
    let mut assumed_lines: Vec<String> = Vec::new();
    let mut proved_lines: Vec<String> = Vec::new();
    let mut critic_lines: Vec<String> = Vec::new();
    let mut deploy_sla_lines: Vec<String> = Vec::new();

    for item in &file.items {
        match item {
            TopItem::Import(imp) => push_unique_str(&mut vocabs, &imp.name.node),
            TopItem::UseVocab(uv) => push_unique_str(&mut vocabs, &uv.name.node),
            TopItem::ExternPort(ep) => {
                for a in &ep.assumes {
                    assumed_lines.push(format!(
                        "[ASSUMED] External port \"{}\": {}.",
                        ep.name.node,
                        describe_expr(&a.expr.node)
                    ));
                }
            }
            TopItem::Defaults(d) => {
                deploy_sla_lines.push(format!(
                    "Constitutional defaults \"{}\" ({} flag(s); configuration only, not an executable proof target).",
                    d.name.node,
                    d.entries.len()
                ));
            }
            TopItem::Vocab(vb) => {
                deploy_sla_lines.push(format!(
                    "Domain vocabulary \"{}\" ({} declaration(s); trust boundaries and reusable definitions).",
                    vb.name.node,
                    vb.items.len()
                ));
                for vi in &vb.items {
                    match vi {
                        VocabItem::UseVocab(uv) => push_unique_str(&mut vocabs, &uv.name.node),
                        VocabItem::ExternPort(ep) => {
                            for a in &ep.assumes {
                                assumed_lines.push(format!(
                                    "[ASSUMED] Vocab \"{}\" extern port \"{}\": {}.",
                                    vb.name.node,
                                    ep.name.node,
                                    describe_expr(&a.expr.node)
                                ));
                            }
                        }
                        VocabItem::Assume(a) => {
                            assumed_lines.push(format!(
                                "[ASSUMED] Vocab \"{}\": {}.",
                                vb.name.node,
                                describe_expr(&a.expr.node)
                            ));
                        }
                        _ => {}
                    }
                }
            }
            TopItem::Pure(p) => {
                for uv in &p.vocab_uses {
                    push_unique_str(&mut vocabs, &uv.name.node);
                }
                proved_lines.push(format!(
                    "[PROVED] Pure spec \"{}\" enforces {} postcondition(s) and {} hyperproperty clause(s).",
                    p.name.node,
                    p.ensures.len(),
                    p.hypers.len()
                ));
            }
            TopItem::Machine(m) => {
                for uv in &m.vocab_uses {
                    push_unique_str(&mut vocabs, &uv.name.node);
                }
                for ep in &m.extern_ports {
                    for a in &ep.assumes {
                        assumed_lines.push(format!(
                            "[ASSUMED] External port \"{}\": {}.",
                            ep.name.node,
                            describe_expr(&a.expr.node)
                        ));
                    }
                }
                for a in &m.assumes {
                    assumed_lines.push(format!("[ASSUMED] {}.", describe_expr(&a.expr.node)));
                }
                proved_lines.push(format!(
                    "[PROVED] Machine \"{}\" preserves {} invariant(s) across {} handler(s) with atomic rollback on rejection.",
                    m.name.node,
                    m.invariants.len(),
                    m.handlers.len()
                ));
                for rec in &m.recovers {
                    proved_lines.push(format!(
                        "[PROVED] Self-stabilizes from any corrupted state within {} step(s).",
                        rec.steps
                    ));
                }
                if !m.hypers.is_empty() {
                    proved_lines.push(format!(
                        "[PROVED] Satisfies {} 2-run hyperproperty rule(s).",
                        m.hypers.len()
                    ));
                }
            }
            TopItem::Stream(s) => {
                for uv in &s.vocab_uses {
                    push_unique_str(&mut vocabs, &uv.name.node);
                }
                proved_lines.push(format!(
                    "[PROVED] Productive coinductive stream \"{}\" preserves {} invariant(s) and emits every chunk within finite step bound.",
                    s.name.node,
                    s.invariants.len()
                ));
            }
            TopItem::Relate(r) => {
                for uv in &r.vocab_uses {
                    push_unique_str(&mut vocabs, &uv.name.node);
                }
                proved_lines.push(format!(
                    "[PROVED] Bidirectional relation \"{}\" proves {} ensure(s) and {} round-trip theorem(s).",
                    r.name.node,
                    r.ensures.len(),
                    r.roundtrips.len()
                ));
            }
            TopItem::Protocol(pr) => {
                for uv in &pr.vocab_uses {
                    push_unique_str(&mut vocabs, &uv.name.node);
                }
                proved_lines.push(format!(
                    "[PROVED] Multiparty protocol \"{}\" enforces {} invariant(s) over {} step(s).",
                    pr.name.node,
                    pr.invariants.len(),
                    pr.steps.len()
                ));
            }
            TopItem::Compose(c) => {
                for uv in &c.vocab_uses {
                    push_unique_str(&mut vocabs, &uv.name.node);
                }
                for am in &c.at_most {
                    let among_s = am
                        .among
                        .as_ref()
                        .map_or_else(String::new, |p| format!(" among {}", p.node));
                    assumed_lines.push(format!(
                        "[ASSUMED] Fault bound: at most {} of {} faulty{among_s}.",
                        am.faulty, am.total
                    ));
                }
                proved_lines.push(format!(
                    "[PROVED] {}Composition \"{}\" enforces {} invariant(s) across {} child machine(s).",
                    if c.is_async { "Async " } else { "" },
                    c.name.node,
                    c.invariants.len(),
                    c.uses.len() + c.spawns.len()
                ));
            }
            TopItem::Crn(crn) => {
                for uv in &crn.vocab_uses {
                    push_unique_str(&mut vocabs, &uv.name.node);
                }
                proved_lines.push(format!(
                    "[PROVED] CRN swarm \"{}\" enforces {} invariant(s) over {} reaction rule(s).",
                    crn.name.node,
                    crn.invariants.len(),
                    crn.rules.len()
                ));
            }
            TopItem::Hyperproperty(hp) => {
                proved_lines.push(format!(
                    "[PROVED] Top-level hyperproperty \"{}\" on \"{}\".",
                    hp.name.node, hp.target.node
                ));
            }
            TopItem::Deploy(d) => {
                for c in &d.critics {
                    let ds = c
                        .dataset
                        .as_ref()
                        .map_or_else(|| "unspecified".to_string(), |s| escape_audit_str(&s.node));
                    critic_lines.push(format!(
                        "[CRITIC] Critic \"{}\" on dataset \"{ds}\" (min_samples={}).",
                        c.name.node,
                        c.min_samples.unwrap_or(0)
                    ));
                }
                for o in &d.optimizes {
                    let goals = o
                        .goals
                        .iter()
                        .map(|g| format!("{} {}", g.dir.as_str(), g.metric.node))
                        .collect::<Vec<_>>()
                        .join(", ");
                    critic_lines.push(format!(
                        "[CRITIC] Optimize {}({goals}).",
                        if o.is_pareto { "pareto" } else { "single" }
                    ));
                }
                for req in &d.requires {
                    let val_s = describe_deploy_metric_value(&req.value);
                    let under_s = req
                        .under
                        .as_ref()
                        .map_or_else(String::new, |u| format!(" under {}", u.node));
                    if let Some(ref conf) = req.confidence {
                        let (cn, cd) = conf.normalized_parts();
                        critic_lines.push(format!(
                            "[CRITIC] Statistical gate on metric \"{}\" {} {val_s} (confidence >= {cn}/{cd}){under_s}.",
                            req.metric.node,
                            binop_sym(req.op)
                        ));
                    } else {
                        deploy_sla_lines.push(format!(
                            "Deployment SLA requirement: {} {} {val_s}{under_s}.",
                            req.metric.node,
                            binop_sym(req.op)
                        ));
                    }
                }
            }
            _ => {}
        }
    }

    if !vocabs.is_empty() {
        let _ = writeln!(out, "Vocabularies: {}.", vocabs.join(", "));
        // Imported external vocabularies carry external trust boundaries marked [ASSUMED].
        let local_vocabs: Vec<&str> = file
            .items
            .iter()
            .filter_map(|i| match i {
                TopItem::Vocab(v) => Some(v.name.node.as_str()),
                _ => None,
            })
            .collect();
        for v in &vocabs {
            if !local_vocabs.contains(&v.as_str()) {
                assumed_lines.push(format!(
                    "[ASSUMED] External vocabulary boundary \"{v}\" imported (external port/assumption contracts audited in vocab {v})."
                ));
            }
        }
    }

    for line in &proved_lines {
        let _ = writeln!(out, "{line}");
    }
    if !assumed_lines.is_empty() {
        out.push_str("External Trust Boundary:\n");
        for line in &assumed_lines {
            let _ = writeln!(out, "  {line}");
        }
    }
    if !critic_lines.is_empty() {
        out.push_str("Empirical Objectives:\n");
        for line in &critic_lines {
            let _ = writeln!(out, "  {line}");
        }
    }
    for line in &deploy_sla_lines {
        let _ = writeln!(out, "{line}");
    }
    render_budget_english(
        &mut out,
        lowered.budget_expr(),
        if lowered.is_pure() {
            None
        } else {
            Some(lowered.max_effects())
        },
        explicit_step_budget,
    );
    out
}

fn render_full_english(
    file: &SpecFile,
    lowered: &LoweredSpec,
    explicit_step_budget: Option<&BudgetExprAst>,
) -> String {
    let mut out = String::new();
    let is_extended_behavior = file.has_extended_behavior();

    // Render top-level metadata, defaults, parameters, principals, ADTs, defs, inductives,
    // and external ports so Zoom Level 1 is strictly a superset of Zoom Level 0.
    let mut imported_vocabs: Vec<String> = Vec::new();
    for item in &file.items {
        match item {
            TopItem::Import(imp) => push_unique_str(&mut imported_vocabs, &imp.name.node),
            TopItem::UseVocab(uv) => push_unique_str(&mut imported_vocabs, &uv.name.node),
            TopItem::Stratified(s) => {
                let _ = writeln!(out, "Stratification level: {}.", s.level);
            }
            TopItem::Defaults(d) => {
                render_defaults_english(&mut out, d);
            }
            TopItem::Param(p) if is_extended_behavior => {
                let _ = writeln!(
                    out,
                    "Top-level parameter \"{}\": {} = {}.",
                    p.name.node,
                    describe_type(&p.ty.node),
                    describe_expr(&p.expr.node)
                );
            }
            TopItem::Principal(pr) => {
                if let Some(ref c) = pr.count {
                    let _ = writeln!(
                        out,
                        "Principal role \"{}\"[{}].",
                        pr.name.node,
                        describe_dim(&c.node)
                    );
                } else {
                    let _ = writeln!(out, "Principal role \"{}\".", pr.name.node);
                }
            }
            TopItem::Struct(st) => {
                let lin = if st.is_linear {
                    "Linear struct"
                } else {
                    "Struct"
                };
                let fields_s = st
                    .fields
                    .iter()
                    .map(|f| format!("{}: {}", f.name.node, describe_type_short(&f.ty.node)))
                    .collect::<Vec<_>>()
                    .join(", ");
                let _ = writeln!(out, "{lin} \"{}\" {{ {fields_s} }}.", st.name.node);
            }
            TopItem::Enum(en) => {
                let vars_s = en
                    .variants
                    .iter()
                    .map(|v| v.name.node.as_str())
                    .collect::<Vec<_>>()
                    .join(", ");
                let _ = writeln!(out, "Enum \"{}\" {{ {vars_s} }}.", en.name.node);
            }
            TopItem::Def(d) => {
                let params_s = d
                    .params
                    .iter()
                    .map(|p| format!("{}: {}", p.name.node, describe_type_short(&p.ty.node)))
                    .collect::<Vec<_>>()
                    .join(", ");
                let _ = writeln!(
                    out,
                    "Definition \"{}\"({params_s}) -> {} = {}.",
                    d.name.node,
                    describe_type_short(&d.ret_ty.node),
                    describe_expr(&d.body.node)
                );
            }
            TopItem::Inductive(ind) => {
                let _ = writeln!(
                    out,
                    "Inductive predicate \"{}\" ({} rule(s)).",
                    ind.name.node,
                    ind.rules.len()
                );
            }
            TopItem::ExternPort(ep) => render_extern_port_english(&mut out, ep),
            TopItem::Vocab(vb) => {
                for vi in &vb.items {
                    if let VocabItem::UseVocab(uv) = vi {
                        push_unique_str(&mut imported_vocabs, &uv.name.node);
                    }
                }
            }
            _ => {}
        }
    }

    // Track which behavioral blocks have already been rendered as primary (or as compose children)
    // so secondary specs in multi-spec files are never hidden in Zoom Level 1!
    let mut rendered_primary = false;
    let mut rendered_primary_name: Option<String> = None;
    let mut rendered_vocab_primary: Option<&str> = None;
    let mut rendered_compose_children: HashSet<&str> = HashSet::new();

    if is_extended_behavior {
        for item in &file.items {
            match item {
                TopItem::Stream(s) if s.name.node == lowered.name() => {
                    render_stream_english(&mut out, s, lowered, explicit_step_budget);
                    rendered_primary = true;
                    rendered_primary_name = Some(s.name.node.clone());
                    break;
                }
                TopItem::Relate(r) if r.name.node == lowered.name() => {
                    render_relate_english(&mut out, r, lowered, explicit_step_budget);
                    rendered_primary = true;
                    rendered_primary_name = Some(r.name.node.clone());
                    break;
                }
                TopItem::Protocol(pr) if pr.name.node == lowered.name() => {
                    render_protocol_english(&mut out, pr, lowered, explicit_step_budget);
                    rendered_primary = true;
                    rendered_primary_name = Some(pr.name.node.clone());
                    break;
                }
                TopItem::Crn(crn) if crn.name.node == lowered.name() => {
                    render_crn_english(&mut out, crn, lowered, explicit_step_budget);
                    rendered_primary = true;
                    rendered_primary_name = Some(crn.name.node.clone());
                    break;
                }
                TopItem::Vocab(vb) if vb.name.node == lowered.name() => {
                    render_vocab_english(&mut out, vb);
                    rendered_primary = true;
                    rendered_primary_name = Some(vb.name.node.clone());
                    rendered_vocab_primary = Some(vb.name.node.as_str());
                    break;
                }
                TopItem::Defaults(d) if d.name.node == lowered.name() => {
                    rendered_primary = true;
                    rendered_primary_name = Some(d.name.node.clone());
                    break;
                }
                _ => {}
            }
        }
    }

    if !rendered_primary {
        match lowered {
            LoweredSpec::Pure(_) => {
                if let Some(p) = file.items.iter().find_map(|item| match item {
                    TopItem::Pure(p) if p.name.node == lowered.name() => Some(p),
                    _ => None,
                }) {
                    render_pure_english(
                        &mut out,
                        p,
                        lowered,
                        explicit_step_budget,
                        is_extended_behavior,
                    );
                    rendered_primary_name = Some(p.name.node.clone());
                }
            }
            LoweredSpec::Machine(_) => {
                if let Some(m) = file.items.iter().find_map(|item| match item {
                    TopItem::Machine(m) if m.name.node == lowered.name() => Some(m),
                    _ => None,
                }) {
                    render_machine_english(
                        &mut out,
                        m,
                        lowered,
                        explicit_step_budget,
                        is_extended_behavior,
                    );
                    rendered_primary_name = Some(m.name.node.clone());
                }
            }
            LoweredSpec::Compose(_) => {
                if let Some(c) = file.items.iter().find_map(|item| match item {
                    TopItem::Compose(c) if c.name.node == lowered.name() => Some(c),
                    _ => None,
                }) {
                    for u in &c.uses {
                        rendered_compose_children.insert(u.machine.node.as_str());
                    }
                    for sp in &c.spawns {
                        rendered_compose_children.insert(sp.machine.node.as_str());
                    }
                    render_compose_english(
                        &mut out,
                        file,
                        c,
                        lowered,
                        explicit_step_budget,
                        is_extended_behavior,
                    );
                    rendered_primary_name = Some(c.name.node.clone());
                }
            }
        }
    }

    // Render all secondary behavioral specs in multi-spec files so Zoom Level 1 stays consistent
    // with Zoom Level 0!
    if is_extended_behavior {
        for item in &file.items {
            match item {
                TopItem::Pure(p)
                    if rendered_primary_name.as_deref() != Some(p.name.node.as_str()) =>
                {
                    render_pure_english(&mut out, p, lowered, explicit_step_budget, true);
                }
                TopItem::Machine(m)
                    if rendered_primary_name.as_deref() != Some(m.name.node.as_str())
                        && !rendered_compose_children.contains(m.name.node.as_str()) =>
                {
                    render_machine_english(&mut out, m, lowered, explicit_step_budget, true);
                }
                TopItem::Stream(s)
                    if rendered_primary_name.as_deref() != Some(s.name.node.as_str()) =>
                {
                    render_stream_english(&mut out, s, lowered, explicit_step_budget);
                }
                TopItem::Relate(r)
                    if rendered_primary_name.as_deref() != Some(r.name.node.as_str()) =>
                {
                    render_relate_english(&mut out, r, lowered, explicit_step_budget);
                }
                TopItem::Protocol(pr)
                    if rendered_primary_name.as_deref() != Some(pr.name.node.as_str()) =>
                {
                    render_protocol_english(&mut out, pr, lowered, explicit_step_budget);
                }
                TopItem::Crn(crn)
                    if rendered_primary_name.as_deref() != Some(crn.name.node.as_str()) =>
                {
                    render_crn_english(&mut out, crn, lowered, explicit_step_budget);
                }
                _ => {}
            }
        }
    }

    // Always render ALL TopItem::Vocab blocks even when another block is primary.
    for item in &file.items {
        if let TopItem::Vocab(vb) = item
            && rendered_vocab_primary != Some(vb.name.node.as_str())
        {
            render_vocab_english(&mut out, vb);
        }
    }

    // Collect vocab imports declared inside primary/secondary blocks too.
    for item in &file.items {
        let uvs: &[crate::ast::UseVocabDecl] = match item {
            TopItem::Pure(p) => &p.vocab_uses,
            TopItem::Machine(m) => &m.vocab_uses,
            TopItem::Stream(s) => &s.vocab_uses,
            TopItem::Relate(r) => &r.vocab_uses,
            TopItem::Protocol(p) => &p.vocab_uses,
            TopItem::Compose(c) => &c.vocab_uses,
            TopItem::Crn(c) => &c.vocab_uses,
            _ => &[],
        };
        for uv in uvs {
            if !imported_vocabs.contains(&uv.name.node) {
                imported_vocabs.push(uv.name.node.clone());
            }
        }
    }

    let local_vocabs: Vec<&str> = file
        .items
        .iter()
        .filter_map(|i| match i {
            TopItem::Vocab(v) => Some(v.name.node.as_str()),
            _ => None,
        })
        .collect();
    let resolved_ext_vocabs: HashMap<String, VocabBlock> = resolve_vocabs_for_file(file, None)
        .map(|rv| {
            rv.external_vocabs
                .into_iter()
                .map(|vb| (vb.name.node.clone(), vb))
                .collect()
        })
        .unwrap_or_default();
    for v in &imported_vocabs {
        if !local_vocabs.contains(&v.as_str()) {
            let _ = writeln!(
                out,
                "[ASSUMED] External vocabulary trust boundary \"{v}\" imported."
            );
            if let Some(ext_vb) = resolved_ext_vocabs.get(v.as_str()) {
                render_vocab_english(&mut out, ext_vb);
            }
        }
    }

    // Render top-level hyperproperty blocks ([PROVED]).
    for item in &file.items {
        if let TopItem::Hyperproperty(hp) = item {
            let _ = writeln!(
                out,
                "[PROVED] Hyperproperty \"{}\" on \"{}\": {}.",
                hp.name.node,
                hp.target.node,
                describe_hyper_body(&hp.body)
            );
        }
    }

    // Render extended deploy clauses (`[CRITIC]`, telemetry, topology, targets, deadlines).
    for item in &file.items {
        if let TopItem::Deploy(d) = item
            && d.is_extended()
        {
            render_deploy_ext_english(&mut out, d);
        }
    }

    out
}

fn render_defaults_english(out: &mut String, d: &DefaultsBlock) {
    let _ = writeln!(
        out,
        "Constitutional defaults \"{}\" (configuration only; not an executable proof target):",
        d.name.node
    );
    for e in &d.entries {
        let kind = match e.kind {
            DefaultKind::Core => "core",
            DefaultKind::Default => "default",
        };
        let _ = writeln!(
            out,
            "  - {kind} {} = {}.",
            e.name.node,
            if e.value { "true" } else { "false" }
        );
    }
}

fn render_extern_port_english(out: &mut String, ep: &ExternPortDecl) {
    let _ = writeln!(out, "[ASSUMED] External port \"{}\":", ep.name.node);
    for a in &ep.assumes {
        let _ = writeln!(out, "  - [ASSUMED] {}.", describe_expr(&a.expr.node));
    }
}

fn render_vocab_english(out: &mut String, vb: &VocabBlock) {
    let _ = writeln!(out, "Domain vocabulary \"{}\".", vb.name.node);
    for vi in &vb.items {
        match vi {
            VocabItem::ExternPort(ep) => render_extern_port_english(out, ep),
            VocabItem::Assume(a) => {
                let _ = writeln!(out, "[ASSUMED] {}.", describe_expr(&a.expr.node));
            }
            VocabItem::Invariant(inv) => {
                let _ = writeln!(
                    out,
                    "Vocabulary invariant obligation (checked when imported by an executable spec): {}.",
                    describe_expr(&inv.node)
                );
            }
            VocabItem::Struct(st) => {
                let lin = if st.is_linear {
                    "Linear struct"
                } else {
                    "Struct"
                };
                let _ = writeln!(
                    out,
                    "{lin} \"{}\" ({} field(s)).",
                    st.name.node,
                    st.fields.len()
                );
            }
            VocabItem::Enum(en) => {
                let _ = writeln!(
                    out,
                    "Enum \"{}\" ({} variant(s)).",
                    en.name.node,
                    en.variants.len()
                );
            }
            VocabItem::Def(d) => {
                let _ = writeln!(
                    out,
                    "Definition \"{}\" returning {} = {}.",
                    d.name.node,
                    describe_type_short(&d.ret_ty.node),
                    describe_expr(&d.body.node)
                );
            }
            _ => {}
        }
    }
}

fn render_deploy_ext_english(out: &mut String, d: &DeployBlock) {
    for t in &d.targets {
        let _ = writeln!(out, "Target hardware: {}.", t.name.node);
    }
    for dl in &d.deadlines {
        match dl {
            DeadlineClause::Within { duration, .. } => {
                let _ = writeln!(
                    out,
                    "Real-time deadline: within {} {}.",
                    duration.value,
                    duration.unit.as_str()
                );
            }
            DeadlineClause::Jitter { duration, .. } => {
                let _ = writeln!(
                    out,
                    "Jitter bound: <= {} {}.",
                    duration.value,
                    duration.unit.as_str()
                );
            }
        }
    }
    if let Some(ref tel) = d.telemetry {
        let sink_desc = match (&tel.sink, &tel.sink_endpoint) {
            (Some(s), Some(ep)) => format!("{}({})", s.node, escape_audit_str(&ep.node)),
            (Some(s), None) => s.node.clone(),
            (None, Some(ep)) => format!("local_ring({})", escape_audit_str(&ep.node)),
            (None, None) => "local_ring".to_string(),
        };
        let _ = writeln!(
            out,
            "Telemetry bounds: retention={}s, max_size={}B, replays={}, sink={sink_desc}.",
            tel.retention.map_or(0, |r| r.to_secs().unwrap_or(u64::MAX)),
            tel.max_size.map_or(0, |s| s.to_bytes().unwrap_or(u64::MAX)),
            tel.replays.as_ref().map_or("none", |r| r.node.as_str()),
        );
    }
    if let Some(ref topo) = d.topology {
        let nodes_str = topo
            .nodes
            .map_or_else(|| "unspecified".to_string(), |n| n.to_string());
        let _ = writeln!(
            out,
            "Deployment topology: nodes={nodes_str}, placements={}, transports={}.",
            topo.placements.len(),
            topo.transports.len()
        );
    }
    for c in &d.critics {
        let ds = c
            .dataset
            .as_ref()
            .map_or_else(|| "unspecified".to_string(), |s| escape_audit_str(&s.node));
        let _ = writeln!(
            out,
            "[CRITIC] Critic \"{}\" on dataset \"{ds}\" (min_samples={}).",
            c.name.node,
            c.min_samples.unwrap_or(0)
        );
    }
    for o in &d.optimizes {
        let goals = o
            .goals
            .iter()
            .map(|g| format!("{} {}", g.dir.as_str(), g.metric.node))
            .collect::<Vec<_>>()
            .join(", ");
        if o.is_pareto {
            let _ = writeln!(out, "[CRITIC] Optimize pareto({goals}).");
        } else {
            let _ = writeln!(out, "[CRITIC] Optimize {goals}.");
        }
    }
    for req in &d.requires {
        let val_s = describe_deploy_metric_value(&req.value);
        let under_s = req
            .under
            .as_ref()
            .map_or_else(String::new, |u| format!(" under {}", u.node));
        if let Some(ref conf) = req.confidence {
            let (cn, cd) = conf.normalized_parts();
            let _ = writeln!(
                out,
                "[CRITIC] Empirical SLA requirement on metric \"{}\" {} {val_s} with confidence >= {cn}/{cd}{under_s}.",
                req.metric.node,
                binop_sym(req.op)
            );
        } else {
            let _ = writeln!(
                out,
                "Deployment SLA requirement: {} {} {val_s}{under_s}.",
                req.metric.node,
                binop_sym(req.op)
            );
        }
    }
}

fn render_pure_english(
    out: &mut String,
    spec: &PureSpec,
    lowered: &LoweredSpec,
    explicit_step_budget: Option<&BudgetExprAst>,
    is_extended_behavior: bool,
) {
    let _ = writeln!(out, "Pure specification \"{}\".", spec.name.node);
    for inp in &spec.inputs {
        let _ = writeln!(
            out,
            "Input \"{}\": {}.",
            inp.name.node,
            describe_type(&inp.ty.node)
        );
    }
    for o in &spec.outputs {
        let _ = writeln!(
            out,
            "Output \"{}\": {}.",
            o.name.node,
            describe_type(&o.ty.node)
        );
    }
    for req in &spec.requires {
        let _ = writeln!(out, "Precondition: {}.", describe_expr(&req.node));
    }
    for e in &spec.ensures {
        let _ = writeln!(out, "[PROVED] Postcondition: {}.", describe_expr(&e.node));
    }
    for h in &spec.hypers {
        let _ = writeln!(
            out,
            "[PROVED] Hyperproperty: {}.",
            describe_hyper_body(&h.body)
        );
    }
    let tie_desc = match spec.ties.first().map(|t| t.node) {
        Some(PureTiePolicy::Any) | None => "any valid output satisfying all postconditions",
        Some(PureTiePolicy::SmallestIndex) => "smallest matching index",
        Some(PureTiePolicy::LargestIndex) => "largest matching index",
    };
    let _ = writeln!(out, "Tie-breaking: {tie_desc}.");
    render_budget_english(out, lowered.budget_expr(), None, explicit_step_budget);
    if is_extended_behavior {
        let _ = writeln!(
            out,
            "[PROVED] Static frontend checks (wrela): name resolution, typing, Fixed<S>, linearity, secrecy, and stratification verified; semantic postconditions and pointwise non-vacuity are lowered to ExtendedSpec and discharged by SMT/Lean."
        );
    } else {
        let _ = writeln!(
            out,
            "[PROVED] Constitutional guarantees (wrela): deterministic total execution, pointwise non-vacuity verified, flat-memory RV64 ABI."
        );
    }
}

fn render_relate_english(
    out: &mut String,
    spec: &RelateSpec,
    lowered: &LoweredSpec,
    explicit_step_budget: Option<&BudgetExprAst>,
) {
    let _ = writeln!(
        out,
        "Bidirectional relation specification \"{}\" ({}: {}, {}: {}).",
        spec.name.node,
        spec.lhs.name.node,
        describe_type(&spec.lhs.ty.node),
        spec.rhs.name.node,
        describe_type(&spec.rhs.ty.node)
    );
    for req in &spec.requires {
        let _ = writeln!(out, "Precondition: {}.", describe_expr(&req.node));
    }
    for e in &spec.ensures {
        let _ = writeln!(out, "[PROVED] Relation law: {}.", describe_expr(&e.node));
    }
    for rt in &spec.roundtrips {
        let _ = writeln!(
            out,
            "[PROVED] Round-trip \"{}\": {}.",
            rt.name.node,
            describe_expr(&rt.expr.node)
        );
    }
    render_budget_english(out, lowered.budget_expr(), None, explicit_step_budget);
}

fn render_stream_english(
    out: &mut String,
    spec: &StreamSpec,
    lowered: &LoweredSpec,
    explicit_step_budget: Option<&BudgetExprAst>,
) {
    let _ = writeln!(
        out,
        "Productive coinductive stream specification \"{}\".",
        spec.name.node
    );
    for s in &spec.states {
        let dur = match s.durability {
            Durability::Durable => "Durable",
            Durability::Ephemeral => "Ephemeral",
        };
        let _ = writeln!(
            out,
            "{dur} state \"{}\": {}.",
            s.name.node,
            describe_type(&s.ty.node)
        );
    }
    for inp in &spec.inputs {
        let _ = writeln!(
            out,
            "Chunk input \"{}\": {}.",
            inp.name.node,
            describe_type(&inp.ty.node)
        );
    }
    for o in &spec.outputs {
        let _ = writeln!(
            out,
            "Chunk output \"{}\": {}.",
            o.name.node,
            describe_type(&o.ty.node)
        );
    }
    for inv in &spec.invariants {
        let _ = writeln!(out, "[PROVED] Invariant: {}.", describe_expr(&inv.node));
    }
    for req in &spec.requires {
        let _ = writeln!(out, "Precondition: {}.", describe_expr(&req.node));
    }
    for e in &spec.ensures {
        let _ = writeln!(out, "[PROVED] Postcondition: {}.", describe_expr(&e.node));
    }
    if let Some(ref chunk) = spec.chunk {
        for stmt in &chunk.body {
            match stmt {
                ChunkStmt::Require(e) => {
                    let _ = writeln!(out, "  - Chunk precondition: {}.", describe_expr(&e.node));
                }
                ChunkStmt::Let { name, value, .. } => {
                    let _ = writeln!(
                        out,
                        "  - Chunk binds {} = {}.",
                        name.node,
                        describe_expr(&value.node)
                    );
                }
                ChunkStmt::Next { target, value, .. } => {
                    let mut lhs = String::new();
                    write_canonical_lvalue(&mut lhs, target);
                    let _ = writeln!(
                        out,
                        "  - Chunk updates {lhs} to {}.",
                        describe_expr(&value.node)
                    );
                }
                ChunkStmt::Ensure(e) => {
                    let _ = writeln!(
                        out,
                        "  - [PROVED] Chunk postcondition: {}.",
                        describe_expr(&e.node)
                    );
                }
                ChunkStmt::Emit { port, args, .. } => {
                    let args_str = args
                        .iter()
                        .map(|a| describe_expr(&a.node))
                        .collect::<Vec<_>>()
                        .join(", ");
                    let _ = writeln!(out, "  - Chunk emits {}({args_str}).", port.node);
                }
                ChunkStmt::Reply { value, .. } => {
                    let _ = writeln!(out, "  - Chunk replies {}.", describe_expr(&value.node));
                }
                ChunkStmt::Label(_) => {}
            }
        }
    }
    for h in &spec.hypers {
        let _ = writeln!(
            out,
            "[PROVED] Hyperproperty: {}.",
            describe_hyper_body(&h.body)
        );
    }
    let _ = writeln!(
        out,
        "[PROVED] Stream productivity: every valid chunk produces output within a finite positive step bound forever."
    );
    render_budget_english(out, lowered.budget_expr(), None, explicit_step_budget);
}

fn render_machine_english(
    out: &mut String,
    spec: &MachineSpec,
    lowered: &LoweredSpec,
    explicit_step_budget: Option<&BudgetExprAst>,
    is_extended_behavior: bool,
) {
    let _ = writeln!(out, "State machine specification \"{}\".", spec.name.node);
    for p in &spec.params {
        let _ = writeln!(
            out,
            "Parameter \"{}\": {} fixed to {}.",
            p.name.node,
            describe_type(&p.ty.node),
            describe_expr(&p.expr.node)
        );
    }
    for s in &spec.states {
        let dur = match s.durability {
            Durability::Durable => "Durable",
            Durability::Ephemeral => "Ephemeral",
        };
        let init_desc = match &s.init {
            Some(e) => format!(" (initial value: {})", describe_expr(&e.node)),
            None => String::new(),
        };
        let _ = writeln!(
            out,
            "{dur} state \"{}\": {}{}.",
            s.name.node,
            describe_type(&s.ty.node),
            init_desc
        );
    }
    for eff in &spec.effects {
        let params_str = if eff.params.is_empty() {
            "no arguments".to_string()
        } else {
            eff.params
                .iter()
                .map(|p| format!("{} ({})", p.name.node, describe_type(&p.ty.node)))
                .collect::<Vec<_>>()
                .join(", ")
        };
        let _ = writeln!(
            out,
            "Effect port \"{}\" taking {}.",
            eff.name.node, params_str
        );
    }
    for ep in &spec.extern_ports {
        render_extern_port_english(out, ep);
    }
    for a in &spec.assumes {
        let _ = writeln!(out, "[ASSUMED] {}.", describe_expr(&a.expr.node));
    }
    for rec in &spec.recovers {
        let _ = writeln!(
            out,
            "[PROVED] Recovery: self-stabilizes from any corrupted state within {} step(s).",
            rec.steps
        );
    }
    for ode in &spec.odes {
        let _ = writeln!(
            out,
            "[PROVED] Continuous dynamics: d({})/dt == {}.",
            ode.var.node,
            describe_expr(&ode.rhs.node)
        );
    }
    for inv in &spec.invariants {
        let _ = writeln!(out, "[PROVED] Invariant: {}.", describe_expr(&inv.node));
    }
    for h in &spec.hypers {
        let _ = writeln!(
            out,
            "[PROVED] Hyperproperty: {}.",
            describe_hyper_body(&h.body)
        );
    }
    for h in &spec.handlers {
        let params_str = if h.params.is_empty() {
            "no arguments".to_string()
        } else {
            h.params
                .iter()
                .map(|p| format!("{} ({})", p.name.node, describe_type(&p.ty.node)))
                .collect::<Vec<_>>()
                .join(", ")
        };
        let _ = writeln!(
            out,
            "Handler \"{}\" taking {} returning Result<{}, Reject>:",
            h.name.node,
            params_str,
            describe_type_short(&h.ok_type.node)
        );
        render_handler_stmts_english(out, &h.body, "  ");
        out.push_str(
            "  - If any requirement or pick fails, rejects, atomically rolls back all state, and emits zero effects.\n",
        );
    }

    render_budget_english(
        out,
        lowered.budget_expr(),
        Some(lowered.max_effects()),
        explicit_step_budget,
    );
    if is_extended_behavior {
        let _ = writeln!(
            out,
            "[PROVED] Static frontend checks (wrela): name resolution, typing, Fixed<S>, linearity, secrecy, and stratification verified; semantic invariants, per-handler non-vacuity, and rollback are lowered to ExtendedSpec and discharged by SMT/Lean."
        );
    } else {
        let mut guarantees = vec![
            "deterministic total execution",
            "per-handler non-vacuity verified",
            "atomic rollback on rejection",
            "exact effect order",
        ];
        if spec
            .states
            .iter()
            .any(|s| s.durability == Durability::Durable)
        {
            guarantees.push("durable state committed before effects");
        }
        let _ = writeln!(
            out,
            "[PROVED] Constitutional guarantees (wrela): {}.",
            guarantees.join(", ")
        );
    }
}

fn render_protocol_english(
    out: &mut String,
    pr: &ProtocolBlock,
    lowered: &LoweredSpec,
    explicit_step_budget: Option<&BudgetExprAst>,
) {
    let roles = pr
        .roles
        .iter()
        .map(|r| r.node.as_str())
        .collect::<Vec<_>>()
        .join(", ");
    let _ = writeln!(
        out,
        "Multiparty session protocol \"{}\" (roles: {roles}).",
        pr.name.node
    );
    for s in &pr.states {
        let dur = match s.durability {
            Durability::Durable => "Durable",
            Durability::Ephemeral => "Ephemeral",
        };
        let _ = writeln!(
            out,
            "{dur} state \"{}\": {}.",
            s.name.node,
            describe_type(&s.ty.node)
        );
    }
    for eff in &pr.effects {
        let _ = writeln!(out, "Effect port \"{}\".", eff.name.node);
    }
    for inv in &pr.invariants {
        let _ = writeln!(out, "[PROVED] Invariant: {}.", describe_expr(&inv.node));
    }
    for h in &pr.hypers {
        let _ = writeln!(
            out,
            "[PROVED] Hyperproperty: {}.",
            describe_hyper_body(&h.body)
        );
    }
    for step in &pr.steps {
        let tos = step
            .to_roles
            .iter()
            .map(|r| r.node.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(
            out,
            "Step \"{}\" from {} to {tos} returning Result<{}, Reject>:",
            step.name.node,
            step.from_role.node,
            describe_type_short(&step.ok_type.node)
        );
        for w in &step.whens {
            let _ = writeln!(out, "  - Guard (when): {}.", describe_expr(&w.node));
        }
        render_handler_stmts_english(out, &step.body, "  ");
    }
    render_budget_english(
        out,
        lowered.budget_expr(),
        Some(lowered.max_effects()),
        explicit_step_budget,
    );
}

fn render_crn_english(
    out: &mut String,
    crn: &CrnSpec,
    lowered: &LoweredSpec,
    explicit_step_budget: Option<&BudgetExprAst>,
) {
    let _ = writeln!(
        out,
        "Anonymous multiset / CRN specification \"{}\".",
        crn.name.node
    );
    for pop in &crn.populations {
        let _ = writeln!(
            out,
            "Population \"{}\": Bag<{}>.",
            pop.name.node, pop.species.node
        );
    }
    for s in &crn.states {
        let dur = match s.durability {
            Durability::Durable => "Durable",
            Durability::Ephemeral => "Ephemeral",
        };
        let _ = writeln!(
            out,
            "{dur} state \"{}\": {}.",
            s.name.node,
            describe_type(&s.ty.node)
        );
    }
    for rule in &crn.rules {
        let lhs = rule
            .reactants
            .iter()
            .map(|r| r.node.as_str())
            .collect::<Vec<_>>()
            .join(" + ");
        let rhs = rule
            .products
            .iter()
            .map(|p| p.node.as_str())
            .collect::<Vec<_>>()
            .join(" + ");
        let (rn, rd) = rule.rate.normalized_parts();
        let _ = writeln!(
            out,
            "Reaction rule \"{}\": {lhs} -> {rhs} (rate {rn}/{rd}).",
            rule.name.node
        );
    }
    for inv in &crn.invariants {
        let _ = writeln!(out, "[PROVED] Invariant: {}.", describe_expr(&inv.node));
    }
    for e in &crn.ensures {
        let _ = writeln!(out, "[PROVED] Postcondition: {}.", describe_expr(&e.node));
    }
    for h in &crn.handlers {
        let _ = writeln!(
            out,
            "Handler \"{}\" returning Result<{}, Reject>:",
            h.name.node,
            describe_type_short(&h.ok_type.node)
        );
        render_handler_stmts_english(out, &h.body, "  ");
    }
    render_budget_english(out, lowered.budget_expr(), None, explicit_step_budget);
}

fn render_handler_stmts_english(out: &mut String, stmts: &[HandlerStmt], indent: &str) {
    for stmt in stmts {
        match stmt {
            HandlerStmt::Require(e) => {
                let _ = writeln!(out, "{indent}- Requires {}.", describe_expr(&e.node));
            }
            HandlerStmt::Ensure(e) => {
                let _ = writeln!(
                    out,
                    "{indent}- [PROVED] Ensures {}.",
                    describe_expr(&e.node)
                );
            }
            HandlerStmt::Let { name, value, .. } => {
                let _ = writeln!(
                    out,
                    "{indent}- Binds {} = {}.",
                    name.node,
                    describe_expr(&value.node)
                );
            }
            HandlerStmt::Pick {
                var,
                lo,
                hi,
                pred,
                tie,
                ..
            } => {
                let tie_str = match tie {
                    None | Some(PickTiePolicy::Any) => " (tie-breaking: any)",
                    Some(PickTiePolicy::Smallest) => " (tie-breaking: smallest)",
                    Some(PickTiePolicy::Largest) => " (tie-breaking: largest)",
                };
                let _ = writeln!(
                    out,
                    "{indent}- Picks {} from {} up to (excluding) {} where {}{}.",
                    var.node,
                    describe_expr(&lo.node),
                    describe_expr(&hi.node),
                    describe_expr(&pred.node),
                    tie_str
                );
            }
            HandlerStmt::Declassify {
                expr,
                to_principal,
                when_cond,
                ..
            } => {
                let to_s = to_principal
                    .as_ref()
                    .map_or_else(String::new, |p| format!(" to {}", p.node));
                let when_s = when_cond
                    .as_ref()
                    .map_or_else(String::new, |w| format!(" when {}", describe_expr(&w.node)));
                let _ = writeln!(
                    out,
                    "{indent}- [PROVED] Explicitly declassifies {}{to_s}{when_s}.",
                    describe_expr(&expr.node)
                );
            }
            HandlerStmt::PersistBarrier { .. } => {
                let _ = writeln!(
                    out,
                    "{indent}- [PROVED] Executes hardware persist_barrier fence."
                );
            }
            HandlerStmt::Next { target, value, .. } => {
                let mut lhs = String::new();
                write_canonical_lvalue(&mut lhs, target);
                let _ = writeln!(
                    out,
                    "{indent}- Updates {lhs} to {}.",
                    describe_expr(&value.node)
                );
            }
            HandlerStmt::Emit { port, args, .. } => {
                let args_str = args
                    .iter()
                    .map(|a| describe_expr(&a.node))
                    .collect::<Vec<_>>()
                    .join(", ");
                let _ = writeln!(out, "{indent}- Emits {}({args_str}).", port.node);
            }
            HandlerStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let _ = writeln!(out, "{indent}- If {}:", describe_expr(&cond.node));
                let sub = format!("{indent}  ");
                render_handler_stmts_english(out, then_body, &sub);
                if let Some(eb) = else_body {
                    let _ = writeln!(out, "{indent}- Else:");
                    render_handler_stmts_english(out, eb, &sub);
                }
            }
            HandlerStmt::Reply { kind, .. } => match kind {
                ReplyKind::Ok(Spanned {
                    node: Expr::Unit, ..
                }) => {
                    let _ = writeln!(out, "{indent}- Replies ok(()).");
                }
                ReplyKind::Ok(e) => {
                    let _ = writeln!(out, "{indent}- Replies ok({}).", describe_expr(&e.node));
                }
                ReplyKind::Reject => {
                    let _ = writeln!(out, "{indent}- Replies reject.");
                }
            },
            HandlerStmt::Label(_) => {}
        }
    }
}

fn render_compose_english(
    out: &mut String,
    file: &SpecFile,
    spec: &ComposeSpec,
    lowered: &LoweredSpec,
    explicit_step_budget: Option<&BudgetExprAst>,
    is_extended_behavior: bool,
) {
    let LoweredSpec::Compose(c) = lowered else {
        return;
    };
    let machines_by_name: HashMap<&str, &MachineSpec> = file
        .items
        .iter()
        .filter_map(|item| match item {
            TopItem::Machine(m) => Some((m.name.node.as_str(), m)),
            _ => None,
        })
        .collect();
    let prefix = if spec.is_async {
        "Async composed"
    } else {
        "Composed"
    };
    let _ = writeln!(
        out,
        "{prefix} machine specification \"{}\".",
        spec.name.node
    );
    for (i, u) in spec.uses.iter().enumerate() {
        if let Some((_, bid)) = c.child_behavior_ids.get(i) {
            let _ = writeln!(
                out,
                "Child \"{}\" instantiating machine \"{}\" (BehaviorId {}).",
                u.alias.node,
                u.machine.node,
                bid.to_hex()
            );
        } else {
            let _ = writeln!(
                out,
                "Child \"{}\" instantiating machine \"{}\" (BehaviorId uncomputed).",
                u.alias.node, u.machine.node
            );
        }
        if let Some(&m) = machines_by_name.get(u.machine.node.as_str()) {
            for ep in &m.extern_ports {
                render_extern_port_english(out, ep);
            }
            for a in &m.assumes {
                let _ = writeln!(
                    out,
                    "[ASSUMED] Child \"{}\" ({}): {}.",
                    u.alias.node,
                    u.machine.node,
                    describe_expr(&a.expr.node)
                );
            }
        }
    }
    let spawn_bids: HashMap<&str, BehaviorId> = c
        .child_behavior_ids
        .get(spec.uses.len()..)
        .unwrap_or(&[])
        .iter()
        .map(|(a, b)| (a.as_str(), *b))
        .collect();
    for sp in &spec.spawns {
        if let Some(bid) = spawn_bids.get(sp.alias.node.as_str()) {
            let _ = writeln!(
                out,
                "Spawned child \"{}\" instantiating machine \"{}\" (BehaviorId {}).",
                sp.alias.node,
                sp.machine.node,
                bid.to_hex()
            );
        } else {
            let _ = writeln!(
                out,
                "Spawned child \"{}\" instantiating machine \"{}\".",
                sp.alias.node, sp.machine.node
            );
        }
        if let Some(&m) = machines_by_name.get(sp.machine.node.as_str()) {
            for ep in &m.extern_ports {
                render_extern_port_english(out, ep);
            }
            for a in &m.assumes {
                let _ = writeln!(
                    out,
                    "[ASSUMED] Spawned child \"{}\" ({}): {}.",
                    sp.alias.node,
                    sp.machine.node,
                    describe_expr(&a.expr.node)
                );
            }
        }
    }
    if let Some(ref fm) = spec.fault_model {
        let s = match fm.node {
            FaultModel::CrashStop => "crash_stop",
            FaultModel::CrashRecovery => "crash_recovery",
            FaultModel::Byzantine => "byzantine",
        };
        let _ = writeln!(out, "Fault model: {s}.");
    }
    if let Some(ref nm) = spec.network_model {
        let s = match nm.node {
            NetworkModel::Synchronous => "synchronous",
            NetworkModel::PartialSynchrony => "partial_synchrony",
            NetworkModel::Asynchronous => "asynchronous",
        };
        let _ = writeln!(out, "Network model: {s}.");
    }
    for am in &spec.at_most {
        let among_s = am
            .among
            .as_ref()
            .map_or_else(String::new, |p| format!(" among {}", p.node));
        let _ = writeln!(
            out,
            "[ASSUMED] Fault bound: at most {} of {} faulty{among_s}.",
            am.faulty, am.total
        );
    }
    for r in &spec.routes {
        let src_p = r
            .src_params
            .iter()
            .map(|p| p.node.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let dst_a = r
            .dst_args
            .iter()
            .map(|a| a.node.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(
            out,
            "Route {}.{}({src_p}) -> {}.{}({dst_a}).",
            r.src_alias.node, r.src_effect.node, r.dst_alias.node, r.dst_handler.node
        );
    }
    for eh in &spec.exposed_handlers {
        let params_str = if eh.params.is_empty() {
            "no arguments".to_string()
        } else {
            eh.params
                .iter()
                .map(|p| format!("{} ({})", p.name.node, describe_type(&p.ty.node)))
                .collect::<Vec<_>>()
                .join(", ")
        };
        let dst_a = eh
            .dst_args
            .iter()
            .map(|a| a.node.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(
            out,
            "Exposed handler \"{}\" taking {} -> {}.{}({dst_a}).",
            eh.name.node, params_str, eh.dst_alias.node, eh.dst_handler.node
        );
    }
    for ee in &spec.exposed_effects {
        let ext = ee
            .external_name
            .as_ref()
            .map_or(ee.src_effect.node.as_str(), |s| s.node.as_str());
        let _ = writeln!(
            out,
            "Exposed effect {}.{} as \"{}\".",
            ee.src_alias.node, ee.src_effect.node, ext
        );
    }
    for ens in &spec.ensures {
        match ens {
            ComposeEnsureClause::IncentiveCompatible { principal, .. } => {
                let _ = writeln!(
                    out,
                    "[PROVED] Incentive compatibility for principal \"{}\".",
                    principal.node
                );
            }
            ComposeEnsureClause::NashEquilibrium { .. } => {
                let _ = writeln!(out, "[PROVED] Nash equilibrium.");
            }
            ComposeEnsureClause::Accountable {
                principal, pred, ..
            } => {
                let _ = writeln!(
                    out,
                    "[PROVED] Accountability for \"{}\": {}.",
                    principal.node,
                    describe_expr(&pred.node)
                );
            }
            ComposeEnsureClause::Expr(e) => {
                let _ = writeln!(
                    out,
                    "[PROVED] Composite ensure: {}.",
                    describe_expr(&e.node)
                );
            }
        }
    }
    for rf in &spec.refines {
        let _ = writeln!(out, "[PROVED] Refines specification \"{}\".", rf.node);
    }
    for inv in &spec.invariants {
        let _ = writeln!(
            out,
            "[PROVED] Composite invariant: {}.",
            describe_expr(&inv.node)
        );
    }
    for h in &spec.hypers {
        let _ = writeln!(
            out,
            "[PROVED] Hyperproperty: {}.",
            describe_hyper_body(&h.body)
        );
    }
    let _ = writeln!(out, "Routing hop limit: at most {} hops.", c.max_hops);
    render_budget_english(
        out,
        lowered.budget_expr(),
        Some(lowered.max_effects()),
        explicit_step_budget,
    );
    if is_extended_behavior {
        let _ = writeln!(
            out,
            "[PROVED] Static frontend checks (wrela): composition routes, exposes, acyclicity, secrecy, and boundaries verified; semantic invariants, per-handler non-vacuity, and product-state rollback are lowered to ExtendedSpec and discharged by SMT/Lean."
        );
    } else {
        let _ = writeln!(
            out,
            "[PROVED] Constitutional guarantees (wrela): deterministic routed execution, per-handler non-vacuity verified, atomic product-state rollback on rejection or hop overflow, exact external effect order."
        );
    }
}

fn render_budget_english(
    out: &mut String,
    budget: BudgetExpr,
    max_effects: Option<u64>,
    explicit_step_budget: Option<&BudgetExprAst>,
) {
    let norm = budget.normalize();
    if explicit_step_budget.is_some() {
        let _ = writeln!(
            out,
            "Step budget: at most {}/{}*n + {}*log2(n) + {}*n^2 + {} steps.",
            norm.lin_num, norm.lin_den, norm.log_mul, norm.quad_mul, norm.const_val
        );
    } else {
        let _ = writeln!(
            out,
            "Step budget: default ({}/{}*n + {}*log2(n) + {}*n^2 + {} steps).",
            norm.lin_num, norm.lin_den, norm.log_mul, norm.quad_mul, norm.const_val
        );
    }
    if let Some(eff) = max_effects {
        let _ = writeln!(
            out,
            "Effect budget: at most {eff} effect record(s) per call."
        );
    }
}

fn describe_hyper_body(body: &HyperBody) -> String {
    match body {
        HyperBody::ForallRuns { run1, run2, body } => format!(
            "for all runs ({}, {}): {}",
            run1.node,
            run2.node,
            describe_expr(&body.node)
        ),
        HyperBody::ConstantTime => "constant-time execution independent of secrets".to_string(),
        HyperBody::DiffPrivate(r) => {
            let (n, d) = r.normalized_parts();
            format!("differential privacy (epsilon = {n}/{d})")
        }
    }
}

fn describe_dim(dim: &DimExpr) -> String {
    match dim {
        DimExpr::Lit(v) => v.to_string(),
        DimExpr::Param(name) => name.clone(),
    }
}

fn describe_type(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::U64 => "unsigned 64-bit integer".to_string(),
        TypeExpr::Bool => "boolean".to_string(),
        TypeExpr::Unit => "unit".to_string(),
        TypeExpr::U8 => "unsigned 8-bit byte".to_string(),
        TypeExpr::I64 => "signed 64-bit integer".to_string(),
        TypeExpr::Rat => "exact rational".to_string(),
        TypeExpr::Real { eps: None } => "exact real".to_string(),
        TypeExpr::Real { eps: Some(r) } => {
            let (n, d) = r.normalized_parts();
            format!("exact real +- {n}/{d}")
        }
        TypeExpr::Fixed { scale } => format!("fixed-point scaled by 1/{scale}"),
        TypeExpr::Entropy => "independent entropy tape".to_string(),
        TypeExpr::ArrayU64 { min_len, max_len } if min_len.node == max_len.node => {
            format!(
                "fixed-length array of {} unsigned 64-bit integers",
                describe_dim(&min_len.node)
            )
        }
        TypeExpr::ArrayU64 { min_len, max_len } => format!(
            "array of unsigned 64-bit integers with length from {} to {} (inclusive)",
            describe_dim(&min_len.node),
            describe_dim(&max_len.node)
        ),
        TypeExpr::Bitset { width } => format!("{}-bit bitset", describe_dim(&width.node)),
        TypeExpr::Graded {
            linear,
            inner,
            secrecy,
        } => {
            let mut s = String::new();
            if *linear {
                s.push_str("linear (single-use) ");
            }
            s.push_str(&describe_type(&inner.node));
            if let Some(Secrecy::Secret) = secrecy {
                s.push_str(" [SECRET]");
            }
            s
        }
        other => describe_type_short(other),
    }
}

fn describe_type_short(ty: &TypeExpr) -> String {
    let mut s = String::new();
    write_canonical_type(&mut s, ty);
    s
}

fn describe_expr(expr: &Expr) -> String {
    match expr {
        Expr::Int(v) => v.to_string(),
        Expr::Bool(b) => if *b { "true" } else { "false" }.to_string(),
        Expr::Unit => "()".to_string(),
        Expr::Var(v) => v.clone(),
        Expr::FieldAccess { alias, field } => format!("{}.{}", alias.node, field.node),
        Expr::Index { array, index } => format!("{}[{}]", array.node, describe_expr(&index.node)),
        Expr::FieldIndex {
            alias,
            field,
            index,
        } => format!(
            "{}.{}[{}]",
            alias.node,
            field.node,
            describe_expr(&index.node)
        ),
        Expr::Len(a) => format!("length({})", a.node),
        Expr::LenExpr(e) => format!("length({})", describe_expr(&e.node)),
        Expr::OldVar(v) => format!("previous {}", v.node),
        Expr::OldField { alias, field } => format!("previous {}.{}", alias.node, field.node),
        Expr::OldIndex { array, index } => {
            format!("previous {}[{}]", array.node, describe_expr(&index.node))
        }
        Expr::OldFieldIndex {
            alias,
            field,
            index,
        } => format!(
            "previous {}.{}[{}]",
            alias.node,
            field.node,
            describe_expr(&index.node)
        ),
        Expr::OldExpr(e) => format!("previous ({})", describe_expr(&e.node)),
        Expr::Sum(a) => format!("wrapping 64-bit sum of {}", a.node),
        Expr::SumField { alias, field } => {
            format!("wrapping 64-bit sum of {}.{}", alias.node, field.node)
        }
        Expr::SumExpr(e) => format!("sum of {}", describe_expr(&e.node)),
        Expr::SumRange { var, lo, hi, body } => format!(
            "sum for {} in {}..{} of {}",
            var.node,
            describe_expr(&lo.node),
            describe_expr(&hi.node),
            describe_expr(&body.node)
        ),
        Expr::Bit { target, index } => format!(
            "bit {} of {}",
            describe_expr(&index.node),
            describe_expr(&target.node)
        ),
        Expr::SetBit { target, index } => format!(
            "{} with bit {} set",
            describe_expr(&target.node),
            describe_expr(&index.node)
        ),
        Expr::ClearBit { target, index } => format!(
            "{} with bit {} cleared",
            describe_expr(&target.node),
            describe_expr(&index.node)
        ),
        Expr::Popcount(target) => format!("popcount({})", describe_expr(&target.node)),
        Expr::Min { lhs, rhs } => format!(
            "min({}, {})",
            describe_expr(&lhs.node),
            describe_expr(&rhs.node)
        ),
        Expr::Max { lhs, rhs } => format!(
            "max({}, {})",
            describe_expr(&lhs.node),
            describe_expr(&rhs.node)
        ),
        Expr::Log2(inner) => format!("log2({})", describe_expr(&inner.node)),
        Expr::Count { var, lo, hi, body } => format!(
            "count of {} in {}..{} where {}",
            var.node,
            describe_expr(&lo.node),
            describe_expr(&hi.node),
            describe_expr(&body.node)
        ),
        Expr::Not(inner) => format!("not ({})", describe_expr(&inner.node)),
        Expr::Neg(inner) => format!("-({})", describe_expr(&inner.node)),
        Expr::BitNot(inner) => format!("~({})", describe_expr(&inner.node)),
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => format!(
            "(if {} then {} else {})",
            describe_expr(&cond.node),
            describe_expr(&then_branch.node),
            describe_expr(&else_branch.node)
        ),
        Expr::Let { var, value, body } => format!(
            "(let {} = {} in {})",
            var.node,
            describe_expr(&value.node),
            describe_expr(&body.node)
        ),
        Expr::Forall { var, lo, hi, body } => format!(
            "for all {} in {}..{}, {}",
            var.node,
            describe_expr(&lo.node),
            describe_expr(&hi.node),
            describe_expr(&body.node)
        ),
        Expr::Exists { var, lo, hi, body } => format!(
            "there exists {} in {}..{} such that {}",
            var.node,
            describe_expr(&lo.node),
            describe_expr(&hi.node),
            describe_expr(&body.node)
        ),
        Expr::Binary { op, lhs, rhs } => {
            let l = describe_expr(&lhs.node);
            let r = describe_expr(&rhs.node);
            match op {
                BinOp::Iff => format!("({l}) if and only if ({r})"),
                BinOp::Implies => format!("if ({l}) then ({r})"),
                BinOp::Or => format!("({l}) or ({r})"),
                BinOp::And => format!("({l}) and ({r})"),
                BinOp::Eq => format!("{l} == {r}"),
                BinOp::Ne => format!("{l} != {r}"),
                BinOp::Lt => format!("{l} < {r}"),
                BinOp::Le => format!("{l} <= {r}"),
                BinOp::Gt => format!("{l} > {r}"),
                BinOp::Ge => format!("{l} >= {r}"),
                BinOp::BitOr => format!("({l} | {r})"),
                BinOp::BitXor => format!("({l} ^ {r})"),
                BinOp::BitAnd => format!("({l} & {r})"),
                BinOp::Shl => format!("({l} << {r})"),
                BinOp::Shr => format!("({l} >> {r})"),
                BinOp::Add => format!("({l} + {r})"),
                BinOp::Sub => format!("({l} - {r})"),
                BinOp::Mul => format!("({l} * {r})"),
                BinOp::Div => format!("({l} / {r})"),
                BinOp::Mod => format!("({l} % {r})"),
            }
        }
        other => {
            let mut s = String::new();
            write_canonical_expr(&mut s, other);
            s
        }
    }
}
