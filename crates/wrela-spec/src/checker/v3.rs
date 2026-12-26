use std::collections::{HashMap, HashSet};

use crate::ast::{
    BinOp, BudgetClause, BudgetDim, BudgetExprAst, BudgetTerm, ChunkStmt, ComposeEnsureClause,
    ComposeSpec, CrnSpec, DeadlineClause, DefDecl, DeployBlock, DeployMetricValue, DimExpr, Expr,
    ExternPortDecl, HandlerStmt, HyperBody, HyperpropertyBlock, LValue, LValueSegment,
    MachineSpec, OnHandler, ParamDecl, ProtocolBlock, PureSpec, RelateSpec, ReplyKind, SpecError,
    SpecFile, Spanned, StateDecl, StreamSpec, StructDecl, TargetClause, TargetOpt, TargetOptValue,
    TopItem, TypeExpr, VocabItem, WithinStepsBound,
};
use crate::canonical::{canonical_expr_string, canonical_type_string};
use crate::token::Span;

use super::{
    BudgetExpr, CheckOutput, DEFAULT_COMPOSE_BUDGET, DEFAULT_MACHINE_BUDGET, DEFAULT_MAX_HOPS,
    DEFAULT_PURE_BUDGET, DeployOptimizeConfig, DeployTelemetryConfig, DeployTopologyConfig,
    EffectMeta, ExtendedSpecKind, ExternPortMeta, HandlerMeta, LoweredComposeSpec,
    LoweredMachineSpec, LoweredPureSpec, LoweredSpec, MAX_ARRAY_LEN, MAX_BITSET_WIDTH, MAX_EFFECTS,
    MAX_HOPS_LIMIT, PureArrayMeta, SpecV3Metadata, StateFieldMeta, TiePolicy, Type,
    ceil_div_u128_exact, gcd_u128, nat_log2,
};

/// Upper bound on total lowered state words per machine / composition to prevent OOM allocations.
const MAX_STATE_WORDS: usize = 65_536;

/// Canonical hardware execution targets defined in `docs/V3_V4_GRAMMAR_SPEC.md` §3 / §6.5.
pub const CANONICAL_TARGETS: &[&str] = &[
    "rv64im",
    "rv64im_zbb",
    "rv64imv",
    "rv64ima_zkr",
    "simt",
    "dataflow",
    "ising_pbit",
    "cheri_rv64",
    "rv64_priv",
    "hybrid_ode",
    "spiking",
    "quantum",
];

pub fn target_wire_id(name: &str) -> Option<u64> {
    CANONICAL_TARGETS
        .iter()
        .position(|&t| t == name)
        .map(|i| i as u64)
}

pub(super) struct ExtractedDeployBudgets {
    pub(super) step_budget: Option<BudgetExpr>,
    pub(super) explicit_step_ast: Option<BudgetExprAst>,
    pub(super) effect_budget: Option<u64>,
}

struct V3Context<'a> {
    file_level: u64,
    same_file_specs: HashSet<String>,
    structs: HashMap<String, &'a StructDecl>,
    linear_structs: HashSet<String>,
    struct_field_spec_levels: HashMap<(String, String), u64>,
    def_ret_types: HashMap<String, &'a TypeExpr>,
    def_ret_spec_levels: HashMap<String, u64>,
    top_params: HashMap<String, u64>,
    top_spec_levels: HashMap<String, u64>,
    hyperprops_by_target: HashMap<String, Vec<&'a HyperpropertyBlock>>,
}

fn validate_target_opts(opts: &[TargetOpt]) -> Result<(), SpecError> {
    for opt in opts {
        match &opt.value {
            TargetOptValue::Duration(d) if d.to_ns().is_none() || d.to_secs().is_none() => {
                return Err(SpecError::InvalidDomain {
                    span: opt.span,
                    message: format!(
                        "duration option '{} = {} {}' overflows U64 nanoseconds",
                        opt.key.node,
                        d.value,
                        d.unit.as_str()
                    ),
                });
            }
            TargetOptValue::Size(s) if s.to_bytes().is_none() => {
                return Err(SpecError::InvalidDomain {
                    span: opt.span,
                    message: format!(
                        "size option '{} = {} {}' overflows U64 bytes",
                        opt.key.node,
                        s.value,
                        s.unit.as_str()
                    ),
                });
            }
            _ => {}
        }
    }
    Ok(())
}

/// Validates a v3+ `deploy` block (targets, budgets, telemetry, topology, optimize, deadlines)
/// and extracts typed `SpecV3Metadata` deploy fields.
pub(super) fn validate_and_extract_deploy_meta(
    deploy: &DeployBlock,
    params: &HashMap<String, u64>,
    array_lens: &HashMap<String, (u64, u64)>,
    min_n: u64,
    meta: &mut SpecV3Metadata,
) -> Result<ExtractedDeployBudgets, SpecError> {
    // Validate target(...) clauses
    for t in &deploy.targets {
        validate_target_clause(t)?;
        if meta.target_isa.is_none() {
            meta.target_isa = Some(t.name.node.clone());
        }
    }

    // Validate deadlines (checked_mul overflow protection)
    for dl in &deploy.deadlines {
        match dl {
            DeadlineClause::Within { duration, span } => {
                if duration.value == 0 {
                    return Err(SpecError::InvalidDomain {
                        span: *span,
                        message: "deploy 'within' deadline duration must be strictly positive"
                            .to_string(),
                    });
                }
                let ns = duration.to_ns().ok_or_else(|| SpecError::InvalidDomain {
                    span: *span,
                    message: format!(
                        "deploy 'within {} {}' overflows U64 nanoseconds",
                        duration.value,
                        duration.unit.as_str()
                    ),
                })?;
                meta.deadline_ns = Some(ns);
            }
            DeadlineClause::Jitter { duration, span } => {
                let ns = duration.to_ns().ok_or_else(|| SpecError::InvalidDomain {
                    span: *span,
                    message: format!(
                        "deploy 'jitter <= {} {}' overflows U64 nanoseconds",
                        duration.value,
                        duration.unit.as_str()
                    ),
                })?;
                meta.jitter_ns = Some(ns);
            }
        }
    }

    // Validate deploy require clauses (checked_mul overflow + rational denominator)
    for req in &deploy.requires {
        match &req.value {
            DeployMetricValue::Duration(d) => {
                if d.to_ns().is_none() || d.to_secs().is_none() {
                    return Err(SpecError::InvalidDomain {
                        span: req.span,
                        message: format!(
                            "deploy require '{}' duration '{} {}' overflows U64 nanoseconds",
                            req.metric.node,
                            d.value,
                            d.unit.as_str()
                        ),
                    });
                }
            }
            DeployMetricValue::Size(s) => {
                if s.to_bytes().is_none() {
                    return Err(SpecError::InvalidDomain {
                        span: req.span,
                        message: format!(
                            "deploy require '{}' size '{} {}' overflows U64 bytes",
                            req.metric.node,
                            s.value,
                            s.unit.as_str()
                        ),
                    });
                }
            }
            DeployMetricValue::Rat(r) => {
                if r.den == 0 {
                    return Err(SpecError::InvalidDomain {
                        span: r.span,
                        message: "rational denominator must be at least 1".to_string(),
                    });
                }
            }
        }
        if let Some(ref conf) = req.confidence
            && conf.den == 0
        {
            return Err(SpecError::InvalidDomain {
                span: conf.span,
                message: "confidence denominator must be at least 1".to_string(),
            });
        }
    }

    for cr in &deploy.critics {
        if let Some(ref conf) = cr.confidence
            && conf.den == 0
        {
            return Err(SpecError::InvalidDomain {
                span: conf.span,
                message: "critic confidence denominator must be at least 1".to_string(),
            });
        }
    }

    // Extract telemetry config (checked_mul overflow protection)
    if let Some(ref tel) = deploy.telemetry {
        let retention_secs = match tel.retention {
            Some(d) => d.to_secs().ok_or_else(|| SpecError::InvalidDomain {
                span: tel.span,
                message: format!(
                    "telemetry retention '{} {}' overflows U64 seconds",
                    d.value,
                    d.unit.as_str()
                ),
            })?,
            None => 0,
        };
        let retention_ns = match tel.retention {
            Some(d) => d.to_ns().ok_or_else(|| SpecError::InvalidDomain {
                span: tel.span,
                message: format!(
                    "telemetry retention '{} {}' overflows U64 nanoseconds",
                    d.value,
                    d.unit.as_str()
                ),
            })?,
            None => 0,
        };
        let max_size_bytes = match tel.max_size {
            Some(s) => s.to_bytes().ok_or_else(|| SpecError::InvalidDomain {
                span: tel.span,
                message: format!(
                    "telemetry max_size '{} {}' overflows U64 bytes",
                    s.value,
                    s.unit.as_str()
                ),
            })?,
            None => 0,
        };
        let replays = tel
            .replays
            .as_ref()
            .map_or_else(|| "none".to_string(), |r| r.node.clone());
        let sink = tel
            .sink
            .as_ref()
            .map_or_else(|| "local_ring".to_string(), |s| s.node.clone());
        let sink_endpoint = tel.sink_endpoint.as_ref().map(|e| e.node.clone());
        meta.deploy_telemetry = Some(DeployTelemetryConfig {
            retention_secs,
            retention_ns,
            max_size_bytes,
            replays,
            sink,
            sink_endpoint,
        });
    }

    // Validate & extract topology config
    if let Some(ref topo) = deploy.topology {
        if let Some((_, ref opts)) = topo.failure_domains {
            validate_target_opts(opts)?;
        }
        let mut placements = Vec::with_capacity(topo.placements.len());
        for p in &topo.placements {
            validate_target_clause(&p.target)?;
            placements.push((p.role.node.clone(), p.target.name.node.clone()));
        }
        for tr in &topo.transports {
            validate_target_opts(&tr.options)?;
        }
        let replicas = topo
            .replicas
            .iter()
            .map(|(k, v)| (k.node.clone(), *v))
            .collect();
        let failure_domains = topo.failure_domains.as_ref().map(|(name, _)| name.node.clone());
        let transports = topo
            .transports
            .iter()
            .map(|t| (t.scope.node.clone(), t.protocol.node.clone()))
            .collect();
        meta.deploy_topology = Some(DeployTopologyConfig {
            nodes: topo.nodes,
            replicas,
            failure_domains,
            placements,
            transports,
            coord: topo.coord,
            neighborhood: topo.neighborhood,
            max_wire_length: topo.max_wire_length,
        });
    }

    // Extract optimize & critic config
    if !deploy.optimizes.is_empty() || !deploy.critics.is_empty() {
        meta.has_critic = true;
        let is_pareto = deploy.optimizes.iter().any(|o| o.is_pareto);
        let mut goals = Vec::new();
        for o in &deploy.optimizes {
            for g in &o.goals {
                goals.push((g.dir.as_str().to_string(), g.metric.node.clone()));
            }
        }
        let critics = deploy
            .critics
            .iter()
            .map(|c| c.name.node.clone())
            .collect();
        meta.deploy_optimize = Some(DeployOptimizeConfig {
            is_pareto,
            goals,
            critics,
        });
    }

    // Validate deploy budgets
    let mut step_budget: Option<BudgetExpr> = None;
    let mut explicit_step_ast: Option<BudgetExprAst> = None;
    let mut effect_budget: Option<u64> = None;

    for b in &deploy.budgets {
        match b {
            BudgetClause::Steps { expr, span } => {
                let lowered = lower_v3_budget_expr(expr, params, array_lens)?;
                if lowered.is_zero() || lowered.eval_u128(min_n) == 0 {
                    return Err(SpecError::InvalidDomain {
                        span: *span,
                        message: format!(
                            "deploy '{}' step budget must be strictly positive at minimum size n={min_n}",
                            deploy.name.node
                        ),
                    });
                }
                step_budget = Some(lowered);
                explicit_step_ast = Some(expr.clone());
            }
            BudgetClause::DirSteps { expr, span, .. } => {
                let lowered = lower_v3_budget_expr(expr, params, array_lens)?;
                if lowered.is_zero() || lowered.eval_u128(min_n) == 0 {
                    return Err(SpecError::InvalidDomain {
                        span: *span,
                        message: "directed step budget must be strictly positive".to_string(),
                    });
                }
                if step_budget.is_none() {
                    step_budget = Some(lowered);
                    explicit_step_ast = Some(expr.clone());
                }
            }
            BudgetClause::ExpectedSteps { expr, span } => {
                let lowered = lower_v3_budget_expr(expr, params, array_lens)?;
                if lowered.is_zero() || lowered.eval_u128(min_n) == 0 {
                    return Err(SpecError::InvalidDomain {
                        span: *span,
                        message: "expected_steps budget must be strictly positive".to_string(),
                    });
                }
                if step_budget.is_none() {
                    step_budget = Some(lowered);
                }
            }
            BudgetClause::Effects { max_effects, span } => {
                if *max_effects > MAX_EFFECTS {
                    return Err(SpecError::InvalidDomain {
                        span: *span,
                        message: format!(
                            "budget effects ({max_effects}) exceeds ABI limit ({MAX_EFFECTS})"
                        ),
                    });
                }
                effect_budget = Some(*max_effects);
            }
            BudgetClause::DeltaLen { max_len, span, .. } => {
                if *max_len == 0 {
                    return Err(SpecError::InvalidDomain {
                        span: *span,
                        message: "budget len(delta) must be at least 1".to_string(),
                    });
                }
                meta.delta_len_budget = Some(*max_len);
            }
            BudgetClause::Queries { max_queries, .. } => {
                meta.queries_budget = Some(*max_queries);
            }
            BudgetClause::ErasedBits {
                max_erased_bits, ..
            } => {
                meta.erased_bits_budget = Some(*max_erased_bits);
            }
        }
    }

    Ok(ExtractedDeployBudgets {
        step_budget,
        explicit_step_ast,
        effect_budget,
    })
}

fn validate_target_clause(target: &TargetClause) -> Result<(), SpecError> {
    if target_wire_id(&target.name.node).is_none() {
        return Err(SpecError::InvalidDomain {
            span: target.name.span,
            message: format!(
                "unknown hardware target '{}'; expected one of: {}",
                target.name.node,
                CANONICAL_TARGETS.join(", ")
            ),
        });
    }
    validate_target_opts(&target.options)
}

/// Checks any v3/v4/v5 `SpecFile` with full static type-structure, linearity (`linear T`),
/// secrecy (`secret`/`declassify`), productivity (`stream` + `within B steps`),
/// stratification (`Spec<L>`), and deploy telemetry/topology/optimize validation.
pub(super) fn check_v3_file(file: &SpecFile) -> Result<CheckOutput, SpecError> {
    let mut meta = SpecV3Metadata {
        is_v3_plus: true,
        has_v3_plus_behavior: file.has_v3_plus_behavior(),
        has_v3_plus_deploy: file.has_v3_plus_deploy(),
        ..SpecV3Metadata::default()
    };

    // Pass 0: Extract stratification level, declared spec names, structs, defs, hyperproperties, deploys.
    let mut seen_stratified = false;
    let mut file_level = 0u64;
    let mut same_file_specs: HashSet<String> = HashSet::new();
    let mut structs: HashMap<String, &StructDecl> = HashMap::new();
    let mut linear_structs: HashSet<String> = HashSet::new();
    let mut struct_field_spec_levels: HashMap<(String, String), u64> = HashMap::new();
    let mut def_ret_types: HashMap<String, &TypeExpr> = HashMap::new();
    let mut def_ret_spec_levels: HashMap<String, u64> = HashMap::new();
    let mut deploy_map: HashMap<&str, &DeployBlock> = HashMap::new();
    let mut hyperprops_by_target: HashMap<String, Vec<&HyperpropertyBlock>> = HashMap::new();

    for item in &file.items {
        match item {
            TopItem::Stratified(s) => {
                if seen_stratified {
                    return Err(SpecError::Parse {
                        span: s.span,
                        message: "duplicate 'stratified level' declaration".to_string(),
                    });
                }
                seen_stratified = true;
                file_level = s.level;
            }
            TopItem::Pure(p) => {
                same_file_specs.insert(p.name.node.clone());
            }
            TopItem::Machine(m) => {
                same_file_specs.insert(m.name.node.clone());
            }
            TopItem::Stream(s) => {
                same_file_specs.insert(s.name.node.clone());
            }
            TopItem::Relate(r) => {
                same_file_specs.insert(r.name.node.clone());
            }
            TopItem::Protocol(pr) => {
                same_file_specs.insert(pr.name.node.clone());
            }
            TopItem::Compose(c) => {
                same_file_specs.insert(c.name.node.clone());
            }
            TopItem::Crn(crn) => {
                same_file_specs.insert(crn.name.node.clone());
            }
            TopItem::Struct(st) => {
                if st.is_linear {
                    linear_structs.insert(st.name.node.clone());
                    push_unique(&mut meta.linear_types, &st.name.node);
                }
                for f in &st.fields {
                    if let TypeExpr::Spec { level: Some(lvl) } = f.ty.node.strip_grade() {
                        struct_field_spec_levels
                            .insert((st.name.node.clone(), f.name.node.clone()), *lvl);
                    }
                }
                structs.insert(st.name.node.clone(), st);
            }
            TopItem::Def(d) => {
                def_ret_types.insert(d.name.node.clone(), &d.ret_ty.node);
                if let TypeExpr::Spec { level: Some(lvl) } = d.ret_ty.node.strip_grade() {
                    def_ret_spec_levels.insert(d.name.node.clone(), *lvl);
                }
            }
            TopItem::Vocab(vb) => {
                for vi in &vb.items {
                    match vi {
                        VocabItem::Struct(st) => {
                            if st.is_linear {
                                linear_structs.insert(st.name.node.clone());
                                push_unique(&mut meta.linear_types, &st.name.node);
                            }
                            for f in &st.fields {
                                if let TypeExpr::Spec { level: Some(lvl) } = f.ty.node.strip_grade()
                                {
                                    struct_field_spec_levels
                                        .insert((st.name.node.clone(), f.name.node.clone()), *lvl);
                                }
                            }
                            structs.insert(st.name.node.clone(), st);
                        }
                        VocabItem::Def(d) => {
                            def_ret_types.insert(d.name.node.clone(), &d.ret_ty.node);
                            if let TypeExpr::Spec { level: Some(lvl) } = d.ret_ty.node.strip_grade()
                            {
                                def_ret_spec_levels.insert(d.name.node.clone(), *lvl);
                            }
                        }
                        _ => {}
                    }
                }
            }
            TopItem::Deploy(d) => {
                if deploy_map.insert(d.name.node.as_str(), d).is_some() {
                    return Err(SpecError::DuplicateIdent {
                        span: d.name.span,
                        name: d.name.node.clone(),
                    });
                }
            }
            TopItem::Hyperproperty(hp) => {
                meta.has_hyperproperty = true;
                hyperprops_by_target
                    .entry(hp.target.node.clone())
                    .or_default()
                    .push(hp);
            }
            _ => {}
        }
    }
    meta.stratification_level = file_level;

    let mut ctx = V3Context {
        file_level,
        same_file_specs,
        structs,
        linear_structs,
        struct_field_spec_levels,
        def_ret_types,
        def_ret_spec_levels,
        top_params: HashMap::new(),
        top_spec_levels: HashMap::new(),
        hyperprops_by_target,
    };

    // Pass 1: Collect top-level params and validate all type declarations, defs, inductives,
    // extern ports, and vocab blocks (including linear containment, secrecy, stratification).
    for item in &file.items {
        match item {
            TopItem::Import(imp) => {
                push_unique(&mut meta.vocab_imports, &imp.name.node);
            }
            TopItem::UseVocab(uv) => {
                push_unique(&mut meta.vocab_imports, &uv.name.node);
            }
            TopItem::Param(p) => {
                validate_type_expr_v3(&p.ty, &ctx.top_params, &ctx, false)?;
                check_stratification_expr(&p.expr, &ctx.top_params, &ctx.top_spec_levels, &ctx)?;
                if let Some(v) = eval_param_u64(p, &ctx.top_params) {
                    ctx.top_params.insert(p.name.node.clone(), v);
                }
                if let TypeExpr::Spec { level: Some(lvl) } = p.ty.node.strip_grade() {
                    ctx.top_spec_levels.insert(p.name.node.clone(), *lvl);
                }
            }
            TopItem::Struct(st) => {
                validate_struct_decl_v3(st, &ctx.top_params, &ctx)?;
            }
            TopItem::Enum(en) => {
                for v in &en.variants {
                    for pt in &v.payload_types {
                        validate_type_expr_v3(pt, &ctx.top_params, &ctx, false)?;
                        if contains_linear_type(&pt.node, &ctx) {
                            return Err(SpecError::Type {
                                span: pt.span,
                                message: format!(
                                    "enum '{}' variant '{}' cannot contain a linear type",
                                    en.name.node, v.name.node
                                ),
                            });
                        }
                    }
                }
            }
            TopItem::Def(d) => {
                validate_def_decl_v3(d, &ctx.top_params, &ctx.top_spec_levels, &ctx)?;
            }
            TopItem::Inductive(ind) => {
                let mut local_spec_levels = ctx.top_spec_levels.clone();
                for p in &ind.params {
                    validate_type_expr_v3(&p.ty, &ctx.top_params, &ctx, false)?;
                    if let TypeExpr::Spec { level: Some(lvl) } = p.ty.node.strip_grade() {
                        local_spec_levels.insert(p.name.node.clone(), *lvl);
                    }
                }
                for r in &ind.rules {
                    check_stratification_expr(&r.body, &ctx.top_params, &local_spec_levels, &ctx)?;
                }
            }
            TopItem::ExternPort(ep) => {
                validate_extern_port_v3(ep, &ctx.top_params, &ctx.top_spec_levels, &ctx)?;
                meta.extern_ports.push(extern_port_to_meta(ep));
            }
            TopItem::Vocab(vb) => {
                for vi in &vb.items {
                    match vi {
                        VocabItem::UseVocab(uv) => {
                            push_unique(&mut meta.vocab_imports, &uv.name.node);
                        }
                        VocabItem::Param(p) => {
                            validate_type_expr_v3(&p.ty, &ctx.top_params, &ctx, false)?;
                            check_stratification_expr(
                                &p.expr,
                                &ctx.top_params,
                                &ctx.top_spec_levels,
                                &ctx,
                            )?;
                            if let Some(v) = eval_param_u64(p, &ctx.top_params) {
                                ctx.top_params.insert(p.name.node.clone(), v);
                            }
                            if let TypeExpr::Spec { level: Some(lvl) } = p.ty.node.strip_grade() {
                                ctx.top_spec_levels.insert(p.name.node.clone(), *lvl);
                            }
                        }
                        VocabItem::Struct(st) => {
                            validate_struct_decl_v3(st, &ctx.top_params, &ctx)?;
                        }
                        VocabItem::Enum(en) => {
                            for v in &en.variants {
                                for pt in &v.payload_types {
                                    validate_type_expr_v3(pt, &ctx.top_params, &ctx, false)?;
                                    if contains_linear_type(&pt.node, &ctx) {
                                        return Err(SpecError::Type {
                                            span: pt.span,
                                            message: format!(
                                                "enum '{}' variant '{}' cannot contain a linear type",
                                                en.name.node, v.name.node
                                            ),
                                        });
                                    }
                                }
                            }
                        }
                        VocabItem::Def(d) => {
                            validate_def_decl_v3(d, &ctx.top_params, &ctx.top_spec_levels, &ctx)?;
                        }
                        VocabItem::Inductive(ind) => {
                            let mut local_spec_levels = ctx.top_spec_levels.clone();
                            for p in &ind.params {
                                validate_type_expr_v3(&p.ty, &ctx.top_params, &ctx, false)?;
                                if let TypeExpr::Spec { level: Some(lvl) } = p.ty.node.strip_grade()
                                {
                                    local_spec_levels.insert(p.name.node.clone(), *lvl);
                                }
                            }
                            for r in &ind.rules {
                                check_stratification_expr(
                                    &r.body,
                                    &ctx.top_params,
                                    &local_spec_levels,
                                    &ctx,
                                )?;
                            }
                        }
                        VocabItem::ExternPort(ep) => {
                            validate_extern_port_v3(
                                ep,
                                &ctx.top_params,
                                &ctx.top_spec_levels,
                                &ctx,
                            )?;
                            meta.extern_ports.push(extern_port_to_meta(ep));
                        }
                        VocabItem::Assume(a) => {
                            check_stratification_expr(
                                &a.expr,
                                &ctx.top_params,
                                &ctx.top_spec_levels,
                                &ctx,
                            )?;
                        }
                        VocabItem::Invariant(inv) => {
                            check_stratification_expr(
                                inv,
                                &ctx.top_params,
                                &ctx.top_spec_levels,
                                &ctx,
                            )?;
                        }
                        VocabItem::Label(_) => {}
                    }
                }
            }
            _ => {}
        }
    }

    // Pass 2: Validate every behavioral block in the file.
    let mut pures: Vec<&PureSpec> = Vec::new();
    let mut machines: Vec<&MachineSpec> = Vec::new();
    let mut streams: Vec<&StreamSpec> = Vec::new();
    let mut relates: Vec<&RelateSpec> = Vec::new();
    let mut protocols: Vec<&ProtocolBlock> = Vec::new();
    let mut composes: Vec<&ComposeSpec> = Vec::new();
    let mut crns: Vec<&CrnSpec> = Vec::new();
    let mut hyperprops: Vec<&HyperpropertyBlock> = Vec::new();
    let mut vocab_names: Vec<&str> = Vec::new();

    for item in &file.items {
        match item {
            TopItem::Pure(p) => {
                validate_pure_v3(p, &ctx, &mut meta)?;
                pures.push(p);
            }
            TopItem::Machine(m) => {
                validate_machine_v3(m, &ctx, &mut meta)?;
                machines.push(m);
            }
            TopItem::Stream(s) => {
                validate_stream_v3(s, &ctx, &mut meta)?;
                streams.push(s);
            }
            TopItem::Relate(r) => {
                validate_relate_v3(r, &ctx, &mut meta)?;
                relates.push(r);
            }
            TopItem::Protocol(pr) => {
                validate_protocol_v3(pr, &ctx, &mut meta)?;
                protocols.push(pr);
            }
            TopItem::Compose(c) => {
                validate_compose_v3(c, &ctx, &mut meta)?;
                composes.push(c);
            }
            TopItem::Crn(crn) => {
                validate_crn_v3(crn, &ctx, &mut meta)?;
                crns.push(crn);
            }
            TopItem::Hyperproperty(hp) => {
                meta.has_hyperproperty = true;
                check_stratification_hyper_body(
                    &hp.body,
                    &ctx.top_params,
                    &ctx.top_spec_levels,
                    &ctx,
                )?;
                hyperprops.push(hp);
            }
            TopItem::Vocab(vb) => {
                vocab_names.push(vb.name.node.as_str());
            }
            _ => {}
        }
    }

    // Validate deploy and hyperproperty targets reference a declared item in this file.
    let declared_targets: HashSet<&str> = pures
        .iter()
        .map(|p| p.name.node.as_str())
        .chain(machines.iter().map(|m| m.name.node.as_str()))
        .chain(streams.iter().map(|s| s.name.node.as_str()))
        .chain(relates.iter().map(|r| r.name.node.as_str()))
        .chain(protocols.iter().map(|p| p.name.node.as_str()))
        .chain(composes.iter().map(|c| c.name.node.as_str()))
        .chain(crns.iter().map(|c| c.name.node.as_str()))
        .collect();

    for (&target, &d) in &deploy_map {
        if !declared_targets.contains(target) {
            return Err(SpecError::UnboundIdent {
                span: d.name.span,
                name: d.name.node.clone(),
            });
        }
    }
    for hp in &hyperprops {
        if !declared_targets.contains(hp.target.node.as_str()) {
            return Err(SpecError::UnboundIdent {
                span: hp.target.span,
                name: hp.target.node.clone(),
            });
        }
    }

    // Pass 3: Pick primary item deterministically from behavioral items ONLY, build CheckOutput,
    // and validate EVERY DeployBlock in `deploy_map` (including non-primary and child deploys!).
    let mut validated_deploys: HashSet<&str> = HashSet::new();

    let mut result = if let Some(&comp) = composes.first() {
        build_v3_compose_output(
            comp,
            &machines,
            &deploy_map,
            &ctx,
            meta,
            &mut validated_deploys,
        )?
    } else if let Some(&m) = machines.first() {
        let deploy = deploy_map.get(m.name.node.as_str()).copied();
        if deploy.is_some() {
            validated_deploys.insert(m.name.node.as_str());
        }
        build_v3_machine_output(m, deploy, &ctx, meta)?
    } else if let Some(&s) = streams.first() {
        let deploy = deploy_map.get(s.name.node.as_str()).copied();
        if deploy.is_some() {
            validated_deploys.insert(s.name.node.as_str());
        }
        build_v3_stream_output(s, deploy, &ctx, meta)?
    } else if let Some(&pr) = protocols.first() {
        let deploy = deploy_map.get(pr.name.node.as_str()).copied();
        if deploy.is_some() {
            validated_deploys.insert(pr.name.node.as_str());
        }
        build_v3_protocol_output(pr, deploy, &ctx, meta)?
    } else if let Some(&crn) = crns.first() {
        let deploy = deploy_map.get(crn.name.node.as_str()).copied();
        if deploy.is_some() {
            validated_deploys.insert(crn.name.node.as_str());
        }
        build_v3_crn_output(crn, deploy, &ctx, meta)?
    } else if let Some(&r) = relates.first() {
        let deploy = deploy_map.get(r.name.node.as_str()).copied();
        if deploy.is_some() {
            validated_deploys.insert(r.name.node.as_str());
        }
        build_v3_relate_output(r, deploy, &ctx, meta)?
    } else if let Some(&p) = pures.first() {
        let deploy = deploy_map.get(p.name.node.as_str()).copied();
        if deploy.is_some() {
            validated_deploys.insert(p.name.node.as_str());
        }
        build_v3_pure_output(p, deploy, &ctx, meta)?
    } else if let Some(&vname) = vocab_names.first() {
        meta.spec_kind = ExtendedSpecKind::Vocab;
        CheckOutput {
            spec_name: vname.to_string(),
            lowered: LoweredSpec::Pure(LoweredPureSpec {
                name: vname.to_string(),
                array_bounds: Vec::new(),
                input_arrays: Vec::new(),
                scalar_names: Vec::new(),
                scalar_count: 0,
                output_name: "unit".to_string(),
                output_type: Type::Unit,
                out_words: 0,
                out_is_array: false,
                requires: Vec::new(),
                ensures: Vec::new(),
                tie: TiePolicy::Any,
                budget: DEFAULT_PURE_BUDGET,
            }),
            explicit_step_budget: None,
            explicit_effect_budget: None,
            effective_max_hops: None,
            v3_meta: meta,
            lowered_v3: None,
            deploy_budget_v3: None,
        }
    } else {
        return Err(SpecError::VacuousSpec {
            span: Span::new(1, 1, 0, 0),
            message: "file contains no specification, machine, stream, relate, protocol, compose, crn, or vocab block".to_string(),
        });
    };

    // Validate every remaining DeployBlock (non-primary specs/machines/streams/relates/etc.).
    validate_remaining_deploys(
        &deploy_map,
        &validated_deploys,
        &pures,
        &machines,
        &streams,
        &relates,
        &protocols,
        &crns,
        &ctx,
    )?;

    // Losslessly lower every executable v3/v4/v5 specification into `LoweredSpecV3` +
    // `DeployBudgetV3Spec` (leaving vocab-only libraries with `None`).
    if result.v3_meta.spec_kind != ExtendedSpecKind::Vocab {
        let (lowered_v3, deploy_budget_v3) = super::v3_lower::lower_v3_file(
            file,
            &result.v3_meta,
            &result.lowered,
            result.explicit_effect_budget,
        )?;
        result.lowered_v3 = Some(lowered_v3);
        result.deploy_budget_v3 = Some(deploy_budget_v3);
    }

    Ok(result)
}

#[allow(clippy::too_many_arguments)]
fn validate_remaining_deploys(
    deploy_map: &HashMap<&str, &DeployBlock>,
    validated: &HashSet<&str>,
    pures: &[&PureSpec],
    machines: &[&MachineSpec],
    streams: &[&StreamSpec],
    relates: &[&RelateSpec],
    protocols: &[&ProtocolBlock],
    crns: &[&CrnSpec],
    ctx: &V3Context<'_>,
) -> Result<(), SpecError> {
    for (&target, &deploy) in deploy_map {
        if validated.contains(target) {
            continue;
        }
        let mut scratch_meta = SpecV3Metadata::default();
        if let Some(&p) = pures.iter().find(|p| p.name.node == target) {
            let local_params = extend_params(&ctx.top_params, &p.params);
            let mut array_lens = HashMap::new();
            let mut min_n = None;
            for inp in &p.inputs {
                if let Some((mn, mx)) = type_len_bounds(&inp.ty.node, &local_params) {
                    if min_n.is_none() {
                        min_n = Some(mn);
                    }
                    array_lens.insert(inp.name.node.clone(), (mn, mx));
                }
            }
            let _ = validate_and_extract_deploy_meta(
                deploy,
                &local_params,
                &array_lens,
                min_n.unwrap_or(1),
                &mut scratch_meta,
            )?;
        } else if let Some(&m) = machines.iter().find(|m| m.name.node == target) {
            let local_params = extend_params(&ctx.top_params, &m.params);
            let (_, wc) = build_state_fields(&m.states, &local_params, ctx, &mut scratch_meta, None, 0)?;
            let _ = validate_and_extract_deploy_meta(
                deploy,
                &local_params,
                &HashMap::new(),
                (wc as u64).max(1),
                &mut scratch_meta,
            )?;
        } else if let Some(&s) = streams.iter().find(|s| s.name.node == target) {
            let local_params = extend_params(&ctx.top_params, &s.params);
            let mut array_lens = HashMap::new();
            for inp in &s.inputs {
                if let Some(b) = type_len_bounds(&inp.ty.node, &local_params) {
                    array_lens.insert(inp.name.node.clone(), b);
                }
            }
            let min_n = s
                .inputs
                .iter()
                .find_map(|i| type_len_bounds(&i.ty.node, &local_params).map(|(mn, _)| mn))
                .unwrap_or(1);
            let _ = validate_and_extract_deploy_meta(
                deploy,
                &local_params,
                &array_lens,
                min_n,
                &mut scratch_meta,
            )?;
        } else if let Some(&r) = relates.iter().find(|r| r.name.node == target) {
            let local_params = extend_params(&ctx.top_params, &r.params);
            let mut array_lens = HashMap::new();
            let min_n = if let Some((mn, mx)) = type_len_bounds(&r.lhs.ty.node, &local_params) {
                array_lens.insert(r.lhs.name.node.clone(), (mn, mx));
                mn
            } else {
                1
            };
            let _ = validate_and_extract_deploy_meta(
                deploy,
                &local_params,
                &array_lens,
                min_n,
                &mut scratch_meta,
            )?;
        } else if let Some(&pr) = protocols.iter().find(|pr| pr.name.node == target) {
            let local_params = extend_params(&ctx.top_params, &pr.params);
            let (_, wc) = build_state_fields(&pr.states, &local_params, ctx, &mut scratch_meta, None, 0)?;
            let _ = validate_and_extract_deploy_meta(
                deploy,
                &local_params,
                &HashMap::new(),
                (wc as u64).max(1),
                &mut scratch_meta,
            )?;
        } else if let Some(&crn) = crns.iter().find(|c| c.name.node == target) {
            let local_params = extend_params(&ctx.top_params, &crn.params);
            let (_, wc) = build_state_fields(&crn.states, &local_params, ctx, &mut scratch_meta, None, 0)?;
            let _ = validate_and_extract_deploy_meta(
                deploy,
                &local_params,
                &HashMap::new(),
                (wc as u64).max(1),
                &mut scratch_meta,
            )?;
        } else {
            let _ = validate_and_extract_deploy_meta(
                deploy,
                &ctx.top_params,
                &HashMap::new(),
                1,
                &mut scratch_meta,
            )?;
        }
    }
    Ok(())
}

fn extend_params(base: &HashMap<String, u64>, decls: &[ParamDecl]) -> HashMap<String, u64> {
    let mut local = base.clone();
    for p in decls {
        if let Some(v) = eval_param_u64(p, &local) {
            local.insert(p.name.node.clone(), v);
        }
    }
    local
}

fn validate_struct_decl_v3(
    st: &StructDecl,
    params: &HashMap<String, u64>,
    ctx: &V3Context<'_>,
) -> Result<(), SpecError> {
    for f in &st.fields {
        validate_type_expr_v3(&f.ty, params, ctx, st.is_linear)?;
        if !st.is_linear && contains_linear_type(&f.ty.node, ctx) {
            return Err(SpecError::Type {
                span: f.span,
                message: format!(
                    "non-linear struct '{}' cannot contain linear field '{}'; mark the struct 'linear'",
                    st.name.node, f.name.node
                ),
            });
        }
    }
    Ok(())
}

fn validate_def_decl_v3(
    d: &DefDecl,
    params: &HashMap<String, u64>,
    top_spec_levels: &HashMap<String, u64>,
    ctx: &V3Context<'_>,
) -> Result<(), SpecError> {
    let mut local_spec_levels = top_spec_levels.clone();
    let mut secret_params: HashSet<String> = HashSet::new();
    for p in &d.params {
        validate_type_expr_v3(&p.ty, params, ctx, false)?;
        if let TypeExpr::Spec { level: Some(lvl) } = p.ty.node.strip_grade() {
            local_spec_levels.insert(p.name.node.clone(), *lvl);
        }
        if is_secret_type(&p.ty.node, ctx) {
            secret_params.insert(p.name.node.clone());
        }
    }
    validate_type_expr_v3(&d.ret_ty, params, ctx, false)?;

    // Core #8 stratification inside def body.
    check_stratification_expr(&d.body, params, &local_spec_levels, ctx)?;

    // Core #3 secrecy inside def body: forbid secret side-channels & returning undeclassified secret as public.
    let empty_dec = HashMap::new();
    check_expr_no_secret_side_channel(&d.body, &secret_params, &empty_dec, ctx)?;
    if !is_secret_type(&d.ret_ty.node, ctx)
        && is_expr_secret(&d.body.node, &secret_params, &empty_dec, ctx)
    {
        return Err(SpecError::SecretLeakViolation {
            span: d.body.span,
            message: format!(
                "def '{}' returns undeclassified secret value as a public type",
                d.name.node
            ),
        });
    }
    Ok(())
}

fn validate_extern_port_v3(
    ep: &ExternPortDecl,
    params: &HashMap<String, u64>,
    spec_levels: &HashMap<String, u64>,
    ctx: &V3Context<'_>,
) -> Result<(), SpecError> {
    for eff in &ep.effects {
        for p in &eff.params {
            validate_type_expr_v3(&p.ty, params, ctx, false)?;
        }
    }
    for ev in &ep.events {
        for p in &ev.params {
            validate_type_expr_v3(&p.ty, params, ctx, false)?;
        }
    }
    for a in &ep.assumes {
        check_stratification_expr(&a.expr, params, spec_levels, ctx)?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Per-construct v3/v4/v5 validators
// ---------------------------------------------------------------------------

fn validate_pure_v3(
    spec: &PureSpec,
    ctx: &V3Context<'_>,
    meta: &mut SpecV3Metadata,
) -> Result<(), SpecError> {
    let mut local_params = ctx.top_params.clone();
    let mut spec_levels = ctx.top_spec_levels.clone();
    for uv in &spec.vocab_uses {
        push_unique(&mut meta.vocab_imports, &uv.name.node);
    }
    for p in &spec.params {
        validate_type_expr_v3(&p.ty, &local_params, ctx, false)?;
        check_stratification_expr(&p.expr, &local_params, &spec_levels, ctx)?;
        if let Some(v) = eval_param_u64(p, &local_params) {
            local_params.insert(p.name.node.clone(), v);
        }
        if let TypeExpr::Spec { level: Some(lvl) } = p.ty.node.strip_grade() {
            spec_levels.insert(p.name.node.clone(), *lvl);
        }
    }
    if spec.ties.len() > 1 {
        return Err(SpecError::Parse {
            span: spec.ties[1].span,
            message: format!(
                "pure spec '{}' may declare at most one 'tie' clause",
                spec.name.node
            ),
        });
    }
    if spec.inputs.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: spec.span,
            message: format!("pure spec '{}' must declare at least one input", spec.name.node),
        });
    }
    if spec.outputs.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: spec.span,
            message: format!("pure spec '{}' must declare at least one output", spec.name.node),
        });
    }
    if spec.ensures.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: spec.span,
            message: format!(
                "pure spec '{}' must declare at least one 'ensure' clause",
                spec.name.node
            ),
        });
    }

    let mut linear_inputs: HashMap<String, (Span, String)> = HashMap::new();
    let mut linear_outputs: HashMap<String, String> = HashMap::new();
    let mut secret_inputs: HashSet<String> = HashSet::new();
    let mut public_outputs: HashSet<String> = HashSet::new();
    let mut u64_vars: HashSet<String> = HashSet::new();
    let mut array_lens: HashMap<String, (u64, u64)> = HashMap::new();

    for inp in &spec.inputs {
        validate_type_expr_v3(&inp.ty, &local_params, ctx, false)?;
        if let Some(b) = type_len_bounds(&inp.ty.node, &local_params) {
            array_lens.insert(inp.name.node.clone(), b);
        }
        if is_linear_type(&inp.ty.node, ctx) {
            let base_key = canonical_stripped_type_key(&inp.ty.node);
            linear_inputs.insert(inp.name.node.clone(), (inp.span, base_key));
            if let TypeExpr::Named(n) = inp.ty.node.strip_grade() {
                push_unique(&mut meta.linear_types, n);
            }
        }
        if is_secret_type(&inp.ty.node, ctx) {
            secret_inputs.insert(inp.name.node.clone());
        }
        if matches!(inp.ty.node.strip_grade(), TypeExpr::U64) {
            u64_vars.insert(inp.name.node.clone());
        }
        if let TypeExpr::Spec { level: Some(lvl) } = inp.ty.node.strip_grade() {
            spec_levels.insert(inp.name.node.clone(), *lvl);
        }
    }
    for out in &spec.outputs {
        validate_type_expr_v3(&out.ty, &local_params, ctx, false)?;
        if is_linear_type(&out.ty.node, ctx) {
            let base_key = canonical_stripped_type_key(&out.ty.node);
            linear_outputs.insert(out.name.node.clone(), base_key);
            if let TypeExpr::Named(n) = out.ty.node.strip_grade() {
                push_unique(&mut meta.linear_types, n);
            }
        }
        if !is_secret_type(&out.ty.node, ctx) {
            public_outputs.insert(out.name.node.clone());
        }
        if matches!(out.ty.node.strip_grade(), TypeExpr::U64) {
            u64_vars.insert(out.name.node.clone());
        }
    }

    if !spec.hypers.is_empty() {
        meta.has_hyperproperty = true;
    }

    // Core #8 stratification on all require/ensure/hyper expressions.
    for req in &spec.requires {
        check_stratification_expr(req, &local_params, &spec_levels, ctx)?;
    }
    for ens in &spec.ensures {
        check_stratification_expr(ens, &local_params, &spec_levels, ctx)?;
        check_unsigned_lt_zero(ens, &u64_vars)?;
    }
    for h in &spec.hypers {
        check_stratification_hyper_body(&h.body, &local_params, &spec_levels, ctx)?;
    }

    // Core #3 linearity on pure specs: reject leaking a linear input AND cloning into >= 2 outputs.
    check_pure_linearity(&spec.requires, &spec.ensures, &linear_inputs, &linear_outputs)?;

    // Core #3 secrecy on pure specs: forbid secret side-channels and unblinded secret-to-public flow.
    if !secret_inputs.is_empty() {
        let mut blinding_vars: HashSet<String> = spec
            .entropies
            .iter()
            .map(|e| e.name.node.clone())
            .collect();
        for h in &spec.hypers {
            collect_dist_marginalized_vars(&h.body, &mut blinding_vars);
        }
        if let Some(hps) = ctx.hyperprops_by_target.get(&spec.name.node) {
            for hp in hps {
                collect_dist_marginalized_vars(&hp.body, &mut blinding_vars);
            }
        }
        let empty_dec = HashMap::new();
        for req in &spec.requires {
            check_expr_no_secret_side_channel(req, &secret_inputs, &empty_dec, ctx)?;
        }
        for ens in &spec.ensures {
            check_expr_no_secret_side_channel(ens, &secret_inputs, &empty_dec, ctx)?;
            check_pure_ensure_secrecy(
                ens,
                &secret_inputs,
                &public_outputs,
                &blinding_vars,
                ctx,
            )?;
        }
    }

    // Validate inline budgets if present.
    let min_n = spec
        .inputs
        .iter()
        .find_map(|i| type_len_bounds(&i.ty.node, &local_params).map(|(mn, _)| mn))
        .unwrap_or(1);
    for b in &spec.budgets {
        validate_inline_budget_v3(b, &local_params, &array_lens, min_n)?;
    }

    Ok(())
}

fn validate_machine_v3(
    spec: &MachineSpec,
    ctx: &V3Context<'_>,
    meta: &mut SpecV3Metadata,
) -> Result<(), SpecError> {
    let mut local_params = ctx.top_params.clone();
    let mut spec_levels = ctx.top_spec_levels.clone();
    for uv in &spec.vocab_uses {
        push_unique(&mut meta.vocab_imports, &uv.name.node);
    }
    for p in &spec.params {
        validate_type_expr_v3(&p.ty, &local_params, ctx, false)?;
        check_stratification_expr(&p.expr, &local_params, &spec_levels, ctx)?;
        if let Some(v) = eval_param_u64(p, &local_params) {
            local_params.insert(p.name.node.clone(), v);
        }
        if let TypeExpr::Spec { level: Some(lvl) } = p.ty.node.strip_grade() {
            spec_levels.insert(p.name.node.clone(), *lvl);
        }
    }
    if spec.handlers.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: spec.span,
            message: format!(
                "machine '{}' must declare at least one 'on' handler",
                spec.name.node
            ),
        });
    }

    let mut secret_states: HashSet<String> = HashSet::new();
    for st in &spec.states {
        validate_type_expr_v3(&st.ty, &local_params, ctx, false)?;
        if let Some(ref init) = st.init {
            check_stratification_expr(init, &local_params, &spec_levels, ctx)?;
        }
        if is_secret_type(&st.ty.node, ctx) {
            secret_states.insert(st.name.node.clone());
        }
        if let TypeExpr::Spec { level: Some(lvl) } = st.ty.node.strip_grade() {
            spec_levels.insert(st.name.node.clone(), *lvl);
        }
    }

    let mut effect_param_secrecy: HashMap<String, Vec<bool>> = HashMap::new();
    for eff in &spec.effects {
        let mut secs = Vec::with_capacity(eff.params.len());
        for p in &eff.params {
            validate_type_expr_v3(&p.ty, &local_params, ctx, false)?;
            secs.push(is_secret_type(&p.ty.node, ctx));
            if is_linear_type(&p.ty.node, ctx)
                && let TypeExpr::Named(n) = p.ty.node.strip_grade()
            {
                push_unique(&mut meta.linear_types, n);
            }
        }
        effect_param_secrecy.insert(eff.name.node.clone(), secs);
    }

    for ep in &spec.extern_ports {
        validate_extern_port_v3(ep, &local_params, &spec_levels, ctx)?;
        meta.extern_ports.push(extern_port_to_meta(ep));
    }
    for a in &spec.assumes {
        check_stratification_expr(&a.expr, &local_params, &spec_levels, ctx)?;
    }
    if !spec.assumes.is_empty() {
        meta.extern_ports.push(ExternPortMeta {
            name: format!("{}_assumptions", spec.name.node),
            effects: Vec::new(),
            events: Vec::new(),
            assumptions: spec
                .assumes
                .iter()
                .map(|a| canonical_expr_string(&a.expr.node))
                .collect(),
        });
    }
    for ode in &spec.odes {
        check_stratification_expr(&ode.rhs, &local_params, &spec_levels, ctx)?;
    }
    if !spec.odes.is_empty() {
        meta.has_ode = true;
    }

    // M6: Validate ALL `recover` entries (not just the first!).
    let handler_names: HashSet<&str> = spec.handlers.iter().map(|h| h.name.node.as_str()).collect();
    for rec in &spec.recovers {
        if rec.steps == 0 {
            return Err(SpecError::InvalidDomain {
                span: rec.span,
                message: "recover within steps must be at least 1".to_string(),
            });
        }
        if let Some(ref via) = rec.via_handler
            && !handler_names.contains(via.node.as_str())
        {
            return Err(SpecError::UnboundIdent {
                span: via.span,
                name: via.node.clone(),
            });
        }
        meta.recover_steps = Some(meta.recover_steps.map_or(rec.steps, |cur| cur.min(rec.steps)));
    }
    if !spec.hypers.is_empty() {
        meta.has_hyperproperty = true;
    }

    for inv in &spec.invariants {
        check_stratification_expr(inv, &local_params, &spec_levels, ctx)?;
    }
    for h in &spec.hypers {
        check_stratification_hyper_body(&h.body, &local_params, &spec_levels, ctx)?;
    }

    for h in &spec.handlers {
        validate_handler_v3(
            h,
            &local_params,
            &secret_states,
            &effect_param_secrecy,
            &spec_levels,
            ctx,
            meta,
        )?;
    }

    let empty_arrs = HashMap::new();
    for b in &spec.budgets {
        validate_inline_budget_v3(b, &local_params, &empty_arrs, 1)?;
    }

    Ok(())
}

fn validate_handler_v3(
    handler: &OnHandler,
    params: &HashMap<String, u64>,
    secret_states: &HashSet<String>,
    effect_param_secrecy: &HashMap<String, Vec<bool>>,
    spec_levels: &HashMap<String, u64>,
    ctx: &V3Context<'_>,
    meta: &mut SpecV3Metadata,
) -> Result<(), SpecError> {
    validate_type_expr_v3(&handler.ok_type, params, ctx, false)?;
    if is_linear_type(&handler.ok_type.node, ctx)
        && let TypeExpr::Named(n) = handler.ok_type.node.strip_grade()
    {
        push_unique(&mut meta.linear_types, n);
    }

    let mut linear_env = LinearEnv::default();
    let mut secret_vars: HashSet<String> = secret_states.clone();
    let mut local_spec_levels = spec_levels.clone();

    for p in &handler.params {
        validate_type_expr_v3(&p.ty, params, ctx, false)?;
        if is_linear_type(&p.ty.node, ctx) {
            linear_env
                .vars
                .insert(p.name.node.clone(), LinearUsage::new(p.span));
            if let TypeExpr::Named(n) = p.ty.node.strip_grade() {
                push_unique(&mut meta.linear_types, n);
            }
        }
        if is_secret_type(&p.ty.node, ctx) {
            secret_vars.insert(p.name.node.clone());
        }
        if let TypeExpr::Spec { level: Some(lvl) } = p.ty.node.strip_grade() {
            local_spec_levels.insert(p.name.node.clone(), *lvl);
        }
    }

    // Track persist_barrier presence & check stratification inside handler body (propagating `let` Spec<L>).
    scan_handler_meta_and_strat(&handler.body, params, &mut local_spec_levels, ctx, meta)?;

    // Always run O(n) single-environment structured linearity check (also catches locally minted linear values!).
    let terminated = check_linearity_stmts(&handler.body, &mut linear_env, ctx)?;
    if !terminated {
        verify_all_linear_consumed(&linear_env.vars)?;
    }

    // Always run secrecy taint propagation and side-channel checks along every path.
    let mut declassified: HashMap<String, HashSet<String>> = HashMap::new();
    let ok_is_secret = is_secret_type(&handler.ok_type.node, ctx);
    let _ = check_secrecy_stmts(
        &handler.body,
        secret_states,
        effect_param_secrecy,
        ok_is_secret,
        &mut secret_vars,
        &mut declassified,
        ctx,
    )?;

    Ok(())
}

fn validate_stream_v3(
    spec: &StreamSpec,
    ctx: &V3Context<'_>,
    meta: &mut SpecV3Metadata,
) -> Result<(), SpecError> {
    let mut local_params = ctx.top_params.clone();
    let mut spec_levels = ctx.top_spec_levels.clone();
    for uv in &spec.vocab_uses {
        push_unique(&mut meta.vocab_imports, &uv.name.node);
    }
    for p in &spec.params {
        validate_type_expr_v3(&p.ty, &local_params, ctx, false)?;
        check_stratification_expr(&p.expr, &local_params, &spec_levels, ctx)?;
        if let Some(v) = eval_param_u64(p, &local_params) {
            local_params.insert(p.name.node.clone(), v);
        }
        if let TypeExpr::Spec { level: Some(lvl) } = p.ty.node.strip_grade() {
            spec_levels.insert(p.name.node.clone(), *lvl);
        }
    }

    let mut array_lens: HashMap<String, (u64, u64)> = HashMap::new();
    let mut secret_states: HashSet<String> = HashSet::new();
    for st in &spec.states {
        validate_type_expr_v3(&st.ty, &local_params, ctx, false)?;
        if let Some(ref init) = st.init {
            check_stratification_expr(init, &local_params, &spec_levels, ctx)?;
        }
        if let Some(bounds) = type_len_bounds(&st.ty.node, &local_params) {
            array_lens.insert(st.name.node.clone(), bounds);
        }
        if is_secret_type(&st.ty.node, ctx) {
            secret_states.insert(st.name.node.clone());
        }
        if let TypeExpr::Spec { level: Some(lvl) } = st.ty.node.strip_grade() {
            spec_levels.insert(st.name.node.clone(), *lvl);
        }
    }

    let mut linear_inputs: HashMap<String, (Span, String)> = HashMap::new();
    let mut secret_vars: HashSet<String> = secret_states.clone();
    for inp in &spec.inputs {
        validate_type_expr_v3(&inp.ty, &local_params, ctx, false)?;
        if let Some(bounds) = type_len_bounds(&inp.ty.node, &local_params) {
            array_lens.insert(inp.name.node.clone(), bounds);
        }
        if is_linear_type(&inp.ty.node, ctx) {
            let base_key = canonical_stripped_type_key(&inp.ty.node);
            linear_inputs.insert(inp.name.node.clone(), (inp.span, base_key));
            if let TypeExpr::Named(n) = inp.ty.node.strip_grade() {
                push_unique(&mut meta.linear_types, n);
            }
        }
        if is_secret_type(&inp.ty.node, ctx) {
            secret_vars.insert(inp.name.node.clone());
        }
        if let TypeExpr::Spec { level: Some(lvl) } = inp.ty.node.strip_grade() {
            spec_levels.insert(inp.name.node.clone(), *lvl);
        }
    }

    // H1: Require at least one non-empty output.
    if spec.outputs.is_empty() {
        return Err(SpecError::NonProductiveStream {
            span: spec.span,
            message: format!(
                "stream '{}' must declare at least one non-empty 'output'",
                spec.name.node
            ),
        });
    }
    let mut has_non_empty_output = false;
    let mut output_names: HashSet<String> = HashSet::new();
    let mut linear_outputs: HashMap<String, String> = HashMap::new();
    let mut public_outputs: HashSet<String> = HashSet::new();
    for out in &spec.outputs {
        validate_type_expr_v3(&out.ty, &local_params, ctx, false)?;
        output_names.insert(out.name.node.clone());
        let is_empty_ty = matches!(out.ty.node.strip_grade(), TypeExpr::Unit)
            || type_len_bounds(&out.ty.node, &local_params).is_some_and(|(_, mx)| mx == 0);
        if !is_empty_ty {
            has_non_empty_output = true;
        }
        if is_linear_type(&out.ty.node, ctx) {
            let base_key = canonical_stripped_type_key(&out.ty.node);
            linear_outputs.insert(out.name.node.clone(), base_key);
            if let TypeExpr::Named(n) = out.ty.node.strip_grade() {
                push_unique(&mut meta.linear_types, n);
            }
        }
        if !is_secret_type(&out.ty.node, ctx) {
            public_outputs.insert(out.name.node.clone());
        }
    }
    if !has_non_empty_output {
        return Err(SpecError::NonProductiveStream {
            span: spec.span,
            message: format!(
                "stream '{}' outputs are all empty/Unit; at least one non-empty output is required",
                spec.name.node
            ),
        });
    }

    // H1: Reject dead top-level guards (`require false`) and vacuous output ensures (`ensure len(y) == 0`).
    for req in &spec.requires {
        if eval_const_bool_simple(&req.node, &local_params) == Some(false) {
            return Err(SpecError::NonProductiveStream {
                span: req.span,
                message: format!(
                    "stream '{}' has unsatisfiable 'require' guard",
                    spec.name.node
                ),
            });
        }
    }
    let mut produces_output = false;
    for ens in &spec.ensures {
        if is_vacuous_stream_ensure(&ens.node, &output_names, &local_params) {
            return Err(SpecError::NonProductiveStream {
                span: ens.span,
                message: format!(
                    "stream '{}' ensure clause forces empty or unsatisfiable output",
                    spec.name.node
                ),
            });
        }
        if expr_mentions_any_var(&ens.node, &output_names) {
            produces_output = true;
        }
    }

    if let Some(ref chunk) = spec.chunk {
        for stmt in &chunk.body {
            match stmt {
                ChunkStmt::Require(e) => {
                    if eval_const_bool_simple(&e.node, &local_params) == Some(false) {
                        return Err(SpecError::NonProductiveStream {
                            span: e.span,
                            message: format!(
                                "stream '{}' chunk has unsatisfiable 'require' guard",
                                spec.name.node
                            ),
                        });
                    }
                }
                ChunkStmt::Ensure(e) => {
                    if is_vacuous_stream_ensure(&e.node, &output_names, &local_params) {
                        return Err(SpecError::NonProductiveStream {
                            span: e.span,
                            message: format!(
                                "stream '{}' chunk ensure clause forces empty or unsatisfiable output",
                                spec.name.node
                            ),
                        });
                    }
                    if expr_mentions_any_var(&e.node, &output_names) {
                        produces_output = true;
                    }
                }
                ChunkStmt::Reply { .. } | ChunkStmt::Emit { .. } => {
                    produces_output = true;
                }
                ChunkStmt::Let { .. } | ChunkStmt::Next { .. } | ChunkStmt::Label(_) => {}
            }
        }
    }
    if !produces_output {
        return Err(SpecError::NonProductiveStream {
            span: spec.span,
            message: format!(
                "stream '{}' must define an 'on chunk' block or non-vacuous 'ensure' binding an output",
                spec.name.node
            ),
        });
    }

    // Core #1 productivity enforcement: MUST declare finite, strictly positive `within B steps` at TRUE `min_n`!
    let Some(ref ws) = spec.within_steps else {
        return Err(SpecError::NonProductiveStream {
            span: spec.span,
            message: format!(
                "stream '{}' must declare a finite positive 'within <bound> steps' productivity clause",
                spec.name.node
            ),
        });
    };

    let min_n = spec
        .inputs
        .iter()
        .find_map(|i| type_len_bounds(&i.ty.node, &local_params).map(|(mn, _)| mn))
        .unwrap_or(1);

    match &ws.bound {
        WithinStepsBound::Unbounded => {
            return Err(SpecError::NonProductiveStream {
                span: ws.span,
                message: format!(
                    "stream '{}' declares 'within unbounded steps'; non-productive streams are forbidden",
                    spec.name.node
                ),
            });
        }
        WithinStepsBound::Finite(expr) => {
            let lowered = lower_v3_budget_expr(expr, &local_params, &array_lens)?;
            if lowered.is_zero() || lowered.eval_u128(min_n) == 0 {
                return Err(SpecError::NonProductiveStream {
                    span: ws.span,
                    message: format!(
                        "stream '{}' 'within ... steps' bound must be strictly positive at minimum chunk size n={min_n}",
                        spec.name.node
                    ),
                });
            }
            meta.productive_stream = true;
            meta.stream_within_steps = Some(lowered);
        }
    }

    if !spec.hypers.is_empty() {
        meta.has_hyperproperty = true;
    }

    // Core #8 stratification across all stream clauses.
    for inv in &spec.invariants {
        check_stratification_expr(inv, &local_params, &spec_levels, ctx)?;
    }
    for req in &spec.requires {
        check_stratification_expr(req, &local_params, &spec_levels, ctx)?;
    }
    for ens in &spec.ensures {
        check_stratification_expr(ens, &local_params, &spec_levels, ctx)?;
    }
    for h in &spec.hypers {
        check_stratification_hyper_body(&h.body, &local_params, &spec_levels, ctx)?;
    }

    // Core #3 linearity & secrecy + Core #8 stratification on stream chunk.
    let mut chunk_spec_levels = spec_levels.clone();
    let mut linear_env = LinearEnv::default();
    for (name, (span, _)) in &linear_inputs {
        linear_env.vars.insert(name.clone(), LinearUsage::new(*span));
    }
    let mut all_requires: Vec<Spanned<Expr>> = spec.requires.clone();
    let mut all_ensures: Vec<Spanned<Expr>> = spec.ensures.clone();
    let mut declassified: HashMap<String, HashSet<String>> = HashMap::new();
    let mut blinding_vars: HashSet<String> = spec
        .entropies
        .iter()
        .map(|e| e.name.node.clone())
        .collect();
    for h in &spec.hypers {
        collect_dist_marginalized_vars(&h.body, &mut blinding_vars);
    }
    if let Some(hps) = ctx.hyperprops_by_target.get(&spec.name.node) {
        for hp in hps {
            collect_dist_marginalized_vars(&hp.body, &mut blinding_vars);
        }
    }

    for req in &spec.requires {
        check_expr_no_secret_side_channel(req, &secret_vars, &declassified, ctx)?;
        if is_expr_secret(&req.node, &secret_vars, &declassified, ctx) {
            return Err(SpecError::SecretLeakViolation {
                span: req.span,
                message: "stream 'require' guard depends on undeclassified secret value".to_string(),
            });
        }
    }
    for ens in &spec.ensures {
        check_expr_no_secret_side_channel(ens, &secret_vars, &declassified, ctx)?;
        if !secret_vars.is_empty() {
            check_pure_ensure_secrecy(ens, &secret_vars, &public_outputs, &blinding_vars, ctx)?;
        }
    }

    let mut chunk_has_imperative_linear_sink = false;
    if let Some(ref chunk) = spec.chunk {
        let primary_out_is_secret = spec
            .outputs
            .first()
            .is_some_and(|o| is_secret_type(&o.ty.node, ctx));
        for stmt in &chunk.body {
            match stmt {
                ChunkStmt::Require(e) => {
                    check_stratification_expr(e, &local_params, &chunk_spec_levels, ctx)?;
                    check_no_use_after_move(e, &linear_env.vars)?;
                    check_expr_no_secret_side_channel(e, &secret_vars, &declassified, ctx)?;
                    if is_expr_secret(&e.node, &secret_vars, &declassified, ctx) {
                        return Err(SpecError::SecretLeakViolation {
                            span: e.span,
                            message: "stream chunk 'require' guard depends on undeclassified secret value".to_string(),
                        });
                    }
                    all_requires.push(e.clone());
                }
                ChunkStmt::Ensure(e) => {
                    check_stratification_expr(e, &local_params, &chunk_spec_levels, ctx)?;
                    check_no_use_after_move(e, &linear_env.vars)?;
                    check_expr_no_secret_side_channel(e, &secret_vars, &declassified, ctx)?;
                    if !secret_vars.is_empty() {
                        check_pure_ensure_secrecy(
                            e,
                            &secret_vars,
                            &public_outputs,
                            &blinding_vars,
                            ctx,
                        )?;
                    }
                    all_ensures.push(e.clone());
                }
                ChunkStmt::Let { name, value, span } => {
                    check_stratification_expr(value, &local_params, &chunk_spec_levels, ctx)?;
                    if let Some(lvl) = infer_expr_spec_level(&value.node, &chunk_spec_levels, ctx) {
                        chunk_spec_levels.insert(name.node.clone(), lvl);
                    } else {
                        chunk_spec_levels.remove(&name.node);
                    }
                    check_let_linearity(&name.node, value, *span, &mut linear_env, ctx)?;
                    check_expr_no_secret_side_channel(value, &secret_vars, &declassified, ctx)?;
                    let val_sec = is_expr_secret(&value.node, &secret_vars, &declassified, ctx);
                    declassified.retain(|_, vars| !vars.contains(&name.node));
                    if val_sec {
                        secret_vars.insert(name.node.clone());
                    } else {
                        secret_vars.remove(&name.node);
                    }
                }
                ChunkStmt::Next { target, value, span } => {
                    check_stratification_lvalue(target, &local_params, &chunk_spec_levels, ctx)?;
                    check_stratification_expr(value, &local_params, &chunk_spec_levels, ctx)?;
                    scan_lvalue_linearity(target, &mut linear_env, ctx)?;
                    scan_expr_linearity(value, &mut linear_env, ctx)?;
                    check_lvalue_no_secret_index(target, &secret_vars, &declassified, ctx)?;
                    check_expr_no_secret_side_channel(value, &secret_vars, &declassified, ctx)?;
                    let target_name = &target.base_ident().node;
                    if !secret_states.contains(target_name)
                        && is_expr_secret(&value.node, &secret_vars, &declassified, ctx)
                    {
                        return Err(SpecError::SecretLeakViolation {
                            span: *span,
                            message: format!(
                                "assignment to public stream state '{target_name}' depends on undeclassified secret value"
                            ),
                        });
                    }
                    declassified.retain(|_, vars| !vars.contains(target_name));
                    if secret_states.contains(target_name) {
                        secret_vars.insert(target_name.clone());
                    }
                }
                ChunkStmt::Emit { args, .. } => {
                    chunk_has_imperative_linear_sink = true;
                    for a in args {
                        check_stratification_expr(a, &local_params, &chunk_spec_levels, ctx)?;
                        check_expr_no_secret_side_channel(a, &secret_vars, &declassified, ctx)?;
                        if is_expr_secret(&a.node, &secret_vars, &declassified, ctx) {
                            return Err(SpecError::SecretLeakViolation {
                                span: a.span,
                                message: "stream 'emit' leaks undeclassified secret value"
                                    .to_string(),
                            });
                        }
                    }
                    scan_emit_linearity(args, &mut linear_env, ctx)?;
                }
                ChunkStmt::Reply { value, span } => {
                    chunk_has_imperative_linear_sink = true;
                    check_stratification_expr(value, &local_params, &chunk_spec_levels, ctx)?;
                    scan_expr_linearity(value, &mut linear_env, ctx)?;
                    check_expr_no_secret_side_channel(value, &secret_vars, &declassified, ctx)?;
                    if !primary_out_is_secret
                        && is_expr_secret(&value.node, &secret_vars, &declassified, ctx)
                    {
                        return Err(SpecError::SecretLeakViolation {
                            span: *span,
                            message: "stream public 'reply' leaks undeclassified secret value"
                                .to_string(),
                        });
                    }
                }
                ChunkStmt::Label(_) => {}
            }
        }
    }

    // Check linear obligations in stream: either imperative chunk consumption OR declarative pure-style ensures.
    if !linear_env.vars.is_empty() {
        let has_declarative_output_ensures = !linear_outputs.is_empty()
            && all_ensures
                .iter()
                .any(|e| expr_mentions_any_var(&e.node, &output_names));
        if chunk_has_imperative_linear_sink || !has_declarative_output_ensures {
            verify_all_linear_consumed(&linear_env.vars)?;
        } else {
            // Verify any locally created linear `let` variables were consumed, and check pure-style linearity on inputs.
            let local_only: HashMap<String, LinearUsage> = linear_env
                .vars
                .iter()
                .filter(|(k, _)| !linear_inputs.contains_key(*k))
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect();
            verify_all_linear_consumed(&local_only)?;
            check_pure_linearity(&all_requires, &all_ensures, &linear_inputs, &linear_outputs)?;
        }
    }

    Ok(())
}

fn validate_relate_v3(
    spec: &RelateSpec,
    ctx: &V3Context<'_>,
    meta: &mut SpecV3Metadata,
) -> Result<(), SpecError> {
    let mut local_params = ctx.top_params.clone();
    let mut spec_levels = ctx.top_spec_levels.clone();
    for uv in &spec.vocab_uses {
        push_unique(&mut meta.vocab_imports, &uv.name.node);
    }
    for p in &spec.params {
        validate_type_expr_v3(&p.ty, &local_params, ctx, false)?;
        check_stratification_expr(&p.expr, &local_params, &spec_levels, ctx)?;
        if let Some(v) = eval_param_u64(p, &local_params) {
            local_params.insert(p.name.node.clone(), v);
        }
        if let TypeExpr::Spec { level: Some(lvl) } = p.ty.node.strip_grade() {
            spec_levels.insert(p.name.node.clone(), *lvl);
        }
    }
    validate_type_expr_v3(&spec.lhs.ty, &local_params, ctx, false)?;
    validate_type_expr_v3(&spec.rhs.ty, &local_params, ctx, false)?;
    if let TypeExpr::Spec { level: Some(lvl) } = spec.lhs.ty.node.strip_grade() {
        spec_levels.insert(spec.lhs.name.node.clone(), *lvl);
    }
    if let TypeExpr::Spec { level: Some(lvl) } = spec.rhs.ty.node.strip_grade() {
        spec_levels.insert(spec.rhs.name.node.clone(), *lvl);
    }
    if spec.ensures.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: spec.span,
            message: format!(
                "relate '{}' must declare at least one 'ensure' clause",
                spec.name.node
            ),
        });
    }
    if !spec.hypers.is_empty() {
        meta.has_hyperproperty = true;
    }

    let mut secret_vars: HashSet<String> = HashSet::new();
    if is_secret_type(&spec.lhs.ty.node, ctx) {
        secret_vars.insert(spec.lhs.name.node.clone());
    }
    if is_secret_type(&spec.rhs.ty.node, ctx) {
        secret_vars.insert(spec.rhs.name.node.clone());
    }
    let empty_dec = HashMap::new();

    for req in &spec.requires {
        check_stratification_expr(req, &local_params, &spec_levels, ctx)?;
        check_expr_no_secret_side_channel(req, &secret_vars, &empty_dec, ctx)?;
    }
    for ens in &spec.ensures {
        check_stratification_expr(ens, &local_params, &spec_levels, ctx)?;
        check_expr_no_secret_side_channel(ens, &secret_vars, &empty_dec, ctx)?;
    }
    for rt in &spec.roundtrips {
        check_stratification_expr(&rt.expr, &local_params, &spec_levels, ctx)?;
        check_expr_no_secret_side_channel(&rt.expr, &secret_vars, &empty_dec, ctx)?;
    }
    for h in &spec.hypers {
        check_stratification_hyper_body(&h.body, &local_params, &spec_levels, ctx)?;
    }
    Ok(())
}

fn validate_protocol_v3(
    proto: &ProtocolBlock,
    ctx: &V3Context<'_>,
    meta: &mut SpecV3Metadata,
) -> Result<(), SpecError> {
    let mut local_params = ctx.top_params.clone();
    let mut spec_levels = ctx.top_spec_levels.clone();
    for uv in &proto.vocab_uses {
        push_unique(&mut meta.vocab_imports, &uv.name.node);
    }
    for p in &proto.params {
        validate_type_expr_v3(&p.ty, &local_params, ctx, false)?;
        check_stratification_expr(&p.expr, &local_params, &spec_levels, ctx)?;
        if let Some(v) = eval_param_u64(p, &local_params) {
            local_params.insert(p.name.node.clone(), v);
        }
        if let TypeExpr::Spec { level: Some(lvl) } = p.ty.node.strip_grade() {
            spec_levels.insert(p.name.node.clone(), *lvl);
        }
    }
    if proto.steps.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: proto.span,
            message: format!(
                "protocol '{}' must declare at least one 'step' transition",
                proto.name.node
            ),
        });
    }
    let role_set: HashSet<&str> = proto.roles.iter().map(|r| r.node.as_str()).collect();
    let mut secret_states: HashSet<String> = HashSet::new();
    for st in &proto.states {
        validate_type_expr_v3(&st.ty, &local_params, ctx, false)?;
        if let Some(ref init) = st.init {
            check_stratification_expr(init, &local_params, &spec_levels, ctx)?;
        }
        if is_secret_type(&st.ty.node, ctx) {
            secret_states.insert(st.name.node.clone());
        }
        if let TypeExpr::Spec { level: Some(lvl) } = st.ty.node.strip_grade() {
            spec_levels.insert(st.name.node.clone(), *lvl);
        }
    }
    let mut effect_param_secrecy: HashMap<String, Vec<bool>> = HashMap::new();
    for eff in &proto.effects {
        let mut secs = Vec::with_capacity(eff.params.len());
        for p in &eff.params {
            validate_type_expr_v3(&p.ty, &local_params, ctx, false)?;
            secs.push(is_secret_type(&p.ty.node, ctx));
        }
        effect_param_secrecy.insert(eff.name.node.clone(), secs);
    }
    if !proto.hypers.is_empty() {
        meta.has_hyperproperty = true;
    }
    for inv in &proto.invariants {
        check_stratification_expr(inv, &local_params, &spec_levels, ctx)?;
    }
    for h in &proto.hypers {
        check_stratification_hyper_body(&h.body, &local_params, &spec_levels, ctx)?;
    }

    for step in &proto.steps {
        if !role_set.is_empty() && !role_set.contains(step.from_role.node.as_str()) {
            return Err(SpecError::UnboundIdent {
                span: step.from_role.span,
                name: step.from_role.node.clone(),
            });
        }
        for to_r in &step.to_roles {
            if !role_set.is_empty() && !role_set.contains(to_r.node.as_str()) {
                return Err(SpecError::UnboundIdent {
                    span: to_r.span,
                    name: to_r.node.clone(),
                });
            }
        }
        // Prepend `when` guards as `Require` statements so they undergo full secrecy,
        // linearity, and stratification validation!
        let mut body_with_whens = Vec::with_capacity(step.whens.len() + step.body.len());
        for w in &step.whens {
            body_with_whens.push(HandlerStmt::Require(w.clone()));
        }
        body_with_whens.extend(step.body.iter().cloned());

        let synth_handler = OnHandler {
            name: step.name.clone(),
            params: step.params.clone(),
            ok_type: step.ok_type.clone(),
            body: body_with_whens,
            span: step.span,
        };
        validate_handler_v3(
            &synth_handler,
            &local_params,
            &secret_states,
            &effect_param_secrecy,
            &spec_levels,
            ctx,
            meta,
        )?;
    }
    Ok(())
}

fn validate_compose_v3(
    comp: &ComposeSpec,
    ctx: &V3Context<'_>,
    meta: &mut SpecV3Metadata,
) -> Result<(), SpecError> {
    for uv in &comp.vocab_uses {
        push_unique(&mut meta.vocab_imports, &uv.name.node);
    }
    if comp.uses.is_empty() && comp.spawns.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: comp.span,
            message: format!(
                "compose '{}' must declare at least one 'use' or 'spawn' child machine",
                comp.name.node
            ),
        });
    }
    for ch in &comp.channels {
        validate_type_expr_v3(&ch.elem_ty, &ctx.top_params, ctx, false)?;
    }
    for nch in &comp.new_channels {
        validate_type_expr_v3(&nch.elem_ty, &ctx.top_params, ctx, false)?;
    }
    for sp in &comp.spawns {
        for a in &sp.args {
            check_stratification_expr(a, &ctx.top_params, &ctx.top_spec_levels, ctx)?;
        }
    }
    for am in &comp.at_most {
        if am.total == 0 || am.faulty >= am.total {
            return Err(SpecError::InvalidDomain {
                span: am.span,
                message: format!(
                    "invalid fault threshold 'at_most {} of {} faulty'",
                    am.faulty, am.total
                ),
            });
        }
    }
    for mh in &comp.max_hops {
        if mh.node == 0 || mh.node > MAX_HOPS_LIMIT {
            return Err(SpecError::InvalidDomain {
                span: mh.span,
                message: format!(
                    "compose '{}' max_hops ({}) must be in 1..={MAX_HOPS_LIMIT}",
                    comp.name.node, mh.node
                ),
            });
        }
    }
    for eh in &comp.exposed_handlers {
        for p in &eh.params {
            validate_type_expr_v3(&p.ty, &ctx.top_params, ctx, false)?;
        }
    }
    for u in &comp.utilities {
        let mut u_levels = ctx.top_spec_levels.clone();
        for p in &u.params {
            validate_type_expr_v3(&p.ty, &ctx.top_params, ctx, false)?;
            if let TypeExpr::Spec { level: Some(lvl) } = p.ty.node.strip_grade() {
                u_levels.insert(p.name.node.clone(), *lvl);
            }
        }
        check_stratification_expr(&u.expr, &ctx.top_params, &u_levels, ctx)?;
    }
    for ens in &comp.ensures {
        match ens {
            ComposeEnsureClause::Accountable { pred, .. } => {
                check_stratification_expr(pred, &ctx.top_params, &ctx.top_spec_levels, ctx)?;
            }
            ComposeEnsureClause::Expr(e) => {
                check_stratification_expr(e, &ctx.top_params, &ctx.top_spec_levels, ctx)?;
            }
            ComposeEnsureClause::IncentiveCompatible { .. }
            | ComposeEnsureClause::NashEquilibrium { .. } => {}
        }
    }
    for inv in &comp.invariants {
        check_stratification_expr(inv, &ctx.top_params, &ctx.top_spec_levels, ctx)?;
    }
    for h in &comp.hypers {
        check_stratification_hyper_body(&h.body, &ctx.top_params, &ctx.top_spec_levels, ctx)?;
    }
    if !comp.hypers.is_empty() {
        meta.has_hyperproperty = true;
    }
    let empty_arrs = HashMap::new();
    for b in &comp.budgets {
        validate_inline_budget_v3(b, &ctx.top_params, &empty_arrs, 1)?;
    }
    Ok(())
}

fn validate_crn_v3(
    crn: &CrnSpec,
    ctx: &V3Context<'_>,
    meta: &mut SpecV3Metadata,
) -> Result<(), SpecError> {
    let mut local_params = ctx.top_params.clone();
    let mut spec_levels = ctx.top_spec_levels.clone();
    for uv in &crn.vocab_uses {
        push_unique(&mut meta.vocab_imports, &uv.name.node);
    }
    for p in &crn.params {
        validate_type_expr_v3(&p.ty, &local_params, ctx, false)?;
        check_stratification_expr(&p.expr, &local_params, &spec_levels, ctx)?;
        if let Some(v) = eval_param_u64(p, &local_params) {
            local_params.insert(p.name.node.clone(), v);
        }
        if let TypeExpr::Spec { level: Some(lvl) } = p.ty.node.strip_grade() {
            spec_levels.insert(p.name.node.clone(), *lvl);
        }
    }
    if crn.rules.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: crn.span,
            message: format!("crn '{}' must declare at least one 'rule'", crn.name.node),
        });
    }
    let mut secret_states: HashSet<String> = HashSet::new();
    for st in &crn.states {
        validate_type_expr_v3(&st.ty, &local_params, ctx, false)?;
        if let Some(ref init) = st.init {
            check_stratification_expr(init, &local_params, &spec_levels, ctx)?;
        }
        if is_secret_type(&st.ty.node, ctx) {
            secret_states.insert(st.name.node.clone());
        }
        if let TypeExpr::Spec { level: Some(lvl) } = st.ty.node.strip_grade() {
            spec_levels.insert(st.name.node.clone(), *lvl);
        }
    }
    for inv in &crn.invariants {
        check_stratification_expr(inv, &local_params, &spec_levels, ctx)?;
    }
    for ens in &crn.ensures {
        check_stratification_expr(ens, &local_params, &spec_levels, ctx)?;
    }
    let empty_eff = HashMap::new();
    for h in &crn.handlers {
        validate_handler_v3(
            h,
            &local_params,
            &secret_states,
            &empty_eff,
            &spec_levels,
            ctx,
            meta,
        )?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Core #3 Linearity Checker (O(n) Structured Join + Handlers + Streams + Pure Specs)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
struct LinearUsage {
    whole_moves: usize,
    field_transfers: usize,
    span: Span,
}

impl LinearUsage {
    const fn new(span: Span) -> Self {
        Self {
            whole_moves: 0,
            field_transfers: 0,
            span,
        }
    }

    const fn total_uses(&self) -> usize {
        self.whole_moves + self.field_transfers
    }

    const fn is_consumed(&self) -> bool {
        self.total_uses() >= 1
    }
}

#[derive(Debug, Clone, Default)]
struct LinearEnv {
    vars: HashMap<String, LinearUsage>,
    /// Tracks non-linear local variables derived from fields of linear variables
    /// (e.g. `let x = h.id`) back to the owning linear variable(s).
    field_provenance: HashMap<String, HashSet<String>>,
}

fn is_linear_type(ty: &TypeExpr, ctx: &V3Context<'_>) -> bool {
    if ty.is_linear() {
        return true;
    }
    match ty.strip_grade() {
        TypeExpr::Named(name) => ctx.linear_structs.contains(name),
        _ => false,
    }
}

fn contains_linear_type(ty: &TypeExpr, ctx: &V3Context<'_>) -> bool {
    let mut visited = HashSet::new();
    contains_linear_type_rec(ty, ctx, &mut visited)
}

fn contains_linear_type_rec(
    ty: &TypeExpr,
    ctx: &V3Context<'_>,
    visited: &mut HashSet<String>,
) -> bool {
    if ty.contains_linear() {
        return true;
    }
    match ty {
        TypeExpr::Graded { linear, inner, .. } => {
            *linear || contains_linear_type_rec(&inner.node, ctx, visited)
        }
        TypeExpr::Array { elem, .. } | TypeExpr::Set { elem, .. } | TypeExpr::Chan { elem } => {
            contains_linear_type_rec(&elem.node, ctx, visited)
        }
        TypeExpr::Map { key, val, .. } => {
            contains_linear_type_rec(&key.node, ctx, visited)
                || contains_linear_type_rec(&val.node, ctx, visited)
        }
        TypeExpr::Option { inner } | TypeExpr::Dist { inner } => {
            contains_linear_type_rec(&inner.node, ctx, visited)
        }
        TypeExpr::Result { ok, err } => {
            contains_linear_type_rec(&ok.node, ctx, visited)
                || err
                    .as_ref()
                    .is_some_and(|e| contains_linear_type_rec(&e.node, ctx, visited))
        }
        TypeExpr::Named(name) => {
            if ctx.linear_structs.contains(name) {
                return true;
            }
            if !visited.insert(name.clone()) {
                return false;
            }
            let res = ctx.structs.get(name).is_some_and(|st| {
                st.is_linear
                    || st
                        .fields
                        .iter()
                        .any(|f| contains_linear_type_rec(&f.ty.node, ctx, visited))
            });
            visited.remove(name);
            res
        }
        _ => false,
    }
}

fn expr_produces_linear(
    expr: &Expr,
    linear_vars: &HashSet<String>,
    ctx: &V3Context<'_>,
) -> bool {
    match expr {
        Expr::Var(v) => linear_vars.contains(v),
        Expr::StructLit { name, .. } => ctx.linear_structs.contains(&name.node),
        Expr::Call { name, .. } => ctx
            .def_ret_types
            .get(&name.node)
            .is_some_and(|ty| is_linear_type(ty, ctx)),
        Expr::Ite {
            then_branch,
            else_branch,
            ..
        } => {
            expr_produces_linear(&then_branch.node, linear_vars, ctx)
                || expr_produces_linear(&else_branch.node, linear_vars, ctx)
        }
        Expr::Let { var, value, body } => {
            let mut inner_vars = linear_vars.clone();
            if expr_produces_linear(&value.node, linear_vars, ctx) {
                inner_vars.insert(var.node.clone());
            } else {
                inner_vars.remove(&var.node);
            }
            expr_produces_linear(&body.node, &inner_vars, ctx)
        }
        _ => false,
    }
}

fn verify_all_linear_consumed(vars: &HashMap<String, LinearUsage>) -> Result<(), SpecError> {
    let mut names: Vec<&String> = vars.keys().collect();
    names.sort();
    for name in names {
        let u = &vars[name];
        if u.total_uses() > 1 {
            return Err(SpecError::LinearDoubleUse {
                span: u.span,
                name: name.clone(),
                message: format!(
                    "linear variable '{name}' was consumed {} times (must be used exactly once)",
                    u.total_uses()
                ),
            });
        }
        if u.total_uses() == 0 {
            return Err(SpecError::LinearLeak {
                span: u.span,
                name: name.clone(),
                message: format!(
                    "linear variable '{name}' is never consumed on an accepting path (use count == 0 != 1)"
                ),
            });
        }
    }
    Ok(())
}

/// Verifies that any linear variables introduced locally inside a nested block are consumed
/// before leaving the block, and removes them from `env`.
fn close_block_linear_locals(
    env: &mut LinearEnv,
    outer_keys: &HashSet<String>,
) -> Result<(), SpecError> {
    let mut local_names: Vec<String> = env
        .vars
        .keys()
        .filter(|k| !outer_keys.contains(*k))
        .cloned()
        .collect();
    local_names.sort();
    for name in &local_names {
        let u = &env.vars[name];
        if u.total_uses() > 1 {
            return Err(SpecError::LinearDoubleUse {
                span: u.span,
                name: name.clone(),
                message: format!(
                    "block-local linear variable '{name}' was consumed {} times",
                    u.total_uses()
                ),
            });
        }
        if u.total_uses() == 0 {
            return Err(SpecError::LinearLeak {
                span: u.span,
                name: name.clone(),
                message: format!(
                    "block-local linear variable '{name}' leaves scope without being consumed"
                ),
            });
        }
        env.vars.remove(name);
    }
    Ok(())
}

/// Checks handler statements for linear ownership in strictly O(n) time using a single-environment
/// structured join: both branches of `if/else` that continue must end with identical consumption state.
/// Returns `Ok(true)` if every path through `stmts` has terminated (`reply ok` / `reply reject`).
fn check_linearity_stmts(
    stmts: &[HandlerStmt],
    env: &mut LinearEnv,
    ctx: &V3Context<'_>,
) -> Result<bool, SpecError> {
    for stmt in stmts {
        match stmt {
            HandlerStmt::Require(e) | HandlerStmt::Ensure(e) => {
                check_no_use_after_move(e, &env.vars)?;
                check_no_unconsumed_linear_lit(e, ctx)?;
            }
            HandlerStmt::Let { name, value, span } => {
                check_let_linearity(&name.node, value, *span, env, ctx)?;
            }
            HandlerStmt::Pick { lo, hi, pred, .. } => {
                check_no_use_after_move(lo, &env.vars)?;
                check_no_use_after_move(hi, &env.vars)?;
                check_no_use_after_move(pred, &env.vars)?;
            }
            HandlerStmt::Declassify {
                expr, when_cond, ..
            } => {
                check_no_use_after_move(expr, &env.vars)?;
                if let Some(w) = when_cond {
                    check_no_use_after_move(w, &env.vars)?;
                }
            }
            HandlerStmt::PersistBarrier { .. } | HandlerStmt::Label(_) => {}
            HandlerStmt::Next { target, value, .. } => {
                scan_lvalue_linearity(target, env, ctx)?;
                scan_expr_linearity(value, env, ctx)?;
            }
            HandlerStmt::Emit { args, .. } => {
                scan_emit_linearity(args, env, ctx)?;
            }
            HandlerStmt::If {
                cond,
                then_body,
                else_body,
                span,
            } => {
                check_no_use_after_move(cond, &env.vars)?;
                check_no_unconsumed_linear_lit(cond, ctx)?;

                let outer_keys: HashSet<String> = env.vars.keys().cloned().collect();

                let mut then_env = env.clone();
                let then_term = check_linearity_stmts(then_body, &mut then_env, ctx)?;
                if !then_term {
                    close_block_linear_locals(&mut then_env, &outer_keys)?;
                }

                let mut else_env = env.clone();
                let else_term = if let Some(eb) = else_body {
                    let t = check_linearity_stmts(eb, &mut else_env, ctx)?;
                    if !t {
                        close_block_linear_locals(&mut else_env, &outer_keys)?;
                    }
                    t
                } else {
                    false
                };

                match (then_term, else_term) {
                    (true, true) => return Ok(true),
                    (true, false) => {
                        *env = else_env;
                    }
                    (false, true) => {
                        *env = then_env;
                    }
                    (false, false) => {
                        // O(|vars|) structured join: both branches MUST agree on consumption of every outer linear var.
                        let mut sorted_keys: Vec<&String> = outer_keys.iter().collect();
                        sorted_keys.sort();
                        for k in sorted_keys {
                            let tu = &then_env.vars[k];
                            let eu = &else_env.vars[k];
                            if tu.whole_moves != eu.whole_moves
                                || tu.field_transfers != eu.field_transfers
                            {
                                return Err(SpecError::LinearLeak {
                                    span: *span,
                                    name: k.clone(),
                                    message: format!(
                                        "linear variable '{k}' has mismatched consumption across 'if'/'else' branches (then: {}, else: {})",
                                        tu.total_uses(),
                                        eu.total_uses()
                                    ),
                                });
                            }
                        }
                        *env = then_env;
                    }
                }
            }
            HandlerStmt::Reply { kind, .. } => match kind {
                ReplyKind::Reject => {
                    // Atomic rollback restores linear ownership; this path terminates cleanly.
                    return Ok(true);
                }
                ReplyKind::Ok(expr) => {
                    scan_expr_linearity(expr, env, ctx)?;
                    verify_all_linear_consumed(&env.vars)?;
                    return Ok(true);
                }
            },
        }
    }
    Ok(false)
}

fn check_let_linearity(
    name: &str,
    value: &Spanned<Expr>,
    span: Span,
    env: &mut LinearEnv,
    ctx: &V3Context<'_>,
) -> Result<(), SpecError> {
    // Forbid shadowing an unconsumed linear variable (`let b = h1; let b = h2;`).
    if let Some(existing) = env.vars.get(name)
        && !existing.is_consumed()
    {
        return Err(SpecError::LinearLeak {
            span,
            name: name.to_string(),
            message: format!(
                "shadowing unconsumed linear variable '{name}' leaks its linear ownership"
            ),
        });
    }

    let pre_linear_names: HashSet<String> = env.vars.keys().cloned().collect();
    let rhs_is_linear = expr_produces_linear(&value.node, &pre_linear_names, ctx);

    // Collect field provenance from read-only field accesses (e.g. `let x = h.id`).
    let mut prov = HashSet::new();
    if !rhs_is_linear {
        collect_linear_field_refs(&value.node, env, ctx, &mut prov, false);
    }

    scan_expr_linearity(value, env, ctx)?;

    if rhs_is_linear {
        env.field_provenance.remove(name);
        env.vars.insert(name.to_string(), LinearUsage::new(span));
    } else {
        env.vars.remove(name);
        if prov.is_empty() {
            env.field_provenance.remove(name);
        } else {
            env.field_provenance.insert(name.to_string(), prov);
        }
    }
    Ok(())
}

fn consume_linear_whole(
    var: &str,
    span: Span,
    vars: &mut HashMap<String, LinearUsage>,
) -> Result<(), SpecError> {
    if let Some(u) = vars.get_mut(var) {
        u.whole_moves += 1;
        if u.total_uses() > 1 {
            return Err(SpecError::LinearDoubleUse {
                span,
                name: var.to_string(),
                message: format!(
                    "linear variable '{var}' was already consumed and cannot be moved a second time"
                ),
            });
        }
    }
    Ok(())
}

fn consume_linear_field_transfer(
    var: &str,
    span: Span,
    vars: &mut HashMap<String, LinearUsage>,
) -> Result<(), SpecError> {
    if let Some(u) = vars.get_mut(var) {
        if u.whole_moves >= 1 {
            return Err(SpecError::LinearDoubleUse {
                span,
                name: var.to_string(),
                message: format!(
                    "linear variable '{var}' was already moved and cannot be destructured/reconstructed"
                ),
            });
        }
        u.field_transfers += 1;
        if u.total_uses() > 1 {
            return Err(SpecError::LinearDoubleUse {
                span,
                name: var.to_string(),
                message: format!(
                    "linear variable '{var}' fields cannot be copied into multiple linear handles or effects"
                ),
            });
        }
    }
    Ok(())
}

/// Rejects minting a `linear struct` literal in a read-only expression (`require`/`ensure`/`if cond`)
/// where it would be immediately discarded without being consumed.
fn check_no_unconsumed_linear_lit(expr: &Spanned<Expr>, ctx: &V3Context<'_>) -> Result<(), SpecError> {
    if let Expr::StructLit { name, .. } = &expr.node
        && ctx.linear_structs.contains(&name.node)
    {
        return Err(SpecError::LinearLeak {
            span: expr.span,
            name: name.node.clone(),
            message: format!(
                "linear struct '{}' constructed inside non-consuming expression is leaked",
                name.node
            ),
        });
    }
    visit_child_exprs(&expr.node, &mut |child| {
        check_no_unconsumed_linear_lit(child, ctx)
    })
}

fn check_var_not_moved(
    name: &str,
    span: Span,
    vars: &HashMap<String, LinearUsage>,
) -> Result<(), SpecError> {
    if let Some(u) = vars.get(name)
        && u.whole_moves >= 1
    {
        return Err(SpecError::LinearDoubleUse {
            span,
            name: name.to_string(),
            message: format!("linear variable '{name}' used after being moved"),
        });
    }
    Ok(())
}

/// Checks ALL AST forms for any reference to an already-moved linear variable.
fn check_no_use_after_move(
    expr: &Spanned<Expr>,
    vars: &HashMap<String, LinearUsage>,
) -> Result<(), SpecError> {
    match &expr.node {
        Expr::Var(v) => check_var_not_moved(v, expr.span, vars),
        Expr::FieldAccess { alias, .. }
        | Expr::OldField { alias, .. }
        | Expr::SumField { alias, .. } => check_var_not_moved(&alias.node, expr.span, vars),
        Expr::Len(a) | Expr::OldVar(a) | Expr::Sum(a) => {
            check_var_not_moved(&a.node, expr.span, vars)
        }
        Expr::Index { array, index } | Expr::OldIndex { array, index } => {
            check_var_not_moved(&array.node, array.span, vars)?;
            check_no_use_after_move(index, vars)
        }
        Expr::FieldIndex { alias, index, .. } | Expr::OldFieldIndex { alias, index, .. } => {
            check_var_not_moved(&alias.node, alias.span, vars)?;
            check_no_use_after_move(index, vars)
        }
        Expr::DoIntervene { run, var, value } => {
            if let Some(r) = run {
                check_var_not_moved(&r.node, r.span, vars)?;
            }
            check_var_not_moved(&var.node, var.span, vars)?;
            check_no_use_after_move(value, vars)
        }
        Expr::Let { var, value, body } => {
            check_no_use_after_move(value, vars)?;
            if vars.contains_key(&var.node) {
                let mut inner = vars.clone();
                inner.remove(&var.node);
                check_no_use_after_move(body, &inner)
            } else {
                check_no_use_after_move(body, vars)
            }
        }
        Expr::Forall { var, lo, hi, body }
        | Expr::Exists { var, lo, hi, body }
        | Expr::SumRange { var, lo, hi, body }
        | Expr::Count { var, lo, hi, body } => {
            check_no_use_after_move(lo, vars)?;
            check_no_use_after_move(hi, vars)?;
            if vars.contains_key(&var.node) {
                let mut inner = vars.clone();
                inner.remove(&var.node);
                check_no_use_after_move(body, &inner)
            } else {
                check_no_use_after_move(body, vars)
            }
        }
        Expr::ForallTyped { binders, body } | Expr::ExistsTyped { binders, body } => {
            let mut inner = vars.clone();
            for (v, _) in binders {
                inner.remove(&v.node);
            }
            check_no_use_after_move(body, &inner)
        }
        _ => visit_child_exprs(&expr.node, &mut |child| check_no_use_after_move(child, vars)),
    }
}

/// Collects linear variables whose fields are read in `expr` (directly via `h.field` / `h.field[i]`
/// or transitively via `env.field_provenance`). When `skip_linear_struct_lits` is true, stops at
/// nested `StructLit`s of linear structs because those already account for their own field transfers.
fn collect_linear_field_refs(
    expr: &Expr,
    env: &LinearEnv,
    ctx: &V3Context<'_>,
    out: &mut HashSet<String>,
    skip_linear_struct_lits: bool,
) {
    match expr {
        Expr::Var(v) => {
            if let Some(prov) = env.field_provenance.get(v) {
                for src in prov {
                    out.insert(src.clone());
                }
            }
        }
        Expr::FieldAccess { alias, .. } | Expr::OldField { alias, .. } => {
            if env.vars.contains_key(&alias.node) {
                out.insert(alias.node.clone());
            } else if let Some(prov) = env.field_provenance.get(&alias.node) {
                for src in prov {
                    out.insert(src.clone());
                }
            }
        }
        Expr::FieldIndex { alias, index, .. } | Expr::OldFieldIndex { alias, index, .. } => {
            if env.vars.contains_key(&alias.node) {
                out.insert(alias.node.clone());
            } else if let Some(prov) = env.field_provenance.get(&alias.node) {
                for src in prov {
                    out.insert(src.clone());
                }
            }
            collect_linear_field_refs(&index.node, env, ctx, out, skip_linear_struct_lits);
        }
        Expr::StructLit { name, fields } => {
            if skip_linear_struct_lits && ctx.linear_structs.contains(&name.node) {
                return;
            }
            for (_, val) in fields {
                collect_linear_field_refs(&val.node, env, ctx, out, skip_linear_struct_lits);
            }
        }
        _ => {
            let _ = visit_child_exprs(expr, &mut |child| {
                collect_linear_field_refs(&child.node, env, ctx, out, skip_linear_struct_lits);
                Ok(())
            });
        }
    }
}

fn scan_lvalue_linearity(
    lv: &LValue,
    env: &mut LinearEnv,
    ctx: &V3Context<'_>,
) -> Result<(), SpecError> {
    check_var_not_moved(&lv.base_ident().node, lv.base_ident().span, &env.vars)?;
    match lv {
        LValue::Var(_) => Ok(()),
        LValue::Index { index, .. } => scan_expr_linearity(index, env, ctx),
        LValue::Chain { segments, .. } => {
            for seg in segments {
                if let LValueSegment::Index(idx) = seg {
                    scan_expr_linearity(idx, env, ctx)?;
                }
            }
            Ok(())
        }
    }
}

fn scan_emit_linearity(
    args: &[Spanned<Expr>],
    env: &mut LinearEnv,
    ctx: &V3Context<'_>,
) -> Result<(), SpecError> {
    // 1. Collect linear field-transfers occurring directly in this `emit` (outside nested linear StructLits).
    let mut emit_field_sources: HashSet<String> = HashSet::new();
    for arg in args {
        collect_linear_field_refs(&arg.node, env, ctx, &mut emit_field_sources, true);
    }

    // 2. Scan each argument for whole moves and nested linear StructLit reconstructions.
    for arg in args {
        scan_expr_linearity(arg, env, ctx)?;
    }

    // 3. Apply ONE field-transfer consumption per linear var whose fields were handed off in this `emit`.
    let span = args
        .first()
        .map_or(Span::new(1, 1, 0, 0), |a| a.span);
    let mut sorted_sources: Vec<String> = emit_field_sources.into_iter().collect();
    sorted_sources.sort();
    for src in sorted_sources {
        consume_linear_field_transfer(&src, span, &mut env.vars)?;
    }
    Ok(())
}

fn scan_expr_linearity(
    expr: &Spanned<Expr>,
    env: &mut LinearEnv,
    ctx: &V3Context<'_>,
) -> Result<(), SpecError> {
    match &expr.node {
        Expr::Var(v) => {
            if env.vars.contains_key(v) {
                consume_linear_whole(v, expr.span, &mut env.vars)?;
            }
            Ok(())
        }
        // Bare read-only FieldAccess / FieldIndex does NOT mark a linear variable consumed!
        Expr::FieldAccess { alias, .. }
        | Expr::OldField { alias, .. }
        | Expr::SumField { alias, .. } => {
            check_var_not_moved(&alias.node, expr.span, &env.vars)
        }
        Expr::Len(a) | Expr::OldVar(a) | Expr::Sum(a) => {
            check_var_not_moved(&a.node, expr.span, &env.vars)
        }
        Expr::Index { array, index } | Expr::OldIndex { array, index } => {
            check_var_not_moved(&array.node, array.span, &env.vars)?;
            scan_expr_linearity(index, env, ctx)
        }
        Expr::FieldIndex { alias, index, .. } | Expr::OldFieldIndex { alias, index, .. } => {
            check_var_not_moved(&alias.node, alias.span, &env.vars)?;
            scan_expr_linearity(index, env, ctx)
        }
        Expr::StructLit { name, fields } => {
            let is_lin_struct = ctx.linear_structs.contains(&name.node);
            let mut field_sources = HashSet::new();
            if is_lin_struct {
                for (_, val) in fields {
                    collect_linear_field_refs(&val.node, env, ctx, &mut field_sources, true);
                }
            }
            for (_, val) in fields {
                scan_expr_linearity(val, env, ctx)?;
            }
            if is_lin_struct {
                let mut sorted: Vec<String> = field_sources.into_iter().collect();
                sorted.sort();
                for src in sorted {
                    consume_linear_field_transfer(&src, expr.span, &mut env.vars)?;
                }
            }
            Ok(())
        }
        Expr::Call { args, .. } | Expr::EnumVariant { args, .. } => {
            for a in args {
                scan_expr_linearity(a, env, ctx)?;
            }
            Ok(())
        }
        Expr::PostfixField { base, .. } => {
            check_not_discarded_fresh_linear(base, expr.span, ctx)?;
            scan_expr_linearity(base, env, ctx)
        }
        Expr::PostfixIndex { base, index } => {
            check_not_discarded_fresh_linear(base, expr.span, ctx)?;
            scan_expr_linearity(base, env, ctx)?;
            scan_expr_linearity(index, env, ctx)
        }
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => {
            check_no_use_after_move(cond, &env.vars)?;
            check_no_unconsumed_linear_lit(cond, ctx)?;
            let outer_keys: HashSet<String> = env.vars.keys().cloned().collect();
            let mut then_env = env.clone();
            scan_expr_linearity(then_branch, &mut then_env, ctx)?;
            close_block_linear_locals(&mut then_env, &outer_keys)?;
            let mut else_env = env.clone();
            scan_expr_linearity(else_branch, &mut else_env, ctx)?;
            close_block_linear_locals(&mut else_env, &outer_keys)?;

            let mut sorted_keys: Vec<&String> = outer_keys.iter().collect();
            sorted_keys.sort();
            for k in sorted_keys {
                let tu = &then_env.vars[k];
                let eu = &else_env.vars[k];
                if tu.whole_moves != eu.whole_moves || tu.field_transfers != eu.field_transfers {
                    return Err(SpecError::LinearLeak {
                        span: expr.span,
                        name: k.clone(),
                        message: format!(
                            "linear variable '{k}' has mismatched consumption across 'if ... then ... else ...' branches"
                        ),
                    });
                }
            }
            *env = then_env;
            Ok(())
        }
        Expr::Let { var, value, body } => {
            let outer_keys: HashSet<String> = env.vars.keys().cloned().collect();
            let mut inner_env = env.clone();
            check_let_linearity(&var.node, value, var.span, &mut inner_env, ctx)?;
            scan_expr_linearity(body, &mut inner_env, ctx)?;
            close_block_linear_locals(&mut inner_env, &outer_keys)?;
            // Propagate consumption of outer variables back to `env`.
            for k in outer_keys {
                if let Some(u) = inner_env.vars.get(&k) {
                    env.vars.insert(k, u.clone());
                }
            }
            Ok(())
        }
        _ => visit_child_exprs(&expr.node, &mut |child| scan_expr_linearity(child, env, ctx)),
    }
}

fn check_not_discarded_fresh_linear(
    base: &Spanned<Expr>,
    span: Span,
    ctx: &V3Context<'_>,
) -> Result<(), SpecError> {
    match &base.node {
        Expr::StructLit { name, .. } if ctx.linear_structs.contains(&name.node) => {
            Err(SpecError::LinearLeak {
                span,
                name: name.node.clone(),
                message: format!(
                    "freshly constructed linear struct '{}' cannot be discarded via postfix projection",
                    name.node
                ),
            })
        }
        Expr::Call { name, .. }
            if ctx
                .def_ret_types
                .get(&name.node)
                .is_some_and(|ty| is_linear_type(ty, ctx)) =>
        {
            Err(SpecError::LinearLeak {
                span,
                name: name.node.clone(),
                message: format!(
                    "linear return value of '{}' cannot be discarded via postfix projection",
                    name.node
                ),
            })
        }
        _ => Ok(()),
    }
}

fn canonical_stripped_type_key(ty: &TypeExpr) -> String {
    canonical_type_string(ty.strip_grade())
}

/// Strengthened Core #3 linearity for declarative `PureSpec` (and declarative `StreamSpec`):
/// 1. Rejects leaking a `linear` input (insufficient matching linear outputs OR completely unreferenced).
/// 2. Rejects cloning any `linear` input into >= 2 distinct outputs via ANY wrapped expression,
///    field copy (`out1.val == q.val && out2.val == q.val`), struct constructor, `let` alias, or
///    transitive output equality (`out1 == q && out2 == out1`).
fn check_pure_linearity(
    requires: &[Spanned<Expr>],
    ensures: &[Spanned<Expr>],
    linear_inputs: &HashMap<String, (Span, String)>,
    linear_outputs: &HashMap<String, String>,
) -> Result<(), SpecError> {
    if linear_inputs.is_empty() {
        return Ok(());
    }

    // 1. Per-type conservation check: linear inputs of each type cannot outnumber linear outputs of that type.
    let mut in_by_ty: HashMap<&str, Vec<(&str, Span)>> = HashMap::new();
    for (name, (span, ty_key)) in linear_inputs {
        in_by_ty
            .entry(ty_key.as_str())
            .or_default()
            .push((name.as_str(), *span));
    }
    let mut out_count_by_ty: HashMap<&str, usize> = HashMap::new();
    for ty_key in linear_outputs.values() {
        *out_count_by_ty.entry(ty_key.as_str()).or_insert(0) += 1;
    }
    let mut sorted_types: Vec<&str> = in_by_ty.keys().copied().collect();
    sorted_types.sort_unstable();
    for ty_key in sorted_types {
        let mut ins = in_by_ty[ty_key].clone();
        ins.sort_by_key(|(n, _)| *n);
        let out_n = out_count_by_ty.get(ty_key).copied().unwrap_or(0);
        if ins.len() > out_n {
            let (leak_name, leak_span) = ins[out_n];
            return Err(SpecError::LinearLeak {
                span: leak_span,
                name: leak_name.to_string(),
                message: format!(
                    "linear input '{leak_name}' has no matching linear output (inputs={} > outputs={out_n})",
                    ins.len()
                ),
            });
        }
    }

    // 2. Every linear input must be referenced in at least one `require` or `ensure`.
    let mut referenced: HashSet<String> = HashSet::new();
    for req in requires {
        collect_expr_var_refs(&req.node, &mut referenced);
    }
    for ens in ensures {
        collect_expr_var_refs(&ens.node, &mut referenced);
    }
    let mut sorted_ins: Vec<(&String, &(Span, String))> = linear_inputs.iter().collect();
    sorted_ins.sort_by_key(|(k, _)| *k);
    for (lin_in, (span, _)) in sorted_ins {
        if !referenced.contains(lin_in) {
            return Err(SpecError::LinearLeak {
                span: *span,
                name: lin_in.clone(),
                message: format!(
                    "linear input '{lin_in}' is completely unused in specification clauses"
                ),
            });
        }
    }

    // 3. Cloning detection across ALL nested/wrapped ensure expressions, field copies, and aliases.
    let lin_in_set: HashSet<String> = linear_inputs.keys().cloned().collect();
    let lin_out_set: HashSet<String> = linear_outputs.keys().cloned().collect();
    let mut bound_outputs: HashMap<String, Vec<(String, Span)>> = HashMap::new();
    let mut out_equiv_edges: Vec<(String, String, Span)> = Vec::new();
    let empty_aliases: HashMap<String, HashSet<String>> = HashMap::new();

    for ens in ensures {
        collect_linear_output_bindings_rec(
            ens,
            &lin_in_set,
            &lin_out_set,
            &empty_aliases,
            &mut bound_outputs,
            &mut out_equiv_edges,
        );
    }

    // Propagate transitive output-to-output equalities (`out1 == q && out2 == out1`).
    let mut changed = true;
    while changed {
        changed = false;
        for (o1, o2, span) in &out_equiv_edges {
            let lin_keys: Vec<String> = bound_outputs.keys().cloned().collect();
            for lin_in in lin_keys {
                let has_o1 = bound_outputs[&lin_in].iter().any(|(o, _)| o == o1);
                let has_o2 = bound_outputs[&lin_in].iter().any(|(o, _)| o == o2);
                if has_o1 && !has_o2 {
                    bound_outputs
                        .get_mut(&lin_in)
                        .unwrap()
                        .push((o2.clone(), *span));
                    changed = true;
                } else if has_o2 && !has_o1 {
                    bound_outputs
                        .get_mut(&lin_in)
                        .unwrap()
                        .push((o1.clone(), *span));
                    changed = true;
                }
            }
        }
    }

    let mut bound_keys: Vec<String> = bound_outputs.keys().cloned().collect();
    bound_keys.sort();
    for lin_in in bound_keys {
        let targets = &bound_outputs[&lin_in];
        let mut distinct: HashSet<&str> = HashSet::new();
        for (out_name, span) in targets {
            distinct.insert(out_name.as_str());
            if distinct.len() > 1 {
                return Err(SpecError::LinearDoubleUse {
                    span: *span,
                    name: lin_in.clone(),
                    message: format!(
                        "linear input '{lin_in}' is duplicated into multiple outputs ({})",
                        targets
                            .iter()
                            .map(|(n, _)| n.as_str())
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                });
            }
        }
    }

    Ok(())
}

fn expr_root_ident(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Var(v) => Some(v.as_str()),
        Expr::FieldAccess { alias, .. } | Expr::FieldIndex { alias, .. } => {
            Some(alias.node.as_str())
        }
        Expr::Index { array, .. } => Some(array.node.as_str()),
        Expr::PostfixField { base, .. } | Expr::PostfixIndex { base, .. } => {
            expr_root_ident(&base.node)
        }
        _ => None,
    }
}

fn collect_referenced_linear_inputs(
    expr: &Expr,
    lin_in_set: &HashSet<String>,
    aliases: &HashMap<String, HashSet<String>>,
    out: &mut HashSet<String>,
) {
    let mut vars = HashSet::new();
    collect_expr_var_refs(expr, &mut vars);
    for v in vars {
        if lin_in_set.contains(&v) {
            out.insert(v);
        } else if let Some(mapped) = aliases.get(&v) {
            for m in mapped {
                out.insert(m.clone());
            }
        }
    }
}

fn collect_linear_output_bindings_rec(
    expr: &Spanned<Expr>,
    lin_in_set: &HashSet<String>,
    lin_out_set: &HashSet<String>,
    aliases: &HashMap<String, HashSet<String>>,
    out: &mut HashMap<String, Vec<(String, Span)>>,
    out_equiv_edges: &mut Vec<(String, String, Span)>,
) {
    match &expr.node {
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            let l_root = expr_root_ident(&lhs.node);
            let r_root = expr_root_ident(&rhs.node);
            if let (Some(lo), Some(ro)) = (l_root, r_root)
                && lin_out_set.contains(lo)
                && lin_out_set.contains(ro)
                && lo != ro
            {
                out_equiv_edges.push((lo.to_string(), ro.to_string(), expr.span));
            }
            if let Some(lo) = l_root
                && lin_out_set.contains(lo)
            {
                let mut rhs_lins = HashSet::new();
                collect_referenced_linear_inputs(&rhs.node, lin_in_set, aliases, &mut rhs_lins);
                for li in rhs_lins {
                    out.entry(li).or_default().push((lo.to_string(), expr.span));
                }
            }
            if let Some(ro) = r_root
                && lin_out_set.contains(ro)
            {
                let mut lhs_lins = HashSet::new();
                collect_referenced_linear_inputs(&lhs.node, lin_in_set, aliases, &mut lhs_lins);
                for li in lhs_lins {
                    out.entry(li).or_default().push((ro.to_string(), expr.span));
                }
            }
            collect_linear_output_bindings_rec(
                lhs,
                lin_in_set,
                lin_out_set,
                aliases,
                out,
                out_equiv_edges,
            );
            collect_linear_output_bindings_rec(
                rhs,
                lin_in_set,
                lin_out_set,
                aliases,
                out,
                out_equiv_edges,
            );
        }
        Expr::Let { var, value, body } => {
            collect_linear_output_bindings_rec(
                value,
                lin_in_set,
                lin_out_set,
                aliases,
                out,
                out_equiv_edges,
            );
            let mut inner_aliases = aliases.clone();
            let mut val_lins = HashSet::new();
            collect_referenced_linear_inputs(&value.node, lin_in_set, aliases, &mut val_lins);
            if val_lins.is_empty() {
                inner_aliases.remove(&var.node);
            } else {
                inner_aliases.insert(var.node.clone(), val_lins);
            }
            collect_linear_output_bindings_rec(
                body,
                lin_in_set,
                lin_out_set,
                &inner_aliases,
                out,
                out_equiv_edges,
            );
        }
        _ => {
            let _ = visit_child_exprs(&expr.node, &mut |child| {
                collect_linear_output_bindings_rec(
                    child,
                    lin_in_set,
                    lin_out_set,
                    aliases,
                    out,
                    out_equiv_edges,
                );
                Ok(())
            });
        }
    }
}

// ---------------------------------------------------------------------------
// Core #3 Secrecy Taint & Side-Channel Checker
// ---------------------------------------------------------------------------

fn is_secret_type(ty: &TypeExpr, ctx: &V3Context<'_>) -> bool {
    let mut visited = HashSet::new();
    is_secret_type_rec(ty, ctx, &mut visited)
}

fn is_secret_type_rec(
    ty: &TypeExpr,
    ctx: &V3Context<'_>,
    visited: &mut HashSet<String>,
) -> bool {
    if ty.is_secret() {
        return true;
    }
    match ty {
        TypeExpr::Graded { inner, .. } => is_secret_type_rec(&inner.node, ctx, visited),
        TypeExpr::Array { elem, .. } | TypeExpr::Set { elem, .. } | TypeExpr::Chan { elem } => {
            is_secret_type_rec(&elem.node, ctx, visited)
        }
        TypeExpr::Map { key, val, .. } => {
            is_secret_type_rec(&key.node, ctx, visited)
                || is_secret_type_rec(&val.node, ctx, visited)
        }
        TypeExpr::Option { inner } | TypeExpr::Dist { inner } => {
            is_secret_type_rec(&inner.node, ctx, visited)
        }
        TypeExpr::Result { ok, err } => {
            is_secret_type_rec(&ok.node, ctx, visited)
                || err
                    .as_ref()
                    .is_some_and(|e| is_secret_type_rec(&e.node, ctx, visited))
        }
        TypeExpr::Named(name) => {
            if !visited.insert(name.clone()) {
                return false;
            }
            let res = ctx.structs.get(name).is_some_and(|st| {
                st.fields
                    .iter()
                    .any(|f| is_secret_type_rec(&f.ty.node, ctx, visited))
            });
            visited.remove(name);
            res
        }
        _ => false,
    }
}

/// Returns `Ok(true)` if every path through `stmts` terminated via `reply`.
fn check_secrecy_stmts(
    stmts: &[HandlerStmt],
    secret_states: &HashSet<String>,
    effect_param_secrecy: &HashMap<String, Vec<bool>>,
    ok_is_secret: bool,
    secret_vars: &mut HashSet<String>,
    declassified: &mut HashMap<String, HashSet<String>>,
    ctx: &V3Context<'_>,
) -> Result<bool, SpecError> {
    for stmt in stmts {
        match stmt {
            HandlerStmt::Require(e) => {
                check_expr_no_secret_side_channel(e, secret_vars, declassified, ctx)?;
                if is_expr_secret(&e.node, secret_vars, declassified, ctx) {
                    return Err(SpecError::SecretLeakViolation {
                        span: e.span,
                        message: "branching/guarding 'require' on undeclassified secret value"
                            .to_string(),
                    });
                }
            }
            HandlerStmt::Ensure(e) => {
                check_expr_no_secret_side_channel(e, secret_vars, declassified, ctx)?;
            }
            HandlerStmt::PersistBarrier { .. } | HandlerStmt::Label(_) => {}
            HandlerStmt::Let { name, value, .. } => {
                check_expr_no_secret_side_channel(value, secret_vars, declassified, ctx)?;
                let val_is_sec = is_expr_secret(&value.node, secret_vars, declassified, ctx);
                // Invalidate any prior declassifications mentioning the shadowed variable.
                declassified.retain(|_, vars| !vars.contains(&name.node));
                if val_is_sec {
                    secret_vars.insert(name.node.clone());
                } else {
                    secret_vars.remove(&name.node);
                }
            }
            HandlerStmt::Pick { lo, hi, pred, .. } => {
                check_expr_no_secret_side_channel(lo, secret_vars, declassified, ctx)?;
                check_expr_no_secret_side_channel(hi, secret_vars, declassified, ctx)?;
                check_expr_no_secret_side_channel(pred, secret_vars, declassified, ctx)?;
                if is_expr_secret(&lo.node, secret_vars, declassified, ctx)
                    || is_expr_secret(&hi.node, secret_vars, declassified, ctx)
                    || is_expr_secret(&pred.node, secret_vars, declassified, ctx)
                {
                    return Err(SpecError::SecretLeakViolation {
                        span: pred.span,
                        message: "'pick' condition depends on undeclassified secret value"
                            .to_string(),
                    });
                }
            }
            HandlerStmt::Declassify {
                expr, when_cond, ..
            } => {
                if let Some(w) = when_cond {
                    check_expr_no_secret_side_channel(w, secret_vars, declassified, ctx)?;
                    if is_expr_secret(&w.node, secret_vars, declassified, ctx) {
                        return Err(SpecError::SecretLeakViolation {
                            span: w.span,
                            message: "'declassify ... when <cond>' condition depends on undeclassified secret value".to_string(),
                        });
                    }
                }
                check_expr_no_secret_side_channel(expr, secret_vars, declassified, ctx)?;
                let key = canonical_expr_string(&expr.node);
                let mut refs = HashSet::new();
                collect_expr_var_refs(&expr.node, &mut refs);
                declassified.insert(key, refs);
                if let Expr::Var(v) = &expr.node {
                    secret_vars.remove(v);
                }
            }
            HandlerStmt::Next {
                target,
                value,
                span,
            } => {
                check_lvalue_no_secret_index(target, secret_vars, declassified, ctx)?;
                check_expr_no_secret_side_channel(value, secret_vars, declassified, ctx)?;
                let target_name = &target.base_ident().node;
                let val_is_sec = is_expr_secret(&value.node, secret_vars, declassified, ctx);
                if !secret_states.contains(target_name) && val_is_sec {
                    return Err(SpecError::SecretLeakViolation {
                        span: *span,
                        message: format!(
                            "assignment to public state '{target_name}' depends on undeclassified secret value"
                        ),
                    });
                }
                // Invalidate any declassified expression referencing the mutated target,
                // and re-taint target if it is a secret state!
                declassified.retain(|_, vars| !vars.contains(target_name));
                if secret_states.contains(target_name) {
                    secret_vars.insert(target_name.clone());
                }
            }
            HandlerStmt::Emit { port, args, .. } => {
                let param_secs = effect_param_secrecy.get(&port.node);
                for (i, arg) in args.iter().enumerate() {
                    check_expr_no_secret_side_channel(arg, secret_vars, declassified, ctx)?;
                    let arg_allows_secret =
                        param_secs.and_then(|v| v.get(i).copied()).unwrap_or(false);
                    if !arg_allows_secret
                        && is_expr_secret(&arg.node, secret_vars, declassified, ctx)
                    {
                        return Err(SpecError::SecretLeakViolation {
                            span: arg.span,
                            message: format!(
                                "public effect '{}' argument #{i} leaks undeclassified secret value",
                                port.node
                            ),
                        });
                    }
                }
            }
            HandlerStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                check_expr_no_secret_side_channel(cond, secret_vars, declassified, ctx)?;
                if is_expr_secret(&cond.node, secret_vars, declassified, ctx) {
                    return Err(SpecError::SecretLeakViolation {
                        span: cond.span,
                        message: "'if' branch condition depends on undeclassified secret value"
                            .to_string(),
                    });
                }
                let mut then_sec = secret_vars.clone();
                let mut then_dec = declassified.clone();
                let then_term = check_secrecy_stmts(
                    then_body,
                    secret_states,
                    effect_param_secrecy,
                    ok_is_secret,
                    &mut then_sec,
                    &mut then_dec,
                    ctx,
                )?;
                let mut else_sec = secret_vars.clone();
                let mut else_dec = declassified.clone();
                let else_term = if let Some(eb) = else_body {
                    check_secrecy_stmts(
                        eb,
                        secret_states,
                        effect_param_secrecy,
                        ok_is_secret,
                        &mut else_sec,
                        &mut else_dec,
                        ctx,
                    )?
                } else {
                    false
                };

                match (then_term, else_term) {
                    (true, true) => return Ok(true),
                    (true, false) => {
                        *secret_vars = else_sec;
                        *declassified = else_dec;
                    }
                    (false, true) => {
                        *secret_vars = then_sec;
                        *declassified = then_dec;
                    }
                    (false, false) => {
                        // Sound join: union secret sets, intersect declassified sets!
                        *secret_vars = then_sec.union(&else_sec).cloned().collect();
                        declassified.clear();
                        for (k, v) in then_dec {
                            if else_dec.contains_key(&k) {
                                declassified.insert(k, v);
                            }
                        }
                    }
                }
            }
            HandlerStmt::Reply { kind, span } => {
                if let ReplyKind::Ok(expr) = kind {
                    check_expr_no_secret_side_channel(expr, secret_vars, declassified, ctx)?;
                    if !ok_is_secret
                        && is_expr_secret(&expr.node, secret_vars, declassified, ctx)
                    {
                        return Err(SpecError::SecretLeakViolation {
                            span: *span,
                            message: "public 'reply ok(...)' leaks undeclassified secret value"
                                .to_string(),
                        });
                    }
                }
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn check_lvalue_no_secret_index(
    lv: &LValue,
    secret_vars: &HashSet<String>,
    declassified: &HashMap<String, HashSet<String>>,
    ctx: &V3Context<'_>,
) -> Result<(), SpecError> {
    match lv {
        LValue::Var(_) => Ok(()),
        LValue::Index { index, .. } => {
            check_expr_no_secret_side_channel(index, secret_vars, declassified, ctx)?;
            if is_expr_secret(&index.node, secret_vars, declassified, ctx) {
                return Err(SpecError::SecretLeakViolation {
                    span: index.span,
                    message: "assignment array/map index depends on undeclassified secret value"
                        .to_string(),
                });
            }
            Ok(())
        }
        LValue::Chain { segments, .. } => {
            for seg in segments {
                if let LValueSegment::Index(idx) = seg {
                    check_expr_no_secret_side_channel(idx, secret_vars, declassified, ctx)?;
                    if is_expr_secret(&idx.node, secret_vars, declassified, ctx) {
                        return Err(SpecError::SecretLeakViolation {
                            span: idx.span,
                            message:
                                "assignment array/map index depends on undeclassified secret value"
                                    .to_string(),
                        });
                    }
                }
            }
            Ok(())
        }
    }
}

/// Rejects undeclassified secret values used as array/map indices or `if ... then ... else ...`
/// conditions anywhere inside `expr` (even when the resulting value is assigned to a secret or dropped).
fn check_expr_no_secret_side_channel(
    expr: &Spanned<Expr>,
    secret_vars: &HashSet<String>,
    declassified: &HashMap<String, HashSet<String>>,
    ctx: &V3Context<'_>,
) -> Result<(), SpecError> {
    match &expr.node {
        Expr::Index { index, .. }
        | Expr::FieldIndex { index, .. }
        | Expr::OldIndex { index, .. }
        | Expr::OldFieldIndex { index, .. } => {
            check_expr_no_secret_side_channel(index, secret_vars, declassified, ctx)?;
            if is_expr_secret(&index.node, secret_vars, declassified, ctx) {
                return Err(SpecError::SecretLeakViolation {
                    span: index.span,
                    message: "array/map index depends on undeclassified secret value (cache-timing side channel)".to_string(),
                });
            }
            Ok(())
        }
        Expr::PostfixIndex { base, index } => {
            check_expr_no_secret_side_channel(base, secret_vars, declassified, ctx)?;
            check_expr_no_secret_side_channel(index, secret_vars, declassified, ctx)?;
            if is_expr_secret(&index.node, secret_vars, declassified, ctx) {
                return Err(SpecError::SecretLeakViolation {
                    span: index.span,
                    message: "array/map index depends on undeclassified secret value (cache-timing side channel)".to_string(),
                });
            }
            Ok(())
        }
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => {
            check_expr_no_secret_side_channel(cond, secret_vars, declassified, ctx)?;
            if is_expr_secret(&cond.node, secret_vars, declassified, ctx) {
                return Err(SpecError::SecretLeakViolation {
                    span: cond.span,
                    message: "'if ... then ... else ...' condition depends on undeclassified secret value (branch side channel)".to_string(),
                });
            }
            check_expr_no_secret_side_channel(then_branch, secret_vars, declassified, ctx)?;
            check_expr_no_secret_side_channel(else_branch, secret_vars, declassified, ctx)
        }
        Expr::Let { var, value, body } => {
            check_expr_no_secret_side_channel(value, secret_vars, declassified, ctx)?;
            let mut inner_sec = secret_vars.clone();
            let mut inner_dec = declassified.clone();
            let val_sec = is_expr_secret(&value.node, secret_vars, declassified, ctx);
            inner_dec.retain(|_, vars| !vars.contains(&var.node));
            if val_sec {
                inner_sec.insert(var.node.clone());
            } else {
                inner_sec.remove(&var.node);
            }
            check_expr_no_secret_side_channel(body, &inner_sec, &inner_dec, ctx)
        }
        Expr::Forall { var, lo, hi, body }
        | Expr::Exists { var, lo, hi, body }
        | Expr::SumRange { var, lo, hi, body }
        | Expr::Count { var, lo, hi, body } => {
            check_expr_no_secret_side_channel(lo, secret_vars, declassified, ctx)?;
            check_expr_no_secret_side_channel(hi, secret_vars, declassified, ctx)?;
            let mut inner_sec = secret_vars.clone();
            inner_sec.remove(&var.node);
            check_expr_no_secret_side_channel(body, &inner_sec, declassified, ctx)
        }
        Expr::ForallTyped { binders, body } | Expr::ExistsTyped { binders, body } => {
            let mut inner_sec = secret_vars.clone();
            for (v, t) in binders {
                if is_secret_type(&t.node, ctx) {
                    inner_sec.insert(v.node.clone());
                } else {
                    inner_sec.remove(&v.node);
                }
            }
            check_expr_no_secret_side_channel(body, &inner_sec, declassified, ctx)
        }
        _ => visit_child_exprs(&expr.node, &mut |child| {
            check_expr_no_secret_side_channel(child, secret_vars, declassified, ctx)
        }),
    }
}

fn is_expr_secret(
    expr: &Expr,
    secret_vars: &HashSet<String>,
    declassified: &HashMap<String, HashSet<String>>,
    ctx: &V3Context<'_>,
) -> bool {
    if declassified.contains_key(&canonical_expr_string(expr)) {
        return false;
    }
    match expr {
        Expr::Var(v) => secret_vars.contains(v),
        Expr::FieldAccess { alias, .. }
        | Expr::OldField { alias, .. }
        | Expr::SumField { alias, .. } => secret_vars.contains(&alias.node),
        Expr::Index { array, index } | Expr::OldIndex { array, index } => {
            secret_vars.contains(&array.node)
                || is_expr_secret(&index.node, secret_vars, declassified, ctx)
        }
        Expr::FieldIndex { alias, index, .. } | Expr::OldFieldIndex { alias, index, .. } => {
            secret_vars.contains(&alias.node)
                || is_expr_secret(&index.node, secret_vars, declassified, ctx)
        }
        Expr::Len(a) | Expr::OldVar(a) | Expr::Sum(a) => secret_vars.contains(&a.node),
        Expr::Call { name, args } => {
            if ctx
                .def_ret_types
                .get(&name.node)
                .is_some_and(|ty| is_secret_type(ty, ctx))
            {
                return true;
            }
            args.iter()
                .any(|a| is_expr_secret(&a.node, secret_vars, declassified, ctx))
        }
        Expr::Let { var, value, body } => {
            let val_sec = is_expr_secret(&value.node, secret_vars, declassified, ctx);
            let mut inner_sec = secret_vars.clone();
            let mut inner_dec = declassified.clone();
            inner_dec.retain(|_, vars| !vars.contains(&var.node));
            if val_sec {
                inner_sec.insert(var.node.clone());
            } else {
                inner_sec.remove(&var.node);
            }
            is_expr_secret(&body.node, &inner_sec, &inner_dec, ctx)
        }
        Expr::Forall { var, lo, hi, body }
        | Expr::Exists { var, lo, hi, body }
        | Expr::SumRange { var, lo, hi, body }
        | Expr::Count { var, lo, hi, body } => {
            if is_expr_secret(&lo.node, secret_vars, declassified, ctx)
                || is_expr_secret(&hi.node, secret_vars, declassified, ctx)
            {
                return true;
            }
            let mut inner_sec = secret_vars.clone();
            inner_sec.remove(&var.node);
            is_expr_secret(&body.node, &inner_sec, declassified, ctx)
        }
        Expr::ForallTyped { binders, body } | Expr::ExistsTyped { binders, body } => {
            let mut inner_sec = secret_vars.clone();
            for (v, _) in binders {
                inner_sec.remove(&v.node);
            }
            is_expr_secret(&body.node, &inner_sec, declassified, ctx)
        }
        _ => {
            let mut found = false;
            let _ = visit_child_exprs(expr, &mut |child| {
                if is_expr_secret(&child.node, secret_vars, declassified, ctx) {
                    found = true;
                }
                Ok(())
            });
            found
        }
    }
}

fn collect_dist_marginalized_vars(body: &HyperBody, out: &mut HashSet<String>) {
    if let HyperBody::ForallRuns { body, .. } = body {
        collect_dist_over_expr(&body.node, out);
    }
}

fn collect_dist_over_expr(expr: &Expr, out: &mut HashSet<String>) {
    if let Expr::DistOver { over, .. } = expr {
        for o in over {
            match &o.node {
                Expr::Var(v) => {
                    out.insert(v.clone());
                }
                Expr::FieldAccess { field, .. } => {
                    out.insert(field.node.clone());
                }
                Expr::PostfixField { field, .. } => {
                    out.insert(field.node.clone());
                }
                _ => {}
            }
        }
    }
    let _ = visit_child_exprs(expr, &mut |child| {
        collect_dist_over_expr(&child.node, out);
        Ok(())
    });
}

fn is_expr_secret_pure(
    expr: &Expr,
    secret_vars: &HashSet<String>,
    blinding_vars: &HashSet<String>,
    ctx: &V3Context<'_>,
) -> bool {
    match expr {
        Expr::Call { name, args } => {
            // Cryptographically hiding commitment (e.g. `pedersen_commit(witness, blind_r)`)
            // requires at least 2 args and a distinct blinding secret/entropy input from `blinding_vars`.
            if matches!(
                name.node.as_str(),
                "pedersen_commit" | "blinded_commit" | "hiding_commit"
            ) && args.len() >= 2
            {
                let mut non_blinding_arg_exists = false;
                let mut distinct_blinding_arg_exists = false;
                for arg in args {
                    let mut refs = HashSet::new();
                    collect_expr_var_refs(&arg.node, &mut refs);
                    let only_blinding =
                        !refs.is_empty() && refs.iter().all(|r| blinding_vars.contains(r));
                    if only_blinding {
                        distinct_blinding_arg_exists = true;
                    } else {
                        non_blinding_arg_exists = true;
                    }
                }
                if distinct_blinding_arg_exists && non_blinding_arg_exists {
                    return false;
                }
            }
            if ctx
                .def_ret_types
                .get(&name.node)
                .is_some_and(|ty| is_secret_type(ty, ctx))
            {
                return true;
            }
            args.iter()
                .any(|a| is_expr_secret_pure(&a.node, secret_vars, blinding_vars, ctx))
        }
        Expr::Var(v) => secret_vars.contains(v),
        Expr::FieldAccess { alias, .. }
        | Expr::OldField { alias, .. }
        | Expr::SumField { alias, .. } => secret_vars.contains(&alias.node),
        Expr::Index { array, index } | Expr::OldIndex { array, index } => {
            secret_vars.contains(&array.node)
                || is_expr_secret_pure(&index.node, secret_vars, blinding_vars, ctx)
        }
        Expr::FieldIndex { alias, index, .. } | Expr::OldFieldIndex { alias, index, .. } => {
            secret_vars.contains(&alias.node)
                || is_expr_secret_pure(&index.node, secret_vars, blinding_vars, ctx)
        }
        Expr::Len(a) | Expr::OldVar(a) | Expr::Sum(a) => secret_vars.contains(&a.node),
        Expr::Let { var, value, body } => {
            let val_sec = is_expr_secret_pure(&value.node, secret_vars, blinding_vars, ctx);
            let mut inner_sec = secret_vars.clone();
            if val_sec {
                inner_sec.insert(var.node.clone());
            } else {
                inner_sec.remove(&var.node);
            }
            is_expr_secret_pure(&body.node, &inner_sec, blinding_vars, ctx)
        }
        Expr::Forall { var, lo, hi, body }
        | Expr::Exists { var, lo, hi, body }
        | Expr::SumRange { var, lo, hi, body }
        | Expr::Count { var, lo, hi, body } => {
            if is_expr_secret_pure(&lo.node, secret_vars, blinding_vars, ctx)
                || is_expr_secret_pure(&hi.node, secret_vars, blinding_vars, ctx)
            {
                return true;
            }
            let mut inner_sec = secret_vars.clone();
            inner_sec.remove(&var.node);
            is_expr_secret_pure(&body.node, &inner_sec, blinding_vars, ctx)
        }
        Expr::ForallTyped { binders, body } | Expr::ExistsTyped { binders, body } => {
            let mut inner_sec = secret_vars.clone();
            for (v, _) in binders {
                inner_sec.remove(&v.node);
            }
            is_expr_secret_pure(&body.node, &inner_sec, blinding_vars, ctx)
        }
        _ => {
            let mut found = false;
            let _ = visit_child_exprs(expr, &mut |child| {
                if is_expr_secret_pure(&child.node, secret_vars, blinding_vars, ctx) {
                    found = true;
                }
                Ok(())
            });
            found
        }
    }
}

/// Checks a pure/stream `ensure` clause so no unblinded secret input can flow into or constrain
/// any public output (catching `zk_witness_leak_cheat.wrela`, `y == s`, `y == s + 1`, etc.,
/// while allowing cryptographically blinded commitments like `pedersen_commit(witness, blind_r)`).
fn check_pure_ensure_secrecy(
    expr: &Spanned<Expr>,
    secret_vars: &HashSet<String>,
    public_outputs: &HashSet<String>,
    blinding_vars: &HashSet<String>,
    ctx: &V3Context<'_>,
) -> Result<(), SpecError> {
    if public_outputs.is_empty() || secret_vars.is_empty() {
        return Ok(());
    }
    match &expr.node {
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => {
            check_pure_ensure_secrecy(lhs, secret_vars, public_outputs, blinding_vars, ctx)?;
            check_pure_ensure_secrecy(rhs, secret_vars, public_outputs, blinding_vars, ctx)
        }
        Expr::Let { var, value, body } => {
            let val_sec = is_expr_secret_pure(&value.node, secret_vars, blinding_vars, ctx);
            let mut inner_sec = secret_vars.clone();
            if val_sec {
                inner_sec.insert(var.node.clone());
            } else {
                inner_sec.remove(&var.node);
            }
            check_pure_ensure_secrecy(body, &inner_sec, public_outputs, blinding_vars, ctx)
        }
        _ => {
            if expr_mentions_any_var(&expr.node, public_outputs)
                && is_expr_secret_pure(&expr.node, secret_vars, blinding_vars, ctx)
            {
                return Err(SpecError::SecretLeakViolation {
                    span: expr.span,
                    message: "undeclassified secret input flows into public output specification"
                        .to_string(),
                });
            }
            Ok(())
        }
    }
}

// ---------------------------------------------------------------------------
// Core #8 Stratification Checker (ALL Block Kinds + Compile-Time Constant Eval)
// ---------------------------------------------------------------------------

fn check_stratification_hyper_body(
    body: &HyperBody,
    params: &HashMap<String, u64>,
    spec_levels: &HashMap<String, u64>,
    ctx: &V3Context<'_>,
) -> Result<(), SpecError> {
    if let HyperBody::ForallRuns { body, .. } = body {
        check_stratification_expr(body, params, spec_levels, ctx)?;
    }
    Ok(())
}

fn check_stratification_lvalue(
    lv: &LValue,
    params: &HashMap<String, u64>,
    spec_levels: &HashMap<String, u64>,
    ctx: &V3Context<'_>,
) -> Result<(), SpecError> {
    match lv {
        LValue::Var(_) => Ok(()),
        LValue::Index { index, .. } => check_stratification_expr(index, params, spec_levels, ctx),
        LValue::Chain { segments, .. } => {
            for seg in segments {
                if let LValueSegment::Index(idx) = seg {
                    check_stratification_expr(idx, params, spec_levels, ctx)?;
                }
            }
            Ok(())
        }
    }
}

fn scan_handler_meta_and_strat(
    stmts: &[HandlerStmt],
    params: &HashMap<String, u64>,
    spec_levels: &mut HashMap<String, u64>,
    ctx: &V3Context<'_>,
    meta: &mut SpecV3Metadata,
) -> Result<(), SpecError> {
    for stmt in stmts {
        match stmt {
            HandlerStmt::PersistBarrier { .. } => {
                meta.has_persist_barrier = true;
            }
            HandlerStmt::Require(e) | HandlerStmt::Ensure(e) => {
                check_stratification_expr(e, params, spec_levels, ctx)?;
            }
            HandlerStmt::Let { name, value, .. } => {
                check_stratification_expr(value, params, spec_levels, ctx)?;
                if let Some(lvl) = infer_expr_spec_level(&value.node, spec_levels, ctx) {
                    spec_levels.insert(name.node.clone(), lvl);
                } else {
                    spec_levels.remove(&name.node);
                }
            }
            HandlerStmt::Next { target, value, .. } => {
                check_stratification_lvalue(target, params, spec_levels, ctx)?;
                check_stratification_expr(value, params, spec_levels, ctx)?;
            }
            HandlerStmt::Pick { lo, hi, pred, .. } => {
                check_stratification_expr(lo, params, spec_levels, ctx)?;
                check_stratification_expr(hi, params, spec_levels, ctx)?;
                check_stratification_expr(pred, params, spec_levels, ctx)?;
            }
            HandlerStmt::Declassify {
                expr, when_cond, ..
            } => {
                check_stratification_expr(expr, params, spec_levels, ctx)?;
                if let Some(w) = when_cond {
                    check_stratification_expr(w, params, spec_levels, ctx)?;
                }
            }
            HandlerStmt::Emit { args, .. } => {
                for a in args {
                    check_stratification_expr(a, params, spec_levels, ctx)?;
                }
            }
            HandlerStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                check_stratification_expr(cond, params, spec_levels, ctx)?;
                let mut then_lvls = spec_levels.clone();
                scan_handler_meta_and_strat(then_body, params, &mut then_lvls, ctx, meta)?;
                if let Some(eb) = else_body {
                    let mut else_lvls = spec_levels.clone();
                    scan_handler_meta_and_strat(eb, params, &mut else_lvls, ctx, meta)?;
                }
            }
            HandlerStmt::Reply {
                kind: ReplyKind::Ok(e),
                ..
            } => {
                check_stratification_expr(e, params, spec_levels, ctx)?;
            }
            HandlerStmt::Reply {
                kind: ReplyKind::Reject,
                ..
            }
            | HandlerStmt::Label(_) => {}
        }
    }
    Ok(())
}

fn infer_expr_spec_level(
    expr: &Expr,
    spec_levels: &HashMap<String, u64>,
    ctx: &V3Context<'_>,
) -> Option<u64> {
    match expr {
        Expr::Var(v) => spec_levels.get(v).copied(),
        Expr::FieldAccess { field, .. } | Expr::PostfixField { field, .. } => ctx
            .struct_field_spec_levels
            .iter()
            .find_map(|((_, fname), &lvl)| (fname == &field.node).then_some(lvl)),
        Expr::Call { name, args } => {
            if name.node == "quote"
                && let Some(Expr::Var(target)) = args.first().map(|a| &a.node)
                && ctx.same_file_specs.contains(target)
            {
                return Some(ctx.file_level);
            }
            ctx.def_ret_spec_levels.get(&name.node).copied()
        }
        Expr::Let { var, value, body } => {
            let mut inner = spec_levels.clone();
            if let Some(lvl) = infer_expr_spec_level(&value.node, spec_levels, ctx) {
                inner.insert(var.node.clone(), lvl);
            } else {
                inner.remove(&var.node);
            }
            infer_expr_spec_level(&body.node, &inner, ctx)
        }
        Expr::Ite {
            then_branch,
            else_branch,
            ..
        } => {
            let t = infer_expr_spec_level(&then_branch.node, spec_levels, ctx);
            let e = infer_expr_spec_level(&else_branch.node, spec_levels, ctx);
            match (t, e) {
                (Some(a), Some(b)) => Some(a.max(b)),
                (Some(a), None) | (None, Some(a)) => Some(a),
                (None, None) => None,
            }
        }
        _ => None,
    }
}

fn check_stratification_expr(
    expr: &Spanned<Expr>,
    params: &HashMap<String, u64>,
    spec_levels: &HashMap<String, u64>,
    ctx: &V3Context<'_>,
) -> Result<(), SpecError> {
    match &expr.node {
        Expr::Call { name, args } => {
            if name.node == "quote" {
                if ctx.file_level == 0 {
                    return Err(SpecError::StratificationViolation {
                        span: expr.span,
                        message: "quote(...) is forbidden at stratification level 0 (no strictly lower level L < 0 exists)".to_string(),
                    });
                }
                let Some(first) = args.first() else {
                    return Err(SpecError::StratificationViolation {
                        span: expr.span,
                        message: "quote(...) requires a target specification identifier"
                            .to_string(),
                    });
                };
                if let Expr::Var(target) = &first.node
                    && ctx.same_file_specs.contains(target)
                {
                    return Err(SpecError::StratificationViolation {
                        span: expr.span,
                        message: format!(
                            "quote({target}) references same-file spec '{target}' at level {}; strict stratification L < M forbids self-reference and mutual recursion",
                            ctx.file_level
                        ),
                    });
                }
            } else if name.node == "satisfies_at_level" {
                if args.len() < 2 {
                    return Err(SpecError::StratificationViolation {
                        span: expr.span,
                        message: "satisfies_at_level(L, spec, ...) requires a compile-time level and quoted Spec<L>".to_string(),
                    });
                }
                let Some(lvl) = eval_const_u64_expr(&args[0].node, params) else {
                    return Err(SpecError::StratificationViolation {
                        span: args[0].span,
                        message: "satisfies_at_level level argument must be a compile-time constant expression strictly less than file level".to_string(),
                    });
                };
                if lvl >= ctx.file_level {
                    return Err(SpecError::StratificationViolation {
                        span: expr.span,
                        message: format!(
                            "satisfies_at_level({lvl}, ...) requires quoted level {lvl} < current file level {}",
                            ctx.file_level
                        ),
                    });
                }
                if let Some(spec_lvl) = infer_expr_spec_level(&args[1].node, spec_levels, ctx) {
                    if spec_lvl >= ctx.file_level {
                        return Err(SpecError::StratificationViolation {
                            span: expr.span,
                            message: format!(
                                "satisfies_at_level references Spec<{spec_lvl}> at file level {}; strict L < M required",
                                ctx.file_level
                            ),
                        });
                    }
                    if spec_lvl != lvl {
                        return Err(SpecError::StratificationViolation {
                            span: expr.span,
                            message: format!(
                                "satisfies_at_level({lvl}, ...) does not match static level Spec<{spec_lvl}>"
                            ),
                        });
                    }
                }
            } else if name.node == "satisfies" {
                if ctx.file_level == 0 {
                    return Err(SpecError::StratificationViolation {
                        span: expr.span,
                        message: "satisfies(...) is forbidden at stratification level 0 (strict L < M required)".to_string(),
                    });
                }
                if let Some(first) = args.first()
                    && let Some(lvl) = infer_expr_spec_level(&first.node, spec_levels, ctx)
                    && lvl >= ctx.file_level
                {
                    return Err(SpecError::StratificationViolation {
                        span: expr.span,
                        message: format!(
                            "satisfies(...) references Spec<{lvl}> at file level {}; strict L < M required",
                            ctx.file_level
                        ),
                    });
                }
            }
            for a in args {
                check_stratification_expr(a, params, spec_levels, ctx)?;
            }
            Ok(())
        }
        Expr::Let { var, value, body } => {
            check_stratification_expr(value, params, spec_levels, ctx)?;
            let mut inner_levels = spec_levels.clone();
            if let Some(lvl) = infer_expr_spec_level(&value.node, spec_levels, ctx) {
                inner_levels.insert(var.node.clone(), lvl);
            } else {
                inner_levels.remove(&var.node);
            }
            check_stratification_expr(body, params, &inner_levels, ctx)
        }
        Expr::ForallTyped { binders, body } | Expr::ExistsTyped { binders, body } => {
            let mut inner_levels = spec_levels.clone();
            for (v, t) in binders {
                validate_type_expr_v3(t, params, ctx, false)?;
                if let TypeExpr::Spec { level: Some(lvl) } = t.node.strip_grade() {
                    inner_levels.insert(v.node.clone(), *lvl);
                } else {
                    inner_levels.remove(&v.node);
                }
            }
            check_stratification_expr(body, params, &inner_levels, ctx)
        }
        Expr::NewChan(ty) => validate_type_expr_v3(ty, params, ctx, false),
        _ => visit_child_exprs(&expr.node, &mut |child| {
            check_stratification_expr(child, params, spec_levels, ctx)
        }),
    }
}

fn check_unsigned_lt_zero(
    expr: &Spanned<Expr>,
    u64_vars: &HashSet<String>,
) -> Result<(), SpecError> {
    if let Expr::Binary {
        op: BinOp::Lt,
        lhs,
        rhs,
    } = &expr.node
        && let (Expr::Var(v), Expr::Int(0)) = (&lhs.node, &rhs.node)
        && u64_vars.contains(v)
    {
        return Err(SpecError::DeadGuard {
            span: expr.span,
            message: format!("unsatisfiable U64 bound '{v} < 0'"),
        });
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Stream Productivity Helpers (H1)
// ---------------------------------------------------------------------------

fn is_vacuous_stream_ensure(
    expr: &Expr,
    output_names: &HashSet<String>,
    params: &HashMap<String, u64>,
) -> bool {
    if eval_const_bool_simple(expr, params) == Some(false) {
        return true;
    }
    match expr {
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => {
            is_vacuous_stream_ensure(&lhs.node, output_names, params)
                || is_vacuous_stream_ensure(&rhs.node, output_names, params)
        }
        Expr::Binary { op, lhs, rhs } => {
            let l_is_out_len = is_len_of_any(&lhs.node, output_names);
            let r_is_out_len = is_len_of_any(&rhs.node, output_names);
            let l_const = eval_const_u64_expr(&lhs.node, params);
            let r_const = eval_const_u64_expr(&rhs.node, params);
            match op {
                BinOp::Eq => {
                    (l_is_out_len && r_const == Some(0)) || (r_is_out_len && l_const == Some(0))
                }
                BinOp::Le => l_is_out_len && r_const == Some(0),
                BinOp::Lt => l_is_out_len && r_const.is_some_and(|v| v <= 1),
                BinOp::Ge => r_is_out_len && l_const == Some(0),
                BinOp::Gt => r_is_out_len && l_const.is_some_and(|v| v <= 1),
                _ => false,
            }
        }
        _ => false,
    }
}

fn is_len_of_any(expr: &Expr, names: &HashSet<String>) -> bool {
    match expr {
        Expr::Len(a) => names.contains(&a.node),
        Expr::LenExpr(inner) => expr_root_ident(&inner.node).is_some_and(|n| names.contains(n)),
        _ => false,
    }
}

fn expr_mentions_any_var(expr: &Expr, targets: &HashSet<String>) -> bool {
    let mut vars = HashSet::new();
    collect_expr_var_refs(expr, &mut vars);
    vars.iter().any(|v| targets.contains(v))
}

fn collect_expr_var_refs(expr: &Expr, out: &mut HashSet<String>) {
    match expr {
        Expr::Var(v) => {
            out.insert(v.clone());
        }
        Expr::FieldAccess { alias, .. }
        | Expr::OldField { alias, .. }
        | Expr::SumField { alias, .. } => {
            out.insert(alias.node.clone());
        }
        Expr::Len(a) | Expr::OldVar(a) | Expr::Sum(a) => {
            out.insert(a.node.clone());
        }
        Expr::Index { array, index } | Expr::OldIndex { array, index } => {
            out.insert(array.node.clone());
            collect_expr_var_refs(&index.node, out);
        }
        Expr::FieldIndex { alias, index, .. } | Expr::OldFieldIndex { alias, index, .. } => {
            out.insert(alias.node.clone());
            collect_expr_var_refs(&index.node, out);
        }
        Expr::DoIntervene { run, var, value } => {
            if let Some(r) = run {
                out.insert(r.node.clone());
            }
            out.insert(var.node.clone());
            collect_expr_var_refs(&value.node, out);
        }
        Expr::Let { var, value, body } => {
            collect_expr_var_refs(&value.node, out);
            let mut body_refs = HashSet::new();
            collect_expr_var_refs(&body.node, &mut body_refs);
            body_refs.remove(&var.node);
            out.extend(body_refs);
        }
        Expr::Forall { var, lo, hi, body }
        | Expr::Exists { var, lo, hi, body }
        | Expr::SumRange { var, lo, hi, body }
        | Expr::Count { var, lo, hi, body } => {
            collect_expr_var_refs(&lo.node, out);
            collect_expr_var_refs(&hi.node, out);
            let mut body_refs = HashSet::new();
            collect_expr_var_refs(&body.node, &mut body_refs);
            body_refs.remove(&var.node);
            out.extend(body_refs);
        }
        Expr::ForallTyped { binders, body } | Expr::ExistsTyped { binders, body } => {
            let mut body_refs = HashSet::new();
            collect_expr_var_refs(&body.node, &mut body_refs);
            for (v, _) in binders {
                body_refs.remove(&v.node);
            }
            out.extend(body_refs);
        }
        _ => {
            let _ = visit_child_exprs(expr, &mut |child| {
                collect_expr_var_refs(&child.node, out);
                Ok(())
            });
        }
    }
}

fn visit_child_exprs(
    expr: &Expr,
    f: &mut impl FnMut(&Spanned<Expr>) -> Result<(), SpecError>,
) -> Result<(), SpecError> {
    match expr {
        Expr::Int(_)
        | Expr::Bool(_)
        | Expr::Unit
        | Expr::Var(_)
        | Expr::FieldAccess { .. }
        | Expr::Len(_)
        | Expr::OldVar(_)
        | Expr::OldField { .. }
        | Expr::Sum(_)
        | Expr::SumField { .. }
        | Expr::NewChan(_)
        | Expr::FrameEmp => Ok(()),
        Expr::Index { index, .. }
        | Expr::FieldIndex { index, .. }
        | Expr::OldIndex { index, .. }
        | Expr::OldFieldIndex { index, .. }
        | Expr::Popcount(index)
        | Expr::Not(index)
        | Expr::Neg(index)
        | Expr::BitNot(index)
        | Expr::Log2(index)
        | Expr::LenExpr(index)
        | Expr::OldExpr(index)
        | Expr::SumExpr(index)
        | Expr::Prob(index)
        | Expr::Expected(index)
        | Expr::Always(index)
        | Expr::Eventually(index)
        | Expr::Fair(index)
        | Expr::CommonKnowledge(index)
        | Expr::FrameOwns(index)
        | Expr::PostfixField { base: index, .. }
        | Expr::DoIntervene { value: index, .. }
        | Expr::Knows { pred: index, .. }
        | Expr::ForallTyped { body: index, .. }
        | Expr::ExistsTyped { body: index, .. } => f(index),
        Expr::Bit {
            target: a,
            index: b,
        }
        | Expr::SetBit {
            target: a,
            index: b,
        }
        | Expr::ClearBit {
            target: a,
            index: b,
        }
        | Expr::Min { lhs: a, rhs: b }
        | Expr::Max { lhs: a, rhs: b }
        | Expr::Binary { lhs: a, rhs: b, .. }
        | Expr::Let {
            value: a, body: b, ..
        }
        | Expr::PostfixIndex { base: a, index: b }
        | Expr::HappensBefore {
            first: a,
            second: b,
        }
        | Expr::Until { lhs: a, rhs: b }
        | Expr::FrameRegion { base: a, len: b }
        | Expr::FrameDisjoint { lhs: a, rhs: b } => {
            f(a)?;
            f(b)
        }
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => {
            f(cond)?;
            f(then_branch)?;
            f(else_branch)
        }
        Expr::SumRange { lo, hi, body, .. }
        | Expr::Count { lo, hi, body, .. }
        | Expr::Forall { lo, hi, body, .. }
        | Expr::Exists { lo, hi, body, .. } => {
            f(lo)?;
            f(hi)?;
            f(body)
        }
        Expr::ArrayLit(elems)
        | Expr::Call { args: elems, .. }
        | Expr::EnumVariant { args: elems, .. } => {
            for e in elems {
                f(e)?;
            }
            Ok(())
        }
        Expr::StructLit { fields, .. } => {
            for (_, val) in fields {
                f(val)?;
            }
            Ok(())
        }
        Expr::DistOver { target, over } => {
            f(target)?;
            for o in over {
                f(o)?;
            }
            Ok(())
        }
    }
}

// ---------------------------------------------------------------------------
// Type, Dim, Budget, and Compatible LoweredSpec Builders
// ---------------------------------------------------------------------------

fn validate_type_expr_v3(
    ty: &Spanned<TypeExpr>,
    params: &HashMap<String, u64>,
    ctx: &V3Context<'_>,
    allow_linear_container: bool,
) -> Result<(), SpecError> {
    match &ty.node {
        TypeExpr::Graded { linear, inner, .. } => {
            validate_type_expr_v3(inner, params, ctx, allow_linear_container || *linear)
        }
        TypeExpr::Spec { level } => {
            match level {
                Some(l) if *l >= ctx.file_level => {
                    return Err(SpecError::StratificationViolation {
                        span: ty.span,
                        message: format!(
                            "Spec<{l}> is forbidden at stratification level {}; strict L < M required",
                            ctx.file_level
                        ),
                    });
                }
                None if ctx.file_level == 0 => {
                    return Err(SpecError::StratificationViolation {
                        span: ty.span,
                        message: "unstratified Spec type is forbidden at stratification level 0"
                            .to_string(),
                    });
                }
                _ => {}
            }
            Ok(())
        }
        TypeExpr::Named(name) => {
            if matches!(
                name.as_str(),
                "f32" | "f64" | "F32" | "F64" | "float" | "double"
            ) {
                return Err(SpecError::Type {
                    span: ty.span,
                    message: format!(
                        "IEEE-754 floating-point type '{name}' is forbidden in Wrela; use Fixed<S>, Rat, or Real"
                    ),
                });
            }
            Ok(())
        }
        TypeExpr::Fixed { scale } => {
            if *scale == 0 {
                return Err(SpecError::InvalidDomain {
                    span: ty.span,
                    message: "Fixed<S> scale must be at least 1".to_string(),
                });
            }
            Ok(())
        }
        TypeExpr::Real { eps: Some(r) } => {
            if r.den == 0 || r.num < 0 {
                return Err(SpecError::InvalidDomain {
                    span: r.span,
                    message: "Real +- eps error bound must be non-negative with denominator >= 1"
                        .to_string(),
                });
            }
            Ok(())
        }
        TypeExpr::Bitset { width } => {
            if let Some(w) = resolve_dim_opt(&width.node, params)
                && (w == 0 || w > MAX_BITSET_WIDTH)
            {
                return Err(SpecError::InvalidDomain {
                    span: ty.span,
                    message: format!("bitset width ({w}) must be in 1..={MAX_BITSET_WIDTH}"),
                });
            }
            Ok(())
        }
        TypeExpr::ArrayU64 { min_len, max_len } => {
            let mn_opt = resolve_dim_opt(&min_len.node, params);
            let mx_opt = resolve_dim_opt(&max_len.node, params);
            if let Some(mx) = mx_opt
                && mx > MAX_ARRAY_LEN
            {
                return Err(SpecError::InvalidDomain {
                    span: ty.span,
                    message: format!(
                        "array maximum length ({mx}) exceeds limit ({MAX_ARRAY_LEN})"
                    ),
                });
            }
            if let (Some(mn), Some(mx)) = (mn_opt, mx_opt)
                && mn > mx
            {
                return Err(SpecError::InvalidDomain {
                    span: ty.span,
                    message: format!("array minimum length ({mn}) exceeds maximum length ({mx})"),
                });
            }
            Ok(())
        }
        TypeExpr::Array {
            elem,
            min_len,
            max_len,
        } => {
            if !allow_linear_container && contains_linear_type(&elem.node, ctx) {
                return Err(SpecError::Type {
                    span: ty.span,
                    message: "non-linear Array cannot contain a linear element type without outer 'linear' qualifier".to_string(),
                });
            }
            validate_type_expr_v3(elem, params, ctx, false)?;
            let mn_opt = resolve_dim_opt(&min_len.node, params);
            let mx_opt = resolve_dim_opt(&max_len.node, params);
            if let Some(mx) = mx_opt
                && mx > MAX_ARRAY_LEN
            {
                return Err(SpecError::InvalidDomain {
                    span: ty.span,
                    message: format!(
                        "array maximum length ({mx}) exceeds limit ({MAX_ARRAY_LEN})"
                    ),
                });
            }
            if let (Some(mn), Some(mx)) = (mn_opt, mx_opt)
                && mn > mx
            {
                return Err(SpecError::InvalidDomain {
                    span: ty.span,
                    message: format!("array minimum length ({mn}) exceeds maximum length ({mx})"),
                });
            }
            // Reject nested arrays whose total flattened word budget overflows MAX_STATE_WORDS.
            let _ = type_word_count(&ty.node, params, &ctx.structs, 0, ty.span)?;
            Ok(())
        }
        TypeExpr::Bytes { min_len, max_len } => {
            let mn_opt = min_len
                .as_ref()
                .and_then(|d| resolve_dim_opt(&d.node, params));
            let mx_opt = max_len
                .as_ref()
                .and_then(|d| resolve_dim_opt(&d.node, params));
            if let Some(mx) = mx_opt
                && mx > MAX_ARRAY_LEN
            {
                return Err(SpecError::InvalidDomain {
                    span: ty.span,
                    message: format!(
                        "Bytes maximum length ({mx}) exceeds limit ({MAX_ARRAY_LEN})"
                    ),
                });
            }
            if let (Some(mn), Some(mx)) = (mn_opt, mx_opt)
                && mn > mx
            {
                return Err(SpecError::InvalidDomain {
                    span: ty.span,
                    message: format!("Bytes minimum length ({mn}) exceeds maximum length ({mx})"),
                });
            }
            Ok(())
        }
        TypeExpr::Map { key, val, .. } => {
            if !allow_linear_container
                && (contains_linear_type(&key.node, ctx) || contains_linear_type(&val.node, ctx))
            {
                return Err(SpecError::Type {
                    span: ty.span,
                    message: "non-linear Map cannot contain a linear key or value type without outer 'linear' qualifier".to_string(),
                });
            }
            validate_type_expr_v3(key, params, ctx, false)?;
            validate_type_expr_v3(val, params, ctx, false)
        }
        TypeExpr::Set { elem, .. }
        | TypeExpr::Option { inner: elem }
        | TypeExpr::Dist { inner: elem }
        | TypeExpr::Chan { elem } => {
            if !allow_linear_container && contains_linear_type(&elem.node, ctx) {
                return Err(SpecError::Type {
                    span: ty.span,
                    message: "non-linear container cannot hold a linear type without outer 'linear' qualifier".to_string(),
                });
            }
            validate_type_expr_v3(elem, params, ctx, false)
        }
        TypeExpr::Result { ok, err } => {
            if !allow_linear_container
                && (contains_linear_type(&ok.node, ctx)
                    || err
                        .as_ref()
                        .is_some_and(|e| contains_linear_type(&e.node, ctx)))
            {
                return Err(SpecError::Type {
                    span: ty.span,
                    message: "non-linear Result type cannot hold a linear type without outer 'linear' qualifier".to_string(),
                });
            }
            validate_type_expr_v3(ok, params, ctx, false)?;
            if let Some(e) = err {
                validate_type_expr_v3(e, params, ctx, false)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn validate_inline_budget_v3(
    b: &BudgetClause,
    params: &HashMap<String, u64>,
    array_lens: &HashMap<String, (u64, u64)>,
    min_n: u64,
) -> Result<(), SpecError> {
    match b {
        BudgetClause::Steps { expr, span }
        | BudgetClause::DirSteps { expr, span, .. }
        | BudgetClause::ExpectedSteps { expr, span } => {
            let lowered = lower_v3_budget_expr(expr, params, array_lens)?;
            if lowered.is_zero() || lowered.eval_u128(min_n) == 0 {
                return Err(SpecError::InvalidDomain {
                    span: *span,
                    message: format!(
                        "step budget must be strictly positive at minimum size n={min_n}"
                    ),
                });
            }
            Ok(())
        }
        BudgetClause::Effects { max_effects, span } => {
            if *max_effects > MAX_EFFECTS {
                return Err(SpecError::InvalidDomain {
                    span: *span,
                    message: format!(
                        "budget effects ({max_effects}) exceeds ABI limit ({MAX_EFFECTS})"
                    ),
                });
            }
            Ok(())
        }
        BudgetClause::DeltaLen { max_len, span, .. } => {
            if *max_len == 0 {
                return Err(SpecError::InvalidDomain {
                    span: *span,
                    message: "budget len(delta) must be at least 1".to_string(),
                });
            }
            Ok(())
        }
        BudgetClause::Queries { .. } | BudgetClause::ErasedBits { .. } => Ok(()),
    }
}

pub(super) fn eval_param_u64(p: &ParamDecl, params: &HashMap<String, u64>) -> Option<u64> {
    if !matches!(p.ty.node.strip_grade(), TypeExpr::U64) {
        return None;
    }
    eval_const_u64_expr(&p.expr.node, params)
}

fn eval_const_u64_expr(expr: &Expr, params: &HashMap<String, u64>) -> Option<u64> {
    match expr {
        Expr::Int(v) => Some(*v),
        Expr::Var(n) => params.get(n).copied(),
        Expr::BitNot(e) => Some(!eval_const_u64_expr(&e.node, params)?),
        Expr::Min { lhs, rhs } => Some(
            eval_const_u64_expr(&lhs.node, params)?.min(eval_const_u64_expr(&rhs.node, params)?),
        ),
        Expr::Max { lhs, rhs } => Some(
            eval_const_u64_expr(&lhs.node, params)?.max(eval_const_u64_expr(&rhs.node, params)?),
        ),
        Expr::Log2(inner) => Some(nat_log2(eval_const_u64_expr(&inner.node, params)?)),
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => {
            if eval_const_bool_simple(&cond.node, params)? {
                eval_const_u64_expr(&then_branch.node, params)
            } else {
                eval_const_u64_expr(&else_branch.node, params)
            }
        }
        Expr::Let { var, value, body } => {
            let v = eval_const_u64_expr(&value.node, params)?;
            let mut inner = params.clone();
            inner.insert(var.node.clone(), v);
            eval_const_u64_expr(&body.node, &inner)
        }
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_const_u64_expr(&lhs.node, params)?;
            let r = eval_const_u64_expr(&rhs.node, params)?;
            match op {
                BinOp::Add => Some(l.wrapping_add(r)),
                BinOp::Sub => Some(l.wrapping_sub(r)),
                BinOp::Mul => Some(l.wrapping_mul(r)),
                BinOp::Div => Some(l.checked_div(r).unwrap_or(0)),
                BinOp::Mod => Some(l.checked_rem(r).unwrap_or(0)),
                BinOp::BitAnd => Some(l & r),
                BinOp::BitOr => Some(l | r),
                BinOp::BitXor => Some(l ^ r),
                BinOp::Shl => Some(l.wrapping_shl((r & 63) as u32)),
                BinOp::Shr => Some(l.wrapping_shr((r & 63) as u32)),
                _ => None,
            }
        }
        _ => None,
    }
}

fn eval_const_bool_simple(expr: &Expr, params: &HashMap<String, u64>) -> Option<bool> {
    match expr {
        Expr::Bool(b) => Some(*b),
        Expr::Not(inner) => Some(!eval_const_bool_simple(&inner.node, params)?),
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::And => {
                let l = eval_const_bool_simple(&lhs.node, params);
                let r = eval_const_bool_simple(&rhs.node, params);
                match (l, r) {
                    (Some(false), _) | (_, Some(false)) => Some(false),
                    (Some(true), Some(true)) => Some(true),
                    _ => None,
                }
            }
            BinOp::Or => {
                let l = eval_const_bool_simple(&lhs.node, params);
                let r = eval_const_bool_simple(&rhs.node, params);
                match (l, r) {
                    (Some(true), _) | (_, Some(true)) => Some(true),
                    (Some(false), Some(false)) => Some(false),
                    _ => None,
                }
            }
            BinOp::Implies => {
                let l = eval_const_bool_simple(&lhs.node, params);
                let r = eval_const_bool_simple(&rhs.node, params);
                match (l, r) {
                    (Some(false), _) | (_, Some(true)) => Some(true),
                    (Some(true), Some(false)) => Some(false),
                    _ => None,
                }
            }
            BinOp::Iff => Some(
                eval_const_bool_simple(&lhs.node, params)?
                    == eval_const_bool_simple(&rhs.node, params)?,
            ),
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let l = eval_const_u64_expr(&lhs.node, params)?;
                let r = eval_const_u64_expr(&rhs.node, params)?;
                Some(match op {
                    BinOp::Eq => l == r,
                    BinOp::Ne => l != r,
                    BinOp::Lt => l < r,
                    BinOp::Le => l <= r,
                    BinOp::Gt => l > r,
                    BinOp::Ge => l >= r,
                    _ => unreachable!(),
                })
            }
            _ => None,
        },
        _ => None,
    }
}

fn resolve_dim_opt(dim: &DimExpr, params: &HashMap<String, u64>) -> Option<u64> {
    match dim {
        DimExpr::Lit(v) => Some(*v),
        DimExpr::Param(name) => params.get(name).copied(),
    }
}

pub(super) fn type_len_bounds(ty: &TypeExpr, params: &HashMap<String, u64>) -> Option<(u64, u64)> {
    match ty.strip_grade() {
        TypeExpr::ArrayU64 { min_len, max_len } | TypeExpr::Array { min_len, max_len, .. } => {
            let mn = resolve_dim_opt(&min_len.node, params).unwrap_or(1);
            let mx = resolve_dim_opt(&max_len.node, params).unwrap_or(mn);
            Some((mn, mx))
        }
        TypeExpr::Bytes { min_len, max_len } => {
            let mn = min_len
                .as_ref()
                .and_then(|d| resolve_dim_opt(&d.node, params))
                .unwrap_or(0);
            let mx = max_len
                .as_ref()
                .and_then(|d| resolve_dim_opt(&d.node, params))
                .unwrap_or(MAX_ARRAY_LEN);
            Some((mn, mx))
        }
        _ => None,
    }
}

fn type_word_count(
    ty: &TypeExpr,
    params: &HashMap<String, u64>,
    structs: &HashMap<String, &StructDecl>,
    depth: usize,
    span: Span,
) -> Result<usize, SpecError> {
    if depth > 8 {
        return Ok(1);
    }
    let wc = match ty.strip_grade() {
        TypeExpr::Unit => 0,
        TypeExpr::U64
        | TypeExpr::Bool
        | TypeExpr::U8
        | TypeExpr::I64
        | TypeExpr::Rat
        | TypeExpr::Real { .. }
        | TypeExpr::Fixed { .. }
        | TypeExpr::Entropy
        | TypeExpr::Bitset { .. }
        | TypeExpr::Map { .. }
        | TypeExpr::Set { .. }
        | TypeExpr::Option { .. }
        | TypeExpr::Result { .. }
        | TypeExpr::Dist { .. }
        | TypeExpr::Bag { .. }
        | TypeExpr::Chan { .. }
        | TypeExpr::Spec { .. }
        | TypeExpr::Cert => 1,
        TypeExpr::Bytes { max_len, .. } => {
            let mx = max_len
                .as_ref()
                .and_then(|d| resolve_dim_opt(&d.node, params))
                .unwrap_or(64);
            if mx > MAX_ARRAY_LEN {
                return Err(SpecError::InvalidDomain {
                    span,
                    message: format!("Bytes maximum length ({mx}) exceeds limit ({MAX_ARRAY_LEN})"),
                });
            }
            ((mx as usize).saturating_add(7) / 8).max(1)
        }
        TypeExpr::ArrayU64 { max_len, .. } => {
            let n = resolve_dim_opt(&max_len.node, params).unwrap_or(1);
            if n > MAX_ARRAY_LEN {
                return Err(SpecError::InvalidDomain {
                    span,
                    message: format!("array maximum length ({n}) exceeds limit ({MAX_ARRAY_LEN})"),
                });
            }
            n as usize
        }
        TypeExpr::Array { elem, max_len, .. } => {
            let n = resolve_dim_opt(&max_len.node, params).unwrap_or(1);
            if n > MAX_ARRAY_LEN {
                return Err(SpecError::InvalidDomain {
                    span,
                    message: format!("array maximum length ({n}) exceeds limit ({MAX_ARRAY_LEN})"),
                });
            }
            let elem_w = type_word_count(&elem.node, params, structs, depth + 1, span)?.max(1);
            (n as usize)
                .checked_mul(elem_w)
                .ok_or_else(|| SpecError::InvalidDomain {
                    span,
                    message: "array word size overflows state budget".to_string(),
                })?
        }
        TypeExpr::Named(name) => {
            if let Some(st) = structs.get(name) {
                let mut sum: usize = 0;
                for f in &st.fields {
                    let fw = type_word_count(&f.ty.node, params, structs, depth + 1, span)?.max(1);
                    sum = sum.checked_add(fw).ok_or_else(|| SpecError::InvalidDomain {
                        span,
                        message: format!("struct '{name}' word size overflows state budget"),
                    })?;
                    if sum > MAX_STATE_WORDS {
                        return Err(SpecError::InvalidDomain {
                            span,
                            message: format!(
                                "struct '{name}' word size ({sum}) exceeds state limit ({MAX_STATE_WORDS})"
                            ),
                        });
                    }
                }
                sum.max(1)
            } else {
                1
            }
        }
        TypeExpr::Graded { inner, .. } => {
            type_word_count(&inner.node, params, structs, depth + 1, span)?
        }
    };
    if wc > MAX_STATE_WORDS {
        return Err(SpecError::InvalidDomain {
            span,
            message: format!(
                "type word size ({wc}) exceeds state word limit ({MAX_STATE_WORDS})"
            ),
        });
    }
    Ok(wc)
}

fn approx_v2_type(ty: &TypeExpr, params: &HashMap<String, u64>) -> Type {
    match ty.strip_grade() {
        TypeExpr::Bool => Type::Bool,
        TypeExpr::Unit => Type::Unit,
        TypeExpr::Bitset { width } => Type::Bitset {
            width: resolve_dim_opt(&width.node, params).unwrap_or(64).clamp(1, 64),
        },
        TypeExpr::ArrayU64 { min_len, max_len } => {
            let mn = resolve_dim_opt(&min_len.node, params).unwrap_or(1);
            let mx = resolve_dim_opt(&max_len.node, params).unwrap_or(mn);
            Type::ArrayU64 {
                min_len: mn,
                max_len: mx,
            }
        }
        _ => Type::U64,
    }
}

pub(super) fn lower_v3_budget_expr(
    expr: &BudgetExprAst,
    params: &HashMap<String, u64>,
    array_lens: &HashMap<String, (u64, u64)>,
) -> Result<BudgetExpr, SpecError> {
    let mut lin_num: u128 = 0;
    let mut lin_den: u128 = 1;
    let mut log_mul: u64 = 0;
    let mut quad_mul: u64 = 0;
    let mut const_val: u64 = 0;

    for term in &expr.terms {
        match &term.node {
            BudgetTerm::Linear { num, den, .. } => {
                if *den == 0 {
                    return Err(SpecError::InvalidDomain {
                        span: term.span,
                        message: "budget denominator must be at least 1".to_string(),
                    });
                }
                add_rat(&mut lin_num, &mut lin_den, *num as u128, *den as u128);
            }
            BudgetTerm::DimLinear { num, den, dim } => {
                if *den == 0 {
                    return Err(SpecError::InvalidDomain {
                        span: term.span,
                        message: "budget denominator must be at least 1".to_string(),
                    });
                }
                match dim {
                    BudgetDim::Param(p) => {
                        let Some(&c) = params.get(&p.node) else {
                            return Err(SpecError::UnboundIdent {
                                span: p.span,
                                name: p.node.clone(),
                            });
                        };
                        let v = ceil_div_u128_exact((*num as u128) * (c as u128), *den as u128);
                        const_val = const_val.saturating_add(v.min(u64::MAX as u128) as u64);
                    }
                    BudgetDim::Len(_) => {
                        add_rat(&mut lin_num, &mut lin_den, *num as u128, *den as u128);
                    }
                }
            }
            BudgetTerm::Quadratic { coeff, .. } => {
                quad_mul = quad_mul.saturating_add(*coeff);
            }
            BudgetTerm::DimQuadratic { coeff, dim1, dim2 } => {
                let v1 = eval_budget_dim_checked(dim1, params, array_lens)?;
                let v2 = eval_budget_dim_checked(dim2, params, array_lens)?;
                if let (Some(c1), Some(c2)) = (v1, v2) {
                    let prod = (*coeff as u128)
                        .saturating_mul(c1 as u128)
                        .saturating_mul(c2 as u128);
                    const_val = const_val.saturating_add(prod.min(u64::MAX as u128) as u64);
                } else {
                    quad_mul = quad_mul.saturating_add(*coeff);
                }
            }
            BudgetTerm::Log2 { coeff, .. } => {
                log_mul = log_mul.saturating_add(*coeff);
            }
            BudgetTerm::DimLog2 { coeff, dim } => match dim {
                BudgetDim::Param(p) => {
                    let Some(&c) = params.get(&p.node) else {
                        return Err(SpecError::UnboundIdent {
                            span: p.span,
                            name: p.node.clone(),
                        });
                    };
                    const_val = const_val.saturating_add(coeff.saturating_mul(nat_log2(c)));
                }
                BudgetDim::Len(_) => {
                    log_mul = log_mul.saturating_add(*coeff);
                }
            },
            BudgetTerm::NLogN {
                num,
                den,
                dim1,
                dim2,
            } => {
                if *den == 0 {
                    return Err(SpecError::InvalidDomain {
                        span: term.span,
                        message: "budget denominator must be at least 1".to_string(),
                    });
                }
                let v1 = eval_budget_dim_checked(dim1, params, array_lens)?;
                let v2 = eval_budget_dim_checked(dim2, params, array_lens)?;
                if let (Some(c1), Some(c2)) = (v1, v2) {
                    let prod = (*num as u128) * (c1 as u128) * (nat_log2(c2) as u128);
                    let folded = ceil_div_u128_exact(prod, *den as u128);
                    const_val = const_val.saturating_add(folded.min(u64::MAX as u128) as u64);
                } else {
                    // Upper-bound n * log2(n) conservatively into quadratic axis for BudgetExpr compatibility.
                    let q = ceil_div_u128_exact(*num as u128, *den as u128).max(1);
                    quad_mul = quad_mul.saturating_add(q.min(u64::MAX as u128) as u64);
                }
            }
            BudgetTerm::Const(c) => {
                const_val = const_val.saturating_add(*c);
            }
        }
    }

    Ok(BudgetExpr {
        lin_num: lin_num.min(u64::MAX as u128) as u64,
        lin_den: lin_den.max(1).min(u64::MAX as u128) as u64,
        log_mul,
        quad_mul,
        const_val,
    }
    .normalize())
}

fn eval_budget_dim_checked(
    dim: &BudgetDim,
    params: &HashMap<String, u64>,
    array_lens: &HashMap<String, (u64, u64)>,
) -> Result<Option<u64>, SpecError> {
    match dim {
        BudgetDim::Param(p) => {
            let Some(&c) = params.get(&p.node) else {
                return Err(SpecError::UnboundIdent {
                    span: p.span,
                    name: p.node.clone(),
                });
            };
            Ok(Some(c))
        }
        BudgetDim::Len(a) => Ok(array_lens
            .get(&a.node)
            .and_then(|&(mn, mx)| (mn == mx).then_some(mn))),
    }
}

fn add_rat(lin_num: &mut u128, lin_den: &mut u128, num: u128, den: u128) {
    if num == 0 {
        return;
    }
    let new_num = (*lin_num)
        .saturating_mul(den)
        .saturating_add(num.saturating_mul(*lin_den));
    let new_den = (*lin_den).saturating_mul(den).max(1);
    let g = gcd_u128(new_num, new_den).max(1);
    *lin_num = new_num / g;
    *lin_den = new_den / g;
}

fn extern_port_to_meta(ep: &ExternPortDecl) -> ExternPortMeta {
    ExternPortMeta {
        name: ep.name.node.clone(),
        effects: ep.effects.iter().map(|e| e.name.node.clone()).collect(),
        events: ep.events.iter().map(|e| e.name.node.clone()).collect(),
        assumptions: ep
            .assumes
            .iter()
            .map(|a| canonical_expr_string(&a.expr.node))
            .collect(),
    }
}

fn apply_inline_v3_budgets(
    budgets: &[BudgetClause],
    params: &HashMap<String, u64>,
    array_lens: &HashMap<String, (u64, u64)>,
    meta: &mut SpecV3Metadata,
    step_budget: &mut BudgetExpr,
    explicit_step_budget: &mut Option<BudgetExprAst>,
    explicit_effect_budget: &mut Option<u64>,
) -> Result<(), SpecError> {
    let mut has_explicit_steps = false;
    for b in budgets {
        match b {
            BudgetClause::Steps { expr, .. } => {
                *step_budget = lower_v3_budget_expr(expr, params, array_lens)?;
                *explicit_step_budget = Some(expr.clone());
                has_explicit_steps = true;
            }
            BudgetClause::DirSteps { expr, .. } => {
                if !has_explicit_steps {
                    *step_budget = lower_v3_budget_expr(expr, params, array_lens)?;
                    *explicit_step_budget = Some(expr.clone());
                }
            }
            BudgetClause::ExpectedSteps { expr, .. } => {
                if !has_explicit_steps {
                    *step_budget = lower_v3_budget_expr(expr, params, array_lens)?;
                }
            }
            BudgetClause::Effects { max_effects, .. } => {
                *explicit_effect_budget = Some(*max_effects);
            }
            BudgetClause::DeltaLen { max_len, .. } => {
                meta.delta_len_budget = Some(*max_len);
            }
            BudgetClause::Queries { max_queries, .. } => {
                meta.queries_budget = Some(*max_queries);
            }
            BudgetClause::ErasedBits {
                max_erased_bits, ..
            } => {
                meta.erased_bits_budget = Some(*max_erased_bits);
            }
        }
    }
    Ok(())
}

fn build_state_fields(
    states: &[StateDecl],
    params: &HashMap<String, u64>,
    ctx: &V3Context<'_>,
    meta: &mut SpecV3Metadata,
    prefix: Option<&str>,
    base_word_offset: usize,
) -> Result<(Vec<StateFieldMeta>, usize), SpecError> {
    let mut fields = Vec::new();
    let mut offset = base_word_offset;
    for st in states {
        let wc = type_word_count(&st.ty.node, params, &ctx.structs, 0, st.span)?.max(1);
        let new_offset = offset.checked_add(wc).ok_or_else(|| SpecError::InvalidDomain {
            span: st.span,
            message: format!("state field '{}' overflows state word budget", st.name.node),
        })?;
        if new_offset > MAX_STATE_WORDS {
            return Err(SpecError::InvalidDomain {
                span: st.span,
                message: format!(
                    "total state words ({new_offset}) exceeds limit ({MAX_STATE_WORDS})"
                ),
            });
        }
        let full_name = match prefix {
            Some(p) => format!("{p}.{}", st.name.node),
            None => st.name.node.clone(),
        };
        if is_secret_type(&st.ty.node, ctx) {
            push_unique(&mut meta.secret_fields, &full_name);
            for w in offset..new_offset {
                meta.secret_word_indices.push(w);
            }
        }
        fields.push(StateFieldMeta {
            name: full_name,
            durability: st.durability,
            offset,
            word_count: wc,
            ty: approx_v2_type(&st.ty.node, params),
            init_words: vec![0; wc],
            has_explicit_init: st.init.is_some(),
        });
        offset = new_offset;
    }
    Ok((fields, offset - base_word_offset))
}

fn build_v3_pure_output(
    spec: &PureSpec,
    deploy: Option<&DeployBlock>,
    ctx: &V3Context<'_>,
    mut meta: SpecV3Metadata,
) -> Result<CheckOutput, SpecError> {
    meta.spec_kind = ExtendedSpecKind::Pure;
    let local_params = extend_params(&ctx.top_params, &spec.params);
    let mut array_bounds = Vec::new();
    let mut input_arrays = Vec::new();
    let mut scalar_names = Vec::new();
    let mut array_lens = HashMap::new();

    for (idx, inp) in spec.inputs.iter().enumerate() {
        if is_secret_type(&inp.ty.node, ctx) {
            push_unique(&mut meta.secret_fields, &inp.name.node);
            meta.secret_word_indices.push(idx);
        }
        if let Some((mn, mx)) = type_len_bounds(&inp.ty.node, &local_params) {
            array_bounds.push((mn, mx));
            input_arrays.push(PureArrayMeta {
                name: inp.name.node.clone(),
                min_len: mn,
                max_len: mx,
            });
            array_lens.insert(inp.name.node.clone(), (mn, mx));
        } else {
            scalar_names.push(inp.name.node.clone());
        }
    }

    let min_n = array_bounds.first().map_or(1, |&(mn, _)| mn);
    let mut budget = DEFAULT_PURE_BUDGET;
    let mut explicit_step_budget = None;
    let mut explicit_effect_budget = None;
    apply_inline_v3_budgets(
        &spec.budgets,
        &local_params,
        &array_lens,
        &mut meta,
        &mut budget,
        &mut explicit_step_budget,
        &mut explicit_effect_budget,
    )?;
    if let Some(d) = deploy {
        let extracted =
            validate_and_extract_deploy_meta(d, &local_params, &array_lens, min_n, &mut meta)?;
        if let Some(s) = extracted.step_budget {
            budget = s;
        }
        if extracted.explicit_step_ast.is_some() {
            explicit_step_budget = extracted.explicit_step_ast;
        }
    }

    let out_first = &spec.outputs[0];
    let out_ty = approx_v2_type(&out_first.ty.node, &local_params);
    let out_is_array = type_len_bounds(&out_first.ty.node, &local_params).is_some();

    Ok(CheckOutput {
        spec_name: spec.name.node.clone(),
        lowered: LoweredSpec::Pure(LoweredPureSpec {
            name: spec.name.node.clone(),
            array_bounds,
            input_arrays,
            scalar_count: scalar_names.len(),
            scalar_names,
            output_name: out_first.name.node.clone(),
            output_type: out_ty,
            out_words: 1,
            out_is_array,
            requires: Vec::new(),
            ensures: Vec::new(),
            tie: spec
                .ties
                .first()
                .map_or(TiePolicy::Any, |t| TiePolicy::from(t.node)),
            budget,
        }),
        explicit_step_budget,
        explicit_effect_budget: None,
        effective_max_hops: None,
        v3_meta: meta,
        lowered_v3: None,
        deploy_budget_v3: None,
    })
}

fn build_v3_relate_output(
    spec: &RelateSpec,
    deploy: Option<&DeployBlock>,
    ctx: &V3Context<'_>,
    mut meta: SpecV3Metadata,
) -> Result<CheckOutput, SpecError> {
    meta.spec_kind = ExtendedSpecKind::Relate;
    let local_params = extend_params(&ctx.top_params, &spec.params);
    let mut array_bounds = Vec::new();
    let mut input_arrays = Vec::new();
    let mut array_lens = HashMap::new();
    if let Some((mn, mx)) = type_len_bounds(&spec.lhs.ty.node, &local_params) {
        array_bounds.push((mn, mx));
        input_arrays.push(PureArrayMeta {
            name: spec.lhs.name.node.clone(),
            min_len: mn,
            max_len: mx,
        });
        array_lens.insert(spec.lhs.name.node.clone(), (mn, mx));
    }
    let min_n = array_bounds.first().map_or(1, |&(mn, _)| mn);
    let mut budget = DEFAULT_PURE_BUDGET;
    let mut explicit_step_budget = None;
    if let Some(d) = deploy {
        let extracted =
            validate_and_extract_deploy_meta(d, &local_params, &array_lens, min_n, &mut meta)?;
        if let Some(s) = extracted.step_budget {
            budget = s;
        }
        explicit_step_budget = extracted.explicit_step_ast;
    }

    Ok(CheckOutput {
        spec_name: spec.name.node.clone(),
        lowered: LoweredSpec::Pure(LoweredPureSpec {
            name: spec.name.node.clone(),
            array_bounds,
            input_arrays,
            scalar_names: Vec::new(),
            scalar_count: 0,
            output_name: spec.rhs.name.node.clone(),
            output_type: approx_v2_type(&spec.rhs.ty.node, &local_params),
            out_words: 1,
            out_is_array: type_len_bounds(&spec.rhs.ty.node, &local_params).is_some(),
            requires: Vec::new(),
            ensures: Vec::new(),
            tie: TiePolicy::Any,
            budget,
        }),
        explicit_step_budget,
        explicit_effect_budget: None,
        effective_max_hops: None,
        v3_meta: meta,
        lowered_v3: None,
        deploy_budget_v3: None,
    })
}

fn build_v3_machine_output(
    spec: &MachineSpec,
    deploy: Option<&DeployBlock>,
    ctx: &V3Context<'_>,
    mut meta: SpecV3Metadata,
) -> Result<CheckOutput, SpecError> {
    meta.spec_kind = ExtendedSpecKind::Machine;
    let local_params = extend_params(&ctx.top_params, &spec.params);
    let (fields, state_word_count) =
        build_state_fields(&spec.states, &local_params, ctx, &mut meta, None, 0)?;
    let effects: Vec<EffectMeta> = spec
        .effects
        .iter()
        .enumerate()
        .map(|(i, e)| EffectMeta {
            name: e.name.node.clone(),
            tag: i as u64,
            arity: e.params.len(),
            param_names: e.params.iter().map(|p| p.name.node.clone()).collect(),
        })
        .collect();
    let handler_metas: Vec<HandlerMeta> = spec
        .handlers
        .iter()
        .enumerate()
        .map(|(i, h)| HandlerMeta {
            name: h.name.node.clone(),
            cmd_id: i as u64,
            arg_count: h.params.len(),
            arg_names: h.params.iter().map(|p| p.name.node.clone()).collect(),
            ok_type: approx_v2_type(&h.ok_type.node, &local_params),
        })
        .collect();

    let empty_arrs = HashMap::new();
    let min_n = (state_word_count as u64).max(1);
    let mut budget = DEFAULT_MACHINE_BUDGET;
    let mut explicit_step_budget = None;
    let mut explicit_effect_budget = None;
    apply_inline_v3_budgets(
        &spec.budgets,
        &local_params,
        &empty_arrs,
        &mut meta,
        &mut budget,
        &mut explicit_step_budget,
        &mut explicit_effect_budget,
    )?;
    if let Some(d) = deploy {
        let extracted =
            validate_and_extract_deploy_meta(d, &local_params, &empty_arrs, min_n, &mut meta)?;
        if let Some(s) = extracted.step_budget {
            budget = s;
        }
        if extracted.explicit_step_ast.is_some() {
            explicit_step_budget = extracted.explicit_step_ast;
        }
        if extracted.effect_budget.is_some() {
            explicit_effect_budget = extracted.effect_budget;
        }
    }
    let max_effects = explicit_effect_budget.unwrap_or(effects.len() as u64);

    Ok(CheckOutput {
        spec_name: spec.name.node.clone(),
        lowered: LoweredSpec::Machine(LoweredMachineSpec {
            name: spec.name.node.clone(),
            fields,
            state_word_count,
            invariants: Vec::new(),
            effects,
            handlers: Vec::new(),
            handler_metas,
            max_effects,
            budget,
        }),
        explicit_step_budget,
        explicit_effect_budget,
        effective_max_hops: None,
        v3_meta: meta,
        lowered_v3: None,
        deploy_budget_v3: None,
    })
}

fn build_v3_stream_output(
    spec: &StreamSpec,
    deploy: Option<&DeployBlock>,
    ctx: &V3Context<'_>,
    mut meta: SpecV3Metadata,
) -> Result<CheckOutput, SpecError> {
    meta.spec_kind = ExtendedSpecKind::Stream;
    let local_params = extend_params(&ctx.top_params, &spec.params);
    let (fields, state_word_count) =
        build_state_fields(&spec.states, &local_params, ctx, &mut meta, None, 0)?;
    let mut array_lens = HashMap::new();
    for inp in &spec.inputs {
        if let Some(b) = type_len_bounds(&inp.ty.node, &local_params) {
            array_lens.insert(inp.name.node.clone(), b);
        }
    }
    let min_n = spec
        .inputs
        .iter()
        .find_map(|i| type_len_bounds(&i.ty.node, &local_params).map(|(mn, _)| mn))
        .unwrap_or(1);
    let mut budget = meta.stream_within_steps.unwrap_or(DEFAULT_MACHINE_BUDGET);
    let mut explicit_step_budget = None;
    let mut explicit_effect_budget = None;
    if let Some(d) = deploy {
        let extracted =
            validate_and_extract_deploy_meta(d, &local_params, &array_lens, min_n, &mut meta)?;
        if let Some(s) = extracted.step_budget {
            budget = s;
        }
        explicit_step_budget = extracted.explicit_step_ast;
        explicit_effect_budget = extracted.effect_budget;
    }

    let chunk_handler = HandlerMeta {
        name: "chunk".to_string(),
        cmd_id: 0,
        arg_count: spec.inputs.len(),
        arg_names: spec.inputs.iter().map(|i| i.name.node.clone()).collect(),
        ok_type: spec
            .outputs
            .first()
            .map_or(Type::Unit, |o| approx_v2_type(&o.ty.node, &local_params)),
    };

    Ok(CheckOutput {
        spec_name: spec.name.node.clone(),
        lowered: LoweredSpec::Machine(LoweredMachineSpec {
            name: spec.name.node.clone(),
            fields,
            state_word_count,
            invariants: Vec::new(),
            effects: Vec::new(),
            handlers: Vec::new(),
            handler_metas: vec![chunk_handler],
            max_effects: explicit_effect_budget.unwrap_or(0),
            budget,
        }),
        explicit_step_budget,
        explicit_effect_budget,
        effective_max_hops: None,
        v3_meta: meta,
        lowered_v3: None,
        deploy_budget_v3: None,
    })
}

fn build_v3_protocol_output(
    proto: &ProtocolBlock,
    deploy: Option<&DeployBlock>,
    ctx: &V3Context<'_>,
    mut meta: SpecV3Metadata,
) -> Result<CheckOutput, SpecError> {
    meta.spec_kind = ExtendedSpecKind::Protocol;
    let local_params = extend_params(&ctx.top_params, &proto.params);
    let (fields, state_word_count) =
        build_state_fields(&proto.states, &local_params, ctx, &mut meta, None, 0)?;
    let effects: Vec<EffectMeta> = proto
        .effects
        .iter()
        .enumerate()
        .map(|(i, e)| EffectMeta {
            name: e.name.node.clone(),
            tag: i as u64,
            arity: e.params.len(),
            param_names: e.params.iter().map(|p| p.name.node.clone()).collect(),
        })
        .collect();
    let handler_metas: Vec<HandlerMeta> = proto
        .steps
        .iter()
        .enumerate()
        .map(|(i, s)| HandlerMeta {
            name: s.name.node.clone(),
            cmd_id: i as u64,
            arg_count: s.params.len(),
            arg_names: s.params.iter().map(|p| p.name.node.clone()).collect(),
            ok_type: approx_v2_type(&s.ok_type.node, &local_params),
        })
        .collect();

    let empty_arrs = HashMap::new();
    let min_n = (state_word_count as u64).max(1);
    let mut budget = DEFAULT_MACHINE_BUDGET;
    let mut explicit_step_budget = None;
    let mut explicit_effect_budget = None;
    if let Some(d) = deploy {
        let extracted =
            validate_and_extract_deploy_meta(d, &local_params, &empty_arrs, min_n, &mut meta)?;
        if let Some(s) = extracted.step_budget {
            budget = s;
        }
        explicit_step_budget = extracted.explicit_step_ast;
        explicit_effect_budget = extracted.effect_budget;
    }

    Ok(CheckOutput {
        spec_name: proto.name.node.clone(),
        lowered: LoweredSpec::Machine(LoweredMachineSpec {
            name: proto.name.node.clone(),
            fields,
            state_word_count,
            invariants: Vec::new(),
            effects,
            handlers: Vec::new(),
            handler_metas,
            max_effects: explicit_effect_budget.unwrap_or(0),
            budget,
        }),
        explicit_step_budget,
        explicit_effect_budget,
        effective_max_hops: None,
        v3_meta: meta,
        lowered_v3: None,
        deploy_budget_v3: None,
    })
}

fn build_v3_crn_output(
    crn: &CrnSpec,
    deploy: Option<&DeployBlock>,
    ctx: &V3Context<'_>,
    mut meta: SpecV3Metadata,
) -> Result<CheckOutput, SpecError> {
    meta.spec_kind = ExtendedSpecKind::Crn;
    let local_params = extend_params(&ctx.top_params, &crn.params);
    let (fields, state_word_count) =
        build_state_fields(&crn.states, &local_params, ctx, &mut meta, None, 0)?;
    let handler_metas: Vec<HandlerMeta> = crn
        .handlers
        .iter()
        .enumerate()
        .map(|(i, h)| HandlerMeta {
            name: h.name.node.clone(),
            cmd_id: i as u64,
            arg_count: h.params.len(),
            arg_names: h.params.iter().map(|p| p.name.node.clone()).collect(),
            ok_type: approx_v2_type(&h.ok_type.node, &local_params),
        })
        .collect();

    let empty_arrs = HashMap::new();
    let min_n = (state_word_count as u64).max(1);
    let mut budget = DEFAULT_MACHINE_BUDGET;
    let mut explicit_step_budget = None;
    let mut explicit_effect_budget = None;
    if let Some(d) = deploy {
        let extracted =
            validate_and_extract_deploy_meta(d, &local_params, &empty_arrs, min_n, &mut meta)?;
        if let Some(s) = extracted.step_budget {
            budget = s;
        }
        explicit_step_budget = extracted.explicit_step_ast;
        explicit_effect_budget = extracted.effect_budget;
    }

    Ok(CheckOutput {
        spec_name: crn.name.node.clone(),
        lowered: LoweredSpec::Machine(LoweredMachineSpec {
            name: crn.name.node.clone(),
            fields,
            state_word_count,
            invariants: Vec::new(),
            effects: Vec::new(),
            handlers: Vec::new(),
            handler_metas,
            max_effects: explicit_effect_budget.unwrap_or(0),
            budget,
        }),
        explicit_step_budget,
        explicit_effect_budget,
        effective_max_hops: None,
        v3_meta: meta,
        lowered_v3: None,
        deploy_budget_v3: None,
    })
}

fn build_v3_compose_output<'a>(
    comp: &'a ComposeSpec,
    machines: &[&'a MachineSpec],
    deploy_map: &HashMap<&'a str, &'a DeployBlock>,
    ctx: &V3Context<'a>,
    mut meta: SpecV3Metadata,
    validated_deploys: &mut HashSet<&'a str>,
) -> Result<CheckOutput, SpecError> {
    meta.spec_kind = if comp.is_async {
        ExtendedSpecKind::AsyncCompose
    } else {
        ExtendedSpecKind::Compose
    };
    let mach_map: HashMap<&str, &MachineSpec> =
        machines.iter().map(|m| (m.name.node.as_str(), *m)).collect();

    // Ensure every spawned machine also references a declared machine.
    for sp in &comp.spawns {
        if !mach_map.contains_key(sp.machine.node.as_str()) {
            return Err(SpecError::InvalidComposition {
                span: sp.machine.span,
                message: format!(
                    "compose '{}' spawns unknown machine '{}'",
                    comp.name.node, sp.machine.node
                ),
            });
        }
    }

    let mut child_aliases = Vec::new();
    let mut child_machine_names = Vec::new();
    let mut children = Vec::new();
    let mut flattened_fields = Vec::new();
    let mut global_offset = 0usize;
    let empty_arrs = HashMap::new();

    for u in &comp.uses {
        let Some(&m) = mach_map.get(u.machine.node.as_str()) else {
            return Err(SpecError::InvalidComposition {
                span: u.machine.span,
                message: format!(
                    "compose '{}' references unknown machine '{}'",
                    comp.name.node, u.machine.node
                ),
            });
        };
        let local_params = extend_params(&ctx.top_params, &m.params);
        let (child_fields, child_wc) = build_state_fields(
            &m.states,
            &local_params,
            ctx,
            &mut meta,
            Some(&u.alias.node),
            global_offset,
        )?;
        flattened_fields.extend(child_fields.clone());
        global_offset = global_offset
            .checked_add(child_wc)
            .ok_or_else(|| SpecError::InvalidDomain {
                span: u.machine.span,
                message: "compose state word count overflows".to_string(),
            })?;
        if global_offset > MAX_STATE_WORDS {
            return Err(SpecError::InvalidDomain {
                span: u.machine.span,
                message: format!(
                    "compose '{}' total state words ({global_offset}) exceeds limit ({MAX_STATE_WORDS})",
                    comp.name.node
                ),
            });
        }

        // H4: Apply child machine's inline budgets AND child deploy block budgets/validations!
        let mut child_budget = DEFAULT_MACHINE_BUDGET;
        let mut child_explicit_steps = None;
        let mut child_explicit_effects = None;
        let mut child_meta = SpecV3Metadata::default();
        apply_inline_v3_budgets(
            &m.budgets,
            &local_params,
            &empty_arrs,
            &mut child_meta,
            &mut child_budget,
            &mut child_explicit_steps,
            &mut child_explicit_effects,
        )?;
        if let Some(&child_deploy) = deploy_map.get(m.name.node.as_str()) {
            let child_min_n = (child_wc as u64).max(1);
            let extracted = validate_and_extract_deploy_meta(
                child_deploy,
                &local_params,
                &empty_arrs,
                child_min_n,
                &mut child_meta,
            )?;
            validated_deploys.insert(m.name.node.as_str());
            if let Some(s) = extracted.step_budget {
                child_budget = s;
            }
            if extracted.effect_budget.is_some() {
                child_explicit_effects = extracted.effect_budget;
            }
        }
        let child_max_effects = child_explicit_effects.unwrap_or(m.effects.len() as u64);

        child_aliases.push(u.alias.node.clone());
        child_machine_names.push(u.machine.node.clone());
        children.push(LoweredMachineSpec {
            name: m.name.node.clone(),
            fields: child_fields,
            state_word_count: child_wc,
            invariants: Vec::new(),
            effects: m
                .effects
                .iter()
                .enumerate()
                .map(|(i, e)| EffectMeta {
                    name: e.name.node.clone(),
                    tag: i as u64,
                    arity: e.params.len(),
                    param_names: e.params.iter().map(|p| p.name.node.clone()).collect(),
                })
                .collect(),
            handlers: Vec::new(),
            handler_metas: m
                .handlers
                .iter()
                .enumerate()
                .map(|(i, h)| HandlerMeta {
                    name: h.name.node.clone(),
                    cmd_id: i as u64,
                    arg_count: h.params.len(),
                    arg_names: h.params.iter().map(|p| p.name.node.clone()).collect(),
                    ok_type: approx_v2_type(&h.ok_type.node, &local_params),
                })
                .collect(),
            max_effects: child_max_effects,
            budget: child_budget,
        });
    }

    let handler_metas: Vec<HandlerMeta> = comp
        .exposed_handlers
        .iter()
        .enumerate()
        .map(|(i, eh)| HandlerMeta {
            name: eh.name.node.clone(),
            cmd_id: i as u64,
            arg_count: eh.params.len(),
            arg_names: eh.params.iter().map(|p| p.name.node.clone()).collect(),
            ok_type: Type::U64,
        })
        .collect();
    let external_effects: Vec<EffectMeta> = comp
        .exposed_effects
        .iter()
        .enumerate()
        .map(|(i, ee)| EffectMeta {
            name: ee
                .external_name
                .as_ref()
                .map_or_else(|| ee.src_effect.node.clone(), |s| s.node.clone()),
            tag: i as u64,
            arity: 0,
            param_names: Vec::new(),
        })
        .collect();

    let effective_max_hops = comp.max_hops.first().map_or(DEFAULT_MAX_HOPS, |m| m.node);
    let min_n = (global_offset as u64).max(1);
    let mut budget = DEFAULT_COMPOSE_BUDGET;
    let mut explicit_step_budget = None;
    let mut explicit_effect_budget = None;

    apply_inline_v3_budgets(
        &comp.budgets,
        &ctx.top_params,
        &empty_arrs,
        &mut meta,
        &mut budget,
        &mut explicit_step_budget,
        &mut explicit_effect_budget,
    )?;
    if let Some(&d) = deploy_map.get(comp.name.node.as_str()) {
        let extracted =
            validate_and_extract_deploy_meta(d, &ctx.top_params, &empty_arrs, min_n, &mut meta)?;
        validated_deploys.insert(comp.name.node.as_str());
        if let Some(s) = extracted.step_budget {
            budget = s;
        }
        if extracted.explicit_step_ast.is_some() {
            explicit_step_budget = extracted.explicit_step_ast;
        }
        if extracted.effect_budget.is_some() {
            explicit_effect_budget = extracted.effect_budget;
        }
    }

    Ok(CheckOutput {
        spec_name: comp.name.node.clone(),
        lowered: LoweredSpec::Compose(LoweredComposeSpec {
            name: comp.name.node.clone(),
            child_aliases,
            child_machine_names,
            child_behavior_ids: Vec::new(),
            children,
            flattened_fields,
            state_word_count: global_offset,
            routes: Vec::new(),
            exposed_handlers: Vec::new(),
            handler_metas,
            exposed_effects: Vec::new(),
            external_effects,
            invariants: Vec::new(),
            max_hops: effective_max_hops,
            max_effects: explicit_effect_budget.unwrap_or(0),
            budget,
        }),
        explicit_step_budget,
        explicit_effect_budget,
        effective_max_hops: Some(effective_max_hops),
        v3_meta: meta,
        lowered_v3: None,
        deploy_budget_v3: None,
    })
}

fn push_unique(list: &mut Vec<String>, item: &str) {
    if !list.iter().any(|x| x == item) {
        list.push(item.to_string());
    }
}
