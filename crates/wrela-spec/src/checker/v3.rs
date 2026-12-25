use std::collections::{HashMap, HashSet};

use crate::ast::{
    BinOp, BudgetClause, BudgetDim, BudgetExprAst, BudgetTerm, ChunkStmt, ComposeSpec, CrnSpec,
    DeadlineClause, DeployBlock, DimExpr, Expr, ExternPortDecl, HandlerStmt, HyperpropertyBlock,
    LValue, LValueSegment, MachineSpec, OnHandler, ParamDecl, ProtocolBlock, PureSpec, RelateSpec,
    ReplyKind, SpecError, SpecFile, Spanned, StateDecl, StreamSpec, StructDecl, TargetClause,
    TopItem, TypeExpr, VocabItem, WithinStepsBound,
};
use crate::token::Span;

use super::{
    BudgetExpr, CheckOutput, DEFAULT_COMPOSE_BUDGET, DEFAULT_MACHINE_BUDGET, DEFAULT_MAX_HOPS,
    DEFAULT_PURE_BUDGET, DeployOptimizeConfig, DeployTelemetryConfig, DeployTopologyConfig,
    EffectMeta, ExtendedSpecKind, ExternPortMeta, HandlerMeta, LoweredComposeSpec,
    LoweredMachineSpec, LoweredPureSpec, LoweredSpec, MAX_BITSET_WIDTH, MAX_EFFECTS,
    MAX_HOPS_LIMIT, PureArrayMeta, SpecV3Metadata, StateFieldMeta, TiePolicy, Type,
    ceil_div_u128_exact, gcd_u128, nat_log2,
};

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

    // Validate deadlines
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
                meta.deadline_ns = Some(duration.to_ns());
            }
            DeadlineClause::Jitter { duration, .. } => {
                meta.jitter_ns = Some(duration.to_ns());
            }
        }
    }

    // Extract telemetry config
    if let Some(ref tel) = deploy.telemetry {
        let retention_secs = tel.retention.map_or(0, |d| d.to_secs());
        let retention_ns = tel.retention.map_or(0, |d| d.to_ns());
        let max_size_bytes = tel.max_size.map_or(0, |s| s.to_bytes());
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
        let mut placements = Vec::with_capacity(topo.placements.len());
        for p in &topo.placements {
            validate_target_clause(&p.target)?;
            placements.push((p.role.node.clone(), p.target.name.node.clone()));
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
    Ok(())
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

    // 1. Collect stratification level, top-level params, structs, linear types, extern ports, vocabs, deploys.
    let mut params: HashMap<String, u64> = HashMap::new();
    let mut struct_map: HashMap<String, &StructDecl> = HashMap::new();
    let mut linear_structs: HashSet<String> = HashSet::new();
    let mut deploy_map: HashMap<&str, &DeployBlock> = HashMap::new();
    let mut seen_stratified = false;
    let mut top_spec_levels: HashMap<String, u64> = HashMap::new();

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
                meta.stratification_level = s.level;
            }
            TopItem::Import(imp) => {
                push_unique(&mut meta.vocab_imports, &imp.name.node);
            }
            TopItem::UseVocab(uv) => {
                push_unique(&mut meta.vocab_imports, &uv.name.node);
            }
            TopItem::Param(p) => {
                validate_type_expr_v3(&p.ty, &params)?;
                if let Some(v) = eval_param_u64(p, &params) {
                    params.insert(p.name.node.clone(), v);
                }
                if let TypeExpr::Spec { level: Some(lvl) } = p.ty.node.strip_grade() {
                    top_spec_levels.insert(p.name.node.clone(), *lvl);
                }
            }
            TopItem::Struct(st) => {
                for f in &st.fields {
                    validate_type_expr_v3(&f.ty, &params)?;
                }
                if st.is_linear {
                    linear_structs.insert(st.name.node.clone());
                    push_unique(&mut meta.linear_types, &st.name.node);
                }
                struct_map.insert(st.name.node.clone(), st);
            }
            TopItem::Enum(en) => {
                for v in &en.variants {
                    for pt in &v.payload_types {
                        validate_type_expr_v3(pt, &params)?;
                    }
                }
            }
            TopItem::Def(d) => {
                for p in &d.params {
                    validate_type_expr_v3(&p.ty, &params)?;
                }
                validate_type_expr_v3(&d.ret_ty, &params)?;
            }
            TopItem::Inductive(ind) => {
                for p in &ind.params {
                    validate_type_expr_v3(&p.ty, &params)?;
                }
            }
            TopItem::ExternPort(ep) => {
                meta.extern_ports.push(extern_port_to_meta(ep));
            }
            TopItem::Vocab(vb) => {
                for vi in &vb.items {
                    match vi {
                        VocabItem::UseVocab(uv) => {
                            push_unique(&mut meta.vocab_imports, &uv.name.node);
                        }
                        VocabItem::Param(p) => {
                            validate_type_expr_v3(&p.ty, &params)?;
                            if let Some(v) = eval_param_u64(p, &params) {
                                params.insert(p.name.node.clone(), v);
                            }
                        }
                        VocabItem::Struct(st) => {
                            for f in &st.fields {
                                validate_type_expr_v3(&f.ty, &params)?;
                            }
                            if st.is_linear {
                                linear_structs.insert(st.name.node.clone());
                                push_unique(&mut meta.linear_types, &st.name.node);
                            }
                            struct_map.insert(st.name.node.clone(), st);
                        }
                        VocabItem::Enum(en) => {
                            for v in &en.variants {
                                for pt in &v.payload_types {
                                    validate_type_expr_v3(pt, &params)?;
                                }
                            }
                        }
                        VocabItem::Def(d) => {
                            for p in &d.params {
                                validate_type_expr_v3(&p.ty, &params)?;
                            }
                            validate_type_expr_v3(&d.ret_ty, &params)?;
                        }
                        VocabItem::Inductive(ind) => {
                            for p in &ind.params {
                                validate_type_expr_v3(&p.ty, &params)?;
                            }
                        }
                        VocabItem::ExternPort(ep) => {
                            meta.extern_ports.push(extern_port_to_meta(ep));
                        }
                        VocabItem::Assume(_) | VocabItem::Invariant(_) | VocabItem::Label(_) => {}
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
            TopItem::Hyperproperty(_) => {
                meta.has_hyperproperty = true;
            }
            _ => {}
        }
    }

    // 2. Validate every behavioral block in the file (linearity, secrecy, productivity, stratification).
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
                validate_pure_v3(
                    p,
                    &params,
                    &linear_structs,
                    meta.stratification_level,
                    &top_spec_levels,
                    &mut meta,
                )?;
                pures.push(p);
            }
            TopItem::Machine(m) => {
                validate_machine_v3(
                    m,
                    &params,
                    &linear_structs,
                    meta.stratification_level,
                    &top_spec_levels,
                    &mut meta,
                )?;
                machines.push(m);
            }
            TopItem::Stream(s) => {
                validate_stream_v3(
                    s,
                    &params,
                    &linear_structs,
                    meta.stratification_level,
                    &top_spec_levels,
                    &mut meta,
                )?;
                streams.push(s);
            }
            TopItem::Relate(r) => {
                validate_relate_v3(r, &params, &mut meta)?;
                relates.push(r);
            }
            TopItem::Protocol(pr) => {
                validate_protocol_v3(
                    pr,
                    &params,
                    &linear_structs,
                    meta.stratification_level,
                    &top_spec_levels,
                    &mut meta,
                )?;
                protocols.push(pr);
            }
            TopItem::Compose(c) => {
                validate_compose_v3(c, &params, &mut meta)?;
                composes.push(c);
            }
            TopItem::Crn(crn) => {
                validate_crn_v3(
                    crn,
                    &params,
                    &linear_structs,
                    meta.stratification_level,
                    &top_spec_levels,
                    &mut meta,
                )?;
                crns.push(crn);
            }
            TopItem::Hyperproperty(hp) => {
                meta.has_hyperproperty = true;
                hyperprops.push(hp);
            }
            TopItem::Vocab(vb) => {
                vocab_names.push(vb.name.node.as_str());
            }
            _ => {}
        }
    }

    // Validate deploy targets reference a declared item in this file.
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

    // 3. Pick primary item deterministically from behavioral items ONLY (strictly independent
    //    of `deploy` blocks so removing/editing `deploy` can never perturb `BehaviorId`),
    //    and construct compatible LoweredSpec + SpecV3Metadata.
    if let Some(&comp) = composes.first() {
        return build_v3_compose_output(comp, &machines, &deploy_map, &params, &struct_map, meta);
    }

    if let Some(&m) = machines.first() {
        let deploy = deploy_map.get(m.name.node.as_str()).copied();
        return build_v3_machine_output(m, deploy, &params, &struct_map, meta);
    }
    if let Some(&s) = streams.first() {
        let deploy = deploy_map.get(s.name.node.as_str()).copied();
        return build_v3_stream_output(s, deploy, &params, &struct_map, meta);
    }
    if let Some(&pr) = protocols.first() {
        let deploy = deploy_map.get(pr.name.node.as_str()).copied();
        return build_v3_protocol_output(pr, deploy, &params, &struct_map, meta);
    }
    if let Some(&crn) = crns.first() {
        let deploy = deploy_map.get(crn.name.node.as_str()).copied();
        return build_v3_crn_output(crn, deploy, &params, &struct_map, meta);
    }
    if let Some(&r) = relates.first() {
        let deploy = deploy_map.get(r.name.node.as_str()).copied();
        return build_v3_relate_output(r, deploy, &params, meta);
    }
    if let Some(&p) = pures.first() {
        let deploy = deploy_map.get(p.name.node.as_str()).copied();
        return build_v3_pure_output(p, deploy, &params, meta);
    }
    if let Some(&vname) = vocab_names.first() {
        meta.spec_kind = ExtendedSpecKind::Vocab;
        return Ok(CheckOutput {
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
        });
    }

    Err(SpecError::VacuousSpec {
        span: Span::new(1, 1, 0, 0),
        message: "file contains no specification, machine, stream, relate, protocol, compose, crn, or vocab block".to_string(),
    })
}

// ---------------------------------------------------------------------------
// Per-construct v3/v4/v5 validators
// ---------------------------------------------------------------------------

fn validate_pure_v3(
    spec: &PureSpec,
    top_params: &HashMap<String, u64>,
    linear_structs: &HashSet<String>,
    file_level: u64,
    top_spec_levels: &HashMap<String, u64>,
    meta: &mut SpecV3Metadata,
) -> Result<(), SpecError> {
    let mut local_params = top_params.clone();
    let mut spec_levels = top_spec_levels.clone();
    for uv in &spec.vocab_uses {
        push_unique(&mut meta.vocab_imports, &uv.name.node);
    }
    for p in &spec.params {
        validate_type_expr_v3(&p.ty, &local_params)?;
        if let Some(v) = eval_param_u64(p, &local_params) {
            local_params.insert(p.name.node.clone(), v);
        }
        if let TypeExpr::Spec { level: Some(lvl) } = p.ty.node.strip_grade() {
            spec_levels.insert(p.name.node.clone(), *lvl);
        }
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

    let mut linear_inputs: HashMap<String, Span> = HashMap::new();
    let mut linear_outputs: HashSet<String> = HashSet::new();
    let mut u64_vars: HashSet<String> = HashSet::new();

    for inp in &spec.inputs {
        validate_type_expr_v3(&inp.ty, &local_params)?;
        if is_linear_type(&inp.ty.node, linear_structs) {
            linear_inputs.insert(inp.name.node.clone(), inp.span);
            if let TypeExpr::Named(n) = inp.ty.node.strip_grade() {
                push_unique(&mut meta.linear_types, n);
            }
        }
        if matches!(inp.ty.node.strip_grade(), TypeExpr::U64) {
            u64_vars.insert(inp.name.node.clone());
        }
        if let TypeExpr::Spec { level: Some(lvl) } = inp.ty.node.strip_grade() {
            spec_levels.insert(inp.name.node.clone(), *lvl);
        }
    }
    for out in &spec.outputs {
        validate_type_expr_v3(&out.ty, &local_params)?;
        if is_linear_type(&out.ty.node, linear_structs) {
            linear_outputs.insert(out.name.node.clone());
            if let TypeExpr::Named(n) = out.ty.node.strip_grade() {
                push_unique(&mut meta.linear_types, n);
            }
        }
        if matches!(out.ty.node.strip_grade(), TypeExpr::U64) {
            u64_vars.insert(out.name.node.clone());
        }
    }

    if !spec.hypers.is_empty() {
        meta.has_hyperproperty = true;
    }

    // Check stratification on all require/ensure expressions.
    for req in &spec.requires {
        check_stratification_expr(req, file_level, &spec_levels)?;
    }
    for ens in &spec.ensures {
        check_stratification_expr(ens, file_level, &spec_levels)?;
        check_unsigned_lt_zero(ens, &u64_vars)?;
    }

    // Enforce Core #3 linearity on pure specs: reject cloning a linear input into >= 2 distinct outputs.
    if !linear_inputs.is_empty() {
        let mut bound_outputs: HashMap<String, Vec<(String, Span)>> = HashMap::new();
        for ens in &spec.ensures {
            collect_linear_output_bindings(ens, &linear_inputs, &linear_outputs, &mut bound_outputs);
        }
        for (lin_in, targets) in bound_outputs {
            let mut distinct: HashSet<&str> = HashSet::new();
            for (out_name, span) in &targets {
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
    }

    // Validate inline budgets if present.
    for b in &spec.budgets {
        validate_inline_budget_v3(b, &local_params)?;
    }

    Ok(())
}

fn validate_machine_v3(
    spec: &MachineSpec,
    top_params: &HashMap<String, u64>,
    linear_structs: &HashSet<String>,
    file_level: u64,
    top_spec_levels: &HashMap<String, u64>,
    meta: &mut SpecV3Metadata,
) -> Result<(), SpecError> {
    let mut local_params = top_params.clone();
    let mut spec_levels = top_spec_levels.clone();
    for uv in &spec.vocab_uses {
        push_unique(&mut meta.vocab_imports, &uv.name.node);
    }
    for p in &spec.params {
        validate_type_expr_v3(&p.ty, &local_params)?;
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
        validate_type_expr_v3(&st.ty, &local_params)?;
        if st.ty.node.is_secret() {
            secret_states.insert(st.name.node.clone());
        }
    }

    let mut effect_param_secrecy: HashMap<String, Vec<bool>> = HashMap::new();
    for eff in &spec.effects {
        let mut secs = Vec::with_capacity(eff.params.len());
        for p in &eff.params {
            validate_type_expr_v3(&p.ty, &local_params)?;
            secs.push(p.ty.node.is_secret());
            if is_linear_type(&p.ty.node, linear_structs)
                && let TypeExpr::Named(n) = p.ty.node.strip_grade()
            {
                push_unique(&mut meta.linear_types, n);
            }
        }
        effect_param_secrecy.insert(eff.name.node.clone(), secs);
    }

    for ep in &spec.extern_ports {
        meta.extern_ports.push(extern_port_to_meta(ep));
    }
    if !spec.assumes.is_empty() {
        meta.extern_ports.push(ExternPortMeta {
            name: format!("{}_assumptions", spec.name.node),
            effects: Vec::new(),
            events: Vec::new(),
            assumptions: spec
                .assumes
                .iter()
                .map(|a| {
                    a.label
                        .as_ref()
                        .map_or_else(|| canonical_expr_key(&a.expr.node), |l| l.node.clone())
                })
                .collect(),
        });
    }
    if !spec.odes.is_empty() {
        meta.has_ode = true;
    }
    if let Some(rec) = spec.recovers.first() {
        if rec.steps == 0 {
            return Err(SpecError::InvalidDomain {
                span: rec.span,
                message: "recover within steps must be at least 1".to_string(),
            });
        }
        meta.recover_steps = Some(rec.steps);
    }
    if !spec.hypers.is_empty() {
        meta.has_hyperproperty = true;
    }

    for inv in &spec.invariants {
        check_stratification_expr(inv, file_level, &spec_levels)?;
    }

    for h in &spec.handlers {
        validate_handler_v3(
            h,
            &local_params,
            linear_structs,
            &secret_states,
            &effect_param_secrecy,
            file_level,
            &spec_levels,
            meta,
        )?;
    }

    for b in &spec.budgets {
        validate_inline_budget_v3(b, &local_params)?;
    }

    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn validate_handler_v3(
    handler: &OnHandler,
    params: &HashMap<String, u64>,
    linear_structs: &HashSet<String>,
    secret_states: &HashSet<String>,
    effect_param_secrecy: &HashMap<String, Vec<bool>>,
    file_level: u64,
    spec_levels: &HashMap<String, u64>,
    meta: &mut SpecV3Metadata,
) -> Result<(), SpecError> {
    validate_type_expr_v3(&handler.ok_type, params)?;
    if is_linear_type(&handler.ok_type.node, linear_structs)
        && let TypeExpr::Named(n) = handler.ok_type.node.strip_grade()
    {
        push_unique(&mut meta.linear_types, n);
    }

    let mut linear_env: HashMap<String, LinearUsage> = HashMap::new();
    let mut secret_vars: HashSet<String> = secret_states.clone();
    let mut local_spec_levels = spec_levels.clone();

    for p in &handler.params {
        validate_type_expr_v3(&p.ty, params)?;
        if is_linear_type(&p.ty.node, linear_structs) {
            linear_env.insert(
                p.name.node.clone(),
                LinearUsage {
                    whole_moves: 0,
                    destructured: false,
                    span: p.span,
                },
            );
            if let TypeExpr::Named(n) = p.ty.node.strip_grade() {
                push_unique(&mut meta.linear_types, n);
            }
        }
        if p.ty.node.is_secret() {
            secret_vars.insert(p.name.node.clone());
        }
        if let TypeExpr::Spec { level: Some(lvl) } = p.ty.node.strip_grade() {
            local_spec_levels.insert(p.name.node.clone(), *lvl);
        }
    }

    // Track persist_barrier presence & check stratification inside handler body.
    scan_handler_meta_and_strat(&handler.body, file_level, &local_spec_levels, meta)?;

    // Check linearity along every accepting path.
    if !linear_env.is_empty() {
        let mut paths = vec![linear_env];
        check_linearity_stmts(&handler.body, &mut paths)?;
        for open_path in paths {
            verify_all_linear_consumed(&open_path)?;
        }
    }

    // Check secrecy taint propagation and undeclassified leaks along every path.
    if !secret_vars.is_empty() {
        let declassified: HashSet<String> = HashSet::new();
        let ok_is_secret = handler.ok_type.node.is_secret();
        check_secrecy_stmts(
            &handler.body,
            secret_states,
            effect_param_secrecy,
            ok_is_secret,
            &mut secret_vars,
            &mut declassified.clone(),
        )?;
    }

    Ok(())
}

fn validate_stream_v3(
    spec: &StreamSpec,
    top_params: &HashMap<String, u64>,
    linear_structs: &HashSet<String>,
    file_level: u64,
    top_spec_levels: &HashMap<String, u64>,
    meta: &mut SpecV3Metadata,
) -> Result<(), SpecError> {
    let mut local_params = top_params.clone();
    for uv in &spec.vocab_uses {
        push_unique(&mut meta.vocab_imports, &uv.name.node);
    }
    for p in &spec.params {
        validate_type_expr_v3(&p.ty, &local_params)?;
        if let Some(v) = eval_param_u64(p, &local_params) {
            local_params.insert(p.name.node.clone(), v);
        }
    }

    let mut array_lens: HashMap<String, (u64, u64)> = HashMap::new();
    for st in &spec.states {
        validate_type_expr_v3(&st.ty, &local_params)?;
        if let Some(bounds) = type_len_bounds(&st.ty.node, &local_params) {
            array_lens.insert(st.name.node.clone(), bounds);
        }
    }
    for inp in &spec.inputs {
        validate_type_expr_v3(&inp.ty, &local_params)?;
        if let Some(bounds) = type_len_bounds(&inp.ty.node, &local_params) {
            array_lens.insert(inp.name.node.clone(), bounds);
        }
        if is_linear_type(&inp.ty.node, linear_structs)
            && let TypeExpr::Named(n) = inp.ty.node.strip_grade()
        {
            push_unique(&mut meta.linear_types, n);
        }
    }
    for out in &spec.outputs {
        validate_type_expr_v3(&out.ty, &local_params)?;
    }

    // Core #1 productivity enforcement: MUST declare finite, strictly positive `within B steps`!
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
        .unwrap_or(1)
        .max(1);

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

    for inv in &spec.invariants {
        check_stratification_expr(inv, file_level, top_spec_levels)?;
    }
    if let Some(ref chunk) = spec.chunk {
        for stmt in &chunk.body {
            match stmt {
                ChunkStmt::Require(e) | ChunkStmt::Ensure(e) => {
                    check_stratification_expr(e, file_level, top_spec_levels)?;
                }
                ChunkStmt::Let { value, .. }
                | ChunkStmt::Next { value, .. }
                | ChunkStmt::Reply { value, .. } => {
                    check_stratification_expr(value, file_level, top_spec_levels)?;
                }
                ChunkStmt::Emit { args, .. } => {
                    for a in args {
                        check_stratification_expr(a, file_level, top_spec_levels)?;
                    }
                }
                ChunkStmt::Label(_) => {}
            }
        }
    }

    Ok(())
}

fn validate_relate_v3(
    spec: &RelateSpec,
    top_params: &HashMap<String, u64>,
    meta: &mut SpecV3Metadata,
) -> Result<(), SpecError> {
    let mut local_params = top_params.clone();
    for uv in &spec.vocab_uses {
        push_unique(&mut meta.vocab_imports, &uv.name.node);
    }
    for p in &spec.params {
        validate_type_expr_v3(&p.ty, &local_params)?;
        if let Some(v) = eval_param_u64(p, &local_params) {
            local_params.insert(p.name.node.clone(), v);
        }
    }
    validate_type_expr_v3(&spec.lhs.ty, &local_params)?;
    validate_type_expr_v3(&spec.rhs.ty, &local_params)?;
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
    Ok(())
}

fn validate_protocol_v3(
    proto: &ProtocolBlock,
    top_params: &HashMap<String, u64>,
    linear_structs: &HashSet<String>,
    file_level: u64,
    top_spec_levels: &HashMap<String, u64>,
    meta: &mut SpecV3Metadata,
) -> Result<(), SpecError> {
    let mut local_params = top_params.clone();
    for uv in &proto.vocab_uses {
        push_unique(&mut meta.vocab_imports, &uv.name.node);
    }
    for p in &proto.params {
        validate_type_expr_v3(&p.ty, &local_params)?;
        if let Some(v) = eval_param_u64(p, &local_params) {
            local_params.insert(p.name.node.clone(), v);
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
        validate_type_expr_v3(&st.ty, &local_params)?;
        if st.ty.node.is_secret() {
            secret_states.insert(st.name.node.clone());
        }
    }
    let mut effect_param_secrecy: HashMap<String, Vec<bool>> = HashMap::new();
    for eff in &proto.effects {
        let mut secs = Vec::with_capacity(eff.params.len());
        for p in &eff.params {
            validate_type_expr_v3(&p.ty, &local_params)?;
            secs.push(p.ty.node.is_secret());
        }
        effect_param_secrecy.insert(eff.name.node.clone(), secs);
    }
    if !proto.hypers.is_empty() {
        meta.has_hyperproperty = true;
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
        let synth_handler = OnHandler {
            name: step.name.clone(),
            params: step.params.clone(),
            ok_type: step.ok_type.clone(),
            body: step.body.clone(),
            span: step.span,
        };
        validate_handler_v3(
            &synth_handler,
            &local_params,
            linear_structs,
            &secret_states,
            &effect_param_secrecy,
            file_level,
            top_spec_levels,
            meta,
        )?;
    }
    Ok(())
}

fn validate_compose_v3(
    comp: &ComposeSpec,
    top_params: &HashMap<String, u64>,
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
        validate_type_expr_v3(&ch.elem_ty, top_params)?;
    }
    for nch in &comp.new_channels {
        validate_type_expr_v3(&nch.elem_ty, top_params)?;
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
    if !comp.hypers.is_empty() {
        meta.has_hyperproperty = true;
    }
    for b in &comp.budgets {
        validate_inline_budget_v3(b, top_params)?;
    }
    Ok(())
}

fn validate_crn_v3(
    crn: &CrnSpec,
    top_params: &HashMap<String, u64>,
    linear_structs: &HashSet<String>,
    file_level: u64,
    top_spec_levels: &HashMap<String, u64>,
    meta: &mut SpecV3Metadata,
) -> Result<(), SpecError> {
    let mut local_params = top_params.clone();
    for uv in &crn.vocab_uses {
        push_unique(&mut meta.vocab_imports, &uv.name.node);
    }
    for p in &crn.params {
        validate_type_expr_v3(&p.ty, &local_params)?;
        if let Some(v) = eval_param_u64(p, &local_params) {
            local_params.insert(p.name.node.clone(), v);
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
        validate_type_expr_v3(&st.ty, &local_params)?;
        if st.ty.node.is_secret() {
            secret_states.insert(st.name.node.clone());
        }
    }
    let empty_eff = HashMap::new();
    for h in &crn.handlers {
        validate_handler_v3(
            h,
            &local_params,
            linear_structs,
            &secret_states,
            &empty_eff,
            file_level,
            top_spec_levels,
            meta,
        )?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Core #3 Linearity Checker (Handlers + Pure Specs)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct LinearUsage {
    whole_moves: usize,
    destructured: bool,
    span: Span,
}

fn is_linear_type(ty: &TypeExpr, linear_structs: &HashSet<String>) -> bool {
    if ty.is_linear() {
        return true;
    }
    match ty.strip_grade() {
        TypeExpr::Named(name) => linear_structs.contains(name),
        _ => false,
    }
}

fn verify_all_linear_consumed(env: &HashMap<String, LinearUsage>) -> Result<(), SpecError> {
    let mut names: Vec<&String> = env.keys().collect();
    names.sort();
    for name in names {
        let u = &env[name];
        if u.whole_moves > 1 {
            return Err(SpecError::LinearDoubleUse {
                span: u.span,
                name: name.clone(),
                message: format!(
                    "linear variable '{name}' was moved {} times (must be used exactly once)",
                    u.whole_moves
                ),
            });
        }
        if u.whole_moves == 0 && !u.destructured {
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

fn check_linearity_stmts(
    stmts: &[HandlerStmt],
    paths: &mut Vec<HashMap<String, LinearUsage>>,
) -> Result<(), SpecError> {
    for stmt in stmts {
        if paths.is_empty() {
            break;
        }
        match stmt {
            HandlerStmt::Require(e) | HandlerStmt::Ensure(e) => {
                // Read-only guard: verify no already-moved linear variable is referenced.
                for env in paths.iter() {
                    check_no_use_after_move(e, env)?;
                }
            }
            HandlerStmt::Let { name, value, span } => {
                for env in paths.iter_mut() {
                    if let Expr::Var(v) = &value.node
                        && env.contains_key(v)
                    {
                        consume_linear_whole(v, value.span, env)?;
                        env.insert(
                            name.node.clone(),
                            LinearUsage {
                                whole_moves: 0,
                                destructured: false,
                                span: *span,
                            },
                        );
                    } else {
                        scan_expr_linearity(value, env)?;
                    }
                }
            }
            HandlerStmt::Pick { lo, hi, pred, .. } => {
                for env in paths.iter() {
                    check_no_use_after_move(lo, env)?;
                    check_no_use_after_move(hi, env)?;
                    check_no_use_after_move(pred, env)?;
                }
            }
            HandlerStmt::Declassify { expr, when_cond, .. } => {
                for env in paths.iter() {
                    check_no_use_after_move(expr, env)?;
                    if let Some(w) = when_cond {
                        check_no_use_after_move(w, env)?;
                    }
                }
            }
            HandlerStmt::PersistBarrier { .. } | HandlerStmt::Label(_) => {}
            HandlerStmt::Next { target, value, .. } => {
                for env in paths.iter_mut() {
                    scan_lvalue_linearity(target, env)?;
                    scan_expr_linearity(value, env)?;
                }
            }
            HandlerStmt::Emit { args, .. } => {
                for env in paths.iter_mut() {
                    for arg in args {
                        scan_expr_linearity(arg, env)?;
                    }
                }
            }
            HandlerStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                for env in paths.iter() {
                    check_no_use_after_move(cond, env)?;
                }
                let mut next_paths = Vec::new();
                for env in paths.drain(..) {
                    let mut then_paths = vec![env.clone()];
                    check_linearity_stmts(then_body, &mut then_paths)?;
                    next_paths.extend(then_paths);

                    if let Some(eb) = else_body {
                        let mut else_paths = vec![env];
                        check_linearity_stmts(eb, &mut else_paths)?;
                        next_paths.extend(else_paths);
                    } else {
                        next_paths.push(env);
                    }
                }
                *paths = next_paths;
            }
            HandlerStmt::Reply { kind, .. } => {
                match kind {
                    ReplyKind::Reject => {
                        // Atomic rollback restores linear ownership; this path terminates cleanly.
                        paths.clear();
                    }
                    ReplyKind::Ok(expr) => {
                        for env in paths.iter_mut() {
                            scan_expr_linearity(expr, env)?;
                            verify_all_linear_consumed(env)?;
                        }
                        paths.clear();
                    }
                }
            }
        }
    }
    Ok(())
}

fn consume_linear_whole(
    var: &str,
    span: Span,
    env: &mut HashMap<String, LinearUsage>,
) -> Result<(), SpecError> {
    if let Some(u) = env.get_mut(var) {
        u.whole_moves += 1;
        if u.whole_moves > 1 {
            return Err(SpecError::LinearDoubleUse {
                span,
                name: var.to_string(),
                message: format!(
                    "linear variable '{var}' was already moved and cannot be consumed a second time"
                ),
            });
        }
    }
    Ok(())
}

fn check_no_use_after_move(
    expr: &Spanned<Expr>,
    env: &HashMap<String, LinearUsage>,
) -> Result<(), SpecError> {
    match &expr.node {
        Expr::Var(v) => {
            if let Some(u) = env.get(v)
                && u.whole_moves >= 1
            {
                return Err(SpecError::LinearDoubleUse {
                    span: expr.span,
                    name: v.clone(),
                    message: format!("linear variable '{v}' used after being moved"),
                });
            }
            Ok(())
        }
        Expr::FieldAccess { alias, .. } | Expr::OldField { alias, .. } => {
            if let Some(u) = env.get(&alias.node)
                && u.whole_moves >= 1
            {
                return Err(SpecError::LinearDoubleUse {
                    span: expr.span,
                    name: alias.node.clone(),
                    message: format!(
                        "linear variable '{}' accessed after being moved",
                        alias.node
                    ),
                });
            }
            Ok(())
        }
        _ => visit_child_exprs(&expr.node, &mut |child| check_no_use_after_move(child, env)),
    }
}

fn scan_lvalue_linearity(
    lv: &LValue,
    env: &mut HashMap<String, LinearUsage>,
) -> Result<(), SpecError> {
    match lv {
        LValue::Var(_) => Ok(()),
        LValue::Index { index, .. } => scan_expr_linearity(index, env),
        LValue::Chain { segments, .. } => {
            for seg in segments {
                if let LValueSegment::Index(idx) = seg {
                    scan_expr_linearity(idx, env)?;
                }
            }
            Ok(())
        }
    }
}

fn scan_expr_linearity(
    expr: &Spanned<Expr>,
    env: &mut HashMap<String, LinearUsage>,
) -> Result<(), SpecError> {
    match &expr.node {
        Expr::Var(v) => {
            if env.contains_key(v) {
                consume_linear_whole(v, expr.span, env)?;
            }
            Ok(())
        }
        Expr::FieldAccess { alias, .. } => {
            if let Some(u) = env.get_mut(&alias.node) {
                if u.whole_moves >= 1 {
                    return Err(SpecError::LinearDoubleUse {
                        span: expr.span,
                        name: alias.node.clone(),
                        message: format!(
                            "linear variable '{}' accessed after being moved",
                            alias.node
                        ),
                    });
                }
                u.destructured = true;
            }
            Ok(())
        }
        Expr::FieldIndex { alias, index, .. } => {
            if let Some(u) = env.get_mut(&alias.node) {
                if u.whole_moves >= 1 {
                    return Err(SpecError::LinearDoubleUse {
                        span: expr.span,
                        name: alias.node.clone(),
                        message: format!(
                            "linear variable '{}' accessed after being moved",
                            alias.node
                        ),
                    });
                }
                u.destructured = true;
            }
            scan_expr_linearity(index, env)
        }
        Expr::StructLit { fields, .. } => {
            for (_, val) in fields {
                scan_expr_linearity(val, env)?;
            }
            Ok(())
        }
        Expr::Call { args, .. } | Expr::EnumVariant { args, .. } => {
            for a in args {
                scan_expr_linearity(a, env)?;
            }
            Ok(())
        }
        _ => visit_child_exprs(&expr.node, &mut |child| scan_expr_linearity(child, env)),
    }
}

fn collect_linear_output_bindings(
    expr: &Spanned<Expr>,
    linear_inputs: &HashMap<String, Span>,
    linear_outputs: &HashSet<String>,
    out: &mut HashMap<String, Vec<(String, Span)>>,
) {
    match &expr.node {
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => {
            collect_linear_output_bindings(lhs, linear_inputs, linear_outputs, out);
            collect_linear_output_bindings(rhs, linear_inputs, linear_outputs, out);
        }
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            if let (Expr::Var(l), Expr::Var(r)) = (&lhs.node, &rhs.node) {
                if linear_outputs.contains(l) && linear_inputs.contains_key(r) {
                    out.entry(r.clone()).or_default().push((l.clone(), expr.span));
                } else if linear_outputs.contains(r) && linear_inputs.contains_key(l) {
                    out.entry(l.clone()).or_default().push((r.clone(), expr.span));
                }
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Core #3 Secrecy Taint Checker
// ---------------------------------------------------------------------------

fn check_secrecy_stmts(
    stmts: &[HandlerStmt],
    secret_states: &HashSet<String>,
    effect_param_secrecy: &HashMap<String, Vec<bool>>,
    ok_is_secret: bool,
    secret_vars: &mut HashSet<String>,
    declassified: &mut HashSet<String>,
) -> Result<(), SpecError> {
    for stmt in stmts {
        match stmt {
            HandlerStmt::Require(e) => {
                if is_expr_secret(&e.node, secret_vars, declassified) {
                    return Err(SpecError::SecretLeakViolation {
                        span: e.span,
                        message: "branching/guarding 'require' on undeclassified secret value"
                            .to_string(),
                    });
                }
            }
            HandlerStmt::Ensure(_) | HandlerStmt::PersistBarrier { .. } | HandlerStmt::Label(_) => {}
            HandlerStmt::Let { name, value, .. } => {
                if is_expr_secret(&value.node, secret_vars, declassified) {
                    secret_vars.insert(name.node.clone());
                } else {
                    secret_vars.remove(&name.node);
                }
            }
            HandlerStmt::Pick { lo, hi, pred, .. } => {
                if is_expr_secret(&lo.node, secret_vars, declassified)
                    || is_expr_secret(&hi.node, secret_vars, declassified)
                    || is_expr_secret(&pred.node, secret_vars, declassified)
                {
                    return Err(SpecError::SecretLeakViolation {
                        span: pred.span,
                        message: "'pick' condition depends on undeclassified secret value"
                            .to_string(),
                    });
                }
            }
            HandlerStmt::Declassify { expr, .. } => {
                declassified.insert(canonical_expr_key(&expr.node));
                if let Expr::Var(v) = &expr.node {
                    secret_vars.remove(v);
                }
            }
            HandlerStmt::Next {
                target,
                value,
                span,
            } => {
                let target_name = &target.base_ident().node;
                if !secret_states.contains(target_name)
                    && is_expr_secret(&value.node, secret_vars, declassified)
                {
                    return Err(SpecError::SecretLeakViolation {
                        span: *span,
                        message: format!(
                            "assignment to public state '{target_name}' depends on undeclassified secret value"
                        ),
                    });
                }
            }
            HandlerStmt::Emit { port, args, .. } => {
                let param_secs = effect_param_secrecy.get(&port.node);
                for (i, arg) in args.iter().enumerate() {
                    let arg_allows_secret =
                        param_secs.and_then(|v| v.get(i).copied()).unwrap_or(false);
                    if !arg_allows_secret && is_expr_secret(&arg.node, secret_vars, declassified) {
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
                if is_expr_secret(&cond.node, secret_vars, declassified) {
                    return Err(SpecError::SecretLeakViolation {
                        span: cond.span,
                        message: "'if' branch condition depends on undeclassified secret value"
                            .to_string(),
                    });
                }
                let mut then_sec = secret_vars.clone();
                let mut then_dec = declassified.clone();
                check_secrecy_stmts(
                    then_body,
                    secret_states,
                    effect_param_secrecy,
                    ok_is_secret,
                    &mut then_sec,
                    &mut then_dec,
                )?;
                if let Some(eb) = else_body {
                    let mut else_sec = secret_vars.clone();
                    let mut else_dec = declassified.clone();
                    check_secrecy_stmts(
                        eb,
                        secret_states,
                        effect_param_secrecy,
                        ok_is_secret,
                        &mut else_sec,
                        &mut else_dec,
                    )?;
                }
            }
            HandlerStmt::Reply { kind, span } => {
                if let ReplyKind::Ok(expr) = kind
                    && !ok_is_secret
                    && is_expr_secret(&expr.node, secret_vars, declassified)
                {
                    return Err(SpecError::SecretLeakViolation {
                        span: *span,
                        message: "public 'reply ok(...)' leaks undeclassified secret value"
                            .to_string(),
                    });
                }
            }
        }
    }
    Ok(())
}

fn is_expr_secret(
    expr: &Expr,
    secret_vars: &HashSet<String>,
    declassified: &HashSet<String>,
) -> bool {
    if declassified.contains(&canonical_expr_key(expr)) {
        return false;
    }
    match expr {
        Expr::Var(v) => secret_vars.contains(v),
        Expr::FieldAccess { alias, .. } | Expr::OldField { alias, .. } | Expr::SumField { alias, .. } => {
            secret_vars.contains(&alias.node)
        }
        Expr::Index { array, index } | Expr::OldIndex { array, index } => {
            secret_vars.contains(&array.node) || is_expr_secret(&index.node, secret_vars, declassified)
        }
        Expr::FieldIndex { alias, index, .. } | Expr::OldFieldIndex { alias, index, .. } => {
            secret_vars.contains(&alias.node) || is_expr_secret(&index.node, secret_vars, declassified)
        }
        Expr::Len(a) | Expr::OldVar(a) | Expr::Sum(a) => secret_vars.contains(&a.node),
        _ => {
            let mut found = false;
            let _ = visit_child_exprs(expr, &mut |child| {
                if is_expr_secret(&child.node, secret_vars, declassified) {
                    found = true;
                }
                Ok(())
            });
            found
        }
    }
}

fn canonical_expr_key(expr: &Expr) -> String {
    match expr {
        Expr::Int(v) => v.to_string(),
        Expr::Bool(b) => b.to_string(),
        Expr::Unit => "()".to_string(),
        Expr::Var(v) => v.clone(),
        Expr::Call { name, args } => {
            let a = args
                .iter()
                .map(|x| canonical_expr_key(&x.node))
                .collect::<Vec<_>>()
                .join(",");
            format!("{}({a})", name.node)
        }
        Expr::FieldAccess { alias, field } => format!("{}.{}", alias.node, field.node),
        Expr::Index { array, index } => {
            format!("{}[{}]", array.node, canonical_expr_key(&index.node))
        }
        Expr::PostfixField { base, field } => {
            format!("{}.{}", canonical_expr_key(&base.node), field.node)
        }
        Expr::PostfixIndex { base, index } => {
            format!(
                "{}[{}]",
                canonical_expr_key(&base.node),
                canonical_expr_key(&index.node)
            )
        }
        _ => format!("{expr:?}"),
    }
}

// ---------------------------------------------------------------------------
// Core #8 Stratification & Miscellaneous Checks
// ---------------------------------------------------------------------------

fn scan_handler_meta_and_strat(
    stmts: &[HandlerStmt],
    file_level: u64,
    spec_levels: &HashMap<String, u64>,
    meta: &mut SpecV3Metadata,
) -> Result<(), SpecError> {
    for stmt in stmts {
        match stmt {
            HandlerStmt::PersistBarrier { .. } => {
                meta.has_persist_barrier = true;
            }
            HandlerStmt::Require(e) | HandlerStmt::Ensure(e) => {
                check_stratification_expr(e, file_level, spec_levels)?;
            }
            HandlerStmt::Let { value, .. } | HandlerStmt::Next { value, .. } => {
                check_stratification_expr(value, file_level, spec_levels)?;
            }
            HandlerStmt::Pick { lo, hi, pred, .. } => {
                check_stratification_expr(lo, file_level, spec_levels)?;
                check_stratification_expr(hi, file_level, spec_levels)?;
                check_stratification_expr(pred, file_level, spec_levels)?;
            }
            HandlerStmt::Declassify { expr, when_cond, .. } => {
                check_stratification_expr(expr, file_level, spec_levels)?;
                if let Some(w) = when_cond {
                    check_stratification_expr(w, file_level, spec_levels)?;
                }
            }
            HandlerStmt::Emit { args, .. } => {
                for a in args {
                    check_stratification_expr(a, file_level, spec_levels)?;
                }
            }
            HandlerStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                check_stratification_expr(cond, file_level, spec_levels)?;
                scan_handler_meta_and_strat(then_body, file_level, spec_levels, meta)?;
                if let Some(eb) = else_body {
                    scan_handler_meta_and_strat(eb, file_level, spec_levels, meta)?;
                }
            }
            HandlerStmt::Reply {
                kind: ReplyKind::Ok(e),
                ..
            } => {
                check_stratification_expr(e, file_level, spec_levels)?;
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

fn check_stratification_expr(
    expr: &Spanned<Expr>,
    file_level: u64,
    spec_levels: &HashMap<String, u64>,
) -> Result<(), SpecError> {
    if let Expr::Call { name, args } = &expr.node {
        if name.node == "satisfies_at_level"
            && let Some(first) = args.first()
            && let Expr::Int(lvl) = first.node
            && lvl >= file_level
        {
            return Err(SpecError::StratificationViolation {
                span: expr.span,
                message: format!(
                    "satisfies_at_level({lvl}, ...) requires quoted level {lvl} < current file level {file_level}"
                ),
            });
        }
        if name.node == "satisfies"
            && let Some(first) = args.first()
            && let Expr::Var(v) = &first.node
            && let Some(&lvl) = spec_levels.get(v)
            && lvl >= file_level
        {
            return Err(SpecError::StratificationViolation {
                span: expr.span,
                message: format!(
                    "satisfies({v}, ...) references Spec<{lvl}> at file level {file_level}; strict L < M required"
                ),
            });
        }
    }
    visit_child_exprs(&expr.node, &mut |child| {
        check_stratification_expr(child, file_level, spec_levels)
    })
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
        Expr::Bit { target: a, index: b }
        | Expr::SetBit { target: a, index: b }
        | Expr::ClearBit { target: a, index: b }
        | Expr::Min { lhs: a, rhs: b }
        | Expr::Max { lhs: a, rhs: b }
        | Expr::Binary { lhs: a, rhs: b, .. }
        | Expr::Let { value: a, body: b, .. }
        | Expr::PostfixIndex { base: a, index: b }
        | Expr::HappensBefore { first: a, second: b }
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
        Expr::ArrayLit(elems) | Expr::Call { args: elems, .. } | Expr::EnumVariant { args: elems, .. } => {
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
) -> Result<(), SpecError> {
    match &ty.node {
        TypeExpr::Graded { inner, .. } => validate_type_expr_v3(inner, params),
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
            if let (Some(mn), Some(mx)) = (
                resolve_dim_opt(&min_len.node, params),
                resolve_dim_opt(&max_len.node, params),
            ) && mn > mx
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
            validate_type_expr_v3(elem, params)?;
            if let (Some(mn), Some(mx)) = (
                resolve_dim_opt(&min_len.node, params),
                resolve_dim_opt(&max_len.node, params),
            ) && mn > mx
            {
                return Err(SpecError::InvalidDomain {
                    span: ty.span,
                    message: format!("array minimum length ({mn}) exceeds maximum length ({mx})"),
                });
            }
            Ok(())
        }
        TypeExpr::Bytes { min_len, max_len } => {
            if let (Some(mn_d), Some(mx_d)) = (min_len, max_len)
                && let (Some(mn), Some(mx)) = (
                    resolve_dim_opt(&mn_d.node, params),
                    resolve_dim_opt(&mx_d.node, params),
                )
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
            validate_type_expr_v3(key, params)?;
            validate_type_expr_v3(val, params)
        }
        TypeExpr::Set { elem, .. }
        | TypeExpr::Option { inner: elem }
        | TypeExpr::Dist { inner: elem }
        | TypeExpr::Chan { elem } => validate_type_expr_v3(elem, params),
        TypeExpr::Result { ok, err } => {
            validate_type_expr_v3(ok, params)?;
            if let Some(e) = err {
                validate_type_expr_v3(e, params)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn validate_inline_budget_v3(
    b: &BudgetClause,
    params: &HashMap<String, u64>,
) -> Result<(), SpecError> {
    let empty = HashMap::new();
    match b {
        BudgetClause::Steps { expr, span }
        | BudgetClause::DirSteps { expr, span, .. }
        | BudgetClause::ExpectedSteps { expr, span } => {
            let lowered = lower_v3_budget_expr(expr, params, &empty)?;
            if lowered.is_zero() {
                return Err(SpecError::InvalidDomain {
                    span: *span,
                    message: "step budget must be strictly positive".to_string(),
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

fn eval_param_u64(p: &ParamDecl, params: &HashMap<String, u64>) -> Option<u64> {
    if !matches!(p.ty.node.strip_grade(), TypeExpr::U64) {
        return None;
    }
    eval_const_u64_simple(&p.expr.node, params)
}

fn eval_const_u64_simple(expr: &Expr, params: &HashMap<String, u64>) -> Option<u64> {
    match expr {
        Expr::Int(v) => Some(*v),
        Expr::Var(n) => params.get(n).copied(),
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_const_u64_simple(&lhs.node, params)?;
            let r = eval_const_u64_simple(&rhs.node, params)?;
            match op {
                BinOp::Add => Some(l.wrapping_add(r)),
                BinOp::Sub => Some(l.wrapping_sub(r)),
                BinOp::Mul => Some(l.wrapping_mul(r)),
                BinOp::Div => Some(l.checked_div(r).unwrap_or(0)),
                _ => None,
            }
        }
        _ => None,
    }
}

fn resolve_dim_opt(dim: &DimExpr, params: &HashMap<String, u64>) -> Option<u64> {
    match dim {
        DimExpr::Lit(v) => Some(*v),
        DimExpr::Param(name) => params.get(name).copied(),
    }
}

fn type_len_bounds(ty: &TypeExpr, params: &HashMap<String, u64>) -> Option<(u64, u64)> {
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
                .unwrap_or(4096);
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
) -> usize {
    if depth > 8 {
        return 1;
    }
    match ty.strip_grade() {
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
            ((mx as usize).saturating_add(7) / 8).max(1)
        }
        TypeExpr::ArrayU64 { max_len, .. } => {
            resolve_dim_opt(&max_len.node, params).unwrap_or(1) as usize
        }
        TypeExpr::Array { elem, max_len, .. } => {
            let n = resolve_dim_opt(&max_len.node, params).unwrap_or(1) as usize;
            let elem_w = type_word_count(&elem.node, params, structs, depth + 1).max(1);
            n.saturating_mul(elem_w)
        }
        TypeExpr::Named(name) => {
            if let Some(st) = structs.get(name) {
                let sum: usize = st
                    .fields
                    .iter()
                    .map(|f| type_word_count(&f.ty.node, params, structs, depth + 1).max(1))
                    .sum();
                sum.max(1)
            } else {
                1
            }
        }
        TypeExpr::Graded { inner, .. } => type_word_count(&inner.node, params, structs, depth + 1),
    }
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

fn lower_v3_budget_expr(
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
                if let BudgetDim::Param(p) = dim
                    && let Some(&c) = params.get(&p.node)
                {
                    let v = ceil_div_u128_exact((*num as u128) * (c as u128), *den as u128);
                    const_val = const_val.saturating_add(v.min(u64::MAX as u128) as u64);
                } else {
                    add_rat(&mut lin_num, &mut lin_den, *num as u128, *den as u128);
                }
            }
            BudgetTerm::Quadratic { coeff, .. } | BudgetTerm::DimQuadratic { coeff, .. } => {
                quad_mul = quad_mul.saturating_add(*coeff);
            }
            BudgetTerm::Log2 { coeff, .. } => {
                log_mul = log_mul.saturating_add(*coeff);
            }
            BudgetTerm::DimLog2 { coeff, dim } => {
                if let BudgetDim::Param(p) = dim
                    && let Some(&c) = params.get(&p.node)
                {
                    const_val = const_val.saturating_add(coeff.saturating_mul(nat_log2(c)));
                } else {
                    log_mul = log_mul.saturating_add(*coeff);
                }
            }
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
                let v1 = eval_budget_dim(dim1, params, array_lens);
                let v2 = eval_budget_dim(dim2, params, array_lens);
                if let (Some(c1), Some(c2)) = (v1, v2) {
                    let prod = (*num as u128) * (c1 as u128) * (nat_log2(c2) as u128);
                    let folded = ceil_div_u128_exact(prod, *den as u128).max(1);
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

fn eval_budget_dim(
    dim: &BudgetDim,
    params: &HashMap<String, u64>,
    array_lens: &HashMap<String, (u64, u64)>,
) -> Option<u64> {
    match dim {
        BudgetDim::Param(p) => params.get(&p.node).copied(),
        BudgetDim::Len(a) => array_lens
            .get(&a.node)
            .and_then(|&(mn, mx)| (mn == mx).then_some(mn)),
    }
}

fn add_rat(lin_num: &mut u128, lin_den: &mut u128, num: u128, den: u128) {
    if num == 0 {
        return;
    }
    let new_num = (*lin_num).saturating_mul(den).saturating_add(num.saturating_mul(*lin_den));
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
            .map(|a| {
                a.label
                    .as_ref()
                    .map_or_else(|| canonical_expr_key(&a.expr.node), |l| l.node.clone())
            })
            .collect(),
    }
}

fn build_state_fields(
    states: &[StateDecl],
    params: &HashMap<String, u64>,
    structs: &HashMap<String, &StructDecl>,
    meta: &mut SpecV3Metadata,
    prefix: Option<&str>,
    base_word_offset: usize,
) -> (Vec<StateFieldMeta>, usize) {
    let mut fields = Vec::new();
    let mut offset = base_word_offset;
    for st in states {
        let wc = type_word_count(&st.ty.node, params, structs, 0).max(1);
        let full_name = match prefix {
            Some(p) => format!("{p}.{}", st.name.node),
            None => st.name.node.clone(),
        };
        if st.ty.node.is_secret() {
            push_unique(&mut meta.secret_fields, &full_name);
            for w in offset..offset + wc {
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
        offset = offset.saturating_add(wc);
    }
    (fields, offset - base_word_offset)
}

fn build_v3_pure_output(
    spec: &PureSpec,
    deploy: Option<&DeployBlock>,
    params: &HashMap<String, u64>,
    mut meta: SpecV3Metadata,
) -> Result<CheckOutput, SpecError> {
    meta.spec_kind = ExtendedSpecKind::Pure;
    let mut array_bounds = Vec::new();
    let mut input_arrays = Vec::new();
    let mut scalar_names = Vec::new();
    let mut array_lens = HashMap::new();

    for (idx, inp) in spec.inputs.iter().enumerate() {
        if inp.ty.node.is_secret() {
            push_unique(&mut meta.secret_fields, &inp.name.node);
            meta.secret_word_indices.push(idx);
        }
        if let Some((mn, mx)) = type_len_bounds(&inp.ty.node, params) {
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

    let min_n = array_bounds.first().map_or(1, |&(mn, _)| mn.max(1));
    let mut budget = DEFAULT_PURE_BUDGET;
    let mut explicit_step_budget = None;
    for b in &spec.budgets {
        if let BudgetClause::Steps { expr, .. } = b {
            budget = lower_v3_budget_expr(expr, params, &array_lens)?;
            explicit_step_budget = Some(expr.clone());
        }
    }
    if let Some(d) = deploy {
        let extracted =
            validate_and_extract_deploy_meta(d, params, &array_lens, min_n, &mut meta)?;
        if let Some(s) = extracted.step_budget {
            budget = s;
        }
        if extracted.explicit_step_ast.is_some() {
            explicit_step_budget = extracted.explicit_step_ast;
        }
    }

    let out_first = &spec.outputs[0];
    let out_ty = approx_v2_type(&out_first.ty.node, params);
    let out_is_array = type_len_bounds(&out_first.ty.node, params).is_some();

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
    })
}

fn build_v3_relate_output(
    spec: &RelateSpec,
    deploy: Option<&DeployBlock>,
    params: &HashMap<String, u64>,
    mut meta: SpecV3Metadata,
) -> Result<CheckOutput, SpecError> {
    meta.spec_kind = ExtendedSpecKind::Relate;
    let mut array_bounds = Vec::new();
    let mut input_arrays = Vec::new();
    let mut array_lens = HashMap::new();
    if let Some((mn, mx)) = type_len_bounds(&spec.lhs.ty.node, params) {
        array_bounds.push((mn, mx));
        input_arrays.push(PureArrayMeta {
            name: spec.lhs.name.node.clone(),
            min_len: mn,
            max_len: mx,
        });
        array_lens.insert(spec.lhs.name.node.clone(), (mn, mx));
    }
    let min_n = array_bounds.first().map_or(1, |&(mn, _)| mn.max(1));
    let mut budget = DEFAULT_PURE_BUDGET;
    let mut explicit_step_budget = None;
    if let Some(d) = deploy {
        let extracted =
            validate_and_extract_deploy_meta(d, params, &array_lens, min_n, &mut meta)?;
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
            output_type: approx_v2_type(&spec.rhs.ty.node, params),
            out_words: 1,
            out_is_array: type_len_bounds(&spec.rhs.ty.node, params).is_some(),
            requires: Vec::new(),
            ensures: Vec::new(),
            tie: TiePolicy::Any,
            budget,
        }),
        explicit_step_budget,
        explicit_effect_budget: None,
        effective_max_hops: None,
        v3_meta: meta,
    })
}

fn build_v3_machine_output(
    spec: &MachineSpec,
    deploy: Option<&DeployBlock>,
    top_params: &HashMap<String, u64>,
    structs: &HashMap<String, &StructDecl>,
    mut meta: SpecV3Metadata,
) -> Result<CheckOutput, SpecError> {
    meta.spec_kind = ExtendedSpecKind::Machine;
    let mut local_params = top_params.clone();
    for p in &spec.params {
        if let Some(v) = eval_param_u64(p, &local_params) {
            local_params.insert(p.name.node.clone(), v);
        }
    }
    let (fields, state_word_count) =
        build_state_fields(&spec.states, &local_params, structs, &mut meta, None, 0);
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
    for b in &spec.budgets {
        match b {
            BudgetClause::Steps { expr, .. } => {
                budget = lower_v3_budget_expr(expr, &local_params, &empty_arrs)?;
                explicit_step_budget = Some(expr.clone());
            }
            BudgetClause::Effects { max_effects, .. } => {
                explicit_effect_budget = Some(*max_effects);
            }
            _ => {}
        }
    }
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
    })
}

fn build_v3_stream_output(
    spec: &StreamSpec,
    deploy: Option<&DeployBlock>,
    top_params: &HashMap<String, u64>,
    structs: &HashMap<String, &StructDecl>,
    mut meta: SpecV3Metadata,
) -> Result<CheckOutput, SpecError> {
    meta.spec_kind = ExtendedSpecKind::Stream;
    let mut local_params = top_params.clone();
    for p in &spec.params {
        if let Some(v) = eval_param_u64(p, &local_params) {
            local_params.insert(p.name.node.clone(), v);
        }
    }
    let (fields, state_word_count) =
        build_state_fields(&spec.states, &local_params, structs, &mut meta, None, 0);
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
        .unwrap_or(1)
        .max(1);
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
    })
}

fn build_v3_protocol_output(
    proto: &ProtocolBlock,
    deploy: Option<&DeployBlock>,
    top_params: &HashMap<String, u64>,
    structs: &HashMap<String, &StructDecl>,
    mut meta: SpecV3Metadata,
) -> Result<CheckOutput, SpecError> {
    meta.spec_kind = ExtendedSpecKind::Protocol;
    let mut local_params = top_params.clone();
    for p in &proto.params {
        if let Some(v) = eval_param_u64(p, &local_params) {
            local_params.insert(p.name.node.clone(), v);
        }
    }
    let (fields, state_word_count) =
        build_state_fields(&proto.states, &local_params, structs, &mut meta, None, 0);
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
    })
}

fn build_v3_crn_output(
    crn: &CrnSpec,
    deploy: Option<&DeployBlock>,
    top_params: &HashMap<String, u64>,
    structs: &HashMap<String, &StructDecl>,
    mut meta: SpecV3Metadata,
) -> Result<CheckOutput, SpecError> {
    meta.spec_kind = ExtendedSpecKind::Crn;
    let mut local_params = top_params.clone();
    for p in &crn.params {
        if let Some(v) = eval_param_u64(p, &local_params) {
            local_params.insert(p.name.node.clone(), v);
        }
    }
    let (fields, state_word_count) =
        build_state_fields(&crn.states, &local_params, structs, &mut meta, None, 0);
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
    })
}

fn build_v3_compose_output(
    comp: &ComposeSpec,
    machines: &[&MachineSpec],
    deploy_map: &HashMap<&str, &DeployBlock>,
    top_params: &HashMap<String, u64>,
    structs: &HashMap<String, &StructDecl>,
    mut meta: SpecV3Metadata,
) -> Result<CheckOutput, SpecError> {
    meta.spec_kind = if comp.is_async {
        ExtendedSpecKind::AsyncCompose
    } else {
        ExtendedSpecKind::Compose
    };
    let mach_map: HashMap<&str, &MachineSpec> =
        machines.iter().map(|m| (m.name.node.as_str(), *m)).collect();

    let mut child_aliases = Vec::new();
    let mut child_machine_names = Vec::new();
    let mut children = Vec::new();
    let mut flattened_fields = Vec::new();
    let mut global_offset = 0usize;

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
        let mut local_params = top_params.clone();
        for p in &m.params {
            if let Some(v) = eval_param_u64(p, &local_params) {
                local_params.insert(p.name.node.clone(), v);
            }
        }
        let (child_fields, child_wc) = build_state_fields(
            &m.states,
            &local_params,
            structs,
            &mut meta,
            Some(&u.alias.node),
            global_offset,
        );
        flattened_fields.extend(child_fields.clone());
        global_offset = global_offset.saturating_add(child_wc);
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
            max_effects: m.effects.len() as u64,
            budget: DEFAULT_MACHINE_BUDGET,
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
    let empty_arrs = HashMap::new();
    let min_n = (global_offset as u64).max(1);
    let mut budget = DEFAULT_COMPOSE_BUDGET;
    let mut explicit_step_budget = None;
    let mut explicit_effect_budget = None;

    for b in &comp.budgets {
        match b {
            BudgetClause::Steps { expr, .. } => {
                budget = lower_v3_budget_expr(expr, top_params, &empty_arrs)?;
                explicit_step_budget = Some(expr.clone());
            }
            BudgetClause::Effects { max_effects, .. } => {
                explicit_effect_budget = Some(*max_effects);
            }
            _ => {}
        }
    }
    if let Some(&d) = deploy_map.get(comp.name.node.as_str()) {
        let extracted =
            validate_and_extract_deploy_meta(d, top_params, &empty_arrs, min_n, &mut meta)?;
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
    })
}

fn push_unique(list: &mut Vec<String>, item: &str) {
    if !list.iter().any(|x| x == item) {
        list.push(item.to_string());
    }
}
