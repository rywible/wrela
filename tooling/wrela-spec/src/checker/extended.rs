use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::Path;

use crate::ast::{
    BinOp, BudgetClause, BudgetDim, BudgetExprAst, BudgetTerm, ChunkStmt, ComposeSpec, CrnSpec,
    DeadlineClause, DefDecl, DefaultKind, DefaultsBlock, DeployBlock, DeployMetricValue, DimExpr,
    EnumDecl, Expr, ExternPortDecl, HandlerStmt, HyperpropertyBlock, InductiveDecl, MachineSpec,
    OnHandler, ParamDecl, ProtocolBlock, PureSpec, RelateSpec, Spanned, SpecError, SpecFile,
    StateDecl, StreamSpec, StructDecl, TargetClause, TargetOpt, TargetOptValue, TopItem, TypeExpr,
    VocabBlock, VocabItem, WithinStepsBound,
};
use crate::audit::canonical_expr_string;
use crate::token::Span;
use crate::vocab::{ResolvedVocabs, resolve_vocabs_for_file};

use super::linearity::{
    LinearEnv, LinearUsage, canonical_stripped_type_key, check_def_linearity, check_let_linearity,
    check_linearity_stmts, check_next_linearity, check_no_use_after_move, check_pure_linearity,
    check_relate_linearity, collect_machine_linear_state_provenance,
    compute_struct_contains_linear_memo, contains_linear_type, is_linear_type, scan_emit_linearity,
    scan_expr_linearity, verify_all_linear_consumed,
};
use super::secrecy::{
    DeclassifiedEntry, check_compose_secrecy, check_expr_no_secret_side_channel,
    check_lvalue_no_secret_index, check_pure_ensure_secrecy, check_pure_require_secrecy,
    check_relate_secrecy, check_secrecy_stmts, collect_dist_marginalized_vars,
    compute_struct_is_secret_memo, expr_eq_span_free, is_expr_secret, is_secret_type,
};
use super::strat::{
    check_stratification_expr, check_stratification_hyper_body, check_stratification_lvalue,
    infer_expr_spec_level, scan_handler_meta_and_strat, validate_spec_type_stratification,
};
use super::typecheck::{
    typecheck_compose_spec, typecheck_crn_spec, typecheck_def_decl, typecheck_enum_decl,
    typecheck_extern_port, typecheck_hyperproperty_block, typecheck_inductive_decl,
    typecheck_machine_spec, typecheck_param_decl, typecheck_protocol_block, typecheck_pure_spec,
    typecheck_relate_spec, typecheck_stream_spec, typecheck_struct_decl, typecheck_vocab_block,
    validate_file_structure_and_cycles,
};
use super::{
    BudgetExpr, CheckOutput, DEFAULT_COMPOSE_BUDGET, DEFAULT_MACHINE_BUDGET, DEFAULT_MAX_HOPS,
    DEFAULT_PURE_BUDGET, DeployOptimizeConfig, DeployTelemetryConfig, DeployTopologyConfig,
    EffectMeta, ExtendedSpecKind, ExtendedSpecMeta, ExternPortMeta, HandlerMeta,
    LoweredComposeSpec, LoweredMachineSpec, LoweredPureSpec, LoweredSpec, MAX_ARRAY_LEN,
    MAX_BITSET_WIDTH, MAX_EFFECTS, MAX_HOPS_LIMIT, PureArrayMeta, StateFieldMeta, TiePolicy, Type,
    ceil_div_u128_exact, gcd_u128, nat_log2,
};

/// Upper bound on total lowered state words per machine / composition to prevent OOM allocations.
const MAX_STATE_WORDS: usize = 65_536;

/// Canonical hardware execution targets defined in `wrela/GRAMMAR.md` §3 / §6.5.
pub const CANONICAL_TARGETS: &[&str] = &[
    "rv64im",
    "rv64im_zbb",
    "rv64imv",
    "rv64ima_zkr",
    "wasm_int",
    "wasm_simd128",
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

/// Deterministic symbol & memoization context shared across typechecking, linearity, secrecy,
/// and stratification submodules (using `BTreeMap`/`BTreeSet` throughout for 100% determinism).
pub(super) struct ExtContext<'a> {
    pub(super) file_level: u64,
    pub(super) same_file_specs: BTreeSet<String>,
    pub(super) structs: BTreeMap<String, &'a StructDecl>,
    pub(super) enums: BTreeMap<String, &'a EnumDecl>,
    pub(super) zero_arity_variants: BTreeMap<String, String>,
    pub(super) defs: BTreeMap<String, &'a DefDecl>,
    pub(super) inductives: BTreeMap<String, &'a InductiveDecl>,
    pub(super) extern_ports: BTreeMap<String, &'a ExternPortDecl>,
    pub(super) principals: BTreeMap<String, bool>,
    pub(super) linear_structs: BTreeSet<String>,
    /// Precomputed O(V+E) memo tables eliminating O(2^N) struct DAG DoS!
    pub(super) struct_contains_linear: BTreeMap<String, bool>,
    pub(super) struct_is_secret: BTreeMap<String, bool>,
    /// Deterministic typed `(struct_name, field_name) -> TypeExpr` lookup (replaces unordered `HashMap`).
    pub(super) struct_field_types: BTreeMap<(String, String), TypeExpr>,
    pub(super) def_ret_types: BTreeMap<String, &'a TypeExpr>,
    pub(super) top_params: HashMap<String, u64>,
    pub(super) top_param_types: BTreeMap<String, &'a Spanned<TypeExpr>>,
    pub(super) top_var_types: BTreeMap<String, TypeExpr>,
    pub(super) hyperprops_by_target: BTreeMap<String, Vec<&'a HyperpropertyBlock>>,
    /// All secret state field names declared across machines in the file (used to block `def` leaks).
    pub(super) all_machine_secret_states: HashSet<String>,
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
/// and extracts typed `ExtendedSpecMeta` deploy fields.
pub(super) fn validate_and_extract_deploy_meta(
    deploy: &DeployBlock,
    params: &HashMap<String, u64>,
    array_lens: &HashMap<String, (u64, u64)>,
    min_n: u64,
    meta: &mut ExtendedSpecMeta,
) -> Result<ExtractedDeployBudgets, SpecError> {
    for t in &deploy.targets {
        validate_target_clause(t)?;
        if meta.target_isa.is_none() {
            meta.target_isa = Some(t.name.node.clone());
        }
    }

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
        let failure_domains = topo
            .failure_domains
            .as_ref()
            .map(|(name, _)| name.node.clone());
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

    if !deploy.optimizes.is_empty() || !deploy.critics.is_empty() {
        meta.has_critic = true;
        let is_pareto = deploy.optimizes.iter().any(|o| o.is_pareto);
        let mut goals = Vec::new();
        for o in &deploy.optimizes {
            for g in &o.goals {
                goals.push((g.dir.as_str().to_string(), g.metric.node.clone()));
            }
        }
        let critics = deploy.critics.iter().map(|c| c.name.node.clone()).collect();
        meta.deploy_optimize = Some(DeployOptimizeConfig {
            is_pareto,
            goals,
            critics,
        });
    }

    let mut step_budget: Option<BudgetExpr> = None;
    let mut explicit_step_ast: Option<BudgetExprAst> = None;
    let mut effect_budget: Option<u64> = None;

    for b in &deploy.budgets {
        match b {
            BudgetClause::Steps { expr, span } => {
                let lowered = lower_ext_budget_expr(expr, params, array_lens)?;
                let min_eval = eval_budget_ast_min_u128(expr, params, array_lens, min_n)?;
                if lowered.is_zero() || min_eval == 0 {
                    return Err(SpecError::InvalidDomain {
                        span: *span,
                        message: format!(
                            "deploy '{}' step budget must be strictly positive across input domain (min_n={min_n})",
                            deploy.name.node
                        ),
                    });
                }
                step_budget = Some(lowered);
                explicit_step_ast = Some(expr.clone());
            }
            BudgetClause::DirSteps { expr, span, .. } => {
                let lowered = lower_ext_budget_expr(expr, params, array_lens)?;
                let min_eval = eval_budget_ast_min_u128(expr, params, array_lens, min_n)?;
                if lowered.is_zero() || min_eval == 0 {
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
                let lowered = lower_ext_budget_expr(expr, params, array_lens)?;
                let min_eval = eval_budget_ast_min_u128(expr, params, array_lens, min_n)?;
                if lowered.is_zero() || min_eval == 0 {
                    return Err(SpecError::InvalidDomain {
                        span: *span,
                        message: "expected_steps budget must be strictly positive".to_string(),
                    });
                }
                meta.expected_steps_budget = Some(lowered);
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

/// Checks any extended `SpecFile` with sibling/embedded `vocab` resolution, full expression
/// typechecking and name resolution, `Fixed<S>` enforcement, `extern`/`assume` enforcement,
/// hardened linearity, secrecy, productivity, and stratification validation, plus lossless
/// `LoweredExtendedSpec` lowering.
pub(super) fn check_ext_file_with_dir(
    file: &SpecFile,
    vocab_dir: Option<&Path>,
) -> Result<CheckOutput, SpecError> {
    let resolved_vocabs = resolve_vocabs_for_file(file, vocab_dir)?;
    check_ext_file_with_resolved_vocabs(file, &resolved_vocabs)
}

#[allow(clippy::too_many_arguments)]
fn register_vocab_into_maps<'a>(
    vb: &'a VocabBlock,
    structs: &mut BTreeMap<String, &'a StructDecl>,
    enums: &mut BTreeMap<String, &'a EnumDecl>,
    zero_arity_variants: &mut BTreeMap<String, String>,
    ambiguous_variants: &mut BTreeSet<String>,
    defs: &mut BTreeMap<String, &'a DefDecl>,
    inductives: &mut BTreeMap<String, &'a InductiveDecl>,
    extern_ports: &mut BTreeMap<String, &'a ExternPortDecl>,
    linear_structs: &mut BTreeSet<String>,
    struct_field_types: &mut BTreeMap<(String, String), TypeExpr>,
    def_ret_types: &mut BTreeMap<String, &'a TypeExpr>,
    top_param_types: &mut BTreeMap<String, &'a Spanned<TypeExpr>>,
    meta_linear_types: &mut Vec<String>,
    record_linear_meta: bool,
) {
    for vi in &vb.items {
        match vi {
            VocabItem::Param(p) => {
                top_param_types.entry(p.name.node.clone()).or_insert(&p.ty);
            }
            VocabItem::Struct(st) => {
                if st.is_linear {
                    linear_structs.insert(st.name.node.clone());
                    if record_linear_meta {
                        push_unique(meta_linear_types, &st.name.node);
                    }
                }
                for f in &st.fields {
                    struct_field_types.insert(
                        (st.name.node.clone(), f.name.node.clone()),
                        f.ty.node.clone(),
                    );
                }
                structs.insert(st.name.node.clone(), st);
            }
            VocabItem::Enum(en) => {
                for v in &en.variants {
                    if v.payload_types.is_empty() {
                        if zero_arity_variants.contains_key(&v.name.node) {
                            ambiguous_variants.insert(v.name.node.clone());
                        } else {
                            zero_arity_variants.insert(v.name.node.clone(), en.name.node.clone());
                        }
                    }
                }
                enums.insert(en.name.node.clone(), en);
            }
            VocabItem::Def(d) => {
                def_ret_types.insert(d.name.node.clone(), &d.ret_ty.node);
                defs.insert(d.name.node.clone(), d);
            }
            VocabItem::Inductive(ind) => {
                inductives.insert(ind.name.node.clone(), ind);
            }
            VocabItem::ExternPort(ep) => {
                extern_ports.insert(ep.name.node.clone(), ep);
            }
            _ => {}
        }
    }
}

fn check_ext_file_with_resolved_vocabs(
    file: &SpecFile,
    resolved_vocabs: &ResolvedVocabs,
) -> Result<CheckOutput, SpecError> {
    let mut meta = ExtendedSpecMeta {
        is_extended: true,
        has_extended_behavior: file.has_extended_behavior(),
        has_extended_deploy: file.has_extended_deploy(),
        ..ExtendedSpecMeta::default()
    };

    // Pass 0: Collect stratification level, resolved external vocabs + file-local declarations.
    let mut seen_stratified = false;
    let mut file_level = 0u64;
    let mut same_file_specs: BTreeSet<String> = BTreeSet::new();
    let mut structs: BTreeMap<String, &StructDecl> = BTreeMap::new();
    let mut enums: BTreeMap<String, &EnumDecl> = BTreeMap::new();
    let mut zero_arity_variants: BTreeMap<String, String> = BTreeMap::new();
    let mut ambiguous_variants: BTreeSet<String> = BTreeSet::new();
    let mut defs: BTreeMap<String, &DefDecl> = BTreeMap::new();
    let mut inductives: BTreeMap<String, &InductiveDecl> = BTreeMap::new();
    let mut extern_ports: BTreeMap<String, &ExternPortDecl> = BTreeMap::new();
    let mut principals: BTreeMap<String, bool> = BTreeMap::new();
    let mut linear_structs: BTreeSet<String> = BTreeSet::new();
    let mut struct_field_types: BTreeMap<(String, String), TypeExpr> = BTreeMap::new();
    let mut def_ret_types: BTreeMap<String, &TypeExpr> = BTreeMap::new();
    let mut top_param_types: BTreeMap<String, &Spanned<TypeExpr>> = BTreeMap::new();
    let mut deploy_map: BTreeMap<&str, &DeployBlock> = BTreeMap::new();
    let mut hyperprops_by_target: BTreeMap<String, Vec<&HyperpropertyBlock>> = BTreeMap::new();
    let mut all_machine_secret_states: HashSet<String> = HashSet::new();
    let mut defaults_blocks: Vec<&DefaultsBlock> = Vec::new();

    // Load resolved external vocabs FIRST so local declarations are validated cleanly alongside them.
    for ext_vb in &resolved_vocabs.external_vocabs {
        register_vocab_into_maps(
            ext_vb,
            &mut structs,
            &mut enums,
            &mut zero_arity_variants,
            &mut ambiguous_variants,
            &mut defs,
            &mut inductives,
            &mut extern_ports,
            &mut linear_structs,
            &mut struct_field_types,
            &mut def_ret_types,
            &mut top_param_types,
            &mut meta.linear_types,
            false,
        );
    }

    for item in &file.items {
        match item {
            TopItem::Defaults(d) => {
                validate_defaults_block(d)?;
                defaults_blocks.push(d);
            }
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
            TopItem::Param(p) => {
                top_param_types.insert(p.name.node.clone(), &p.ty);
            }
            TopItem::Principal(pr) => {
                principals.insert(pr.name.node.clone(), pr.count.is_some());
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
                    struct_field_types.insert(
                        (st.name.node.clone(), f.name.node.clone()),
                        f.ty.node.clone(),
                    );
                }
                structs.insert(st.name.node.clone(), st);
            }
            TopItem::Enum(en) => {
                for v in &en.variants {
                    if v.payload_types.is_empty() {
                        if zero_arity_variants.contains_key(&v.name.node) {
                            ambiguous_variants.insert(v.name.node.clone());
                        } else {
                            zero_arity_variants.insert(v.name.node.clone(), en.name.node.clone());
                        }
                    }
                }
                enums.insert(en.name.node.clone(), en);
            }
            TopItem::Def(d) => {
                def_ret_types.insert(d.name.node.clone(), &d.ret_ty.node);
                defs.insert(d.name.node.clone(), d);
            }
            TopItem::Inductive(ind) => {
                inductives.insert(ind.name.node.clone(), ind);
            }
            TopItem::ExternPort(ep) => {
                extern_ports.insert(ep.name.node.clone(), ep);
            }
            TopItem::Vocab(vb) => {
                register_vocab_into_maps(
                    vb,
                    &mut structs,
                    &mut enums,
                    &mut zero_arity_variants,
                    &mut ambiguous_variants,
                    &mut defs,
                    &mut inductives,
                    &mut extern_ports,
                    &mut linear_structs,
                    &mut struct_field_types,
                    &mut def_ret_types,
                    &mut top_param_types,
                    &mut meta.linear_types,
                    true,
                );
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
    for amb in ambiguous_variants {
        zero_arity_variants.remove(&amb);
    }
    meta.stratification_level = file_level;

    // Precompute O(V+E) memo tables for struct linearity & secrecy (eliminating O(2^N) DAG DoS!).
    let struct_contains_linear = compute_struct_contains_linear_memo(&structs, &linear_structs);
    let struct_is_secret = compute_struct_is_secret_memo(&structs);

    // Collect secret state names across machines for cross-check against `def` leaks.
    for item in &file.items {
        if let TopItem::Machine(m) = item {
            for st in &m.states {
                if st.ty.node.is_secret()
                    || matches!(st.ty.node.strip_grade(), TypeExpr::Named(n) if struct_is_secret.get(n).copied().unwrap_or(false))
                {
                    all_machine_secret_states.insert(st.name.node.clone());
                }
            }
        }
    }

    let mut ctx = ExtContext {
        file_level,
        same_file_specs,
        structs,
        enums,
        zero_arity_variants,
        defs,
        inductives,
        extern_ports,
        principals,
        linear_structs,
        struct_contains_linear,
        struct_is_secret,
        struct_field_types,
        def_ret_types,
        top_params: HashMap::new(),
        top_param_types,
        top_var_types: BTreeMap::new(),
        hyperprops_by_target,
        all_machine_secret_states,
    };

    // Pass 0.5: Evaluate external vocab params so dimensions/constants from resolved vocabs are ready.
    for ext_vb in &resolved_vocabs.external_vocabs {
        for vi in &ext_vb.items {
            if let VocabItem::Param(p) = vi {
                if let Some(v) = eval_param_u64(p, &ctx.top_params) {
                    ctx.top_params.insert(p.name.node.clone(), v);
                }
                ctx.top_var_types
                    .insert(p.name.node.clone(), p.ty.node.clone());
            }
        }
    }

    // Pass 0.6: Structural uniqueness & acyclic `struct`/`def` checks!
    validate_file_structure_and_cycles(file, &ctx)?;

    // Pass 1: Collect top-level params and validate all type declarations, defs, inductives,
    // extern ports, and vocab blocks (typechecking, linearity, secrecy, stratification).
    for item in &file.items {
        match item {
            TopItem::Import(imp) => {
                push_unique(&mut meta.vocab_imports, &imp.name.node);
            }
            TopItem::UseVocab(uv) => {
                push_unique(&mut meta.vocab_imports, &uv.name.node);
            }
            TopItem::Param(p) => {
                validate_type_expr_ext(&p.ty, &ctx.top_params, &ctx, false)?;
                check_stratification_expr(&p.expr, &ctx.top_params, &ctx.top_var_types, &ctx)?;
                typecheck_param_decl(p, &ctx.top_params, &ctx)?;
                if let Some(v) = eval_param_u64(p, &ctx.top_params) {
                    ctx.top_params.insert(p.name.node.clone(), v);
                }
                ctx.top_var_types
                    .insert(p.name.node.clone(), p.ty.node.clone());
            }
            TopItem::Struct(st) => {
                validate_struct_decl_ext(st, &ctx.top_params, &ctx)?;
                typecheck_struct_decl(st, &ctx.top_params, &ctx)?;
            }
            TopItem::Enum(en) => {
                for v in &en.variants {
                    for pt in &v.payload_types {
                        validate_type_expr_ext(pt, &ctx.top_params, &ctx, false)?;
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
                typecheck_enum_decl(en, &ctx.top_params, &ctx)?;
            }
            TopItem::Def(d) => {
                validate_def_decl_ext(d, &ctx.top_params, &ctx.top_var_types, &ctx)?;
                typecheck_def_decl(d, &ctx.top_params, &ctx)?;
            }
            TopItem::Inductive(ind) => {
                let mut local_var_types = ctx.top_var_types.clone();
                for p in &ind.params {
                    validate_type_expr_ext(&p.ty, &ctx.top_params, &ctx, false)?;
                    local_var_types.insert(p.name.node.clone(), p.ty.node.clone());
                }
                for r in &ind.rules {
                    check_stratification_expr(&r.body, &ctx.top_params, &local_var_types, &ctx)?;
                }
                typecheck_inductive_decl(ind, &ctx.top_params, &ctx)?;
            }
            TopItem::ExternPort(ep) => {
                validate_extern_port_ext(ep, &ctx.top_params, &ctx.top_var_types, &ctx)?;
                typecheck_extern_port(ep, &ctx.top_params, &ctx, &BTreeSet::new())?;
                meta.extern_ports.push(extern_port_to_meta(ep));
            }
            TopItem::Vocab(vb) => {
                for vi in &vb.items {
                    match vi {
                        VocabItem::UseVocab(uv) => {
                            push_unique(&mut meta.vocab_imports, &uv.name.node);
                        }
                        VocabItem::Param(p) => {
                            validate_type_expr_ext(&p.ty, &ctx.top_params, &ctx, false)?;
                            check_stratification_expr(
                                &p.expr,
                                &ctx.top_params,
                                &ctx.top_var_types,
                                &ctx,
                            )?;
                            if let Some(v) = eval_param_u64(p, &ctx.top_params) {
                                ctx.top_params.insert(p.name.node.clone(), v);
                            }
                            ctx.top_var_types
                                .insert(p.name.node.clone(), p.ty.node.clone());
                        }
                        VocabItem::Struct(st) => {
                            validate_struct_decl_ext(st, &ctx.top_params, &ctx)?;
                        }
                        VocabItem::Enum(en) => {
                            for v in &en.variants {
                                for pt in &v.payload_types {
                                    validate_type_expr_ext(pt, &ctx.top_params, &ctx, false)?;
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
                            validate_def_decl_ext(d, &ctx.top_params, &ctx.top_var_types, &ctx)?;
                        }
                        VocabItem::Inductive(ind) => {
                            let mut local_vt = ctx.top_var_types.clone();
                            for p in &ind.params {
                                validate_type_expr_ext(&p.ty, &ctx.top_params, &ctx, false)?;
                                local_vt.insert(p.name.node.clone(), p.ty.node.clone());
                            }
                            for r in &ind.rules {
                                check_stratification_expr(
                                    &r.body,
                                    &ctx.top_params,
                                    &local_vt,
                                    &ctx,
                                )?;
                            }
                        }
                        VocabItem::ExternPort(ep) => {
                            validate_extern_port_ext(
                                ep,
                                &ctx.top_params,
                                &ctx.top_var_types,
                                &ctx,
                            )?;
                            meta.extern_ports.push(extern_port_to_meta(ep));
                        }
                        VocabItem::Assume(a) => {
                            check_stratification_expr(
                                &a.expr,
                                &ctx.top_params,
                                &ctx.top_var_types,
                                &ctx,
                            )?;
                        }
                        VocabItem::Invariant(inv) => {
                            check_stratification_expr(
                                inv,
                                &ctx.top_params,
                                &ctx.top_var_types,
                                &ctx,
                            )?;
                        }
                        VocabItem::Label(_) => {}
                    }
                }
                typecheck_vocab_block(vb, &ctx.top_params, &ctx)?;
            }
            _ => {}
        }
    }

    // Pass 2: Collect machines first so `compose` validation can inspect every child machine!
    let mut machines_by_name: BTreeMap<String, &MachineSpec> = BTreeMap::new();
    for item in &file.items {
        if let TopItem::Machine(m) = item {
            machines_by_name.insert(m.name.node.clone(), m);
        }
    }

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
                validate_pure_ext(p, &ctx, &mut meta)?;
                pures.push(p);
            }
            TopItem::Machine(m) => {
                validate_machine_ext(m, &ctx, &mut meta)?;
                machines.push(m);
            }
            TopItem::Stream(s) => {
                validate_stream_ext(s, &ctx, &mut meta)?;
                streams.push(s);
            }
            TopItem::Relate(r) => {
                validate_relate_ext(r, &ctx, &mut meta)?;
                relates.push(r);
            }
            TopItem::Protocol(pr) => {
                validate_protocol_ext(pr, &ctx, &mut meta)?;
                protocols.push(pr);
            }
            TopItem::Compose(c) => {
                validate_compose_ext(c, &machines_by_name, &ctx, &mut meta)?;
                composes.push(c);
            }
            TopItem::Crn(crn) => {
                validate_crn_ext(crn, &ctx, &mut meta)?;
                crns.push(crn);
            }
            TopItem::Hyperproperty(hp) => {
                meta.has_hyperproperty = true;
                check_stratification_hyper_body(
                    &hp.body,
                    &ctx.top_params,
                    &ctx.top_var_types,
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

    let declared_targets: BTreeSet<&str> = pures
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
        typecheck_hyperproperty_block(hp, file, &ctx)?;
    }

    // Pass 3: Pick primary item deterministically from behavioral items ONLY, build CheckOutput,
    // and validate EVERY DeployBlock in `deploy_map`!
    let mut validated_deploys: BTreeSet<&str> = BTreeSet::new();

    let mut result = if let Some(&comp) = composes.first() {
        build_ext_compose_output(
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
        build_ext_machine_output(m, deploy, &ctx, meta)?
    } else if let Some(&s) = streams.first() {
        let deploy = deploy_map.get(s.name.node.as_str()).copied();
        if deploy.is_some() {
            validated_deploys.insert(s.name.node.as_str());
        }
        build_ext_stream_output(s, deploy, &ctx, meta)?
    } else if let Some(&pr) = protocols.first() {
        let deploy = deploy_map.get(pr.name.node.as_str()).copied();
        if deploy.is_some() {
            validated_deploys.insert(pr.name.node.as_str());
        }
        build_ext_protocol_output(pr, deploy, &ctx, meta)?
    } else if let Some(&crn) = crns.first() {
        let deploy = deploy_map.get(crn.name.node.as_str()).copied();
        if deploy.is_some() {
            validated_deploys.insert(crn.name.node.as_str());
        }
        build_ext_crn_output(crn, deploy, &ctx, meta)?
    } else if let Some(&r) = relates.first() {
        let deploy = deploy_map.get(r.name.node.as_str()).copied();
        if deploy.is_some() {
            validated_deploys.insert(r.name.node.as_str());
        }
        build_ext_relate_output(r, deploy, &ctx, meta)?
    } else if let Some(&p) = pures.first() {
        let deploy = deploy_map.get(p.name.node.as_str()).copied();
        if deploy.is_some() {
            validated_deploys.insert(p.name.node.as_str());
        }
        build_ext_pure_output(p, deploy, &ctx, meta)?
    } else if let Some(&vname) = vocab_names.first() {
        meta.spec_kind = ExtendedSpecKind::Vocab;
        non_executable_vocab_output(vname, meta)
    } else if let Some(&def_blk) = defaults_blocks.first() {
        meta.spec_kind = ExtendedSpecKind::Vocab;
        non_executable_vocab_output(&def_blk.name.node, meta)
    } else {
        return Err(SpecError::VacuousSpec {
            span: Span::new(1, 1, 0, 0),
            message: "file contains no specification, machine, stream, relate, protocol, compose, crn, vocab, or defaults block".to_string(),
        });
    };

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

    if result.spec_meta.spec_kind != ExtendedSpecKind::Vocab {
        let (lowered_spec, deploy_budget) = super::lower_ext::lower_ext_file_with_vocabs(
            file,
            resolved_vocabs,
            &result.spec_meta,
            &result.lowered,
            result.explicit_effect_budget,
        )?;
        result.lowered_spec = Some(lowered_spec);
        result.deploy_budget = Some(deploy_budget);
    }

    Ok(result)
}

fn non_executable_vocab_output(name: &str, meta: ExtendedSpecMeta) -> CheckOutput {
    CheckOutput {
        spec_name: name.to_string(),
        lowered: LoweredSpec::Pure(LoweredPureSpec {
            name: name.to_string(),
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
        spec_meta: meta,
        lowered_spec: None,
        deploy_budget: None,
    }
}

fn validate_defaults_block(d: &DefaultsBlock) -> Result<(), SpecError> {
    if d.entries.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: d.span,
            message: format!(
                "defaults block '{}' must declare at least one entry",
                d.name.node
            ),
        });
    }
    let mut seen = BTreeSet::new();
    for entry in &d.entries {
        if !seen.insert(entry.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: entry.name.span,
                name: entry.name.node.clone(),
            });
        }
        if entry.kind == DefaultKind::Core && !entry.value {
            return Err(SpecError::InvalidDomain {
                span: entry.span,
                message: format!(
                    "mandatory core constitutional guarantee '{}' cannot be set to false",
                    entry.name.node
                ),
            });
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn validate_remaining_deploys(
    deploy_map: &BTreeMap<&str, &DeployBlock>,
    validated: &BTreeSet<&str>,
    pures: &[&PureSpec],
    machines: &[&MachineSpec],
    streams: &[&StreamSpec],
    relates: &[&RelateSpec],
    protocols: &[&ProtocolBlock],
    crns: &[&CrnSpec],
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    for (&target, &deploy) in deploy_map {
        if validated.contains(target) {
            continue;
        }
        let mut scratch_meta = ExtendedSpecMeta::default();
        if let Some(&p) = pures.iter().find(|p| p.name.node == target) {
            let local_params = extend_params(&ctx.top_params, &p.params);
            let (array_lens, min_n, _) = collect_input_array_lens(&p.inputs, &local_params);
            let _ = validate_and_extract_deploy_meta(
                deploy,
                &local_params,
                &array_lens,
                min_n,
                &mut scratch_meta,
            )?;
        } else if let Some(&m) = machines.iter().find(|m| m.name.node == target) {
            let local_params = extend_params(&ctx.top_params, &m.params);
            let (_, wc) =
                build_state_fields(&m.states, &local_params, ctx, &mut scratch_meta, None, 0)?;
            let mut array_lens = HashMap::new();
            for st in &m.states {
                if let Some(b) = type_len_bounds(&st.ty.node, &local_params) {
                    array_lens.insert(st.name.node.clone(), b);
                }
            }
            let _ = validate_and_extract_deploy_meta(
                deploy,
                &local_params,
                &array_lens,
                (wc as u64).max(1),
                &mut scratch_meta,
            )?;
        } else if let Some(&s) = streams.iter().find(|s| s.name.node == target) {
            let local_params = extend_params(&ctx.top_params, &s.params);
            let (mut array_lens, min_n, max_n) = collect_input_array_lens(&s.inputs, &local_params);
            for st in &s.states {
                if let Some(b) = type_len_bounds(&st.ty.node, &local_params) {
                    array_lens.insert(st.name.node.clone(), b);
                }
            }
            let extracted = validate_and_extract_deploy_meta(
                deploy,
                &local_params,
                &array_lens,
                min_n,
                &mut scratch_meta,
            )?;
            if let Some(ref ws) = s.within_steps
                && let WithinStepsBound::Finite(ref expr) = ws.bound
                && let Some(dep_b) = extracted.step_budget
            {
                let within_b = lower_ext_budget_expr(expr, &local_params, &array_lens)?;
                check_deploy_within_stream_bound(
                    &s.name.node,
                    dep_b,
                    within_b,
                    min_n,
                    max_n,
                    deploy.span,
                )?;
            }
        } else if let Some(&r) = relates.iter().find(|r| r.name.node == target) {
            let local_params = extend_params(&ctx.top_params, &r.params);
            let mut array_lens = HashMap::new();
            let mut min_opt: Option<u64> = None;
            for v in [&r.lhs, &r.rhs] {
                if let Some((mn, mx)) = type_len_bounds(&v.ty.node, &local_params) {
                    array_lens.insert(v.name.node.clone(), (mn, mx));
                    min_opt = Some(min_opt.map_or(mn, |cur| cur.min(mn)));
                }
            }
            let _ = validate_and_extract_deploy_meta(
                deploy,
                &local_params,
                &array_lens,
                min_opt.unwrap_or(1),
                &mut scratch_meta,
            )?;
        } else if let Some(&pr) = protocols.iter().find(|pr| pr.name.node == target) {
            let local_params = extend_params(&ctx.top_params, &pr.params);
            let (_, wc) =
                build_state_fields(&pr.states, &local_params, ctx, &mut scratch_meta, None, 0)?;
            let _ = validate_and_extract_deploy_meta(
                deploy,
                &local_params,
                &HashMap::new(),
                (wc as u64).max(1),
                &mut scratch_meta,
            )?;
        } else if let Some(&crn) = crns.iter().find(|c| c.name.node == target) {
            let local_params = extend_params(&ctx.top_params, &crn.params);
            let (_, pop_wc) = build_crn_population_fields(crn, &local_params, ctx)?;
            let (_, state_wc) = build_state_fields(
                &crn.states,
                &local_params,
                ctx,
                &mut scratch_meta,
                None,
                pop_wc,
            )?;
            let wc = pop_wc.saturating_add(state_wc);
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

fn collect_input_array_lens(
    inputs: &[crate::ast::VarDecl],
    params: &HashMap<String, u64>,
) -> (HashMap<String, (u64, u64)>, u64, u64) {
    let mut array_lens = HashMap::new();
    let mut min_opt: Option<u64> = None;
    let mut max_opt: Option<u64> = None;
    for inp in inputs {
        if let Some((mn, mx)) = type_len_bounds(&inp.ty.node, params) {
            array_lens.insert(inp.name.node.clone(), (mn, mx));
            // §3.5: Take minimum across ALL input arrays (not just the first!).
            min_opt = Some(min_opt.map_or(mn, |cur| cur.min(mn)));
            max_opt = Some(max_opt.map_or(mx, |cur| cur.max(mx)));
        }
    }
    (array_lens, min_opt.unwrap_or(1), max_opt.unwrap_or(1))
}

/// §4.4 / §3.5: Reject `deploy` raising `budget steps` above stream's `within B steps`!
fn check_deploy_within_stream_bound(
    stream_name: &str,
    deploy_b: BudgetExpr,
    within_b: BudgetExpr,
    min_n: u64,
    max_n: u64,
    span: Span,
) -> Result<(), SpecError> {
    let hi = max_n.max(min_n).min(MAX_ARRAY_LEN);
    for n in min_n..=hi {
        if deploy_b.eval_u128(n) > within_b.eval_u128(n) {
            return Err(SpecError::InvalidDomain {
                span,
                message: format!(
                    "deploy step budget for stream '{stream_name}' ({}) exceeds 'within ... steps' productivity bound ({}) at n={n}",
                    deploy_b.eval_u128(n),
                    within_b.eval_u128(n)
                ),
            });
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

fn validate_struct_decl_ext(
    st: &StructDecl,
    params: &HashMap<String, u64>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    for f in &st.fields {
        validate_type_expr_ext(&f.ty, params, ctx, st.is_linear)?;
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

fn validate_def_decl_ext(
    d: &DefDecl,
    params: &HashMap<String, u64>,
    top_var_types: &BTreeMap<String, TypeExpr>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    let mut local_vt = top_var_types.clone();
    let mut secret_params: HashSet<String> = ctx.all_machine_secret_states.clone();
    for p in &d.params {
        validate_type_expr_ext(&p.ty, params, ctx, false)?;
        local_vt.insert(p.name.node.clone(), p.ty.node.clone());
        if is_secret_type(&p.ty.node, ctx) {
            secret_params.insert(p.name.node.clone());
        } else {
            // Parameter shadows any same-named machine secret state cleanly.
            secret_params.remove(&p.name.node);
        }
    }
    validate_type_expr_ext(&d.ret_ty, params, ctx, false)?;

    // Core #8 stratification inside def body.
    check_stratification_expr(&d.body, params, &local_vt, ctx)?;

    // Core #3 linearity inside def body (§3.2 Bypass #4: `def drop_h(h: linear Handle) -> U64 = 0` rejected!).
    check_def_linearity(d, ctx)?;

    // Core #3 secrecy inside def body: forbid secret side-channels & returning undeclassified secret as public.
    check_expr_no_secret_side_channel(&d.body, &secret_params, &[], ctx)?;
    if !is_secret_type(&d.ret_ty.node, ctx)
        && is_expr_secret(&d.body.node, &secret_params, &[], ctx)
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

fn validate_extern_port_ext(
    ep: &ExternPortDecl,
    params: &HashMap<String, u64>,
    var_types: &BTreeMap<String, TypeExpr>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    for eff in &ep.effects {
        for p in &eff.params {
            validate_type_expr_ext(&p.ty, params, ctx, false)?;
        }
    }
    for ev in &ep.events {
        for p in &ev.params {
            validate_type_expr_ext(&p.ty, params, ctx, false)?;
        }
    }
    for a in &ep.assumes {
        check_stratification_expr(&a.expr, params, var_types, ctx)?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Per-construct extended validators
// ---------------------------------------------------------------------------

fn validate_pure_ext(
    spec: &PureSpec,
    ctx: &ExtContext<'_>,
    meta: &mut ExtendedSpecMeta,
) -> Result<(), SpecError> {
    let mut local_params = ctx.top_params.clone();
    let mut var_types = ctx.top_var_types.clone();
    for uv in &spec.vocab_uses {
        push_unique(&mut meta.vocab_imports, &uv.name.node);
    }
    for p in &spec.params {
        validate_type_expr_ext(&p.ty, &local_params, ctx, false)?;
        check_stratification_expr(&p.expr, &local_params, &var_types, ctx)?;
        if let Some(v) = eval_param_u64(p, &local_params) {
            local_params.insert(p.name.node.clone(), v);
        }
        var_types.insert(p.name.node.clone(), p.ty.node.clone());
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
            message: format!(
                "pure spec '{}' must declare at least one input",
                spec.name.node
            ),
        });
    }
    if spec.outputs.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: spec.span,
            message: format!(
                "pure spec '{}' must declare at least one output",
                spec.name.node
            ),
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
    let mut secret_vars: HashSet<String> = HashSet::new();
    let mut public_inputs: HashSet<String> = HashSet::new();
    let mut public_outputs: HashSet<String> = HashSet::new();
    let mut u64_vars: HashSet<String> = HashSet::new();

    for inp in &spec.inputs {
        validate_type_expr_ext(&inp.ty, &local_params, ctx, false)?;
        var_types.insert(inp.name.node.clone(), inp.ty.node.clone());
        if is_linear_type(&inp.ty.node, ctx) {
            let base_key = canonical_stripped_type_key(&inp.ty.node);
            linear_inputs.insert(inp.name.node.clone(), (inp.span, base_key));
            if let TypeExpr::Named(n) = inp.ty.node.strip_grade() {
                push_unique(&mut meta.linear_types, n);
            }
        }
        if is_secret_type(&inp.ty.node, ctx) {
            secret_vars.insert(inp.name.node.clone());
        } else {
            public_inputs.insert(inp.name.node.clone());
        }
        if matches!(inp.ty.node.strip_grade(), TypeExpr::U64) {
            u64_vars.insert(inp.name.node.clone());
        }
    }
    for out in &spec.outputs {
        validate_type_expr_ext(&out.ty, &local_params, ctx, false)?;
        var_types.insert(out.name.node.clone(), out.ty.node.clone());
        if is_linear_type(&out.ty.node, ctx) {
            let base_key = canonical_stripped_type_key(&out.ty.node);
            linear_outputs.insert(out.name.node.clone(), base_key);
            if let TypeExpr::Named(n) = out.ty.node.strip_grade() {
                push_unique(&mut meta.linear_types, n);
            }
        }
        // §3.3 Bypass #2: Include secret `output`s in `secret_vars` to block 2-output laundering!
        if is_secret_type(&out.ty.node, ctx) {
            secret_vars.insert(out.name.node.clone());
        } else {
            public_outputs.insert(out.name.node.clone());
        }
        if matches!(out.ty.node.strip_grade(), TypeExpr::U64) {
            u64_vars.insert(out.name.node.clone());
        }
    }

    // §3.1: Real expression typechecking and name resolution!
    typecheck_pure_spec(spec, &local_params, ctx)?;

    if !spec.hypers.is_empty() {
        meta.has_hyperproperty = true;
    }

    // Core #8 stratification on all require/ensure/hyper expressions.
    for req in &spec.requires {
        check_stratification_expr(req, &local_params, &var_types, ctx)?;
    }
    for ens in &spec.ensures {
        check_stratification_expr(ens, &local_params, &var_types, ctx)?;
        check_unsigned_lt_zero(ens, &u64_vars)?;
    }
    for h in &spec.hypers {
        check_stratification_hyper_body(&h.body, &local_params, &var_types, ctx)?;
    }

    // Core #3 linearity on pure specs.
    check_pure_linearity(
        &spec.requires,
        &spec.ensures,
        &linear_inputs,
        &linear_outputs,
    )?;

    // Core #3 secrecy on pure specs (§3.3 Bypasses #2, #3, #4, #5).
    if !secret_vars.is_empty() {
        let mut blinding_vars: HashSet<String> =
            spec.entropies.iter().map(|e| e.name.node.clone()).collect();
        for h in &spec.hypers {
            collect_dist_marginalized_vars(&h.body, &mut blinding_vars);
        }
        if let Some(hps) = ctx.hyperprops_by_target.get(&spec.name.node) {
            for hp in hps {
                collect_dist_marginalized_vars(&hp.body, &mut blinding_vars);
            }
        }
        for req in &spec.requires {
            check_pure_require_secrecy(req, &secret_vars, &public_inputs, &local_params, ctx)?;
        }
        for ens in &spec.ensures {
            check_expr_no_secret_side_channel(ens, &secret_vars, &[], ctx)?;
            check_pure_ensure_secrecy(ens, &secret_vars, &public_outputs, &blinding_vars, ctx)?;
        }
    }

    let (array_lens, min_n, _) = collect_input_array_lens(&spec.inputs, &local_params);
    for b in &spec.budgets {
        validate_inline_budget_ext(b, &local_params, &array_lens, min_n)?;
    }

    Ok(())
}

fn validate_machine_ext(
    spec: &MachineSpec,
    ctx: &ExtContext<'_>,
    meta: &mut ExtendedSpecMeta,
) -> Result<(), SpecError> {
    let mut local_params = ctx.top_params.clone();
    let mut var_types = ctx.top_var_types.clone();
    for uv in &spec.vocab_uses {
        push_unique(&mut meta.vocab_imports, &uv.name.node);
    }
    for p in &spec.params {
        validate_type_expr_ext(&p.ty, &local_params, ctx, false)?;
        check_stratification_expr(&p.expr, &local_params, &var_types, ctx)?;
        if let Some(v) = eval_param_u64(p, &local_params) {
            local_params.insert(p.name.node.clone(), v);
        }
        var_types.insert(p.name.node.clone(), p.ty.node.clone());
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
    let mut linear_states: BTreeMap<String, (bool, Span)> = BTreeMap::new();
    let mut state_array_lens: HashMap<String, (u64, u64)> = HashMap::new();
    for st in &spec.states {
        validate_type_expr_ext(&st.ty, &local_params, ctx, false)?;
        if let Some(ref init) = st.init {
            check_stratification_expr(init, &local_params, &var_types, ctx)?;
        }
        var_types.insert(st.name.node.clone(), st.ty.node.clone());
        if let Some(b) = type_len_bounds(&st.ty.node, &local_params) {
            state_array_lens.insert(st.name.node.clone(), b);
        }
        if is_secret_type(&st.ty.node, ctx) {
            secret_states.insert(st.name.node.clone());
        }
        if is_linear_type(&st.ty.node, ctx) || contains_linear_type(&st.ty.node, ctx) {
            linear_states.insert(st.name.node.clone(), (false, st.span));
            if let TypeExpr::Named(n) = st.ty.node.strip_grade() {
                push_unique(&mut meta.linear_types, n);
            }
        }
    }

    let mut effect_param_secrecy: HashMap<String, Vec<bool>> = HashMap::new();
    for eff in &spec.effects {
        let mut secs = Vec::with_capacity(eff.params.len());
        for p in &eff.params {
            validate_type_expr_ext(&p.ty, &local_params, ctx, false)?;
            secs.push(is_secret_type(&p.ty.node, ctx));
            if is_linear_type(&p.ty.node, ctx)
                && let TypeExpr::Named(n) = p.ty.node.strip_grade()
            {
                push_unique(&mut meta.linear_types, n);
            }
        }
        effect_param_secrecy.insert(eff.name.node.clone(), secs);
    }
    for ep in ctx.extern_ports.values() {
        for eff in &ep.effects {
            effect_param_secrecy
                .entry(eff.name.node.clone())
                .or_insert_with(|| {
                    eff.params
                        .iter()
                        .map(|p| is_secret_type(&p.ty.node, ctx))
                        .collect()
                });
        }
    }

    for ep in &spec.extern_ports {
        validate_extern_port_ext(ep, &local_params, &var_types, ctx)?;
        for eff in &ep.effects {
            effect_param_secrecy.insert(
                eff.name.node.clone(),
                eff.params
                    .iter()
                    .map(|p| is_secret_type(&p.ty.node, ctx))
                    .collect(),
            );
        }
        meta.extern_ports.push(extern_port_to_meta(ep));
    }
    for a in &spec.assumes {
        check_stratification_expr(&a.expr, &local_params, &var_types, ctx)?;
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
        check_stratification_expr(&ode.rhs, &local_params, &var_types, ctx)?;
    }
    if !spec.odes.is_empty() {
        meta.has_ode = true;
    }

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
        meta.recover_steps = Some(
            meta.recover_steps
                .map_or(rec.steps, |cur| cur.min(rec.steps)),
        );
    }
    if !spec.hypers.is_empty() {
        meta.has_hyperproperty = true;
    }

    // §3.1: Real machine expression/statement/ode/extern/assume/reply typechecking!
    typecheck_machine_spec(spec, &local_params, ctx)?;

    for inv in &spec.invariants {
        check_stratification_expr(inv, &local_params, &var_types, ctx)?;
    }
    for h in &spec.hypers {
        check_stratification_hyper_body(&h.body, &local_params, &var_types, ctx)?;
    }

    let tainted_state_provenance = collect_machine_linear_state_provenance(&spec.handlers, ctx);
    for h in &spec.handlers {
        validate_handler_ext(
            h,
            &local_params,
            &secret_states,
            &linear_states,
            &tainted_state_provenance,
            &effect_param_secrecy,
            None,
            &var_types,
            ctx,
            meta,
        )?;
    }

    for b in &spec.budgets {
        validate_inline_budget_ext(b, &local_params, &state_array_lens, 1)?;
    }

    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn validate_handler_ext(
    handler: &OnHandler,
    params: &HashMap<String, u64>,
    secret_states: &HashSet<String>,
    linear_states: &BTreeMap<String, (bool, Span)>,
    tainted_state_provenance: &BTreeSet<String>,
    effect_param_secrecy: &HashMap<String, Vec<bool>>,
    reply_audiences: Option<&BTreeSet<String>>,
    var_types: &BTreeMap<String, TypeExpr>,
    ctx: &ExtContext<'_>,
    meta: &mut ExtendedSpecMeta,
) -> Result<(), SpecError> {
    validate_type_expr_ext(&handler.ok_type, params, ctx, false)?;
    if is_linear_type(&handler.ok_type.node, ctx)
        && let TypeExpr::Named(n) = handler.ok_type.node.strip_grade()
    {
        push_unique(&mut meta.linear_types, n);
    }

    let mut linear_env = LinearEnv {
        vars: BTreeMap::new(),
        linear_states: linear_states.clone(),
        field_provenance: BTreeMap::new(),
        tainted_state_provenance: tainted_state_provenance.clone(),
    };
    let mut secret_vars: HashSet<String> = secret_states.clone();
    let mut local_vt = var_types.clone();

    for p in &handler.params {
        validate_type_expr_ext(&p.ty, params, ctx, false)?;
        local_vt.insert(p.name.node.clone(), p.ty.node.clone());
        if is_linear_type(&p.ty.node, ctx) || contains_linear_type(&p.ty.node, ctx) {
            linear_env
                .vars
                .insert(p.name.node.clone(), LinearUsage::new(p.span));
            if let TypeExpr::Named(n) = p.ty.node.strip_grade() {
                push_unique(&mut meta.linear_types, n);
            }
        }
        if is_secret_type(&p.ty.node, ctx) {
            secret_vars.insert(p.name.node.clone());
        } else {
            secret_vars.remove(&p.name.node);
        }
    }

    scan_handler_meta_and_strat(&handler.body, params, &mut local_vt, ctx, meta)?;

    let terminated = check_linearity_stmts(&handler.body, &mut linear_env, ctx)?;
    if !terminated {
        verify_all_linear_consumed(&linear_env.vars, &linear_env.linear_states)?;
    }

    let mut declassified: Vec<DeclassifiedEntry> = Vec::new();
    let mut active_guards: Vec<Expr> = Vec::new();
    let ok_is_secret = is_secret_type(&handler.ok_type.node, ctx);
    let _ = check_secrecy_stmts(
        &handler.body,
        params,
        secret_states,
        effect_param_secrecy,
        ok_is_secret,
        reply_audiences,
        &mut secret_vars,
        &mut declassified,
        &mut active_guards,
        ctx,
    )?;

    Ok(())
}

fn validate_stream_ext(
    spec: &StreamSpec,
    ctx: &ExtContext<'_>,
    meta: &mut ExtendedSpecMeta,
) -> Result<(), SpecError> {
    let mut local_params = ctx.top_params.clone();
    let mut var_types = ctx.top_var_types.clone();
    for uv in &spec.vocab_uses {
        push_unique(&mut meta.vocab_imports, &uv.name.node);
    }
    for p in &spec.params {
        validate_type_expr_ext(&p.ty, &local_params, ctx, false)?;
        check_stratification_expr(&p.expr, &local_params, &var_types, ctx)?;
        if let Some(v) = eval_param_u64(p, &local_params) {
            local_params.insert(p.name.node.clone(), v);
        }
        var_types.insert(p.name.node.clone(), p.ty.node.clone());
    }

    let mut array_lens: HashMap<String, (u64, u64)> = HashMap::new();
    let mut secret_states: HashSet<String> = HashSet::new();
    let mut linear_states: BTreeMap<String, (bool, Span)> = BTreeMap::new();
    for st in &spec.states {
        validate_type_expr_ext(&st.ty, &local_params, ctx, false)?;
        if let Some(ref init) = st.init {
            check_stratification_expr(init, &local_params, &var_types, ctx)?;
        }
        var_types.insert(st.name.node.clone(), st.ty.node.clone());
        if let Some(bounds) = type_len_bounds(&st.ty.node, &local_params) {
            array_lens.insert(st.name.node.clone(), bounds);
        }
        if is_secret_type(&st.ty.node, ctx) {
            secret_states.insert(st.name.node.clone());
        }
        if is_linear_type(&st.ty.node, ctx) || contains_linear_type(&st.ty.node, ctx) {
            linear_states.insert(st.name.node.clone(), (false, st.span));
        }
    }

    let mut linear_inputs: HashMap<String, (Span, String)> = HashMap::new();
    let mut secret_vars: HashSet<String> = secret_states.clone();
    let mut min_input_opt: Option<u64> = None;
    for inp in &spec.inputs {
        validate_type_expr_ext(&inp.ty, &local_params, ctx, false)?;
        var_types.insert(inp.name.node.clone(), inp.ty.node.clone());
        if let Some((mn, mx)) = type_len_bounds(&inp.ty.node, &local_params) {
            array_lens.insert(inp.name.node.clone(), (mn, mx));
            min_input_opt = Some(min_input_opt.map_or(mn, |cur| cur.min(mn)));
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
    }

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
        validate_type_expr_ext(&out.ty, &local_params, ctx, false)?;
        var_types.insert(out.name.node.clone(), out.ty.node.clone());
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
        if is_secret_type(&out.ty.node, ctx) {
            secret_vars.insert(out.name.node.clone());
        } else {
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

    // §3.1: Real stream expression/statement typechecking!
    typecheck_stream_spec(spec, &local_params, ctx)?;

    // §3.5: Hardened productivity check (blocks `!(len(y) > 0)`, tautological `y == y`, dead guards).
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
        if expr_nontrivially_constrains_output(&ens.node, &output_names) {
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
                    if expr_nontrivially_constrains_output(&e.node, &output_names) {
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
                "stream '{}' must define an 'on chunk' reply/emit or non-tautological 'ensure' binding an output",
                spec.name.node
            ),
        });
    }

    let Some(ref ws) = spec.within_steps else {
        return Err(SpecError::NonProductiveStream {
            span: spec.span,
            message: format!(
                "stream '{}' must declare a finite positive 'within <bound> steps' productivity clause",
                spec.name.node
            ),
        });
    };

    let min_n = min_input_opt.unwrap_or(1);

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
            let lowered = lower_ext_budget_expr(expr, &local_params, &array_lens)?;
            let min_eval = eval_budget_ast_min_u128(expr, &local_params, &array_lens, min_n)?;
            if lowered.is_zero() || min_eval == 0 {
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
        check_stratification_expr(inv, &local_params, &var_types, ctx)?;
    }
    for req in &spec.requires {
        check_stratification_expr(req, &local_params, &var_types, ctx)?;
    }
    for ens in &spec.ensures {
        check_stratification_expr(ens, &local_params, &var_types, ctx)?;
    }
    for h in &spec.hypers {
        check_stratification_hyper_body(&h.body, &local_params, &var_types, ctx)?;
    }

    let mut chunk_vt = var_types.clone();
    let mut linear_env = LinearEnv {
        vars: BTreeMap::new(),
        linear_states,
        field_provenance: BTreeMap::new(),
        tainted_state_provenance: BTreeSet::new(),
    };
    for (name, (span, _)) in &linear_inputs {
        linear_env
            .vars
            .insert(name.clone(), LinearUsage::new(*span));
    }
    let mut all_requires: Vec<Spanned<Expr>> = spec.requires.clone();
    let mut all_ensures: Vec<Spanned<Expr>> = spec.ensures.clone();
    let mut declassified: Vec<DeclassifiedEntry> = Vec::new();
    let mut blinding_vars: HashSet<String> =
        spec.entropies.iter().map(|e| e.name.node.clone()).collect();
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
                message: "stream 'require' guard depends on undeclassified secret value"
                    .to_string(),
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
                    check_stratification_expr(e, &local_params, &chunk_vt, ctx)?;
                    check_no_use_after_move(e, &linear_env)?;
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
                    check_stratification_expr(e, &local_params, &chunk_vt, ctx)?;
                    check_no_use_after_move(e, &linear_env)?;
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
                    check_stratification_expr(value, &local_params, &chunk_vt, ctx)?;
                    if let Some(lvl) = infer_expr_spec_level(&value.node, &chunk_vt, ctx) {
                        chunk_vt.insert(name.node.clone(), TypeExpr::Spec { level: Some(lvl) });
                    } else {
                        chunk_vt.remove(&name.node);
                    }
                    check_let_linearity(&name.node, value, *span, &mut linear_env, ctx)?;
                    check_expr_no_secret_side_channel(value, &secret_vars, &declassified, ctx)?;
                    let val_sec = is_expr_secret(&value.node, &secret_vars, &declassified, ctx);
                    declassified.retain(|entry| !entry.vars.contains(&name.node));
                    if val_sec {
                        secret_vars.insert(name.node.clone());
                    } else {
                        secret_vars.remove(&name.node);
                    }
                }
                ChunkStmt::Next {
                    target,
                    value,
                    span,
                } => {
                    check_stratification_lvalue(target, &local_params, &chunk_vt, ctx)?;
                    check_stratification_expr(value, &local_params, &chunk_vt, ctx)?;
                    check_next_linearity(target, value, *span, &mut linear_env, ctx)?;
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
                    declassified.retain(|entry| !entry.vars.contains(target_name));
                    if secret_states.contains(target_name) {
                        secret_vars.insert(target_name.clone());
                    }
                }
                ChunkStmt::Emit { args, .. } => {
                    chunk_has_imperative_linear_sink = true;
                    for a in args {
                        check_stratification_expr(a, &local_params, &chunk_vt, ctx)?;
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
                    check_stratification_expr(value, &local_params, &chunk_vt, ctx)?;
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

    if !linear_env.vars.is_empty() || !linear_env.linear_states.is_empty() {
        let has_declarative_output_ensures = !linear_outputs.is_empty()
            && all_ensures
                .iter()
                .any(|e| expr_mentions_any_var(&e.node, &output_names));
        if chunk_has_imperative_linear_sink || !has_declarative_output_ensures {
            verify_all_linear_consumed(&linear_env.vars, &linear_env.linear_states)?;
        } else {
            let local_only: BTreeMap<String, LinearUsage> = linear_env
                .vars
                .iter()
                .filter(|(k, _)| !linear_inputs.contains_key(*k))
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect();
            verify_all_linear_consumed(&local_only, &linear_env.linear_states)?;
            check_pure_linearity(&all_requires, &all_ensures, &linear_inputs, &linear_outputs)?;
        }
    }

    Ok(())
}

fn validate_relate_ext(
    spec: &RelateSpec,
    ctx: &ExtContext<'_>,
    meta: &mut ExtendedSpecMeta,
) -> Result<(), SpecError> {
    let mut local_params = ctx.top_params.clone();
    let mut var_types = ctx.top_var_types.clone();
    for uv in &spec.vocab_uses {
        push_unique(&mut meta.vocab_imports, &uv.name.node);
    }
    for p in &spec.params {
        validate_type_expr_ext(&p.ty, &local_params, ctx, false)?;
        check_stratification_expr(&p.expr, &local_params, &var_types, ctx)?;
        if let Some(v) = eval_param_u64(p, &local_params) {
            local_params.insert(p.name.node.clone(), v);
        }
        var_types.insert(p.name.node.clone(), p.ty.node.clone());
    }
    validate_type_expr_ext(&spec.lhs.ty, &local_params, ctx, false)?;
    validate_type_expr_ext(&spec.rhs.ty, &local_params, ctx, false)?;
    var_types.insert(spec.lhs.name.node.clone(), spec.lhs.ty.node.clone());
    var_types.insert(spec.rhs.name.node.clone(), spec.rhs.ty.node.clone());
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

    // §3.1: Real relate expression typechecking!
    typecheck_relate_spec(spec, &local_params, ctx)?;

    // §3.2 Bypass #4: Enforce linearity in `relate`!
    check_relate_linearity(spec, ctx)?;

    // §3.3 Bypass #4: Enforce secrecy in `relate`!
    check_relate_secrecy(spec, &local_params, ctx)?;

    for req in &spec.requires {
        check_stratification_expr(req, &local_params, &var_types, ctx)?;
    }
    for ens in &spec.ensures {
        check_stratification_expr(ens, &local_params, &var_types, ctx)?;
    }
    for rt in &spec.roundtrips {
        check_stratification_expr(&rt.expr, &local_params, &var_types, ctx)?;
    }
    for h in &spec.hypers {
        check_stratification_hyper_body(&h.body, &local_params, &var_types, ctx)?;
    }
    Ok(())
}

fn validate_protocol_ext(
    proto: &ProtocolBlock,
    ctx: &ExtContext<'_>,
    meta: &mut ExtendedSpecMeta,
) -> Result<(), SpecError> {
    let mut local_params = ctx.top_params.clone();
    let mut var_types = ctx.top_var_types.clone();
    for uv in &proto.vocab_uses {
        push_unique(&mut meta.vocab_imports, &uv.name.node);
    }
    for p in &proto.params {
        validate_type_expr_ext(&p.ty, &local_params, ctx, false)?;
        check_stratification_expr(&p.expr, &local_params, &var_types, ctx)?;
        if let Some(v) = eval_param_u64(p, &local_params) {
            local_params.insert(p.name.node.clone(), v);
        }
        var_types.insert(p.name.node.clone(), p.ty.node.clone());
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
    let role_set: BTreeSet<&str> = proto.roles.iter().map(|r| r.node.as_str()).collect();
    let mut secret_states: HashSet<String> = HashSet::new();
    let mut linear_states: BTreeMap<String, (bool, Span)> = BTreeMap::new();
    for st in &proto.states {
        validate_type_expr_ext(&st.ty, &local_params, ctx, false)?;
        if let Some(ref init) = st.init {
            check_stratification_expr(init, &local_params, &var_types, ctx)?;
        }
        var_types.insert(st.name.node.clone(), st.ty.node.clone());
        if is_secret_type(&st.ty.node, ctx) {
            secret_states.insert(st.name.node.clone());
        }
        if is_linear_type(&st.ty.node, ctx) || contains_linear_type(&st.ty.node, ctx) {
            linear_states.insert(st.name.node.clone(), (false, st.span));
        }
    }
    let mut effect_param_secrecy: HashMap<String, Vec<bool>> = HashMap::new();
    for eff in &proto.effects {
        let mut secs = Vec::with_capacity(eff.params.len());
        for p in &eff.params {
            validate_type_expr_ext(&p.ty, &local_params, ctx, false)?;
            secs.push(is_secret_type(&p.ty.node, ctx));
        }
        effect_param_secrecy.insert(eff.name.node.clone(), secs);
    }
    if !proto.hypers.is_empty() {
        meta.has_hyperproperty = true;
    }

    // §3.1: Real protocol typechecking!
    typecheck_protocol_block(proto, &local_params, ctx)?;

    for inv in &proto.invariants {
        check_stratification_expr(inv, &local_params, &var_types, ctx)?;
    }
    for h in &proto.hypers {
        check_stratification_hyper_body(&h.body, &local_params, &var_types, ctx)?;
    }

    let empty_taint = BTreeSet::new();
    for step in &proto.steps {
        if !role_set.is_empty() && !role_set.contains(step.from_role.node.as_str()) {
            return Err(SpecError::UnboundIdent {
                span: step.from_role.span,
                name: step.from_role.node.clone(),
            });
        }
        let mut step_reply_audiences = BTreeSet::new();
        for to_r in &step.to_roles {
            if !role_set.is_empty() && !role_set.contains(to_r.node.as_str()) {
                return Err(SpecError::UnboundIdent {
                    span: to_r.span,
                    name: to_r.node.clone(),
                });
            }
            step_reply_audiences.insert(to_r.node.clone());
        }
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
        validate_handler_ext(
            &synth_handler,
            &local_params,
            &secret_states,
            &linear_states,
            &empty_taint,
            &effect_param_secrecy,
            Some(&step_reply_audiences),
            &var_types,
            ctx,
            meta,
        )?;
    }
    Ok(())
}

fn validate_compose_ext(
    comp: &ComposeSpec,
    machines: &BTreeMap<String, &MachineSpec>,
    ctx: &ExtContext<'_>,
    meta: &mut ExtendedSpecMeta,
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
        validate_type_expr_ext(&ch.elem_ty, &ctx.top_params, ctx, false)?;
    }
    for nch in &comp.new_channels {
        validate_type_expr_ext(&nch.elem_ty, &ctx.top_params, ctx, false)?;
    }
    for sp in &comp.spawns {
        for a in &sp.args {
            check_stratification_expr(a, &ctx.top_params, &ctx.top_var_types, ctx)?;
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
            validate_type_expr_ext(&p.ty, &ctx.top_params, ctx, false)?;
        }
    }

    // §3.1: Real compose validation (routes, exposes, cycles, utilities, invariants)!
    typecheck_compose_spec(comp, machines, ctx)?;

    // §3.3 Bypass #4: Compose secret -> public routing & expose secrecy check!
    check_compose_secrecy(comp, machines, ctx)?;

    for u in &comp.utilities {
        let mut u_vt = ctx.top_var_types.clone();
        for p in &u.params {
            validate_type_expr_ext(&p.ty, &ctx.top_params, ctx, false)?;
            u_vt.insert(p.name.node.clone(), p.ty.node.clone());
        }
        check_stratification_expr(&u.expr, &ctx.top_params, &u_vt, ctx)?;
    }
    for ens in &comp.ensures {
        match ens {
            crate::ast::ComposeEnsureClause::Accountable { pred, .. } => {
                check_stratification_expr(pred, &ctx.top_params, &ctx.top_var_types, ctx)?;
            }
            crate::ast::ComposeEnsureClause::Expr(e) => {
                check_stratification_expr(e, &ctx.top_params, &ctx.top_var_types, ctx)?;
            }
            crate::ast::ComposeEnsureClause::IncentiveCompatible { .. }
            | crate::ast::ComposeEnsureClause::NashEquilibrium { .. } => {}
        }
    }
    for inv in &comp.invariants {
        check_stratification_expr(inv, &ctx.top_params, &ctx.top_var_types, ctx)?;
    }
    for h in &comp.hypers {
        check_stratification_hyper_body(&h.body, &ctx.top_params, &ctx.top_var_types, ctx)?;
    }
    if !comp.hypers.is_empty() {
        meta.has_hyperproperty = true;
    }
    let empty_arrs = HashMap::new();
    for b in &comp.budgets {
        validate_inline_budget_ext(b, &ctx.top_params, &empty_arrs, 1)?;
    }
    Ok(())
}

fn validate_crn_ext(
    crn: &CrnSpec,
    ctx: &ExtContext<'_>,
    meta: &mut ExtendedSpecMeta,
) -> Result<(), SpecError> {
    let mut local_params = ctx.top_params.clone();
    let mut var_types = ctx.top_var_types.clone();
    for uv in &crn.vocab_uses {
        push_unique(&mut meta.vocab_imports, &uv.name.node);
    }
    for p in &crn.params {
        validate_type_expr_ext(&p.ty, &local_params, ctx, false)?;
        check_stratification_expr(&p.expr, &local_params, &var_types, ctx)?;
        if let Some(v) = eval_param_u64(p, &local_params) {
            local_params.insert(p.name.node.clone(), v);
        }
        var_types.insert(p.name.node.clone(), p.ty.node.clone());
    }
    if crn.rules.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: crn.span,
            message: format!("crn '{}' must declare at least one 'rule'", crn.name.node),
        });
    }
    let mut secret_states: HashSet<String> = HashSet::new();
    let mut linear_states: BTreeMap<String, (bool, Span)> = BTreeMap::new();
    for st in &crn.states {
        validate_type_expr_ext(&st.ty, &local_params, ctx, false)?;
        if let Some(ref init) = st.init {
            check_stratification_expr(init, &local_params, &var_types, ctx)?;
        }
        var_types.insert(st.name.node.clone(), st.ty.node.clone());
        if is_secret_type(&st.ty.node, ctx) {
            secret_states.insert(st.name.node.clone());
        }
        if is_linear_type(&st.ty.node, ctx) || contains_linear_type(&st.ty.node, ctx) {
            linear_states.insert(st.name.node.clone(), (false, st.span));
        }
    }

    // §3.1: Real CRN validation (positive rates, declared species, handler replies, types)!
    typecheck_crn_spec(crn, &local_params, ctx)?;

    for inv in &crn.invariants {
        check_stratification_expr(inv, &local_params, &var_types, ctx)?;
    }
    for ens in &crn.ensures {
        check_stratification_expr(ens, &local_params, &var_types, ctx)?;
    }
    let empty_eff = HashMap::new();
    let empty_taint = BTreeSet::new();
    for h in &crn.handlers {
        validate_handler_ext(
            h,
            &local_params,
            &secret_states,
            &linear_states,
            &empty_taint,
            &empty_eff,
            None,
            &var_types,
            ctx,
            meta,
        )?;
    }
    Ok(())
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
// Stream Productivity Helpers (§3.5 Hardened)
// ---------------------------------------------------------------------------

fn is_vacuous_stream_ensure(
    expr: &Expr,
    output_names: &HashSet<String>,
    params: &HashMap<String, u64>,
) -> bool {
    is_vacuous_stream_ensure_pol(expr, false, output_names, params)
}

fn is_vacuous_stream_ensure_pol(
    expr: &Expr,
    negated: bool,
    output_names: &HashSet<String>,
    params: &HashMap<String, u64>,
) -> bool {
    if !negated && eval_const_bool_simple(expr, params) == Some(false) {
        return true;
    }
    if negated && eval_const_bool_simple(expr, params) == Some(true) {
        return true;
    }
    match expr {
        Expr::Not(inner) => {
            is_vacuous_stream_ensure_pol(&inner.node, !negated, output_names, params)
        }
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } if !negated => {
            is_vacuous_stream_ensure_pol(&lhs.node, false, output_names, params)
                || is_vacuous_stream_ensure_pol(&rhs.node, false, output_names, params)
        }
        Expr::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
        } if negated => {
            // `!(A || B)` == `!A && !B`
            is_vacuous_stream_ensure_pol(&lhs.node, true, output_names, params)
                || is_vacuous_stream_ensure_pol(&rhs.node, true, output_names, params)
        }
        Expr::Binary { op, lhs, rhs } => {
            let l_is_out_len = is_len_of_any(&lhs.node, output_names);
            let r_is_out_len = is_len_of_any(&rhs.node, output_names);
            let l_const = eval_const_u64_expr(&lhs.node, params);
            let r_const = eval_const_u64_expr(&rhs.node, params);
            let eff_op = if negated {
                match op {
                    BinOp::Eq => BinOp::Ne,
                    BinOp::Ne => BinOp::Eq,
                    BinOp::Lt => BinOp::Ge,
                    BinOp::Le => BinOp::Gt,
                    BinOp::Gt => BinOp::Le,
                    BinOp::Ge => BinOp::Lt,
                    other => *other,
                }
            } else {
                *op
            };
            match eff_op {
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

/// Returns `true` iff `expr` non-tautologically constrains at least one stream output variable
/// (rejecting vacuous tautologies like `y == y`, `!(y != y)`, `y <= y`, `y >= y`, `y == y && true`)!
fn expr_nontrivially_constrains_output(expr: &Expr, output_names: &HashSet<String>) -> bool {
    if is_trivial_tautology(expr) {
        return false;
    }
    match expr {
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => {
            expr_nontrivially_constrains_output(&lhs.node, output_names)
                || expr_nontrivially_constrains_output(&rhs.node, output_names)
        }
        Expr::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
        } => {
            if is_trivial_tautology(&lhs.node) || is_trivial_tautology(&rhs.node) {
                return false;
            }
            expr_nontrivially_constrains_output(&lhs.node, output_names)
                || expr_nontrivially_constrains_output(&rhs.node, output_names)
        }
        _ => expr_mentions_any_var(expr, output_names),
    }
}

fn is_trivial_tautology(expr: &Expr) -> bool {
    match expr {
        Expr::Bool(true) => true,
        Expr::Not(inner) => match &inner.node {
            Expr::Bool(false) => true,
            Expr::Binary {
                op: BinOp::Ne | BinOp::Lt | BinOp::Gt,
                lhs,
                rhs,
            } => expr_eq_span_free(&lhs.node, &rhs.node),
            _ => false,
        },
        Expr::Binary {
            op: BinOp::Eq | BinOp::Le | BinOp::Ge | BinOp::Implies | BinOp::Iff,
            lhs,
            rhs,
        } => expr_eq_span_free(&lhs.node, &rhs.node),
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => is_trivial_tautology(&lhs.node) && is_trivial_tautology(&rhs.node),
        Expr::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
        } => {
            is_trivial_tautology(&lhs.node)
                || is_trivial_tautology(&rhs.node)
                || matches!(&rhs.node, Expr::Not(n) if expr_eq_span_free(&lhs.node, &n.node))
                || matches!(&lhs.node, Expr::Not(n) if expr_eq_span_free(&n.node, &rhs.node))
        }
        _ => false,
    }
}

fn is_len_of_any(expr: &Expr, names: &HashSet<String>) -> bool {
    match expr {
        Expr::Len(a) => names.contains(&a.node),
        Expr::LenExpr(inner) => {
            super::linearity::expr_root_ident(&inner.node).is_some_and(|n| names.contains(n))
        }
        _ => false,
    }
}

pub(super) fn expr_mentions_any_var(expr: &Expr, targets: &HashSet<String>) -> bool {
    let mut vars = HashSet::new();
    collect_expr_var_refs(expr, &mut vars);
    vars.iter().any(|v| targets.contains(v))
}

pub(super) fn collect_expr_var_refs(expr: &Expr, out: &mut HashSet<String>) {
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

pub(super) fn visit_child_exprs(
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

pub(super) fn validate_type_expr_ext(
    ty: &Spanned<TypeExpr>,
    params: &HashMap<String, u64>,
    ctx: &ExtContext<'_>,
    allow_linear_container: bool,
) -> Result<(), SpecError> {
    // §3.4: Validate `Spec<L>` stratification recursively (rejecting bare `Spec` at all levels
    // and `Spec<L>` with `L >= file_level` inside containers too!).
    validate_spec_type_stratification(ty, ctx)?;

    match &ty.node {
        TypeExpr::Graded { linear, inner, .. } => {
            validate_type_expr_ext(inner, params, ctx, allow_linear_container || *linear)
        }
        TypeExpr::Spec { .. } => Ok(()),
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
            // §3.1 / §4.1: `Real +- eps` requires strictly positive error bound `eps > 0`!
            if r.den == 0 || r.num <= 0 {
                return Err(SpecError::InvalidDomain {
                    span: r.span,
                    message: "Real +- eps error bound must be strictly positive (eps > 0, denominator >= 1)"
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
                    message: format!("array maximum length ({mx}) exceeds limit ({MAX_ARRAY_LEN})"),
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
            validate_type_expr_ext(elem, params, ctx, false)?;
            let mn_opt = resolve_dim_opt(&min_len.node, params);
            let mx_opt = resolve_dim_opt(&max_len.node, params);
            if let Some(mx) = mx_opt
                && mx > MAX_ARRAY_LEN
            {
                return Err(SpecError::InvalidDomain {
                    span: ty.span,
                    message: format!("array maximum length ({mx}) exceeds limit ({MAX_ARRAY_LEN})"),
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
                    message: format!("Bytes maximum length ({mx}) exceeds limit ({MAX_ARRAY_LEN})"),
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
            validate_type_expr_ext(key, params, ctx, false)?;
            validate_type_expr_ext(val, params, ctx, false)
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
            validate_type_expr_ext(elem, params, ctx, false)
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
            validate_type_expr_ext(ok, params, ctx, false)?;
            if let Some(e) = err {
                validate_type_expr_ext(e, params, ctx, false)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn validate_inline_budget_ext(
    b: &BudgetClause,
    params: &HashMap<String, u64>,
    array_lens: &HashMap<String, (u64, u64)>,
    min_n: u64,
) -> Result<(), SpecError> {
    match b {
        BudgetClause::Steps { expr, span }
        | BudgetClause::DirSteps { expr, span, .. }
        | BudgetClause::ExpectedSteps { expr, span } => {
            let lowered = lower_ext_budget_expr(expr, params, array_lens)?;
            let min_eval = eval_budget_ast_min_u128(expr, params, array_lens, min_n)?;
            if lowered.is_zero() || min_eval == 0 {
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

/// Evaluates constant U64 expressions following Wrela's total arithmetic semantics
/// (`x / 0 = 0`, `x % 0 = x` — matching `validate.rs`, `GRAMMAR.md`, and `Rv64.lean`!).
pub(super) fn eval_const_u64_expr(expr: &Expr, params: &HashMap<String, u64>) -> Option<u64> {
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
                // §3.4: Exact total Wrela / RV64 REMU semantics: `x % 0 = x`!
                BinOp::Mod => Some(l.checked_rem(r).unwrap_or(l)),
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

fn eval_const_i64_expr(expr: &Expr, params: &HashMap<String, u64>) -> Option<i64> {
    match expr {
        Expr::Int(v) => i64::try_from(*v).ok(),
        Expr::Neg(inner) => match &inner.node {
            Expr::Int(v) if *v == (i64::MAX as u64) + 1 => Some(i64::MIN),
            other => eval_const_i64_expr(other, params)?.checked_neg(),
        },
        Expr::Call { name, args } if name.node == "fixed_raw" && args.len() == 1 => {
            eval_const_i64_expr(&args[0].node, params)
        }
        Expr::Var(n) => params.get(n).and_then(|&v| i64::try_from(v).ok()),
        _ => None,
    }
}

pub(super) fn eval_const_bool_simple(expr: &Expr, params: &HashMap<String, u64>) -> Option<bool> {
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
        TypeExpr::ArrayU64 { min_len, max_len }
        | TypeExpr::Array {
            min_len, max_len, ..
        } => {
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
    structs: &BTreeMap<String, &StructDecl>,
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
                    sum = sum
                        .checked_add(fw)
                        .ok_or_else(|| SpecError::InvalidDomain {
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
            message: format!("type word size ({wc}) exceeds state word limit ({MAX_STATE_WORDS})"),
        });
    }
    Ok(wc)
}

fn approx_base_type(ty: &TypeExpr, params: &HashMap<String, u64>) -> Type {
    match ty.strip_grade() {
        TypeExpr::Bool => Type::Bool,
        TypeExpr::Unit => Type::Unit,
        TypeExpr::Bitset { width } => Type::Bitset {
            width: resolve_dim_opt(&width.node, params)
                .unwrap_or(64)
                .clamp(1, 64),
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

/// Evaluates the minimum possible step budget of `expr` across EVERY referenced array's actual
/// `min_len` (closing §3.5 multi-input `min_n` bypass!).
fn eval_budget_ast_min_u128(
    expr: &BudgetExprAst,
    params: &HashMap<String, u64>,
    array_lens: &HashMap<String, (u64, u64)>,
    fallback_min_n: u64,
) -> Result<u128, SpecError> {
    let mut total: u128 = 0;
    let dim_min =
        |d: &BudgetDim| -> Result<u64, SpecError> {
            match d {
                BudgetDim::Param(p) => {
                    params
                        .get(&p.node)
                        .copied()
                        .ok_or_else(|| SpecError::UnboundIdent {
                            span: p.span,
                            name: p.node.clone(),
                        })
                }
                BudgetDim::Len(a) => array_lens.get(&a.node).map(|&(mn, _)| mn).ok_or_else(|| {
                    SpecError::UnboundIdent {
                        span: a.span,
                        name: a.node.clone(),
                    }
                }),
            }
        };
    for term in &expr.terms {
        let part: u128 = match &term.node {
            BudgetTerm::Linear { num, den, array } => {
                let mn = array_lens
                    .get(&array.node)
                    .map(|&(mn, _)| mn)
                    .ok_or_else(|| SpecError::UnboundIdent {
                        span: array.span,
                        name: array.node.clone(),
                    })?;
                ceil_div_u128_exact((*num as u128) * (mn as u128), *den as u128)
            }
            BudgetTerm::Quadratic {
                coeff,
                array1,
                array2,
            } => {
                let m1 = array_lens
                    .get(&array1.node)
                    .map(|&(mn, _)| mn)
                    .ok_or_else(|| SpecError::UnboundIdent {
                        span: array1.span,
                        name: array1.node.clone(),
                    })?;
                let m2 = array_lens
                    .get(&array2.node)
                    .map(|&(mn, _)| mn)
                    .ok_or_else(|| SpecError::UnboundIdent {
                        span: array2.span,
                        name: array2.node.clone(),
                    })?;
                (*coeff as u128)
                    .checked_mul(m1 as u128)
                    .and_then(|v| v.checked_mul(m2 as u128))
                    .ok_or_else(|| SpecError::InvalidDomain {
                        span: term.span,
                        message: "budget expression quadratic term overflows u128".to_string(),
                    })?
            }
            BudgetTerm::Log2 { coeff, array } => {
                let mn = array_lens
                    .get(&array.node)
                    .map(|&(mn, _)| mn)
                    .ok_or_else(|| SpecError::UnboundIdent {
                        span: array.span,
                        name: array.node.clone(),
                    })?;
                (*coeff as u128) * (nat_log2(mn) as u128)
            }
            BudgetTerm::Const(c) => *c as u128,
            BudgetTerm::DimLinear { num, den, dim } => {
                let mn = dim_min(dim)?;
                ceil_div_u128_exact((*num as u128) * (mn as u128), *den as u128)
            }
            BudgetTerm::DimQuadratic { coeff, dim1, dim2 } => {
                let m1 = dim_min(dim1)?;
                let m2 = dim_min(dim2)?;
                (*coeff as u128)
                    .checked_mul(m1 as u128)
                    .and_then(|v| v.checked_mul(m2 as u128))
                    .ok_or_else(|| SpecError::InvalidDomain {
                        span: term.span,
                        message: "budget expression quadratic term overflows u128".to_string(),
                    })?
            }
            BudgetTerm::DimLog2 { coeff, dim } => {
                let mn = dim_min(dim)?;
                (*coeff as u128) * (nat_log2(mn) as u128)
            }
            BudgetTerm::NLogN {
                num,
                den,
                dim1,
                dim2,
            } => {
                let m1 = dim_min(dim1)?;
                let m2 = dim_min(dim2)?;
                let prod = (*num as u128)
                    .checked_mul(m1 as u128)
                    .and_then(|v| v.checked_mul(nat_log2(m2) as u128))
                    .ok_or_else(|| SpecError::InvalidDomain {
                        span: term.span,
                        message: "budget expression n*log2(n) term overflows u128".to_string(),
                    })?;
                ceil_div_u128_exact(prod, *den as u128)
            }
        };
        total = total
            .checked_add(part)
            .ok_or_else(|| SpecError::InvalidDomain {
                span: term.span,
                message: "budget expression sum overflows u128".to_string(),
            })?;
    }
    let _ = fallback_min_n;
    Ok(total)
}

/// Lowers a v3 budget AST into `BudgetExpr`, validating EVERY referenced array/param exists
/// (closing §3.5 ghost `len(GHOST_ARRAY)`!) and returning `SpecError::InvalidDomain` on any
/// arithmetic overflow (closing §3.5 `add_rat` overflow clamping!).
pub(super) fn lower_ext_budget_expr(
    expr: &BudgetExprAst,
    params: &HashMap<String, u64>,
    array_lens: &HashMap<String, (u64, u64)>,
) -> Result<BudgetExpr, SpecError> {
    let mut lin_num: u128 = 0;
    let mut lin_den: u128 = 1;
    let mut log_mul: u64 = 0;
    let mut quad_mul: u64 = 0;
    let mut const_val: u64 = 0;

    let check_array_exists = |a: &Spanned<String>| -> Result<(), SpecError> {
        if !array_lens.contains_key(&a.node) {
            return Err(SpecError::UnboundIdent {
                span: a.span,
                name: a.node.clone(),
            });
        }
        Ok(())
    };

    for term in &expr.terms {
        match &term.node {
            BudgetTerm::Linear { num, den, array } => {
                if *den == 0 {
                    return Err(SpecError::InvalidDomain {
                        span: term.span,
                        message: "budget denominator must be at least 1".to_string(),
                    });
                }
                check_array_exists(array)?;
                add_rat_checked(
                    &mut lin_num,
                    &mut lin_den,
                    *num as u128,
                    *den as u128,
                    term.span,
                )?;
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
                        let prod = (*num as u128).checked_mul(c as u128).ok_or_else(|| {
                            SpecError::InvalidDomain {
                                span: term.span,
                                message: "budget parameter product overflows u128".to_string(),
                            }
                        })?;
                        let v = ceil_div_u128_exact(prod, *den as u128);
                        let v_u64 = u64::try_from(v).map_err(|_| SpecError::InvalidDomain {
                            span: term.span,
                            message: "budget constant term overflows U64".to_string(),
                        })?;
                        const_val = const_val.checked_add(v_u64).ok_or_else(|| {
                            SpecError::InvalidDomain {
                                span: term.span,
                                message: "budget constant sum overflows U64".to_string(),
                            }
                        })?;
                    }
                    BudgetDim::Len(a) => {
                        check_array_exists(a)?;
                        add_rat_checked(
                            &mut lin_num,
                            &mut lin_den,
                            *num as u128,
                            *den as u128,
                            term.span,
                        )?;
                    }
                }
            }
            BudgetTerm::Quadratic {
                coeff,
                array1,
                array2,
            } => {
                check_array_exists(array1)?;
                check_array_exists(array2)?;
                quad_mul =
                    quad_mul
                        .checked_add(*coeff)
                        .ok_or_else(|| SpecError::InvalidDomain {
                            span: term.span,
                            message: "budget quadratic coefficient overflows U64".to_string(),
                        })?;
            }
            BudgetTerm::DimQuadratic { coeff, dim1, dim2 } => {
                let v1 = eval_budget_dim_checked(dim1, params, array_lens)?;
                let v2 = eval_budget_dim_checked(dim2, params, array_lens)?;
                if let (Some(c1), Some(c2)) = (v1, v2) {
                    let prod = (*coeff as u128)
                        .checked_mul(c1 as u128)
                        .and_then(|v| v.checked_mul(c2 as u128))
                        .ok_or_else(|| SpecError::InvalidDomain {
                            span: term.span,
                            message: "budget quadratic constant overflows u128".to_string(),
                        })?;
                    let v_u64 = u64::try_from(prod).map_err(|_| SpecError::InvalidDomain {
                        span: term.span,
                        message: "budget quadratic constant overflows U64".to_string(),
                    })?;
                    const_val =
                        const_val
                            .checked_add(v_u64)
                            .ok_or_else(|| SpecError::InvalidDomain {
                                span: term.span,
                                message: "budget constant sum overflows U64".to_string(),
                            })?;
                } else {
                    quad_mul =
                        quad_mul
                            .checked_add(*coeff)
                            .ok_or_else(|| SpecError::InvalidDomain {
                                span: term.span,
                                message: "budget quadratic coefficient overflows U64".to_string(),
                            })?;
                }
            }
            BudgetTerm::Log2 { coeff, array } => {
                check_array_exists(array)?;
                log_mul = log_mul
                    .checked_add(*coeff)
                    .ok_or_else(|| SpecError::InvalidDomain {
                        span: term.span,
                        message: "budget log2 coefficient overflows U64".to_string(),
                    })?;
            }
            BudgetTerm::DimLog2 { coeff, dim } => {
                match dim {
                    BudgetDim::Param(p) => {
                        let Some(&c) = params.get(&p.node) else {
                            return Err(SpecError::UnboundIdent {
                                span: p.span,
                                name: p.node.clone(),
                            });
                        };
                        let term_val = coeff.checked_mul(nat_log2(c)).ok_or_else(|| {
                            SpecError::InvalidDomain {
                                span: term.span,
                                message: "budget log2 constant overflows U64".to_string(),
                            }
                        })?;
                        const_val = const_val.checked_add(term_val).ok_or_else(|| {
                            SpecError::InvalidDomain {
                                span: term.span,
                                message: "budget constant sum overflows U64".to_string(),
                            }
                        })?;
                    }
                    BudgetDim::Len(a) => {
                        check_array_exists(a)?;
                        log_mul = log_mul.checked_add(*coeff).ok_or_else(|| {
                            SpecError::InvalidDomain {
                                span: term.span,
                                message: "budget log2 coefficient overflows U64".to_string(),
                            }
                        })?;
                    }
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
                let v1 = eval_budget_dim_checked(dim1, params, array_lens)?;
                let v2 = eval_budget_dim_checked(dim2, params, array_lens)?;
                if let (Some(c1), Some(c2)) = (v1, v2) {
                    let prod = (*num as u128)
                        .checked_mul(c1 as u128)
                        .and_then(|v| v.checked_mul(nat_log2(c2) as u128))
                        .ok_or_else(|| SpecError::InvalidDomain {
                            span: term.span,
                            message: "budget n*log2(n) constant overflows u128".to_string(),
                        })?;
                    let folded = ceil_div_u128_exact(prod, *den as u128);
                    let v_u64 = u64::try_from(folded).map_err(|_| SpecError::InvalidDomain {
                        span: term.span,
                        message: "budget n*log2(n) constant overflows U64".to_string(),
                    })?;
                    const_val =
                        const_val
                            .checked_add(v_u64)
                            .ok_or_else(|| SpecError::InvalidDomain {
                                span: term.span,
                                message: "budget constant sum overflows U64".to_string(),
                            })?;
                } else {
                    let q = ceil_div_u128_exact(*num as u128, *den as u128).max(1);
                    let q_u64 = u64::try_from(q).map_err(|_| SpecError::InvalidDomain {
                        span: term.span,
                        message: "budget n*log2(n) coefficient overflows U64".to_string(),
                    })?;
                    quad_mul =
                        quad_mul
                            .checked_add(q_u64)
                            .ok_or_else(|| SpecError::InvalidDomain {
                                span: term.span,
                                message: "budget quadratic coefficient overflows U64".to_string(),
                            })?;
                }
            }
            BudgetTerm::Const(c) => {
                const_val = const_val
                    .checked_add(*c)
                    .ok_or_else(|| SpecError::InvalidDomain {
                        span: term.span,
                        message: "budget constant sum overflows U64".to_string(),
                    })?;
            }
        }
    }

    let final_num = u64::try_from(lin_num).map_err(|_| SpecError::InvalidDomain {
        span: expr.span,
        message: "reduced linear budget numerator overflows U64".to_string(),
    })?;
    let final_den = u64::try_from(lin_den).map_err(|_| SpecError::InvalidDomain {
        span: expr.span,
        message: "reduced linear budget denominator overflows U64".to_string(),
    })?;

    Ok(BudgetExpr {
        lin_num: final_num,
        lin_den: final_den.max(1),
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
        BudgetDim::Len(a) => {
            let Some(&(mn, mx)) = array_lens.get(&a.node) else {
                return Err(SpecError::UnboundIdent {
                    span: a.span,
                    name: a.node.clone(),
                });
            };
            Ok((mn == mx).then_some(mn))
        }
    }
}

/// §3.5: Exact overflow-checked rational addition (NEVER clamps overflowing u128 fractions to 1/1!).
fn add_rat_checked(
    lin_num: &mut u128,
    lin_den: &mut u128,
    num: u128,
    den: u128,
    span: Span,
) -> Result<(), SpecError> {
    if num == 0 {
        return Ok(());
    }
    let g_in = gcd_u128(num, den).max(1);
    let r_num = num / g_in;
    let r_den = den / g_in;

    let g_den = gcd_u128(*lin_den, r_den).max(1);
    let lhs_mul = r_den / g_den;
    let rhs_mul = *lin_den / g_den;

    let term1 = (*lin_num)
        .checked_mul(lhs_mul)
        .ok_or_else(|| SpecError::InvalidDomain {
            span,
            message: "budget rational numerator arithmetic overflow".to_string(),
        })?;
    let term2 = r_num
        .checked_mul(rhs_mul)
        .ok_or_else(|| SpecError::InvalidDomain {
            span,
            message: "budget rational numerator arithmetic overflow".to_string(),
        })?;
    let new_num = term1
        .checked_add(term2)
        .ok_or_else(|| SpecError::InvalidDomain {
            span,
            message: "budget rational numerator sum overflow".to_string(),
        })?;
    let new_den = (*lin_den)
        .checked_mul(lhs_mul)
        .ok_or_else(|| SpecError::InvalidDomain {
            span,
            message: "budget rational denominator arithmetic overflow".to_string(),
        })?;
    let g_out = gcd_u128(new_num, new_den).max(1);
    *lin_num = new_num / g_out;
    *lin_den = new_den / g_out;
    Ok(())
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

fn apply_inline_ext_budgets(
    budgets: &[BudgetClause],
    params: &HashMap<String, u64>,
    array_lens: &HashMap<String, (u64, u64)>,
    meta: &mut ExtendedSpecMeta,
    step_budget: &mut BudgetExpr,
    explicit_step_budget: &mut Option<BudgetExprAst>,
    explicit_effect_budget: &mut Option<u64>,
) -> Result<(), SpecError> {
    let mut has_explicit_steps = false;
    for b in budgets {
        match b {
            BudgetClause::Steps { expr, .. } => {
                *step_budget = lower_ext_budget_expr(expr, params, array_lens)?;
                *explicit_step_budget = Some(expr.clone());
                has_explicit_steps = true;
            }
            BudgetClause::DirSteps { expr, .. } => {
                if !has_explicit_steps {
                    *step_budget = lower_ext_budget_expr(expr, params, array_lens)?;
                    *explicit_step_budget = Some(expr.clone());
                }
            }
            BudgetClause::ExpectedSteps { expr, .. } => {
                let lowered = lower_ext_budget_expr(expr, params, array_lens)?;
                meta.expected_steps_budget = Some(lowered);
                if !has_explicit_steps {
                    *step_budget = lowered;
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

/// §2.2: Evaluates constant non-zero state initializers (`U64`, `I64`, `Bool`, `Fixed<S>`,
/// `Bitset`, `Enum`, `ArrayLit`, `StructLit`, `Param`) instead of silently zeroing to `vec![0; wc]`!
fn eval_state_init_words(
    ty: &TypeExpr,
    init: &Expr,
    params: &HashMap<String, u64>,
    ctx: &ExtContext<'_>,
    wc: usize,
) -> Vec<u64> {
    let mut words = Vec::with_capacity(wc);
    eval_init_into(ty, init, params, ctx, &mut words);
    if words.len() < wc {
        words.resize(wc, 0);
    } else if words.len() > wc {
        words.truncate(wc);
    }
    words
}

fn eval_init_into(
    ty: &TypeExpr,
    init: &Expr,
    params: &HashMap<String, u64>,
    ctx: &ExtContext<'_>,
    out: &mut Vec<u64>,
) {
    match ty.strip_grade() {
        TypeExpr::Unit => {}
        TypeExpr::Bool => {
            let b = eval_const_bool_simple(init, params).unwrap_or(false);
            out.push(u64::from(b));
        }
        TypeExpr::U64 | TypeExpr::U8 | TypeExpr::Bitset { .. } => {
            let v = eval_const_u64_expr(init, params).unwrap_or(0);
            out.push(v);
        }
        TypeExpr::I64 | TypeExpr::Fixed { .. } => {
            let v = eval_const_i64_expr(init, params)
                .map(|i| i as u64)
                .or_else(|| eval_const_u64_expr(init, params))
                .unwrap_or(0);
            out.push(v);
        }
        TypeExpr::ArrayU64 { .. } => {
            if let Expr::ArrayLit(elems) = init {
                for e in elems {
                    out.push(eval_const_u64_expr(&e.node, params).unwrap_or(0));
                }
            }
        }
        TypeExpr::Array { elem, .. } => {
            if let Expr::ArrayLit(elems) = init {
                for e in elems {
                    eval_init_into(&elem.node, &e.node, params, ctx, out);
                }
            }
        }
        TypeExpr::Named(name) => {
            if let Some(st) = ctx.structs.get(name) {
                if let Expr::StructLit { fields, .. } = init {
                    for decl_f in &st.fields {
                        if let Some((_, val_expr)) = fields
                            .iter()
                            .find(|(fn_s, _)| fn_s.node == decl_f.name.node)
                        {
                            eval_init_into(&decl_f.ty.node, &val_expr.node, params, ctx, out);
                        } else {
                            let fw = type_word_count(
                                &decl_f.ty.node,
                                params,
                                &ctx.structs,
                                0,
                                decl_f.span,
                            )
                            .unwrap_or(1)
                            .max(1);
                            out.extend(std::iter::repeat_n(0u64, fw));
                        }
                    }
                }
            } else if let Some(en) = ctx.enums.get(name) {
                let variant_name = match init {
                    Expr::EnumVariant { variant, .. } => Some(variant.node.as_str()),
                    Expr::Var(v) => Some(v.as_str()),
                    _ => None,
                };
                let tag = variant_name
                    .and_then(|vn| en.variants.iter().position(|v| v.name.node == vn))
                    .unwrap_or(0) as u64;
                out.push(tag);
            } else {
                out.push(eval_const_u64_expr(init, params).unwrap_or(0));
            }
        }
        _ => {
            let v = eval_const_i64_expr(init, params)
                .map(|i| i as u64)
                .or_else(|| eval_const_u64_expr(init, params))
                .unwrap_or(0);
            out.push(v);
        }
    }
}

fn build_state_fields(
    states: &[StateDecl],
    params: &HashMap<String, u64>,
    ctx: &ExtContext<'_>,
    meta: &mut ExtendedSpecMeta,
    prefix: Option<&str>,
    base_word_offset: usize,
) -> Result<(Vec<StateFieldMeta>, usize), SpecError> {
    let mut fields = Vec::new();
    let mut offset = base_word_offset;
    for st in states {
        let wc = type_word_count(&st.ty.node, params, &ctx.structs, 0, st.span)?.max(1);
        let new_offset = offset
            .checked_add(wc)
            .ok_or_else(|| SpecError::InvalidDomain {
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
        let init_words = match &st.init {
            Some(init_expr) => eval_state_init_words(&st.ty.node, &init_expr.node, params, ctx, wc),
            None => vec![0; wc],
        };
        fields.push(StateFieldMeta {
            name: full_name,
            durability: st.durability,
            offset,
            word_count: wc,
            ty: approx_base_type(&st.ty.node, params),
            init_words,
            has_explicit_init: st.init.is_some(),
        });
        offset = new_offset;
    }
    Ok((fields, offset - base_word_offset))
}

fn build_ext_pure_output(
    spec: &PureSpec,
    deploy: Option<&DeployBlock>,
    ctx: &ExtContext<'_>,
    mut meta: ExtendedSpecMeta,
) -> Result<CheckOutput, SpecError> {
    meta.spec_kind = ExtendedSpecKind::Pure;
    let local_params = extend_params(&ctx.top_params, &spec.params);
    let mut array_bounds = Vec::new();
    let mut input_arrays = Vec::new();
    let mut scalar_names = Vec::new();
    let mut array_lens = HashMap::new();
    let mut min_opt: Option<u64> = None;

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
            min_opt = Some(min_opt.map_or(mn, |cur| cur.min(mn)));
        } else {
            scalar_names.push(inp.name.node.clone());
        }
    }

    let min_n = min_opt.unwrap_or(1);
    let mut budget = DEFAULT_PURE_BUDGET;
    let mut explicit_step_budget = None;
    let mut explicit_effect_budget = None;
    apply_inline_ext_budgets(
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
    let out_ty = approx_base_type(&out_first.ty.node, &local_params);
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
        spec_meta: meta,
        lowered_spec: None,
        deploy_budget: None,
    })
}

fn build_ext_relate_output(
    spec: &RelateSpec,
    deploy: Option<&DeployBlock>,
    ctx: &ExtContext<'_>,
    mut meta: ExtendedSpecMeta,
) -> Result<CheckOutput, SpecError> {
    meta.spec_kind = ExtendedSpecKind::Relate;
    let local_params = extend_params(&ctx.top_params, &spec.params);
    let mut array_bounds = Vec::new();
    let mut input_arrays = Vec::new();
    let mut array_lens = HashMap::new();
    let mut min_opt: Option<u64> = None;
    if let Some((mn, mx)) = type_len_bounds(&spec.lhs.ty.node, &local_params) {
        array_bounds.push((mn, mx));
        input_arrays.push(PureArrayMeta {
            name: spec.lhs.name.node.clone(),
            min_len: mn,
            max_len: mx,
        });
        array_lens.insert(spec.lhs.name.node.clone(), (mn, mx));
        min_opt = Some(mn);
    }
    if let Some((mn, mx)) = type_len_bounds(&spec.rhs.ty.node, &local_params) {
        array_lens.insert(spec.rhs.name.node.clone(), (mn, mx));
        min_opt = Some(min_opt.map_or(mn, |cur| cur.min(mn)));
    }
    let min_n = min_opt.unwrap_or(1);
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
            output_type: approx_base_type(&spec.rhs.ty.node, &local_params),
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
        spec_meta: meta,
        lowered_spec: None,
        deploy_budget: None,
    })
}

fn build_ext_machine_output(
    spec: &MachineSpec,
    deploy: Option<&DeployBlock>,
    ctx: &ExtContext<'_>,
    mut meta: ExtendedSpecMeta,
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
            ok_type: approx_base_type(&h.ok_type.node, &local_params),
        })
        .collect();

    let mut state_arrs = HashMap::new();
    for st in &spec.states {
        if let Some(b) = type_len_bounds(&st.ty.node, &local_params) {
            state_arrs.insert(st.name.node.clone(), b);
        }
    }
    let min_n = (state_word_count as u64).max(1);
    let mut budget = DEFAULT_MACHINE_BUDGET;
    let mut explicit_step_budget = None;
    let mut explicit_effect_budget = None;
    apply_inline_ext_budgets(
        &spec.budgets,
        &local_params,
        &state_arrs,
        &mut meta,
        &mut budget,
        &mut explicit_step_budget,
        &mut explicit_effect_budget,
    )?;
    if let Some(d) = deploy {
        let extracted =
            validate_and_extract_deploy_meta(d, &local_params, &state_arrs, min_n, &mut meta)?;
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
        spec_meta: meta,
        lowered_spec: None,
        deploy_budget: None,
    })
}

fn build_ext_stream_output(
    spec: &StreamSpec,
    deploy: Option<&DeployBlock>,
    ctx: &ExtContext<'_>,
    mut meta: ExtendedSpecMeta,
) -> Result<CheckOutput, SpecError> {
    meta.spec_kind = ExtendedSpecKind::Stream;
    let local_params = extend_params(&ctx.top_params, &spec.params);
    let (fields, state_word_count) =
        build_state_fields(&spec.states, &local_params, ctx, &mut meta, None, 0)?;
    let (mut array_lens, min_n, max_n) = collect_input_array_lens(&spec.inputs, &local_params);
    for st in &spec.states {
        if let Some(b) = type_len_bounds(&st.ty.node, &local_params) {
            array_lens.insert(st.name.node.clone(), b);
        }
    }
    let mut budget = meta.stream_within_steps.unwrap_or(DEFAULT_MACHINE_BUDGET);
    let mut explicit_step_budget = None;
    let mut explicit_effect_budget = None;
    if let Some(d) = deploy {
        let extracted =
            validate_and_extract_deploy_meta(d, &local_params, &array_lens, min_n, &mut meta)?;
        if let Some(s) = extracted.step_budget {
            // §4.4 / §3.5: Reject `deploy` raising `budget steps` above `within B steps`!
            if let Some(within_b) = meta.stream_within_steps {
                check_deploy_within_stream_bound(
                    &spec.name.node,
                    s,
                    within_b,
                    min_n,
                    max_n,
                    d.span,
                )?;
            }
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
            .map_or(Type::Unit, |o| approx_base_type(&o.ty.node, &local_params)),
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
        spec_meta: meta,
        lowered_spec: None,
        deploy_budget: None,
    })
}

fn build_ext_protocol_output(
    proto: &ProtocolBlock,
    deploy: Option<&DeployBlock>,
    ctx: &ExtContext<'_>,
    mut meta: ExtendedSpecMeta,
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
            ok_type: approx_base_type(&s.ok_type.node, &local_params),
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
        spec_meta: meta,
        lowered_spec: None,
        deploy_budget: None,
    })
}

fn build_crn_population_fields(
    crn: &CrnSpec,
    params: &HashMap<String, u64>,
    ctx: &ExtContext<'_>,
) -> Result<(Vec<StateFieldMeta>, usize), SpecError> {
    let mut fields = Vec::with_capacity(crn.populations.len());
    let mut offset = 0usize;
    for pop in &crn.populations {
        let species_enum = crn
            .enums
            .iter()
            .find(|e| e.name.node == pop.species.node)
            .or_else(|| ctx.enums.get(&pop.species.node).copied());
        let wc = species_enum.map_or(1, |ed| ed.variants.len().max(1));
        let new_offset = offset
            .checked_add(wc)
            .ok_or_else(|| SpecError::InvalidDomain {
                span: pop.span,
                message: format!(
                    "CRN population '{}' overflows state word budget",
                    pop.name.node
                ),
            })?;
        if new_offset > MAX_STATE_WORDS {
            return Err(SpecError::InvalidDomain {
                span: pop.span,
                message: format!(
                    "CRN '{}' total state words ({new_offset}) exceeds limit ({MAX_STATE_WORDS})",
                    crn.name.node
                ),
            });
        }
        let cap_val = pop
            .cap
            .as_ref()
            .and_then(|d| resolve_dim_opt(&d.node, params))
            .unwrap_or(1);
        let mut init_words = vec![0u64; wc];
        if let Some(first) = init_words.first_mut() {
            *first = cap_val;
        }
        let ty = if wc == 1 {
            Type::U64
        } else {
            Type::ArrayU64 {
                min_len: wc as u64,
                max_len: wc as u64,
            }
        };
        fields.push(StateFieldMeta {
            name: pop.name.node.clone(),
            durability: crate::ast::Durability::Durable,
            offset,
            word_count: wc,
            ty,
            init_words,
            has_explicit_init: false,
        });
        offset = new_offset;
    }
    Ok((fields, offset))
}

fn build_ext_crn_output(
    crn: &CrnSpec,
    deploy: Option<&DeployBlock>,
    ctx: &ExtContext<'_>,
    mut meta: ExtendedSpecMeta,
) -> Result<CheckOutput, SpecError> {
    meta.spec_kind = ExtendedSpecKind::Crn;
    let local_params = extend_params(&ctx.top_params, &crn.params);
    let (mut fields, pop_wc) = build_crn_population_fields(crn, &local_params, ctx)?;
    let (state_fields, state_wc) =
        build_state_fields(&crn.states, &local_params, ctx, &mut meta, None, pop_wc)?;
    fields.extend(state_fields);
    let state_word_count =
        pop_wc
            .checked_add(state_wc)
            .ok_or_else(|| SpecError::InvalidDomain {
                span: crn.span,
                message: format!("CRN '{}' state word count overflows", crn.name.node),
            })?;
    let handler_metas: Vec<HandlerMeta> = crn
        .handlers
        .iter()
        .enumerate()
        .map(|(i, h)| HandlerMeta {
            name: h.name.node.clone(),
            cmd_id: i as u64,
            arg_count: h.params.len(),
            arg_names: h.params.iter().map(|p| p.name.node.clone()).collect(),
            ok_type: approx_base_type(&h.ok_type.node, &local_params),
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
        spec_meta: meta,
        lowered_spec: None,
        deploy_budget: None,
    })
}

fn build_ext_compose_output<'a>(
    comp: &'a ComposeSpec,
    machines: &[&'a MachineSpec],
    deploy_map: &BTreeMap<&'a str, &'a DeployBlock>,
    ctx: &ExtContext<'a>,
    mut meta: ExtendedSpecMeta,
    validated_deploys: &mut BTreeSet<&'a str>,
) -> Result<CheckOutput, SpecError> {
    meta.spec_kind = if comp.is_async {
        ExtendedSpecKind::AsyncCompose
    } else {
        ExtendedSpecKind::Compose
    };
    let mach_map: BTreeMap<&str, &MachineSpec> = machines
        .iter()
        .map(|m| (m.name.node.as_str(), *m))
        .collect();
    let mut alias_to_machine: BTreeMap<&str, &MachineSpec> = BTreeMap::new();

    for sp in &comp.spawns {
        let Some(&m) = mach_map.get(sp.machine.node.as_str()) else {
            return Err(SpecError::InvalidComposition {
                span: sp.machine.span,
                message: format!(
                    "compose '{}' spawns unknown machine '{}'",
                    comp.name.node, sp.machine.node
                ),
            });
        };
        alias_to_machine.insert(sp.alias.node.as_str(), m);
    }

    let mut child_aliases = Vec::new();
    let mut child_machine_names = Vec::new();
    let mut children = Vec::new();
    let mut flattened_fields = Vec::new();
    let mut global_offset = 0usize;
    let empty_arrs = HashMap::new();

    // Include BOTH `use` and deduplicated `spawn` child machines in `children` and
    // `state_word_count` so `v3.rs` matches `ExtendedSpec.extComposeStateSize` and `lower_ext.rs`.
    let mut child_entries: Vec<(&str, &str, Span)> =
        Vec::with_capacity(comp.uses.len() + comp.spawns.len());
    let mut seen_child_aliases: BTreeSet<&str> = BTreeSet::new();
    for u in &comp.uses {
        if seen_child_aliases.insert(u.alias.node.as_str()) {
            child_entries.push((
                u.alias.node.as_str(),
                u.machine.node.as_str(),
                u.machine.span,
            ));
        }
    }
    for sp in &comp.spawns {
        if seen_child_aliases.insert(sp.alias.node.as_str()) {
            child_entries.push((
                sp.alias.node.as_str(),
                sp.machine.node.as_str(),
                sp.machine.span,
            ));
        }
    }

    for (alias, machine_name, machine_span) in child_entries {
        let Some(&m) = mach_map.get(machine_name) else {
            return Err(SpecError::InvalidComposition {
                span: machine_span,
                message: format!(
                    "compose '{}' references unknown machine '{machine_name}'",
                    comp.name.node
                ),
            });
        };
        alias_to_machine.insert(alias, m);
        let local_params = extend_params(&ctx.top_params, &m.params);
        let (child_fields, child_wc) = build_state_fields(
            &m.states,
            &local_params,
            ctx,
            &mut meta,
            Some(alias),
            global_offset,
        )?;
        flattened_fields.extend(child_fields.clone());
        global_offset =
            global_offset
                .checked_add(child_wc)
                .ok_or_else(|| SpecError::InvalidDomain {
                    span: machine_span,
                    message: "compose state word count overflows".to_string(),
                })?;
        if global_offset > MAX_STATE_WORDS {
            return Err(SpecError::InvalidDomain {
                span: machine_span,
                message: format!(
                    "compose '{}' total state words ({global_offset}) exceeds limit ({MAX_STATE_WORDS})",
                    comp.name.node
                ),
            });
        }

        let mut child_budget = DEFAULT_MACHINE_BUDGET;
        let mut child_explicit_steps = None;
        let mut child_explicit_effects = None;
        let mut child_meta = ExtendedSpecMeta::default();
        apply_inline_ext_budgets(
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

        child_aliases.push(alias.to_string());
        child_machine_names.push(machine_name.to_string());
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
                    ok_type: approx_base_type(&h.ok_type.node, &local_params),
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
        .map(|(i, eh)| {
            let ok_ty = alias_to_machine
                .get(eh.dst_alias.node.as_str())
                .and_then(|m| {
                    let local_p = extend_params(&ctx.top_params, &m.params);
                    m.handlers
                        .iter()
                        .find(|h| h.name.node == eh.dst_handler.node)
                        .map(|h| approx_base_type(&h.ok_type.node, &local_p))
                })
                .unwrap_or(Type::U64);
            HandlerMeta {
                name: eh.name.node.clone(),
                cmd_id: i as u64,
                arg_count: eh.params.len(),
                arg_names: eh.params.iter().map(|p| p.name.node.clone()).collect(),
                ok_type: ok_ty,
            }
        })
        .collect();
    // §2.2: Populate real arity and param_names on compose external_effects!
    let external_effects: Vec<EffectMeta> = comp
        .exposed_effects
        .iter()
        .enumerate()
        .map(|(i, ee)| {
            let src_eff = alias_to_machine
                .get(ee.src_alias.node.as_str())
                .and_then(|m| m.effects.iter().find(|e| e.name.node == ee.src_effect.node));
            let (arity, param_names) = src_eff.map_or((0, Vec::new()), |e| {
                (
                    e.params.len(),
                    e.params.iter().map(|p| p.name.node.clone()).collect(),
                )
            });
            EffectMeta {
                name: ee
                    .external_name
                    .as_ref()
                    .map_or_else(|| ee.src_effect.node.clone(), |s| s.node.clone()),
                tag: i as u64,
                arity,
                param_names,
            }
        })
        .collect();

    let effective_max_hops = comp.max_hops.first().map_or(DEFAULT_MAX_HOPS, |m| m.node);
    let min_n = (global_offset as u64).max(1);
    let mut budget = DEFAULT_COMPOSE_BUDGET;
    let mut explicit_step_budget = None;
    let mut explicit_effect_budget = None;

    apply_inline_ext_budgets(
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
        spec_meta: meta,
        lowered_spec: None,
        deploy_budget: None,
    })
}

fn push_unique(list: &mut Vec<String>, item: &str) {
    if !list.iter().any(|x| x == item) {
        list.push(item.to_string());
    }
}
