use std::collections::{HashMap, HashSet};

use crate::ast::{
    BinOp, BudgetExprAst, ComposeSpec, DeployBlock, Expr, HandlerStmt, LValue, MachineSpec,
    OnHandler, PureSpec, ReplyKind, Spanned, SpecError,
};
use crate::token::Span;

use super::validate::{
    BudgetLenPolicy, ChildEnvInfo, Env, ExprMode, TrivialTruth, check_assignable_expr, check_expr,
    check_guard_conjunction, check_non_empty_const_range, collect_equal_to_primary,
    eval_const_bool, eval_const_u64, eval_trivial_truth, resolve_budgets, resolve_type,
    route_graph_has_cycle,
};
use super::{
    ArithOp, CheckOutput, CmpOp, DEFAULT_COMPOSE_BUDGET, DEFAULT_MACHINE_BUDGET, DEFAULT_MAX_HOPS,
    DEFAULT_PURE_BUDGET, EffectMeta, ExtendedSpecKind, ExtendedSpecMeta, HandlerMeta,
    LoweredComposeSpec, LoweredEmitDef, LoweredExposedEffect, LoweredExposedHandler,
    LoweredHandlerDef, LoweredMachineSpec, LoweredPickDef, LoweredPureSpec, LoweredRouteEdge,
    LoweredSpec, LoweredStateUpdate, MAX_ARRAY_LEN, MAX_EFFECT_ARGS, MAX_EFFECTS, MAX_HANDLER_ARGS,
    MAX_HOPS_LIMIT, MAX_PURE_ABI_ARGS, PureArrayMeta, StateFieldMeta, TiePolicy, Type, WExpr,
    WPred,
};

// ---------------------------------------------------------------------------
// Pure specification checking & direct lowering
// ---------------------------------------------------------------------------

pub(super) fn check_pure_spec(
    spec: &PureSpec,
    deploy: Option<&DeployBlock>,
) -> Result<CheckOutput, SpecError> {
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
            message: format!("pure spec '{}' must declare an output", spec.name.node),
        });
    }
    if spec.outputs.len() > 1 {
        return Err(SpecError::Parse {
            span: spec.outputs[1].span,
            message: format!("pure spec '{}' may declare only one output", spec.name.node),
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
    if spec.ties.len() > 1 {
        return Err(SpecError::Parse {
            span: spec.ties[1].span,
            message: format!(
                "pure spec '{}' may declare at most one 'tie' clause",
                spec.name.node
            ),
        });
    }

    let empty_params = HashMap::new();
    let mut env = Env::new(ExprMode::Pure {
        output_allowed: false,
    });

    let mut input_arrays: Vec<PureArrayMeta> = Vec::new();
    let mut array_bounds: Vec<(u64, u64)> = Vec::new();
    let mut array_index_map: HashMap<String, usize> = HashMap::new();
    let mut scalar_names: Vec<String> = Vec::new();
    let mut scalar_index_map: HashMap<String, (usize, Type)> = HashMap::new();
    let mut total_max_array_words: u64 = 0;

    for inp in &spec.inputs {
        let ty = resolve_type(&inp.ty, &empty_params)?;
        match ty {
            Type::ArrayU64 { min_len, max_len } => {
                total_max_array_words =
                    total_max_array_words.checked_add(max_len).ok_or_else(|| {
                        SpecError::InvalidDomain {
                            span: inp.ty.span,
                            message: "total input array length overflows U64".to_string(),
                        }
                    })?;
                if total_max_array_words > MAX_ARRAY_LEN {
                    return Err(SpecError::InvalidDomain {
                        span: inp.ty.span,
                        message: format!(
                            "sum of input array max lengths ({total_max_array_words}) exceeds ABI limit ({MAX_ARRAY_LEN})"
                        ),
                    });
                }
                let arr_idx = input_arrays.len();
                array_index_map.insert(inp.name.node.clone(), arr_idx);
                array_bounds.push((min_len, max_len));
                input_arrays.push(PureArrayMeta {
                    name: inp.name.node.clone(),
                    min_len,
                    max_len,
                });
            }
            Type::U64 | Type::Bool => {
                let s_idx = scalar_names.len();
                scalar_index_map.insert(inp.name.node.clone(), (s_idx, ty));
                scalar_names.push(inp.name.node.clone());
            }
            other => {
                return Err(SpecError::Type {
                    span: inp.ty.span,
                    message: format!(
                        "pure input '{}' cannot have type {other}; expected U64, Bool, or Array<U64>[min..max]",
                        inp.name.node
                    ),
                });
            }
        }
        env.insert_var(&inp.name, ty)?;
    }

    if input_arrays.len() + scalar_names.len() > MAX_PURE_ABI_ARGS {
        return Err(SpecError::InvalidDomain {
            span: spec.span,
            message: format!(
                "pure spec '{}' has {} inputs (arrays + scalars), exceeding ABI register limit ({MAX_PURE_ABI_ARGS})",
                spec.name.node,
                input_arrays.len() + scalar_names.len()
            ),
        });
    }

    let out_decl = &spec.outputs[0];
    let out_ty = resolve_type(&out_decl.ty, &empty_params)?;
    let (out_words, out_is_array) = match out_ty {
        Type::U64 | Type::Bool => (1usize, false),
        Type::ArrayU64 { min_len, max_len } => {
            if min_len != max_len {
                return Err(SpecError::InvalidDomain {
                    span: out_decl.ty.span,
                    message: format!(
                        "pure array output '{}' must have fixed size [N], found [{min_len}..{max_len}]",
                        out_decl.name.node
                    ),
                });
            }
            (min_len as usize, true)
        }
        other => {
            return Err(SpecError::Type {
                span: out_decl.ty.span,
                message: format!(
                    "pure output '{}' cannot have type {other}; expected U64, Bool, or fixed-size Array<U64>[N]",
                    out_decl.name.node
                ),
            });
        }
    };

    let tie = spec
        .ties
        .first()
        .map_or(TiePolicy::Any, |t| TiePolicy::from(t.node));
    if out_is_array && tie != TiePolicy::Any {
        return Err(SpecError::InvalidDomain {
            span: spec.ties[0].span,
            message: "array outputs only support 'tie any' (or no tie clause)".to_string(),
        });
    }

    // Typecheck requires BEFORE inserting output into env (requires may only mention inputs).
    for req in &spec.requires {
        let ty = check_expr(req, &mut env)?;
        if ty != Type::Bool {
            return Err(SpecError::Type {
                span: req.span,
                message: format!("'require' clause must have type Bool, found {ty}"),
            });
        }
    }
    check_guard_conjunction(&spec.requires, &env, "require", false)?;

    // Register output for ensures.
    env.mode = ExprMode::Pure {
        output_allowed: true,
    };
    env.output_name = Some(out_decl.name.node.clone());
    env.insert_var(&out_decl.name, out_ty)?;

    for ens in &spec.ensures {
        let ty = check_expr(ens, &mut env)?;
        if ty != Type::Bool {
            return Err(SpecError::Type {
                span: ens.span,
                message: format!("'ensure' clause must have type Bool, found {ty}"),
            });
        }
    }
    check_guard_conjunction(&spec.ensures, &env, "ensure", true)?;

    let equal_to_primary = input_arrays
        .first()
        .map(|primary| collect_equal_to_primary(&spec.requires, &primary.name))
        .unwrap_or_default();
    let budget_policy = BudgetLenPolicy::Pure {
        input_arrays: &input_arrays,
        scalars: &scalar_index_map,
        output_name: &out_decl.name.node,
        equal_to_primary,
    };
    let min_n = array_bounds.first().map_or(1, |&(min_len, _)| min_len);
    let budgets = resolve_budgets(
        &spec.name.node,
        &spec.budgets,
        deploy,
        &budget_policy,
        min_n,
        false,
        DEFAULT_PURE_BUDGET,
    )?;

    // Direct open-world AST lowering into WrelaCore.Semantics.PureSpecDef.
    let lower_ctx = LowerCtx::Pure {
        arrays: &array_index_map,
        scalars: &scalar_index_map,
        output_name: &out_decl.name.node,
        output_type: out_ty,
        out_words,
    };

    let mut lowered_requires = Vec::new();
    // Implicit 0/1 domain constraint for Bool scalar inputs.
    for (s_idx, name) in scalar_names.iter().enumerate() {
        if let Some(&(_, Type::Bool)) = scalar_index_map.get(name) {
            lowered_requires.push(WPred::Cmp {
                op: CmpOp::Le,
                lhs: Box::new(WExpr::Scalar(s_idx)),
                rhs: Box::new(WExpr::Lit(1)),
            });
        }
    }
    let mut bvars = Vec::new();
    for req in &spec.requires {
        lowered_requires.push(lower_pred(&req.node, &lower_ctx, &mut bvars));
    }

    let mut lowered_ensures = Vec::new();
    if out_ty == Type::Bool {
        lowered_ensures.push(WPred::Cmp {
            op: CmpOp::Le,
            lhs: Box::new(WExpr::OutWord(0)),
            rhs: Box::new(WExpr::Lit(1)),
        });
    }
    for ens in &spec.ensures {
        lowered_ensures.push(lower_pred(&ens.node, &lower_ctx, &mut bvars));
    }

    let lowered = LoweredSpec::Pure(LoweredPureSpec {
        name: spec.name.node.clone(),
        array_bounds,
        input_arrays,
        scalar_count: scalar_names.len(),
        scalar_names,
        output_name: out_decl.name.node.clone(),
        output_type: out_ty,
        out_words,
        out_is_array,
        requires: lowered_requires,
        ensures: lowered_ensures,
        tie,
        budget: budgets.steps,
    });

    Ok(CheckOutput {
        spec_name: spec.name.node.clone(),
        lowered,
        explicit_step_budget: budgets.explicit_steps,
        explicit_effect_budget: None,
        effective_max_hops: None,
        spec_meta: ExtendedSpecMeta {
            spec_kind: ExtendedSpecKind::Pure,
            ..ExtendedSpecMeta::default()
        },
        lowered_spec: None,
        deploy_budget: None,
    })
}

// ---------------------------------------------------------------------------
// Machine specification checking & direct lowering
// ---------------------------------------------------------------------------

struct CheckedMachineInternal {
    lowered: LoweredMachineSpec,
    params: HashMap<String, u64>,
    effect_param_types: Vec<Vec<Type>>,
    handler_param_types: Vec<Vec<Type>>,
    explicit_steps: Option<BudgetExprAst>,
    explicit_effects: Option<u64>,
}

pub(super) fn check_machine_spec(
    spec: &MachineSpec,
    deploy: Option<&DeployBlock>,
) -> Result<CheckOutput, SpecError> {
    let checked = check_machine_internal(spec, deploy)?;
    Ok(CheckOutput {
        spec_name: spec.name.node.clone(),
        lowered: LoweredSpec::Machine(checked.lowered),
        explicit_step_budget: checked.explicit_steps,
        explicit_effect_budget: checked.explicit_effects,
        effective_max_hops: None,
        spec_meta: ExtendedSpecMeta {
            spec_kind: ExtendedSpecKind::Machine,
            ..ExtendedSpecMeta::default()
        },
        lowered_spec: None,
        deploy_budget: None,
    })
}

fn check_machine_internal(
    spec: &MachineSpec,
    deploy: Option<&DeployBlock>,
) -> Result<CheckedMachineInternal, SpecError> {
    if spec.handlers.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: spec.span,
            message: format!(
                "machine '{}' must declare at least one 'on' handler",
                spec.name.node
            ),
        });
    }

    let mut env = Env::new(ExprMode::Machine);
    for p in &spec.params {
        env.insert_var(&p.name, Type::U64)?;
        env.consts.insert(p.name.node.clone(), p.value);
    }

    // Parameter-only environment for evaluating state initializers.
    let mut param_only_env = Env::new(ExprMode::Machine);
    param_only_env.vars = env.vars.clone();
    param_only_env.consts = env.consts.clone();

    let mut fields: Vec<StateFieldMeta> = Vec::new();
    let mut field_map: HashMap<String, (usize, Type)> = HashMap::new();
    let mut state_word_offset: usize = 0;

    for st in &spec.states {
        let ty = resolve_type(&st.ty, &env.consts)?;
        let word_count = match ty {
            Type::U64 | Type::Bool | Type::Bitset { .. } => 1usize,
            Type::ArrayU64 { min_len, max_len } => {
                if min_len != max_len {
                    return Err(SpecError::InvalidDomain {
                        span: st.ty.span,
                        message: format!(
                            "state array '{}' must have fixed size [N], found [{min_len}..{max_len}]",
                            st.name.node
                        ),
                    });
                }
                min_len as usize
            }
            Type::Unit => {
                return Err(SpecError::Type {
                    span: st.ty.span,
                    message: format!("state variable '{}' cannot have type Unit", st.name.node),
                });
            }
        };

        let (init_words, has_explicit_init) = if let Some(ref init_expr) = st.init {
            if let (Type::ArrayU64 { .. }, Expr::ArrayLit(elems)) = (ty, &init_expr.node) {
                if elems.len() != word_count {
                    return Err(SpecError::InvalidDomain {
                        span: init_expr.span,
                        message: format!(
                            "state array '{}' initializer has {} element(s), expected {}",
                            st.name.node,
                            elems.len(),
                            word_count
                        ),
                    });
                }
                let mut words = Vec::with_capacity(word_count);
                for elem in elems {
                    check_assignable_expr(elem, Type::U64, &mut param_only_env)?;
                    let v = eval_const_u64(&elem.node, &param_only_env).ok_or_else(|| {
                        SpecError::InvalidDomain {
                            span: elem.span,
                            message: format!(
                                "state '{}' initializer element must be a compile-time constant",
                                st.name.node
                            ),
                        }
                    })?;
                    words.push(v);
                }
                (words, true)
            } else {
                let init_ty = match ty {
                    Type::ArrayU64 { .. } => {
                        check_assignable_expr(init_expr, Type::U64, &mut param_only_env)?;
                        Type::U64
                    }
                    other => {
                        check_assignable_expr(init_expr, other, &mut param_only_env)?;
                        other
                    }
                };
                let word = match init_ty {
                    Type::Bool => {
                        let b =
                            eval_const_bool(&init_expr.node, &param_only_env).ok_or_else(|| {
                                SpecError::InvalidDomain {
                                    span: init_expr.span,
                                    message: format!(
                                        "state '{}' initializer must be a compile-time constant",
                                        st.name.node
                                    ),
                                }
                            })?;
                        u64::from(b)
                    }
                    _ => {
                        let v =
                            eval_const_u64(&init_expr.node, &param_only_env).ok_or_else(|| {
                                SpecError::InvalidDomain {
                                    span: init_expr.span,
                                    message: format!(
                                        "state '{}' initializer must be a compile-time constant",
                                        st.name.node
                                    ),
                                }
                            })?;
                        if let Type::Bitset { width } = ty
                            && width < 64
                            && (v >> width) != 0
                        {
                            return Err(SpecError::InvalidDomain {
                                span: init_expr.span,
                                message: format!(
                                    "initial bitset value 0x{v:x} for '{}' sets bits >= width {width}",
                                    st.name.node
                                ),
                            });
                        }
                        v
                    }
                };
                (vec![word; word_count], true)
            }
        } else {
            (vec![0u64; word_count], false)
        };

        let field_idx = fields.len();
        env.insert_var(&st.name, ty)?;
        env.state_names
            .insert(st.name.node.clone(), (field_idx, ty));
        field_map.insert(st.name.node.clone(), (field_idx, ty));

        fields.push(StateFieldMeta {
            name: st.name.node.clone(),
            durability: st.durability,
            offset: state_word_offset,
            word_count,
            ty,
            init_words,
            has_explicit_init,
        });
        state_word_offset = state_word_offset.saturating_add(word_count);
    }

    if state_word_offset as u64 > MAX_ARRAY_LEN {
        return Err(SpecError::InvalidDomain {
            span: spec.span,
            message: format!(
                "machine '{}' total state size ({state_word_offset} words) exceeds ABI limit ({MAX_ARRAY_LEN})",
                spec.name.node
            ),
        });
    }

    // Check effect declarations.
    let mut effects: Vec<EffectMeta> = Vec::new();
    let mut effect_map: HashMap<String, (u64, Vec<Type>)> = HashMap::new();
    let mut effect_param_types: Vec<Vec<Type>> = Vec::new();
    for eff in &spec.effects {
        if effect_map.contains_key(&eff.name.node) {
            return Err(SpecError::DuplicateIdent {
                span: eff.name.span,
                name: eff.name.node.clone(),
            });
        }
        if eff.params.len() > MAX_EFFECT_ARGS {
            return Err(SpecError::InvalidDomain {
                span: eff.span,
                message: format!(
                    "effect '{}' declares {} parameters, exceeding ABI limit ({MAX_EFFECT_ARGS})",
                    eff.name.node,
                    eff.params.len()
                ),
            });
        }
        let mut seen_p = HashSet::new();
        let mut p_types = Vec::new();
        let mut p_names = Vec::new();
        for p in &eff.params {
            if !seen_p.insert(p.name.node.as_str()) {
                return Err(SpecError::DuplicateIdent {
                    span: p.name.span,
                    name: p.name.node.clone(),
                });
            }
            let p_ty = resolve_type(&p.ty, &env.consts)?;
            if !matches!(p_ty, Type::U64 | Type::Bool) {
                return Err(SpecError::Type {
                    span: p.ty.span,
                    message: format!(
                        "effect '{}' parameter '{}' must have type U64 or Bool, found {p_ty}",
                        eff.name.node, p.name.node
                    ),
                });
            }
            p_types.push(p_ty);
            p_names.push(p.name.node.clone());
        }
        let tag = effects.len() as u64;
        effect_map.insert(eff.name.node.clone(), (tag, p_types.clone()));
        effect_param_types.push(p_types);
        effects.push(EffectMeta {
            name: eff.name.node.clone(),
            tag,
            arity: eff.params.len(),
            param_names: p_names,
        });
    }

    // Check invariants.
    for inv in &spec.invariants {
        let ty = check_expr(inv, &mut env)?;
        if ty != Type::Bool {
            return Err(SpecError::Type {
                span: inv.span,
                message: format!("'invariant' must have type Bool, found {ty}"),
            });
        }
    }
    check_guard_conjunction(&spec.invariants, &env, "invariant", false)?;

    // Resolve budgets first so we know explicit `max_effects` if declared.
    let budget_policy = BudgetLenPolicy::Machine { env: &env };
    let budgets = resolve_budgets(
        &spec.name.node,
        &spec.budgets,
        deploy,
        &budget_policy,
        state_word_offset as u64,
        true,
        DEFAULT_MACHINE_BUDGET,
    )?;

    // Check and lower handlers.
    let mut seen_handlers: HashSet<&str> = HashSet::new();
    let mut lowered_handlers: Vec<LoweredHandlerDef> = Vec::new();
    let mut handler_metas: Vec<HandlerMeta> = Vec::new();
    let mut handler_param_types: Vec<Vec<Type>> = Vec::new();
    let mut max_observed_emits: u64 = 0;

    for (cmd_idx, h) in spec.handlers.iter().enumerate() {
        if !seen_handlers.insert(h.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: h.name.span,
                name: h.name.node.clone(),
            });
        }
        let (lowered_h, p_types) =
            check_and_lower_handler(h, cmd_idx as u64, &env, &field_map, &effect_map)?;
        let emit_count = lowered_h.emits.len() as u64;
        if emit_count > MAX_EFFECTS {
            return Err(SpecError::InvalidDomain {
                span: h.span,
                message: format!(
                    "handler '{}' emits {emit_count} effects, exceeding ABI limit ({MAX_EFFECTS})",
                    h.name.node
                ),
            });
        }
        if let Some(limit) = budgets.explicit_effects
            && emit_count > limit
        {
            return Err(SpecError::InvalidDomain {
                span: h.span,
                message: format!(
                    "handler '{}' emits {emit_count} effects, exceeding 'budget effects <= {limit}'",
                    h.name.node
                ),
            });
        }
        max_observed_emits = max_observed_emits.max(emit_count);
        handler_metas.push(HandlerMeta {
            name: lowered_h.name.clone(),
            cmd_id: lowered_h.cmd_id,
            arg_count: lowered_h.arg_count,
            arg_names: lowered_h.arg_names.clone(),
            ok_type: lowered_h.ok_type,
        });
        handler_param_types.push(p_types);
        lowered_handlers.push(lowered_h);
    }

    let max_effects = budgets.explicit_effects.unwrap_or(max_observed_emits);

    // Lower invariants (plus implicit Bitset<W> upper-bit invariants for W < 64 and Bool <= 1).
    let inv_ctx = LowerCtx::Machine {
        consts: &env.consts,
        fields: &field_map,
        scalars: &HashMap::new(),
    };
    let mut lowered_invariants = Vec::new();
    for (field_idx, field) in fields.iter().enumerate() {
        match field.ty {
            Type::Bitset { width } if width < 64 => {
                lowered_invariants.push(WPred::ForallR {
                    lo: Box::new(WExpr::Lit(width)),
                    hi: Box::new(WExpr::Lit(64)),
                    body: Box::new(WPred::Cmp {
                        op: CmpOp::Eq,
                        lhs: Box::new(WExpr::Bit {
                            word: Box::new(WExpr::State {
                                field_idx,
                                idx: Box::new(WExpr::Lit(0)),
                            }),
                            bit_idx: Box::new(WExpr::BVar(0)),
                        }),
                        rhs: Box::new(WExpr::Lit(0)),
                    }),
                });
            }
            Type::Bool => {
                lowered_invariants.push(WPred::Cmp {
                    op: CmpOp::Le,
                    lhs: Box::new(WExpr::State {
                        field_idx,
                        idx: Box::new(WExpr::Lit(0)),
                    }),
                    rhs: Box::new(WExpr::Lit(1)),
                });
            }
            _ => {}
        }
    }
    let mut bvars = Vec::new();
    for inv in &spec.invariants {
        lowered_invariants.push(lower_pred(&inv.node, &inv_ctx, &mut bvars));
    }

    Ok(CheckedMachineInternal {
        lowered: LoweredMachineSpec {
            name: spec.name.node.clone(),
            fields,
            state_word_count: state_word_offset,
            invariants: lowered_invariants,
            effects,
            handlers: lowered_handlers,
            handler_metas,
            max_effects,
            budget: budgets.steps,
        },
        params: env.consts,
        effect_param_types,
        handler_param_types,
        explicit_steps: budgets.explicit_steps,
        explicit_effects: budgets.explicit_effects,
    })
}

fn check_and_lower_handler(
    handler: &OnHandler,
    cmd_id: u64,
    base_env: &Env,
    field_map: &HashMap<String, (usize, Type)>,
    effect_map: &HashMap<String, (u64, Vec<Type>)>,
) -> Result<(LoweredHandlerDef, Vec<Type>), SpecError> {
    if handler.params.len() > MAX_HANDLER_ARGS {
        return Err(SpecError::InvalidDomain {
            span: handler.span,
            message: format!(
                "handler '{}' declares {} parameters, exceeding ABI limit ({MAX_HANDLER_ARGS})",
                handler.name.node,
                handler.params.len()
            ),
        });
    }

    let ok_ty = resolve_type(&handler.ok_type, &base_env.consts)?;
    if !matches!(ok_ty, Type::U64 | Type::Bool | Type::Unit) {
        return Err(SpecError::Type {
            span: handler.ok_type.span,
            message: format!(
                "handler '{}' Ok return type must be U64, Bool, or Unit, found {ok_ty}",
                handler.name.node
            ),
        });
    }

    let mut env = Env {
        mode: ExprMode::Machine,
        vars: base_env.vars.clone(),
        consts: base_env.consts.clone(),
        state_names: base_env.state_names.clone(),
        output_name: None,
        children: HashMap::new(),
        depth: 0,
    };

    let mut scalar_map: HashMap<String, (usize, Type)> = HashMap::new();
    let mut param_names = Vec::new();
    let mut param_types = Vec::new();
    for (idx, p) in handler.params.iter().enumerate() {
        let ty = resolve_type(&p.ty, &env.consts)?;
        if !matches!(ty, Type::U64 | Type::Bool) {
            return Err(SpecError::Type {
                span: p.ty.span,
                message: format!(
                    "handler '{}' parameter '{}' must have type U64 or Bool, found {ty}",
                    handler.name.node, p.name.node
                ),
            });
        }
        env.insert_var(&p.name, ty)?;
        scalar_map.insert(p.name.node.clone(), (idx, ty));
        param_names.push(p.name.node.clone());
        param_types.push(ty);
    }

    let lower_ctx = LowerCtx::Machine {
        consts: &base_env.consts,
        fields: field_map,
        scalars: &scalar_map,
    };

    let mut pre_requires_ast: Vec<Spanned<Expr>> = Vec::new();
    let mut post_requires_ast: Vec<Spanned<Expr>> = Vec::new();
    let mut lowered_pre_reqs: Vec<WPred> = Vec::new();
    // Implicit 0/1 domain constraint for Bool handler parameters.
    for (idx, &ty) in param_types.iter().enumerate() {
        if ty == Type::Bool {
            lowered_pre_reqs.push(WPred::Cmp {
                op: CmpOp::Le,
                lhs: Box::new(WExpr::Scalar(idx)),
                rhs: Box::new(WExpr::Lit(1)),
            });
        }
    }
    let mut lowered_pick: Option<LoweredPickDef> = None;
    let mut lowered_post_reqs: Vec<WPred> = Vec::new();
    let mut lowered_updates: Vec<LoweredStateUpdate> = Vec::new();
    let mut lowered_emits: Vec<LoweredEmitDef> = Vec::new();
    let mut lowered_reply: Option<WExpr> = None;

    let mut seen_next = false;
    let mut seen_emit = false;
    let mut seen_reply = false;
    let mut bvars: Vec<(String, Type)> = Vec::new();

    for stmt in &handler.body {
        if seen_reply && !matches!(stmt, HandlerStmt::Label(_)) {
            let span = stmt_span(stmt);
            return Err(SpecError::Parse {
                span,
                message: format!(
                    "handler '{}' must have 'reply' as its final semantic statement",
                    handler.name.node
                ),
            });
        }

        match stmt {
            HandlerStmt::Require(expr) => {
                if seen_next || seen_emit {
                    return Err(SpecError::Parse {
                        span: expr.span,
                        message: format!(
                            "'require' in handler '{}' must precede 'next' and 'emit' statements",
                            handler.name.node
                        ),
                    });
                }
                let ty = check_expr(expr, &mut env)?;
                if ty != Type::Bool {
                    return Err(SpecError::Type {
                        span: expr.span,
                        message: format!("'require' guard must have type Bool, found {ty}"),
                    });
                }
                let pred = lower_pred(&expr.node, &lower_ctx, &mut bvars);
                if lowered_pick.is_none() {
                    pre_requires_ast.push(expr.clone());
                    lowered_pre_reqs.push(pred);
                } else {
                    post_requires_ast.push(expr.clone());
                    lowered_post_reqs.push(pred);
                }
            }
            HandlerStmt::Pick {
                var,
                lo,
                hi,
                pred,
                tie,
                span,
            } => {
                if seen_next || seen_emit {
                    return Err(SpecError::Parse {
                        span: *span,
                        message: format!(
                            "'pick' in handler '{}' must precede 'next' and 'emit' statements",
                            handler.name.node
                        ),
                    });
                }
                if lowered_pick.is_some() {
                    return Err(SpecError::Parse {
                        span: *span,
                        message: format!(
                            "handler '{}' may declare at most one 'pick' statement",
                            handler.name.node
                        ),
                    });
                }
                let lo_ty = check_expr(lo, &mut env)?;
                if lo_ty != Type::U64 {
                    return Err(SpecError::Type {
                        span: lo.span,
                        message: format!("'pick' lower bound must have type U64, found {lo_ty}"),
                    });
                }
                let hi_ty = check_expr(hi, &mut env)?;
                if hi_ty != Type::U64 {
                    return Err(SpecError::Type {
                        span: hi.span,
                        message: format!("'pick' upper bound must have type U64, found {hi_ty}"),
                    });
                }
                check_non_empty_const_range(lo, hi, &env, *span, "pick")?;

                let lo_w = lower_expr(&lo.node, &lower_ctx, &mut bvars);
                let hi_w = lower_expr(&hi.node, &lower_ctx, &mut bvars);

                env.insert_var(var, Type::U64)?;
                bvars.push((var.node.clone(), Type::U64));

                let pred_ty = check_expr(pred, &mut env)?;
                if pred_ty != Type::Bool {
                    return Err(SpecError::Type {
                        span: pred.span,
                        message: format!("'pick' predicate must have type Bool, found {pred_ty}"),
                    });
                }
                if eval_trivial_truth(&pred.node, &env) == TrivialTruth::AlwaysFalse {
                    return Err(SpecError::DeadGuard {
                        span: pred.span,
                        message: "'pick' predicate is trivially false".to_string(),
                    });
                }

                let pred_w = lower_pred(&pred.node, &lower_ctx, &mut bvars);
                let tie_policy = tie.map_or(TiePolicy::Any, TiePolicy::from);
                lowered_pick = Some(LoweredPickDef {
                    lo: lo_w,
                    hi: hi_w,
                    pred: pred_w,
                    tie: tie_policy,
                });
            }
            HandlerStmt::Next {
                target,
                value,
                span,
            } => {
                if seen_emit {
                    return Err(SpecError::Parse {
                        span: *span,
                        message: format!(
                            "'next' in handler '{}' must precede 'emit' statements",
                            handler.name.node
                        ),
                    });
                }
                seen_next = true;
                match target {
                    LValue::Var(name) => {
                        let Some(&(field_idx, state_ty)) = env.state_names.get(&name.node) else {
                            return Err(SpecError::UnboundIdent {
                                span: name.span,
                                name: name.node.clone(),
                            });
                        };
                        if matches!(state_ty, Type::ArrayU64 { .. }) {
                            return Err(SpecError::Type {
                                span: name.span,
                                message: format!(
                                    "array state '{}' must be updated by element index (e.g. '{}[i] = ...')",
                                    name.node, name.node
                                ),
                            });
                        }
                        check_assignable_expr(value, state_ty, &mut env)?;
                        let val_w = if state_ty == Type::Bool {
                            WExpr::Ite {
                                cond: Box::new(lower_pred(&value.node, &lower_ctx, &mut bvars)),
                                then_expr: Box::new(WExpr::Lit(1)),
                                else_expr: Box::new(WExpr::Lit(0)),
                            }
                        } else {
                            lower_expr(&value.node, &lower_ctx, &mut bvars)
                        };
                        lowered_updates.push(LoweredStateUpdate {
                            field_idx,
                            elem_idx: WExpr::Lit(0),
                            value: val_w,
                        });
                    }
                    LValue::Index { array, index, span } => {
                        let Some(&(field_idx, state_ty)) = env.state_names.get(&array.node) else {
                            return Err(SpecError::UnboundIdent {
                                span: array.span,
                                name: array.node.clone(),
                            });
                        };
                        if !matches!(state_ty, Type::ArrayU64 { .. }) {
                            return Err(SpecError::Type {
                                span: *span,
                                message: format!(
                                    "cannot index non-array state '{}' of type {state_ty}",
                                    array.node
                                ),
                            });
                        }
                        let idx_ty = check_expr(index, &mut env)?;
                        if idx_ty != Type::U64 {
                            return Err(SpecError::Type {
                                span: index.span,
                                message: format!("array index must have type U64, found {idx_ty}"),
                            });
                        }
                        let val_ty = check_expr(value, &mut env)?;
                        if val_ty != Type::U64 {
                            return Err(SpecError::Type {
                                span: value.span,
                                message: format!(
                                    "array element update must have type U64, found {val_ty}"
                                ),
                            });
                        }
                        let idx_w = lower_expr(&index.node, &lower_ctx, &mut bvars);
                        let val_w = lower_expr(&value.node, &lower_ctx, &mut bvars);
                        lowered_updates.push(LoweredStateUpdate {
                            field_idx,
                            elem_idx: idx_w,
                            value: val_w,
                        });
                    }
                    LValue::Chain { span, .. } => {
                        return Err(SpecError::Type {
                            span: *span,
                            message: "chained lvalue update is not supported in v2 lowering"
                                .to_string(),
                        });
                    }
                }
            }
            HandlerStmt::Emit { port, args, span } => {
                seen_emit = true;
                let Some((tag, expected_types)) = effect_map.get(&port.node) else {
                    return Err(SpecError::UnboundIdent {
                        span: port.span,
                        name: port.node.clone(),
                    });
                };
                if args.len() != expected_types.len() {
                    return Err(SpecError::Type {
                        span: *span,
                        message: format!(
                            "effect '{}' expects {} argument(s), found {}",
                            port.node,
                            expected_types.len(),
                            args.len()
                        ),
                    });
                }
                let mut lowered_args = Vec::with_capacity(args.len());
                for (arg_expr, &expected_ty) in args.iter().zip(expected_types.iter()) {
                    check_assignable_expr(arg_expr, expected_ty, &mut env)?;
                    let w = if expected_ty == Type::Bool {
                        WExpr::Ite {
                            cond: Box::new(lower_pred(&arg_expr.node, &lower_ctx, &mut bvars)),
                            then_expr: Box::new(WExpr::Lit(1)),
                            else_expr: Box::new(WExpr::Lit(0)),
                        }
                    } else {
                        lower_expr(&arg_expr.node, &lower_ctx, &mut bvars)
                    };
                    lowered_args.push(w);
                }
                lowered_emits.push(LoweredEmitDef {
                    tag: *tag,
                    args: lowered_args,
                });
            }
            HandlerStmt::Reply { kind, span } => {
                seen_reply = true;
                match kind {
                    ReplyKind::Ok(expr) => {
                        check_assignable_expr(expr, ok_ty, &mut env)?;
                        let reply_w = match ok_ty {
                            Type::Unit => WExpr::Lit(0),
                            Type::Bool => WExpr::Ite {
                                cond: Box::new(lower_pred(&expr.node, &lower_ctx, &mut bvars)),
                                then_expr: Box::new(WExpr::Lit(1)),
                                else_expr: Box::new(WExpr::Lit(0)),
                            },
                            _ => lower_expr(&expr.node, &lower_ctx, &mut bvars),
                        };
                        lowered_reply = Some(reply_w);
                    }
                    ReplyKind::Reject => {
                        return Err(SpecError::DeadGuard {
                            span: *span,
                            message: format!(
                                "handler '{}' unconditionally replies 'reject' and can never accept",
                                handler.name.node
                            ),
                        });
                    }
                }
            }
            HandlerStmt::Label(_) => {}
            other => {
                return Err(SpecError::Parse {
                    span: stmt_span(other),
                    message: "extended v3+ handler statement is not supported in v2 lowering"
                        .to_string(),
                });
            }
        }
    }

    let Some(reply_expr) = lowered_reply else {
        return Err(SpecError::MissingReply {
            span: handler.span,
            handler: handler.name.node.clone(),
        });
    };

    // Dead-guard checks across all requires.
    let mut all_reqs = pre_requires_ast;
    all_reqs.extend(post_requires_ast);
    check_guard_conjunction(&all_reqs, &env, "require", false)?;

    Ok((
        LoweredHandlerDef {
            name: handler.name.node.clone(),
            cmd_id,
            arg_count: handler.params.len(),
            arg_names: param_names,
            ok_type: ok_ty,
            requires: lowered_pre_reqs,
            pick: lowered_pick,
            post_reqs: lowered_post_reqs,
            updates: lowered_updates,
            emits: lowered_emits,
            reply: reply_expr,
        },
        param_types,
    ))
}

fn stmt_span(stmt: &HandlerStmt) -> Span {
    match stmt {
        HandlerStmt::Require(e) | HandlerStmt::Ensure(e) => e.span,
        HandlerStmt::Let { span, .. }
        | HandlerStmt::Pick { span, .. }
        | HandlerStmt::Declassify { span, .. }
        | HandlerStmt::PersistBarrier { span }
        | HandlerStmt::Next { span, .. }
        | HandlerStmt::Emit { span, .. }
        | HandlerStmt::If { span, .. }
        | HandlerStmt::Reply { span, .. } => *span,
        HandlerStmt::Label(s) => s.span,
    }
}

// ---------------------------------------------------------------------------
// Compose specification checking & direct lowering
// ---------------------------------------------------------------------------

pub(super) fn check_compose_spec(
    spec: &ComposeSpec,
    machines: &[&MachineSpec],
    deploy_map: &HashMap<&str, &DeployBlock>,
) -> Result<CheckOutput, SpecError> {
    if spec.uses.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: spec.span,
            message: format!(
                "compose '{}' must declare at least one 'use' child machine",
                spec.name.node
            ),
        });
    }
    if spec.exposed_handlers.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: spec.span,
            message: format!(
                "compose '{}' must declare at least one 'expose on' handler",
                spec.name.node
            ),
        });
    }
    if spec.max_hops.len() > 1 {
        return Err(SpecError::Parse {
            span: spec.max_hops[1].span,
            message: format!(
                "compose '{}' may declare at most one 'max_hops' clause",
                spec.name.node
            ),
        });
    }

    let machine_by_name: HashMap<&str, &MachineSpec> = machines
        .iter()
        .map(|m| (m.name.node.as_str(), *m))
        .collect();

    let used_machine_names: HashSet<&str> =
        spec.uses.iter().map(|u| u.machine.node.as_str()).collect();
    for m in machines {
        if !used_machine_names.contains(m.name.node.as_str()) {
            return Err(SpecError::InvalidComposition {
                span: m.span,
                message: format!(
                    "top-level machine '{}' is not referenced by compose '{}'",
                    m.name.node, spec.name.node
                ),
            });
        }
    }
    for (&target, &d) in deploy_map {
        if target != spec.name.node && !used_machine_names.contains(target) {
            return Err(SpecError::InvalidComposition {
                span: d.span,
                message: format!(
                    "deploy block '{target}' targets a machine not referenced by compose '{}'",
                    spec.name.node
                ),
            });
        }
    }

    // Check every referenced machine and instantiate children in `use` declaration order.
    let mut alias_to_idx: HashMap<String, usize> = HashMap::new();
    let mut child_aliases: Vec<String> = Vec::new();
    let mut child_machine_names: Vec<String> = Vec::new();
    let mut checked_children: Vec<CheckedMachineInternal> = Vec::new();
    let mut flattened_fields: Vec<StateFieldMeta> = Vec::new();
    let mut global_word_offset: usize = 0;
    let mut global_field_offset: usize = 0;
    let mut env = Env::new(ExprMode::Compose);

    for u in &spec.uses {
        if alias_to_idx.contains_key(&u.alias.node) {
            return Err(SpecError::DuplicateIdent {
                span: u.alias.span,
                name: u.alias.node.clone(),
            });
        }
        let Some(&mach_ast) = machine_by_name.get(u.machine.node.as_str()) else {
            return Err(SpecError::InvalidComposition {
                span: u.machine.span,
                message: format!(
                    "compose '{}' references unknown machine '{}'",
                    spec.name.node, u.machine.node
                ),
            });
        };
        let child_deploy = deploy_map.get(mach_ast.name.node.as_str()).copied();
        let checked_child = check_machine_internal(mach_ast, child_deploy)?;

        let mut child_field_map: HashMap<String, (usize, Type)> = HashMap::new();
        for (local_f_idx, f) in checked_child.lowered.fields.iter().enumerate() {
            let global_f_idx = global_field_offset + local_f_idx;
            child_field_map.insert(f.name.clone(), (global_f_idx, f.ty));
            flattened_fields.push(StateFieldMeta {
                name: format!("{}.{}", u.alias.node, f.name),
                durability: f.durability,
                offset: global_word_offset + f.offset,
                word_count: f.word_count,
                ty: f.ty,
                init_words: f.init_words.clone(),
                has_explicit_init: f.has_explicit_init,
            });
        }

        global_field_offset += checked_child.lowered.fields.len();
        global_word_offset =
            global_word_offset.saturating_add(checked_child.lowered.state_word_count);

        env.children.insert(
            u.alias.node.clone(),
            ChildEnvInfo {
                params: checked_child.params.clone(),
                fields: child_field_map,
            },
        );

        let child_idx = checked_children.len();
        alias_to_idx.insert(u.alias.node.clone(), child_idx);
        child_aliases.push(u.alias.node.clone());
        child_machine_names.push(u.machine.node.clone());
        checked_children.push(checked_child);
    }

    if global_word_offset as u64 > MAX_ARRAY_LEN {
        return Err(SpecError::InvalidDomain {
            span: spec.span,
            message: format!(
                "compose '{}' total product state size ({global_word_offset} words) exceeds ABI limit ({MAX_ARRAY_LEN})",
                spec.name.node
            ),
        });
    }

    // Validate routes.
    let mut routed_effects: HashSet<(usize, u64)> = HashSet::new();
    let mut lowered_routes: Vec<LoweredRouteEdge> = Vec::new();
    let mut route_adj: Vec<Vec<usize>> = vec![Vec::new(); checked_children.len()];

    for r in &spec.routes {
        let Some(&src_idx) = alias_to_idx.get(&r.src_alias.node) else {
            return Err(SpecError::InvalidComposition {
                span: r.src_alias.span,
                message: format!(
                    "route references unknown child alias '{}'",
                    r.src_alias.node
                ),
            });
        };
        let Some(&dst_idx) = alias_to_idx.get(&r.dst_alias.node) else {
            return Err(SpecError::InvalidComposition {
                span: r.dst_alias.span,
                message: format!(
                    "route references unknown child alias '{}'",
                    r.dst_alias.node
                ),
            });
        };

        let src_child = &checked_children[src_idx];
        let Some((eff_pos, src_eff_meta)) = src_child
            .lowered
            .effects
            .iter()
            .enumerate()
            .find(|(_, e)| e.name == r.src_effect.node)
        else {
            return Err(SpecError::InvalidComposition {
                span: r.src_effect.span,
                message: format!(
                    "child '{}' has no declared effect '{}'",
                    r.src_alias.node, r.src_effect.node
                ),
            });
        };

        if !routed_effects.insert((src_idx, src_eff_meta.tag)) {
            return Err(SpecError::InvalidComposition {
                span: r.span,
                message: format!(
                    "duplicate route for effect '{}.{}'",
                    r.src_alias.node, r.src_effect.node
                ),
            });
        }

        if r.src_params.len() != src_eff_meta.arity {
            return Err(SpecError::InvalidComposition {
                span: r.span,
                message: format!(
                    "route source '{}.{}' binds {} parameter(s), but effect declares {}",
                    r.src_alias.node,
                    r.src_effect.node,
                    r.src_params.len(),
                    src_eff_meta.arity
                ),
            });
        }

        let mut src_param_idx: HashMap<&str, usize> = HashMap::new();
        for (i, p) in r.src_params.iter().enumerate() {
            if src_param_idx.insert(p.node.as_str(), i).is_some() {
                return Err(SpecError::DuplicateIdent {
                    span: p.span,
                    name: p.node.clone(),
                });
            }
        }

        let dst_child = &checked_children[dst_idx];
        let Some((dst_h_pos, dst_handler)) = dst_child
            .lowered
            .handlers
            .iter()
            .enumerate()
            .find(|(_, h)| h.name == r.dst_handler.node)
        else {
            return Err(SpecError::InvalidComposition {
                span: r.dst_handler.span,
                message: format!(
                    "child '{}' has no declared handler '{}'",
                    r.dst_alias.node, r.dst_handler.node
                ),
            });
        };

        if r.dst_args.len() != dst_handler.arg_count {
            return Err(SpecError::InvalidComposition {
                span: r.span,
                message: format!(
                    "route target '{}.{}' expects {} argument(s), found {}",
                    r.dst_alias.node,
                    r.dst_handler.node,
                    dst_handler.arg_count,
                    r.dst_args.len()
                ),
            });
        }

        let mut arg_map = Vec::with_capacity(r.dst_args.len());
        for (k, arg) in r.dst_args.iter().enumerate() {
            let Some(&p_i) = src_param_idx.get(arg.node.as_str()) else {
                return Err(SpecError::UnboundIdent {
                    span: arg.span,
                    name: arg.node.clone(),
                });
            };
            let src_ty = src_child.effect_param_types[eff_pos][p_i];
            let dst_ty = dst_child.handler_param_types[dst_h_pos][k];
            if src_ty != dst_ty {
                return Err(SpecError::Type {
                    span: arg.span,
                    message: format!(
                        "route argument '{}' has type {src_ty}, expected {dst_ty} for '{}.{}'",
                        arg.node, r.dst_alias.node, r.dst_handler.node
                    ),
                });
            }
            arg_map.push(p_i);
        }

        route_adj[src_idx].push(dst_idx);
        lowered_routes.push(LoweredRouteEdge {
            src_child: src_idx,
            src_eff_tag: src_eff_meta.tag,
            dst_child: dst_idx,
            dst_cmd_id: dst_handler.cmd_id,
            arg_map,
        });
    }

    // Validate exposed handlers.
    let mut seen_exposed_handlers: HashSet<&str> = HashSet::new();
    let mut lowered_exposed_handlers: Vec<LoweredExposedHandler> = Vec::new();
    let mut handler_metas: Vec<HandlerMeta> = Vec::new();
    let empty_params = HashMap::new();

    for (cmd_idx, eh) in spec.exposed_handlers.iter().enumerate() {
        if !seen_exposed_handlers.insert(eh.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: eh.name.span,
                name: eh.name.node.clone(),
            });
        }
        if eh.params.len() > MAX_HANDLER_ARGS {
            return Err(SpecError::InvalidDomain {
                span: eh.span,
                message: format!(
                    "exposed handler '{}' declares {} parameters, exceeding ABI limit ({MAX_HANDLER_ARGS})",
                    eh.name.node,
                    eh.params.len()
                ),
            });
        }
        let mut param_idx_map: HashMap<&str, (usize, Type)> = HashMap::new();
        let mut arg_names = Vec::with_capacity(eh.params.len());
        for (i, p) in eh.params.iter().enumerate() {
            let ty = resolve_type(&p.ty, &empty_params)?;
            if !matches!(ty, Type::U64 | Type::Bool) {
                return Err(SpecError::Type {
                    span: p.ty.span,
                    message: format!(
                        "exposed handler '{}' parameter '{}' must have type U64 or Bool, found {ty}",
                        eh.name.node, p.name.node
                    ),
                });
            }
            if param_idx_map
                .insert(p.name.node.as_str(), (i, ty))
                .is_some()
            {
                return Err(SpecError::DuplicateIdent {
                    span: p.name.span,
                    name: p.name.node.clone(),
                });
            }
            arg_names.push(p.name.node.clone());
        }

        let Some(&dst_idx) = alias_to_idx.get(&eh.dst_alias.node) else {
            return Err(SpecError::InvalidComposition {
                span: eh.dst_alias.span,
                message: format!(
                    "exposed handler '{}' targets unknown child alias '{}'",
                    eh.name.node, eh.dst_alias.node
                ),
            });
        };
        let dst_child = &checked_children[dst_idx];
        let Some((dst_h_pos, dst_handler)) = dst_child
            .lowered
            .handlers
            .iter()
            .enumerate()
            .find(|(_, h)| h.name == eh.dst_handler.node)
        else {
            return Err(SpecError::InvalidComposition {
                span: eh.dst_handler.span,
                message: format!(
                    "child '{}' has no declared handler '{}'",
                    eh.dst_alias.node, eh.dst_handler.node
                ),
            });
        };

        if eh.dst_args.len() != dst_handler.arg_count {
            return Err(SpecError::InvalidComposition {
                span: eh.span,
                message: format!(
                    "exposed handler '{}' forwards {} argument(s), but '{}.{}' expects {}",
                    eh.name.node,
                    eh.dst_args.len(),
                    eh.dst_alias.node,
                    eh.dst_handler.node,
                    dst_handler.arg_count
                ),
            });
        }

        let mut arg_map = Vec::with_capacity(eh.dst_args.len());
        for (k, arg) in eh.dst_args.iter().enumerate() {
            let Some(&(p_i, p_ty)) = param_idx_map.get(arg.node.as_str()) else {
                return Err(SpecError::UnboundIdent {
                    span: arg.span,
                    name: arg.node.clone(),
                });
            };
            let dst_ty = dst_child.handler_param_types[dst_h_pos][k];
            if p_ty != dst_ty {
                return Err(SpecError::Type {
                    span: arg.span,
                    message: format!(
                        "forwarded argument '{}' has type {p_ty}, expected {dst_ty} for '{}.{}'",
                        arg.node, eh.dst_alias.node, eh.dst_handler.node
                    ),
                });
            }
            arg_map.push(p_i);
        }

        let cmd_id = cmd_idx as u64;
        handler_metas.push(HandlerMeta {
            name: eh.name.node.clone(),
            cmd_id,
            arg_count: eh.params.len(),
            arg_names: arg_names.clone(),
            ok_type: dst_handler.ok_type,
        });
        lowered_exposed_handlers.push(LoweredExposedHandler {
            name: eh.name.node.clone(),
            cmd_id,
            arg_count: eh.params.len(),
            arg_names,
            ok_type: dst_handler.ok_type,
            dst_child: dst_idx,
            dst_cmd_id: dst_handler.cmd_id,
            arg_map,
        });
    }

    // Validate exposed effects.
    let mut exposed_effect_keys: HashSet<(usize, u64)> = HashSet::new();
    let mut seen_ext_names: HashSet<String> = HashSet::new();
    let mut lowered_exposed_effects: Vec<LoweredExposedEffect> = Vec::new();
    let mut external_effects: Vec<EffectMeta> = Vec::new();

    for ee in &spec.exposed_effects {
        let Some(&src_idx) = alias_to_idx.get(&ee.src_alias.node) else {
            return Err(SpecError::InvalidComposition {
                span: ee.src_alias.span,
                message: format!(
                    "expose effect references unknown child alias '{}'",
                    ee.src_alias.node
                ),
            });
        };
        let src_child = &checked_children[src_idx];
        let Some(src_eff_meta) = src_child
            .lowered
            .effects
            .iter()
            .find(|e| e.name == ee.src_effect.node)
        else {
            return Err(SpecError::InvalidComposition {
                span: ee.src_effect.span,
                message: format!(
                    "child '{}' has no declared effect '{}'",
                    ee.src_alias.node, ee.src_effect.node
                ),
            });
        };
        if routed_effects.contains(&(src_idx, src_eff_meta.tag)) {
            return Err(SpecError::InvalidComposition {
                span: ee.span,
                message: format!(
                    "effect '{}.{}' cannot be both routed and exposed",
                    ee.src_alias.node, ee.src_effect.node
                ),
            });
        }
        if !exposed_effect_keys.insert((src_idx, src_eff_meta.tag)) {
            return Err(SpecError::InvalidComposition {
                span: ee.span,
                message: format!(
                    "effect '{}.{}' is exposed more than once",
                    ee.src_alias.node, ee.src_effect.node
                ),
            });
        }
        let ext_name = ee
            .external_name
            .as_ref()
            .map_or_else(|| ee.src_effect.node.clone(), |s| s.node.clone());
        let ext_span = ee
            .external_name
            .as_ref()
            .map_or(ee.src_effect.span, |s| s.span);
        if !seen_ext_names.insert(ext_name.clone()) {
            return Err(SpecError::DuplicateIdent {
                span: ext_span,
                name: ext_name,
            });
        }
        let ext_tag = external_effects.len() as u64;
        external_effects.push(EffectMeta {
            name: ext_name.clone(),
            tag: ext_tag,
            arity: src_eff_meta.arity,
            param_names: src_eff_meta.param_names.clone(),
        });
        lowered_exposed_effects.push(LoweredExposedEffect {
            src_child: src_idx,
            src_eff_tag: src_eff_meta.tag,
            ext_tag,
            ext_name,
            arity: src_eff_meta.arity,
            param_names: src_eff_meta.param_names.clone(),
        });
    }

    // Static check: every child machine's declared effect must be either routed OR exposed.
    for (child_idx, child) in checked_children.iter().enumerate() {
        for eff in &child.lowered.effects {
            let key = (child_idx, eff.tag);
            if !routed_effects.contains(&key) && !exposed_effect_keys.contains(&key) {
                return Err(SpecError::InvalidComposition {
                    span: spec.span,
                    message: format!(
                        "child effect '{}.{}' is neither routed nor exposed in compose '{}'",
                        child_aliases[child_idx], eff.name, spec.name.node
                    ),
                });
            }
        }
    }

    // Validate max_hops & cycle check.
    let has_cycle = route_graph_has_cycle(&route_adj);
    let effective_max_hops = if let Some(mh) = spec.max_hops.first() {
        if mh.node == 0 || mh.node > MAX_HOPS_LIMIT {
            return Err(SpecError::InvalidDomain {
                span: mh.span,
                message: format!(
                    "compose '{}' max_hops ({}) must be in 1..={MAX_HOPS_LIMIT}",
                    spec.name.node, mh.node
                ),
            });
        }
        mh.node
    } else {
        if has_cycle {
            return Err(SpecError::InvalidComposition {
                span: spec.span,
                message: format!(
                    "compose '{}' route graph contains a cycle; declare an explicit 'max_hops' bound (1..={MAX_HOPS_LIMIT})",
                    spec.name.node
                ),
            });
        }
        DEFAULT_MAX_HOPS
    };

    // Check composite invariants.
    for inv in &spec.invariants {
        let ty = check_expr(inv, &mut env)?;
        if ty != Type::Bool {
            return Err(SpecError::Type {
                span: inv.span,
                message: format!("compose 'invariant' must have type Bool, found {ty}"),
            });
        }
    }
    check_guard_conjunction(&spec.invariants, &env, "invariant", false)?;

    // Resolve compose budgets.
    let compose_deploy = deploy_map.get(spec.name.node.as_str()).copied();
    let budgets = resolve_budgets(
        &spec.name.node,
        &spec.budgets,
        compose_deploy,
        &BudgetLenPolicy::Compose,
        global_word_offset as u64,
        true,
        DEFAULT_COMPOSE_BUDGET,
    )?;

    let default_compose_effects = if external_effects.is_empty() {
        0
    } else {
        let child_max = checked_children
            .iter()
            .map(|c| c.lowered.max_effects)
            .max()
            .unwrap_or(1)
            .max(1);
        child_max
            .saturating_mul(effective_max_hops.saturating_add(1))
            .min(MAX_EFFECTS)
    };
    let max_effects = budgets.explicit_effects.unwrap_or(default_compose_effects);

    // Lower composite invariants against flattened `composeAllFields`.
    let lower_ctx = LowerCtx::Compose {
        children: &env.children,
    };
    let mut bvars = Vec::new();
    let mut lowered_invariants = Vec::new();
    for inv in &spec.invariants {
        lowered_invariants.push(lower_pred(&inv.node, &lower_ctx, &mut bvars));
    }

    let children_lowered = checked_children.into_iter().map(|c| c.lowered).collect();

    Ok(CheckOutput {
        spec_name: spec.name.node.clone(),
        lowered: LoweredSpec::Compose(LoweredComposeSpec {
            name: spec.name.node.clone(),
            child_aliases,
            child_machine_names,
            child_behavior_ids: Vec::new(),
            children: children_lowered,
            flattened_fields,
            state_word_count: global_word_offset,
            routes: lowered_routes,
            exposed_handlers: lowered_exposed_handlers,
            handler_metas,
            exposed_effects: lowered_exposed_effects,
            external_effects,
            invariants: lowered_invariants,
            max_hops: effective_max_hops,
            max_effects,
            budget: budgets.steps,
        }),
        explicit_step_budget: budgets.explicit_steps,
        explicit_effect_budget: budgets.explicit_effects,
        effective_max_hops: Some(effective_max_hops),
        spec_meta: ExtendedSpecMeta {
            spec_kind: ExtendedSpecKind::Compose,
            ..ExtendedSpecMeta::default()
        },
        lowered_spec: None,
        deploy_budget: None,
    })
}

// ---------------------------------------------------------------------------
// Direct open-world AST lowering (`Expr` -> `WExpr` / `WPred`)
// ---------------------------------------------------------------------------

enum LowerCtx<'a> {
    Pure {
        arrays: &'a HashMap<String, usize>,
        scalars: &'a HashMap<String, (usize, Type)>,
        output_name: &'a str,
        output_type: Type,
        out_words: usize,
    },
    Machine {
        consts: &'a HashMap<String, u64>,
        fields: &'a HashMap<String, (usize, Type)>,
        scalars: &'a HashMap<String, (usize, Type)>,
    },
    Compose {
        children: &'a HashMap<String, ChildEnvInfo>,
    },
}

fn lookup_bvar(name: &str, bvars: &[(String, Type)]) -> Option<(usize, Type)> {
    for (depth, (bname, bty)) in bvars.iter().rev().enumerate() {
        if bname == name {
            return Some((depth, *bty));
        }
    }
    None
}

/// Builds a balanced `ite` dispatch tree selecting `WExpr::OutWord(k)` for dynamic index `idx_bvar`
/// across `[lo, hi)`, returning `Lit(0)` out of bounds. Tree depth is `<= log2(out_words) + 1 <= 11`.
fn build_out_word_tree(idx_bvar: usize, lo: usize, hi: usize) -> WExpr {
    debug_assert!(lo < hi);
    if lo + 1 == hi {
        return WExpr::OutWord(lo);
    }
    let mid = lo + (hi - lo) / 2;
    WExpr::Ite {
        cond: Box::new(WPred::Cmp {
            op: CmpOp::Lt,
            lhs: Box::new(WExpr::BVar(idx_bvar)),
            rhs: Box::new(WExpr::Lit(mid as u64)),
        }),
        then_expr: Box::new(build_out_word_tree(idx_bvar, lo, mid)),
        else_expr: Box::new(build_out_word_tree(idx_bvar, mid, hi)),
    }
}

fn lower_dynamic_out_word(out_words: usize, idx_expr: WExpr) -> WExpr {
    if let WExpr::Lit(k) = idx_expr {
        return if (k as usize) < out_words {
            WExpr::OutWord(k as usize)
        } else {
            WExpr::Lit(0)
        };
    }
    if let WExpr::BVar(d) = idx_expr {
        return WExpr::Ite {
            cond: Box::new(WPred::Cmp {
                op: CmpOp::Lt,
                lhs: Box::new(WExpr::BVar(d)),
                rhs: Box::new(WExpr::Lit(out_words as u64)),
            }),
            then_expr: Box::new(build_out_word_tree(d, 0, out_words)),
            else_expr: Box::new(WExpr::Lit(0)),
        };
    }
    WExpr::LetIn {
        val: Box::new(idx_expr),
        body: Box::new(WExpr::Ite {
            cond: Box::new(WPred::Cmp {
                op: CmpOp::Lt,
                lhs: Box::new(WExpr::BVar(0)),
                rhs: Box::new(WExpr::Lit(out_words as u64)),
            }),
            then_expr: Box::new(build_out_word_tree(0, 0, out_words)),
            else_expr: Box::new(WExpr::Lit(0)),
        }),
    }
}

fn infer_lowered_type(expr: &Expr, ctx: &LowerCtx<'_>, bvars: &[(String, Type)]) -> Type {
    match expr {
        Expr::Int(_)
        | Expr::Len(_)
        | Expr::Popcount(_)
        | Expr::Min { .. }
        | Expr::Max { .. }
        | Expr::Sum(_)
        | Expr::SumField { .. }
        | Expr::SumRange { .. }
        | Expr::Count { .. }
        | Expr::Index { .. }
        | Expr::FieldIndex { .. }
        | Expr::OldIndex { .. }
        | Expr::OldFieldIndex { .. } => Type::U64,
        Expr::Bool(_)
        | Expr::Bit { .. }
        | Expr::Not(_)
        | Expr::Forall { .. }
        | Expr::Exists { .. } => Type::Bool,
        Expr::Unit => Type::Unit,
        Expr::SetBit { target, .. } | Expr::ClearBit { target, .. } => {
            infer_lowered_type(&target.node, ctx, bvars)
        }
        Expr::Ite { then_branch, .. } => infer_lowered_type(&then_branch.node, ctx, bvars),
        Expr::Let { var, value, body } => {
            let v_ty = infer_lowered_type(&value.node, ctx, bvars);
            let mut tmp = bvars.to_vec();
            tmp.push((var.node.clone(), v_ty));
            infer_lowered_type(&body.node, ctx, &tmp)
        }
        Expr::Binary {
            op:
                BinOp::Iff
                | BinOp::Implies
                | BinOp::Or
                | BinOp::And
                | BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge,
            ..
        } => Type::Bool,
        Expr::Var(name) => {
            if let Some((_, ty)) = lookup_bvar(name, bvars) {
                return ty;
            }
            match ctx {
                LowerCtx::Pure {
                    scalars,
                    output_name,
                    output_type,
                    ..
                } => {
                    if name == output_name {
                        *output_type
                    } else if let Some(&(_, ty)) = scalars.get(name) {
                        ty
                    } else {
                        Type::U64
                    }
                }
                LowerCtx::Machine {
                    fields, scalars, ..
                } => {
                    if let Some(&(_, ty)) = scalars.get(name) {
                        ty
                    } else if let Some(&(_, ty)) = fields.get(name) {
                        ty
                    } else {
                        Type::U64
                    }
                }
                LowerCtx::Compose { .. } => Type::U64,
            }
        }
        Expr::OldVar(ident) => match ctx {
            LowerCtx::Machine { fields, .. } => {
                fields.get(&ident.node).map_or(Type::U64, |&(_, ty)| ty)
            }
            _ => Type::U64,
        },
        Expr::FieldAccess { alias, field } | Expr::OldField { alias, field } => match ctx {
            LowerCtx::Compose { children } => children
                .get(&alias.node)
                .and_then(|c| c.fields.get(&field.node))
                .map_or(Type::U64, |&(_, ty)| ty),
            _ => Type::U64,
        },
        _ => Type::U64,
    }
}

fn lower_expr(expr: &Expr, ctx: &LowerCtx<'_>, bvars: &mut Vec<(String, Type)>) -> WExpr {
    match expr {
        Expr::Int(v) => WExpr::Lit(*v),
        Expr::Bool(b) => WExpr::Lit(u64::from(*b)),
        Expr::Unit => WExpr::Lit(0),
        Expr::Var(name) => {
            if let Some((depth, _)) = lookup_bvar(name, bvars) {
                return WExpr::BVar(depth);
            }
            match ctx {
                LowerCtx::Pure {
                    scalars,
                    output_name,
                    ..
                } => {
                    if name == output_name {
                        WExpr::OutWord(0)
                    } else if let Some(&(idx, _)) = scalars.get(name) {
                        WExpr::Scalar(idx)
                    } else {
                        WExpr::Lit(0)
                    }
                }
                LowerCtx::Machine {
                    consts,
                    fields,
                    scalars,
                } => {
                    if let Some(&(idx, _)) = scalars.get(name) {
                        WExpr::Scalar(idx)
                    } else if let Some(&(field_idx, _)) = fields.get(name) {
                        WExpr::State {
                            field_idx,
                            idx: Box::new(WExpr::Lit(0)),
                        }
                    } else if let Some(&c) = consts.get(name) {
                        WExpr::Lit(c)
                    } else {
                        WExpr::Lit(0)
                    }
                }
                LowerCtx::Compose { .. } => WExpr::Lit(0),
            }
        }
        Expr::FieldAccess { alias, field } => {
            if let LowerCtx::Compose { children } = ctx
                && let Some(child) = children.get(&alias.node)
            {
                if let Some(&(field_idx, _)) = child.fields.get(&field.node) {
                    return WExpr::State {
                        field_idx,
                        idx: Box::new(WExpr::Lit(0)),
                    };
                }
                if let Some(&c) = child.params.get(&field.node) {
                    return WExpr::Lit(c);
                }
            }
            WExpr::Lit(0)
        }
        Expr::Index { array, index } => {
            let idx_w = lower_expr(&index.node, ctx, bvars);
            match ctx {
                LowerCtx::Pure {
                    arrays,
                    output_name,
                    out_words,
                    ..
                } => {
                    if let Some(&arr_idx) = arrays.get(&array.node) {
                        WExpr::ArrElem {
                            arr_idx,
                            idx: Box::new(idx_w),
                        }
                    } else if array.node == *output_name {
                        lower_dynamic_out_word(*out_words, idx_w)
                    } else {
                        WExpr::Lit(0)
                    }
                }
                LowerCtx::Machine { fields, .. } => {
                    if let Some(&(field_idx, _)) = fields.get(&array.node) {
                        WExpr::State {
                            field_idx,
                            idx: Box::new(idx_w),
                        }
                    } else {
                        WExpr::Lit(0)
                    }
                }
                LowerCtx::Compose { .. } => WExpr::Lit(0),
            }
        }
        Expr::FieldIndex {
            alias,
            field,
            index,
        } => {
            let idx_w = lower_expr(&index.node, ctx, bvars);
            if let LowerCtx::Compose { children } = ctx
                && let Some(child) = children.get(&alias.node)
                && let Some(&(field_idx, _)) = child.fields.get(&field.node)
            {
                return WExpr::State {
                    field_idx,
                    idx: Box::new(idx_w),
                };
            }
            WExpr::Lit(0)
        }
        Expr::Len(ident) => match ctx {
            LowerCtx::Pure {
                arrays,
                output_name,
                out_words,
                ..
            } => {
                if let Some(&arr_idx) = arrays.get(&ident.node) {
                    WExpr::ArrLen(arr_idx)
                } else if ident.node == *output_name {
                    WExpr::Lit(*out_words as u64)
                } else {
                    WExpr::Lit(0)
                }
            }
            LowerCtx::Machine { fields, .. } => {
                if let Some(&(_, Type::ArrayU64 { min_len, .. })) = fields.get(&ident.node) {
                    WExpr::Lit(min_len)
                } else {
                    WExpr::Lit(0)
                }
            }
            LowerCtx::Compose { .. } => WExpr::Lit(0),
        },
        Expr::OldVar(ident) => {
            if let LowerCtx::Machine { fields, .. } = ctx
                && let Some(&(field_idx, _)) = fields.get(&ident.node)
            {
                return WExpr::OldState {
                    field_idx,
                    idx: Box::new(WExpr::Lit(0)),
                };
            }
            WExpr::Lit(0)
        }
        Expr::OldIndex { array, index } => {
            let idx_w = lower_expr(&index.node, ctx, bvars);
            if let LowerCtx::Machine { fields, .. } = ctx
                && let Some(&(field_idx, _)) = fields.get(&array.node)
            {
                return WExpr::OldState {
                    field_idx,
                    idx: Box::new(idx_w),
                };
            }
            WExpr::Lit(0)
        }
        Expr::OldField { alias, field } => {
            if let LowerCtx::Compose { children } = ctx
                && let Some(child) = children.get(&alias.node)
                && let Some(&(field_idx, _)) = child.fields.get(&field.node)
            {
                return WExpr::OldState {
                    field_idx,
                    idx: Box::new(WExpr::Lit(0)),
                };
            }
            WExpr::Lit(0)
        }
        Expr::OldFieldIndex {
            alias,
            field,
            index,
        } => {
            let idx_w = lower_expr(&index.node, ctx, bvars);
            if let LowerCtx::Compose { children } = ctx
                && let Some(child) = children.get(&alias.node)
                && let Some(&(field_idx, _)) = child.fields.get(&field.node)
            {
                return WExpr::OldState {
                    field_idx,
                    idx: Box::new(idx_w),
                };
            }
            WExpr::Lit(0)
        }
        Expr::Bit { target, index } => WExpr::Bit {
            word: Box::new(lower_expr(&target.node, ctx, bvars)),
            bit_idx: Box::new(lower_expr(&index.node, ctx, bvars)),
        },
        Expr::SetBit { target, index } => WExpr::SetBit {
            word: Box::new(lower_expr(&target.node, ctx, bvars)),
            bit_idx: Box::new(lower_expr(&index.node, ctx, bvars)),
        },
        Expr::ClearBit { target, index } => WExpr::ClearBit {
            word: Box::new(lower_expr(&target.node, ctx, bvars)),
            bit_idx: Box::new(lower_expr(&index.node, ctx, bvars)),
        },
        Expr::Popcount(target) => WExpr::Popcount(Box::new(lower_expr(&target.node, ctx, bvars))),
        Expr::Min { lhs, rhs } => WExpr::BinOp {
            op: ArithOp::Min,
            lhs: Box::new(lower_expr(&lhs.node, ctx, bvars)),
            rhs: Box::new(lower_expr(&rhs.node, ctx, bvars)),
        },
        Expr::Max { lhs, rhs } => WExpr::BinOp {
            op: ArithOp::Max,
            lhs: Box::new(lower_expr(&lhs.node, ctx, bvars)),
            rhs: Box::new(lower_expr(&rhs.node, ctx, bvars)),
        },
        Expr::Sum(ident) => match ctx {
            LowerCtx::Pure {
                arrays,
                output_name,
                out_words,
                ..
            } => {
                if let Some(&arr_idx) = arrays.get(&ident.node) {
                    WExpr::SumRange {
                        lo: Box::new(WExpr::Lit(0)),
                        hi: Box::new(WExpr::ArrLen(arr_idx)),
                        body: Box::new(WExpr::ArrElem {
                            arr_idx,
                            idx: Box::new(WExpr::BVar(0)),
                        }),
                    }
                } else if ident.node == *output_name {
                    WExpr::SumRange {
                        lo: Box::new(WExpr::Lit(0)),
                        hi: Box::new(WExpr::Lit(*out_words as u64)),
                        body: Box::new(lower_dynamic_out_word(*out_words, WExpr::BVar(0))),
                    }
                } else {
                    WExpr::Lit(0)
                }
            }
            LowerCtx::Machine { fields, .. } => {
                if let Some(&(field_idx, Type::ArrayU64 { min_len, .. })) = fields.get(&ident.node)
                {
                    WExpr::SumRange {
                        lo: Box::new(WExpr::Lit(0)),
                        hi: Box::new(WExpr::Lit(min_len)),
                        body: Box::new(WExpr::State {
                            field_idx,
                            idx: Box::new(WExpr::BVar(0)),
                        }),
                    }
                } else {
                    WExpr::Lit(0)
                }
            }
            LowerCtx::Compose { .. } => WExpr::Lit(0),
        },
        Expr::SumField { alias, field } => {
            if let LowerCtx::Compose { children } = ctx
                && let Some(child) = children.get(&alias.node)
                && let Some(&(field_idx, Type::ArrayU64 { min_len, .. })) =
                    child.fields.get(&field.node)
            {
                return WExpr::SumRange {
                    lo: Box::new(WExpr::Lit(0)),
                    hi: Box::new(WExpr::Lit(min_len)),
                    body: Box::new(WExpr::State {
                        field_idx,
                        idx: Box::new(WExpr::BVar(0)),
                    }),
                };
            }
            WExpr::Lit(0)
        }
        Expr::SumRange { var, lo, hi, body } => {
            let lo_w = lower_expr(&lo.node, ctx, bvars);
            let hi_w = lower_expr(&hi.node, ctx, bvars);
            bvars.push((var.node.clone(), Type::U64));
            let body_w = lower_expr(&body.node, ctx, bvars);
            bvars.pop();
            WExpr::SumRange {
                lo: Box::new(lo_w),
                hi: Box::new(hi_w),
                body: Box::new(body_w),
            }
        }
        Expr::Count { var, lo, hi, body } => {
            let lo_w = lower_expr(&lo.node, ctx, bvars);
            let hi_w = lower_expr(&hi.node, ctx, bvars);
            bvars.push((var.node.clone(), Type::U64));
            let body_w = lower_pred(&body.node, ctx, bvars);
            bvars.pop();
            WExpr::CountRange {
                lo: Box::new(lo_w),
                hi: Box::new(hi_w),
                body: Box::new(body_w),
            }
        }
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => WExpr::Ite {
            cond: Box::new(lower_pred(&cond.node, ctx, bvars)),
            then_expr: Box::new(lower_expr(&then_branch.node, ctx, bvars)),
            else_expr: Box::new(lower_expr(&else_branch.node, ctx, bvars)),
        },
        Expr::Let { var, value, body } => {
            let val_ty = infer_lowered_type(&value.node, ctx, bvars);
            let val_w = if val_ty == Type::Bool {
                WExpr::Ite {
                    cond: Box::new(lower_pred(&value.node, ctx, bvars)),
                    then_expr: Box::new(WExpr::Lit(1)),
                    else_expr: Box::new(WExpr::Lit(0)),
                }
            } else {
                lower_expr(&value.node, ctx, bvars)
            };
            bvars.push((var.node.clone(), val_ty));
            let body_w = lower_expr(&body.node, ctx, bvars);
            bvars.pop();
            WExpr::LetIn {
                val: Box::new(val_w),
                body: Box::new(body_w),
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            if let Some(arith) = ArithOp::from_binop(*op) {
                WExpr::BinOp {
                    op: arith,
                    lhs: Box::new(lower_expr(&lhs.node, ctx, bvars)),
                    rhs: Box::new(lower_expr(&rhs.node, ctx, bvars)),
                }
            } else {
                WExpr::Ite {
                    cond: Box::new(lower_pred(expr, ctx, bvars)),
                    then_expr: Box::new(WExpr::Lit(1)),
                    else_expr: Box::new(WExpr::Lit(0)),
                }
            }
        }
        Expr::Not(_) | Expr::Forall { .. } | Expr::Exists { .. } => WExpr::Ite {
            cond: Box::new(lower_pred(expr, ctx, bvars)),
            then_expr: Box::new(WExpr::Lit(1)),
            else_expr: Box::new(WExpr::Lit(0)),
        },
        _ => WExpr::Lit(0),
    }
}

fn lower_pred(expr: &Expr, ctx: &LowerCtx<'_>, bvars: &mut Vec<(String, Type)>) -> WPred {
    match expr {
        Expr::Bool(true) => WPred::Tt,
        Expr::Bool(false) => WPred::Ff,
        Expr::Not(inner) => WPred::Not(Box::new(lower_pred(&inner.node, ctx, bvars))),
        Expr::Bit { target, index } => WPred::Cmp {
            op: CmpOp::Eq,
            lhs: Box::new(WExpr::Bit {
                word: Box::new(lower_expr(&target.node, ctx, bvars)),
                bit_idx: Box::new(lower_expr(&index.node, ctx, bvars)),
            }),
            rhs: Box::new(WExpr::Lit(1)),
        },
        Expr::Forall { var, lo, hi, body } => {
            let lo_w = lower_expr(&lo.node, ctx, bvars);
            let hi_w = lower_expr(&hi.node, ctx, bvars);
            bvars.push((var.node.clone(), Type::U64));
            let body_w = lower_pred(&body.node, ctx, bvars);
            bvars.pop();
            WPred::ForallR {
                lo: Box::new(lo_w),
                hi: Box::new(hi_w),
                body: Box::new(body_w),
            }
        }
        Expr::Exists { var, lo, hi, body } => {
            let lo_w = lower_expr(&lo.node, ctx, bvars);
            let hi_w = lower_expr(&hi.node, ctx, bvars);
            bvars.push((var.node.clone(), Type::U64));
            let body_w = lower_pred(&body.node, ctx, bvars);
            bvars.pop();
            WPred::ExistsR {
                lo: Box::new(lo_w),
                hi: Box::new(hi_w),
                body: Box::new(body_w),
            }
        }
        Expr::Let { var, value, body } => {
            let val_ty = infer_lowered_type(&value.node, ctx, bvars);
            let val_w = if val_ty == Type::Bool {
                WExpr::Ite {
                    cond: Box::new(lower_pred(&value.node, ctx, bvars)),
                    then_expr: Box::new(WExpr::Lit(1)),
                    else_expr: Box::new(WExpr::Lit(0)),
                }
            } else {
                lower_expr(&value.node, ctx, bvars)
            };
            bvars.push((var.node.clone(), val_ty));
            let body_w = lower_pred(&body.node, ctx, bvars);
            bvars.pop();
            WPred::LetIn {
                val: Box::new(val_w),
                body: Box::new(body_w),
            }
        }
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => {
            let c = lower_pred(&cond.node, ctx, bvars);
            bvars.push((String::new(), Type::Bool));
            let t_shifted = lower_pred(&then_branch.node, ctx, bvars);
            let e_shifted = lower_pred(&else_branch.node, ctx, bvars);
            bvars.pop();
            WPred::LetIn {
                val: Box::new(WExpr::Ite {
                    cond: Box::new(c),
                    then_expr: Box::new(WExpr::Lit(1)),
                    else_expr: Box::new(WExpr::Lit(0)),
                }),
                body: Box::new(WPred::Or(
                    Box::new(WPred::And(
                        Box::new(WPred::Cmp {
                            op: CmpOp::Eq,
                            lhs: Box::new(WExpr::BVar(0)),
                            rhs: Box::new(WExpr::Lit(1)),
                        }),
                        Box::new(t_shifted),
                    )),
                    Box::new(WPred::And(
                        Box::new(WPred::Cmp {
                            op: CmpOp::Eq,
                            lhs: Box::new(WExpr::BVar(0)),
                            rhs: Box::new(WExpr::Lit(0)),
                        }),
                        Box::new(e_shifted),
                    )),
                )),
            }
        }
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::And => WPred::And(
                Box::new(lower_pred(&lhs.node, ctx, bvars)),
                Box::new(lower_pred(&rhs.node, ctx, bvars)),
            ),
            BinOp::Or => WPred::Or(
                Box::new(lower_pred(&lhs.node, ctx, bvars)),
                Box::new(lower_pred(&rhs.node, ctx, bvars)),
            ),
            BinOp::Implies => WPred::Imp(
                Box::new(lower_pred(&lhs.node, ctx, bvars)),
                Box::new(lower_pred(&rhs.node, ctx, bvars)),
            ),
            BinOp::Iff => WPred::Iff(
                Box::new(lower_pred(&lhs.node, ctx, bvars)),
                Box::new(lower_pred(&rhs.node, ctx, bvars)),
            ),
            BinOp::Eq | BinOp::Ne => {
                let l_ty = infer_lowered_type(&lhs.node, ctx, bvars);
                if l_ty == Type::Bool {
                    let iff = WPred::Iff(
                        Box::new(lower_pred(&lhs.node, ctx, bvars)),
                        Box::new(lower_pred(&rhs.node, ctx, bvars)),
                    );
                    if *op == BinOp::Eq {
                        iff
                    } else {
                        WPred::Not(Box::new(iff))
                    }
                } else {
                    WPred::Cmp {
                        op: CmpOp::from_binop(*op).unwrap(),
                        lhs: Box::new(lower_expr(&lhs.node, ctx, bvars)),
                        rhs: Box::new(lower_expr(&rhs.node, ctx, bvars)),
                    }
                }
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => WPred::Cmp {
                op: CmpOp::from_binop(*op).unwrap(),
                lhs: Box::new(lower_expr(&lhs.node, ctx, bvars)),
                rhs: Box::new(lower_expr(&rhs.node, ctx, bvars)),
            },
            _ => WPred::Cmp {
                op: CmpOp::Ne,
                lhs: Box::new(lower_expr(expr, ctx, bvars)),
                rhs: Box::new(WExpr::Lit(0)),
            },
        },
        // Bool-typed variable, old state, or child field -> `val == 1`.
        _ => WPred::Cmp {
            op: CmpOp::Eq,
            lhs: Box::new(lower_expr(expr, ctx, bvars)),
            rhs: Box::new(WExpr::Lit(1)),
        },
    }
}
