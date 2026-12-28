use std::collections::{BTreeMap, HashMap, HashSet};

use crate::ast::{
    BinOp, BudgetClause, BudgetExprAst, BudgetTerm, DeployBlock, DimExpr, Expr, Spanned, SpecError,
    TypeExpr,
};
use crate::token::Span;

use super::{
    BudgetExpr, CmpOp, MAX_ARRAY_LEN, MAX_BITSET_WIDTH, MAX_CHECK_DEPTH, MAX_EFFECTS,
    PureArrayMeta, Type, ceil_div_u128_exact, gcd_u128, nat_log2,
};

// ---------------------------------------------------------------------------
// Typing environment & lowering contexts
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ExprMode {
    Pure { output_allowed: bool },
    Machine,
    Compose,
}

#[derive(Debug, Clone)]
pub(super) struct ChildEnvInfo {
    pub(super) params: HashMap<String, u64>,
    pub(super) fields: HashMap<String, (usize, Type)>, // field_name -> (global_field_idx, Type)
}

pub(super) struct Env {
    pub(super) mode: ExprMode,
    pub(super) vars: HashMap<String, Type>,
    pub(super) consts: HashMap<String, u64>,
    pub(super) state_names: HashMap<String, (usize, Type)>,
    pub(super) output_name: Option<String>,
    pub(super) children: HashMap<String, ChildEnvInfo>,
    pub(super) depth: usize,
}

impl Env {
    pub(super) fn new(mode: ExprMode) -> Self {
        Self {
            mode,
            vars: HashMap::new(),
            consts: HashMap::new(),
            state_names: HashMap::new(),
            output_name: None,
            children: HashMap::new(),
            depth: 0,
        }
    }

    fn enter_depth(&mut self, span: Span) -> Result<(), SpecError> {
        if self.depth >= MAX_CHECK_DEPTH {
            return Err(SpecError::Parse {
                span,
                message: format!("expression nesting depth exceeds limit ({MAX_CHECK_DEPTH})"),
            });
        }
        self.depth += 1;
        Ok(())
    }

    fn exit_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    pub(super) fn insert_var(&mut self, name: &Spanned<String>, ty: Type) -> Result<(), SpecError> {
        if self.vars.contains_key(&name.node) {
            return Err(SpecError::DuplicateIdent {
                span: name.span,
                name: name.node.clone(),
            });
        }
        self.vars.insert(name.node.clone(), ty);
        Ok(())
    }

    fn with_bound_var<T>(
        &mut self,
        name: &Spanned<String>,
        ty: Type,
        f: impl FnOnce(&mut Self) -> Result<T, SpecError>,
    ) -> Result<T, SpecError> {
        if self.vars.contains_key(&name.node) {
            return Err(SpecError::DuplicateIdent {
                span: name.span,
                name: name.node.clone(),
            });
        }
        self.vars.insert(name.node.clone(), ty);
        let res = f(self);
        self.vars.remove(&name.node);
        res
    }
}

pub(super) fn resolve_dim(
    dim: &Spanned<DimExpr>,
    params: &HashMap<String, u64>,
) -> Result<u64, SpecError> {
    match &dim.node {
        DimExpr::Lit(v) => Ok(*v),
        DimExpr::Param(name) => params
            .get(name)
            .copied()
            .ok_or_else(|| SpecError::UnboundIdent {
                span: dim.span,
                name: name.clone(),
            }),
    }
}

pub(super) fn resolve_type(
    ty: &Spanned<TypeExpr>,
    params: &HashMap<String, u64>,
) -> Result<Type, SpecError> {
    match &ty.node {
        TypeExpr::Graded {
            linear: false,
            inner,
            secrecy: None | Some(crate::ast::Secrecy::Public),
        } => resolve_type(inner, params),
        TypeExpr::U64 => Ok(Type::U64),
        TypeExpr::Bool => Ok(Type::Bool),
        TypeExpr::Unit => Ok(Type::Unit),
        TypeExpr::ArrayU64 { min_len, max_len } => {
            let min = resolve_dim(min_len, params)?;
            let max = resolve_dim(max_len, params)?;
            if min == 0 {
                return Err(SpecError::InvalidDomain {
                    span: ty.span,
                    message: "array minimum length must be at least 1".to_string(),
                });
            }
            if min > max {
                return Err(SpecError::InvalidDomain {
                    span: ty.span,
                    message: format!("array minimum length ({min}) exceeds maximum length ({max})"),
                });
            }
            if max > MAX_ARRAY_LEN {
                return Err(SpecError::InvalidDomain {
                    span: ty.span,
                    message: format!(
                        "array maximum length ({max}) exceeds ABI limit ({MAX_ARRAY_LEN})"
                    ),
                });
            }
            Ok(Type::ArrayU64 {
                min_len: min,
                max_len: max,
            })
        }
        TypeExpr::Bitset { width } => {
            let w = resolve_dim(width, params)?;
            if w == 0 || w > MAX_BITSET_WIDTH {
                return Err(SpecError::InvalidDomain {
                    span: ty.span,
                    message: format!("bitset width ({w}) must be in 1..={MAX_BITSET_WIDTH}"),
                });
            }
            Ok(Type::Bitset { width: w })
        }
        other => Err(SpecError::Type {
            span: ty.span,
            message: format!("type {other:?} is not supported in v2 lowering"),
        }),
    }
}

// ---------------------------------------------------------------------------
// Budget extraction & normalization
// ---------------------------------------------------------------------------

pub(super) struct ResolvedBudgets {
    pub(super) steps: BudgetExpr,
    pub(super) explicit_steps: Option<BudgetExprAst>,
    pub(super) explicit_effects: Option<u64>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BudgetLenResolution {
    PrimaryN,
    FixedConst(u64),
}

pub(super) enum BudgetLenPolicy<'a> {
    Pure {
        input_arrays: &'a [PureArrayMeta],
        scalars: &'a HashMap<String, (usize, Type)>,
        output_name: &'a str,
        equal_to_primary: HashSet<String>,
    },
    Machine {
        env: &'a Env,
    },
    Compose,
}

pub(super) fn collect_equal_to_primary(
    requires: &[Spanned<Expr>],
    primary: &str,
) -> HashSet<String> {
    let mut edges: Vec<(&str, &str)> = Vec::new();
    let mut atoms: Vec<&Spanned<Expr>> = Vec::new();
    for req in requires {
        flatten_and(req, &mut atoms);
    }
    for atom in atoms {
        if let Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } = &atom.node
            && let (Expr::Len(a), Expr::Len(b)) = (&lhs.node, &rhs.node)
        {
            edges.push((a.node.as_str(), b.node.as_str()));
        }
    }
    let mut equal: HashSet<String> = HashSet::new();
    equal.insert(primary.to_string());
    let mut changed = true;
    while changed {
        changed = false;
        for &(a, b) in &edges {
            if equal.contains(a) && !equal.contains(b) {
                equal.insert(b.to_string());
                changed = true;
            } else if equal.contains(b) && !equal.contains(a) {
                equal.insert(a.to_string());
                changed = true;
            }
        }
    }
    equal
}

pub(super) fn resolve_budgets(
    spec_name: &str,
    inline_budgets: &[BudgetClause],
    deploy: Option<&DeployBlock>,
    budget_policy: &BudgetLenPolicy<'_>,
    min_n: u64,
    allow_effects: bool,
    default_steps: BudgetExpr,
) -> Result<ResolvedBudgets, SpecError> {
    let mut inline_steps: Option<&BudgetExprAst> = None;
    let mut inline_effects: Option<(u64, Span)> = None;

    for b in inline_budgets {
        match b {
            BudgetClause::Steps { expr, span } => {
                if inline_steps.is_some() {
                    return Err(SpecError::Parse {
                        span: *span,
                        message: format!("spec '{spec_name}' has duplicate 'budget steps' clause"),
                    });
                }
                inline_steps = Some(expr);
            }
            BudgetClause::Effects { max_effects, span } => {
                if !allow_effects {
                    return Err(SpecError::InvalidDomain {
                        span: *span,
                        message: format!("pure spec '{spec_name}' cannot declare 'budget effects'"),
                    });
                }
                if inline_effects.is_some() {
                    return Err(SpecError::Parse {
                        span: *span,
                        message: format!(
                            "spec '{spec_name}' has duplicate 'budget effects' clause"
                        ),
                    });
                }
                inline_effects = Some((*max_effects, *span));
            }
            _ => {}
        }
    }

    let mut deploy_steps: Option<&BudgetExprAst> = None;
    let mut deploy_effects: Option<(u64, Span)> = None;

    if let Some(d) = deploy {
        for b in &d.budgets {
            match b {
                BudgetClause::Steps { expr, span } => {
                    if deploy_steps.is_some() {
                        return Err(SpecError::Parse {
                            span: *span,
                            message: format!(
                                "deploy '{spec_name}' has duplicate 'budget steps' clause"
                            ),
                        });
                    }
                    deploy_steps = Some(expr);
                }
                BudgetClause::Effects { max_effects, span } => {
                    if !allow_effects {
                        return Err(SpecError::InvalidDomain {
                            span: *span,
                            message: format!(
                                "deploy for pure spec '{spec_name}' cannot declare 'budget effects'"
                            ),
                        });
                    }
                    if deploy_effects.is_some() {
                        return Err(SpecError::Parse {
                            span: *span,
                            message: format!(
                                "deploy '{spec_name}' has duplicate 'budget effects' clause"
                            ),
                        });
                    }
                    deploy_effects = Some((*max_effects, *span));
                }
                _ => {}
            }
        }
    }

    if inline_steps.is_some()
        && let Some(d_steps) = deploy_steps
    {
        return Err(SpecError::InvalidDomain {
            span: d_steps.span,
            message: format!(
                "spec '{spec_name}' declares 'budget steps' both inline and in 'deploy'; specify only one"
            ),
        });
    }

    if inline_effects.is_some()
        && let Some((_, d_span)) = deploy_effects
    {
        return Err(SpecError::InvalidDomain {
            span: d_span,
            message: format!(
                "spec '{spec_name}' declares 'budget effects' both inline and in 'deploy'; specify only one"
            ),
        });
    }

    let chosen_steps = inline_steps.or(deploy_steps);
    let steps = if let Some(ast_expr) = chosen_steps {
        let normalized = validate_and_lower_budget_expr(ast_expr, budget_policy)?;
        if normalized.is_zero() || normalized.eval_u128(min_n) == 0 {
            return Err(SpecError::InvalidDomain {
                span: ast_expr.span,
                message: format!(
                    "spec '{spec_name}' step budget must be strictly positive at minimum size n={min_n}"
                ),
            });
        }
        normalized
    } else {
        default_steps
    };

    let chosen_effects = inline_effects.or(deploy_effects);
    let explicit_effects = if let Some((max_eff, span)) = chosen_effects {
        if max_eff > MAX_EFFECTS {
            return Err(SpecError::InvalidDomain {
                span,
                message: format!("budget effects ({max_eff}) exceeds ABI limit ({MAX_EFFECTS})"),
            });
        }
        Some(max_eff)
    } else {
        None
    };

    Ok(ResolvedBudgets {
        steps,
        explicit_steps: chosen_steps.cloned(),
        explicit_effects,
    })
}

fn resolve_budget_array_ident(
    arr: &Spanned<String>,
    policy: &BudgetLenPolicy<'_>,
) -> Result<BudgetLenResolution, SpecError> {
    match policy {
        BudgetLenPolicy::Pure {
            input_arrays,
            scalars,
            output_name,
            equal_to_primary,
        } => {
            if arr.node == *output_name {
                return Err(SpecError::InvalidDomain {
                    span: arr.span,
                    message: format!(
                        "budget 'len({})' cannot reference output '{}'; only input arrays are allowed",
                        arr.node, arr.node
                    ),
                });
            }
            if let Some((idx, meta)) = input_arrays
                .iter()
                .enumerate()
                .find(|(_, a)| a.name == arr.node)
            {
                if idx == 0 {
                    return Ok(BudgetLenResolution::PrimaryN);
                }
                if meta.min_len == meta.max_len {
                    return Ok(BudgetLenResolution::FixedConst(meta.min_len));
                }
                if equal_to_primary.contains(&arr.node) {
                    return Ok(BudgetLenResolution::PrimaryN);
                }
                let primary_name = &input_arrays[0].name;
                return Err(SpecError::InvalidDomain {
                    span: arr.span,
                    message: format!(
                        "budget 'len({})' references secondary variable-length input array without 'require len({}) == len({primary_name})'",
                        arr.node, arr.node
                    ),
                });
            }
            if let Some(&(_, ty)) = scalars.get(&arr.node) {
                return Err(SpecError::Type {
                    span: arr.span,
                    message: format!("budget 'len({})' requires Array<U64>, found {ty}", arr.node),
                });
            }
            Err(SpecError::InvalidDomain {
                span: arr.span,
                message: format!(
                    "budget 'len({})' references unknown array '{}'",
                    arr.node, arr.node
                ),
            })
        }
        BudgetLenPolicy::Machine { env } => {
            let Some(&ty) = env.vars.get(&arr.node) else {
                return Err(SpecError::InvalidDomain {
                    span: arr.span,
                    message: format!(
                        "machine budget 'len({})' references unknown state array '{}'",
                        arr.node, arr.node
                    ),
                });
            };
            match ty {
                Type::ArrayU64 { min_len, max_len } if min_len == max_len => {
                    Ok(BudgetLenResolution::FixedConst(min_len))
                }
                Type::ArrayU64 { .. } => Err(SpecError::InvalidDomain {
                    span: arr.span,
                    message: format!(
                        "machine budget 'len({})' requires a fixed-size state array",
                        arr.node
                    ),
                }),
                other => Err(SpecError::Type {
                    span: arr.span,
                    message: format!(
                        "budget 'len({})' requires Array<U64>, found {other}",
                        arr.node
                    ),
                }),
            }
        }
        BudgetLenPolicy::Compose => Err(SpecError::InvalidDomain {
            span: arr.span,
            message: format!(
                "compose step budget cannot reference 'len({})'; use a constant step bound",
                arr.node
            ),
        }),
    }
}

fn add_linear_rational_u128(
    lin_num: &mut u128,
    lin_den: &mut u128,
    num: u128,
    den: u128,
    span: Span,
) -> Result<(), SpecError> {
    if num == 0 {
        return Ok(());
    }
    let a_num = lin_num
        .checked_mul(den)
        .ok_or_else(|| SpecError::InvalidDomain {
            span,
            message: "linear budget rational numerator overflow".to_string(),
        })?;
    let b_num = num
        .checked_mul(*lin_den)
        .ok_or_else(|| SpecError::InvalidDomain {
            span,
            message: "linear budget rational numerator overflow".to_string(),
        })?;
    let new_num = a_num
        .checked_add(b_num)
        .ok_or_else(|| SpecError::InvalidDomain {
            span,
            message: "linear budget rational numerator overflow".to_string(),
        })?;
    let new_den = lin_den
        .checked_mul(den)
        .ok_or_else(|| SpecError::InvalidDomain {
            span,
            message: "linear budget rational denominator overflow".to_string(),
        })?;
    let g = gcd_u128(new_num, new_den);
    *lin_num = new_num / g;
    *lin_den = new_den / g;
    Ok(())
}

fn validate_and_lower_budget_expr(
    expr: &BudgetExprAst,
    policy: &BudgetLenPolicy<'_>,
) -> Result<BudgetExpr, SpecError> {
    let mut lin_num: u128 = 0;
    let mut lin_den: u128 = 1;
    let mut log_mul: u64 = 0;
    let mut quad_mul: u64 = 0;
    let mut const_val: u64 = 0;

    for term in &expr.terms {
        match &term.node {
            BudgetTerm::Linear { num, den, array } => {
                if *den == 0 {
                    return Err(SpecError::InvalidDomain {
                        span: term.span,
                        message: "budget denominator must be at least 1".to_string(),
                    });
                }
                match resolve_budget_array_ident(array, policy)? {
                    BudgetLenResolution::PrimaryN => {
                        add_linear_rational_u128(
                            &mut lin_num,
                            &mut lin_den,
                            *num as u128,
                            *den as u128,
                            term.span,
                        )?;
                    }
                    BudgetLenResolution::FixedConst(fixed_len) => {
                        let prod =
                            (*num as u128)
                                .checked_mul(fixed_len as u128)
                                .ok_or_else(|| SpecError::InvalidDomain {
                                    span: term.span,
                                    message: "fixed-length linear budget term overflow".to_string(),
                                })?;
                        let folded_u128 = ceil_div_u128_exact(prod, *den as u128);
                        let folded =
                            u64::try_from(folded_u128).map_err(|_| SpecError::InvalidDomain {
                                span: term.span,
                                message: "fixed-length linear budget term exceeds U64".to_string(),
                            })?;
                        const_val = const_val.checked_add(folded).ok_or_else(|| {
                            SpecError::InvalidDomain {
                                span: term.span,
                                message: "constant budget term overflow".to_string(),
                            }
                        })?;
                    }
                }
            }
            BudgetTerm::Quadratic {
                coeff,
                array1,
                array2,
            } => {
                let r1 = resolve_budget_array_ident(array1, policy)?;
                let r2 = resolve_budget_array_ident(array2, policy)?;
                match (r1, r2) {
                    (BudgetLenResolution::PrimaryN, BudgetLenResolution::PrimaryN) => {
                        quad_mul = quad_mul.checked_add(*coeff).ok_or_else(|| {
                            SpecError::InvalidDomain {
                                span: term.span,
                                message: "quadratic budget coefficient overflow".to_string(),
                            }
                        })?;
                    }
                    (BudgetLenResolution::FixedConst(c1), BudgetLenResolution::FixedConst(c2)) => {
                        let prod = (*coeff as u128)
                            .checked_mul(c1 as u128)
                            .and_then(|v| v.checked_mul(c2 as u128))
                            .ok_or_else(|| SpecError::InvalidDomain {
                                span: term.span,
                                message: "fixed-length quadratic budget term overflow".to_string(),
                            })?;
                        let folded = u64::try_from(prod).map_err(|_| SpecError::InvalidDomain {
                            span: term.span,
                            message: "fixed-length quadratic budget term exceeds U64".to_string(),
                        })?;
                        const_val = const_val.checked_add(folded).ok_or_else(|| {
                            SpecError::InvalidDomain {
                                span: term.span,
                                message: "constant budget term overflow".to_string(),
                            }
                        })?;
                    }
                    (BudgetLenResolution::PrimaryN, BudgetLenResolution::FixedConst(c))
                    | (BudgetLenResolution::FixedConst(c), BudgetLenResolution::PrimaryN) => {
                        let lin_c = (*coeff as u128).checked_mul(c as u128).ok_or_else(|| {
                            SpecError::InvalidDomain {
                                span: term.span,
                                message: "mixed quadratic budget term overflow".to_string(),
                            }
                        })?;
                        add_linear_rational_u128(&mut lin_num, &mut lin_den, lin_c, 1, term.span)?;
                    }
                }
            }
            BudgetTerm::Log2 { coeff, array } => match resolve_budget_array_ident(array, policy)? {
                BudgetLenResolution::PrimaryN => {
                    log_mul =
                        log_mul
                            .checked_add(*coeff)
                            .ok_or_else(|| SpecError::InvalidDomain {
                                span: term.span,
                                message: "logarithmic budget coefficient overflow".to_string(),
                            })?;
                }
                BudgetLenResolution::FixedConst(fixed_len) => {
                    let folded = (*coeff).checked_mul(nat_log2(fixed_len)).ok_or_else(|| {
                        SpecError::InvalidDomain {
                            span: term.span,
                            message: "fixed-length logarithmic budget term overflow".to_string(),
                        }
                    })?;
                    const_val =
                        const_val
                            .checked_add(folded)
                            .ok_or_else(|| SpecError::InvalidDomain {
                                span: term.span,
                                message: "constant budget term overflow".to_string(),
                            })?;
                }
            },
            BudgetTerm::Const(c) => {
                const_val = const_val
                    .checked_add(*c)
                    .ok_or_else(|| SpecError::InvalidDomain {
                        span: term.span,
                        message: "constant budget term overflow".to_string(),
                    })?;
            }
            _ => {
                return Err(SpecError::InvalidDomain {
                    span: term.span,
                    message: "extended v3 budget term cannot be lowered in v2 mode".to_string(),
                });
            }
        }
    }

    if lin_num > u64::MAX as u128 || lin_den > u64::MAX as u128 {
        return Err(SpecError::InvalidDomain {
            span: expr.span,
            message: "normalized rational budget coefficient exceeds U64".to_string(),
        });
    }

    Ok(BudgetExpr {
        lin_num: lin_num as u64,
        lin_den: lin_den as u64,
        log_mul,
        quad_mul,
        const_val,
    }
    .normalize())
}

pub(super) fn route_graph_has_cycle(adj: &[Vec<usize>]) -> bool {
    let n = adj.len();
    // 0 = unvisited, 1 = visiting (on stack), 2 = visited
    let mut color = vec![0u8; n];
    for start in 0..n {
        if color[start] != 0 {
            continue;
        }
        let mut stack: Vec<(usize, usize)> = vec![(start, 0)];
        color[start] = 1;
        while let Some((u, idx)) = stack.last_mut() {
            let u_val = *u;
            if *idx < adj[u_val].len() {
                let v = adj[u_val][*idx];
                *idx += 1;
                if color[v] == 1 {
                    return true;
                }
                if color[v] == 0 {
                    color[v] = 1;
                    stack.push((v, 0));
                }
            } else {
                color[u_val] = 2;
                stack.pop();
            }
        }
    }
    false
}

// ---------------------------------------------------------------------------
// Typechecking expressions
// ---------------------------------------------------------------------------

pub(super) fn check_assignable_expr(
    expr: &Spanned<Expr>,
    expected: Type,
    env: &mut Env,
) -> Result<(), SpecError> {
    if matches!(expected, Type::Bitset { .. }) {
        let found = check_expr(expr, env)?;
        if found != expected && found != Type::U64 {
            return Err(SpecError::Type {
                span: expr.span,
                message: format!("expected {expected} or U64, found {found}"),
            });
        }
        return Ok(());
    }
    let found = check_expr(expr, env)?;
    if found != expected {
        return Err(SpecError::Type {
            span: expr.span,
            message: format!("expected type {expected}, found {found}"),
        });
    }
    Ok(())
}

pub(super) fn check_expr(expr: &Spanned<Expr>, env: &mut Env) -> Result<Type, SpecError> {
    env.enter_depth(expr.span)?;
    let res = check_expr_inner(expr, env);
    env.exit_depth();
    res
}

fn check_expr_inner(expr: &Spanned<Expr>, env: &mut Env) -> Result<Type, SpecError> {
    match &expr.node {
        Expr::Int(_) => Ok(Type::U64),
        Expr::Bool(_) => Ok(Type::Bool),
        Expr::Unit => Ok(Type::Unit),
        Expr::Var(name) => env
            .vars
            .get(name)
            .copied()
            .ok_or_else(|| SpecError::UnboundIdent {
                span: expr.span,
                name: name.clone(),
            }),
        Expr::FieldAccess { alias, field } => {
            if env.mode != ExprMode::Compose {
                return Err(SpecError::Type {
                    span: expr.span,
                    message: format!(
                        "qualified field '{}.{}' is only valid inside a 'compose' invariant",
                        alias.node, field.node
                    ),
                });
            }
            let Some(child) = env.children.get(&alias.node) else {
                return Err(SpecError::UnboundIdent {
                    span: alias.span,
                    name: alias.node.clone(),
                });
            };
            if let Some(&(_, ty)) = child.fields.get(&field.node) {
                Ok(ty)
            } else if child.params.contains_key(&field.node) {
                Ok(Type::U64)
            } else {
                Err(SpecError::UnboundIdent {
                    span: field.span,
                    name: format!("{}.{}", alias.node, field.node),
                })
            }
        }
        Expr::Index { array, index } => {
            let Some(&arr_ty) = env.vars.get(&array.node) else {
                return Err(SpecError::UnboundIdent {
                    span: array.span,
                    name: array.node.clone(),
                });
            };
            if !matches!(arr_ty, Type::ArrayU64 { .. }) {
                return Err(SpecError::Type {
                    span: array.span,
                    message: format!("cannot index non-array '{}' of type {arr_ty}", array.node),
                });
            }
            let idx_ty = check_expr(index, env)?;
            if idx_ty != Type::U64 {
                return Err(SpecError::Type {
                    span: index.span,
                    message: format!("array index must have type U64, found {idx_ty}"),
                });
            }
            Ok(Type::U64)
        }
        Expr::FieldIndex {
            alias,
            field,
            index,
        } => {
            if env.mode != ExprMode::Compose {
                return Err(SpecError::Type {
                    span: expr.span,
                    message: format!(
                        "qualified field index '{}.{}[...]' is only valid inside a 'compose' invariant",
                        alias.node, field.node
                    ),
                });
            }
            let Some(child) = env.children.get(&alias.node) else {
                return Err(SpecError::UnboundIdent {
                    span: alias.span,
                    name: alias.node.clone(),
                });
            };
            let Some(&(_, ty)) = child.fields.get(&field.node) else {
                return Err(SpecError::UnboundIdent {
                    span: field.span,
                    name: format!("{}.{}", alias.node, field.node),
                });
            };
            if !matches!(ty, Type::ArrayU64 { .. }) {
                return Err(SpecError::Type {
                    span: field.span,
                    message: format!(
                        "cannot index non-array child field '{}.{}' of type {ty}",
                        alias.node, field.node
                    ),
                });
            }
            let idx_ty = check_expr(index, env)?;
            if idx_ty != Type::U64 {
                return Err(SpecError::Type {
                    span: index.span,
                    message: format!("array index must have type U64, found {idx_ty}"),
                });
            }
            Ok(Type::U64)
        }
        Expr::Len(ident) => {
            let Some(&ty) = env.vars.get(&ident.node) else {
                return Err(SpecError::UnboundIdent {
                    span: ident.span,
                    name: ident.node.clone(),
                });
            };
            if !matches!(ty, Type::ArrayU64 { .. }) {
                return Err(SpecError::Type {
                    span: ident.span,
                    message: format!("'len({})' requires Array<U64>, found {ty}", ident.node),
                });
            }
            Ok(Type::U64)
        }
        Expr::OldVar(ident) => {
            if env.mode != ExprMode::Machine {
                return Err(SpecError::Type {
                    span: expr.span,
                    message:
                        "'old(...)' is only valid inside 'machine' or 'compose' specifications"
                            .to_string(),
                });
            }
            let Some(&(_, ty)) = env.state_names.get(&ident.node) else {
                return Err(SpecError::Type {
                    span: ident.span,
                    message: format!("'old({})' requires a machine state variable", ident.node),
                });
            };
            if matches!(ty, Type::ArrayU64 { .. }) {
                return Err(SpecError::Type {
                    span: ident.span,
                    message: format!(
                        "'old({})' on array state requires an index: 'old({}[i])'",
                        ident.node, ident.node
                    ),
                });
            }
            Ok(ty)
        }
        Expr::OldIndex { array, index } => {
            if env.mode != ExprMode::Machine {
                return Err(SpecError::Type {
                    span: expr.span,
                    message:
                        "'old(...)' is only valid inside 'machine' or 'compose' specifications"
                            .to_string(),
                });
            }
            let Some(&(_, ty)) = env.state_names.get(&array.node) else {
                return Err(SpecError::Type {
                    span: array.span,
                    message: format!("'old({}[...])' requires a machine state array", array.node),
                });
            };
            if !matches!(ty, Type::ArrayU64 { .. }) {
                return Err(SpecError::Type {
                    span: array.span,
                    message: format!(
                        "cannot index non-array state '{}' of type {ty} inside 'old(...)'",
                        array.node
                    ),
                });
            }
            let idx_ty = check_expr(index, env)?;
            if idx_ty != Type::U64 {
                return Err(SpecError::Type {
                    span: index.span,
                    message: format!("array index must have type U64, found {idx_ty}"),
                });
            }
            Ok(Type::U64)
        }
        Expr::OldField { alias, field } => {
            if env.mode != ExprMode::Compose {
                return Err(SpecError::Type {
                    span: expr.span,
                    message: "'old(alias.field)' is only valid inside 'compose' invariants"
                        .to_string(),
                });
            }
            let Some(child) = env.children.get(&alias.node) else {
                return Err(SpecError::UnboundIdent {
                    span: alias.span,
                    name: alias.node.clone(),
                });
            };
            let Some(&(_, ty)) = child.fields.get(&field.node) else {
                return Err(SpecError::UnboundIdent {
                    span: field.span,
                    name: format!("{}.{}", alias.node, field.node),
                });
            };
            if matches!(ty, Type::ArrayU64 { .. }) {
                return Err(SpecError::Type {
                    span: field.span,
                    message: format!(
                        "'old({}.{})' on array field requires an index",
                        alias.node, field.node
                    ),
                });
            }
            Ok(ty)
        }
        Expr::OldFieldIndex {
            alias,
            field,
            index,
        } => {
            if env.mode != ExprMode::Compose {
                return Err(SpecError::Type {
                    span: expr.span,
                    message: "'old(alias.field[i])' is only valid inside 'compose' invariants"
                        .to_string(),
                });
            }
            let Some(child) = env.children.get(&alias.node) else {
                return Err(SpecError::UnboundIdent {
                    span: alias.span,
                    name: alias.node.clone(),
                });
            };
            let Some(&(_, ty)) = child.fields.get(&field.node) else {
                return Err(SpecError::UnboundIdent {
                    span: field.span,
                    name: format!("{}.{}", alias.node, field.node),
                });
            };
            if !matches!(ty, Type::ArrayU64 { .. }) {
                return Err(SpecError::Type {
                    span: field.span,
                    message: format!(
                        "cannot index non-array field '{}.{}' of type {ty} inside 'old(...)'",
                        alias.node, field.node
                    ),
                });
            }
            let idx_ty = check_expr(index, env)?;
            if idx_ty != Type::U64 {
                return Err(SpecError::Type {
                    span: index.span,
                    message: format!("array index must have type U64, found {idx_ty}"),
                });
            }
            Ok(Type::U64)
        }
        Expr::Sum(ident) => {
            let Some(&ty) = env.vars.get(&ident.node) else {
                return Err(SpecError::UnboundIdent {
                    span: ident.span,
                    name: ident.node.clone(),
                });
            };
            if !matches!(ty, Type::ArrayU64 { .. }) {
                return Err(SpecError::Type {
                    span: ident.span,
                    message: format!("'sum({})' requires Array<U64>, found {ty}", ident.node),
                });
            }
            Ok(Type::U64)
        }
        Expr::SumField { alias, field } => {
            if env.mode != ExprMode::Compose {
                return Err(SpecError::Type {
                    span: expr.span,
                    message: "'sum(alias.field)' is only valid inside 'compose' invariants"
                        .to_string(),
                });
            }
            let Some(child) = env.children.get(&alias.node) else {
                return Err(SpecError::UnboundIdent {
                    span: alias.span,
                    name: alias.node.clone(),
                });
            };
            let Some(&(_, ty)) = child.fields.get(&field.node) else {
                return Err(SpecError::UnboundIdent {
                    span: field.span,
                    name: format!("{}.{}", alias.node, field.node),
                });
            };
            if !matches!(ty, Type::ArrayU64 { .. }) {
                return Err(SpecError::Type {
                    span: field.span,
                    message: format!(
                        "'sum({}.{})' requires Array<U64>, found {ty}",
                        alias.node, field.node
                    ),
                });
            }
            Ok(Type::U64)
        }
        Expr::SumRange { var, lo, hi, body } => {
            let lo_ty = check_expr(lo, env)?;
            if lo_ty != Type::U64 {
                return Err(SpecError::Type {
                    span: lo.span,
                    message: format!("'sum' lower bound must have type U64, found {lo_ty}"),
                });
            }
            let hi_ty = check_expr(hi, env)?;
            if hi_ty != Type::U64 {
                return Err(SpecError::Type {
                    span: hi.span,
                    message: format!("'sum' upper bound must have type U64, found {hi_ty}"),
                });
            }
            check_non_empty_const_range(lo, hi, env, expr.span, "sum")?;
            env.with_bound_var(var, Type::U64, |env| {
                let body_ty = check_expr(body, env)?;
                if body_ty != Type::U64 {
                    return Err(SpecError::Type {
                        span: body.span,
                        message: format!("'sum' body must have type U64, found {body_ty}"),
                    });
                }
                Ok(Type::U64)
            })
        }
        Expr::Bit { target, index } => {
            let t_ty = check_expr(target, env)?;
            if !matches!(t_ty, Type::Bitset { .. } | Type::U64) {
                return Err(SpecError::Type {
                    span: target.span,
                    message: format!("'bit' first argument must be Bitset or U64, found {t_ty}"),
                });
            }
            let i_ty = check_expr(index, env)?;
            if i_ty != Type::U64 {
                return Err(SpecError::Type {
                    span: index.span,
                    message: format!("'bit' index must have type U64, found {i_ty}"),
                });
            }
            Ok(Type::Bool)
        }
        Expr::SetBit { target, index } | Expr::ClearBit { target, index } => {
            let op_name = if matches!(expr.node, Expr::SetBit { .. }) {
                "set_bit"
            } else {
                "clear_bit"
            };
            let t_ty = check_expr(target, env)?;
            if !matches!(t_ty, Type::Bitset { .. } | Type::U64) {
                return Err(SpecError::Type {
                    span: target.span,
                    message: format!(
                        "'{op_name}' first argument must be Bitset or U64, found {t_ty}"
                    ),
                });
            }
            let i_ty = check_expr(index, env)?;
            if i_ty != Type::U64 {
                return Err(SpecError::Type {
                    span: index.span,
                    message: format!("'{op_name}' index must have type U64, found {i_ty}"),
                });
            }
            Ok(t_ty)
        }
        Expr::Popcount(target) => {
            let t_ty = check_expr(target, env)?;
            if !matches!(t_ty, Type::Bitset { .. } | Type::U64) {
                return Err(SpecError::Type {
                    span: target.span,
                    message: format!("'popcount' argument must be Bitset or U64, found {t_ty}"),
                });
            }
            Ok(Type::U64)
        }
        Expr::Min { lhs, rhs } | Expr::Max { lhs, rhs } => {
            let op_name = if matches!(expr.node, Expr::Min { .. }) {
                "min"
            } else {
                "max"
            };
            let l_ty = check_expr(lhs, env)?;
            let r_ty = check_expr(rhs, env)?;
            if l_ty != Type::U64 || r_ty != Type::U64 {
                return Err(SpecError::Type {
                    span: expr.span,
                    message: format!("'{op_name}' requires U64 operands, found {l_ty} and {r_ty}"),
                });
            }
            Ok(Type::U64)
        }
        Expr::Count { var, lo, hi, body } => {
            let lo_ty = check_expr(lo, env)?;
            if lo_ty != Type::U64 {
                return Err(SpecError::Type {
                    span: lo.span,
                    message: format!("'count' lower bound must have type U64, found {lo_ty}"),
                });
            }
            let hi_ty = check_expr(hi, env)?;
            if hi_ty != Type::U64 {
                return Err(SpecError::Type {
                    span: hi.span,
                    message: format!("'count' upper bound must have type U64, found {hi_ty}"),
                });
            }
            check_non_empty_const_range(lo, hi, env, expr.span, "count")?;
            env.with_bound_var(var, Type::U64, |env| {
                let body_ty = check_expr(body, env)?;
                if body_ty != Type::Bool {
                    return Err(SpecError::Type {
                        span: body.span,
                        message: format!("'count' predicate must have type Bool, found {body_ty}"),
                    });
                }
                Ok(Type::U64)
            })
        }
        Expr::Not(inner) => {
            let ty = check_expr(inner, env)?;
            if ty != Type::Bool {
                return Err(SpecError::Type {
                    span: inner.span,
                    message: format!("logical '!' requires Bool operand, found {ty}"),
                });
            }
            Ok(Type::Bool)
        }
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => {
            let c_ty = check_expr(cond, env)?;
            if c_ty != Type::Bool {
                return Err(SpecError::Type {
                    span: cond.span,
                    message: format!("'if' condition must have type Bool, found {c_ty}"),
                });
            }
            let t_ty = check_expr(then_branch, env)?;
            let e_ty = check_expr(else_branch, env)?;
            if t_ty == e_ty && matches!(t_ty, Type::U64 | Type::Bool | Type::Bitset { .. }) {
                Ok(t_ty)
            } else if matches!(
                (t_ty, e_ty),
                (Type::U64, Type::Bitset { .. }) | (Type::Bitset { .. }, Type::U64)
            ) {
                Ok(Type::U64)
            } else {
                Err(SpecError::Type {
                    span: expr.span,
                    message: format!(
                        "'if' branches must have matching U64, Bool, or Bitset types, found {t_ty} and {e_ty}"
                    ),
                })
            }
        }
        Expr::Let { var, value, body } => {
            let val_ty = check_expr(value, env)?;
            if !matches!(val_ty, Type::U64 | Type::Bool | Type::Bitset { .. }) {
                return Err(SpecError::Type {
                    span: value.span,
                    message: format!(
                        "'let' binding '{}' must have type U64, Bool, or Bitset, found {val_ty}",
                        var.node
                    ),
                });
            }
            env.with_bound_var(var, val_ty, |env| check_expr(body, env))
        }
        Expr::Forall { var, lo, hi, body } | Expr::Exists { var, lo, hi, body } => {
            let kind = if matches!(expr.node, Expr::Forall { .. }) {
                "forall"
            } else {
                "exists"
            };
            let lo_ty = check_expr(lo, env)?;
            if lo_ty != Type::U64 {
                return Err(SpecError::Type {
                    span: lo.span,
                    message: format!("'{kind}' lower bound must have type U64, found {lo_ty}"),
                });
            }
            let hi_ty = check_expr(hi, env)?;
            if hi_ty != Type::U64 {
                return Err(SpecError::Type {
                    span: hi.span,
                    message: format!("'{kind}' upper bound must have type U64, found {hi_ty}"),
                });
            }
            check_non_empty_const_range(lo, hi, env, expr.span, kind)?;
            env.with_bound_var(var, Type::U64, |env| {
                let body_ty = check_expr(body, env)?;
                if body_ty != Type::Bool {
                    return Err(SpecError::Type {
                        span: body.span,
                        message: format!("'{kind}' body must have type Bool, found {body_ty}"),
                    });
                }
                Ok(Type::Bool)
            })
        }
        Expr::Binary { op, lhs, rhs } => {
            let l_ty = check_expr(lhs, env)?;
            let r_ty = check_expr(rhs, env)?;
            match op {
                BinOp::Iff | BinOp::Implies | BinOp::Or | BinOp::And => {
                    if l_ty != Type::Bool || r_ty != Type::Bool {
                        return Err(SpecError::Type {
                            span: expr.span,
                            message: format!(
                                "logical operator {op:?} requires Bool operands, found {l_ty} and {r_ty}"
                            ),
                        });
                    }
                    Ok(Type::Bool)
                }
                BinOp::Eq | BinOp::Ne => {
                    let compat = l_ty == r_ty
                        && matches!(l_ty, Type::U64 | Type::Bool | Type::Bitset { .. })
                        || matches!(
                            (l_ty, r_ty),
                            (Type::U64, Type::Bitset { .. }) | (Type::Bitset { .. }, Type::U64)
                        );
                    if !compat {
                        return Err(SpecError::Type {
                            span: expr.span,
                            message: format!(
                                "equality comparison {op:?} requires matching scalar types, found {l_ty} and {r_ty}"
                            ),
                        });
                    }
                    Ok(Type::Bool)
                }
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    if l_ty != Type::U64 || r_ty != Type::U64 {
                        return Err(SpecError::Type {
                            span: expr.span,
                            message: format!(
                                "ordered comparison {op:?} requires U64 operands, found {l_ty} and {r_ty}"
                            ),
                        });
                    }
                    Ok(Type::Bool)
                }
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                    if l_ty != Type::U64 || r_ty != Type::U64 {
                        return Err(SpecError::Type {
                            span: expr.span,
                            message: format!(
                                "arithmetic operator {op:?} requires U64 operands, found {l_ty} and {r_ty}"
                            ),
                        });
                    }
                    Ok(Type::U64)
                }
                BinOp::BitOr | BinOp::BitXor | BinOp::BitAnd | BinOp::Shl | BinOp::Shr => {
                    let l_ok = matches!(l_ty, Type::U64 | Type::Bitset { .. });
                    let r_ok = matches!(r_ty, Type::U64 | Type::Bitset { .. });
                    if !l_ok || !r_ok {
                        return Err(SpecError::Type {
                            span: expr.span,
                            message: format!(
                                "bitwise operator {op:?} requires U64 or Bitset operands, found {l_ty} and {r_ty}"
                            ),
                        });
                    }
                    Ok(Type::U64)
                }
            }
        }
        other => Err(SpecError::Type {
            span: expr.span,
            message: format!("expression {other:?} is not supported in v2 typechecking"),
        }),
    }
}

pub(super) fn check_non_empty_const_range(
    lo: &Spanned<Expr>,
    hi: &Spanned<Expr>,
    env: &Env,
    span: Span,
    kind: &str,
) -> Result<(), SpecError> {
    if let (Some(lo_val), Some(hi_val)) =
        (eval_const_u64(&lo.node, env), eval_const_u64(&hi.node, env))
        && lo_val >= hi_val
    {
        return Err(SpecError::DeadGuard {
            span,
            message: format!("empty constant '{kind}' range {lo_val}..{hi_val}"),
        });
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Static constant evaluation, dead-guard, & vacuity pre-checks
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum TrivialTruth {
    AlwaysFalse,
    AlwaysTrue,
    Unknown,
}

pub(super) fn eval_const_bool(expr: &Expr, env: &Env) -> Option<bool> {
    match eval_trivial_truth(expr, env) {
        TrivialTruth::AlwaysTrue => Some(true),
        TrivialTruth::AlwaysFalse => Some(false),
        TrivialTruth::Unknown => None,
    }
}

pub(super) fn eval_const_u64(expr: &Expr, env: &Env) -> Option<u64> {
    match expr {
        Expr::Int(v) => Some(*v),
        Expr::Var(name) => env.consts.get(name).copied(),
        Expr::FieldAccess { alias, field } => env
            .children
            .get(&alias.node)?
            .params
            .get(&field.node)
            .copied(),
        Expr::Len(ident) => match env.vars.get(&ident.node) {
            Some(Type::ArrayU64 { min_len, max_len }) if min_len == max_len => Some(*min_len),
            _ => None,
        },
        Expr::Min { lhs, rhs } => {
            Some(eval_const_u64(&lhs.node, env)?.min(eval_const_u64(&rhs.node, env)?))
        }
        Expr::Max { lhs, rhs } => {
            Some(eval_const_u64(&lhs.node, env)?.max(eval_const_u64(&rhs.node, env)?))
        }
        Expr::Popcount(inner) => Some(eval_const_u64(&inner.node, env)?.count_ones() as u64),
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => match eval_trivial_truth(&cond.node, env) {
            TrivialTruth::AlwaysTrue => eval_const_u64(&then_branch.node, env),
            TrivialTruth::AlwaysFalse => eval_const_u64(&else_branch.node, env),
            TrivialTruth::Unknown => None,
        },
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_const_u64(&lhs.node, env)?;
            let r = eval_const_u64(&rhs.node, env)?;
            match op {
                BinOp::Add => Some(l.wrapping_add(r)),
                BinOp::Sub => Some(l.wrapping_sub(r)),
                BinOp::Mul => Some(l.wrapping_mul(r)),
                BinOp::Div => Some(l.checked_div(r).unwrap_or(0)),
                BinOp::Mod => Some(l.checked_rem(r).unwrap_or(l)),
                BinOp::BitAnd => Some(l & r),
                BinOp::BitOr => Some(l | r),
                BinOp::BitXor => Some(l ^ r),
                BinOp::Shl => Some(l.wrapping_shl((r % 64) as u32)),
                BinOp::Shr => Some(l.wrapping_shr((r % 64) as u32)),
                _ => None,
            }
        }
        _ => None,
    }
}

fn expr_eq_structural(a: &Expr, b: &Expr) -> bool {
    match (a, b) {
        (Expr::Int(x), Expr::Int(y)) => x == y,
        (Expr::Bool(x), Expr::Bool(y)) => x == y,
        (Expr::Unit, Expr::Unit) => true,
        (Expr::Var(x), Expr::Var(y)) => x == y,
        (
            Expr::FieldAccess {
                alias: a1,
                field: f1,
            },
            Expr::FieldAccess {
                alias: a2,
                field: f2,
            },
        )
        | (
            Expr::OldField {
                alias: a1,
                field: f1,
            },
            Expr::OldField {
                alias: a2,
                field: f2,
            },
        )
        | (
            Expr::SumField {
                alias: a1,
                field: f1,
            },
            Expr::SumField {
                alias: a2,
                field: f2,
            },
        ) => a1.node == a2.node && f1.node == f2.node,
        (Expr::Len(x), Expr::Len(y))
        | (Expr::Sum(x), Expr::Sum(y))
        | (Expr::OldVar(x), Expr::OldVar(y)) => x.node == y.node,
        (
            Expr::Index {
                array: a1,
                index: i1,
            },
            Expr::Index {
                array: a2,
                index: i2,
            },
        )
        | (
            Expr::OldIndex {
                array: a1,
                index: i1,
            },
            Expr::OldIndex {
                array: a2,
                index: i2,
            },
        ) => a1.node == a2.node && expr_eq_structural(&i1.node, &i2.node),
        (
            Expr::FieldIndex {
                alias: a1,
                field: f1,
                index: i1,
            },
            Expr::FieldIndex {
                alias: a2,
                field: f2,
                index: i2,
            },
        )
        | (
            Expr::OldFieldIndex {
                alias: a1,
                field: f1,
                index: i1,
            },
            Expr::OldFieldIndex {
                alias: a2,
                field: f2,
                index: i2,
            },
        ) => a1.node == a2.node && f1.node == f2.node && expr_eq_structural(&i1.node, &i2.node),
        (
            Expr::Bit {
                target: t1,
                index: i1,
            },
            Expr::Bit {
                target: t2,
                index: i2,
            },
        )
        | (
            Expr::SetBit {
                target: t1,
                index: i1,
            },
            Expr::SetBit {
                target: t2,
                index: i2,
            },
        )
        | (
            Expr::ClearBit {
                target: t1,
                index: i1,
            },
            Expr::ClearBit {
                target: t2,
                index: i2,
            },
        ) => expr_eq_structural(&t1.node, &t2.node) && expr_eq_structural(&i1.node, &i2.node),
        (Expr::Min { lhs: l1, rhs: r1 }, Expr::Min { lhs: l2, rhs: r2 })
        | (Expr::Max { lhs: l1, rhs: r1 }, Expr::Max { lhs: l2, rhs: r2 }) => {
            expr_eq_structural(&l1.node, &l2.node) && expr_eq_structural(&r1.node, &r2.node)
        }
        (Expr::Popcount(x), Expr::Popcount(y)) | (Expr::Not(x), Expr::Not(y)) => {
            expr_eq_structural(&x.node, &y.node)
        }
        (
            Expr::Ite {
                cond: c1,
                then_branch: t1,
                else_branch: e1,
            },
            Expr::Ite {
                cond: c2,
                then_branch: t2,
                else_branch: e2,
            },
        ) => {
            expr_eq_structural(&c1.node, &c2.node)
                && expr_eq_structural(&t1.node, &t2.node)
                && expr_eq_structural(&e1.node, &e2.node)
        }
        (
            Expr::Let {
                var: v1,
                value: val1,
                body: b1,
            },
            Expr::Let {
                var: v2,
                value: val2,
                body: b2,
            },
        ) => {
            v1.node == v2.node
                && expr_eq_structural(&val1.node, &val2.node)
                && expr_eq_structural(&b1.node, &b2.node)
        }
        (
            Expr::Binary {
                op: o1,
                lhs: l1,
                rhs: r1,
            },
            Expr::Binary {
                op: o2,
                lhs: l2,
                rhs: r2,
            },
        ) => {
            o1 == o2
                && expr_eq_structural(&l1.node, &l2.node)
                && expr_eq_structural(&r1.node, &r2.node)
        }
        (
            Expr::Forall {
                var: v1,
                lo: lo1,
                hi: hi1,
                body: b1,
            },
            Expr::Forall {
                var: v2,
                lo: lo2,
                hi: hi2,
                body: b2,
            },
        )
        | (
            Expr::Exists {
                var: v1,
                lo: lo1,
                hi: hi1,
                body: b1,
            },
            Expr::Exists {
                var: v2,
                lo: lo2,
                hi: hi2,
                body: b2,
            },
        )
        | (
            Expr::SumRange {
                var: v1,
                lo: lo1,
                hi: hi1,
                body: b1,
            },
            Expr::SumRange {
                var: v2,
                lo: lo2,
                hi: hi2,
                body: b2,
            },
        )
        | (
            Expr::Count {
                var: v1,
                lo: lo1,
                hi: hi1,
                body: b1,
            },
            Expr::Count {
                var: v2,
                lo: lo2,
                hi: hi2,
                body: b2,
            },
        ) => {
            v1.node == v2.node
                && expr_eq_structural(&lo1.node, &lo2.node)
                && expr_eq_structural(&hi1.node, &hi2.node)
                && expr_eq_structural(&b1.node, &b2.node)
        }
        _ => false,
    }
}

fn range_known_non_empty(lo: &Expr, hi: &Expr, env: &Env) -> bool {
    let Some(lo_val) = eval_const_u64(lo, env) else {
        return false;
    };
    if let Some(hi_val) = eval_const_u64(hi, env) {
        return lo_val < hi_val;
    }
    if let Expr::Len(arr) = hi
        && let Some(Type::ArrayU64 { min_len, .. }) = env.vars.get(&arr.node)
    {
        return lo_val < *min_len;
    }
    false
}

pub(super) fn eval_trivial_truth(expr: &Expr, env: &Env) -> TrivialTruth {
    match expr {
        Expr::Bool(true) => TrivialTruth::AlwaysTrue,
        Expr::Bool(false) => TrivialTruth::AlwaysFalse,
        Expr::Not(inner) => match eval_trivial_truth(&inner.node, env) {
            TrivialTruth::AlwaysTrue => TrivialTruth::AlwaysFalse,
            TrivialTruth::AlwaysFalse => TrivialTruth::AlwaysTrue,
            TrivialTruth::Unknown => TrivialTruth::Unknown,
        },
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => match eval_trivial_truth(&cond.node, env) {
            TrivialTruth::AlwaysTrue => eval_trivial_truth(&then_branch.node, env),
            TrivialTruth::AlwaysFalse => eval_trivial_truth(&else_branch.node, env),
            TrivialTruth::Unknown => {
                let t = eval_trivial_truth(&then_branch.node, env);
                let e = eval_trivial_truth(&else_branch.node, env);
                if t == e { t } else { TrivialTruth::Unknown }
            }
        },
        Expr::Let { body, .. } => eval_trivial_truth(&body.node, env),
        Expr::Exists { lo, hi, body, .. } => {
            let body_truth = eval_trivial_truth(&body.node, env);
            if body_truth == TrivialTruth::AlwaysFalse {
                TrivialTruth::AlwaysFalse
            } else if body_truth == TrivialTruth::AlwaysTrue
                && range_known_non_empty(&lo.node, &hi.node, env)
            {
                TrivialTruth::AlwaysTrue
            } else {
                TrivialTruth::Unknown
            }
        }
        Expr::Forall { lo, hi, body, .. } => {
            let body_truth = eval_trivial_truth(&body.node, env);
            if body_truth == TrivialTruth::AlwaysTrue {
                TrivialTruth::AlwaysTrue
            } else if body_truth == TrivialTruth::AlwaysFalse
                && range_known_non_empty(&lo.node, &hi.node, env)
            {
                TrivialTruth::AlwaysFalse
            } else {
                TrivialTruth::Unknown
            }
        }
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::And => {
                let l = eval_trivial_truth(&lhs.node, env);
                let r = eval_trivial_truth(&rhs.node, env);
                if l == TrivialTruth::AlwaysFalse || r == TrivialTruth::AlwaysFalse {
                    return TrivialTruth::AlwaysFalse;
                }
                if l == TrivialTruth::AlwaysTrue && r == TrivialTruth::AlwaysTrue {
                    return TrivialTruth::AlwaysTrue;
                }
                if is_direct_contradiction(&lhs.node, &rhs.node) {
                    return TrivialTruth::AlwaysFalse;
                }
                TrivialTruth::Unknown
            }
            BinOp::Or => {
                let l = eval_trivial_truth(&lhs.node, env);
                let r = eval_trivial_truth(&rhs.node, env);
                if l == TrivialTruth::AlwaysTrue || r == TrivialTruth::AlwaysTrue {
                    return TrivialTruth::AlwaysTrue;
                }
                if l == TrivialTruth::AlwaysFalse && r == TrivialTruth::AlwaysFalse {
                    return TrivialTruth::AlwaysFalse;
                }
                if is_direct_tautology_disjunction(&lhs.node, &rhs.node) {
                    return TrivialTruth::AlwaysTrue;
                }
                TrivialTruth::Unknown
            }
            BinOp::Implies => {
                if expr_eq_structural(&lhs.node, &rhs.node) {
                    return TrivialTruth::AlwaysTrue;
                }
                let l = eval_trivial_truth(&lhs.node, env);
                let r = eval_trivial_truth(&rhs.node, env);
                if l == TrivialTruth::AlwaysFalse || r == TrivialTruth::AlwaysTrue {
                    TrivialTruth::AlwaysTrue
                } else if l == TrivialTruth::AlwaysTrue && r == TrivialTruth::AlwaysFalse {
                    TrivialTruth::AlwaysFalse
                } else {
                    TrivialTruth::Unknown
                }
            }
            BinOp::Iff => {
                if expr_eq_structural(&lhs.node, &rhs.node) {
                    return TrivialTruth::AlwaysTrue;
                }
                let l = eval_trivial_truth(&lhs.node, env);
                let r = eval_trivial_truth(&rhs.node, env);
                match (l, r) {
                    (TrivialTruth::AlwaysTrue, TrivialTruth::AlwaysTrue)
                    | (TrivialTruth::AlwaysFalse, TrivialTruth::AlwaysFalse) => {
                        TrivialTruth::AlwaysTrue
                    }
                    (TrivialTruth::AlwaysTrue, TrivialTruth::AlwaysFalse)
                    | (TrivialTruth::AlwaysFalse, TrivialTruth::AlwaysTrue) => {
                        TrivialTruth::AlwaysFalse
                    }
                    _ => TrivialTruth::Unknown,
                }
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let cmp = CmpOp::from_binop(*op).unwrap();
                if let (Some(lv), Some(rv)) = (
                    eval_const_u64(&lhs.node, env),
                    eval_const_u64(&rhs.node, env),
                ) {
                    let res = match cmp {
                        CmpOp::Eq => lv == rv,
                        CmpOp::Ne => lv != rv,
                        CmpOp::Lt => lv < rv,
                        CmpOp::Le => lv <= rv,
                        CmpOp::Gt => lv > rv,
                        CmpOp::Ge => lv >= rv,
                    };
                    return if res {
                        TrivialTruth::AlwaysTrue
                    } else {
                        TrivialTruth::AlwaysFalse
                    };
                }
                if let Some(0) = eval_const_u64(&rhs.node, env) {
                    match cmp {
                        CmpOp::Lt => return TrivialTruth::AlwaysFalse,
                        CmpOp::Ge => return TrivialTruth::AlwaysTrue,
                        _ => {}
                    }
                }
                if let Some(0) = eval_const_u64(&lhs.node, env) {
                    match cmp {
                        CmpOp::Gt => return TrivialTruth::AlwaysFalse,
                        CmpOp::Le => return TrivialTruth::AlwaysTrue,
                        _ => {}
                    }
                }
                if let Some(u64::MAX) = eval_const_u64(&rhs.node, env) {
                    match cmp {
                        CmpOp::Gt => return TrivialTruth::AlwaysFalse,
                        CmpOp::Le => return TrivialTruth::AlwaysTrue,
                        _ => {}
                    }
                }
                if let Some(u64::MAX) = eval_const_u64(&lhs.node, env) {
                    match cmp {
                        CmpOp::Lt => return TrivialTruth::AlwaysFalse,
                        CmpOp::Ge => return TrivialTruth::AlwaysTrue,
                        _ => {}
                    }
                }
                let lt = eval_trivial_truth(&lhs.node, env);
                let rt = eval_trivial_truth(&rhs.node, env);
                if matches!(lt, TrivialTruth::AlwaysTrue | TrivialTruth::AlwaysFalse)
                    && matches!(rt, TrivialTruth::AlwaysTrue | TrivialTruth::AlwaysFalse)
                {
                    let same = lt == rt;
                    return match cmp {
                        CmpOp::Eq => {
                            if same {
                                TrivialTruth::AlwaysTrue
                            } else {
                                TrivialTruth::AlwaysFalse
                            }
                        }
                        CmpOp::Ne => {
                            if same {
                                TrivialTruth::AlwaysFalse
                            } else {
                                TrivialTruth::AlwaysTrue
                            }
                        }
                        _ => TrivialTruth::Unknown,
                    };
                }
                if expr_eq_structural(&lhs.node, &rhs.node) {
                    return match cmp {
                        CmpOp::Eq | CmpOp::Le | CmpOp::Ge => TrivialTruth::AlwaysTrue,
                        CmpOp::Ne | CmpOp::Lt | CmpOp::Gt => TrivialTruth::AlwaysFalse,
                    };
                }
                TrivialTruth::Unknown
            }
            _ => TrivialTruth::Unknown,
        },
        _ => TrivialTruth::Unknown,
    }
}

fn is_direct_contradiction(a: &Expr, b: &Expr) -> bool {
    if let Expr::Not(inner) = a
        && expr_eq_structural(&inner.node, b)
    {
        return true;
    }
    if let Expr::Not(inner) = b
        && expr_eq_structural(a, &inner.node)
    {
        return true;
    }
    if let (
        Expr::Binary {
            op: op1,
            lhs: l1,
            rhs: r1,
        },
        Expr::Binary {
            op: op2,
            lhs: l2,
            rhs: r2,
        },
    ) = (a, b)
        && let (Some(c1), Some(c2)) = (CmpOp::from_binop(*op1), CmpOp::from_binop(*op2))
    {
        let same_dir =
            expr_eq_structural(&l1.node, &l2.node) && expr_eq_structural(&r1.node, &r2.node);
        let rev_dir =
            expr_eq_structural(&l1.node, &r2.node) && expr_eq_structural(&r1.node, &l2.node);
        if same_dir && cmp_contradicts(c1, c2) {
            return true;
        }
        if rev_dir && cmp_contradicts(c1, c2.flip()) {
            return true;
        }
    }
    false
}

const fn cmp_contradicts(a: CmpOp, b: CmpOp) -> bool {
    matches!(
        (a, b),
        (CmpOp::Eq, CmpOp::Ne | CmpOp::Lt | CmpOp::Gt)
            | (CmpOp::Ne, CmpOp::Eq)
            | (CmpOp::Lt, CmpOp::Eq | CmpOp::Ge | CmpOp::Gt)
            | (CmpOp::Le, CmpOp::Gt)
            | (CmpOp::Gt, CmpOp::Eq | CmpOp::Le | CmpOp::Lt)
            | (CmpOp::Ge, CmpOp::Lt)
    )
}

fn is_direct_tautology_disjunction(a: &Expr, b: &Expr) -> bool {
    if let Expr::Not(inner) = a
        && expr_eq_structural(&inner.node, b)
    {
        return true;
    }
    if let Expr::Not(inner) = b
        && expr_eq_structural(a, &inner.node)
    {
        return true;
    }
    if let (
        Expr::Binary {
            op: op1,
            lhs: l1,
            rhs: r1,
        },
        Expr::Binary {
            op: op2,
            lhs: l2,
            rhs: r2,
        },
    ) = (a, b)
        && let (Some(c1), Some(c2)) = (CmpOp::from_binop(*op1), CmpOp::from_binop(*op2))
    {
        let same_dir =
            expr_eq_structural(&l1.node, &l2.node) && expr_eq_structural(&r1.node, &r2.node);
        let rev_dir =
            expr_eq_structural(&l1.node, &r2.node) && expr_eq_structural(&r1.node, &l2.node);
        if same_dir && cmp_exhaustive(c1, c2) {
            return true;
        }
        if rev_dir && cmp_exhaustive(c1, c2.flip()) {
            return true;
        }
    }
    false
}

const fn cmp_exhaustive(a: CmpOp, b: CmpOp) -> bool {
    matches!(
        (a, b),
        (CmpOp::Eq, CmpOp::Ne)
            | (CmpOp::Ne, CmpOp::Eq | CmpOp::Le | CmpOp::Ge)
            | (CmpOp::Lt, CmpOp::Ge)
            | (CmpOp::Le, CmpOp::Gt | CmpOp::Ge | CmpOp::Ne)
            | (CmpOp::Gt, CmpOp::Le)
            | (CmpOp::Ge, CmpOp::Lt | CmpOp::Le | CmpOp::Ne)
    )
}

fn flatten_and<'a>(expr: &'a Spanned<Expr>, out: &mut Vec<&'a Spanned<Expr>>) {
    if let Expr::Binary {
        op: BinOp::And,
        lhs,
        rhs,
    } = &expr.node
    {
        flatten_and(lhs, out);
        flatten_and(rhs, out);
    } else {
        out.push(expr);
    }
}

pub(super) fn check_guard_conjunction(
    clauses: &[Spanned<Expr>],
    env: &Env,
    kind: &str,
    reject_all_tautology: bool,
) -> Result<(), SpecError> {
    let mut atoms: Vec<&Spanned<Expr>> = Vec::new();
    for clause in clauses {
        if eval_trivial_truth(&clause.node, env) == TrivialTruth::AlwaysFalse {
            return Err(SpecError::DeadGuard {
                span: clause.span,
                message: format!("'{kind}' clause is trivially false"),
            });
        }
        flatten_and(clause, &mut atoms);
    }

    for atom in &atoms {
        if eval_trivial_truth(&atom.node, env) == TrivialTruth::AlwaysFalse {
            return Err(SpecError::DeadGuard {
                span: atom.span,
                message: format!("'{kind}' guard contains a trivially false condition"),
            });
        }
    }

    for i in 0..atoms.len() {
        for j in (i + 1)..atoms.len() {
            if is_direct_contradiction(&atoms[i].node, &atoms[j].node) {
                return Err(SpecError::DeadGuard {
                    span: atoms[j].span,
                    message: format!("'{kind}' guards contradict each other"),
                });
            }
        }
    }

    let mut intervals: BTreeMap<String, (u64, u64)> = BTreeMap::new();
    let mut neq_consts: Vec<(String, u64, Span)> = Vec::new();
    let mut neq_vars: Vec<(String, String, Span)> = Vec::new();

    for atom in &atoms {
        if let Expr::Binary { op, lhs, rhs } = &atom.node
            && let Some(cmp) = CmpOp::from_binop(*op)
        {
            match (&lhs.node, &rhs.node) {
                (Expr::Var(v), _) if eval_const_u64(&rhs.node, env).is_some() => {
                    let c = eval_const_u64(&rhs.node, env).unwrap();
                    apply_interval_bound(&mut intervals, &mut neq_consts, v, cmp, c, atom.span)?;
                }
                (_, Expr::Var(v)) if eval_const_u64(&lhs.node, env).is_some() => {
                    let c = eval_const_u64(&lhs.node, env).unwrap();
                    apply_interval_bound(
                        &mut intervals,
                        &mut neq_consts,
                        v,
                        cmp.flip(),
                        c,
                        atom.span,
                    )?;
                }
                (Expr::Var(a), Expr::Var(b)) if cmp == CmpOp::Ne => {
                    neq_vars.push((a.clone(), b.clone(), atom.span));
                }
                _ => {}
            }
        }
    }

    for (v, c, span) in neq_consts {
        if let Some(&(lo, hi)) = intervals.get(&v)
            && lo == hi
            && lo == c
        {
            return Err(SpecError::DeadGuard {
                span,
                message: format!(
                    "'{kind}' guards pin '{v}' to {c} while also requiring '{v} != {c}'"
                ),
            });
        }
    }

    for (a, b, span) in neq_vars {
        if let (Some(&(la, ha)), Some(&(lb, hb))) = (intervals.get(&a), intervals.get(&b))
            && la == ha
            && lb == hb
            && la == lb
        {
            return Err(SpecError::DeadGuard {
                span,
                message: format!(
                    "'{kind}' guards pin both '{a}' and '{b}' to {la} while requiring '{a} != {b}'"
                ),
            });
        }
    }

    if reject_all_tautology
        && !clauses.is_empty()
        && clauses
            .iter()
            .all(|c| eval_trivial_truth(&c.node, env) == TrivialTruth::AlwaysTrue)
    {
        return Err(SpecError::VacuousSpec {
            span: clauses[0].span,
            message: format!("all '{kind}' clauses are trivially true (vacuous specification)"),
        });
    }

    Ok(())
}

fn apply_interval_bound(
    intervals: &mut BTreeMap<String, (u64, u64)>,
    neq_consts: &mut Vec<(String, u64, Span)>,
    var: &str,
    cmp: CmpOp,
    c: u64,
    span: Span,
) -> Result<(), SpecError> {
    let entry = intervals.entry(var.to_string()).or_insert((0, u64::MAX));
    match cmp {
        CmpOp::Eq => {
            entry.0 = entry.0.max(c);
            entry.1 = entry.1.min(c);
        }
        CmpOp::Ne => {
            neq_consts.push((var.to_string(), c, span));
            return Ok(());
        }
        CmpOp::Lt => {
            let Some(upper) = c.checked_sub(1) else {
                return Err(SpecError::DeadGuard {
                    span,
                    message: format!("unsatisfiable U64 bound '{var} < 0'"),
                });
            };
            entry.1 = entry.1.min(upper);
        }
        CmpOp::Le => {
            entry.1 = entry.1.min(c);
        }
        CmpOp::Gt => {
            let Some(lower) = c.checked_add(1) else {
                return Err(SpecError::DeadGuard {
                    span,
                    message: format!("unsatisfiable U64 bound '{var} > {}'", u64::MAX),
                });
            };
            entry.0 = entry.0.max(lower);
        }
        CmpOp::Ge => {
            entry.0 = entry.0.max(c);
        }
    }
    if entry.0 > entry.1 {
        return Err(SpecError::DeadGuard {
            span,
            message: format!(
                "contradictory bounds on '{var}': lower bound {} exceeds upper bound {}",
                entry.0, entry.1
            ),
        });
    }
    Ok(())
}
