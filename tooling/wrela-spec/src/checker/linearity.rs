use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::ast::{
    BinOp, DefDecl, Expr, HandlerStmt, LValue, LValueSegment, RelateSpec, ReplyKind, Spanned,
    SpecError, TypeExpr,
};
use crate::audit::canonical_type_string;
use crate::token::Span;

use super::extended::{ExtContext, collect_expr_var_refs, visit_child_exprs};

// ---------------------------------------------------------------------------
// Core #3 Linearity Checker (Hardened: Memoized DAG + ALL 5 §3.2 Bypasses Closed)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct LinearUsage {
    pub(super) whole_moves: usize,
    pub(super) field_transfers: usize,
    pub(super) span: Span,
}

impl LinearUsage {
    pub(super) const fn new(span: Span) -> Self {
        Self {
            whole_moves: 0,
            field_transfers: 0,
            span,
        }
    }

    pub(super) const fn total_uses(&self) -> usize {
        self.whole_moves + self.field_transfers
    }

    pub(super) const fn is_consumed(&self) -> bool {
        self.total_uses() >= 1
    }
}

#[derive(Debug, Clone, Default)]
pub(super) struct LinearEnv {
    pub(super) vars: BTreeMap<String, LinearUsage>,
    /// Linear `state` fields declared on the enclosing machine/stream/protocol:
    /// maps state field name -> (is_currently_consumed, decl_span).
    /// Prevents double-reading an already-moved linear state field, silently overwriting an
    /// unconsumed linear state field (`next vault = t`), or leaving a moved state empty on `reply ok`.
    pub(super) linear_states: BTreeMap<String, (bool, Span)>,
    /// Tracks non-linear locals/states derived from fields of linear variables
    /// (e.g. `let x = h.id` or `next saved = h.id`) back to the owning linear variable(s).
    pub(super) field_provenance: BTreeMap<String, BTreeSet<String>>,
    /// State fields whose values were copied from a linear variable's fields in another handler
    /// (`next saved = h.id`), preventing cross-handler linear struct reconstruction smuggling.
    pub(super) tainted_state_provenance: BTreeSet<String>,
}

/// Precomputes in O(V + E) memoized time whether each struct transitively contains a linear type,
/// completely eliminating the O(2^N) struct DAG DoS vulnerability!
pub(super) fn compute_struct_contains_linear_memo(
    structs: &BTreeMap<String, &crate::ast::StructDecl>,
    linear_structs: &BTreeSet<String>,
) -> BTreeMap<String, bool> {
    let mut memo: BTreeMap<String, bool> = BTreeMap::new();
    let mut visiting: BTreeSet<String> = BTreeSet::new();

    fn type_has_lin(
        ty: &TypeExpr,
        structs: &BTreeMap<String, &crate::ast::StructDecl>,
        linear_structs: &BTreeSet<String>,
        memo: &mut BTreeMap<String, bool>,
        visiting: &mut BTreeSet<String>,
    ) -> bool {
        if ty.contains_linear() {
            return true;
        }
        match ty {
            TypeExpr::Graded { linear, inner, .. } => {
                *linear || type_has_lin(&inner.node, structs, linear_structs, memo, visiting)
            }
            TypeExpr::Array { elem, .. } | TypeExpr::Set { elem, .. } | TypeExpr::Chan { elem } => {
                type_has_lin(&elem.node, structs, linear_structs, memo, visiting)
            }
            TypeExpr::Map { key, val, .. } => {
                type_has_lin(&key.node, structs, linear_structs, memo, visiting)
                    || type_has_lin(&val.node, structs, linear_structs, memo, visiting)
            }
            TypeExpr::Option { inner } | TypeExpr::Dist { inner } => {
                type_has_lin(&inner.node, structs, linear_structs, memo, visiting)
            }
            TypeExpr::Result { ok, err } => {
                type_has_lin(&ok.node, structs, linear_structs, memo, visiting)
                    || err.as_ref().is_some_and(|e| {
                        type_has_lin(&e.node, structs, linear_structs, memo, visiting)
                    })
            }
            TypeExpr::Named(name) => {
                if let Some(&cached) = memo.get(name) {
                    return cached;
                }
                if linear_structs.contains(name) {
                    memo.insert(name.clone(), true);
                    return true;
                }
                if !visiting.insert(name.clone()) {
                    return false;
                }
                let res = structs.get(name).is_some_and(|st| {
                    st.is_linear
                        || st.fields.iter().any(|f| {
                            type_has_lin(&f.ty.node, structs, linear_structs, memo, visiting)
                        })
                });
                visiting.remove(name);
                memo.insert(name.clone(), res);
                res
            }
            _ => false,
        }
    }

    for name in structs.keys() {
        if !memo.contains_key(name) {
            let _ = type_has_lin(
                &TypeExpr::Named(name.clone()),
                structs,
                linear_structs,
                &mut memo,
                &mut visiting,
            );
        }
    }
    memo
}

pub(super) fn is_linear_type(ty: &TypeExpr, ctx: &ExtContext<'_>) -> bool {
    if ty.is_linear() {
        return true;
    }
    match ty.strip_grade() {
        TypeExpr::Named(name) => ctx.linear_structs.contains(name),
        _ => false,
    }
}

/// O(1) per named struct via precomputed memo table (zero exponential DAG DoS).
pub(super) fn contains_linear_type(ty: &TypeExpr, ctx: &ExtContext<'_>) -> bool {
    if ty.contains_linear() {
        return true;
    }
    match ty {
        TypeExpr::Graded { linear, inner, .. } => *linear || contains_linear_type(&inner.node, ctx),
        TypeExpr::Array { elem, .. } | TypeExpr::Set { elem, .. } | TypeExpr::Chan { elem } => {
            contains_linear_type(&elem.node, ctx)
        }
        TypeExpr::Map { key, val, .. } => {
            contains_linear_type(&key.node, ctx) || contains_linear_type(&val.node, ctx)
        }
        TypeExpr::Option { inner } | TypeExpr::Dist { inner } => {
            contains_linear_type(&inner.node, ctx)
        }
        TypeExpr::Result { ok, err } => {
            contains_linear_type(&ok.node, ctx)
                || err
                    .as_ref()
                    .is_some_and(|e| contains_linear_type(&e.node, ctx))
        }
        TypeExpr::Named(name) => {
            ctx.linear_structs.contains(name)
                || ctx
                    .struct_contains_linear
                    .get(name)
                    .copied()
                    .unwrap_or(false)
        }
        _ => false,
    }
}

/// Returns `true` if evaluating `expr` produces a value carrying linear ownership!
/// Propagates strictly through `Var`, `StructLit`, `Call`, `Binary`, `ArrayLit`, `EnumVariant`,
/// `FieldAccess`, `PostfixField`, `Index`, `PostfixIndex`, unary ops, `Ite`, and `Let` —
/// closing `let _drop = t + 0` and `let arr = [t]; emit spend(arr[0]); emit spend(arr[0])`!
pub(super) fn expr_produces_linear(
    expr: &Expr,
    linear_vars: &BTreeSet<String>,
    ctx: &ExtContext<'_>,
) -> bool {
    match expr {
        Expr::Var(v) => linear_vars.contains(v),
        Expr::StructLit { name, fields } => {
            ctx.linear_structs.contains(&name.node)
                || fields
                    .iter()
                    .any(|(_, v)| expr_produces_linear(&v.node, linear_vars, ctx))
        }
        Expr::ArrayLit(elems) => elems
            .iter()
            .any(|e| expr_produces_linear(&e.node, linear_vars, ctx)),
        Expr::EnumVariant { args, .. } => args
            .iter()
            .any(|a| expr_produces_linear(&a.node, linear_vars, ctx)),
        Expr::Binary { lhs, rhs, .. } | Expr::Min { lhs, rhs } | Expr::Max { lhs, rhs } => {
            expr_produces_linear(&lhs.node, linear_vars, ctx)
                || expr_produces_linear(&rhs.node, linear_vars, ctx)
        }
        Expr::Bit { target, index }
        | Expr::SetBit { target, index }
        | Expr::ClearBit { target, index } => {
            expr_produces_linear(&target.node, linear_vars, ctx)
                || expr_produces_linear(&index.node, linear_vars, ctx)
        }
        Expr::Neg(e) | Expr::BitNot(e) | Expr::Not(e) | Expr::Popcount(e) | Expr::Log2(e) => {
            expr_produces_linear(&e.node, linear_vars, ctx)
        }
        Expr::Index { array, .. } => linear_vars.contains(&array.node),
        Expr::PostfixIndex { base, .. } => expr_produces_linear(&base.node, linear_vars, ctx),
        Expr::FieldAccess { alias, field } => {
            if linear_vars.contains(&alias.node) {
                // Only linear if the projected field itself has a linear type.
                ctx.struct_field_types.iter().any(|((_, fn_name), fty)| {
                    fn_name == &field.node && contains_linear_type(fty, ctx)
                })
            } else {
                false
            }
        }
        Expr::PostfixField { base, field } => {
            expr_produces_linear(&base.node, linear_vars, ctx)
                && ctx.struct_field_types.iter().any(|((_, fn_name), fty)| {
                    fn_name == &field.node && contains_linear_type(fty, ctx)
                })
        }
        Expr::Call { name, .. } => ctx
            .def_ret_types
            .get(&name.node)
            .is_some_and(|ty| is_linear_type(ty, ctx) || contains_linear_type(ty, ctx)),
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

pub(super) fn verify_all_linear_consumed(
    vars: &BTreeMap<String, LinearUsage>,
    linear_states: &BTreeMap<String, (bool, Span)>,
) -> Result<(), SpecError> {
    for (name, u) in vars {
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
    for (sname, &(is_consumed, span)) in linear_states {
        if is_consumed {
            return Err(SpecError::LinearLeak {
                span,
                name: sname.clone(),
                message: format!(
                    "linear state field '{sname}' was moved out and not replenished before accepting reply"
                ),
            });
        }
    }
    Ok(())
}

fn close_block_linear_locals(
    env: &mut LinearEnv,
    outer_keys: &BTreeSet<String>,
) -> Result<(), SpecError> {
    let local_names: Vec<String> = env
        .vars
        .keys()
        .filter(|k| !outer_keys.contains(*k))
        .cloned()
        .collect();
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
/// structured join, tracking local linear vars, linear `state` fields, and `next` field provenance.
pub(super) fn check_linearity_stmts(
    stmts: &[HandlerStmt],
    env: &mut LinearEnv,
    ctx: &ExtContext<'_>,
) -> Result<bool, SpecError> {
    for stmt in stmts {
        match stmt {
            HandlerStmt::Require(e) | HandlerStmt::Ensure(e) => {
                check_no_use_after_move(e, env)?;
                check_no_unconsumed_linear_lit(e, ctx)?;
            }
            HandlerStmt::Let { name, value, span } => {
                check_let_linearity(&name.node, value, *span, env, ctx)?;
            }
            HandlerStmt::Pick { lo, hi, pred, .. } => {
                check_no_use_after_move(lo, env)?;
                check_no_use_after_move(hi, env)?;
                check_no_use_after_move(pred, env)?;
            }
            HandlerStmt::Declassify {
                expr, when_cond, ..
            } => {
                check_no_use_after_move(expr, env)?;
                if let Some(w) = when_cond {
                    check_no_use_after_move(w, env)?;
                }
            }
            HandlerStmt::PersistBarrier { .. } | HandlerStmt::Label(_) => {}
            HandlerStmt::Next {
                target,
                value,
                span,
            } => {
                check_next_linearity(target, value, *span, env, ctx)?;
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
                check_no_use_after_move(cond, env)?;
                check_no_unconsumed_linear_lit(cond, ctx)?;

                let outer_keys: BTreeSet<String> = env.vars.keys().cloned().collect();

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
                        for k in &outer_keys {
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
                        for (sk, &(tc, _)) in &then_env.linear_states {
                            let ec = else_env.linear_states.get(sk).is_some_and(|&(c, _)| c);
                            if tc != ec {
                                return Err(SpecError::LinearLeak {
                                    span: *span,
                                    name: sk.clone(),
                                    message: format!(
                                        "linear state field '{sk}' has mismatched consumption across 'if'/'else' branches"
                                    ),
                                });
                            }
                        }
                        // Join field provenance conservatively (union of both branches).
                        for (k, v) in else_env.field_provenance {
                            then_env.field_provenance.entry(k).or_default().extend(v);
                        }
                        *env = then_env;
                    }
                }
            }
            HandlerStmt::Reply { kind, .. } => match kind {
                ReplyKind::Reject => return Ok(true),
                ReplyKind::Ok(expr) => {
                    scan_expr_linearity(expr, env, ctx)?;
                    verify_all_linear_consumed(&env.vars, &env.linear_states)?;
                    return Ok(true);
                }
            },
        }
    }
    Ok(false)
}

pub(super) fn check_next_linearity(
    target: &LValue,
    value: &Spanned<Expr>,
    span: Span,
    env: &mut LinearEnv,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    let target_name = &target.base_ident().node;

    // 1. Scan lvalue index expressions first.
    scan_lvalue_linearity(target, env, ctx)?;

    // 2. Track field provenance through `next saved = h.id` (§3.2 Bypass #3)!
    let mut pre_lin_names: BTreeSet<String> = env.vars.keys().cloned().collect();
    for s in env.linear_states.keys() {
        pre_lin_names.insert(s.clone());
    }
    let rhs_is_linear = expr_produces_linear(&value.node, &pre_lin_names, ctx);
    let mut prov = BTreeSet::new();
    if !rhs_is_linear {
        collect_linear_field_refs(&value.node, env, ctx, &mut prov, false);
    }

    // 3. Scan RHS value for linear moves/reconstructions.
    scan_expr_linearity(value, env, ctx)?;

    // 4. Enforce linear `state` field overwrite/replenish rules (§3.2 Bypass #2)!
    if let Some(&(was_consumed, _)) = env.linear_states.get(target_name) {
        if !was_consumed {
            return Err(SpecError::LinearLeak {
                span,
                name: target_name.clone(),
                message: format!(
                    "overwriting unconsumed linear state field '{target_name}' leaks its previous linear ownership"
                ),
            });
        }
        // Replenished with a fresh linear value!
        env.linear_states.insert(target_name.clone(), (false, span));
    }

    // 5. Record field provenance on the assigned target state (closing `next saved = h.id; emit c0(h); emit c1(Handle { id: saved })`)!
    if prov.is_empty() {
        env.field_provenance.remove(target_name);
    } else {
        env.field_provenance.insert(target_name.clone(), prov);
    }
    Ok(())
}

pub(super) fn check_let_linearity(
    name: &str,
    value: &Spanned<Expr>,
    span: Span,
    env: &mut LinearEnv,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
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

    let mut pre_linear_names: BTreeSet<String> = env.vars.keys().cloned().collect();
    for s in env.linear_states.keys() {
        pre_linear_names.insert(s.clone());
    }
    let rhs_is_linear = expr_produces_linear(&value.node, &pre_linear_names, ctx);

    let mut prov = BTreeSet::new();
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

/// Validates linearity inside `def` declarations (§3.2 Bypass #4):
/// - Value-returning `def`s (non-`Bool`) MUST consume every linear parameter exactly once
///   (rejecting `def drop_h(h: linear Handle) -> U64 = 0` and double-moves!).
/// - Predicate `def`s (`-> Bool`) reject explicitly-`linear`-annotated dropped params and double-moves,
///   while permitting read-only property predicates over `linear struct`s (e.g. `is_unit_state(reg: QReg2) -> Bool`).
pub(super) fn check_def_linearity(d: &DefDecl, ctx: &ExtContext<'_>) -> Result<(), SpecError> {
    let mut env = LinearEnv::default();
    let ret_is_bool = matches!(d.ret_ty.node.strip_grade(), TypeExpr::Bool);
    let ret_is_linear =
        is_linear_type(&d.ret_ty.node, ctx) || contains_linear_type(&d.ret_ty.node, ctx);
    let mut body_refs = HashSet::new();
    collect_expr_var_refs(&d.body.node, &mut body_refs);

    for p in &d.params {
        let explicitly_linear = p.ty.node.is_linear();
        let is_lin = is_linear_type(&p.ty.node, ctx) || contains_linear_type(&p.ty.node, ctx);
        if !is_lin {
            continue;
        }
        if ret_is_bool && !explicitly_linear {
            // Read-only specification predicate over a `linear struct` (e.g. `is_unit_state(reg: QReg2) -> Bool`):
            // must at least inspect the parameter and never double-move it.
            if !body_refs.contains(&p.name.node) {
                return Err(SpecError::LinearLeak {
                    span: p.span,
                    name: p.name.node.clone(),
                    message: format!(
                        "def '{}' ignores linear parameter '{}'",
                        d.name.node, p.name.node
                    ),
                });
            }
            continue;
        }
        // H-3 Bypass A: Any non-Bool `def` accepting a linear parameter (directly or nested in a
        // linear struct/array) MUST NOT declare a non-linear return type (cannot strip `linear` grade!).
        if !ret_is_bool && !ret_is_linear {
            return Err(SpecError::LinearLeak {
                span: d.ret_ty.span,
                name: p.name.node.clone(),
                message: format!(
                    "def '{}' takes linear parameter '{}' but declares non-linear return type (cannot strip linear grade)",
                    d.name.node, p.name.node
                ),
            });
        }
        env.vars
            .insert(p.name.node.clone(), LinearUsage::new(p.span));
    }

    if env.vars.is_empty() {
        return Ok(());
    }
    scan_expr_linearity(&d.body, &mut env, ctx)?;
    verify_all_linear_consumed(&env.vars, &env.linear_states)
}

/// Validates linearity inside `relate` specifications (§3.2 Bypass #4).
pub(super) fn check_relate_linearity(
    spec: &RelateSpec,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    let lhs_lin =
        is_linear_type(&spec.lhs.ty.node, ctx) || contains_linear_type(&spec.lhs.ty.node, ctx);
    let rhs_lin =
        is_linear_type(&spec.rhs.ty.node, ctx) || contains_linear_type(&spec.rhs.ty.node, ctx);
    if !lhs_lin && !rhs_lin {
        return Ok(());
    }
    if lhs_lin != rhs_lin {
        let (leak_name, leak_span) = if lhs_lin {
            (&spec.lhs.name.node, spec.lhs.span)
        } else {
            (&spec.rhs.name.node, spec.rhs.span)
        };
        return Err(SpecError::LinearLeak {
            span: leak_span,
            name: leak_name.clone(),
            message: format!(
                "relate '{}' has asymmetric linear ownership between '{}' and '{}'",
                spec.name.node, spec.lhs.name.node, spec.rhs.name.node
            ),
        });
    }
    let mut lin_in = HashMap::new();
    let mut lin_out = HashMap::new();
    lin_in.insert(
        spec.lhs.name.node.clone(),
        (
            spec.lhs.span,
            canonical_stripped_type_key(&spec.lhs.ty.node),
        ),
    );
    lin_out.insert(
        spec.rhs.name.node.clone(),
        canonical_stripped_type_key(&spec.rhs.ty.node),
    );
    check_pure_linearity(&spec.requires, &spec.ensures, &lin_in, &lin_out)
}

/// Scans all handlers of a machine to collect state fields assigned from fields of linear variables
/// (`next saved = h.id`), catching cross-handler field-smuggling into linear struct constructors.
pub(super) fn collect_machine_linear_state_provenance(
    handlers: &[crate::ast::OnHandler],
    ctx: &ExtContext<'_>,
) -> BTreeSet<String> {
    let mut tainted_states = BTreeSet::new();
    for h in handlers {
        let mut lin_params: BTreeSet<String> = h
            .params
            .iter()
            .filter(|p| is_linear_type(&p.ty.node, ctx) || contains_linear_type(&p.ty.node, ctx))
            .map(|p| p.name.node.clone())
            .collect();
        collect_stmts_linear_state_taint(&h.body, &mut lin_params, &mut tainted_states, ctx);
    }
    tainted_states
}

fn collect_stmts_linear_state_taint(
    stmts: &[HandlerStmt],
    lin_vars: &mut BTreeSet<String>,
    tainted_states: &mut BTreeSet<String>,
    ctx: &ExtContext<'_>,
) {
    for stmt in stmts {
        match stmt {
            HandlerStmt::Let { name, value, .. } => {
                if expr_produces_linear(&value.node, lin_vars, ctx)
                    || expr_reads_field_of_any(&value.node, lin_vars)
                {
                    lin_vars.insert(name.node.clone());
                }
            }
            HandlerStmt::Next { target, value, .. } => {
                if expr_reads_field_of_any(&value.node, lin_vars) {
                    tainted_states.insert(target.base_ident().node.clone());
                }
            }
            HandlerStmt::If {
                then_body,
                else_body,
                ..
            } => {
                let mut t = lin_vars.clone();
                collect_stmts_linear_state_taint(then_body, &mut t, tainted_states, ctx);
                if let Some(eb) = else_body {
                    let mut e = lin_vars.clone();
                    collect_stmts_linear_state_taint(eb, &mut e, tainted_states, ctx);
                }
            }
            _ => {}
        }
    }
}

fn expr_reads_field_of_any(expr: &Expr, lin_vars: &BTreeSet<String>) -> bool {
    match expr {
        Expr::FieldAccess { alias, .. }
        | Expr::FieldIndex { alias, .. }
        | Expr::OldField { alias, .. }
        | Expr::OldFieldIndex { alias, .. } => lin_vars.contains(&alias.node),
        _ => {
            let mut found = false;
            let _ = visit_child_exprs(expr, &mut |child| {
                if expr_reads_field_of_any(&child.node, lin_vars) {
                    found = true;
                }
                Ok(())
            });
            found
        }
    }
}

fn consume_linear_whole(var: &str, span: Span, env: &mut LinearEnv) -> Result<(), SpecError> {
    if let Some(u) = env.vars.get_mut(var) {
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
        return Ok(());
    }
    if let Some((consumed, _)) = env.linear_states.get_mut(var) {
        if *consumed {
            return Err(SpecError::LinearDoubleUse {
                span,
                name: var.to_string(),
                message: format!(
                    "linear state field '{var}' was already moved and cannot be consumed a second time"
                ),
            });
        }
        *consumed = true;
    }
    Ok(())
}

fn consume_linear_field_transfer(
    var: &str,
    span: Span,
    env: &mut LinearEnv,
) -> Result<(), SpecError> {
    if let Some(u) = env.vars.get_mut(var) {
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
        return Ok(());
    }
    if let Some((consumed, _)) = env.linear_states.get_mut(var) {
        if *consumed {
            return Err(SpecError::LinearDoubleUse {
                span,
                name: var.to_string(),
                message: format!(
                    "linear state field '{var}' was already moved and cannot be copied"
                ),
            });
        }
        *consumed = true;
    }
    Ok(())
}

fn check_no_unconsumed_linear_lit(
    expr: &Spanned<Expr>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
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

fn check_var_not_moved(name: &str, span: Span, env: &LinearEnv) -> Result<(), SpecError> {
    if let Some(u) = env.vars.get(name)
        && u.whole_moves >= 1
    {
        return Err(SpecError::LinearDoubleUse {
            span,
            name: name.to_string(),
            message: format!("linear variable '{name}' used after being moved"),
        });
    }
    if let Some(&(consumed, _)) = env.linear_states.get(name)
        && consumed
    {
        return Err(SpecError::LinearDoubleUse {
            span,
            name: name.to_string(),
            message: format!("linear state field '{name}' used after being moved"),
        });
    }
    Ok(())
}

pub(super) fn check_no_use_after_move(
    expr: &Spanned<Expr>,
    env: &LinearEnv,
) -> Result<(), SpecError> {
    match &expr.node {
        Expr::Var(v) => check_var_not_moved(v, expr.span, env),
        Expr::FieldAccess { alias, .. }
        | Expr::OldField { alias, .. }
        | Expr::SumField { alias, .. } => check_var_not_moved(&alias.node, expr.span, env),
        Expr::Len(a) | Expr::OldVar(a) | Expr::Sum(a) => {
            check_var_not_moved(&a.node, expr.span, env)
        }
        Expr::Index { array, index } | Expr::OldIndex { array, index } => {
            check_var_not_moved(&array.node, array.span, env)?;
            check_no_use_after_move(index, env)
        }
        Expr::FieldIndex { alias, index, .. } | Expr::OldFieldIndex { alias, index, .. } => {
            check_var_not_moved(&alias.node, alias.span, env)?;
            check_no_use_after_move(index, env)
        }
        Expr::DoIntervene { run, var, value } => {
            if let Some(r) = run {
                check_var_not_moved(&r.node, r.span, env)?;
            }
            check_var_not_moved(&var.node, var.span, env)?;
            check_no_use_after_move(value, env)
        }
        Expr::Let { var, value, body } => {
            check_no_use_after_move(value, env)?;
            if env.vars.contains_key(&var.node) {
                let mut inner = env.clone();
                inner.vars.remove(&var.node);
                check_no_use_after_move(body, &inner)
            } else {
                check_no_use_after_move(body, env)
            }
        }
        Expr::Forall { var, lo, hi, body }
        | Expr::Exists { var, lo, hi, body }
        | Expr::SumRange { var, lo, hi, body }
        | Expr::Count { var, lo, hi, body } => {
            check_no_use_after_move(lo, env)?;
            check_no_use_after_move(hi, env)?;
            if env.vars.contains_key(&var.node) {
                let mut inner = env.clone();
                inner.vars.remove(&var.node);
                check_no_use_after_move(body, &inner)
            } else {
                check_no_use_after_move(body, env)
            }
        }
        Expr::ForallTyped { binders, body } | Expr::ExistsTyped { binders, body } => {
            let mut inner = env.clone();
            for (v, _) in binders {
                inner.vars.remove(&v.node);
            }
            check_no_use_after_move(body, &inner)
        }
        _ => visit_child_exprs(&expr.node, &mut |child| check_no_use_after_move(child, env)),
    }
}

/// Collects linear variables/states whose fields or elements are extracted in `expr`
/// (directly via `h.field`, `h.field[i]`, `arr[0]`, `arr.field`, or via `field_provenance`).
fn collect_linear_field_refs(
    expr: &Expr,
    env: &LinearEnv,
    ctx: &ExtContext<'_>,
    out: &mut BTreeSet<String>,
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
            if env.vars.contains_key(&alias.node) || env.linear_states.contains_key(&alias.node) {
                out.insert(alias.node.clone());
            } else if let Some(prov) = env.field_provenance.get(&alias.node) {
                for src in prov {
                    out.insert(src.clone());
                }
            }
        }
        Expr::Index { array, index } => {
            // `scan_expr_linearity` consumes linear base arrays via `consume_linear_whole`, so only
            // propagate indirect `field_provenance` here (avoiding double-charging on single `emit`).
            if !env.vars.contains_key(&array.node)
                && !env.linear_states.contains_key(&array.node)
                && let Some(prov) = env.field_provenance.get(&array.node)
            {
                for src in prov {
                    out.insert(src.clone());
                }
            }
            collect_linear_field_refs(&index.node, env, ctx, out, skip_linear_struct_lits);
        }
        Expr::OldIndex { array, index } => {
            if env.vars.contains_key(&array.node) || env.linear_states.contains_key(&array.node) {
                out.insert(array.node.clone());
            } else if let Some(prov) = env.field_provenance.get(&array.node) {
                for src in prov {
                    out.insert(src.clone());
                }
            }
            collect_linear_field_refs(&index.node, env, ctx, out, skip_linear_struct_lits);
        }
        Expr::FieldIndex { alias, index, .. } => {
            if !env.vars.contains_key(&alias.node)
                && !env.linear_states.contains_key(&alias.node)
                && let Some(prov) = env.field_provenance.get(&alias.node)
            {
                for src in prov {
                    out.insert(src.clone());
                }
            }
            collect_linear_field_refs(&index.node, env, ctx, out, skip_linear_struct_lits);
        }
        Expr::OldFieldIndex { alias, index, .. } => {
            if env.vars.contains_key(&alias.node) || env.linear_states.contains_key(&alias.node) {
                out.insert(alias.node.clone());
            } else if let Some(prov) = env.field_provenance.get(&alias.node) {
                for src in prov {
                    out.insert(src.clone());
                }
            }
            collect_linear_field_refs(&index.node, env, ctx, out, skip_linear_struct_lits);
        }
        Expr::PostfixIndex { base, index } => {
            if !matches!(&base.node, Expr::Var(v) if env.vars.contains_key(v) || env.linear_states.contains_key(v))
            {
                collect_linear_field_refs(&base.node, env, ctx, out, skip_linear_struct_lits);
            }
            collect_linear_field_refs(&index.node, env, ctx, out, skip_linear_struct_lits);
        }
        Expr::PostfixField { base, .. } => {
            if let Some(root) = expr_root_ident(&base.node)
                && (env.vars.contains_key(root) || env.linear_states.contains_key(root))
            {
                out.insert(root.to_string());
            }
            collect_linear_field_refs(&base.node, env, ctx, out, skip_linear_struct_lits);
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

pub(super) fn scan_lvalue_linearity(
    lv: &LValue,
    env: &mut LinearEnv,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    if !env.linear_states.contains_key(&lv.base_ident().node) {
        check_var_not_moved(&lv.base_ident().node, lv.base_ident().span, env)?;
    }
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

pub(super) fn scan_emit_linearity(
    args: &[Spanned<Expr>],
    env: &mut LinearEnv,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    let mut emit_field_sources: BTreeSet<String> = BTreeSet::new();
    for arg in args {
        collect_linear_field_refs(&arg.node, env, ctx, &mut emit_field_sources, true);
    }

    for arg in args {
        scan_expr_linearity(arg, env, ctx)?;
    }

    let span = args.first().map_or(Span::new(1, 1, 0, 0), |a| a.span);
    for src in emit_field_sources {
        consume_linear_field_transfer(&src, span, env)?;
    }
    Ok(())
}

pub(super) fn scan_expr_linearity(
    expr: &Spanned<Expr>,
    env: &mut LinearEnv,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    match &expr.node {
        Expr::Var(v) => {
            if env.vars.contains_key(v) || env.linear_states.contains_key(v) {
                consume_linear_whole(v, expr.span, env)?;
            }
            Ok(())
        }
        Expr::FieldAccess { alias, .. }
        | Expr::OldField { alias, .. }
        | Expr::SumField { alias, .. } => check_var_not_moved(&alias.node, expr.span, env),
        Expr::Len(a) | Expr::OldVar(a) | Expr::Sum(a) => {
            check_var_not_moved(&a.node, expr.span, env)
        }
        Expr::Index { array, index } => {
            // H-3 Bypass B: Indexing into a linear array/container consumes the linear base
            // (`let arr = [t]; let a = arr[0]; let b = arr[0]` MUST fail with LinearDoubleUse!).
            if env.vars.contains_key(&array.node) || env.linear_states.contains_key(&array.node) {
                consume_linear_whole(&array.node, array.span, env)?;
            } else {
                check_var_not_moved(&array.node, array.span, env)?;
            }
            scan_expr_linearity(index, env, ctx)
        }
        Expr::OldIndex { array, index } => {
            check_var_not_moved(&array.node, array.span, env)?;
            scan_expr_linearity(index, env, ctx)
        }
        Expr::FieldIndex { alias, index, .. } => {
            // H-3 Bypass B: Indexing through a linear container base consumes it.
            if env.vars.contains_key(&alias.node) || env.linear_states.contains_key(&alias.node) {
                consume_linear_whole(&alias.node, alias.span, env)?;
            } else {
                check_var_not_moved(&alias.node, alias.span, env)?;
            }
            scan_expr_linearity(index, env, ctx)
        }
        Expr::OldFieldIndex { alias, index, .. } => {
            check_var_not_moved(&alias.node, alias.span, env)?;
            scan_expr_linearity(index, env, ctx)
        }
        Expr::StructLit { name, fields } => {
            let is_lin_struct = ctx.linear_structs.contains(&name.node);
            let mut field_sources = BTreeSet::new();
            if is_lin_struct {
                for (_, val) in fields {
                    collect_linear_field_refs(&val.node, env, ctx, &mut field_sources, true);
                    // Reject reconstructing a linear struct from cross-handler state provenance!
                    let mut vrefs = HashSet::new();
                    collect_expr_var_refs(&val.node, &mut vrefs);
                    for vr in vrefs {
                        if env.tainted_state_provenance.contains(&vr)
                            && !env.field_provenance.contains_key(&vr)
                        {
                            return Err(SpecError::LinearDoubleUse {
                                span: expr.span,
                                name: vr.clone(),
                                message: format!(
                                    "state field '{vr}' holds copied fields of a linear value and cannot be used to reconstruct linear struct '{}'",
                                    name.node
                                ),
                            });
                        }
                    }
                }
            }
            for (_, val) in fields {
                scan_expr_linearity(val, env, ctx)?;
            }
            if is_lin_struct {
                for src in field_sources {
                    consume_linear_field_transfer(&src, expr.span, env)?;
                }
            }
            Ok(())
        }
        Expr::Call { name, args } => {
            // Calling a read-only Bool predicate def does NOT consume linear arguments (it borrows them)!
            let is_readonly_bool_pred = ctx.defs.get(&name.node).is_some_and(|d| {
                matches!(d.ret_ty.node.strip_grade(), TypeExpr::Bool)
                    && d.params.iter().all(|p| !p.ty.node.is_linear())
            });
            for a in args {
                if is_readonly_bool_pred {
                    check_no_use_after_move(a, env)?;
                } else {
                    scan_expr_linearity(a, env, ctx)?;
                }
            }
            Ok(())
        }
        Expr::EnumVariant { args, .. } => {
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
            check_no_use_after_move(cond, env)?;
            check_no_unconsumed_linear_lit(cond, ctx)?;
            let outer_keys: BTreeSet<String> = env.vars.keys().cloned().collect();
            let mut then_env = env.clone();
            scan_expr_linearity(then_branch, &mut then_env, ctx)?;
            close_block_linear_locals(&mut then_env, &outer_keys)?;
            let mut else_env = env.clone();
            scan_expr_linearity(else_branch, &mut else_env, ctx)?;
            close_block_linear_locals(&mut else_env, &outer_keys)?;

            for k in &outer_keys {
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
            let outer_keys: BTreeSet<String> = env.vars.keys().cloned().collect();
            let mut inner_env = env.clone();
            check_let_linearity(&var.node, value, var.span, &mut inner_env, ctx)?;
            scan_expr_linearity(body, &mut inner_env, ctx)?;
            close_block_linear_locals(&mut inner_env, &outer_keys)?;
            for k in outer_keys {
                if let Some(u) = inner_env.vars.get(&k) {
                    env.vars.insert(k, u.clone());
                }
            }
            env.linear_states = inner_env.linear_states;
            Ok(())
        }
        _ => visit_child_exprs(&expr.node, &mut |child| {
            scan_expr_linearity(child, env, ctx)
        }),
    }
}

fn check_not_discarded_fresh_linear(
    base: &Spanned<Expr>,
    span: Span,
    ctx: &ExtContext<'_>,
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

pub(super) fn canonical_stripped_type_key(ty: &TypeExpr) -> String {
    canonical_type_string(ty.strip_grade())
}

/// Hardened Core #3 linearity for declarative `PureSpec`, `StreamSpec`, and `RelateSpec`:
/// 1. Rejects leaking a `linear` input (insufficient matching linear outputs OR completely unreferenced).
/// 2. Rejects cloning any `linear` input into >= 2 distinct outputs via `==`, `<=`, `>=`,
///    negated `!(out != q)`, `!(out < q)`, `!(out > q)`, field copy, `let` aliases, or
///    transitive output equality (`out1 == q && out2 == out1`) (§3.2 Bypass #5)!
pub(super) fn check_pure_linearity(
    requires: &[Spanned<Expr>],
    ensures: &[Spanned<Expr>],
    linear_inputs: &HashMap<String, (Span, String)>,
    linear_outputs: &HashMap<String, String>,
) -> Result<(), SpecError> {
    if linear_inputs.is_empty() {
        return Ok(());
    }

    let mut in_by_ty: BTreeMap<&str, Vec<(&str, Span)>> = BTreeMap::new();
    for (name, (span, ty_key)) in linear_inputs {
        in_by_ty
            .entry(ty_key.as_str())
            .or_default()
            .push((name.as_str(), *span));
    }
    let mut out_count_by_ty: BTreeMap<&str, usize> = BTreeMap::new();
    for ty_key in linear_outputs.values() {
        *out_count_by_ty.entry(ty_key.as_str()).or_insert(0) += 1;
    }
    for (ty_key, mut ins) in in_by_ty {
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

    let lin_in_set: BTreeSet<String> = linear_inputs.keys().cloned().collect();
    let lin_out_set: BTreeSet<String> = linear_outputs.keys().cloned().collect();
    let mut bound_outputs: BTreeMap<String, Vec<(String, Span)>> = BTreeMap::new();
    let mut out_equiv_edges: Vec<(String, String, Span)> = Vec::new();
    let empty_aliases: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    for ens in ensures {
        collect_linear_output_bindings_rec(
            ens,
            false,
            &lin_in_set,
            &lin_out_set,
            &empty_aliases,
            &mut bound_outputs,
            &mut out_equiv_edges,
        );
    }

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

    for (lin_in, targets) in &bound_outputs {
        let mut distinct: BTreeSet<&str> = BTreeSet::new();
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

pub(super) fn expr_root_ident(expr: &Expr) -> Option<&str> {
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
    lin_in_set: &BTreeSet<String>,
    aliases: &BTreeMap<String, BTreeSet<String>>,
    out: &mut BTreeSet<String>,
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

#[allow(clippy::too_many_arguments)]
fn record_binding_pair(
    lhs: &Spanned<Expr>,
    rhs: &Spanned<Expr>,
    span: Span,
    lin_in_set: &BTreeSet<String>,
    lin_out_set: &BTreeSet<String>,
    aliases: &BTreeMap<String, BTreeSet<String>>,
    out: &mut BTreeMap<String, Vec<(String, Span)>>,
    out_equiv_edges: &mut Vec<(String, String, Span)>,
) {
    let l_root = expr_root_ident(&lhs.node);
    let r_root = expr_root_ident(&rhs.node);
    if let (Some(lo), Some(ro)) = (l_root, r_root)
        && lin_out_set.contains(lo)
        && lin_out_set.contains(ro)
        && lo != ro
    {
        out_equiv_edges.push((lo.to_string(), ro.to_string(), span));
    }
    if let Some(lo) = l_root
        && lin_out_set.contains(lo)
    {
        let mut rhs_lins = BTreeSet::new();
        collect_referenced_linear_inputs(&rhs.node, lin_in_set, aliases, &mut rhs_lins);
        for li in rhs_lins {
            out.entry(li).or_default().push((lo.to_string(), span));
        }
    }
    if let Some(ro) = r_root
        && lin_out_set.contains(ro)
    {
        let mut lhs_lins = BTreeSet::new();
        collect_referenced_linear_inputs(&lhs.node, lin_in_set, aliases, &mut lhs_lins);
        for li in lhs_lins {
            out.entry(li).or_default().push((ro.to_string(), span));
        }
    }
}

fn collect_linear_output_bindings_rec(
    expr: &Spanned<Expr>,
    negated: bool,
    lin_in_set: &BTreeSet<String>,
    lin_out_set: &BTreeSet<String>,
    aliases: &BTreeMap<String, BTreeSet<String>>,
    out: &mut BTreeMap<String, Vec<(String, Span)>>,
    out_equiv_edges: &mut Vec<(String, String, Span)>,
) {
    match &expr.node {
        Expr::Not(inner) => {
            collect_linear_output_bindings_rec(
                inner,
                !negated,
                lin_in_set,
                lin_out_set,
                aliases,
                out,
                out_equiv_edges,
            );
        }
        Expr::Binary { op, lhs, rhs } => {
            let is_constraining_cmp = if !negated {
                matches!(op, BinOp::Eq | BinOp::Le | BinOp::Ge | BinOp::Iff)
            } else {
                // Under negation: `!(out != q)` means `out == q`; `!(out < q)` means `out >= q`;
                // `!(out > q)` means `out <= q`!
                matches!(op, BinOp::Ne | BinOp::Lt | BinOp::Gt)
            };
            if is_constraining_cmp {
                record_binding_pair(
                    lhs,
                    rhs,
                    expr.span,
                    lin_in_set,
                    lin_out_set,
                    aliases,
                    out,
                    out_equiv_edges,
                );
            }
            match op {
                BinOp::And | BinOp::Or | BinOp::Iff => {
                    collect_linear_output_bindings_rec(
                        lhs,
                        negated,
                        lin_in_set,
                        lin_out_set,
                        aliases,
                        out,
                        out_equiv_edges,
                    );
                    collect_linear_output_bindings_rec(
                        rhs,
                        negated,
                        lin_in_set,
                        lin_out_set,
                        aliases,
                        out,
                        out_equiv_edges,
                    );
                }
                BinOp::Implies => {
                    collect_linear_output_bindings_rec(
                        lhs,
                        !negated,
                        lin_in_set,
                        lin_out_set,
                        aliases,
                        out,
                        out_equiv_edges,
                    );
                    collect_linear_output_bindings_rec(
                        rhs,
                        negated,
                        lin_in_set,
                        lin_out_set,
                        aliases,
                        out,
                        out_equiv_edges,
                    );
                }
                _ => {
                    collect_linear_output_bindings_rec(
                        lhs,
                        false,
                        lin_in_set,
                        lin_out_set,
                        aliases,
                        out,
                        out_equiv_edges,
                    );
                    collect_linear_output_bindings_rec(
                        rhs,
                        false,
                        lin_in_set,
                        lin_out_set,
                        aliases,
                        out,
                        out_equiv_edges,
                    );
                }
            }
        }
        Expr::Let { var, value, body } => {
            collect_linear_output_bindings_rec(
                value,
                false,
                lin_in_set,
                lin_out_set,
                aliases,
                out,
                out_equiv_edges,
            );
            let mut inner_aliases = aliases.clone();
            let mut val_lins = BTreeSet::new();
            collect_referenced_linear_inputs(&value.node, lin_in_set, aliases, &mut val_lins);
            if val_lins.is_empty() {
                inner_aliases.remove(&var.node);
            } else {
                inner_aliases.insert(var.node.clone(), val_lins);
            }
            collect_linear_output_bindings_rec(
                body,
                negated,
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
                    false,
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
