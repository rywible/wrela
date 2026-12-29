use std::collections::{BTreeMap, HashMap};

use crate::ast::{
    Expr, HandlerStmt, HyperBody, LValue, LValueSegment, ReplyKind, Spanned, SpecError, TypeExpr,
};

use super::ExtendedSpecMeta;
use super::extended::{ExtContext, eval_const_u64_expr, validate_type_expr_ext, visit_child_exprs};

// ---------------------------------------------------------------------------
// Core #8 Stratification Checker (Hardened: ALL 3 §3.4 Bypasses Closed)
// - Fixed `x % 0 = x` in `eval_const_u64_expr` (no `5 % 0 = 0` drift!)
// - Rejects unstratified bare `Spec` at EVERY level (`>= 0`)
// - Recursively tracks container-wrapped `Spec<L>` (`Array`, `Option`, `Map`, `Set`, `Result`, structs)
// - Deterministic `BTreeMap` typed `(struct_name, field_name)` resolution (zero unordered `HashMap`)
// ---------------------------------------------------------------------------

/// Extracts the static reflection level `L` from a `TypeExpr`, unwrapping grades and containers
/// (e.g. `Spec<L>`, `Array<Spec<L>>`, `Option<Spec<L>>`, etc.).
pub(super) fn extract_direct_spec_level(ty: &TypeExpr) -> Option<u64> {
    match ty.strip_grade() {
        TypeExpr::Spec { level } => *level,
        _ => None,
    }
}

/// Checks if a `TypeExpr` (recursively across all containers and struct fields) contains any
/// `Spec` type violating `L < file_level` or omitting its explicit level (`Spec` without `<L>`).
pub(super) fn validate_spec_type_stratification(
    ty: &Spanned<TypeExpr>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    match &ty.node {
        TypeExpr::Graded { inner, .. } => validate_spec_type_stratification(inner, ctx),
        TypeExpr::Spec { level } => match level {
            Some(l) if *l >= ctx.file_level => Err(SpecError::StratificationViolation {
                span: ty.span,
                message: format!(
                    "Spec<{l}> is forbidden at stratification level {}; strict L < M required",
                    ctx.file_level
                ),
            }),
            // §3.4 Bypass #2: Reject unstratified bare `Spec` at ALL levels (including level >= 1)!
            None => Err(SpecError::StratificationViolation {
                span: ty.span,
                message: format!(
                    "unstratified bare 'Spec' type is forbidden at stratification level {}; specify explicit 'Spec<L>' with L < {}",
                    ctx.file_level, ctx.file_level
                ),
            }),
            Some(_) => Ok(()),
        },
        TypeExpr::Array { elem, .. } | TypeExpr::Set { elem, .. } | TypeExpr::Chan { elem } => {
            validate_spec_type_stratification(elem, ctx)
        }
        TypeExpr::Map { key, val, .. } => {
            validate_spec_type_stratification(key, ctx)?;
            validate_spec_type_stratification(val, ctx)
        }
        TypeExpr::Option { inner } | TypeExpr::Dist { inner } => {
            validate_spec_type_stratification(inner, ctx)
        }
        TypeExpr::Result { ok, err } => {
            validate_spec_type_stratification(ok, ctx)?;
            if let Some(e) = err {
                validate_spec_type_stratification(e, ctx)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

/// Deterministically infers the static `TypeExpr` of an expression (using typed `BTreeMap`
/// environments) so `infer_expr_spec_level` resolves `(struct_name, field_name)` and container
/// indexing (`Array<Spec<1>>[i]`, `Option<Spec<1>>`, `Map<K, Spec<1>>[k]`) with 100% determinism!
fn infer_expr_type_for_strat(
    expr: &Expr,
    var_types: &BTreeMap<String, TypeExpr>,
    ctx: &ExtContext<'_>,
) -> Option<TypeExpr> {
    match expr {
        Expr::Var(v) => var_types.get(v).cloned(),
        Expr::FieldAccess { alias, field } | Expr::OldField { alias, field } => {
            let base_ty = var_types.get(&alias.node)?;
            lookup_struct_field_type(base_ty, &field.node, ctx)
        }
        Expr::PostfixField { base, field } => {
            let base_ty = infer_expr_type_for_strat(&base.node, var_types, ctx)?;
            lookup_struct_field_type(&base_ty, &field.node, ctx)
        }
        Expr::Index { array, .. } | Expr::OldIndex { array, .. } => {
            let base_ty = var_types.get(&array.node)?;
            extract_indexed_elem_type(base_ty)
        }
        Expr::FieldIndex { alias, field, .. } | Expr::OldFieldIndex { alias, field, .. } => {
            let base_ty = var_types.get(&alias.node)?;
            let fty = lookup_struct_field_type(base_ty, &field.node, ctx)?;
            extract_indexed_elem_type(&fty)
        }
        Expr::PostfixIndex { base, .. } => {
            let base_ty = infer_expr_type_for_strat(&base.node, var_types, ctx)?;
            extract_indexed_elem_type(&base_ty)
        }
        Expr::OldVar(v) => var_types.get(&v.node).cloned(),
        Expr::OldExpr(inner) => infer_expr_type_for_strat(&inner.node, var_types, ctx),
        Expr::StructLit { name, .. } => Some(TypeExpr::Named(name.node.clone())),
        Expr::Call { name, args } => {
            if name.node == "quote"
                && let Some(Expr::Var(target)) = args.first().map(|a| &a.node)
                && ctx.same_file_specs.contains(target)
            {
                return Some(TypeExpr::Spec {
                    level: Some(ctx.file_level),
                });
            }
            ctx.def_ret_types.get(&name.node).map(|t| (*t).clone())
        }
        Expr::Let { var, value, body } => {
            let mut inner = var_types.clone();
            if let Some(vt) = infer_expr_type_for_strat(&value.node, var_types, ctx) {
                inner.insert(var.node.clone(), vt);
            } else {
                inner.remove(&var.node);
            }
            infer_expr_type_for_strat(&body.node, &inner, ctx)
        }
        Expr::Ite {
            then_branch,
            else_branch,
            ..
        } => {
            let t = infer_expr_type_for_strat(&then_branch.node, var_types, ctx);
            let e = infer_expr_type_for_strat(&else_branch.node, var_types, ctx);
            match (t, e) {
                (
                    Some(TypeExpr::Spec { level: Some(a) }),
                    Some(TypeExpr::Spec { level: Some(b) }),
                ) => Some(TypeExpr::Spec {
                    level: Some(a.max(b)),
                }),
                (Some(a), _) => Some(a),
                (None, Some(b)) => Some(b),
                (None, None) => None,
            }
        }
        _ => None,
    }
}

fn lookup_struct_field_type(
    base_ty: &TypeExpr,
    field_name: &str,
    ctx: &ExtContext<'_>,
) -> Option<TypeExpr> {
    if let TypeExpr::Named(struct_name) = base_ty.strip_grade() {
        ctx.struct_field_types
            .get(&(struct_name.clone(), field_name.to_string()))
            .cloned()
    } else {
        None
    }
}

fn extract_indexed_elem_type(ty: &TypeExpr) -> Option<TypeExpr> {
    match ty.strip_grade() {
        TypeExpr::Array { elem, .. } => Some(elem.node.clone()),
        TypeExpr::Map { val, .. } => Some(val.node.clone()),
        TypeExpr::Option { inner } | TypeExpr::Dist { inner } => Some(inner.node.clone()),
        TypeExpr::Result { ok, .. } => Some(ok.node.clone()),
        _ => None,
    }
}

/// Deterministically resolves the `Spec<L>` level of `expr`, supporting variables, typed struct
/// fields `(struct_name, field_name)` via `BTreeMap`, container indexing (`Array<Spec<L>>[i]`,
/// `Map<K, Spec<L>>[k]`), `Option<Spec<L>>`, `quote(...)`, `def` returns, `let`, and `if/then/else`.
pub(super) fn infer_expr_spec_level(
    expr: &Expr,
    var_types: &BTreeMap<String, TypeExpr>,
    ctx: &ExtContext<'_>,
) -> Option<u64> {
    if let Some(ty) = infer_expr_type_for_strat(expr, var_types, ctx) {
        if let Some(lvl) = extract_direct_spec_level(&ty) {
            return Some(lvl);
        }
        // Unwrap `Option<Spec<L>>` / `Dist<Spec<L>>` / `Result<Spec<L>, _>` if passed directly.
        match ty.strip_grade() {
            TypeExpr::Option { inner } | TypeExpr::Dist { inner } => {
                if let Some(lvl) = extract_direct_spec_level(&inner.node) {
                    return Some(lvl);
                }
            }
            TypeExpr::Result { ok, .. } => {
                if let Some(lvl) = extract_direct_spec_level(&ok.node) {
                    return Some(lvl);
                }
            }
            _ => {}
        }
    }
    None
}

pub(super) fn check_stratification_hyper_body(
    body: &HyperBody,
    params: &HashMap<String, u64>,
    var_types: &BTreeMap<String, TypeExpr>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    if let HyperBody::ForallRuns { body, .. } = body {
        check_stratification_expr(body, params, var_types, ctx)?;
    }
    Ok(())
}

pub(super) fn check_stratification_lvalue(
    lv: &LValue,
    params: &HashMap<String, u64>,
    var_types: &BTreeMap<String, TypeExpr>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    match lv {
        LValue::Var(_) => Ok(()),
        LValue::Index { index, .. } => check_stratification_expr(index, params, var_types, ctx),
        LValue::Chain { segments, .. } => {
            for seg in segments {
                if let LValueSegment::Index(idx) = seg {
                    check_stratification_expr(idx, params, var_types, ctx)?;
                }
            }
            Ok(())
        }
    }
}

pub(super) fn scan_handler_meta_and_strat(
    stmts: &[HandlerStmt],
    params: &HashMap<String, u64>,
    var_types: &mut BTreeMap<String, TypeExpr>,
    ctx: &ExtContext<'_>,
    meta: &mut ExtendedSpecMeta,
) -> Result<(), SpecError> {
    for stmt in stmts {
        match stmt {
            HandlerStmt::PersistBarrier { .. } => {
                meta.has_persist_barrier = true;
            }
            HandlerStmt::Require(e) | HandlerStmt::Ensure(e) => {
                check_stratification_expr(e, params, var_types, ctx)?;
            }
            HandlerStmt::Let { name, value, .. } => {
                check_stratification_expr(value, params, var_types, ctx)?;
                if let Some(vt) = infer_expr_type_for_strat(&value.node, var_types, ctx) {
                    var_types.insert(name.node.clone(), vt);
                } else {
                    var_types.remove(&name.node);
                }
            }
            HandlerStmt::Next { target, value, .. } => {
                check_stratification_lvalue(target, params, var_types, ctx)?;
                check_stratification_expr(value, params, var_types, ctx)?;
            }
            HandlerStmt::Pick { lo, hi, pred, .. } => {
                check_stratification_expr(lo, params, var_types, ctx)?;
                check_stratification_expr(hi, params, var_types, ctx)?;
                check_stratification_expr(pred, params, var_types, ctx)?;
            }
            HandlerStmt::Declassify {
                expr, when_cond, ..
            } => {
                check_stratification_expr(expr, params, var_types, ctx)?;
                if let Some(w) = when_cond {
                    check_stratification_expr(w, params, var_types, ctx)?;
                }
            }
            HandlerStmt::Emit { args, .. } => {
                for a in args {
                    check_stratification_expr(a, params, var_types, ctx)?;
                }
            }
            HandlerStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                check_stratification_expr(cond, params, var_types, ctx)?;
                let mut then_vt = var_types.clone();
                scan_handler_meta_and_strat(then_body, params, &mut then_vt, ctx, meta)?;
                if let Some(eb) = else_body {
                    let mut else_vt = var_types.clone();
                    scan_handler_meta_and_strat(eb, params, &mut else_vt, ctx, meta)?;
                }
            }
            HandlerStmt::Reply {
                kind: ReplyKind::Ok(e),
                ..
            } => {
                check_stratification_expr(e, params, var_types, ctx)?;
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

pub(super) fn check_stratification_expr(
    expr: &Spanned<Expr>,
    params: &HashMap<String, u64>,
    var_types: &BTreeMap<String, TypeExpr>,
    ctx: &ExtContext<'_>,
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
                if let Some(spec_lvl) = infer_expr_spec_level(&args[1].node, var_types, ctx) {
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
                    && let Some(lvl) = infer_expr_spec_level(&first.node, var_types, ctx)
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
                check_stratification_expr(a, params, var_types, ctx)?;
            }
            Ok(())
        }
        Expr::Let { var, value, body } => {
            check_stratification_expr(value, params, var_types, ctx)?;
            let mut inner_vt = var_types.clone();
            if let Some(vt) = infer_expr_type_for_strat(&value.node, var_types, ctx) {
                inner_vt.insert(var.node.clone(), vt);
            } else {
                inner_vt.remove(&var.node);
            }
            check_stratification_expr(body, params, &inner_vt, ctx)
        }
        Expr::ForallTyped { binders, body } | Expr::ExistsTyped { binders, body } => {
            let mut inner_vt = var_types.clone();
            for (v, t) in binders {
                validate_type_expr_ext(t, params, ctx, false)?;
                inner_vt.insert(v.node.clone(), t.node.clone());
            }
            check_stratification_expr(body, params, &inner_vt, ctx)
        }
        Expr::NewChan(ty) => validate_type_expr_ext(ty, params, ctx, false),
        _ => visit_child_exprs(&expr.node, &mut |child| {
            check_stratification_expr(child, params, var_types, ctx)
        }),
    }
}
