use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::ast::{
    BinOp, ComposeSpec, Expr, HandlerStmt, HyperBody, LValue, LValueSegment, MachineSpec,
    RelateSpec, ReplyKind, Spanned, SpecError, TypeExpr,
};

use super::extended::{
    ExtContext, collect_expr_var_refs, eval_const_bool_simple, expr_mentions_any_var,
    visit_child_exprs,
};

// ---------------------------------------------------------------------------
// Core #3 Secrecy Taint, Declassification & Side-Channel Checker
// (Hardened: Memoized DAG + Zero-Alloc Structural Match + ALL 5 §3.3 Bypasses Closed)
// ---------------------------------------------------------------------------

/// A single active declassification record, tracking optional principal scoping (`to Principal`).
#[derive(Debug, Clone)]
pub(super) struct DeclassifiedEntry {
    pub(super) expr: Expr,
    pub(super) vars: BTreeSet<String>,
    /// `None` => publicly declassified; `Some(p)` => declassified ONLY to principal `p`
    /// (MUST NOT leak to public replies, public state, public branches, or other principals!).
    pub(super) audience: Option<String>,
}

/// Precomputes in O(V + E) memoized time whether each struct transitively contains a `secret` field,
/// completely eliminating the O(2^N) struct DAG DoS!
pub(super) fn compute_struct_is_secret_memo(
    structs: &BTreeMap<String, &crate::ast::StructDecl>,
) -> BTreeMap<String, bool> {
    let mut memo: BTreeMap<String, bool> = BTreeMap::new();
    let mut visiting: BTreeSet<String> = BTreeSet::new();

    fn type_has_sec(
        ty: &TypeExpr,
        structs: &BTreeMap<String, &crate::ast::StructDecl>,
        memo: &mut BTreeMap<String, bool>,
        visiting: &mut BTreeSet<String>,
    ) -> bool {
        if ty.is_secret() {
            return true;
        }
        match ty {
            TypeExpr::Graded { inner, .. } => type_has_sec(&inner.node, structs, memo, visiting),
            TypeExpr::Array { elem, .. } | TypeExpr::Set { elem, .. } | TypeExpr::Chan { elem } => {
                type_has_sec(&elem.node, structs, memo, visiting)
            }
            TypeExpr::Map { key, val, .. } => {
                type_has_sec(&key.node, structs, memo, visiting)
                    || type_has_sec(&val.node, structs, memo, visiting)
            }
            TypeExpr::Option { inner } | TypeExpr::Dist { inner } => {
                type_has_sec(&inner.node, structs, memo, visiting)
            }
            TypeExpr::Result { ok, err } => {
                type_has_sec(&ok.node, structs, memo, visiting)
                    || err
                        .as_ref()
                        .is_some_and(|e| type_has_sec(&e.node, structs, memo, visiting))
            }
            TypeExpr::Named(name) => {
                if let Some(&cached) = memo.get(name) {
                    return cached;
                }
                if !visiting.insert(name.clone()) {
                    return false;
                }
                let res = structs.get(name).is_some_and(|st| {
                    st.fields
                        .iter()
                        .any(|f| type_has_sec(&f.ty.node, structs, memo, visiting))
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
            let _ = type_has_sec(
                &TypeExpr::Named(name.clone()),
                structs,
                &mut memo,
                &mut visiting,
            );
        }
    }
    memo
}

/// O(1) per named struct via precomputed memo table (zero exponential DAG DoS).
pub(super) fn is_secret_type(ty: &TypeExpr, ctx: &ExtContext<'_>) -> bool {
    if ty.is_secret() {
        return true;
    }
    match ty {
        TypeExpr::Graded { inner, .. } => is_secret_type(&inner.node, ctx),
        TypeExpr::Array { elem, .. } | TypeExpr::Set { elem, .. } | TypeExpr::Chan { elem } => {
            is_secret_type(&elem.node, ctx)
        }
        TypeExpr::Map { key, val, .. } => {
            is_secret_type(&key.node, ctx) || is_secret_type(&val.node, ctx)
        }
        TypeExpr::Option { inner } | TypeExpr::Dist { inner } => is_secret_type(&inner.node, ctx),
        TypeExpr::Result { ok, err } => {
            is_secret_type(&ok.node, ctx)
                || err.as_ref().is_some_and(|e| is_secret_type(&e.node, ctx))
        }
        TypeExpr::Named(name) => ctx.struct_is_secret.get(name).copied().unwrap_or(false),
        _ => false,
    }
}

/// Zero-allocation span-free structural equality for `Expr` (eliminates O(N^2) string allocation
/// in `is_expr_secret` when checking active declassifications!).
pub(super) fn expr_eq_span_free(a: &Expr, b: &Expr) -> bool {
    match (a, b) {
        (Expr::Int(x), Expr::Int(y)) => x == y,
        (Expr::Bool(x), Expr::Bool(y)) => x == y,
        (Expr::Unit, Expr::Unit) | (Expr::FrameEmp, Expr::FrameEmp) => true,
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
        | (Expr::OldVar(x), Expr::OldVar(y))
        | (Expr::Sum(x), Expr::Sum(y)) => x.node == y.node,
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
        ) => a1.node == a2.node && expr_eq_span_free(&i1.node, &i2.node),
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
        ) => a1.node == a2.node && f1.node == f2.node && expr_eq_span_free(&i1.node, &i2.node),
        (Expr::Popcount(x), Expr::Popcount(y))
        | (Expr::Not(x), Expr::Not(y))
        | (Expr::Neg(x), Expr::Neg(y))
        | (Expr::BitNot(x), Expr::BitNot(y))
        | (Expr::Log2(x), Expr::Log2(y))
        | (Expr::LenExpr(x), Expr::LenExpr(y))
        | (Expr::OldExpr(x), Expr::OldExpr(y))
        | (Expr::SumExpr(x), Expr::SumExpr(y))
        | (Expr::Prob(x), Expr::Prob(y))
        | (Expr::Expected(x), Expr::Expected(y))
        | (Expr::Always(x), Expr::Always(y))
        | (Expr::Eventually(x), Expr::Eventually(y))
        | (Expr::Fair(x), Expr::Fair(y))
        | (Expr::CommonKnowledge(x), Expr::CommonKnowledge(y))
        | (Expr::FrameOwns(x), Expr::FrameOwns(y)) => expr_eq_span_free(&x.node, &y.node),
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
        )
        | (Expr::Min { lhs: t1, rhs: i1 }, Expr::Min { lhs: t2, rhs: i2 })
        | (Expr::Max { lhs: t1, rhs: i1 }, Expr::Max { lhs: t2, rhs: i2 })
        | (
            Expr::PostfixIndex {
                base: t1,
                index: i1,
            },
            Expr::PostfixIndex {
                base: t2,
                index: i2,
            },
        )
        | (
            Expr::HappensBefore {
                first: t1,
                second: i1,
            },
            Expr::HappensBefore {
                first: t2,
                second: i2,
            },
        )
        | (Expr::Until { lhs: t1, rhs: i1 }, Expr::Until { lhs: t2, rhs: i2 })
        | (Expr::FrameRegion { base: t1, len: i1 }, Expr::FrameRegion { base: t2, len: i2 })
        | (Expr::FrameDisjoint { lhs: t1, rhs: i1 }, Expr::FrameDisjoint { lhs: t2, rhs: i2 }) => {
            expr_eq_span_free(&t1.node, &t2.node) && expr_eq_span_free(&i1.node, &i2.node)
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
                && expr_eq_span_free(&l1.node, &l2.node)
                && expr_eq_span_free(&r1.node, &r2.node)
        }
        (
            Expr::PostfixField {
                base: b1,
                field: f1,
            },
            Expr::PostfixField {
                base: b2,
                field: f2,
            },
        ) => f1.node == f2.node && expr_eq_span_free(&b1.node, &b2.node),
        (Expr::Call { name: n1, args: a1 }, Expr::Call { name: n2, args: a2 }) => {
            n1.node == n2.node
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(x, y)| expr_eq_span_free(&x.node, &y.node))
        }
        (
            Expr::EnumVariant {
                enum_name: e1,
                variant: v1,
                args: a1,
            },
            Expr::EnumVariant {
                enum_name: e2,
                variant: v2,
                args: a2,
            },
        ) => {
            e1.node == e2.node
                && v1.node == v2.node
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(x, y)| expr_eq_span_free(&x.node, &y.node))
        }
        (Expr::ArrayLit(a1), Expr::ArrayLit(a2)) => {
            a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(x, y)| expr_eq_span_free(&x.node, &y.node))
        }
        (
            Expr::StructLit {
                name: n1,
                fields: f1,
            },
            Expr::StructLit {
                name: n2,
                fields: f2,
            },
        ) => {
            n1.node == n2.node
                && f1.len() == f2.len()
                && f1.iter().zip(f2.iter()).all(|((k1, v1), (k2, v2))| {
                    k1.node == k2.node && expr_eq_span_free(&v1.node, &v2.node)
                })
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
            expr_eq_span_free(&c1.node, &c2.node)
                && expr_eq_span_free(&t1.node, &t2.node)
                && expr_eq_span_free(&e1.node, &e2.node)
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
                && expr_eq_span_free(&val1.node, &val2.node)
                && expr_eq_span_free(&b1.node, &b2.node)
        }
        (
            Expr::SumRange {
                var: v1,
                lo: l1,
                hi: h1,
                body: b1,
            },
            Expr::SumRange {
                var: v2,
                lo: l2,
                hi: h2,
                body: b2,
            },
        )
        | (
            Expr::Count {
                var: v1,
                lo: l1,
                hi: h1,
                body: b1,
            },
            Expr::Count {
                var: v2,
                lo: l2,
                hi: h2,
                body: b2,
            },
        )
        | (
            Expr::Forall {
                var: v1,
                lo: l1,
                hi: h1,
                body: b1,
            },
            Expr::Forall {
                var: v2,
                lo: l2,
                hi: h2,
                body: b2,
            },
        )
        | (
            Expr::Exists {
                var: v1,
                lo: l1,
                hi: h1,
                body: b1,
            },
            Expr::Exists {
                var: v2,
                lo: l2,
                hi: h2,
                body: b2,
            },
        ) => {
            v1.node == v2.node
                && expr_eq_span_free(&l1.node, &l2.node)
                && expr_eq_span_free(&h1.node, &h2.node)
                && expr_eq_span_free(&b1.node, &b2.node)
        }
        _ => false,
    }
}

fn is_declassified_for_audience(
    expr: &Expr,
    declassified: &[DeclassifiedEntry],
    allowed_audiences: Option<&BTreeSet<String>>,
) -> bool {
    if declassified.is_empty() {
        return false;
    }
    declassified.iter().any(|entry| {
        let audience_ok = match &entry.audience {
            None => true,
            Some(p) => allowed_audiences.is_some_and(|set| set.contains(p)),
        };
        audience_ok && expr_eq_span_free(expr, &entry.expr)
    })
}

/// Pushes `expr` and every top-level `&&` conjunct into `guards` as dominating path facts.
fn push_guard_conjuncts(expr: &Expr, guards: &mut Vec<Expr>) {
    if !guards.iter().any(|g| expr_eq_span_free(g, expr)) {
        guards.push(expr.clone());
    }
    if let Expr::Binary {
        op: BinOp::And,
        lhs,
        rhs,
    } = expr
    {
        push_guard_conjuncts(&lhs.node, guards);
        push_guard_conjuncts(&rhs.node, guards);
    }
}

/// Pushes the logical negation of `expr` (for the `else` branch of an `if` statement).
fn push_negated_guard(expr: &Spanned<Expr>, guards: &mut Vec<Expr>) {
    match &expr.node {
        Expr::Not(inner) => push_guard_conjuncts(&inner.node, guards),
        Expr::Binary { op, lhs, rhs } => {
            let flipped = match op {
                BinOp::Eq => Some(BinOp::Ne),
                BinOp::Ne => Some(BinOp::Eq),
                BinOp::Lt => Some(BinOp::Ge),
                BinOp::Le => Some(BinOp::Gt),
                BinOp::Gt => Some(BinOp::Le),
                BinOp::Ge => Some(BinOp::Lt),
                _ => None,
            };
            if let Some(fop) = flipped {
                let fexpr = Expr::Binary {
                    op: fop,
                    lhs: lhs.clone(),
                    rhs: rhs.clone(),
                };
                push_guard_conjuncts(&fexpr, guards);
            }
            let neg = Expr::Not(Box::new(expr.clone()));
            push_guard_conjuncts(&neg, guards);
        }
        _ => {
            let neg = Expr::Not(Box::new(expr.clone()));
            push_guard_conjuncts(&neg, guards);
        }
    }
}

/// Removes any dominating path guard that mentions `var_name` (invalidated upon `next` / `let` mutation).
fn invalidate_guards_referencing(var_name: &str, guards: &mut Vec<Expr>) {
    guards.retain(|g| {
        let mut refs = HashSet::new();
        collect_expr_var_refs(g, &mut refs);
        !refs.contains(var_name)
    });
}

/// Returns `true` iff `cond` is entailed by the dominating `require`/`if` guards in `active_guards`
/// (or evaluates statically to constant `true`).
fn guard_entails(cond: &Expr, active_guards: &[Expr], params: &HashMap<String, u64>) -> bool {
    if eval_const_bool_simple(cond, params) == Some(true) {
        return true;
    }
    if let Expr::Binary {
        op: BinOp::And,
        lhs,
        rhs,
    } = cond
    {
        return guard_entails(&lhs.node, active_guards, params)
            && guard_entails(&rhs.node, active_guards, params);
    }
    if active_guards.iter().any(|g| expr_eq_span_free(g, cond)) {
        return true;
    }
    // Normalize double negation `!!e` -> `e` and negated comparisons `!(a == b)` <-> `a != b`.
    if let Expr::Not(inner) = cond {
        if let Expr::Not(inner2) = &inner.node {
            return guard_entails(&inner2.node, active_guards, params);
        }
        if let Expr::Binary { op, lhs, rhs } = &inner.node {
            let flipped = match op {
                BinOp::Eq => Some(BinOp::Ne),
                BinOp::Ne => Some(BinOp::Eq),
                BinOp::Lt => Some(BinOp::Ge),
                BinOp::Le => Some(BinOp::Gt),
                BinOp::Gt => Some(BinOp::Le),
                BinOp::Ge => Some(BinOp::Lt),
                _ => None,
            };
            if let Some(fop) = flipped {
                let fexpr = Expr::Binary {
                    op: fop,
                    lhs: lhs.clone(),
                    rhs: rhs.clone(),
                };
                if active_guards.iter().any(|g| expr_eq_span_free(g, &fexpr)) {
                    return true;
                }
            }
        }
    }
    false
}

/// Returns `Ok(true)` if every path through `stmts` terminated via `reply`.
#[allow(clippy::too_many_arguments)]
pub(super) fn check_secrecy_stmts(
    stmts: &[HandlerStmt],
    params: &HashMap<String, u64>,
    secret_states: &HashSet<String>,
    effect_param_secrecy: &HashMap<String, Vec<bool>>,
    ok_is_secret: bool,
    reply_audiences: Option<&BTreeSet<String>>,
    secret_vars: &mut HashSet<String>,
    declassified: &mut Vec<DeclassifiedEntry>,
    active_guards: &mut Vec<Expr>,
    ctx: &ExtContext<'_>,
) -> Result<bool, SpecError> {
    for stmt in stmts {
        match stmt {
            HandlerStmt::Require(e) => {
                check_expr_no_secret_side_channel(e, secret_vars, declassified, ctx)?;
                if is_expr_secret_for(&e.node, secret_vars, declassified, None, ctx) {
                    return Err(SpecError::SecretLeakViolation {
                        span: e.span,
                        message: "branching/guarding 'require' on undeclassified secret value"
                            .to_string(),
                    });
                }
                push_guard_conjuncts(&e.node, active_guards);
            }
            HandlerStmt::Ensure(e) => {
                check_expr_no_secret_side_channel(e, secret_vars, declassified, ctx)?;
                // §3.3 Bypass #4: forbid HandlerStmt::Ensure from constraining public variables
                // with an undeclassified secret value!
                if is_expr_secret_for(&e.node, secret_vars, declassified, None, ctx) {
                    let mut refs = HashSet::new();
                    collect_expr_var_refs(&e.node, &mut refs);
                    let mentions_non_secret = refs.iter().any(|r| {
                        !secret_vars.contains(r)
                            && !params.contains_key(r)
                            && !ctx.top_params.contains_key(r)
                    });
                    if mentions_non_secret {
                        return Err(SpecError::SecretLeakViolation {
                            span: e.span,
                            message: "handler 'ensure' leaks undeclassified secret value into public expression".to_string(),
                        });
                    }
                }
            }
            HandlerStmt::PersistBarrier { .. } | HandlerStmt::Label(_) => {}
            HandlerStmt::Let { name, value, .. } => {
                check_expr_no_secret_side_channel(value, secret_vars, declassified, ctx)?;
                let val_is_sec =
                    is_expr_secret_for(&value.node, secret_vars, declassified, None, ctx);
                declassified.retain(|entry| !entry.vars.contains(&name.node));
                invalidate_guards_referencing(&name.node, active_guards);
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
                if is_expr_secret_for(&lo.node, secret_vars, declassified, None, ctx)
                    || is_expr_secret_for(&hi.node, secret_vars, declassified, None, ctx)
                    || is_expr_secret_for(&pred.node, secret_vars, declassified, None, ctx)
                {
                    return Err(SpecError::SecretLeakViolation {
                        span: pred.span,
                        message: "'pick' condition depends on undeclassified secret value"
                            .to_string(),
                    });
                }
            }
            HandlerStmt::Declassify {
                expr,
                to_principal,
                when_cond,
                ..
            } => {
                if let Some(w) = when_cond {
                    // §3.3 Bypass #1: Reject `declassify x when false` (or any constant-false guard)!
                    if eval_const_bool_simple(&w.node, params) == Some(false) {
                        return Err(SpecError::SecretLeakViolation {
                            span: w.span,
                            message: "'declassify ... when <cond>' guard is statically false/unsatisfiable".to_string(),
                        });
                    }
                    check_expr_no_secret_side_channel(w, secret_vars, declassified, ctx)?;
                    if is_expr_secret_for(&w.node, secret_vars, declassified, None, ctx) {
                        return Err(SpecError::SecretLeakViolation {
                            span: w.span,
                            message: "'declassify ... when <cond>' condition depends on undeclassified secret value".to_string(),
                        });
                    }
                    // H-4 Bypass B: Require `when <cond>` to be guarded by a dominating `require`
                    // or `if` condition before permitting declassification!
                    if !guard_entails(&w.node, active_guards, params) {
                        return Err(SpecError::SecretLeakViolation {
                            span: w.span,
                            message: "'declassify ... when <cond>' condition must be guarded by a dominating 'require' or 'if' condition".to_string(),
                        });
                    }
                }
                check_expr_no_secret_side_channel(expr, secret_vars, declassified, ctx)?;
                let mut refs = HashSet::new();
                collect_expr_var_refs(&expr.node, &mut refs);
                let audience = to_principal.as_ref().map(|p| p.node.clone());
                declassified.push(DeclassifiedEntry {
                    expr: expr.node.clone(),
                    vars: refs.into_iter().collect(),
                    audience: audience.clone(),
                });
                // §3.3 Bypass #1: ONLY remove from `secret_vars` when declassified publicly (`audience.is_none()`)!
                // A `declassify x to Auditor` MUST keep `x` secret for public replies, public state, and public branches!
                if audience.is_none()
                    && let Expr::Var(v) = &expr.node
                {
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
                let val_is_sec =
                    is_expr_secret_for(&value.node, secret_vars, declassified, None, ctx);
                if !secret_states.contains(target_name) && val_is_sec {
                    return Err(SpecError::SecretLeakViolation {
                        span: *span,
                        message: format!(
                            "assignment to public state '{target_name}' depends on undeclassified or principal-restricted secret value"
                        ),
                    });
                }
                declassified.retain(|entry| !entry.vars.contains(target_name));
                invalidate_guards_referencing(target_name, active_guards);
                if secret_states.contains(target_name) {
                    secret_vars.insert(target_name.clone());
                }
            }
            HandlerStmt::Emit { port, args, .. } => {
                let param_secs = effect_param_secrecy.get(&port.node);
                // If an effect port name targets a specific principal (e.g. `auditor_log` for `Auditor`),
                // allow declassifications explicitly addressed to that principal.
                let port_lower = port.node.to_ascii_lowercase();
                let mut port_audiences = BTreeSet::new();
                for entry in declassified.iter() {
                    if let Some(ref p) = entry.audience {
                        let p_low = p.to_ascii_lowercase();
                        if port_lower == p_low
                            || port_lower.starts_with(&format!("{p_low}_"))
                            || port_lower.ends_with(&format!("_{p_low}"))
                            || port_lower.contains(&format!("_{p_low}_"))
                        {
                            port_audiences.insert(p.clone());
                        }
                    }
                }
                let allowed_aud = if port_audiences.is_empty() {
                    None
                } else {
                    Some(&port_audiences)
                };
                for (i, arg) in args.iter().enumerate() {
                    check_expr_no_secret_side_channel(arg, secret_vars, declassified, ctx)?;
                    let arg_allows_secret =
                        param_secs.and_then(|v| v.get(i).copied()).unwrap_or(false);
                    if !arg_allows_secret
                        && is_expr_secret_for(
                            &arg.node,
                            secret_vars,
                            declassified,
                            allowed_aud,
                            ctx,
                        )
                    {
                        return Err(SpecError::SecretLeakViolation {
                            span: arg.span,
                            message: format!(
                                "public effect '{}' argument #{i} leaks undeclassified or principal-restricted secret value",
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
                if is_expr_secret_for(&cond.node, secret_vars, declassified, None, ctx) {
                    return Err(SpecError::SecretLeakViolation {
                        span: cond.span,
                        message: "'if' branch condition depends on undeclassified secret value"
                            .to_string(),
                    });
                }
                let mut then_sec = secret_vars.clone();
                let mut then_dec = declassified.clone();
                let mut then_guards = active_guards.clone();
                push_guard_conjuncts(&cond.node, &mut then_guards);
                let then_term = check_secrecy_stmts(
                    then_body,
                    params,
                    secret_states,
                    effect_param_secrecy,
                    ok_is_secret,
                    reply_audiences,
                    &mut then_sec,
                    &mut then_dec,
                    &mut then_guards,
                    ctx,
                )?;
                let mut else_sec = secret_vars.clone();
                let mut else_dec = declassified.clone();
                let mut else_guards = active_guards.clone();
                push_negated_guard(cond, &mut else_guards);
                let else_term = if let Some(eb) = else_body {
                    check_secrecy_stmts(
                        eb,
                        params,
                        secret_states,
                        effect_param_secrecy,
                        ok_is_secret,
                        reply_audiences,
                        &mut else_sec,
                        &mut else_dec,
                        &mut else_guards,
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
                        *active_guards = else_guards;
                    }
                    (false, true) => {
                        *secret_vars = then_sec;
                        *declassified = then_dec;
                        *active_guards = then_guards;
                    }
                    (false, false) => {
                        *secret_vars = then_sec.union(&else_sec).cloned().collect();
                        declassified.clear();
                        for td in then_dec {
                            if else_dec.iter().any(|ed| {
                                ed.audience == td.audience && expr_eq_span_free(&ed.expr, &td.expr)
                            }) {
                                declassified.push(td);
                            }
                        }
                        active_guards.clear();
                        for tg in then_guards {
                            if else_guards.iter().any(|eg| expr_eq_span_free(eg, &tg)) {
                                active_guards.push(tg);
                            }
                        }
                    }
                }
            }
            HandlerStmt::Reply { kind, span } => {
                if let ReplyKind::Ok(expr) = kind {
                    check_expr_no_secret_side_channel(expr, secret_vars, declassified, ctx)?;
                    if !ok_is_secret
                        && is_expr_secret_for(
                            &expr.node,
                            secret_vars,
                            declassified,
                            reply_audiences,
                            ctx,
                        )
                    {
                        return Err(SpecError::SecretLeakViolation {
                            span: *span,
                            message: "public 'reply ok(...)' leaks undeclassified or principal-restricted secret value"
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

pub(super) fn check_lvalue_no_secret_index(
    lv: &LValue,
    secret_vars: &HashSet<String>,
    declassified: &[DeclassifiedEntry],
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    match lv {
        LValue::Var(_) => Ok(()),
        LValue::Index { index, .. } => {
            check_expr_no_secret_side_channel(index, secret_vars, declassified, ctx)?;
            if is_expr_secret_for(&index.node, secret_vars, declassified, None, ctx) {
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
                    if is_expr_secret_for(&idx.node, secret_vars, declassified, None, ctx) {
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

/// Rejects undeclassified secret values used as array/map indices, `if ... then ... else ...`
/// conditions, OR `sum`/`count`/`forall`/`exists` `lo`/`hi` bounds (§3.3 Bypass #5)!
pub(super) fn check_expr_no_secret_side_channel(
    expr: &Spanned<Expr>,
    secret_vars: &HashSet<String>,
    declassified: &[DeclassifiedEntry],
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    match &expr.node {
        Expr::Index { index, .. }
        | Expr::FieldIndex { index, .. }
        | Expr::OldIndex { index, .. }
        | Expr::OldFieldIndex { index, .. } => {
            check_expr_no_secret_side_channel(index, secret_vars, declassified, ctx)?;
            if is_expr_secret_for(&index.node, secret_vars, declassified, None, ctx) {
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
            if is_expr_secret_for(&index.node, secret_vars, declassified, None, ctx) {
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
            if is_expr_secret_for(&cond.node, secret_vars, declassified, None, ctx) {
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
            let mut inner_dec = declassified.to_vec();
            let val_sec = is_expr_secret_for(&value.node, secret_vars, declassified, None, ctx);
            inner_dec.retain(|entry| !entry.vars.contains(&var.node));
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
            // §3.3 Bypass #5: Taint-check `lo` and `hi` bounds to block `sum(i in 0..secret_key: pub_arr[i])`!
            if is_expr_secret_for(&lo.node, secret_vars, declassified, None, ctx)
                || is_expr_secret_for(&hi.node, secret_vars, declassified, None, ctx)
            {
                return Err(SpecError::SecretLeakViolation {
                    span: expr.span,
                    message: "loop/quantifier range bound depends on undeclassified secret value (loop-count timing side channel)".to_string(),
                });
            }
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

pub(super) fn is_expr_secret(
    expr: &Expr,
    secret_vars: &HashSet<String>,
    declassified: &[DeclassifiedEntry],
    ctx: &ExtContext<'_>,
) -> bool {
    is_expr_secret_for(expr, secret_vars, declassified, None, ctx)
}

pub(super) fn is_expr_secret_for(
    expr: &Expr,
    secret_vars: &HashSet<String>,
    declassified: &[DeclassifiedEntry],
    allowed_audiences: Option<&BTreeSet<String>>,
    ctx: &ExtContext<'_>,
) -> bool {
    if is_declassified_for_audience(expr, declassified, allowed_audiences) {
        return false;
    }
    match expr {
        Expr::Var(v) => secret_vars.contains(v),
        Expr::FieldAccess { alias, .. }
        | Expr::OldField { alias, .. }
        | Expr::SumField { alias, .. } => secret_vars.contains(&alias.node),
        Expr::Index { array, index } | Expr::OldIndex { array, index } => {
            secret_vars.contains(&array.node)
                || is_expr_secret_for(
                    &index.node,
                    secret_vars,
                    declassified,
                    allowed_audiences,
                    ctx,
                )
        }
        Expr::FieldIndex { alias, index, .. } | Expr::OldFieldIndex { alias, index, .. } => {
            secret_vars.contains(&alias.node)
                || is_expr_secret_for(
                    &index.node,
                    secret_vars,
                    declassified,
                    allowed_audiences,
                    ctx,
                )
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
            args.iter().any(|a| {
                is_expr_secret_for(&a.node, secret_vars, declassified, allowed_audiences, ctx)
            })
        }
        Expr::Let { var, value, body } => {
            let val_sec = is_expr_secret_for(
                &value.node,
                secret_vars,
                declassified,
                allowed_audiences,
                ctx,
            );
            let mut inner_sec = secret_vars.clone();
            let mut inner_dec = declassified.to_vec();
            inner_dec.retain(|entry| !entry.vars.contains(&var.node));
            if val_sec {
                inner_sec.insert(var.node.clone());
            } else {
                inner_sec.remove(&var.node);
            }
            is_expr_secret_for(&body.node, &inner_sec, &inner_dec, allowed_audiences, ctx)
        }
        Expr::Forall { var, lo, hi, body }
        | Expr::Exists { var, lo, hi, body }
        | Expr::SumRange { var, lo, hi, body }
        | Expr::Count { var, lo, hi, body } => {
            if is_expr_secret_for(&lo.node, secret_vars, declassified, allowed_audiences, ctx)
                || is_expr_secret_for(&hi.node, secret_vars, declassified, allowed_audiences, ctx)
            {
                return true;
            }
            let mut inner_sec = secret_vars.clone();
            inner_sec.remove(&var.node);
            is_expr_secret_for(&body.node, &inner_sec, declassified, allowed_audiences, ctx)
        }
        Expr::ForallTyped { binders, body } | Expr::ExistsTyped { binders, body } => {
            let mut inner_sec = secret_vars.clone();
            for (v, _) in binders {
                inner_sec.remove(&v.node);
            }
            is_expr_secret_for(&body.node, &inner_sec, declassified, allowed_audiences, ctx)
        }
        _ => {
            let mut found = false;
            let _ = visit_child_exprs(expr, &mut |child| {
                if is_expr_secret_for(
                    &child.node,
                    secret_vars,
                    declassified,
                    allowed_audiences,
                    ctx,
                ) {
                    found = true;
                }
                Ok(())
            });
            found
        }
    }
}

pub(super) fn collect_dist_marginalized_vars(body: &HyperBody, out: &mut HashSet<String>) {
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

fn eval_const_u64_top(expr: &Expr, ctx: &ExtContext<'_>) -> Option<u64> {
    match expr {
        Expr::Int(n) => Some(*n),
        Expr::Var(v) => ctx.top_params.get(v).copied(),
        _ => None,
    }
}

/// Checks whether `exp` is a clean uncancelled blinding exponent (`b` or `b % Q` with constant
/// `Q > 1`) referencing ONLY a single blinding variable `b in blinding_vars`.
fn extract_clean_blinding_exponent<'a>(
    exp: &'a Expr,
    blinding_vars: &HashSet<String>,
    ctx: &ExtContext<'_>,
) -> Option<&'a str> {
    match exp {
        Expr::Var(v) if blinding_vars.contains(v) => Some(v.as_str()),
        Expr::Binary {
            op: BinOp::Mod,
            lhs,
            rhs,
        } => {
            if let Expr::Var(v) = &lhs.node
                && blinding_vars.contains(v)
                && eval_const_u64_top(&rhs.node, ctx).is_some_and(|q| q > 1)
            {
                Some(v.as_str())
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Verifies mathematically (independent of function name!) whether `(lhs % mod_rhs)` is a
/// genuine multiplicative-group Pedersen commitment
/// `(pow_mod(G, w_exp, P) * pow_mod(H, r_exp, P)) % P` where:
/// - `P > 2`, `G % P > 1`, `H % P > 1`, `G % P != H % P` (distinct non-trivial public generators),
/// - one exponent `r_exp` is a clean uncancelled blinding variable (`b` or `b % Q` with `Q > 1`),
/// - and the other exponent `w_exp` does NOT mention `b` (preventing self-cancellation).
fn is_verified_pedersen_mod_commitment(
    lhs: &Expr,
    mod_rhs: &Expr,
    blinding_vars: &HashSet<String>,
    ctx: &ExtContext<'_>,
) -> bool {
    let Some(p_val) = eval_const_u64_top(mod_rhs, ctx).filter(|&p| p > 2) else {
        return false;
    };
    let Expr::Binary {
        op: BinOp::Mul,
        lhs: f1,
        rhs: f2,
    } = lhs
    else {
        return false;
    };
    fn extract_pow_mod<'a>(e: &'a Expr, ctx: &ExtContext<'_>) -> Option<(u64, &'a Expr, u64)> {
        if let Expr::Call { name, args } = e
            && name.node == "pow_mod"
            && args.len() == 3
        {
            let base = eval_const_u64_top(&args[0].node, ctx)?;
            let modulus = eval_const_u64_top(&args[2].node, ctx)?;
            return Some((base, &args[1].node, modulus));
        }
        None
    }
    let (Some((g1, e1, m1)), Some((g2, e2, m2))) = (
        extract_pow_mod(&f1.node, ctx),
        extract_pow_mod(&f2.node, ctx),
    ) else {
        return false;
    };
    if m1 != p_val || m2 != p_val {
        return false;
    }
    let g1_r = g1 % p_val;
    let g2_r = g2 % p_val;
    if g1_r <= 1 || g2_r <= 1 || g1_r == g2_r {
        return false;
    }

    let check_pair = |secret_exp: &Expr, blind_exp: &Expr| -> bool {
        let Some(b_var) = extract_clean_blinding_exponent(blind_exp, blinding_vars, ctx) else {
            return false;
        };
        let mut s_refs = HashSet::new();
        collect_expr_var_refs(secret_exp, &mut s_refs);
        !s_refs.contains(b_var)
    };
    check_pair(e1, e2) || check_pair(e2, e1)
}

fn is_expr_secret_pure(
    expr: &Expr,
    secret_vars: &HashSet<String>,
    blinding_vars: &HashSet<String>,
    ctx: &ExtContext<'_>,
) -> bool {
    let mut visited_defs = HashSet::new();
    is_expr_secret_pure_inner(expr, secret_vars, blinding_vars, ctx, &mut visited_defs)
}

fn is_expr_secret_pure_inner(
    expr: &Expr,
    secret_vars: &HashSet<String>,
    blinding_vars: &HashSet<String>,
    ctx: &ExtContext<'_>,
    visited_defs: &mut HashSet<String>,
) -> bool {
    match expr {
        Expr::Binary {
            op: BinOp::Mod,
            lhs,
            rhs,
        } => {
            if is_verified_pedersen_mod_commitment(&lhs.node, &rhs.node, blinding_vars, ctx) {
                return false;
            }
            is_expr_secret_pure_inner(&lhs.node, secret_vars, blinding_vars, ctx, visited_defs)
                || is_expr_secret_pure_inner(
                    &rhs.node,
                    secret_vars,
                    blinding_vars,
                    ctx,
                    visited_defs,
                )
        }
        Expr::Call { name, args } => {
            // §3.3 Bypass #3: ALWAYS check `ctx.def_ret_types` FIRST!
            if ctx
                .def_ret_types
                .get(&name.node)
                .is_some_and(|ty| is_secret_type(ty, ctx))
            {
                return true;
            }
            // H-4 Bypass A: NEVER apply the hardcoded commitment-name exemption when the callee
            // is defined as a user `def` in the spec! Instead, analyze the actual `def` body
            // with substituted parameter secrecy & blinding sets (blocking `def pedersen_commit(x, r) = x + (r - r)`!).
            if let Some(def_decl) = ctx.defs.get(&name.node) {
                if !visited_defs.insert(name.node.clone()) {
                    return true;
                }
                let mut arg_ref_sets: Vec<HashSet<String>> = Vec::with_capacity(args.len());
                for arg in args {
                    let mut refs = HashSet::new();
                    collect_expr_var_refs(&arg.node, &mut refs);
                    arg_ref_sets.push(refs);
                }
                let mut inner_sec = HashSet::new();
                let mut inner_blind = HashSet::new();
                for (i, (param, arg)) in def_decl.params.iter().zip(args.iter()).enumerate() {
                    let arg_is_sec = is_expr_secret_pure_inner(
                        &arg.node,
                        secret_vars,
                        blinding_vars,
                        ctx,
                        visited_defs,
                    );
                    if arg_is_sec || is_secret_type(&param.ty.node, ctx) {
                        inner_sec.insert(param.name.node.clone());
                    }
                    let refs = &arg_ref_sets[i];
                    let only_blinding =
                        !refs.is_empty() && refs.iter().all(|r| blinding_vars.contains(r));
                    let disjoint_from_other_args = only_blinding
                        && arg_ref_sets
                            .iter()
                            .enumerate()
                            .all(|(j, other)| j == i || refs.is_disjoint(other));
                    if disjoint_from_other_args {
                        inner_blind.insert(param.name.node.clone());
                    }
                }
                let body_sec = is_expr_secret_pure_inner(
                    &def_decl.body.node,
                    &inner_sec,
                    &inner_blind,
                    ctx,
                    visited_defs,
                );
                visited_defs.remove(&name.node);
                return body_sec;
            }
            // Unshadowed builtin cryptographic commitment primitives ONLY (`!ctx.defs.contains_key`).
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
            args.iter().any(|a| {
                is_expr_secret_pure_inner(&a.node, secret_vars, blinding_vars, ctx, visited_defs)
            })
        }
        Expr::Var(v) => secret_vars.contains(v),
        Expr::FieldAccess { alias, .. }
        | Expr::OldField { alias, .. }
        | Expr::SumField { alias, .. } => secret_vars.contains(&alias.node),
        Expr::Index { array, index } | Expr::OldIndex { array, index } => {
            secret_vars.contains(&array.node)
                || is_expr_secret_pure_inner(
                    &index.node,
                    secret_vars,
                    blinding_vars,
                    ctx,
                    visited_defs,
                )
        }
        Expr::FieldIndex { alias, index, .. } | Expr::OldFieldIndex { alias, index, .. } => {
            secret_vars.contains(&alias.node)
                || is_expr_secret_pure_inner(
                    &index.node,
                    secret_vars,
                    blinding_vars,
                    ctx,
                    visited_defs,
                )
        }
        Expr::Len(a) | Expr::OldVar(a) | Expr::Sum(a) => secret_vars.contains(&a.node),
        Expr::Let { var, value, body } => {
            let val_sec = is_expr_secret_pure_inner(
                &value.node,
                secret_vars,
                blinding_vars,
                ctx,
                visited_defs,
            );
            let mut inner_sec = secret_vars.clone();
            if val_sec {
                inner_sec.insert(var.node.clone());
            } else {
                inner_sec.remove(&var.node);
            }
            is_expr_secret_pure_inner(&body.node, &inner_sec, blinding_vars, ctx, visited_defs)
        }
        Expr::Forall { var, lo, hi, body }
        | Expr::Exists { var, lo, hi, body }
        | Expr::SumRange { var, lo, hi, body }
        | Expr::Count { var, lo, hi, body } => {
            if is_expr_secret_pure_inner(&lo.node, secret_vars, blinding_vars, ctx, visited_defs)
                || is_expr_secret_pure_inner(
                    &hi.node,
                    secret_vars,
                    blinding_vars,
                    ctx,
                    visited_defs,
                )
            {
                return true;
            }
            let mut inner_sec = secret_vars.clone();
            inner_sec.remove(&var.node);
            is_expr_secret_pure_inner(&body.node, &inner_sec, blinding_vars, ctx, visited_defs)
        }
        Expr::ForallTyped { binders, body } | Expr::ExistsTyped { binders, body } => {
            let mut inner_sec = secret_vars.clone();
            for (v, _) in binders {
                inner_sec.remove(&v.node);
            }
            is_expr_secret_pure_inner(&body.node, &inner_sec, blinding_vars, ctx, visited_defs)
        }
        _ => {
            let mut found = false;
            let _ = visit_child_exprs(expr, &mut |child| {
                if is_expr_secret_pure_inner(
                    &child.node,
                    secret_vars,
                    blinding_vars,
                    ctx,
                    visited_defs,
                ) {
                    found = true;
                }
                Ok(())
            });
            found
        }
    }
}

/// Checks a pure/stream/relate `require` clause for secrecy violations (§3.3 Bypass #4):
/// - Permits ONLY pure domain range bounds (`<`, `<=`, `>`, `>=`) on a secret input against a
///   compile-time constant/param (e.g. `require witness < ORDER_Q` in `zk_commit_proof.wrela`).
/// - Rejects mixing ANY public runtime input with a secret (`require guess == pin`,
///   `require guess < pin`), equality tests (`require pin == 42`), or side channels!
pub(super) fn check_pure_require_secrecy(
    expr: &Spanned<Expr>,
    secret_vars: &HashSet<String>,
    public_inputs: &HashSet<String>,
    params: &HashMap<String, u64>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    if secret_vars.is_empty() {
        return Ok(());
    }
    check_expr_no_secret_side_channel(expr, secret_vars, &[], ctx)?;
    match &expr.node {
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => {
            check_pure_require_secrecy(lhs, secret_vars, public_inputs, params, ctx)?;
            check_pure_require_secrecy(rhs, secret_vars, public_inputs, params, ctx)
        }
        _ => {
            if !is_expr_secret_for(&expr.node, secret_vars, &[], None, ctx) {
                return Ok(());
            }
            // Secret appears in `require`: allow ONLY pure constant domain range bound `secret <op> const`!
            let is_const_domain_bound = |e: &Expr| -> bool {
                if let Expr::Binary { op, lhs, rhs } = e
                    && matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
                {
                    let is_pure_const = |side: &Expr| -> bool {
                        let mut refs = HashSet::new();
                        collect_expr_var_refs(side, &mut refs);
                        refs.iter()
                            .all(|r| params.contains_key(r) || ctx.top_params.contains_key(r))
                    };
                    let l_simple_sec = matches!(&lhs.node, Expr::Var(v) if secret_vars.contains(v));
                    let r_simple_sec = matches!(&rhs.node, Expr::Var(v) if secret_vars.contains(v));
                    return (l_simple_sec && is_pure_const(&rhs.node))
                        || (r_simple_sec && is_pure_const(&lhs.node));
                }
                false
            };
            if is_const_domain_bound(&expr.node)
                && !expr_mentions_any_var(&expr.node, public_inputs)
            {
                return Ok(());
            }
            Err(SpecError::SecretLeakViolation {
                span: expr.span,
                message: "precondition 'require' leaks undeclassified secret value (cannot branch or compare secret against public inputs or equality checks)".to_string(),
            })
        }
    }
}

/// Checks a pure/stream/relate `ensure` clause so no unblinded secret (input OR secret output!)
/// can flow into or constrain any public output (§3.3 Bypass #2 & #3 & #4).
pub(super) fn check_pure_ensure_secrecy(
    expr: &Spanned<Expr>,
    secret_vars: &HashSet<String>,
    public_outputs: &HashSet<String>,
    blinding_vars: &HashSet<String>,
    ctx: &ExtContext<'_>,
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
                    message: "undeclassified secret value flows into public output specification"
                        .to_string(),
                });
            }
            Ok(())
        }
    }
}

/// Enforces secrecy on `RelateSpec` (§3.3 Bypass #4): rejects flowing secret `lhs` into public
/// `rhs` (or vice versa) in `require`, `ensure`, or `roundtrip`!
pub(super) fn check_relate_secrecy(
    spec: &RelateSpec,
    local_params: &HashMap<String, u64>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    let lhs_sec = is_secret_type(&spec.lhs.ty.node, ctx);
    let rhs_sec = is_secret_type(&spec.rhs.ty.node, ctx);
    if !lhs_sec && !rhs_sec {
        return Ok(());
    }
    let mut secret_vars = HashSet::new();
    let mut public_vars = HashSet::new();
    if lhs_sec {
        secret_vars.insert(spec.lhs.name.node.clone());
    } else {
        public_vars.insert(spec.lhs.name.node.clone());
    }
    if rhs_sec {
        secret_vars.insert(spec.rhs.name.node.clone());
    } else {
        public_vars.insert(spec.rhs.name.node.clone());
    }
    let blinding_vars = HashSet::new();

    for req in &spec.requires {
        check_pure_require_secrecy(req, &secret_vars, &public_vars, local_params, ctx)?;
    }
    for ens in &spec.ensures {
        check_expr_no_secret_side_channel(ens, &secret_vars, &[], ctx)?;
        check_pure_ensure_secrecy(ens, &secret_vars, &public_vars, &blinding_vars, ctx)?;
    }
    for rt in &spec.roundtrips {
        check_expr_no_secret_side_channel(&rt.expr, &secret_vars, &[], ctx)?;
        check_pure_ensure_secrecy(&rt.expr, &secret_vars, &public_vars, &blinding_vars, ctx)?;
    }
    Ok(())
}

/// Enforces secrecy on `compose` `route` and `expose on` boundaries (§3.3 Bypass #4):
/// forbids routing a `secret` effect argument into a non-`secret` handler parameter or
/// forwarding a `secret` exposed parameter into a non-`secret` child handler parameter!
pub(super) fn check_compose_secrecy(
    comp: &ComposeSpec,
    machines: &BTreeMap<String, &MachineSpec>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    let mut alias_to_machine: BTreeMap<&str, &MachineSpec> = BTreeMap::new();
    for u in &comp.uses {
        if let Some(&m) = machines.get(&u.machine.node) {
            alias_to_machine.insert(u.alias.node.as_str(), m);
        }
    }
    for sp in &comp.spawns {
        if let Some(&m) = machines.get(&sp.machine.node) {
            alias_to_machine.insert(sp.alias.node.as_str(), m);
        }
    }

    for r in &comp.routes {
        let (Some(&src_m), Some(&dst_m)) = (
            alias_to_machine.get(r.src_alias.node.as_str()),
            alias_to_machine.get(r.dst_alias.node.as_str()),
        ) else {
            continue;
        };
        let Some(src_eff) = src_m
            .effects
            .iter()
            .find(|e| e.name.node == r.src_effect.node)
        else {
            continue;
        };
        let Some(dst_h) = dst_m
            .handlers
            .iter()
            .find(|h| h.name.node == r.dst_handler.node)
        else {
            continue;
        };
        let mut src_sec_by_name: BTreeMap<&str, bool> = BTreeMap::new();
        for (sp, ep) in r.src_params.iter().zip(src_eff.params.iter()) {
            src_sec_by_name.insert(sp.node.as_str(), is_secret_type(&ep.ty.node, ctx));
        }
        for (dst_arg, dst_param) in r.dst_args.iter().zip(dst_h.params.iter()) {
            let src_is_sec = src_sec_by_name
                .get(dst_arg.node.as_str())
                .copied()
                .unwrap_or(false);
            let dst_is_sec = is_secret_type(&dst_param.ty.node, ctx);
            if src_is_sec && !dst_is_sec {
                return Err(SpecError::SecretLeakViolation {
                    span: dst_arg.span,
                    message: format!(
                        "compose '{}' routes secret effect parameter '{}' from '{}.{}' into public handler parameter '{}' of '{}.{}'",
                        comp.name.node,
                        dst_arg.node,
                        r.src_alias.node,
                        r.src_effect.node,
                        dst_param.name.node,
                        r.dst_alias.node,
                        r.dst_handler.node
                    ),
                });
            }
        }
    }

    for eh in &comp.exposed_handlers {
        let Some(&dst_m) = alias_to_machine.get(eh.dst_alias.node.as_str()) else {
            continue;
        };
        let Some(dst_h) = dst_m
            .handlers
            .iter()
            .find(|h| h.name.node == eh.dst_handler.node)
        else {
            continue;
        };
        let mut exp_sec_by_name: BTreeMap<&str, bool> = BTreeMap::new();
        for p in &eh.params {
            exp_sec_by_name.insert(p.name.node.as_str(), is_secret_type(&p.ty.node, ctx));
        }
        for (dst_arg, dst_param) in eh.dst_args.iter().zip(dst_h.params.iter()) {
            let src_is_sec = exp_sec_by_name
                .get(dst_arg.node.as_str())
                .copied()
                .unwrap_or(false);
            let dst_is_sec = is_secret_type(&dst_param.ty.node, ctx);
            if src_is_sec && !dst_is_sec {
                return Err(SpecError::SecretLeakViolation {
                    span: dst_arg.span,
                    message: format!(
                        "compose '{}' exposes secret parameter '{}' into public child handler parameter '{}' of '{}.{}'",
                        comp.name.node,
                        dst_arg.node,
                        dst_param.name.node,
                        eh.dst_alias.node,
                        eh.dst_handler.node
                    ),
                });
            }
        }
        // H-4 Bypass C: Reject any `expose on` delegating to a child handler whose `ok_type`
        // is `secret` (since external `expose on` boundaries strip the `secret` grade!).
        if is_secret_type(&dst_h.ok_type.node, ctx) {
            return Err(SpecError::SecretLeakViolation {
                span: eh.span,
                message: format!(
                    "compose '{}' exposes handler '{}' delegating to '{}.{}' whose ok_type is undeclassified secret (external compose boundary strips secret grade)",
                    comp.name.node, eh.name.node, eh.dst_alias.node, eh.dst_handler.node
                ),
            });
        }
    }

    for ee in &comp.exposed_effects {
        let Some(&src_m) = alias_to_machine.get(ee.src_alias.node.as_str()) else {
            continue;
        };
        let Some(src_eff) = src_m
            .effects
            .iter()
            .find(|e| e.name.node == ee.src_effect.node)
        else {
            continue;
        };
        for ep in &src_eff.params {
            if is_secret_type(&ep.ty.node, ctx) {
                return Err(SpecError::SecretLeakViolation {
                    span: ee.span,
                    message: format!(
                        "compose '{}' exposes effect '{}.{}' containing undeclassified secret parameter '{}'",
                        comp.name.node, ee.src_alias.node, ee.src_effect.node, ep.name.node
                    ),
                });
            }
        }
    }

    Ok(())
}
