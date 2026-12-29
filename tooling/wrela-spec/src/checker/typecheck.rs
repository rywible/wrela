use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::ast::{
    AssumeClause, BinOp, ChunkStmt, ComposeEnsureClause, ComposeSpec, CrnSpec, DefDecl, EffectDecl,
    EnumDecl, EventDecl, Expr, ExternPortDecl, HandlerStmt, HyperBody, HyperpropertyBlock,
    InductiveDecl, LValue, LValueSegment, MachineSpec, OnHandler, ParamDecl, ProtocolBlock,
    PureSpec, RelateSpec, ReplyKind, Spanned, SpecError, SpecFile, StateDecl, StreamSpec,
    StructDecl, TopItem, TypeExpr, VarDecl, VocabBlock, VocabItem,
};
use crate::token::Span;

use super::MAX_CHECK_DEPTH;
use super::extended::{ExtContext, eval_const_bool_simple, eval_param_u64, visit_child_exprs};

/// Resolved static type for Wrela expression typechecking and name resolution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Ty {
    U64,
    U8,
    I64,
    Bool,
    Unit,
    Rat,
    Real,
    Fixed(u64),
    /// Polymorphic `fixed_raw(n)` waiting to unify with a concrete `Fixed<S>`.
    FixedAny,
    /// Non-negative integer literal (e.g. `0`, `42`) — unifies with integer/Rat/Real/Bitset,
    /// NEVER directly with `Fixed<S>` (only via scalar `*`/`/` or `fixed_raw(n)`).
    IntLit,
    /// Negative integer literal (e.g. `-10000`) — unifies with `I64`, `Rat`, `Real`.
    NegIntLit,
    /// Non-negative integer value produced by `abs(I64)` — unifies with `I64`, `U64`, `Rat`, `Real`.
    NonNegInt,
    /// Ratio of integer expressions (e.g. `1 / 4`, `0 / 1`) — unifies with `Rat`, `Real`,
    /// or integer types when used in integer division context.
    RatOrInt,
    Entropy,
    Bytes,
    Array(Box<Ty>),
    Bitset(u64),
    Map(Box<Ty>, Box<Ty>),
    Set(Box<Ty>),
    Option(Box<Ty>),
    Result(Box<Ty>, Box<Ty>),
    Dist(Box<Ty>),
    Bag(String),
    BagAny,
    Chan(Box<Ty>),
    Spec(Option<u64>),
    Cert,
    Struct(String),
    Enum(String),
    Principal {
        indexed: bool,
    },
    MachineInst(String),
    HyperRun,
    Region,
    FramePred,
    ExternAtom,
}

impl Ty {
    pub(super) fn is_bool_like(&self) -> bool {
        matches!(self, Self::Bool | Self::FramePred | Self::ExternAtom)
    }

    pub(super) fn is_integer_scalar(&self) -> bool {
        matches!(
            self,
            Self::U64 | Self::U8 | Self::I64 | Self::IntLit | Self::NegIntLit | Self::NonNegInt
        )
    }

    pub(super) fn is_unsigned_or_int(&self) -> bool {
        matches!(
            self,
            Self::U64
                | Self::U8
                | Self::IntLit
                | Self::NonNegInt
                | Self::RatOrInt
                | Self::ExternAtom
        )
    }

    pub(super) fn is_index_type(&self) -> bool {
        matches!(
            self,
            Self::U64
                | Self::U8
                | Self::I64
                | Self::IntLit
                | Self::NonNegInt
                | Self::RatOrInt
                | Self::ExternAtom
        )
    }

    pub(super) fn is_fixed(&self) -> Option<Option<u64>> {
        match self {
            Self::Fixed(s) => Some(Some(*s)),
            Self::FixedAny => Some(None),
            _ => None,
        }
    }

    pub(super) fn is_continuous(&self) -> bool {
        matches!(
            self,
            Self::Real | Self::Rat | Self::Fixed(_) | Self::FixedAny | Self::I64
        )
    }

    pub(super) fn describe(&self) -> String {
        match self {
            Self::U64 => "U64".to_string(),
            Self::U8 => "U8".to_string(),
            Self::I64 => "I64".to_string(),
            Self::Bool => "Bool".to_string(),
            Self::Unit => "Unit".to_string(),
            Self::Rat => "Rat".to_string(),
            Self::Real => "Real".to_string(),
            Self::Fixed(s) => format!("Fixed<{s}>"),
            Self::FixedAny => "Fixed<_>".to_string(),
            Self::IntLit => "{integer}".to_string(),
            Self::NegIntLit => "{signed integer}".to_string(),
            Self::NonNegInt => "{non-negative integer}".to_string(),
            Self::RatOrInt => "{rational/integer}".to_string(),
            Self::Entropy => "Entropy".to_string(),
            Self::Bytes => "Bytes".to_string(),
            Self::Array(e) => format!("Array<{}>", e.describe()),
            Self::Bitset(w) => format!("Bitset<{w}>"),
            Self::Map(k, v) => format!("Map<{}, {}>", k.describe(), v.describe()),
            Self::Set(e) => format!("Set<{}>", e.describe()),
            Self::Option(i) => format!("Option<{}>", i.describe()),
            Self::Result(ok, err) => format!("Result<{}, {}>", ok.describe(), err.describe()),
            Self::Dist(i) => format!("Dist<{}>", i.describe()),
            Self::Bag(s) => format!("Bag<{s}>"),
            Self::BagAny => "Bag<_>".to_string(),
            Self::Chan(e) => format!("Chan<{}>", e.describe()),
            Self::Spec(Some(l)) => format!("Spec<{l}>"),
            Self::Spec(None) => "Spec".to_string(),
            Self::Cert => "Cert".to_string(),
            Self::Struct(n) | Self::Enum(n) => n.clone(),
            Self::Principal { .. } => "Principal".to_string(),
            Self::MachineInst(n) => format!("machine {n}"),
            Self::HyperRun => "Run".to_string(),
            Self::Region => "Region".to_string(),
            Self::FramePred => "FramePred".to_string(),
            Self::ExternAtom => "ExternAtom".to_string(),
        }
    }
}

/// Converts an AST `TypeExpr` into a resolved `Ty`, rejecting unknown named types.
pub(super) fn resolve_ty(
    ty: &Spanned<TypeExpr>,
    params: &HashMap<String, u64>,
    ctx: &ExtContext<'_>,
) -> Result<Ty, SpecError> {
    match &ty.node {
        TypeExpr::Graded { inner, .. } => resolve_ty(inner, params, ctx),
        TypeExpr::U64 => Ok(Ty::U64),
        TypeExpr::U8 => Ok(Ty::U8),
        TypeExpr::I64 => Ok(Ty::I64),
        TypeExpr::Bool => Ok(Ty::Bool),
        TypeExpr::Unit => Ok(Ty::Unit),
        TypeExpr::Rat => Ok(Ty::Rat),
        TypeExpr::Real { .. } => Ok(Ty::Real),
        TypeExpr::Fixed { scale } => Ok(Ty::Fixed(*scale)),
        TypeExpr::Entropy => Ok(Ty::Entropy),
        TypeExpr::Bytes { .. } => Ok(Ty::Bytes),
        TypeExpr::ArrayU64 { .. } => Ok(Ty::Array(Box::new(Ty::U64))),
        TypeExpr::Array { elem, .. } => Ok(Ty::Array(Box::new(resolve_ty(elem, params, ctx)?))),
        TypeExpr::Bitset { width } => {
            let w = match &width.node {
                crate::ast::DimExpr::Lit(v) => *v,
                crate::ast::DimExpr::Param(p) => {
                    *params.get(p).ok_or_else(|| SpecError::UnboundIdent {
                        span: width.span,
                        name: p.clone(),
                    })?
                }
            };
            Ok(Ty::Bitset(w))
        }
        TypeExpr::Map { key, val, .. } => Ok(Ty::Map(
            Box::new(resolve_ty(key, params, ctx)?),
            Box::new(resolve_ty(val, params, ctx)?),
        )),
        TypeExpr::Set { elem, .. } => Ok(Ty::Set(Box::new(resolve_ty(elem, params, ctx)?))),
        TypeExpr::Option { inner } => Ok(Ty::Option(Box::new(resolve_ty(inner, params, ctx)?))),
        TypeExpr::Result { ok, err } => {
            let ok_t = resolve_ty(ok, params, ctx)?;
            let err_t = match err {
                Some(e) => resolve_ty(e, params, ctx)?,
                None => Ty::Unit,
            };
            Ok(Ty::Result(Box::new(ok_t), Box::new(err_t)))
        }
        TypeExpr::Dist { inner } => Ok(Ty::Dist(Box::new(resolve_ty(inner, params, ctx)?))),
        TypeExpr::Bag { species, .. } => {
            if !ctx.enums.contains_key(&species.node) {
                return Err(SpecError::UnboundIdent {
                    span: species.span,
                    name: species.node.clone(),
                });
            }
            Ok(Ty::Bag(species.node.clone()))
        }
        TypeExpr::Chan { elem } => Ok(Ty::Chan(Box::new(resolve_ty(elem, params, ctx)?))),
        TypeExpr::Spec { level } => Ok(Ty::Spec(*level)),
        TypeExpr::Cert => Ok(Ty::Cert),
        TypeExpr::Named(name) => {
            if ctx.structs.contains_key(name) {
                Ok(Ty::Struct(name.clone()))
            } else if ctx.enums.contains_key(name) {
                Ok(Ty::Enum(name.clone()))
            } else if let Some(&indexed) = ctx.principals.get(name) {
                Ok(Ty::Principal { indexed })
            } else {
                Err(SpecError::UnboundIdent {
                    span: ty.span,
                    name: name.clone(),
                })
            }
        }
    }
}

/// Checks if two types unify (symmetric) and returns the unified concrete type.
/// Strictly rejects bare integer mixing with `Fixed<S>`, mismatched `Fixed<S1>` vs `Fixed<S2>`,
/// `Bool` vs numeric, distinct structs/enums, etc.
pub(super) fn unify_types(a: &Ty, b: &Ty) -> Option<Ty> {
    if a == b {
        return Some(a.clone());
    }
    match (a, b) {
        (Ty::ExternAtom, other) | (other, Ty::ExternAtom) => Some(other.clone()),
        (Ty::Bool, Ty::FramePred) | (Ty::FramePred, Ty::Bool) => Some(Ty::Bool),

        // Fixed<S> unifies ONLY with identical Fixed<S> or FixedAny (NEVER bare integers!)
        (Ty::Fixed(s), Ty::FixedAny) | (Ty::FixedAny, Ty::Fixed(s)) => Some(Ty::Fixed(*s)),

        // Non-negative integer literals unify with U64, U8, I64, Bitset, Rat, Real, NonNegInt, RatOrInt
        (Ty::IntLit, Ty::U64) | (Ty::U64, Ty::IntLit) => Some(Ty::U64),
        (Ty::IntLit, Ty::U8) | (Ty::U8, Ty::IntLit) => Some(Ty::U8),
        (Ty::IntLit, Ty::I64) | (Ty::I64, Ty::IntLit) => Some(Ty::I64),
        (Ty::IntLit, Ty::Bitset(w)) | (Ty::Bitset(w), Ty::IntLit) => Some(Ty::Bitset(*w)),
        (Ty::IntLit, Ty::Rat) | (Ty::Rat, Ty::IntLit) => Some(Ty::Rat),
        (Ty::IntLit, Ty::Real) | (Ty::Real, Ty::IntLit) => Some(Ty::Real),
        (Ty::IntLit, Ty::NonNegInt) | (Ty::NonNegInt, Ty::IntLit) => Some(Ty::NonNegInt),
        (Ty::IntLit, Ty::NegIntLit) | (Ty::NegIntLit, Ty::IntLit) => Some(Ty::I64),
        (Ty::IntLit, Ty::RatOrInt) | (Ty::RatOrInt, Ty::IntLit) => Some(Ty::RatOrInt),

        // Negative integer literals unify with I64, Rat, Real, RatOrInt (NEVER U64/U8/Fixed)
        (Ty::NegIntLit, Ty::I64) | (Ty::I64, Ty::NegIntLit) => Some(Ty::I64),
        (Ty::NegIntLit, Ty::Rat) | (Ty::Rat, Ty::NegIntLit) => Some(Ty::Rat),
        (Ty::NegIntLit, Ty::Real) | (Ty::Real, Ty::NegIntLit) => Some(Ty::Real),
        (Ty::NegIntLit, Ty::NonNegInt) | (Ty::NonNegInt, Ty::NegIntLit) => Some(Ty::I64),
        (Ty::NegIntLit, Ty::RatOrInt) | (Ty::RatOrInt, Ty::NegIntLit) => Some(Ty::RatOrInt),

        // NonNegInt (from abs(I64)) unifies with I64, U64, Rat, Real
        (Ty::NonNegInt, Ty::I64) | (Ty::I64, Ty::NonNegInt) => Some(Ty::I64),
        (Ty::NonNegInt, Ty::U64) | (Ty::U64, Ty::NonNegInt) => Some(Ty::U64),
        (Ty::NonNegInt, Ty::Rat) | (Ty::Rat, Ty::NonNegInt) => Some(Ty::Rat),
        (Ty::NonNegInt, Ty::Real) | (Ty::Real, Ty::NonNegInt) => Some(Ty::Real),
        (Ty::NonNegInt, Ty::RatOrInt) | (Ty::RatOrInt, Ty::NonNegInt) => Some(Ty::RatOrInt),

        // RatOrInt unifies with Rat, Real, U64, I64, U8
        (Ty::RatOrInt, Ty::Rat) | (Ty::Rat, Ty::RatOrInt) => Some(Ty::Rat),
        (Ty::RatOrInt, Ty::Real) | (Ty::Real, Ty::RatOrInt) => Some(Ty::Real),
        (Ty::RatOrInt, Ty::U64) | (Ty::U64, Ty::RatOrInt) => Some(Ty::U64),
        (Ty::RatOrInt, Ty::I64) | (Ty::I64, Ty::RatOrInt) => Some(Ty::I64),
        (Ty::RatOrInt, Ty::U8) | (Ty::U8, Ty::RatOrInt) => Some(Ty::U8),

        // Exact mathematical embedding Rat -> Real
        (Ty::Rat, Ty::Real) | (Ty::Real, Ty::Rat) => Some(Ty::Real),

        // U8 <-> U64 widening in integer expressions (e.g. `sum(i in 0..n: runs[i].run_len)` / `0..runs[i].run_len`)
        (Ty::U8, Ty::U64) | (Ty::U64, Ty::U8) => Some(Ty::U64),

        // Bytes is Array<U8>
        (Ty::Bytes, Ty::Array(e)) | (Ty::Array(e), Ty::Bytes)
            if matches!(**e, Ty::U8 | Ty::IntLit) =>
        {
            Some(Ty::Bytes)
        }

        // Structural containers
        (Ty::Array(e1), Ty::Array(e2)) => Some(Ty::Array(Box::new(unify_types(e1, e2)?))),
        (Ty::Map(k1, v1), Ty::Map(k2, v2)) => Some(Ty::Map(
            Box::new(unify_types(k1, k2)?),
            Box::new(unify_types(v1, v2)?),
        )),
        (Ty::Set(e1), Ty::Set(e2)) => Some(Ty::Set(Box::new(unify_types(e1, e2)?))),
        (Ty::Option(i1), Ty::Option(i2)) => Some(Ty::Option(Box::new(unify_types(i1, i2)?))),
        (Ty::Result(ok1, er1), Ty::Result(ok2, er2)) => Some(Ty::Result(
            Box::new(unify_types(ok1, ok2)?),
            Box::new(unify_types(er1, er2)?),
        )),
        (Ty::Dist(i1), Ty::Dist(i2)) => Some(Ty::Dist(Box::new(unify_types(i1, i2)?))),
        (Ty::Chan(e1), Ty::Chan(e2)) => Some(Ty::Chan(Box::new(unify_types(e1, e2)?))),
        (Ty::Bag(s), Ty::BagAny) | (Ty::BagAny, Ty::Bag(s)) => Some(Ty::Bag(s.clone())),
        (Ty::Spec(Some(l)), Ty::Spec(None)) | (Ty::Spec(None), Ty::Spec(Some(l))) => {
            Some(Ty::Spec(Some(*l)))
        }
        (Ty::Principal { .. }, Ty::Principal { .. }) => Some(Ty::Principal { indexed: false }),
        _ => None,
    }
}

fn check_assignable(actual: &Ty, expected: &Ty, span: Span, what: &str) -> Result<Ty, SpecError> {
    if let Some(u) = unify_types(actual, expected) {
        return Ok(u);
    }
    Err(SpecError::Type {
        span,
        message: format!(
            "{what}: type mismatch, expected {}, found {}",
            expected.describe(),
            actual.describe()
        ),
    })
}

/// Checks for duplicate declarations across the entire `SpecFile` (top-level items, struct fields,
/// enum variants, parameters, states, handlers, effects, compose aliases, CRN populations/rules)
/// and checks acyclic `struct` and `def` dependency graphs.
pub(super) fn validate_file_structure_and_cycles(
    file: &SpecFile,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    // 1. Duplicate top-level declaration names (excluding `deploy`, which targets a behavioral item
    //    and has its own duplicate-deploy check).
    let mut top_names: BTreeSet<String> = BTreeSet::new();
    let mut reg_top = |name: &Spanned<String>| -> Result<(), SpecError> {
        if !top_names.insert(name.node.clone()) {
            return Err(SpecError::DuplicateIdent {
                span: name.span,
                name: name.node.clone(),
            });
        }
        Ok(())
    };

    for item in &file.items {
        match item {
            TopItem::Defaults(d) => reg_top(&d.name)?,
            TopItem::Param(p) => reg_top(&p.name)?,
            TopItem::Principal(p) => reg_top(&p.name)?,
            TopItem::Vocab(v) => reg_top(&v.name)?,
            TopItem::ExternPort(ep) => reg_top(&ep.name)?,
            TopItem::Struct(st) => reg_top(&st.name)?,
            TopItem::Enum(en) => reg_top(&en.name)?,
            TopItem::Def(d) => reg_top(&d.name)?,
            TopItem::Inductive(ind) => reg_top(&ind.name)?,
            TopItem::Pure(p) => reg_top(&p.name)?,
            TopItem::Relate(r) => reg_top(&r.name)?,
            TopItem::Stream(s) => reg_top(&s.name)?,
            TopItem::Machine(m) => reg_top(&m.name)?,
            TopItem::Protocol(pr) => reg_top(&pr.name)?,
            TopItem::Compose(c) => reg_top(&c.name)?,
            TopItem::Crn(crn) => reg_top(&crn.name)?,
            TopItem::Hyperproperty(hp) => reg_top(&hp.name)?,
            TopItem::Import(_)
            | TopItem::UseVocab(_)
            | TopItem::Deploy(_)
            | TopItem::Stratified(_) => {}
        }
    }

    // 2. Check duplicate symbols across inline `vocab` blocks colliding with top-level or each other.
    let mut seen_structs: BTreeSet<&str> = BTreeSet::new();
    let mut seen_enums: BTreeSet<&str> = BTreeSet::new();
    let mut seen_defs: BTreeSet<&str> = BTreeSet::new();
    for item in &file.items {
        match item {
            TopItem::Struct(st) => {
                validate_struct_unique_fields(st)?;
                if !seen_structs.insert(st.name.node.as_str()) {
                    return Err(SpecError::DuplicateIdent {
                        span: st.name.span,
                        name: st.name.node.clone(),
                    });
                }
            }
            TopItem::Enum(en) => {
                validate_enum_unique_variants(en)?;
                if !seen_enums.insert(en.name.node.as_str()) {
                    return Err(SpecError::DuplicateIdent {
                        span: en.name.span,
                        name: en.name.node.clone(),
                    });
                }
            }
            TopItem::Def(d) => {
                validate_unique_var_decls(&d.params)?;
                if !seen_defs.insert(d.name.node.as_str()) {
                    return Err(SpecError::DuplicateIdent {
                        span: d.name.span,
                        name: d.name.node.clone(),
                    });
                }
            }
            TopItem::Inductive(ind) => {
                validate_unique_var_decls(&ind.params)?;
            }
            TopItem::Vocab(vb) => {
                let mut vb_params: BTreeSet<&str> = BTreeSet::new();
                for vi in &vb.items {
                    match vi {
                        VocabItem::Param(p) => {
                            if !vb_params.insert(p.name.node.as_str()) {
                                return Err(SpecError::DuplicateIdent {
                                    span: p.name.span,
                                    name: p.name.node.clone(),
                                });
                            }
                        }
                        VocabItem::Struct(st) => {
                            validate_struct_unique_fields(st)?;
                            if !seen_structs.insert(st.name.node.as_str()) {
                                return Err(SpecError::DuplicateIdent {
                                    span: st.name.span,
                                    name: st.name.node.clone(),
                                });
                            }
                        }
                        VocabItem::Enum(en) => {
                            validate_enum_unique_variants(en)?;
                            if !seen_enums.insert(en.name.node.as_str()) {
                                return Err(SpecError::DuplicateIdent {
                                    span: en.name.span,
                                    name: en.name.node.clone(),
                                });
                            }
                        }
                        VocabItem::Def(d) => {
                            validate_unique_var_decls(&d.params)?;
                            if !seen_defs.insert(d.name.node.as_str()) {
                                return Err(SpecError::DuplicateIdent {
                                    span: d.name.span,
                                    name: d.name.node.clone(),
                                });
                            }
                        }
                        VocabItem::Inductive(ind) => validate_unique_var_decls(&ind.params)?,
                        VocabItem::ExternPort(ep) => validate_extern_port_unique_names(ep)?,
                        _ => {}
                    }
                }
            }
            TopItem::ExternPort(ep) => validate_extern_port_unique_names(ep)?,
            _ => {}
        }
    }

    // 3. Reject cyclic `struct` definitions (`struct Loop { next: Loop }` or mutual cycles).
    check_struct_acyclic(ctx)?;

    // 4. Reject recursive `def` cycles (`def loop(x: U64) -> U64 = loop(x)` or mutual recursion).
    check_def_acyclic(ctx)?;

    Ok(())
}

fn validate_struct_unique_fields(st: &StructDecl) -> Result<(), SpecError> {
    if st.fields.is_empty() {
        return Err(SpecError::InvalidDomain {
            span: st.span,
            message: format!("struct '{}' must declare at least one field", st.name.node),
        });
    }
    validate_unique_var_decls(&st.fields)
}

fn validate_enum_unique_variants(en: &EnumDecl) -> Result<(), SpecError> {
    if en.variants.is_empty() {
        return Err(SpecError::InvalidDomain {
            span: en.span,
            message: format!("enum '{}' must declare at least one variant", en.name.node),
        });
    }
    let mut seen = BTreeSet::new();
    for v in &en.variants {
        if !seen.insert(v.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: v.name.span,
                name: v.name.node.clone(),
            });
        }
    }
    Ok(())
}

fn validate_unique_var_decls(vars: &[VarDecl]) -> Result<(), SpecError> {
    let mut seen = BTreeSet::new();
    for v in vars {
        if !seen.insert(v.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: v.name.span,
                name: v.name.node.clone(),
            });
        }
    }
    Ok(())
}

fn validate_extern_port_unique_names(ep: &ExternPortDecl) -> Result<(), SpecError> {
    let mut seen = BTreeSet::new();
    for eff in &ep.effects {
        if !seen.insert(eff.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: eff.name.span,
                name: eff.name.node.clone(),
            });
        }
        validate_unique_var_decls(&eff.params)?;
    }
    for ev in &ep.events {
        if !seen.insert(ev.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: ev.name.span,
                name: ev.name.node.clone(),
            });
        }
        validate_unique_var_decls(&ev.params)?;
    }
    Ok(())
}

fn collect_type_named_refs(ty: &TypeExpr, out: &mut BTreeSet<String>) {
    match ty {
        TypeExpr::Graded { inner, .. } | TypeExpr::Option { inner } | TypeExpr::Dist { inner } => {
            collect_type_named_refs(&inner.node, out);
        }
        TypeExpr::Array { elem, .. } | TypeExpr::Set { elem, .. } | TypeExpr::Chan { elem } => {
            collect_type_named_refs(&elem.node, out);
        }
        TypeExpr::Map { key, val, .. } => {
            collect_type_named_refs(&key.node, out);
            collect_type_named_refs(&val.node, out);
        }
        TypeExpr::Result { ok, err } => {
            collect_type_named_refs(&ok.node, out);
            if let Some(e) = err {
                collect_type_named_refs(&e.node, out);
            }
        }
        TypeExpr::Named(name) => {
            out.insert(name.clone());
        }
        _ => {}
    }
}

fn check_struct_acyclic(ctx: &ExtContext<'_>) -> Result<(), SpecError> {
    // 0 = unvisited, 1 = visiting, 2 = done
    let mut state: BTreeMap<&str, u8> = BTreeMap::new();

    fn dfs<'a>(
        name: &'a str,
        ctx: &'a ExtContext<'a>,
        state: &mut BTreeMap<&'a str, u8>,
    ) -> Result<(), SpecError> {
        state.insert(name, 1);
        if let Some(st) = ctx.structs.get(name) {
            let mut deps = BTreeSet::new();
            for f in &st.fields {
                collect_type_named_refs(&f.ty.node, &mut deps);
            }
            for dep in deps {
                if let Some((dep_key, _)) = ctx.structs.get_key_value(&dep) {
                    match state.get(dep_key.as_str()).copied().unwrap_or(0) {
                        1 => {
                            return Err(SpecError::Type {
                                span: st.span,
                                message: format!(
                                    "cyclic struct definition involving '{}' -> '{}'",
                                    name, dep_key
                                ),
                            });
                        }
                        0 => dfs(dep_key.as_str(), ctx, state)?,
                        _ => {}
                    }
                }
            }
        }
        state.insert(name, 2);
        Ok(())
    }

    for name in ctx.structs.keys() {
        if state.get(name.as_str()).copied().unwrap_or(0) == 0 {
            dfs(name.as_str(), ctx, &mut state)?;
        }
    }
    Ok(())
}

fn collect_expr_call_names(expr: &Expr, out: &mut BTreeSet<String>) {
    if let Expr::Call { name, .. } = expr {
        out.insert(name.node.clone());
    }
    let _ = visit_child_exprs(expr, &mut |child| {
        collect_expr_call_names(&child.node, out);
        Ok(())
    });
}

fn check_def_acyclic(ctx: &ExtContext<'_>) -> Result<(), SpecError> {
    let mut state: BTreeMap<&str, u8> = BTreeMap::new();

    fn dfs<'a>(
        name: &'a str,
        ctx: &'a ExtContext<'a>,
        state: &mut BTreeMap<&'a str, u8>,
    ) -> Result<(), SpecError> {
        state.insert(name, 1);
        if let Some(d) = ctx.defs.get(name) {
            let mut calls = BTreeSet::new();
            collect_expr_call_names(&d.body.node, &mut calls);
            for callee in calls {
                if let Some((callee_key, _)) = ctx.defs.get_key_value(&callee) {
                    match state.get(callee_key.as_str()).copied().unwrap_or(0) {
                        1 => {
                            return Err(SpecError::InvalidDomain {
                                span: d.span,
                                message: format!(
                                    "recursive 'def' cycle detected involving '{}' -> '{}'; 'def' must be acyclic (use 'inductive' for recursive predicates)",
                                    name, callee_key
                                ),
                            });
                        }
                        0 => dfs(callee_key.as_str(), ctx, state)?,
                        _ => {}
                    }
                }
            }
        }
        state.insert(name, 2);
        Ok(())
    }

    for name in ctx.defs.keys() {
        if state.get(name.as_str()).copied().unwrap_or(0) == 0 {
            dfs(name.as_str(), ctx, &mut state)?;
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Scoped Typechecking Environment
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct RelateInfo {
    name: String,
    lhs_ty: Ty,
    rhs_ty: Ty,
}

#[derive(Debug, Clone, Default)]
struct HyperTargetFields {
    fields: BTreeMap<String, Ty>,
}

struct TcEnv<'a> {
    ctx: &'a ExtContext<'a>,
    params: &'a HashMap<String, u64>,
    vars: BTreeMap<String, Ty>,
    states: BTreeMap<String, Ty>,
    /// Allowed effects & events callable as predicates (or emitted via `emit`): name -> param types
    effects: BTreeMap<String, Vec<Ty>>,
    events: BTreeMap<String, Vec<Ty>>,
    /// Machine fields keyed by machine name for `compose` child field accesses (`alias.field` / `alias[r].field`)
    machine_fields: BTreeMap<String, BTreeMap<String, Ty>>,
    /// Active `relate` block signature (enabling `forward`/`encode`/`inverse`/`decode`/self-call)
    relate: Option<RelateInfo>,
    /// Active `hyper` target field environment (for `run1.<field>` / `do(run1, field = val)`)
    hyper_target: Option<HyperTargetFields>,
    /// True inside an `extern port` `assume` clause where external hardware atoms are permitted
    /// (while internal mutable machine `state` fields remain strictly forbidden!).
    in_extern_assume: bool,
    /// Names of internal mutable machine states forbidden inside `assume` clauses.
    forbidden_assume_states: BTreeSet<String>,
    depth: usize,
}

impl<'a> TcEnv<'a> {
    fn new(ctx: &'a ExtContext<'a>, params: &'a HashMap<String, u64>) -> Result<Self, SpecError> {
        let mut env = Self {
            ctx,
            params,
            vars: BTreeMap::new(),
            states: BTreeMap::new(),
            effects: BTreeMap::new(),
            events: BTreeMap::new(),
            machine_fields: BTreeMap::new(),
            relate: None,
            hyper_target: None,
            in_extern_assume: false,
            forbidden_assume_states: BTreeSet::new(),
            depth: 0,
        };
        // Preload top-level and resolved-vocab params, principals, and extern port effects/events.
        for (pname, pty) in &ctx.top_param_types {
            let resolved = resolve_ty(pty, params, ctx)?;
            env.vars.insert(pname.clone(), resolved);
        }
        for (pr_name, &indexed) in &ctx.principals {
            env.vars.insert(pr_name.clone(), Ty::Principal { indexed });
        }
        for ep in ctx.extern_ports.values() {
            env.register_extern_port(ep)?;
        }
        Ok(env)
    }

    fn register_extern_port(&mut self, ep: &ExternPortDecl) -> Result<(), SpecError> {
        for eff in &ep.effects {
            self.register_effect(eff)?;
        }
        for ev in &ep.events {
            self.register_event(ev)?;
        }
        Ok(())
    }

    fn register_effect(&mut self, eff: &EffectDecl) -> Result<(), SpecError> {
        let mut ptys = Vec::with_capacity(eff.params.len());
        for p in &eff.params {
            ptys.push(resolve_ty(&p.ty, self.params, self.ctx)?);
        }
        self.effects.insert(eff.name.node.clone(), ptys);
        Ok(())
    }

    fn register_event(&mut self, ev: &EventDecl) -> Result<(), SpecError> {
        let mut ptys = Vec::with_capacity(ev.params.len());
        for p in &ev.params {
            ptys.push(resolve_ty(&p.ty, self.params, self.ctx)?);
        }
        self.events.insert(ev.name.node.clone(), ptys);
        Ok(())
    }

    fn register_local_params(&mut self, decls: &[ParamDecl]) -> Result<(), SpecError> {
        let mut seen = BTreeSet::new();
        for p in decls {
            if !seen.insert(p.name.node.as_str()) {
                return Err(SpecError::DuplicateIdent {
                    span: p.name.span,
                    name: p.name.node.clone(),
                });
            }
            let pty = resolve_ty(&p.ty, self.params, self.ctx)?;
            let val_ty = self.check_expr(&p.expr)?;
            check_assignable(
                &val_ty,
                &pty,
                p.expr.span,
                &format!("param '{}'", p.name.node),
            )?;
            self.vars.insert(p.name.node.clone(), pty);
        }
        Ok(())
    }

    fn register_states(&mut self, decls: &[StateDecl]) -> Result<(), SpecError> {
        let mut seen = BTreeSet::new();
        for st in decls {
            if !seen.insert(st.name.node.as_str()) {
                return Err(SpecError::DuplicateIdent {
                    span: st.name.span,
                    name: st.name.node.clone(),
                });
            }
            let sty = resolve_ty(&st.ty, self.params, self.ctx)?;
            if let Some(ref init) = st.init {
                let ity = self.check_expr(init)?;
                check_assignable(
                    &ity,
                    &sty,
                    init.span,
                    &format!("initializer for state '{}'", st.name.node),
                )?;
            }
            self.states.insert(st.name.node.clone(), sty.clone());
            self.vars.insert(st.name.node.clone(), sty);
        }
        Ok(())
    }

    fn enter(&mut self, span: Span) -> Result<(), SpecError> {
        if self.depth >= MAX_CHECK_DEPTH {
            return Err(SpecError::Parse {
                span,
                message: format!(
                    "expression typecheck nesting depth exceeds limit ({MAX_CHECK_DEPTH})"
                ),
            });
        }
        self.depth += 1;
        Ok(())
    }

    fn exit(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    fn with_var<T>(
        &mut self,
        name: String,
        ty: Ty,
        f: impl FnOnce(&mut Self) -> Result<T, SpecError>,
    ) -> Result<T, SpecError> {
        let prev = self.vars.insert(name.clone(), ty);
        let res = f(self);
        match prev {
            Some(old) => {
                self.vars.insert(name, old);
            }
            None => {
                self.vars.remove(&name);
            }
        }
        res
    }

    fn lookup_var(&self, name: &str, span: Span) -> Result<Ty, SpecError> {
        if self.in_extern_assume && self.forbidden_assume_states.contains(name) {
            return Err(SpecError::InvalidDomain {
                span,
                message: format!(
                    "'assume' clause cannot reference internal mutable machine state '{name}'"
                ),
            });
        }
        if let Some(ty) = self.vars.get(name) {
            return Ok(ty.clone());
        }
        // Check unambiguous zero-arity enum variants in scope (e.g. `Free`, `VoteA`, `On`, `Off`).
        if let Some(enum_name) = self.ctx.zero_arity_variants.get(name) {
            return Ok(Ty::Enum(enum_name.clone()));
        }
        if self.in_extern_assume {
            // External hardware/MMIO predicate/constant atom inside `extern port` `assume`
            // (e.g. `uart_lsr_tx_empty_bit`, `sv39_tlb_flushes_on_sfence_vma`).
            return Ok(Ty::ExternAtom);
        }
        Err(SpecError::UnboundIdent {
            span,
            name: name.to_string(),
        })
    }

    fn lookup_struct_field(
        &self,
        struct_name: &str,
        field_name: &str,
        span: Span,
    ) -> Result<Ty, SpecError> {
        let Some(st) = self.ctx.structs.get(struct_name) else {
            return Err(SpecError::UnboundIdent {
                span,
                name: struct_name.to_string(),
            });
        };
        let Some(f) = st.fields.iter().find(|f| f.name.node == field_name) else {
            return Err(SpecError::Type {
                span,
                message: format!("struct '{struct_name}' has no field '{field_name}'"),
            });
        };
        resolve_ty(&f.ty, self.params, self.ctx)
    }

    fn lookup_hyper_field(&self, field_name: &str, span: Span) -> Result<Ty, SpecError> {
        if let Some(ref ht) = self.hyper_target {
            if let Some(ty) = ht.fields.get(field_name) {
                return Ok(ty.clone());
            }
            if let Some(rest) = field_name.strip_prefix("old_")
                && let Some(ty) = ht.fields.get(rest)
            {
                return Ok(ty.clone());
            }
        }
        // Standard Core #6 / Core #7 hyperproperty run trace/observability projections.
        match field_name {
            "exogenous"
            | "public_inputs"
            | "public_outputs"
            | "public_state"
            | "declassified"
            | "branch_trace"
            | "mem_trace"
            | "speculative_pc_trace"
            | "cache_line_trace"
            | "cost"
            | "cost_vec" => Ok(Ty::U64),
            _ => Err(SpecError::Type {
                span,
                message: format!("unknown hyperproperty run field '{field_name}'"),
            }),
        }
    }

    fn check_field_on_ty(
        &self,
        base_ty: &Ty,
        field_name: &str,
        span: Span,
    ) -> Result<Ty, SpecError> {
        match base_ty {
            Ty::Struct(sname) => self.lookup_struct_field(sname, field_name, span),
            Ty::HyperRun => self.lookup_hyper_field(field_name, span),
            Ty::MachineInst(mname) => {
                if let Some(fields) = self.machine_fields.get(mname)
                    && let Some(ty) = fields.get(field_name)
                {
                    return Ok(ty.clone());
                }
                Err(SpecError::Type {
                    span,
                    message: format!("child machine '{mname}' has no field '{field_name}'"),
                })
            }
            Ty::ExternAtom => Ok(Ty::ExternAtom),
            other => Err(SpecError::Type {
                span,
                message: format!(
                    "cannot access field '{field_name}' on value of type {}",
                    other.describe()
                ),
            }),
        }
    }

    fn check_index_on_ty(&self, base_ty: &Ty, idx_ty: &Ty, span: Span) -> Result<Ty, SpecError> {
        match base_ty {
            Ty::Array(elem) => {
                if !idx_ty.is_index_type() {
                    return Err(SpecError::Type {
                        span,
                        message: format!(
                            "array index must be integer, found {}",
                            idx_ty.describe()
                        ),
                    });
                }
                Ok((**elem).clone())
            }
            Ty::Bytes => {
                if !idx_ty.is_index_type() {
                    return Err(SpecError::Type {
                        span,
                        message: format!(
                            "Bytes index must be integer, found {}",
                            idx_ty.describe()
                        ),
                    });
                }
                Ok(Ty::U8)
            }
            Ty::Map(k, v) => {
                check_assignable(idx_ty, k, span, "map index")?;
                Ok((**v).clone())
            }
            Ty::Principal { indexed: true } => {
                if !idx_ty.is_index_type() {
                    return Err(SpecError::Type {
                        span,
                        message: format!(
                            "principal replica index must be integer, found {}",
                            idx_ty.describe()
                        ),
                    });
                }
                Ok(Ty::Principal { indexed: false })
            }
            Ty::MachineInst(mname) => {
                if !idx_ty.is_index_type() {
                    return Err(SpecError::Type {
                        span,
                        message: format!(
                            "replicated child index must be integer, found {}",
                            idx_ty.describe()
                        ),
                    });
                }
                Ok(Ty::MachineInst(mname.clone()))
            }
            Ty::ExternAtom => Ok(Ty::ExternAtom),
            other => Err(SpecError::Type {
                span,
                message: format!("cannot index into value of type {}", other.describe()),
            }),
        }
    }

    fn check_expr(&mut self, expr: &Spanned<Expr>) -> Result<Ty, SpecError> {
        self.enter(expr.span)?;
        let res = self.check_expr_inner(expr);
        self.exit();
        res
    }

    fn check_expr_inner(&mut self, expr: &Spanned<Expr>) -> Result<Ty, SpecError> {
        match &expr.node {
            Expr::Int(_) => Ok(Ty::IntLit),
            Expr::Bool(_) => Ok(Ty::Bool),
            Expr::Unit => Ok(Ty::Unit),
            Expr::Var(v) => self.lookup_var(v, expr.span),
            Expr::FieldAccess { alias, field } => {
                let base_ty = self.lookup_var(&alias.node, alias.span)?;
                self.check_field_on_ty(&base_ty, &field.node, field.span)
            }
            Expr::Index { array, index } => {
                let base_ty = self.lookup_var(&array.node, array.span)?;
                let idx_ty = self.check_expr(index)?;
                self.check_index_on_ty(&base_ty, &idx_ty, expr.span)
            }
            Expr::FieldIndex {
                alias,
                field,
                index,
            } => {
                let base_ty = self.lookup_var(&alias.node, alias.span)?;
                let f_ty = self.check_field_on_ty(&base_ty, &field.node, field.span)?;
                let idx_ty = self.check_expr(index)?;
                self.check_index_on_ty(&f_ty, &idx_ty, expr.span)
            }
            Expr::PostfixField { base, field } => {
                let base_ty = self.check_expr(base)?;
                self.check_field_on_ty(&base_ty, &field.node, field.span)
            }
            Expr::PostfixIndex { base, index } => {
                let base_ty = self.check_expr(base)?;
                let idx_ty = self.check_expr(index)?;
                self.check_index_on_ty(&base_ty, &idx_ty, expr.span)
            }
            Expr::Len(a) => {
                let ty = self.lookup_var(&a.node, a.span)?;
                check_len_operand(&ty, a.span)?;
                Ok(Ty::U64)
            }
            Expr::LenExpr(inner) => {
                let ty = self.check_expr(inner)?;
                check_len_operand(&ty, inner.span)?;
                Ok(Ty::U64)
            }
            Expr::OldVar(v) => self.lookup_state_or_var(&v.node, v.span),
            Expr::OldField { alias, field } => {
                let base_ty = self.lookup_state_or_var(&alias.node, alias.span)?;
                self.check_field_on_ty(&base_ty, &field.node, field.span)
            }
            Expr::OldIndex { array, index } => {
                let base_ty = self.lookup_state_or_var(&array.node, array.span)?;
                let idx_ty = self.check_expr(index)?;
                self.check_index_on_ty(&base_ty, &idx_ty, expr.span)
            }
            Expr::OldFieldIndex {
                alias,
                field,
                index,
            } => {
                let base_ty = self.lookup_state_or_var(&alias.node, alias.span)?;
                let f_ty = self.check_field_on_ty(&base_ty, &field.node, field.span)?;
                let idx_ty = self.check_expr(index)?;
                self.check_index_on_ty(&f_ty, &idx_ty, expr.span)
            }
            Expr::OldExpr(inner) => self.check_expr(inner),
            Expr::Bit { target, index } => {
                let t = self.check_expr(target)?;
                let i = self.check_expr(index)?;
                if !matches!(
                    t,
                    Ty::Bitset(_) | Ty::U64 | Ty::U8 | Ty::IntLit | Ty::ExternAtom
                ) {
                    return Err(SpecError::Type {
                        span: target.span,
                        message: format!(
                            "bit(...) target must be Bitset/U64/U8, found {}",
                            t.describe()
                        ),
                    });
                }
                if !i.is_index_type() {
                    return Err(SpecError::Type {
                        span: index.span,
                        message: format!("bit(...) index must be integer, found {}", i.describe()),
                    });
                }
                Ok(Ty::Bool)
            }
            Expr::SetBit { target, index } | Expr::ClearBit { target, index } => {
                let t = self.check_expr(target)?;
                let i = self.check_expr(index)?;
                if !matches!(
                    t,
                    Ty::Bitset(_) | Ty::U64 | Ty::U8 | Ty::IntLit | Ty::ExternAtom
                ) {
                    return Err(SpecError::Type {
                        span: target.span,
                        message: format!(
                            "set_bit/clear_bit target must be Bitset/U64/U8, found {}",
                            t.describe()
                        ),
                    });
                }
                if !i.is_index_type() {
                    return Err(SpecError::Type {
                        span: index.span,
                        message: format!(
                            "set_bit/clear_bit index must be integer, found {}",
                            i.describe()
                        ),
                    });
                }
                Ok(t)
            }
            Expr::Popcount(inner) => {
                let t = self.check_expr(inner)?;
                if !matches!(
                    t,
                    Ty::Bitset(_) | Ty::U64 | Ty::U8 | Ty::IntLit | Ty::ExternAtom
                ) {
                    return Err(SpecError::Type {
                        span: inner.span,
                        message: format!(
                            "popcount(...) requires Bitset/U64/U8, found {}",
                            t.describe()
                        ),
                    });
                }
                Ok(Ty::U64)
            }
            Expr::Log2(inner) => {
                let t = self.check_expr(inner)?;
                if !t.is_unsigned_or_int() {
                    return Err(SpecError::Type {
                        span: inner.span,
                        message: format!(
                            "log2(...) requires unsigned integer, found {}",
                            t.describe()
                        ),
                    });
                }
                Ok(Ty::U64)
            }
            Expr::Min { lhs, rhs } | Expr::Max { lhs, rhs } => {
                let lt = self.check_expr(lhs)?;
                let rt = self.check_expr(rhs)?;
                check_ordered_pair(&lt, &rt, expr.span, "min/max")
            }
            Expr::Sum(a) => {
                let ty = self.lookup_var(&a.node, a.span)?;
                check_sum_collection(&ty, a.span)
            }
            Expr::SumField { alias, field } => {
                let base_ty = self.lookup_var(&alias.node, alias.span)?;
                let f_ty = self.check_field_on_ty(&base_ty, &field.node, field.span)?;
                check_sum_collection(&f_ty, field.span)
            }
            Expr::SumExpr(inner) => {
                let ty = self.check_expr(inner)?;
                check_sum_collection(&ty, inner.span)
            }
            Expr::SumRange { var, lo, hi, body } => {
                let lo_t = self.check_expr(lo)?;
                let hi_t = self.check_expr(hi)?;
                if !lo_t.is_index_type() || !hi_t.is_index_type() {
                    return Err(SpecError::Type {
                        span: expr.span,
                        message: format!(
                            "sum range bounds must be integers, found {}..{}",
                            lo_t.describe(),
                            hi_t.describe()
                        ),
                    });
                }
                let body_t = self.with_var(var.node.clone(), Ty::U64, |e| e.check_expr(body))?;
                match body_t {
                    Ty::U8 => Ok(Ty::U64),
                    Ty::U64
                    | Ty::I64
                    | Ty::Fixed(_)
                    | Ty::FixedAny
                    | Ty::Rat
                    | Ty::Real
                    | Ty::IntLit
                    | Ty::NegIntLit
                    | Ty::NonNegInt
                    | Ty::RatOrInt
                    | Ty::ExternAtom => Ok(body_t),
                    other => Err(SpecError::Type {
                        span: body.span,
                        message: format!("sum body must be numeric, found {}", other.describe()),
                    }),
                }
            }
            Expr::Count { var, lo, hi, body } => {
                let lo_t = self.check_expr(lo)?;
                let hi_t = self.check_expr(hi)?;
                if !lo_t.is_index_type() || !hi_t.is_index_type() {
                    return Err(SpecError::Type {
                        span: expr.span,
                        message: format!(
                            "count range bounds must be integers, found {}..{}",
                            lo_t.describe(),
                            hi_t.describe()
                        ),
                    });
                }
                let body_t = self.with_var(var.node.clone(), Ty::U64, |e| e.check_expr(body))?;
                if !body_t.is_bool_like() {
                    return Err(SpecError::Type {
                        span: body.span,
                        message: format!(
                            "count predicate must have type Bool, found {}",
                            body_t.describe()
                        ),
                    });
                }
                Ok(Ty::U64)
            }
            Expr::Forall { var, lo, hi, body } | Expr::Exists { var, lo, hi, body } => {
                let lo_t = self.check_expr(lo)?;
                let hi_t = self.check_expr(hi)?;
                if !lo_t.is_index_type() || !hi_t.is_index_type() {
                    return Err(SpecError::Type {
                        span: expr.span,
                        message: format!(
                            "quantifier range bounds must be integers, found {}..{}",
                            lo_t.describe(),
                            hi_t.describe()
                        ),
                    });
                }
                let body_t = self.with_var(var.node.clone(), Ty::U64, |e| e.check_expr(body))?;
                if !body_t.is_bool_like() {
                    return Err(SpecError::Type {
                        span: body.span,
                        message: format!(
                            "quantifier body must have type Bool, found {}",
                            body_t.describe()
                        ),
                    });
                }
                Ok(Ty::Bool)
            }
            Expr::ForallTyped { binders, body } | Expr::ExistsTyped { binders, body } => {
                let mut saved: Vec<(String, Option<Ty>)> = Vec::with_capacity(binders.len());
                let mut seen = BTreeSet::new();
                for (bname, bty) in binders {
                    if !seen.insert(bname.node.as_str()) {
                        return Err(SpecError::DuplicateIdent {
                            span: bname.span,
                            name: bname.node.clone(),
                        });
                    }
                    let resolved = resolve_ty(bty, self.params, self.ctx)?;
                    let prev = self.vars.insert(bname.node.clone(), resolved);
                    saved.push((bname.node.clone(), prev));
                }
                let body_res = self.check_expr(body);
                for (bname, prev) in saved.into_iter().rev() {
                    match prev {
                        Some(old) => {
                            self.vars.insert(bname, old);
                        }
                        None => {
                            self.vars.remove(&bname);
                        }
                    }
                }
                let body_t = body_res?;
                if !body_t.is_bool_like() {
                    return Err(SpecError::Type {
                        span: body.span,
                        message: format!(
                            "typed quantifier body must have type Bool, found {}",
                            body_t.describe()
                        ),
                    });
                }
                Ok(Ty::Bool)
            }
            Expr::Not(inner) => {
                let t = self.check_expr(inner)?;
                if !t.is_bool_like() {
                    return Err(SpecError::Type {
                        span: expr.span,
                        message: format!("logical '!' requires Bool, found {}", t.describe()),
                    });
                }
                Ok(Ty::Bool)
            }
            Expr::Neg(inner) => {
                let t = self.check_expr(inner)?;
                match t {
                    Ty::IntLit => Ok(Ty::NegIntLit),
                    Ty::NegIntLit | Ty::I64 | Ty::NonNegInt => Ok(Ty::I64),
                    Ty::Fixed(s) => Ok(Ty::Fixed(s)),
                    Ty::FixedAny => Ok(Ty::FixedAny),
                    Ty::Rat => Ok(Ty::Rat),
                    Ty::Real => Ok(Ty::Real),
                    Ty::RatOrInt => Ok(Ty::RatOrInt),
                    Ty::ExternAtom => Ok(Ty::ExternAtom),
                    other => Err(SpecError::Type {
                        span: expr.span,
                        message: format!(
                            "unary '-' requires signed numeric type, found {}",
                            other.describe()
                        ),
                    }),
                }
            }
            Expr::BitNot(inner) => {
                let t = self.check_expr(inner)?;
                match t {
                    Ty::U64 | Ty::U8 | Ty::Bitset(_) | Ty::IntLit | Ty::ExternAtom => Ok(t),
                    other => Err(SpecError::Type {
                        span: expr.span,
                        message: format!(
                            "bitwise '~' requires U64/U8/Bitset, found {}",
                            other.describe()
                        ),
                    }),
                }
            }
            Expr::Ite {
                cond,
                then_branch,
                else_branch,
            } => {
                let ct = self.check_expr(cond)?;
                if !ct.is_bool_like() {
                    return Err(SpecError::Type {
                        span: cond.span,
                        message: format!(
                            "'if' condition must have type Bool, found {}",
                            ct.describe()
                        ),
                    });
                }
                let tt = self.check_expr(then_branch)?;
                let et = self.check_expr(else_branch)?;
                unify_types(&tt, &et).ok_or_else(|| SpecError::Type {
                    span: expr.span,
                    message: format!(
                        "'if' branches have incompatible types: {} vs {}",
                        tt.describe(),
                        et.describe()
                    ),
                })
            }
            Expr::Let { var, value, body } => {
                let vt = self.check_expr(value)?;
                self.with_var(var.node.clone(), vt, |e| e.check_expr(body))
            }
            Expr::Binary { op, lhs, rhs } => {
                let lt = self.check_expr(lhs)?;
                let rt = self.check_expr(rhs)?;
                check_binary_op(*op, &lt, &rt, expr.span)
            }
            Expr::ArrayLit(elems) => {
                if elems.is_empty() {
                    return Ok(Ty::Array(Box::new(Ty::IntLit)));
                }
                let mut elem_ty = self.check_expr(&elems[0])?;
                for e in &elems[1..] {
                    let et = self.check_expr(e)?;
                    elem_ty = unify_types(&elem_ty, &et).ok_or_else(|| SpecError::Type {
                        span: e.span,
                        message: format!(
                            "array literal element type mismatch: {} vs {}",
                            elem_ty.describe(),
                            et.describe()
                        ),
                    })?;
                }
                Ok(Ty::Array(Box::new(elem_ty)))
            }
            Expr::StructLit { name, fields } => {
                let Some(st) = self.ctx.structs.get(&name.node) else {
                    return Err(SpecError::UnboundIdent {
                        span: name.span,
                        name: name.node.clone(),
                    });
                };
                let mut expected: BTreeMap<&str, Ty> = BTreeMap::new();
                for f in &st.fields {
                    expected.insert(
                        f.name.node.as_str(),
                        resolve_ty(&f.ty, self.params, self.ctx)?,
                    );
                }
                let mut seen = BTreeSet::new();
                for (fname, fval) in fields {
                    if !seen.insert(fname.node.as_str()) {
                        return Err(SpecError::DuplicateIdent {
                            span: fname.span,
                            name: fname.node.clone(),
                        });
                    }
                    let Some(exp_ty) = expected.get(fname.node.as_str()) else {
                        return Err(SpecError::Type {
                            span: fname.span,
                            message: format!(
                                "struct '{}' has no field '{}'",
                                name.node, fname.node
                            ),
                        });
                    };
                    let act_ty = self.check_expr(fval)?;
                    check_assignable(
                        &act_ty,
                        exp_ty,
                        fval.span,
                        &format!("field '{}.{}'", name.node, fname.node),
                    )?;
                }
                for f in &st.fields {
                    if !seen.contains(f.name.node.as_str()) {
                        return Err(SpecError::Type {
                            span: expr.span,
                            message: format!(
                                "struct literal '{}' is missing required field '{}'",
                                name.node, f.name.node
                            ),
                        });
                    }
                }
                Ok(Ty::Struct(name.node.clone()))
            }
            Expr::EnumVariant {
                enum_name,
                variant,
                args,
            } => {
                let Some(en) = self.ctx.enums.get(&enum_name.node) else {
                    return Err(SpecError::UnboundIdent {
                        span: enum_name.span,
                        name: enum_name.node.clone(),
                    });
                };
                let Some(v) = en.variants.iter().find(|v| v.name.node == variant.node) else {
                    return Err(SpecError::Type {
                        span: variant.span,
                        message: format!(
                            "enum '{}' has no variant '{}'",
                            enum_name.node, variant.node
                        ),
                    });
                };
                if args.len() != v.payload_types.len() {
                    return Err(SpecError::Type {
                        span: expr.span,
                        message: format!(
                            "enum variant '{}::{}' expects {} argument(s), found {}",
                            enum_name.node,
                            variant.node,
                            v.payload_types.len(),
                            args.len()
                        ),
                    });
                }
                for (a, pty) in args.iter().zip(v.payload_types.iter()) {
                    let act = self.check_expr(a)?;
                    let exp = resolve_ty(pty, self.params, self.ctx)?;
                    check_assignable(
                        &act,
                        &exp,
                        a.span,
                        &format!(
                            "enum variant '{}::{}' argument",
                            enum_name.node, variant.node
                        ),
                    )?;
                }
                Ok(Ty::Enum(enum_name.node.clone()))
            }
            Expr::Call { name, args } => self.check_call(name, args, expr.span),
            Expr::NewChan(ty) => Ok(Ty::Chan(Box::new(resolve_ty(ty, self.params, self.ctx)?))),
            Expr::Prob(inner) => {
                let t = self.check_expr(inner)?;
                if !t.is_bool_like() {
                    return Err(SpecError::Type {
                        span: inner.span,
                        message: format!("prob(...) requires Bool event, found {}", t.describe()),
                    });
                }
                Ok(Ty::Rat)
            }
            Expr::Expected(inner) => {
                let t = self.check_expr(inner)?;
                match t {
                    Ty::Rat
                    | Ty::Real
                    | Ty::U64
                    | Ty::I64
                    | Ty::Fixed(_)
                    | Ty::FixedAny
                    | Ty::IntLit
                    | Ty::RatOrInt => Ok(Ty::Rat),
                    other => Err(SpecError::Type {
                        span: inner.span,
                        message: format!(
                            "expected(...) requires numeric expression, found {}",
                            other.describe()
                        ),
                    }),
                }
            }
            Expr::DistOver { target, over } => {
                let tt = self.check_expr(target)?;
                for o in over {
                    let _ = self.check_expr(o)?;
                }
                Ok(Ty::Dist(Box::new(tt)))
            }
            Expr::DoIntervene { run, var, value } => {
                let val_ty = self.check_expr(value)?;
                if let Some(r) = run {
                    let rt = self.lookup_var(&r.node, r.span)?;
                    if rt != Ty::HyperRun {
                        return Err(SpecError::Type {
                            span: r.span,
                            message: format!(
                                "do(run, ...) first argument must be a hyperproperty run, found {}",
                                rt.describe()
                            ),
                        });
                    }
                    let field_ty = self.lookup_hyper_field(&var.node, var.span)?;
                    check_assignable(
                        &val_ty,
                        &field_ty,
                        value.span,
                        &format!("do({}, {} = ...)", r.node, var.node),
                    )?;
                    Ok(Ty::HyperRun)
                } else {
                    let var_ty = self.lookup_var(&var.node, var.span)?;
                    check_assignable(
                        &val_ty,
                        &var_ty,
                        value.span,
                        &format!("do({} = ...)", var.node),
                    )?;
                    Ok(Ty::Bool)
                }
            }
            Expr::HappensBefore { first, second } => {
                let _ = self.check_expr(first)?;
                let _ = self.check_expr(second)?;
                Ok(Ty::Bool)
            }
            Expr::Always(inner) | Expr::Eventually(inner) => {
                let t = self.check_expr(inner)?;
                if !t.is_bool_like() {
                    return Err(SpecError::Type {
                        span: inner.span,
                        message: format!(
                            "temporal operator requires Bool predicate, found {}",
                            t.describe()
                        ),
                    });
                }
                Ok(Ty::Bool)
            }
            Expr::Until { lhs, rhs } => {
                let lt = self.check_expr(lhs)?;
                let rt = self.check_expr(rhs)?;
                if !lt.is_bool_like() || !rt.is_bool_like() {
                    return Err(SpecError::Type {
                        span: expr.span,
                        message: "until(lhs, rhs) requires Bool predicates".to_string(),
                    });
                }
                Ok(Ty::Bool)
            }
            Expr::Fair(inner) => {
                let _ = self.check_expr(inner)?;
                Ok(Ty::Bool)
            }
            Expr::Knows { principal, pred } => {
                let pt = self.lookup_var(&principal.node, principal.span)?;
                if !matches!(pt, Ty::Principal { .. } | Ty::ExternAtom) {
                    return Err(SpecError::Type {
                        span: principal.span,
                        message: format!(
                            "knows(...) first argument must be a declared principal, found {}",
                            pt.describe()
                        ),
                    });
                }
                let bt = self.check_expr(pred)?;
                if !bt.is_bool_like() {
                    return Err(SpecError::Type {
                        span: pred.span,
                        message: format!(
                            "knows(...) predicate must have type Bool, found {}",
                            bt.describe()
                        ),
                    });
                }
                Ok(Ty::Bool)
            }
            Expr::CommonKnowledge(inner) => {
                let t = self.check_expr(inner)?;
                if !t.is_bool_like() {
                    return Err(SpecError::Type {
                        span: inner.span,
                        message: format!(
                            "common_knowledge(...) requires Bool, found {}",
                            t.describe()
                        ),
                    });
                }
                Ok(Ty::Bool)
            }
            Expr::FrameOwns(inner) => {
                let _ = self.check_expr(inner)?;
                Ok(Ty::FramePred)
            }
            Expr::FrameRegion { base, len } => {
                let bt = self.check_expr(base)?;
                let lt = self.check_expr(len)?;
                if !bt.is_index_type() || !lt.is_index_type() {
                    return Err(SpecError::Type {
                        span: expr.span,
                        message: "region(base, len) requires integer base and length".to_string(),
                    });
                }
                Ok(Ty::FramePred)
            }
            Expr::FrameEmp => Ok(Ty::FramePred),
            Expr::FrameDisjoint { lhs, rhs } => {
                let lt = self.check_expr(lhs)?;
                let rt = self.check_expr(rhs)?;
                if !matches!(lt, Ty::Region | Ty::FramePred | Ty::ExternAtom)
                    || !matches!(rt, Ty::Region | Ty::FramePred | Ty::ExternAtom)
                {
                    return Err(SpecError::Type {
                        span: expr.span,
                        message: format!(
                            "disjoint(...) requires Region/FramePred operands, found {} and {}",
                            lt.describe(),
                            rt.describe()
                        ),
                    });
                }
                Ok(Ty::FramePred)
            }
        }
    }

    fn lookup_state_or_var(&self, name: &str, span: Span) -> Result<Ty, SpecError> {
        if let Some(ty) = self.states.get(name) {
            return Ok(ty.clone());
        }
        self.lookup_var(name, span)
    }

    fn check_call(
        &mut self,
        name: &Spanned<String>,
        args: &[Spanned<Expr>],
        span: Span,
    ) -> Result<Ty, SpecError> {
        let fname = name.node.as_str();

        // 1. User-defined `def` (check FIRST so user defs shadow nothing ambiguous and are strictly arity/type checked).
        if let Some(def_decl) = self.ctx.defs.get(fname) {
            if args.len() != def_decl.params.len() {
                return Err(SpecError::Type {
                    span,
                    message: format!(
                        "def '{fname}' expects {} argument(s), found {}",
                        def_decl.params.len(),
                        args.len()
                    ),
                });
            }
            for (arg, param) in args.iter().zip(def_decl.params.iter()) {
                let act = self.check_expr(arg)?;
                let exp = resolve_ty(&param.ty, self.params, self.ctx)?;
                check_assignable(
                    &act,
                    &exp,
                    arg.span,
                    &format!("argument '{}' to '{fname}'", param.name.node),
                )?;
            }
            return resolve_ty(&def_decl.ret_ty, self.params, self.ctx);
        }

        // 2. User-defined `inductive` predicate.
        if let Some(ind_decl) = self.ctx.inductives.get(fname) {
            if args.len() != ind_decl.params.len() {
                return Err(SpecError::Type {
                    span,
                    message: format!(
                        "inductive '{fname}' expects {} argument(s), found {}",
                        ind_decl.params.len(),
                        args.len()
                    ),
                });
            }
            for (arg, param) in args.iter().zip(ind_decl.params.iter()) {
                let act = self.check_expr(arg)?;
                let exp = resolve_ty(&param.ty, self.params, self.ctx)?;
                check_assignable(
                    &act,
                    &exp,
                    arg.span,
                    &format!("argument '{}' to '{fname}'", param.name.node),
                )?;
            }
            return Ok(Ty::Bool);
        }

        // 3. Declared effect or event called as a trace predicate (e.g. `pg_commit(tx)`, `rmq_ack(tx)`).
        if let Some(ptys) = self
            .effects
            .get(fname)
            .cloned()
            .or_else(|| self.events.get(fname).cloned())
        {
            if args.len() != ptys.len() {
                return Err(SpecError::Type {
                    span,
                    message: format!(
                        "effect/event '{fname}' expects {} argument(s), found {}",
                        ptys.len(),
                        args.len()
                    ),
                });
            }
            for (arg, exp) in args.iter().zip(ptys.iter()) {
                let act = self.check_expr(arg)?;
                check_assignable(&act, exp, arg.span, &format!("argument to '{fname}'"))?;
            }
            return Ok(Ty::Bool);
        }

        // 4. Active `relate` directional functions (`forward`/`encode`, `inverse`/`decode`, self-relation).
        if let Some(rel) = self.relate.clone() {
            if fname == "forward" || fname == "encode" {
                check_arity(fname, args, 1, span)?;
                let at = self.check_expr(&args[0])?;
                check_assignable(&at, &rel.lhs_ty, args[0].span, fname)?;
                return Ok(rel.rhs_ty);
            }
            if fname == "inverse" || fname == "decode" {
                check_arity(fname, args, 1, span)?;
                let at = self.check_expr(&args[0])?;
                check_assignable(&at, &rel.rhs_ty, args[0].span, fname)?;
                return Ok(rel.lhs_ty);
            }
            if fname == rel.name {
                check_arity(fname, args, 2, span)?;
                let a0 = self.check_expr(&args[0])?;
                let a1 = self.check_expr(&args[1])?;
                check_assignable(&a0, &rel.lhs_ty, args[0].span, fname)?;
                check_assignable(&a1, &rel.rhs_ty, args[1].span, fname)?;
                return Ok(Ty::Bool);
            }
        }

        // 5. Standard Wrela built-in pure functions (`wrela/GRAMMAR.md` §4.1).
        match fname {
            "fixed_raw" => {
                check_arity(fname, args, 1, span)?;
                let at = self.check_expr(&args[0])?;
                if !at.is_integer_scalar() {
                    return Err(SpecError::Type {
                        span: args[0].span,
                        message: format!(
                            "fixed_raw(...) requires an integer raw numerator, found {}",
                            at.describe()
                        ),
                    });
                }
                Ok(Ty::FixedAny)
            }
            "to_real" => {
                check_arity(fname, args, 1, span)?;
                let at = self.check_expr(&args[0])?;
                if matches!(
                    at,
                    Ty::Fixed(_)
                        | Ty::FixedAny
                        | Ty::Rat
                        | Ty::Real
                        | Ty::I64
                        | Ty::U64
                        | Ty::U8
                        | Ty::IntLit
                        | Ty::NegIntLit
                        | Ty::NonNegInt
                        | Ty::RatOrInt
                ) {
                    Ok(Ty::Real)
                } else {
                    Err(SpecError::Type {
                        span: args[0].span,
                        message: format!(
                            "to_real(...) requires numeric/Fixed<S> argument, found {}",
                            at.describe()
                        ),
                    })
                }
            }
            "to_i64" => {
                check_arity(fname, args, 1, span)?;
                let at = self.check_expr(&args[0])?;
                if matches!(
                    at,
                    Ty::Fixed(_)
                        | Ty::FixedAny
                        | Ty::I64
                        | Ty::U64
                        | Ty::U8
                        | Ty::IntLit
                        | Ty::NegIntLit
                        | Ty::NonNegInt
                ) {
                    Ok(Ty::I64)
                } else {
                    Err(SpecError::Type {
                        span: args[0].span,
                        message: format!(
                            "to_i64(...) requires Fixed<S> or integer argument, found {}",
                            at.describe()
                        ),
                    })
                }
            }
            "abs" => {
                check_arity(fname, args, 1, span)?;
                let at = self.check_expr(&args[0])?;
                match at {
                    Ty::I64 => Ok(Ty::NonNegInt),
                    Ty::NegIntLit | Ty::IntLit => Ok(Ty::IntLit),
                    Ty::NonNegInt => Ok(Ty::NonNegInt),
                    Ty::U64 => Ok(Ty::U64),
                    Ty::U8 => Ok(Ty::U8),
                    Ty::Fixed(s) => Ok(Ty::Fixed(s)),
                    Ty::FixedAny => Ok(Ty::FixedAny),
                    Ty::Rat => Ok(Ty::Rat),
                    Ty::Real => Ok(Ty::Real),
                    Ty::RatOrInt => Ok(Ty::RatOrInt),
                    other => Err(SpecError::Type {
                        span: args[0].span,
                        message: format!(
                            "abs(...) requires numeric argument, found {}",
                            other.describe()
                        ),
                    }),
                }
            }
            "clamp" => {
                check_arity(fname, args, 3, span)?;
                let x = self.check_expr(&args[0])?;
                let lo = self.check_expr(&args[1])?;
                let hi = self.check_expr(&args[2])?;
                let u1 = check_ordered_pair(&x, &lo, span, "clamp")?;
                check_ordered_pair(&u1, &hi, span, "clamp")
            }
            "pow_mod" => {
                check_arity(fname, args, 3, span)?;
                for a in args {
                    let t = self.check_expr(a)?;
                    if !t.is_unsigned_or_int() {
                        return Err(SpecError::Type {
                            span: a.span,
                            message: format!(
                                "pow_mod(...) requires unsigned integers, found {}",
                                t.describe()
                            ),
                        });
                    }
                }
                Ok(Ty::U64)
            }
            "mask_index" => {
                check_arity(fname, args, 2, span)?;
                for a in args {
                    let t = self.check_expr(a)?;
                    if !t.is_unsigned_or_int() {
                        return Err(SpecError::Type {
                            span: a.span,
                            message: format!(
                                "mask_index(...) requires unsigned integers, found {}",
                                t.describe()
                            ),
                        });
                    }
                }
                Ok(Ty::U64)
            }
            "argmax" | "argmin" => {
                check_arity(fname, args, 1, span)?;
                let t = self.check_expr(&args[0])?;
                match t {
                    Ty::Map(k, _) => Ok(*k),
                    Ty::Array(_) | Ty::Bytes => Ok(Ty::U64),
                    other => Err(SpecError::Type {
                        span: args[0].span,
                        message: format!(
                            "{fname}(...) requires Map or Array, found {}",
                            other.describe()
                        ),
                    }),
                }
            }
            "has_key" => {
                check_arity(fname, args, 2, span)?;
                let mt = self.check_expr(&args[0])?;
                let kt = self.check_expr(&args[1])?;
                match mt {
                    Ty::Map(k, _) | Ty::Set(k) => {
                        check_assignable(&kt, &k, args[1].span, "has_key key")?;
                        Ok(Ty::Bool)
                    }
                    other => Err(SpecError::Type {
                        span: args[0].span,
                        message: format!(
                            "has_key(...) requires Map or Set, found {}",
                            other.describe()
                        ),
                    }),
                }
            }
            "bag_count" => {
                check_arity(fname, args, 2, span)?;
                let bt = self.check_expr(&args[0])?;
                let st = self.check_expr(&args[1])?;
                match bt {
                    Ty::Bag(species) => {
                        check_assignable(
                            &st,
                            &Ty::Enum(species),
                            args[1].span,
                            "bag_count species",
                        )?;
                        Ok(Ty::U64)
                    }
                    other => Err(SpecError::Type {
                        span: args[0].span,
                        message: format!(
                            "bag_count(...) requires Bag<S>, found {}",
                            other.describe()
                        ),
                    }),
                }
            }
            "bag_size" => {
                check_arity(fname, args, 1, span)?;
                let bt = self.check_expr(&args[0])?;
                if !matches!(bt, Ty::Bag(_) | Ty::BagAny) {
                    return Err(SpecError::Type {
                        span: args[0].span,
                        message: format!("bag_size(...) requires Bag<S>, found {}", bt.describe()),
                    });
                }
                Ok(Ty::U64)
            }
            "bag_from_counts" => {
                if args.is_empty() {
                    return Err(SpecError::Type {
                        span,
                        message: "bag_from_counts(...) requires at least one count".to_string(),
                    });
                }
                for a in args {
                    let t = self.check_expr(a)?;
                    if !t.is_unsigned_or_int() {
                        return Err(SpecError::Type {
                            span: a.span,
                            message: format!(
                                "bag_from_counts(...) requires integer counts, found {}",
                                t.describe()
                            ),
                        });
                    }
                }
                Ok(Ty::BagAny)
            }
            "crn_step" => {
                check_arity(fname, args, 2, span)?;
                let bt = self.check_expr(&args[0])?;
                let rt = self.check_expr(&args[1])?;
                if !matches!(bt, Ty::Bag(_) | Ty::BagAny) {
                    return Err(SpecError::Type {
                        span: args[0].span,
                        message: format!(
                            "crn_step(...) first argument must be Bag<S>, found {}",
                            bt.describe()
                        ),
                    });
                }
                check_assignable(&rt, &Ty::Entropy, args[1].span, "crn_step entropy")?;
                Ok(bt)
            }
            "tv_distance" | "kl_divergence" => {
                check_arity(fname, args, 2, span)?;
                let d1 = self.check_expr(&args[0])?;
                let d2 = self.check_expr(&args[1])?;
                if !matches!(d1, Ty::Dist(_)) || !matches!(d2, Ty::Dist(_)) {
                    return Err(SpecError::Type {
                        span,
                        message: format!("{fname}(...) requires Dist<T> arguments"),
                    });
                }
                Ok(Ty::Rat)
            }
            "sample_u64" => {
                check_arity(fname, args, 2, span)?;
                let e = self.check_expr(&args[0])?;
                let i = self.check_expr(&args[1])?;
                check_assignable(&e, &Ty::Entropy, args[0].span, "sample_u64 entropy")?;
                if !i.is_index_type() {
                    return Err(SpecError::Type {
                        span: args[1].span,
                        message: "sample_u64 index must be integer".to_string(),
                    });
                }
                Ok(Ty::U64)
            }
            "sample_range" => {
                check_arity(fname, args, 4, span)?;
                let e = self.check_expr(&args[0])?;
                check_assignable(&e, &Ty::Entropy, args[0].span, "sample_range entropy")?;
                for a in &args[1..] {
                    let t = self.check_expr(a)?;
                    if !t.is_index_type() {
                        return Err(SpecError::Type {
                            span: a.span,
                            message: "sample_range bounds must be integer".to_string(),
                        });
                    }
                }
                Ok(Ty::U64)
            }
            "attest" => {
                check_arity(fname, args, 1, span)?;
                let n = self.check_expr(&args[0])?;
                if !n.is_unsigned_or_int() {
                    return Err(SpecError::Type {
                        span: args[0].span,
                        message: format!(
                            "attest(nonce) requires U64 nonce, found {}",
                            n.describe()
                        ),
                    });
                }
                if self.ctx.structs.contains_key("AttestReport") {
                    Ok(Ty::Struct("AttestReport".to_string()))
                } else {
                    Ok(Ty::U64)
                }
            }
            "mem_range" => {
                check_arity(fname, args, 2, span)?;
                for a in args {
                    let t = self.check_expr(a)?;
                    if !t.is_index_type() {
                        return Err(SpecError::Type {
                            span: a.span,
                            message: format!(
                                "mem_range(...) requires integer arguments, found {}",
                                t.describe()
                            ),
                        });
                    }
                }
                Ok(Ty::Region)
            }
            "measure_q0" | "measure_q1" => {
                check_arity(fname, args, 1, span)?;
                let qt = self.check_expr(&args[0])?;
                if !matches!(qt, Ty::Struct(_)) {
                    return Err(SpecError::Type {
                        span: args[0].span,
                        message: format!(
                            "{fname}(...) requires a quantum register struct, found {}",
                            qt.describe()
                        ),
                    });
                }
                Ok(Ty::U64)
            }
            "quote" => {
                check_arity(fname, args, 1, span)?;
                if !matches!(args[0].node, Expr::Var(_)) {
                    return Err(SpecError::Type {
                        span: args[0].span,
                        message: "quote(...) requires a specification identifier".to_string(),
                    });
                }
                Ok(Ty::Spec(None))
            }
            "spec_behavior_id" => {
                check_arity(fname, args, 1, span)?;
                let st = self.check_expr(&args[0])?;
                if !matches!(st, Ty::Spec(_)) {
                    return Err(SpecError::Type {
                        span: args[0].span,
                        message: format!(
                            "spec_behavior_id(...) requires Spec<L>, found {}",
                            st.describe()
                        ),
                    });
                }
                Ok(Ty::Bytes)
            }
            "spec_level" => {
                check_arity(fname, args, 1, span)?;
                let st = self.check_expr(&args[0])?;
                if !matches!(st, Ty::Spec(_)) {
                    return Err(SpecError::Type {
                        span: args[0].span,
                        message: format!(
                            "spec_level(...) requires Spec<L>, found {}",
                            st.describe()
                        ),
                    });
                }
                Ok(Ty::U64)
            }
            "satisfies" => {
                check_arity(fname, args, 2, span)?;
                let st = self.check_expr(&args[0])?;
                if !matches!(st, Ty::Spec(_)) {
                    return Err(SpecError::Type {
                        span: args[0].span,
                        message: format!(
                            "satisfies(...) first argument must be Spec<L>, found {}",
                            st.describe()
                        ),
                    });
                }
                let _ = self.check_expr(&args[1])?;
                Ok(Ty::Bool)
            }
            "satisfies_at_level" => {
                check_arity(fname, args, 4, span)?;
                let lt = self.check_expr(&args[0])?;
                if !lt.is_unsigned_or_int() {
                    return Err(SpecError::Type {
                        span: args[0].span,
                        message: format!(
                            "satisfies_at_level level must be integer, found {}",
                            lt.describe()
                        ),
                    });
                }
                let st = self.check_expr(&args[1])?;
                if !matches!(st, Ty::Spec(_)) {
                    return Err(SpecError::Type {
                        span: args[1].span,
                        message: format!(
                            "satisfies_at_level second argument must be Spec<L>, found {}",
                            st.describe()
                        ),
                    });
                }
                let _ = self.check_expr(&args[2])?;
                let _ = self.check_expr(&args[3])?;
                Ok(Ty::Bool)
            }
            "verify_cert" => {
                check_arity(fname, args, 4, span)?;
                for a in args {
                    let _ = self.check_expr(a)?;
                }
                Ok(Ty::Bool)
            }
            "digest_u64" => {
                check_arity(fname, args, 1, span)?;
                let _ = self.check_expr(&args[0])?;
                Ok(Ty::U64)
            }
            "honest" => {
                check_arity(fname, args, 1, span)?;
                let pt = self.check_expr(&args[0])?;
                if !matches!(pt, Ty::Principal { .. }) {
                    return Err(SpecError::Type {
                        span: args[0].span,
                        message: format!("honest(...) requires Principal, found {}", pt.describe()),
                    });
                }
                Ok(Ty::Bool)
            }
            "blame" => {
                check_arity(fname, args, 2, span)?;
                let pt = self.check_expr(&args[0])?;
                if !matches!(pt, Ty::Principal { .. }) {
                    return Err(SpecError::Type {
                        span: args[0].span,
                        message: format!(
                            "blame(...) first argument must be Principal, found {}",
                            pt.describe()
                        ),
                    });
                }
                let _ = self.check_expr(&args[1])?;
                Ok(Ty::Bool)
            }
            "pedersen_commit" | "blinded_commit" | "hiding_commit" => {
                if args.len() < 2 {
                    return Err(SpecError::Type {
                        span,
                        message: format!("{fname}(...) requires at least 2 arguments"),
                    });
                }
                for a in args {
                    let _ = self.check_expr(a)?;
                }
                Ok(Ty::U64)
            }
            _ => Err(SpecError::UnboundIdent {
                span: name.span,
                name: name.node.clone(),
            }),
        }
    }

    fn check_lvalue(&mut self, lv: &LValue) -> Result<Ty, SpecError> {
        let base_ident = lv.base_ident();
        let Some(base_ty) = self.states.get(&base_ident.node).cloned() else {
            return Err(SpecError::UnboundIdent {
                span: base_ident.span,
                name: base_ident.node.clone(),
            });
        };
        match lv {
            LValue::Var(_) => Ok(base_ty),
            LValue::Index { index, span, .. } => {
                let idx_ty = self.check_expr(index)?;
                self.check_index_on_ty(&base_ty, &idx_ty, *span)
            }
            LValue::Chain { segments, span, .. } => {
                let mut cur = base_ty;
                for seg in segments {
                    match seg {
                        LValueSegment::Field(f) => {
                            cur = self.check_field_on_ty(&cur, &f.node, f.span)?;
                        }
                        LValueSegment::Index(idx) => {
                            let idx_ty = self.check_expr(idx)?;
                            cur = self.check_index_on_ty(&cur, &idx_ty, *span)?;
                        }
                    }
                }
                Ok(cur)
            }
        }
    }

    fn check_handler_stmts(
        &mut self,
        stmts: &[HandlerStmt],
        ok_ty: &Ty,
        allowed_roles: Option<&BTreeSet<&str>>,
    ) -> Result<bool, SpecError> {
        let mut terminated = false;
        let saved_vars = self.vars.clone();
        for stmt in stmts {
            match stmt {
                HandlerStmt::Require(e) | HandlerStmt::Ensure(e) => {
                    let t = self.check_expr(e)?;
                    if !t.is_bool_like() {
                        return Err(SpecError::Type {
                            span: e.span,
                            message: format!(
                                "require/ensure clause must have type Bool, found {}",
                                t.describe()
                            ),
                        });
                    }
                }
                HandlerStmt::Let { name, value, .. } => {
                    let vt = self.check_expr(value)?;
                    self.vars.insert(name.node.clone(), vt);
                }
                HandlerStmt::Pick {
                    var, lo, hi, pred, ..
                } => {
                    let lt = self.check_expr(lo)?;
                    let ht = self.check_expr(hi)?;
                    if !lt.is_index_type() || !ht.is_index_type() {
                        return Err(SpecError::Type {
                            span: lo.span.merge(hi.span),
                            message: "pick bounds must be integers".to_string(),
                        });
                    }
                    self.vars.insert(var.node.clone(), Ty::U64);
                    let pt = self.check_expr(pred)?;
                    if !pt.is_bool_like() {
                        return Err(SpecError::Type {
                            span: pred.span,
                            message: format!(
                                "pick 'where' predicate must have type Bool, found {}",
                                pt.describe()
                            ),
                        });
                    }
                }
                HandlerStmt::Declassify {
                    expr,
                    to_principal,
                    when_cond,
                    ..
                } => {
                    let _ = self.check_expr(expr)?;
                    if let Some(w) = when_cond {
                        let wt = self.check_expr(w)?;
                        if !wt.is_bool_like() {
                            return Err(SpecError::Type {
                                span: w.span,
                                message: format!(
                                    "declassify 'when' condition must have type Bool, found {}",
                                    wt.describe()
                                ),
                            });
                        }
                    }
                    if let Some(p) = to_principal {
                        let known_principal = self.ctx.principals.contains_key(&p.node)
                            || allowed_roles.is_some_and(|r| r.contains(p.node.as_str()));
                        let _ = known_principal; // Principal names may also be external auditor identifiers.
                    }
                }
                HandlerStmt::PersistBarrier { .. } | HandlerStmt::Label(_) => {}
                HandlerStmt::Next {
                    target,
                    value,
                    span,
                } => {
                    let lhs_ty = self.check_lvalue(target)?;
                    let rhs_ty = self.check_expr(value)?;
                    check_assignable(
                        &rhs_ty,
                        &lhs_ty,
                        *span,
                        &format!("next assignment to '{}'", target.base_ident().node),
                    )?;
                }
                HandlerStmt::Emit { port, args, span } => {
                    let Some(exp_params) = self.effects.get(&port.node).cloned() else {
                        return Err(SpecError::UnboundIdent {
                            span: port.span,
                            name: port.node.clone(),
                        });
                    };
                    if args.len() != exp_params.len() {
                        return Err(SpecError::Type {
                            span: *span,
                            message: format!(
                                "effect '{}' expects {} argument(s), found {}",
                                port.node,
                                exp_params.len(),
                                args.len()
                            ),
                        });
                    }
                    for (a, exp) in args.iter().zip(exp_params.iter()) {
                        let act = self.check_expr(a)?;
                        check_assignable(
                            &act,
                            exp,
                            a.span,
                            &format!("emit '{}' argument", port.node),
                        )?;
                    }
                }
                HandlerStmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    let ct = self.check_expr(cond)?;
                    if !ct.is_bool_like() {
                        return Err(SpecError::Type {
                            span: cond.span,
                            message: format!(
                                "'if' condition must have type Bool, found {}",
                                ct.describe()
                            ),
                        });
                    }
                    let then_term = self.check_handler_stmts(then_body, ok_ty, allowed_roles)?;
                    let else_term = if let Some(eb) = else_body {
                        self.check_handler_stmts(eb, ok_ty, allowed_roles)?
                    } else {
                        false
                    };
                    if then_term && else_term {
                        terminated = true;
                    }
                }
                HandlerStmt::Reply { kind, span } => {
                    if let ReplyKind::Ok(e) = kind {
                        let rt = self.check_expr(e)?;
                        check_assignable(&rt, ok_ty, *span, "reply ok(...)")?;
                    }
                    terminated = true;
                }
            }
        }
        self.vars = saved_vars;
        Ok(terminated)
    }

    fn check_hyper_body(&mut self, body: &HyperBody) -> Result<(), SpecError> {
        if let HyperBody::ForallRuns { run1, run2, body } = body {
            if run1.node == run2.node {
                return Err(SpecError::DuplicateIdent {
                    span: run2.span,
                    name: run2.node.clone(),
                });
            }
            let r1_prev = self.vars.insert(run1.node.clone(), Ty::HyperRun);
            let r2_prev = self.vars.insert(run2.node.clone(), Ty::HyperRun);
            let res = self.check_expr(body);
            match r2_prev {
                Some(old) => {
                    self.vars.insert(run2.node.clone(), old);
                }
                None => {
                    self.vars.remove(&run2.node);
                }
            }
            match r1_prev {
                Some(old) => {
                    self.vars.insert(run1.node.clone(), old);
                }
                None => {
                    self.vars.remove(&run1.node);
                }
            }
            let bt = res?;
            if !bt.is_bool_like() {
                return Err(SpecError::Type {
                    span: body.span,
                    message: format!(
                        "hyperproperty body must have type Bool, found {}",
                        bt.describe()
                    ),
                });
            }
        }
        Ok(())
    }
}

fn check_arity(
    name: &str,
    args: &[Spanned<Expr>],
    expected: usize,
    span: Span,
) -> Result<(), SpecError> {
    if args.len() != expected {
        return Err(SpecError::Type {
            span,
            message: format!(
                "built-in '{name}' expects {expected} argument(s), found {}",
                args.len()
            ),
        });
    }
    Ok(())
}

fn check_len_operand(ty: &Ty, span: Span) -> Result<(), SpecError> {
    match ty {
        Ty::Array(_)
        | Ty::Bytes
        | Ty::Map(_, _)
        | Ty::Set(_)
        | Ty::Bag(_)
        | Ty::BagAny
        | Ty::ExternAtom => Ok(()),
        other => Err(SpecError::Type {
            span,
            message: format!(
                "len(...) requires Array, Bytes, Map, Set, or Bag, found {}",
                other.describe()
            ),
        }),
    }
}

fn check_sum_collection(ty: &Ty, span: Span) -> Result<Ty, SpecError> {
    match ty {
        Ty::Array(elem) => match elem.as_ref() {
            Ty::U8 => Ok(Ty::U64),
            Ty::U64 | Ty::I64 | Ty::Fixed(_) | Ty::FixedAny | Ty::Rat | Ty::Real => {
                Ok((**elem).clone())
            }
            other => Err(SpecError::Type {
                span,
                message: format!(
                    "sum(...) requires numeric array elements, found Array<{}>",
                    other.describe()
                ),
            }),
        },
        Ty::Bytes => Ok(Ty::U64),
        other => Err(SpecError::Type {
            span,
            message: format!(
                "sum(...) requires Array or Bytes, found {}",
                other.describe()
            ),
        }),
    }
}

fn check_ordered_pair(lt: &Ty, rt: &Ty, span: Span, op_name: &str) -> Result<Ty, SpecError> {
    let Some(u) = unify_types(lt, rt) else {
        return Err(SpecError::Type {
            span,
            message: format!(
                "{op_name} incompatible operand types: {} and {}",
                lt.describe(),
                rt.describe()
            ),
        });
    };
    if matches!(
        u,
        Ty::U64
            | Ty::U8
            | Ty::I64
            | Ty::Fixed(_)
            | Ty::FixedAny
            | Ty::Rat
            | Ty::Real
            | Ty::IntLit
            | Ty::NegIntLit
            | Ty::NonNegInt
            | Ty::RatOrInt
            | Ty::ExternAtom
    ) {
        Ok(u)
    } else {
        Err(SpecError::Type {
            span,
            message: format!(
                "{op_name} requires ordered numeric operands, found {}",
                u.describe()
            ),
        })
    }
}

fn check_binary_op(op: BinOp, lt: &Ty, rt: &Ty, span: Span) -> Result<Ty, SpecError> {
    match op {
        BinOp::And | BinOp::Or | BinOp::Implies | BinOp::Iff => {
            if !lt.is_bool_like() || !rt.is_bool_like() {
                return Err(SpecError::Type {
                    span,
                    message: format!(
                        "logical operator {:?} requires Bool operands, found {} and {}",
                        op,
                        lt.describe(),
                        rt.describe()
                    ),
                });
            }
            Ok(Ty::Bool)
        }
        BinOp::Eq | BinOp::Ne => {
            if unify_types(lt, rt).is_none() {
                return Err(SpecError::Type {
                    span,
                    message: format!(
                        "equality comparison between incompatible types {} and {}",
                        lt.describe(),
                        rt.describe()
                    ),
                });
            }
            Ok(Ty::Bool)
        }
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            let _ = check_ordered_pair(lt, rt, span, "comparison")?;
            Ok(Ty::Bool)
        }
        BinOp::Add | BinOp::Sub => {
            // Fixed<S> +/- Fixed<S> ONLY (NEVER Fixed<S> +/- bare int!).
            if lt.is_fixed().is_some() || rt.is_fixed().is_some() {
                return unify_types(lt, rt).ok_or_else(|| SpecError::Type {
                    span,
                    message: format!(
                        "Fixed<S> addition/subtraction requires matching Fixed<S> operands (use fixed_raw(n) for literals), found {} and {}",
                        lt.describe(),
                        rt.describe()
                    ),
                });
            }
            check_ordered_pair(lt, rt, span, "arithmetic +/-")
        }
        BinOp::Mul => {
            // Core #3 separating conjunction `FramePred * FramePred -> FramePred`!
            if *lt == Ty::FramePred && *rt == Ty::FramePred {
                return Ok(Ty::FramePred);
            }
            // Frozen §4.1 Fixed<S> rules:
            // - Fixed<S> * Fixed<S> -> Fixed<S> (same scale S ONLY!)
            // - integer scalar k * Fixed<S> or Fixed<S> * k -> Fixed<S>
            match (lt.is_fixed(), rt.is_fixed()) {
                (Some(_), Some(_)) => unify_types(lt, rt).ok_or_else(|| SpecError::Type {
                    span,
                    message: format!(
                        "Fixed<S> multiplication requires matching scales, found {} * {}",
                        lt.describe(),
                        rt.describe()
                    ),
                }),
                (Some(_), None) if rt.is_integer_scalar() => Ok(lt.clone()),
                (None, Some(_)) if lt.is_integer_scalar() => Ok(rt.clone()),
                (Some(_), None) | (None, Some(_)) => Err(SpecError::Type {
                    span,
                    message: format!(
                        "invalid Fixed<S> multiplication: {} * {}",
                        lt.describe(),
                        rt.describe()
                    ),
                }),
                (None, None) => check_ordered_pair(lt, rt, span, "multiplication"),
            }
        }
        BinOp::Div => {
            // Frozen §4.1 Fixed<S> rules:
            // - Fixed<S> / Fixed<S> -> Fixed<S> (same scale S ONLY!)
            // - Fixed<S> / integer scalar k -> Fixed<S> (NOT k / Fixed<S>!)
            match (lt.is_fixed(), rt.is_fixed()) {
                (Some(_), Some(_)) => unify_types(lt, rt).ok_or_else(|| SpecError::Type {
                    span,
                    message: format!(
                        "Fixed<S> division requires matching scales, found {} / {}",
                        lt.describe(),
                        rt.describe()
                    ),
                }),
                (Some(_), None) if rt.is_integer_scalar() => Ok(lt.clone()),
                (Some(_), None) | (None, Some(_)) => Err(SpecError::Type {
                    span,
                    message: format!(
                        "invalid Fixed<S> division: {} / {}",
                        lt.describe(),
                        rt.describe()
                    ),
                }),
                (None, None) => {
                    // Integer / integer can represent either integer division OR an exact Rat literal
                    // (e.g. `1 / 4`, `(z.c0 * z.c0) / (1 << k)` in `quantum_bell_dj.wrela`)!
                    if lt.is_integer_scalar() && rt.is_integer_scalar() {
                        return Ok(Ty::RatOrInt);
                    }
                    check_ordered_pair(lt, rt, span, "division")
                }
            }
        }
        BinOp::Mod => {
            if !lt.is_integer_scalar() || !rt.is_integer_scalar() {
                return Err(SpecError::Type {
                    span,
                    message: format!(
                        "modulo '%' requires integer operands, found {} % {}",
                        lt.describe(),
                        rt.describe()
                    ),
                });
            }
            unify_types(lt, rt).ok_or_else(|| SpecError::Type {
                span,
                message: format!(
                    "modulo '%' incompatible integer types: {} % {}",
                    lt.describe(),
                    rt.describe()
                ),
            })
        }
        BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr => {
            let ok_bit = |t: &Ty| {
                matches!(
                    t,
                    Ty::U64 | Ty::U8 | Ty::Bitset(_) | Ty::IntLit | Ty::NonNegInt | Ty::ExternAtom
                )
            };
            if !ok_bit(lt) || !ok_bit(rt) {
                return Err(SpecError::Type {
                    span,
                    message: format!(
                        "bitwise operator {:?} requires U64/U8/Bitset operands, found {} and {}",
                        op,
                        lt.describe(),
                        rt.describe()
                    ),
                });
            }
            unify_types(lt, rt).ok_or_else(|| SpecError::Type {
                span,
                message: format!(
                    "bitwise operator {:?} incompatible operands: {} and {}",
                    op,
                    lt.describe(),
                    rt.describe()
                ),
            })
        }
    }
}

// ---------------------------------------------------------------------------
// Top-level and Per-Block Typecheck Entrypoints
// ---------------------------------------------------------------------------

pub(super) fn typecheck_param_decl(
    p: &ParamDecl,
    params: &HashMap<String, u64>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    let mut env = TcEnv::new(ctx, params)?;
    let exp = resolve_ty(&p.ty, params, ctx)?;
    let act = env.check_expr(&p.expr)?;
    check_assignable(&act, &exp, p.expr.span, &format!("param '{}'", p.name.node))?;
    Ok(())
}

pub(super) fn typecheck_struct_decl(
    st: &StructDecl,
    params: &HashMap<String, u64>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    for f in &st.fields {
        let _ = resolve_ty(&f.ty, params, ctx)?;
    }
    Ok(())
}

pub(super) fn typecheck_enum_decl(
    en: &EnumDecl,
    params: &HashMap<String, u64>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    for v in &en.variants {
        for pt in &v.payload_types {
            let _ = resolve_ty(pt, params, ctx)?;
        }
    }
    Ok(())
}

pub(super) fn typecheck_def_decl(
    d: &DefDecl,
    params: &HashMap<String, u64>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    let mut env = TcEnv::new(ctx, params)?;
    for p in &d.params {
        let pty = resolve_ty(&p.ty, params, ctx)?;
        env.vars.insert(p.name.node.clone(), pty);
    }
    let ret_ty = resolve_ty(&d.ret_ty, params, ctx)?;
    let body_ty = env.check_expr(&d.body)?;
    check_assignable(
        &body_ty,
        &ret_ty,
        d.body.span,
        &format!("body of def '{}'", d.name.node),
    )?;
    Ok(())
}

pub(super) fn typecheck_inductive_decl(
    ind: &InductiveDecl,
    params: &HashMap<String, u64>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    let mut env = TcEnv::new(ctx, params)?;
    for p in &ind.params {
        let pty = resolve_ty(&p.ty, params, ctx)?;
        env.vars.insert(p.name.node.clone(), pty);
    }
    let mut seen_cases = BTreeSet::new();
    for r in &ind.rules {
        if !seen_cases.insert(r.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: r.name.span,
                name: r.name.node.clone(),
            });
        }
        let bt = env.check_expr(&r.body)?;
        if !bt.is_bool_like() {
            return Err(SpecError::Type {
                span: r.body.span,
                message: format!(
                    "inductive '{}' case '{}' must have type Bool, found {}",
                    ind.name.node,
                    r.name.node,
                    bt.describe()
                ),
            });
        }
    }
    Ok(())
}

fn typecheck_assume_clause(a: &AssumeClause, env: &mut TcEnv<'_>) -> Result<(), SpecError> {
    // Reject contradictory `assume false` (or any statically-false literal predicate)!
    if eval_const_bool_simple(&a.expr.node, env.params) == Some(false) {
        return Err(SpecError::DeadGuard {
            span: a.span,
            message: "'assume' clause is statically false/contradictory".to_string(),
        });
    }
    let prev = env.in_extern_assume;
    env.in_extern_assume = true;
    let t = env.check_expr(&a.expr);
    env.in_extern_assume = prev;
    let t = t?;
    if !t.is_bool_like() {
        return Err(SpecError::Type {
            span: a.expr.span,
            message: format!(
                "'assume' clause must have type Bool, found {}",
                t.describe()
            ),
        });
    }
    Ok(())
}

pub(super) fn typecheck_extern_port(
    ep: &ExternPortDecl,
    params: &HashMap<String, u64>,
    ctx: &ExtContext<'_>,
    forbidden_machine_states: &BTreeSet<String>,
) -> Result<(), SpecError> {
    let mut env = TcEnv::new(ctx, params)?;
    env.forbidden_assume_states = forbidden_machine_states.clone();
    env.register_extern_port(ep)?;
    for a in &ep.assumes {
        typecheck_assume_clause(a, &mut env)?;
    }
    Ok(())
}

pub(super) fn typecheck_vocab_block(
    vb: &VocabBlock,
    params: &HashMap<String, u64>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    let mut local_params = params.clone();
    for vi in &vb.items {
        if let VocabItem::Param(p) = vi
            && let Some(v) = eval_param_u64(p, &local_params)
        {
            local_params.insert(p.name.node.clone(), v);
        }
    }
    let empty_forbidden = BTreeSet::new();
    for vi in &vb.items {
        match vi {
            VocabItem::Param(p) => typecheck_param_decl(p, &local_params, ctx)?,
            VocabItem::Struct(st) => typecheck_struct_decl(st, &local_params, ctx)?,
            VocabItem::Enum(en) => typecheck_enum_decl(en, &local_params, ctx)?,
            VocabItem::Def(d) => typecheck_def_decl(d, &local_params, ctx)?,
            VocabItem::Inductive(ind) => typecheck_inductive_decl(ind, &local_params, ctx)?,
            VocabItem::ExternPort(ep) => {
                typecheck_extern_port(ep, &local_params, ctx, &empty_forbidden)?;
            }
            VocabItem::Assume(a) => {
                let mut env = TcEnv::new(ctx, &local_params)?;
                typecheck_assume_clause(a, &mut env)?;
            }
            VocabItem::Invariant(inv) => {
                let mut env = TcEnv::new(ctx, &local_params)?;
                let t = env.check_expr(inv)?;
                if !t.is_bool_like() {
                    return Err(SpecError::Type {
                        span: inv.span,
                        message: format!(
                            "vocab invariant must have type Bool, found {}",
                            t.describe()
                        ),
                    });
                }
            }
            VocabItem::UseVocab(_) | VocabItem::Label(_) => {}
        }
    }
    Ok(())
}

pub(super) fn typecheck_pure_spec(
    spec: &PureSpec,
    local_params: &HashMap<String, u64>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    let mut env = TcEnv::new(ctx, local_params)?;
    env.register_local_params(&spec.params)?;

    let mut seen_io = BTreeSet::new();
    let mut hyper_fields = HyperTargetFields::default();

    for inp in &spec.inputs {
        if !seen_io.insert(inp.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: inp.name.span,
                name: inp.name.node.clone(),
            });
        }
        let ty = resolve_ty(&inp.ty, local_params, ctx)?;
        env.vars.insert(inp.name.node.clone(), ty.clone());
        hyper_fields.fields.insert(inp.name.node.clone(), ty);
    }
    for ent in &spec.entropies {
        if !seen_io.insert(ent.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: ent.name.span,
                name: ent.name.node.clone(),
            });
        }
        env.vars.insert(ent.name.node.clone(), Ty::Entropy);
        hyper_fields
            .fields
            .insert(ent.name.node.clone(), Ty::Entropy);
    }

    // Typecheck `require` BEFORE bringing `output`s into scope (outputs cannot appear in requires).
    for req in &spec.requires {
        let t = env.check_expr(req)?;
        if !t.is_bool_like() {
            return Err(SpecError::Type {
                span: req.span,
                message: format!(
                    "'require' clause must have type Bool, found {}",
                    t.describe()
                ),
            });
        }
    }

    for out in &spec.outputs {
        if !seen_io.insert(out.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: out.name.span,
                name: out.name.node.clone(),
            });
        }
        let ty = resolve_ty(&out.ty, local_params, ctx)?;
        env.vars.insert(out.name.node.clone(), ty.clone());
        hyper_fields.fields.insert(out.name.node.clone(), ty);
    }

    for ens in &spec.ensures {
        let t = env.check_expr(ens)?;
        if !t.is_bool_like() {
            return Err(SpecError::Type {
                span: ens.span,
                message: format!(
                    "'ensure' clause must have type Bool, found {}",
                    t.describe()
                ),
            });
        }
    }

    env.hyper_target = Some(hyper_fields);
    for h in &spec.hypers {
        env.check_hyper_body(&h.body)?;
    }

    Ok(())
}

pub(super) fn typecheck_machine_spec(
    spec: &MachineSpec,
    local_params: &HashMap<String, u64>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    let mut env = TcEnv::new(ctx, local_params)?;
    env.register_local_params(&spec.params)?;
    env.register_states(&spec.states)?;

    let state_names: BTreeSet<String> = spec.states.iter().map(|s| s.name.node.clone()).collect();
    env.forbidden_assume_states = state_names.clone();

    let mut seen_ent = BTreeSet::new();
    for ent in &spec.entropies {
        if !seen_ent.insert(ent.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: ent.name.span,
                name: ent.name.node.clone(),
            });
        }
        env.vars.insert(ent.name.node.clone(), Ty::Entropy);
    }

    let mut seen_eff = BTreeSet::new();
    for eff in &spec.effects {
        if !seen_eff.insert(eff.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: eff.name.span,
                name: eff.name.node.clone(),
            });
        }
        validate_unique_var_decls(&eff.params)?;
        env.register_effect(eff)?;
    }

    let mut seen_ep = BTreeSet::new();
    for ep in &spec.extern_ports {
        if !seen_ep.insert(ep.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: ep.name.span,
                name: ep.name.node.clone(),
            });
        }
        validate_extern_port_unique_names(ep)?;
        env.register_extern_port(ep)?;
        for a in &ep.assumes {
            typecheck_assume_clause(a, &mut env)?;
        }
    }

    // Machine-level `assume` clauses MUST NOT be false and MUST NOT reference internal machine state!
    for a in &spec.assumes {
        typecheck_assume_clause(a, &mut env)?;
    }

    // Validate ODE clauses: `d(var)/dt == rhs` must reference a declared continuous state field!
    for ode in &spec.odes {
        let Some(sty) = env.states.get(&ode.var.node) else {
            return Err(SpecError::UnboundIdent {
                span: ode.var.span,
                name: ode.var.node.clone(),
            });
        };
        if !sty.is_continuous() {
            return Err(SpecError::Type {
                span: ode.var.span,
                message: format!(
                    "ode variable '{}' must have continuous numeric type (Real/Rat/Fixed/I64), found {}",
                    ode.var.node,
                    sty.describe()
                ),
            });
        }
        let rhs_ty = env.check_expr(&ode.rhs)?;
        if !rhs_ty.is_continuous() && !matches!(rhs_ty, Ty::IntLit | Ty::NegIntLit | Ty::RatOrInt) {
            return Err(SpecError::Type {
                span: ode.rhs.span,
                message: format!(
                    "ode right-hand side for d({})/dt must be numeric, found {}",
                    ode.var.node,
                    rhs_ty.describe()
                ),
            });
        }
    }

    for inv in &spec.invariants {
        let t = env.check_expr(inv)?;
        if !t.is_bool_like() {
            return Err(SpecError::Type {
                span: inv.span,
                message: format!("invariant must have type Bool, found {}", t.describe()),
            });
        }
    }

    // Build hyper target fields from machine states + entropies.
    let mut hf = HyperTargetFields::default();
    for (k, v) in &env.states {
        hf.fields.insert(k.clone(), v.clone());
    }
    for ent in &spec.entropies {
        hf.fields.insert(ent.name.node.clone(), Ty::Entropy);
    }
    env.hyper_target = Some(hf);
    for h in &spec.hypers {
        env.check_hyper_body(&h.body)?;
    }

    // Validate every handler: unique names, unique params, strict typing, AND mandatory `reply` on all paths!
    let mut seen_handlers = BTreeSet::new();
    for h in &spec.handlers {
        if !seen_handlers.insert(h.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: h.name.span,
                name: h.name.node.clone(),
            });
        }
        typecheck_on_handler(h, &mut env, None)?;
    }

    Ok(())
}

fn typecheck_on_handler(
    h: &OnHandler,
    env: &mut TcEnv<'_>,
    allowed_roles: Option<&BTreeSet<&str>>,
) -> Result<(), SpecError> {
    validate_unique_var_decls(&h.params)?;
    let ok_ty = resolve_ty(&h.ok_type, env.params, env.ctx)?;
    let saved = env.vars.clone();
    for p in &h.params {
        let pty = resolve_ty(&p.ty, env.params, env.ctx)?;
        env.vars.insert(p.name.node.clone(), pty);
    }
    let terminated = env.check_handler_stmts(&h.body, &ok_ty, allowed_roles);
    env.vars = saved;
    if !terminated? {
        return Err(SpecError::MissingReply {
            span: h.span,
            handler: h.name.node.clone(),
        });
    }
    Ok(())
}

pub(super) fn typecheck_stream_spec(
    spec: &StreamSpec,
    local_params: &HashMap<String, u64>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    let mut env = TcEnv::new(ctx, local_params)?;
    env.register_local_params(&spec.params)?;
    env.register_states(&spec.states)?;

    let mut seen_io = BTreeSet::new();
    let mut hf = HyperTargetFields::default();
    for (k, v) in &env.states {
        hf.fields.insert(k.clone(), v.clone());
    }
    for inp in &spec.inputs {
        if !seen_io.insert(inp.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: inp.name.span,
                name: inp.name.node.clone(),
            });
        }
        let ty = resolve_ty(&inp.ty, local_params, ctx)?;
        env.vars.insert(inp.name.node.clone(), ty.clone());
        hf.fields.insert(inp.name.node.clone(), ty);
    }
    for ent in &spec.entropies {
        if !seen_io.insert(ent.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: ent.name.span,
                name: ent.name.node.clone(),
            });
        }
        env.vars.insert(ent.name.node.clone(), Ty::Entropy);
        hf.fields.insert(ent.name.node.clone(), Ty::Entropy);
    }
    for out in &spec.outputs {
        if !seen_io.insert(out.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: out.name.span,
                name: out.name.node.clone(),
            });
        }
        let ty = resolve_ty(&out.ty, local_params, ctx)?;
        env.vars.insert(out.name.node.clone(), ty.clone());
        hf.fields.insert(out.name.node.clone(), ty);
    }

    for inv in &spec.invariants {
        let t = env.check_expr(inv)?;
        if !t.is_bool_like() {
            return Err(SpecError::Type {
                span: inv.span,
                message: format!(
                    "stream invariant must have type Bool, found {}",
                    t.describe()
                ),
            });
        }
    }
    for req in &spec.requires {
        let t = env.check_expr(req)?;
        if !t.is_bool_like() {
            return Err(SpecError::Type {
                span: req.span,
                message: format!("stream require must have type Bool, found {}", t.describe()),
            });
        }
    }
    for ens in &spec.ensures {
        let t = env.check_expr(ens)?;
        if !t.is_bool_like() {
            return Err(SpecError::Type {
                span: ens.span,
                message: format!("stream ensure must have type Bool, found {}", t.describe()),
            });
        }
    }

    if let Some(ref chunk) = spec.chunk {
        let primary_out_ty = spec
            .outputs
            .first()
            .map(|o| resolve_ty(&o.ty, local_params, ctx))
            .transpose()?;
        let saved = env.vars.clone();
        for stmt in &chunk.body {
            match stmt {
                ChunkStmt::Require(e) | ChunkStmt::Ensure(e) => {
                    let t = env.check_expr(e)?;
                    if !t.is_bool_like() {
                        return Err(SpecError::Type {
                            span: e.span,
                            message: format!(
                                "stream chunk require/ensure must have type Bool, found {}",
                                t.describe()
                            ),
                        });
                    }
                }
                ChunkStmt::Let { name, value, .. } => {
                    let vt = env.check_expr(value)?;
                    env.vars.insert(name.node.clone(), vt);
                }
                ChunkStmt::Next {
                    target,
                    value,
                    span,
                } => {
                    let lt = env.check_lvalue(target)?;
                    let rt = env.check_expr(value)?;
                    check_assignable(
                        &rt,
                        &lt,
                        *span,
                        &format!("stream next assignment to '{}'", target.base_ident().node),
                    )?;
                }
                ChunkStmt::Emit { port, args, span } => {
                    let Some(exp_params) = env.effects.get(&port.node).cloned() else {
                        return Err(SpecError::UnboundIdent {
                            span: port.span,
                            name: port.node.clone(),
                        });
                    };
                    if args.len() != exp_params.len() {
                        return Err(SpecError::Type {
                            span: *span,
                            message: format!(
                                "effect '{}' expects {} argument(s), found {}",
                                port.node,
                                exp_params.len(),
                                args.len()
                            ),
                        });
                    }
                    for (a, exp) in args.iter().zip(exp_params.iter()) {
                        let act = env.check_expr(a)?;
                        check_assignable(&act, exp, a.span, &format!("emit '{}'", port.node))?;
                    }
                }
                ChunkStmt::Reply { value, span } => {
                    let rt = env.check_expr(value)?;
                    if let Some(ref exp) = primary_out_ty {
                        check_assignable(&rt, exp, *span, "stream reply")?;
                    }
                }
                ChunkStmt::Label(_) => {}
            }
        }
        env.vars = saved;
    }

    env.hyper_target = Some(hf);
    for h in &spec.hypers {
        env.check_hyper_body(&h.body)?;
    }
    Ok(())
}

pub(super) fn typecheck_relate_spec(
    spec: &RelateSpec,
    local_params: &HashMap<String, u64>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    if spec.lhs.name.node == spec.rhs.name.node {
        return Err(SpecError::DuplicateIdent {
            span: spec.rhs.name.span,
            name: spec.rhs.name.node.clone(),
        });
    }
    let mut env = TcEnv::new(ctx, local_params)?;
    env.register_local_params(&spec.params)?;
    let lhs_ty = resolve_ty(&spec.lhs.ty, local_params, ctx)?;
    let rhs_ty = resolve_ty(&spec.rhs.ty, local_params, ctx)?;
    env.vars.insert(spec.lhs.name.node.clone(), lhs_ty.clone());
    env.vars.insert(spec.rhs.name.node.clone(), rhs_ty.clone());
    env.relate = Some(RelateInfo {
        name: spec.name.node.clone(),
        lhs_ty: lhs_ty.clone(),
        rhs_ty: rhs_ty.clone(),
    });

    for req in &spec.requires {
        let t = env.check_expr(req)?;
        if !t.is_bool_like() {
            return Err(SpecError::Type {
                span: req.span,
                message: format!("relate require must have type Bool, found {}", t.describe()),
            });
        }
    }
    for ens in &spec.ensures {
        let t = env.check_expr(ens)?;
        if !t.is_bool_like() {
            return Err(SpecError::Type {
                span: ens.span,
                message: format!("relate ensure must have type Bool, found {}", t.describe()),
            });
        }
    }
    let mut seen_rt = BTreeSet::new();
    for rt in &spec.roundtrips {
        if !seen_rt.insert(rt.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: rt.name.span,
                name: rt.name.node.clone(),
            });
        }
        let t = env.check_expr(&rt.expr)?;
        if !t.is_bool_like() {
            return Err(SpecError::Type {
                span: rt.expr.span,
                message: format!(
                    "roundtrip '{}' must have type Bool, found {}",
                    rt.name.node,
                    t.describe()
                ),
            });
        }
    }

    let mut hf = HyperTargetFields::default();
    hf.fields.insert(spec.lhs.name.node.clone(), lhs_ty);
    hf.fields.insert(spec.rhs.name.node.clone(), rhs_ty);
    env.hyper_target = Some(hf);
    for h in &spec.hypers {
        env.check_hyper_body(&h.body)?;
    }
    Ok(())
}

pub(super) fn typecheck_protocol_block(
    proto: &ProtocolBlock,
    local_params: &HashMap<String, u64>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    let mut env = TcEnv::new(ctx, local_params)?;
    env.register_local_params(&proto.params)?;
    env.register_states(&proto.states)?;

    let mut seen_roles = BTreeSet::new();
    for r in &proto.roles {
        if !seen_roles.insert(r.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: r.span,
                name: r.node.clone(),
            });
        }
    }

    let mut seen_eff = BTreeSet::new();
    for eff in &proto.effects {
        if !seen_eff.insert(eff.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: eff.name.span,
                name: eff.name.node.clone(),
            });
        }
        validate_unique_var_decls(&eff.params)?;
        env.register_effect(eff)?;
    }

    for inv in &proto.invariants {
        let t = env.check_expr(inv)?;
        if !t.is_bool_like() {
            return Err(SpecError::Type {
                span: inv.span,
                message: format!(
                    "protocol invariant must have type Bool, found {}",
                    t.describe()
                ),
            });
        }
    }

    let mut hf = HyperTargetFields::default();
    for (k, v) in &env.states {
        hf.fields.insert(k.clone(), v.clone());
    }
    env.hyper_target = Some(hf);
    for h in &proto.hypers {
        env.check_hyper_body(&h.body)?;
    }

    let mut seen_steps = BTreeSet::new();
    for step in &proto.steps {
        if !seen_steps.insert(step.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: step.name.span,
                name: step.name.node.clone(),
            });
        }
        let mut body_with_whens = Vec::with_capacity(step.whens.len() + step.body.len());
        for w in &step.whens {
            body_with_whens.push(HandlerStmt::Require(w.clone()));
        }
        body_with_whens.extend(step.body.iter().cloned());
        let synth = OnHandler {
            name: step.name.clone(),
            params: step.params.clone(),
            ok_type: step.ok_type.clone(),
            body: body_with_whens,
            span: step.span,
        };
        typecheck_on_handler(&synth, &mut env, Some(&seen_roles))?;
    }
    Ok(())
}

pub(super) fn typecheck_compose_spec(
    comp: &ComposeSpec,
    machines: &BTreeMap<String, &MachineSpec>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    let mut env = TcEnv::new(ctx, &ctx.top_params)?;

    // Build child machine field tables and resolve aliases (`use` + `spawn`).
    let mut alias_to_machine: BTreeMap<String, &MachineSpec> = BTreeMap::new();
    for u in &comp.uses {
        let Some(&m) = machines.get(&u.machine.node) else {
            return Err(SpecError::InvalidComposition {
                span: u.machine.span,
                message: format!(
                    "compose '{}' references unknown machine '{}'",
                    comp.name.node, u.machine.node
                ),
            });
        };
        if alias_to_machine.insert(u.alias.node.clone(), m).is_some() {
            return Err(SpecError::DuplicateIdent {
                span: u.alias.span,
                name: u.alias.node.clone(),
            });
        }
        register_machine_fields_in_env(m, &mut env, ctx)?;
        env.vars
            .insert(u.alias.node.clone(), Ty::MachineInst(m.name.node.clone()));
    }
    for sp in &comp.spawns {
        let Some(&m) = machines.get(&sp.machine.node) else {
            return Err(SpecError::InvalidComposition {
                span: sp.machine.span,
                message: format!(
                    "compose '{}' spawns unknown machine '{}'",
                    comp.name.node, sp.machine.node
                ),
            });
        };
        if alias_to_machine.insert(sp.alias.node.clone(), m).is_some() {
            return Err(SpecError::DuplicateIdent {
                span: sp.alias.span,
                name: sp.alias.node.clone(),
            });
        }
        register_machine_fields_in_env(m, &mut env, ctx)?;
        env.vars
            .insert(sp.alias.node.clone(), Ty::MachineInst(m.name.node.clone()));
        for a in &sp.args {
            let _ = env.check_expr(a)?;
        }
    }

    // Register compose-local principals and channels.
    for pr in &comp.principals {
        env.vars.insert(
            pr.name.node.clone(),
            Ty::Principal {
                indexed: pr.count.is_some(),
            },
        );
    }
    let mut seen_ch = BTreeSet::new();
    for ch in &comp.channels {
        if !seen_ch.insert(ch.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: ch.name.span,
                name: ch.name.node.clone(),
            });
        }
        let elem = resolve_ty(&ch.elem_ty, &ctx.top_params, ctx)?;
        env.vars
            .insert(ch.name.node.clone(), Ty::Chan(Box::new(elem)));
    }
    for nch in &comp.new_channels {
        if !seen_ch.insert(nch.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: nch.name.span,
                name: nch.name.node.clone(),
            });
        }
        let elem = resolve_ty(&nch.elem_ty, &ctx.top_params, ctx)?;
        env.vars
            .insert(nch.name.node.clone(), Ty::Chan(Box::new(elem)));
    }

    // Validate `at_most` `among <principal>`.
    for am in &comp.at_most {
        if let Some(ref among) = am.among
            && !matches!(env.vars.get(&among.node), Some(Ty::Principal { .. }))
        {
            return Err(SpecError::UnboundIdent {
                span: among.span,
                name: among.node.clone(),
            });
        }
    }

    // Validate EVERY route: aliases, effect, handler, arity, arg bindings, types, and acyclicity!
    let mut route_edges: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    let mut seen_routes: BTreeSet<(&str, &str)> = BTreeSet::new();
    for r in &comp.routes {
        let Some(&src_m) = alias_to_machine.get(&r.src_alias.node) else {
            return Err(SpecError::InvalidComposition {
                span: r.src_alias.span,
                message: format!(
                    "route source alias '{}' is not declared in compose '{}'",
                    r.src_alias.node, comp.name.node
                ),
            });
        };
        let Some(&dst_m) = alias_to_machine.get(&r.dst_alias.node) else {
            return Err(SpecError::InvalidComposition {
                span: r.dst_alias.span,
                message: format!(
                    "route destination alias '{}' is not declared in compose '{}'",
                    r.dst_alias.node, comp.name.node
                ),
            });
        };
        if !seen_routes.insert((r.src_alias.node.as_str(), r.src_effect.node.as_str())) {
            return Err(SpecError::InvalidComposition {
                span: r.span,
                message: format!(
                    "duplicate route for effect '{}.{}'",
                    r.src_alias.node, r.src_effect.node
                ),
            });
        }
        let Some(src_eff) = src_m
            .effects
            .iter()
            .find(|e| e.name.node == r.src_effect.node)
        else {
            return Err(SpecError::InvalidComposition {
                span: r.src_effect.span,
                message: format!(
                    "machine '{}' (alias '{}') has no effect '{}'",
                    src_m.name.node, r.src_alias.node, r.src_effect.node
                ),
            });
        };
        let Some(dst_h) = dst_m
            .handlers
            .iter()
            .find(|h| h.name.node == r.dst_handler.node)
        else {
            return Err(SpecError::InvalidComposition {
                span: r.dst_handler.span,
                message: format!(
                    "machine '{}' (alias '{}') has no handler '{}'",
                    dst_m.name.node, r.dst_alias.node, r.dst_handler.node
                ),
            });
        };
        if r.src_params.len() != src_eff.params.len() {
            return Err(SpecError::InvalidComposition {
                span: r.span,
                message: format!(
                    "route effect '{}.{}' binds {} param(s), but effect declares {}",
                    r.src_alias.node,
                    r.src_effect.node,
                    r.src_params.len(),
                    src_eff.params.len()
                ),
            });
        }
        if r.dst_args.len() != dst_h.params.len() {
            return Err(SpecError::InvalidComposition {
                span: r.span,
                message: format!(
                    "route target '{}.{}' passes {} arg(s), but handler expects {}",
                    r.dst_alias.node,
                    r.dst_handler.node,
                    r.dst_args.len(),
                    dst_h.params.len()
                ),
            });
        }
        let src_local = extend_local_params(&ctx.top_params, &src_m.params);
        let dst_local = extend_local_params(&ctx.top_params, &dst_m.params);
        let mut src_bind_tys: BTreeMap<&str, Ty> = BTreeMap::new();
        for (sp_name, eff_p) in r.src_params.iter().zip(src_eff.params.iter()) {
            let pty = resolve_ty(&eff_p.ty, &src_local, ctx)?;
            if src_bind_tys.insert(sp_name.node.as_str(), pty).is_some() {
                return Err(SpecError::DuplicateIdent {
                    span: sp_name.span,
                    name: sp_name.node.clone(),
                });
            }
        }
        for (arg_name, dst_p) in r.dst_args.iter().zip(dst_h.params.iter()) {
            let Some(act_ty) = src_bind_tys.get(arg_name.node.as_str()) else {
                return Err(SpecError::UnboundIdent {
                    span: arg_name.span,
                    name: arg_name.node.clone(),
                });
            };
            let exp_ty = resolve_ty(&dst_p.ty, &dst_local, ctx)?;
            check_assignable(
                act_ty,
                &exp_ty,
                arg_name.span,
                &format!(
                    "route argument '{}' to '{}.{}'",
                    arg_name.node, r.dst_alias.node, r.dst_handler.node
                ),
            )?;
        }
        route_edges
            .entry(r.src_alias.node.as_str())
            .or_default()
            .insert(r.dst_alias.node.as_str());
    }

    // Reject cycles in compose route graph!
    if has_route_cycle(&route_edges) {
        return Err(SpecError::InvalidComposition {
            span: comp.span,
            message: format!("compose '{}' contains a cyclic route graph", comp.name.node),
        });
    }

    // Validate EVERY exposed handler: unique name, valid alias & handler, arity, arg bindings, types.
    let mut seen_exp_h = BTreeSet::new();
    for eh in &comp.exposed_handlers {
        if !seen_exp_h.insert(eh.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: eh.name.span,
                name: eh.name.node.clone(),
            });
        }
        let Some(&dst_m) = alias_to_machine.get(&eh.dst_alias.node) else {
            return Err(SpecError::InvalidComposition {
                span: eh.dst_alias.span,
                message: format!(
                    "expose on '{}' references unknown child alias '{}'",
                    eh.name.node, eh.dst_alias.node
                ),
            });
        };
        let Some(dst_h) = dst_m
            .handlers
            .iter()
            .find(|h| h.name.node == eh.dst_handler.node)
        else {
            return Err(SpecError::InvalidComposition {
                span: eh.dst_handler.span,
                message: format!(
                    "expose on '{}' targets unknown handler '{}.{}'",
                    eh.name.node, eh.dst_alias.node, eh.dst_handler.node
                ),
            });
        };
        if eh.dst_args.len() != dst_h.params.len() {
            return Err(SpecError::InvalidComposition {
                span: eh.span,
                message: format!(
                    "expose on '{}' passes {} arg(s), but '{}.{}' expects {}",
                    eh.name.node,
                    eh.dst_args.len(),
                    eh.dst_alias.node,
                    eh.dst_handler.node,
                    dst_h.params.len()
                ),
            });
        }
        let dst_local = extend_local_params(&ctx.top_params, &dst_m.params);
        let mut param_tys: BTreeMap<&str, Ty> = BTreeMap::new();
        for p in &eh.params {
            let pty = resolve_ty(&p.ty, &ctx.top_params, ctx)?;
            if param_tys.insert(p.name.node.as_str(), pty).is_some() {
                return Err(SpecError::DuplicateIdent {
                    span: p.name.span,
                    name: p.name.node.clone(),
                });
            }
        }
        for (arg, dst_p) in eh.dst_args.iter().zip(dst_h.params.iter()) {
            let Some(act_ty) = param_tys.get(arg.node.as_str()) else {
                return Err(SpecError::UnboundIdent {
                    span: arg.span,
                    name: arg.node.clone(),
                });
            };
            let exp_ty = resolve_ty(&dst_p.ty, &dst_local, ctx)?;
            check_assignable(
                act_ty,
                &exp_ty,
                arg.span,
                &format!("expose on '{}' argument '{}'", eh.name.node, arg.node),
            )?;
        }
    }

    // Validate EVERY exposed effect: valid alias, valid effect, no duplicate external name.
    let mut seen_exp_eff = BTreeSet::new();
    for ee in &comp.exposed_effects {
        let Some(&src_m) = alias_to_machine.get(&ee.src_alias.node) else {
            return Err(SpecError::InvalidComposition {
                span: ee.src_alias.span,
                message: format!(
                    "expose effect references unknown child alias '{}'",
                    ee.src_alias.node
                ),
            });
        };
        if !src_m
            .effects
            .iter()
            .any(|e| e.name.node == ee.src_effect.node)
        {
            return Err(SpecError::InvalidComposition {
                span: ee.src_effect.span,
                message: format!(
                    "machine '{}' (alias '{}') has no effect '{}'",
                    src_m.name.node, ee.src_alias.node, ee.src_effect.node
                ),
            });
        }
        let ext_name = ee
            .external_name
            .as_ref()
            .map_or(ee.src_effect.node.as_str(), |s| s.node.as_str());
        if !seen_exp_eff.insert(ext_name) {
            return Err(SpecError::DuplicateIdent {
                span: ee.span,
                name: ext_name.to_string(),
            });
        }
    }

    // Validate utilities, ensures, invariants, hypers.
    for u in &comp.utilities {
        if !matches!(env.vars.get(&u.principal.node), Some(Ty::Principal { .. })) {
            return Err(SpecError::UnboundIdent {
                span: u.principal.span,
                name: u.principal.node.clone(),
            });
        }
        let saved = env.vars.clone();
        validate_unique_var_decls(&u.params)?;
        for p in &u.params {
            let pty = resolve_ty(&p.ty, &ctx.top_params, ctx)?;
            env.vars.insert(p.name.node.clone(), pty);
        }
        let ut = env.check_expr(&u.expr);
        env.vars = saved;
        let ut = ut?;
        if !matches!(
            ut,
            Ty::U64
                | Ty::I64
                | Ty::Rat
                | Ty::Real
                | Ty::Fixed(_)
                | Ty::FixedAny
                | Ty::IntLit
                | Ty::NegIntLit
                | Ty::NonNegInt
                | Ty::RatOrInt
        ) {
            return Err(SpecError::Type {
                span: u.expr.span,
                message: format!(
                    "utility expression for '{}' must be numeric, found {}",
                    u.principal.node,
                    ut.describe()
                ),
            });
        }
    }

    for ens in &comp.ensures {
        match ens {
            ComposeEnsureClause::IncentiveCompatible { principal, .. } => {
                if !matches!(env.vars.get(&principal.node), Some(Ty::Principal { .. })) {
                    return Err(SpecError::UnboundIdent {
                        span: principal.span,
                        name: principal.node.clone(),
                    });
                }
            }
            ComposeEnsureClause::NashEquilibrium { .. } => {}
            ComposeEnsureClause::Accountable {
                principal, pred, ..
            } => {
                if !matches!(env.vars.get(&principal.node), Some(Ty::Principal { .. })) {
                    return Err(SpecError::UnboundIdent {
                        span: principal.span,
                        name: principal.node.clone(),
                    });
                }
                let pt = env.check_expr(pred)?;
                if !pt.is_bool_like() {
                    return Err(SpecError::Type {
                        span: pred.span,
                        message: format!(
                            "accountable predicate must have type Bool, found {}",
                            pt.describe()
                        ),
                    });
                }
            }
            ComposeEnsureClause::Expr(e) => {
                let t = env.check_expr(e)?;
                if !t.is_bool_like() {
                    return Err(SpecError::Type {
                        span: e.span,
                        message: format!(
                            "compose ensure must have type Bool, found {}",
                            t.describe()
                        ),
                    });
                }
            }
        }
    }

    for inv in &comp.invariants {
        let t = env.check_expr(inv)?;
        if !t.is_bool_like() {
            return Err(SpecError::Type {
                span: inv.span,
                message: format!(
                    "compose invariant must have type Bool, found {}",
                    t.describe()
                ),
            });
        }
    }

    for h in &comp.hypers {
        env.check_hyper_body(&h.body)?;
    }

    Ok(())
}

fn extend_local_params(base: &HashMap<String, u64>, decls: &[ParamDecl]) -> HashMap<String, u64> {
    let mut out = base.clone();
    for p in decls {
        if let Some(v) = eval_param_u64(p, &out) {
            out.insert(p.name.node.clone(), v);
        }
    }
    out
}

fn register_machine_fields_in_env(
    m: &MachineSpec,
    env: &mut TcEnv<'_>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    if env.machine_fields.contains_key(&m.name.node) {
        return Ok(());
    }
    let local = extend_local_params(&ctx.top_params, &m.params);
    let mut fields = BTreeMap::new();
    for p in &m.params {
        fields.insert(p.name.node.clone(), resolve_ty(&p.ty, &local, ctx)?);
    }
    for st in &m.states {
        fields.insert(st.name.node.clone(), resolve_ty(&st.ty, &local, ctx)?);
    }
    env.machine_fields.insert(m.name.node.clone(), fields);
    Ok(())
}

fn has_route_cycle(edges: &BTreeMap<&str, BTreeSet<&str>>) -> bool {
    let mut state: BTreeMap<&str, u8> = BTreeMap::new();
    fn dfs<'a>(
        node: &'a str,
        edges: &BTreeMap<&'a str, BTreeSet<&'a str>>,
        state: &mut BTreeMap<&'a str, u8>,
    ) -> bool {
        state.insert(node, 1);
        if let Some(nexts) = edges.get(node) {
            for &nxt in nexts {
                match state.get(nxt).copied().unwrap_or(0) {
                    1 => return true,
                    0 if dfs(nxt, edges, state) => return true,
                    _ => {}
                }
            }
        }
        state.insert(node, 2);
        false
    }
    for &start in edges.keys() {
        if state.get(start).copied().unwrap_or(0) == 0 && dfs(start, edges, &mut state) {
            return true;
        }
    }
    false
}

pub(super) fn typecheck_crn_spec(
    crn: &CrnSpec,
    local_params: &HashMap<String, u64>,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    let mut env = TcEnv::new(ctx, local_params)?;
    env.register_local_params(&crn.params)?;

    // Register CRN-local enums and validate populations.
    let mut local_enums: BTreeMap<String, &EnumDecl> = BTreeMap::new();
    for en in &crn.enums {
        validate_enum_unique_variants(en)?;
        if local_enums.insert(en.name.node.clone(), en).is_some() {
            return Err(SpecError::DuplicateIdent {
                span: en.name.span,
                name: en.name.node.clone(),
            });
        }
    }

    if crn.populations.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: crn.span,
            message: format!(
                "crn '{}' must declare at least one 'population'",
                crn.name.node
            ),
        });
    }

    let mut valid_species: BTreeSet<String> = BTreeSet::new();
    let mut seen_pops = BTreeSet::new();
    for pop in &crn.populations {
        if !seen_pops.insert(pop.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: pop.name.span,
                name: pop.name.node.clone(),
            });
        }
        let en = local_enums
            .get(&pop.species.node)
            .copied()
            .or_else(|| ctx.enums.get(&pop.species.node).copied())
            .ok_or_else(|| SpecError::UnboundIdent {
                span: pop.species.span,
                name: pop.species.node.clone(),
            })?;
        for v in &en.variants {
            valid_species.insert(v.name.node.clone());
            env.vars
                .entry(v.name.node.clone())
                .or_insert_with(|| Ty::Enum(en.name.node.clone()));
        }
        let bag_ty = Ty::Bag(pop.species.node.clone());
        env.states.insert(pop.name.node.clone(), bag_ty.clone());
        env.vars.insert(pop.name.node.clone(), bag_ty);
    }

    env.register_states(&crn.states)?;

    // Validate EVERY CRN reaction rule: positive rate (`num > 0 && den >= 1`) + declared species!
    let mut seen_rules = BTreeSet::new();
    for r in &crn.rules {
        if !seen_rules.insert(r.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: r.name.span,
                name: r.name.node.clone(),
            });
        }
        if r.rate.den == 0 || r.rate.num <= 0 {
            return Err(SpecError::InvalidDomain {
                span: r.rate.span,
                message: format!(
                    "CRN rule '{}' rate ({}/{}) must be strictly positive",
                    r.name.node, r.rate.num, r.rate.den
                ),
            });
        }
        if r.reactants.is_empty() || r.products.is_empty() {
            return Err(SpecError::InvalidDomain {
                span: r.span,
                message: format!(
                    "CRN rule '{}' must have non-empty reactants and products",
                    r.name.node
                ),
            });
        }
        for sp in r.reactants.iter().chain(r.products.iter()) {
            if !valid_species.contains(&sp.node) {
                return Err(SpecError::UnboundIdent {
                    span: sp.span,
                    name: sp.node.clone(),
                });
            }
        }
    }

    for inv in &crn.invariants {
        let t = env.check_expr(inv)?;
        if !t.is_bool_like() {
            return Err(SpecError::Type {
                span: inv.span,
                message: format!("CRN invariant must have type Bool, found {}", t.describe()),
            });
        }
    }
    for ens in &crn.ensures {
        let t = env.check_expr(ens)?;
        if !t.is_bool_like() {
            return Err(SpecError::Type {
                span: ens.span,
                message: format!("CRN ensure must have type Bool, found {}", t.describe()),
            });
        }
    }
    let mut seen_h = BTreeSet::new();
    for h in &crn.handlers {
        if !seen_h.insert(h.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: h.name.span,
                name: h.name.node.clone(),
            });
        }
        typecheck_on_handler(h, &mut env, None)?;
    }
    Ok(())
}

pub(super) fn typecheck_hyperproperty_block(
    hp: &HyperpropertyBlock,
    file: &SpecFile,
    ctx: &ExtContext<'_>,
) -> Result<(), SpecError> {
    let mut env = TcEnv::new(ctx, &ctx.top_params)?;
    let mut hf = HyperTargetFields::default();

    for item in &file.items {
        match item {
            TopItem::Pure(p) if p.name.node == hp.target.node => {
                let local = extend_local_params(&ctx.top_params, &p.params);
                for inp in &p.inputs {
                    hf.fields
                        .insert(inp.name.node.clone(), resolve_ty(&inp.ty, &local, ctx)?);
                }
                for out in &p.outputs {
                    hf.fields
                        .insert(out.name.node.clone(), resolve_ty(&out.ty, &local, ctx)?);
                }
                for ent in &p.entropies {
                    hf.fields.insert(ent.name.node.clone(), Ty::Entropy);
                }
            }
            TopItem::Machine(m) if m.name.node == hp.target.node => {
                let local = extend_local_params(&ctx.top_params, &m.params);
                for st in &m.states {
                    hf.fields
                        .insert(st.name.node.clone(), resolve_ty(&st.ty, &local, ctx)?);
                }
                for ent in &m.entropies {
                    hf.fields.insert(ent.name.node.clone(), Ty::Entropy);
                }
            }
            TopItem::Stream(s) if s.name.node == hp.target.node => {
                let local = extend_local_params(&ctx.top_params, &s.params);
                for st in &s.states {
                    hf.fields
                        .insert(st.name.node.clone(), resolve_ty(&st.ty, &local, ctx)?);
                }
                for inp in &s.inputs {
                    hf.fields
                        .insert(inp.name.node.clone(), resolve_ty(&inp.ty, &local, ctx)?);
                }
                for out in &s.outputs {
                    hf.fields
                        .insert(out.name.node.clone(), resolve_ty(&out.ty, &local, ctx)?);
                }
                for ent in &s.entropies {
                    hf.fields.insert(ent.name.node.clone(), Ty::Entropy);
                }
            }
            TopItem::Relate(r) if r.name.node == hp.target.node => {
                let local = extend_local_params(&ctx.top_params, &r.params);
                hf.fields
                    .insert(r.lhs.name.node.clone(), resolve_ty(&r.lhs.ty, &local, ctx)?);
                hf.fields
                    .insert(r.rhs.name.node.clone(), resolve_ty(&r.rhs.ty, &local, ctx)?);
            }
            TopItem::Protocol(pr) if pr.name.node == hp.target.node => {
                let local = extend_local_params(&ctx.top_params, &pr.params);
                for st in &pr.states {
                    hf.fields
                        .insert(st.name.node.clone(), resolve_ty(&st.ty, &local, ctx)?);
                }
            }
            _ => {}
        }
    }

    env.hyper_target = Some(hf);
    env.check_hyper_body(&hp.body)
}

#[allow(dead_code)]
fn _unused_hashset(_: HashSet<String>) {}
