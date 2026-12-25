use std::collections::{BTreeMap, HashMap};
use std::fmt;

use crate::ast::{
    BinOp, BudgetClause, DeployBlock, DimExpr, Durability, Expr, HandlerStmt, LValue, LinearExpr,
    MachineSpec, OnHandler, PickTiePolicy, PureSpec, PureTiePolicy, ReplyKind, SpecError,
    SpecFile, Spanned, TopItem, TypeExpr,
};
use crate::token::Span;

pub const MAX_ARRAY_LEN: u64 = 1024;
pub const MAX_BITSET_WIDTH: u64 = 64;
pub const MAX_SEATS_CAP: u64 = 64;
pub const MIN_LEDGER_ACCOUNTS: u64 = 2;
pub const MAX_LEDGER_ACCOUNTS: u64 = 64;

pub const DEFAULT_PURE_BUDGET: BudgetSpec = BudgetSpec {
    max_steps_per_n: 64,
    max_steps_const: 256,
};

pub const DEFAULT_MACHINE_BUDGET: BudgetSpec = BudgetSpec {
    max_steps_per_n: 0,
    max_steps_const: 1024,
};

/// Resolved static type in Wrela.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Type {
    U64,
    Bool,
    Unit,
    ArrayU64 { min_len: u64, max_len: u64 },
    Bitset { width: u64 },
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::U64 => f.write_str("U64"),
            Self::Bool => f.write_str("Bool"),
            Self::Unit => f.write_str("Unit"),
            Self::ArrayU64 { min_len, max_len } if min_len == max_len => {
                write!(f, "Array<U64>[{min_len}]")
            }
            Self::ArrayU64 { min_len, max_len } => {
                write!(f, "Array<U64>[{min_len}..{max_len}]")
            }
            Self::Bitset { width } => write!(f, "Bitset<{width}>"),
        }
    }
}

/// Comparison operator matching `Wrela.Semantics.CmpOp`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl CmpOp {
    pub const fn flip(self) -> Self {
        match self {
            Self::Eq => Self::Eq,
            Self::Ne => Self::Ne,
            Self::Lt => Self::Gt,
            Self::Le => Self::Ge,
            Self::Gt => Self::Lt,
            Self::Ge => Self::Le,
        }
    }

    pub const fn negate(self) -> Self {
        match self {
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
            Self::Lt => Self::Ge,
            Self::Le => Self::Gt,
            Self::Gt => Self::Le,
            Self::Ge => Self::Lt,
        }
    }

    pub const fn from_binop(op: BinOp) -> Option<Self> {
        match op {
            BinOp::Eq => Some(Self::Eq),
            BinOp::Ne => Some(Self::Ne),
            BinOp::Lt => Some(Self::Lt),
            BinOp::Le => Some(Self::Le),
            BinOp::Gt => Some(Self::Gt),
            BinOp::Ge => Some(Self::Ge),
            _ => None,
        }
    }
}

/// Tie-breaking policy matching `Wrela.Semantics.TiePolicy`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TiePolicy {
    Any,
    Smallest,
    Largest,
}

impl From<PureTiePolicy> for TiePolicy {
    fn from(value: PureTiePolicy) -> Self {
        match value {
            PureTiePolicy::Any => Self::Any,
            PureTiePolicy::SmallestIndex => Self::Smallest,
            PureTiePolicy::LargestIndex => Self::Largest,
        }
    }
}

impl From<PickTiePolicy> for TiePolicy {
    fn from(value: PickTiePolicy) -> Self {
        match value {
            PickTiePolicy::Any => Self::Any,
            PickTiePolicy::Smallest => Self::Smallest,
            PickTiePolicy::Largest => Self::Largest,
        }
    }
}

/// Built-in pure specification family matching `Wrela.Semantics.PureTask`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PureTask {
    Argmin(TiePolicy),
    Argmax(TiePolicy),
    Contains(CmpOp),
    FirstIndex(CmpOp),
    CountPred(CmpOp),
    SumMod64,
}

/// Built-in stateful machine family matching `Wrela.Semantics.MachineTask`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MachineTask {
    Seats { cap: u64 },
    Ledger { accounts: u64 },
}

/// Linear step budget matching `Wrela.Semantics.BudgetSpec`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct BudgetSpec {
    pub max_steps_per_n: u64,
    pub max_steps_const: u64,
}

/// Semantically lowered Wrela specification matching `Wrela.Semantics.WrelaSpec`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum LoweredSpec {
    Pure {
        name: String,
        min_len: u64,
        max_len: u64,
        task: PureTask,
        budget: BudgetSpec,
    },
    Machine {
        name: String,
        task: MachineTask,
        budget: BudgetSpec,
    },
}

impl LoweredSpec {
    pub fn name(&self) -> &str {
        match self {
            Self::Pure { name, .. } | Self::Machine { name, .. } => name,
        }
    }

    pub fn budget(&self) -> BudgetSpec {
        match self {
            Self::Pure { budget, .. } | Self::Machine { budget, .. } => *budget,
        }
    }
}

/// Result of static typechecking, non-vacuity checking, and structural lowering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckOutput {
    pub spec_name: String,
    pub lowered: Option<LoweredSpec>,
    pub effective_budgets: Vec<LinearExpr>,
}

/// Typechecks `file`, runs automatic dead-guard and non-vacuity validation,
/// and performs structural AST lowering when the spec matches a built-in task.
pub fn check_file(file: &SpecFile) -> Result<CheckOutput, SpecError> {
    let mut primary_pure: Option<&PureSpec> = None;
    let mut primary_machine: Option<&MachineSpec> = None;
    let mut deploys: Vec<&DeployBlock> = Vec::new();

    for item in &file.items {
        match item {
            TopItem::Pure(p) => {
                if primary_pure.is_some() || primary_machine.is_some() {
                    return Err(SpecError::Parse {
                        span: p.span,
                        message: "expected at most one 'spec' or 'machine' declaration per file"
                            .to_string(),
                    });
                }
                primary_pure = Some(p);
            }
            TopItem::Machine(m) => {
                if primary_pure.is_some() || primary_machine.is_some() {
                    return Err(SpecError::Parse {
                        span: m.span,
                        message: "expected at most one 'spec' or 'machine' declaration per file"
                            .to_string(),
                    });
                }
                primary_machine = Some(m);
            }
            TopItem::Deploy(d) => deploys.push(d),
        }
    }

    if let Some(pure) = primary_pure {
        check_pure_spec(pure, &deploys)
    } else if let Some(machine) = primary_machine {
        check_machine_spec(machine, &deploys)
    } else {
        let span = deploys
            .first()
            .map_or(Span::new(1, 1, 0, 0), |d| d.span);
        Err(SpecError::VacuousSpec {
            span,
            message: "file contains 'deploy' without a matching 'spec' or 'machine'".to_string(),
        })
    }
}

struct Env {
    vars: HashMap<String, Type>,
    consts: HashMap<String, u64>,
    state_names: HashMap<String, Type>,
}

impl Env {
    fn new() -> Self {
        Self {
            vars: HashMap::new(),
            consts: HashMap::new(),
            state_names: HashMap::new(),
        }
    }

    fn insert_var(&mut self, name: &Spanned<String>, ty: Type) -> Result<(), SpecError> {
        if self.vars.contains_key(&name.node) {
            return Err(SpecError::DuplicateIdent {
                span: name.span,
                name: name.node.clone(),
            });
        }
        self.vars.insert(name.node.clone(), ty);
        Ok(())
    }

    fn with_bound_u64<T>(
        &mut self,
        name: &Spanned<String>,
        f: impl FnOnce(&mut Self) -> Result<T, SpecError>,
    ) -> Result<T, SpecError> {
        if self.vars.contains_key(&name.node) {
            return Err(SpecError::DuplicateIdent {
                span: name.span,
                name: name.node.clone(),
            });
        }
        self.vars.insert(name.node.clone(), Type::U64);
        let res = f(self);
        self.vars.remove(&name.node);
        res
    }
}

fn resolve_dim(dim: &Spanned<DimExpr>, params: &HashMap<String, u64>) -> Result<u64, SpecError> {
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

fn resolve_type(
    ty: &Spanned<TypeExpr>,
    params: &HashMap<String, u64>,
) -> Result<Type, SpecError> {
    match &ty.node {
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
                    message: format!(
                        "bitset width ({w}) must be in 1..={MAX_BITSET_WIDTH}"
                    ),
                });
            }
            Ok(Type::Bitset { width: w })
        }
    }
}

fn check_pure_spec(spec: &PureSpec, deploys: &[&DeployBlock]) -> Result<CheckOutput, SpecError> {
    if spec.inputs.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: spec.span,
            message: format!("pure spec '{}' must declare at least one input", spec.name.node),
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
            message: format!("pure spec '{}' has duplicate 'tie' clause", spec.name.node),
        });
    }

    let mut env = Env::new();
    let mut input_types = Vec::with_capacity(spec.inputs.len());
    for inp in &spec.inputs {
        let ty = resolve_type(&inp.ty, &env.consts)?;
        env.insert_var(&inp.name, ty)?;
        input_types.push((inp.name.node.clone(), ty));
    }

    let out_decl = &spec.outputs[0];
    let out_ty = resolve_type(&out_decl.ty, &env.consts)?;
    env.insert_var(&out_decl.name, out_ty)?;

    for ensure in &spec.ensures {
        let ty = check_expr(ensure, &mut env)?;
        if ty != Type::Bool {
            return Err(SpecError::Type {
                span: ensure.span,
                message: format!("'ensure' clause must have type Bool, found {ty}"),
            });
        }
    }

    check_guard_conjunction(&spec.ensures, &env, "ensure", true)?;

    let effective_budgets = check_budgets(&spec.name.node, &spec.budgets, deploys, &env)?;
    let budget = extract_budget(&spec.budgets, deploys, DEFAULT_PURE_BUDGET);

    let lowered = lower_pure_spec(
        spec,
        &input_types,
        (&out_decl.name.node, out_ty),
        budget,
    )?;

    if let Some(ref l) = lowered {
        verify_lowered_non_vacuity(l, spec.span)?;
    }

    Ok(CheckOutput {
        spec_name: spec.name.node.clone(),
        lowered,
        effective_budgets,
    })
}

fn check_machine_spec(
    spec: &MachineSpec,
    deploys: &[&DeployBlock],
) -> Result<CheckOutput, SpecError> {
    if spec.handlers.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: spec.span,
            message: format!(
                "machine '{}' must declare at least one 'on' handler",
                spec.name.node
            ),
        });
    }

    let mut env = Env::new();
    for p in &spec.params {
        env.insert_var(&p.name, Type::U64)?;
        env.consts.insert(p.name.node.clone(), p.value);
    }

    let mut state_decls: Vec<(String, Durability, Type, Option<&Spanned<Expr>>)> = Vec::new();
    for st in &spec.states {
        let ty = resolve_type(&st.ty, &env.consts)?;
        env.insert_var(&st.name, ty)?;
        env.state_names.insert(st.name.node.clone(), ty);
        if let Some(ref init) = st.init {
            check_assignable_expr(init, ty, &mut env)?;
        }
        state_decls.push((st.name.node.clone(), st.durability, ty, st.init.as_ref()));
    }

    for inv in &spec.invariants {
        let ty = check_expr(inv, &mut env)?;
        if ty != Type::Bool {
            return Err(SpecError::Type {
                span: inv.span,
                message: format!("'invariant' clause must have type Bool, found {ty}"),
            });
        }
    }
    if !spec.invariants.is_empty() {
        check_guard_conjunction(&spec.invariants, &env, "invariant", false)?;
    }

    let mut seen_handlers = HashMap::<String, Span>::new();
    for handler in &spec.handlers {
        if seen_handlers.contains_key(&handler.name.node) {
            return Err(SpecError::DuplicateIdent {
                span: handler.name.span,
                name: handler.name.node.clone(),
            });
        }
        seen_handlers.insert(handler.name.node.clone(), handler.name.span);
        check_handler(handler, &env)?;
    }

    let effective_budgets = check_budgets(&spec.name.node, &spec.budgets, deploys, &env)?;
    let budget = extract_budget(&spec.budgets, deploys, DEFAULT_MACHINE_BUDGET);

    let lowered = lower_machine_spec(spec, &state_decls, &env.consts, budget)?;

    if let Some(ref l) = lowered {
        verify_lowered_non_vacuity(l, spec.span)?;
    }

    Ok(CheckOutput {
        spec_name: spec.name.node.clone(),
        lowered,
        effective_budgets,
    })
}

fn check_handler(handler: &OnHandler, base_env: &Env) -> Result<(), SpecError> {
    let ok_ty = resolve_type(&handler.ok_type, &base_env.consts)?;

    let mut env = Env {
        vars: base_env.vars.clone(),
        consts: base_env.consts.clone(),
        state_names: base_env.state_names.clone(),
    };

    for p in &handler.params {
        let ty = resolve_type(&p.ty, &env.consts)?;
        env.insert_var(&p.name, ty)?;
    }

    let mut requires = Vec::new();
    let mut reply_count = 0usize;

    for stmt in &handler.body {
        match stmt {
            HandlerStmt::Require(expr) => {
                let ty = check_expr(expr, &mut env)?;
                if ty != Type::Bool {
                    return Err(SpecError::Type {
                        span: expr.span,
                        message: format!("'require' guard must have type Bool, found {ty}"),
                    });
                }
                requires.push(expr.clone());
            }
            HandlerStmt::Pick {
                var,
                lo,
                hi,
                pred,
                span,
                ..
            } => {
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
                env.insert_var(var, Type::U64)?;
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
            }
            HandlerStmt::Next { target, value, .. } => match target {
                LValue::Var(name) => {
                    let Some(&state_ty) = env.state_names.get(&name.node) else {
                        return Err(SpecError::UnboundIdent {
                            span: name.span,
                            name: name.node.clone(),
                        });
                    };
                    check_assignable_expr(value, state_ty, &mut env)?;
                }
                LValue::Index {
                    array,
                    index,
                    span,
                } => {
                    let Some(&state_ty) = env.state_names.get(&array.node) else {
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
                }
            },
            HandlerStmt::Reply { kind, span } => {
                reply_count += 1;
                if reply_count > 1 {
                    return Err(SpecError::Parse {
                        span: *span,
                        message: format!(
                            "handler '{}' has multiple 'reply' statements",
                            handler.name.node
                        ),
                    });
                }
                if let ReplyKind::Ok(expr) = kind {
                    check_assignable_expr(expr, ok_ty, &mut env)?;
                }
            }
            HandlerStmt::Label(_) => {}
        }
    }

    if reply_count == 0 {
        return Err(SpecError::MissingReply {
            span: handler.span,
            handler: handler.name.node.clone(),
        });
    }

    if !requires.is_empty() {
        check_guard_conjunction(&requires, &env, "require", false)?;
    }

    Ok(())
}

fn check_assignable_expr(
    expr: &Spanned<Expr>,
    expected: Type,
    env: &mut Env,
) -> Result<(), SpecError> {
    if let Type::Bitset { width } = expected
        && let Expr::Int(v) = expr.node {
            if width < 64 && v >= (1u64 << width) {
                return Err(SpecError::InvalidDomain {
                    span: expr.span,
                    message: format!(
                        "bitset literal 0x{v:x} sets bits outside Bitset<{width}>"
                    ),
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

fn check_budgets(
    spec_name: &str,
    inline_budgets: &[BudgetClause],
    deploys: &[&DeployBlock],
    env: &Env,
) -> Result<Vec<LinearExpr>, SpecError> {
    if inline_budgets.len() > 1 {
        return Err(SpecError::Parse {
            span: inline_budgets[1].span,
            message: format!("spec '{spec_name}' has duplicate 'budget' clause"),
        });
    }
    let mut all = Vec::new();
    for b in inline_budgets {
        validate_linear_expr(&b.expr, env)?;
        all.push(b.expr.clone());
    }
    let mut seen_deploy = false;
    for d in deploys {
        if d.name.node != spec_name {
            return Err(SpecError::UnboundIdent {
                span: d.name.span,
                name: d.name.node.clone(),
            });
        }
        if seen_deploy {
            return Err(SpecError::Parse {
                span: d.span,
                message: format!("duplicate 'deploy' block for '{spec_name}'"),
            });
        }
        seen_deploy = true;
        if !inline_budgets.is_empty() {
            return Err(SpecError::Parse {
                span: d.span,
                message: format!(
                    "spec '{spec_name}' cannot specify both an inline 'budget' clause and a 'deploy' block"
                ),
            });
        }
        if d.budgets.len() > 1 {
            return Err(SpecError::Parse {
                span: d.budgets[1].span,
                message: format!("deploy '{}' has duplicate 'budget' clause", d.name.node),
            });
        }
        for b in &d.budgets {
            validate_linear_expr(&b.expr, env)?;
            all.push(b.expr.clone());
        }
    }
    Ok(all)
}

fn validate_linear_expr(linear: &LinearExpr, env: &Env) -> Result<(), SpecError> {
    if linear.per_n == 0 && linear.constant == 0 {
        return Err(SpecError::InvalidDomain {
            span: linear.span,
            message: "step budget must allow at least 1 step (cannot be 0)".to_string(),
        });
    }
    if let Some(ref arr) = linear.array_ident {
        let Some(&ty) = env.vars.get(&arr.node) else {
            return Err(SpecError::UnboundIdent {
                span: arr.span,
                name: arr.node.clone(),
            });
        };
        if !matches!(ty, Type::ArrayU64 { .. }) {
            return Err(SpecError::Type {
                span: arr.span,
                message: format!(
                    "budget 'len({})' requires Array<U64>, found {ty}",
                    arr.node
                ),
            });
        }
    }
    Ok(())
}

fn extract_budget(
    inline_budgets: &[BudgetClause],
    deploys: &[&DeployBlock],
    default: BudgetSpec,
) -> BudgetSpec {
    for d in deploys.iter().rev() {
        if let Some(b) = d.budgets.last() {
            return BudgetSpec {
                max_steps_per_n: b.expr.per_n,
                max_steps_const: b.expr.constant,
            };
        }
    }
    if let Some(b) = inline_budgets.last() {
        return BudgetSpec {
            max_steps_per_n: b.expr.per_n,
            max_steps_const: b.expr.constant,
        };
    }
    default
}

fn check_expr(expr: &Spanned<Expr>, env: &mut Env) -> Result<Type, SpecError> {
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
                    message: format!("cannot index '{}' of non-array type {arr_ty}", array.node),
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
            let t_ty = check_expr(target, env)?;
            if !matches!(t_ty, Type::Bitset { .. } | Type::U64) {
                return Err(SpecError::Type {
                    span: target.span,
                    message: format!(
                        "bit mutation first argument must be Bitset or U64, found {t_ty}"
                    ),
                });
            }
            let i_ty = check_expr(index, env)?;
            if i_ty != Type::U64 {
                return Err(SpecError::Type {
                    span: index.span,
                    message: format!("bit mutation index must have type U64, found {i_ty}"),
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
            env.with_bound_u64(var, |inner| {
                let b_ty = check_expr(body, inner)?;
                if b_ty != Type::Bool {
                    return Err(SpecError::Type {
                        span: body.span,
                        message: format!("'count' predicate must have type Bool, found {b_ty}"),
                    });
                }
                Ok(())
            })?;
            Ok(Type::U64)
        }
        Expr::Not(inner) => {
            let ty = check_expr(inner, env)?;
            if ty != Type::Bool {
                return Err(SpecError::Type {
                    span: inner.span,
                    message: format!("logical '!' requires Bool, found {ty}"),
                });
            }
            Ok(Type::Bool)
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
            env.with_bound_u64(var, |inner| {
                let b_ty = check_expr(body, inner)?;
                if b_ty != Type::Bool {
                    return Err(SpecError::Type {
                        span: body.span,
                        message: format!("'{kind}' body must have type Bool, found {b_ty}"),
                    });
                }
                Ok(())
            })?;
            Ok(Type::Bool)
        }
        Expr::Binary { op, lhs, rhs } => {
            let lty = check_expr(lhs, env)?;
            let rty = check_expr(rhs, env)?;
            match op {
                BinOp::Iff | BinOp::Implies | BinOp::Or | BinOp::And => {
                    if lty != Type::Bool || rty != Type::Bool {
                        return Err(SpecError::Type {
                            span: expr.span,
                            message: format!(
                                "boolean operator {:?} requires Bool operands, found {lty} and {rty}",
                                op
                            ),
                        });
                    }
                    Ok(Type::Bool)
                }
                BinOp::Eq | BinOp::Ne => {
                    if lty != rty {
                        return Err(SpecError::Type {
                            span: expr.span,
                            message: format!(
                                "equality comparison requires matching types, found {lty} and {rty}"
                            ),
                        });
                    }
                    Ok(Type::Bool)
                }
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    if lty != Type::U64 || rty != Type::U64 {
                        return Err(SpecError::Type {
                            span: expr.span,
                            message: format!(
                                "ordering comparison {:?} requires U64 operands, found {lty} and {rty}",
                                op
                            ),
                        });
                    }
                    Ok(Type::Bool)
                }
                BinOp::Add | BinOp::Sub | BinOp::Mul => {
                    if lty != Type::U64 || rty != Type::U64 {
                        return Err(SpecError::Type {
                            span: expr.span,
                            message: format!(
                                "arithmetic operator {:?} requires U64 operands, found {lty} and {rty}",
                                op
                            ),
                        });
                    }
                    Ok(Type::U64)
                }
            }
        }
    }
}

fn check_non_empty_const_range(
    lo: &Spanned<Expr>,
    hi: &Spanned<Expr>,
    env: &Env,
    span: Span,
    kind: &str,
) -> Result<(), SpecError> {
    if let (Some(lo_val), Some(hi_val)) = (eval_const_u64(&lo.node, env), eval_const_u64(&hi.node, env))
        && lo_val >= hi_val {
            return Err(SpecError::DeadGuard {
                span,
                message: format!("empty constant '{kind}' range {lo_val}..{hi_val}"),
            });
        }
    Ok(())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TrivialTruth {
    AlwaysFalse,
    AlwaysTrue,
    Unknown,
}

fn eval_const_u64(expr: &Expr, env: &Env) -> Option<u64> {
    match expr {
        Expr::Int(v) => Some(*v),
        Expr::Var(name) => env.consts.get(name).copied(),
        Expr::Len(ident) => match env.vars.get(&ident.node) {
            Some(Type::ArrayU64 { min_len, max_len }) if min_len == max_len => Some(*min_len),
            _ => None,
        },
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_const_u64(&lhs.node, env)?;
            let r = eval_const_u64(&rhs.node, env)?;
            match op {
                BinOp::Add => l.checked_add(r),
                BinOp::Sub => l.checked_sub(r),
                BinOp::Mul => l.checked_mul(r),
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
        (Expr::Len(x), Expr::Len(y)) | (Expr::Sum(x), Expr::Sum(y)) => x.node == y.node,
        (
            Expr::Index { array: a1, index: i1 },
            Expr::Index { array: a2, index: i2 },
        ) => a1.node == a2.node && expr_eq_structural(&i1.node, &i2.node),
        (
            Expr::Bit { target: t1, index: i1 },
            Expr::Bit { target: t2, index: i2 },
        )
        | (
            Expr::SetBit { target: t1, index: i1 },
            Expr::SetBit { target: t2, index: i2 },
        )
        | (
            Expr::ClearBit { target: t1, index: i1 },
            Expr::ClearBit { target: t2, index: i2 },
        ) => expr_eq_structural(&t1.node, &t2.node) && expr_eq_structural(&i1.node, &i2.node),
        (Expr::Popcount(x), Expr::Popcount(y)) | (Expr::Not(x), Expr::Not(y)) => {
            expr_eq_structural(&x.node, &y.node)
        }
        (
            Expr::Binary { op: o1, lhs: l1, rhs: r1 },
            Expr::Binary { op: o2, lhs: l2, rhs: r2 },
        ) => o1 == o2 && expr_eq_structural(&l1.node, &l2.node) && expr_eq_structural(&r1.node, &r2.node),
        (
            Expr::Forall { var: v1, lo: lo1, hi: hi1, body: b1 },
            Expr::Forall { var: v2, lo: lo2, hi: hi2, body: b2 },
        )
        | (
            Expr::Exists { var: v1, lo: lo1, hi: hi1, body: b1 },
            Expr::Exists { var: v2, lo: lo2, hi: hi2, body: b2 },
        )
        | (
            Expr::Count { var: v1, lo: lo1, hi: hi1, body: b1 },
            Expr::Count { var: v2, lo: lo2, hi: hi2, body: b2 },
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

fn eval_trivial_truth(expr: &Expr, env: &Env) -> TrivialTruth {
    match expr {
        Expr::Bool(true) => TrivialTruth::AlwaysTrue,
        Expr::Bool(false) => TrivialTruth::AlwaysFalse,
        Expr::Not(inner) => match eval_trivial_truth(&inner.node, env) {
            TrivialTruth::AlwaysTrue => TrivialTruth::AlwaysFalse,
            TrivialTruth::AlwaysFalse => TrivialTruth::AlwaysTrue,
            TrivialTruth::Unknown => TrivialTruth::Unknown,
        },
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
                // Check constant U64 comparisons
                if let (Some(lv), Some(rv)) =
                    (eval_const_u64(&lhs.node, env), eval_const_u64(&rhs.node, env))
                {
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
                // Unsigned U64 lower-bound tautologies/contradictions against 0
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
                // Unsigned U64 upper-bound tautologies/contradictions against u64::MAX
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
                // Boolean constant equality
                if let (TrivialTruth::AlwaysTrue | TrivialTruth::AlwaysFalse, TrivialTruth::AlwaysTrue | TrivialTruth::AlwaysFalse) =
                    (eval_trivial_truth(&lhs.node, env), eval_trivial_truth(&rhs.node, env))
                {
                    let same = eval_trivial_truth(&lhs.node, env) == eval_trivial_truth(&rhs.node, env);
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
                // Reflexive comparisons on syntactically identical pure expressions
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
        && expr_eq_structural(&inner.node, b) {
            return true;
        }
    if let Expr::Not(inner) = b
        && expr_eq_structural(a, &inner.node) {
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
        && let (Some(c1), Some(c2)) = (CmpOp::from_binop(*op1), CmpOp::from_binop(*op2)) {
            let same_dir = expr_eq_structural(&l1.node, &l2.node)
                && expr_eq_structural(&r1.node, &r2.node);
            let rev_dir = expr_eq_structural(&l1.node, &r2.node)
                && expr_eq_structural(&r1.node, &l2.node);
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
        let same_dir = expr_eq_structural(&l1.node, &l2.node)
            && expr_eq_structural(&r1.node, &r2.node);
        let rev_dir = expr_eq_structural(&l1.node, &r2.node)
            && expr_eq_structural(&r1.node, &l2.node);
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

fn check_guard_conjunction(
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

    // Check pairwise contradictions across conjuncts.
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

    // Track simple U64 variable constant intervals [lo, hi] and disequalities x != c.
    let mut intervals: BTreeMap<String, (u64, u64)> = BTreeMap::new();
    let mut neq_consts: Vec<(String, u64, Span)> = Vec::new();
    let mut neq_vars: Vec<(String, String, Span)> = Vec::new();

    for atom in &atoms {
        if let Expr::Binary { op, lhs, rhs } = &atom.node
            && let Some(cmp) = CmpOp::from_binop(*op) {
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
            && lo == hi && lo == c {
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
            && la == ha && lb == hb && la == lb {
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
            message: format!("all '{kind}' clauses are trivially true (no invalid output witness)"),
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
            if c == 0 {
                return Err(SpecError::DeadGuard {
                    span,
                    message: format!("unsigned guard '{var} < 0' is unsatisfiable"),
                });
            }
            entry.1 = entry.1.min(c - 1);
        }
        CmpOp::Le => {
            entry.1 = entry.1.min(c);
        }
        CmpOp::Gt => {
            if c == u64::MAX {
                return Err(SpecError::DeadGuard {
                    span,
                    message: format!("unsigned guard '{var} > u64::MAX' is unsatisfiable"),
                });
            }
            entry.0 = entry.0.max(c + 1);
        }
        CmpOp::Ge => {
            entry.0 = entry.0.max(c);
        }
    }
    if entry.0 > entry.1 {
        return Err(SpecError::DeadGuard {
            span,
            message: format!("guards on '{var}' leave an empty interval"),
        });
    }
    Ok(())
}

fn verify_lowered_non_vacuity(lowered: &LoweredSpec, span: Span) -> Result<(), SpecError> {
    match lowered {
        LoweredSpec::Pure {
            min_len, max_len, ..
        } => {
            if *min_len == 0 || *min_len > *max_len || *max_len > MAX_ARRAY_LEN {
                return Err(SpecError::InvalidDomain {
                    span,
                    message: format!(
                        "pure spec domain [{min_len}..{max_len}] violates 1 <= min_len <= max_len <= {MAX_ARRAY_LEN}"
                    ),
                });
            }
        }
        LoweredSpec::Machine { task, .. } => match task {
            MachineTask::Seats { cap } => {
                if *cap == 0 || *cap > MAX_SEATS_CAP {
                    return Err(SpecError::InvalidDomain {
                        span,
                        message: format!(
                            "seats capacity ({cap}) must satisfy 1 <= cap <= {MAX_SEATS_CAP}"
                        ),
                    });
                }
            }
            MachineTask::Ledger { accounts } => {
                if *accounts < MIN_LEDGER_ACCOUNTS || *accounts > MAX_LEDGER_ACCOUNTS {
                    return Err(SpecError::InvalidDomain {
                        span,
                        message: format!(
                            "ledger accounts ({accounts}) must satisfy {MIN_LEDGER_ACCOUNTS} <= accounts <= {MAX_LEDGER_ACCOUNTS}"
                        ),
                    });
                }
            }
        },
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Structural AST Lowering (purely by clause shape, NEVER by spec/file name!)
// ---------------------------------------------------------------------------

fn lower_pure_spec(
    spec: &PureSpec,
    inputs: &[(String, Type)],
    output: (&str, Type),
    budget: BudgetSpec,
) -> Result<Option<LoweredSpec>, SpecError> {
    let mut conjuncts: Vec<&Spanned<Expr>> = Vec::new();
    for e in &spec.ensures {
        flatten_and(e, &mut conjuncts);
    }
    let explicit_tie = spec.ties.first().map(|t| TiePolicy::from(t.node));

    // Single-array input families: SumMod64, Argmin, Argmax
    if inputs.len() == 1
        && let (arr, Type::ArrayU64 { min_len, max_len }) = (&inputs[0].0, inputs[0].1)
            && output.1 == Type::U64 {
                if explicit_tie.is_none() && match_sum_mod64(&conjuncts, arr, output.0) {
                    return Ok(Some(LoweredSpec::Pure {
                        name: spec.name.node.clone(),
                        min_len,
                        max_len,
                        task: PureTask::SumMod64,
                        budget,
                    }));
                }
                if let Some(task) = match_argmin_or_argmax(&conjuncts, arr, output.0, explicit_tie) {
                    return Ok(Some(LoweredSpec::Pure {
                        name: spec.name.node.clone(),
                        min_len,
                        max_len,
                        task,
                        budget,
                    }));
                }
            }

    // Array + scalar U64 input families: Contains, CountPred, FirstIndex
    if inputs.len() == 2 {
        let pair = match (inputs[0].1, inputs[1].1) {
            (Type::ArrayU64 { min_len, max_len }, Type::U64) => {
                Some((inputs[0].0.as_str(), min_len, max_len, inputs[1].0.as_str()))
            }
            (Type::U64, Type::ArrayU64 { min_len, max_len }) => {
                Some((inputs[1].0.as_str(), min_len, max_len, inputs[0].0.as_str()))
            }
            _ => None,
        };
        if let Some((arr, min_len, max_len, scalar)) = pair {
            if output.1 == Type::Bool && explicit_tie.is_none()
                && let Some(op) = match_contains(&conjuncts, arr, scalar, output.0) {
                    return Ok(Some(LoweredSpec::Pure {
                        name: spec.name.node.clone(),
                        min_len,
                        max_len,
                        task: PureTask::Contains(op),
                        budget,
                    }));
                }
            if output.1 == Type::U64 {
                if explicit_tie.is_none()
                    && let Some(op) = match_contains_u64(&conjuncts, arr, scalar, output.0) {
                        return Ok(Some(LoweredSpec::Pure {
                            name: spec.name.node.clone(),
                            min_len,
                            max_len,
                            task: PureTask::Contains(op),
                            budget,
                        }));
                    }
                if explicit_tie.is_none()
                    && let Some(op) = match_count_pred(&conjuncts, arr, scalar, output.0) {
                        return Ok(Some(LoweredSpec::Pure {
                            name: spec.name.node.clone(),
                            min_len,
                            max_len,
                            task: PureTask::CountPred(op),
                            budget,
                        }));
                    }
                if matches!(explicit_tie, None | Some(TiePolicy::Smallest))
                    && let Some(op) = match_first_index(&conjuncts, arr, scalar, output.0) {
                        return Ok(Some(LoweredSpec::Pure {
                            name: spec.name.node.clone(),
                            min_len,
                            max_len,
                            task: PureTask::FirstIndex(op),
                            budget,
                        }));
                    }
            }
        }
    }

    Ok(None)
}

fn is_var(expr: &Expr, name: &str) -> bool {
    matches!(expr, Expr::Var(v) if v == name)
}

fn is_zero(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(0))
}

fn is_len(expr: &Expr, arr: &str) -> bool {
    matches!(expr, Expr::Len(a) if a.node == arr)
}

fn is_arr_idx(expr: &Expr, arr: &str, idx_var: &str) -> bool {
    matches!(expr, Expr::Index { array, index } if array.node == arr && is_var(&index.node, idx_var))
}

fn is_var_cmp(expr: &Expr, lhs_fn: impl Fn(&Expr) -> bool, rhs_fn: impl Fn(&Expr) -> bool) -> Option<CmpOp> {
    if let Expr::Binary { op, lhs, rhs } = expr {
        let cmp = CmpOp::from_binop(*op)?;
        if lhs_fn(&lhs.node) && rhs_fn(&rhs.node) {
            return Some(cmp);
        }
        if rhs_fn(&lhs.node) && lhs_fn(&rhs.node) {
            return Some(cmp.flip());
        }
    }
    None
}

fn match_arr_cmp_scalar(expr: &Expr, arr: &str, idx_var: &str, scalar: &str) -> Option<CmpOp> {
    if let Expr::Not(inner) = expr {
        return match_arr_cmp_scalar(&inner.node, arr, idx_var, scalar).map(CmpOp::negate);
    }
    is_var_cmp(
        expr,
        |e| is_arr_idx(e, arr, idx_var),
        |e| is_var(e, scalar),
    )
}

fn match_arr_elem_cmp(expr: &Expr, arr: &str, idx1: &str, idx2: &str) -> Option<CmpOp> {
    if let Expr::Not(inner) = expr {
        return match_arr_elem_cmp(&inner.node, arr, idx1, idx2).map(CmpOp::negate);
    }
    is_var_cmp(
        expr,
        |e| is_arr_idx(e, arr, idx1),
        |e| is_arr_idx(e, arr, idx2),
    )
}

fn set_once<T: PartialEq>(slot: &mut Option<T>, val: T) -> bool {
    match slot {
        Some(prev) => *prev == val,
        None => {
            *slot = Some(val);
            true
        }
    }
}

fn is_add_of(expr: &Expr, a_fn: impl Fn(&Expr) -> bool, b_fn: impl Fn(&Expr) -> bool) -> bool {
    matches!(
        expr,
        Expr::Binary { op: BinOp::Add, lhs, rhs }
            if (a_fn(&lhs.node) && b_fn(&rhs.node)) || (b_fn(&lhs.node) && a_fn(&rhs.node))
    )
}

fn is_var_plus_one(expr: &Expr, name: &str) -> bool {
    is_add_of(expr, |e| is_var(e, name), |e| matches!(e, Expr::Int(1)))
}

fn match_sum_mod64(conjuncts: &[&Spanned<Expr>], arr: &str, out: &str) -> bool {
    if conjuncts.is_empty() {
        return false;
    }
    conjuncts.iter().all(|c| {
        matches!(
            &c.node,
            Expr::Binary { op: BinOp::Eq, lhs, rhs }
                if (is_var(&lhs.node, out) && matches!(&rhs.node, Expr::Sum(a) if a.node == arr))
                    || (is_var(&rhs.node, out) && matches!(&lhs.node, Expr::Sum(a) if a.node == arr))
        )
    })
}

fn match_argmin_or_argmax(
    conjuncts: &[&Spanned<Expr>],
    arr: &str,
    out: &str,
    explicit_tie: Option<TiePolicy>,
) -> Option<PureTask> {
    let mut has_bound = false;
    let mut direction: Option<bool> = None; // Some(true) = argmin, Some(false) = argmax
    let mut inferred_tie: Option<TiePolicy> = None;
    let mut tie_strict_cmps: Vec<CmpOp> = Vec::new();

    for c in conjuncts {
        // out < len(arr)
        if is_var_cmp(&c.node, |e| is_var(e, out), |e| is_len(e, arr)) == Some(CmpOp::Lt) {
            has_bound = true;
            continue;
        }
        // forall j in 0..len(arr): xs[out] <= xs[j]  (or >= for argmax)
        if let Expr::Forall { var, lo, hi, body } = &c.node {
            let j = var.node.as_str();
            if is_zero(&lo.node) && is_len(&hi.node, arr) {
                match match_arr_elem_cmp(&body.node, arr, out, j) {
                    Some(CmpOp::Le) => {
                        if !set_once(&mut direction, true) {
                            return None;
                        }
                        continue;
                    }
                    Some(CmpOp::Ge) => {
                        if !set_once(&mut direction, false) {
                            return None;
                        }
                        continue;
                    }
                    _ => {}
                }
                // Optional tie-breaking clause:
                // forall j in 0..len(arr): (xs[j] == xs[out] -> out <= j)  [smallest]
                // or (xs[j] == xs[out] -> j <= out) [largest]
                if let Expr::Binary {
                    op: BinOp::Implies,
                    lhs,
                    rhs,
                } = &body.node
                    && match_arr_elem_cmp(&lhs.node, arr, out, j) == Some(CmpOp::Eq) {
                        match is_var_cmp(&rhs.node, |e| is_var(e, out), |e| is_var(e, j)) {
                            Some(CmpOp::Le) => {
                                if !set_once(&mut inferred_tie, TiePolicy::Smallest) {
                                    return None;
                                }
                                continue;
                            }
                            Some(CmpOp::Ge) => {
                                if !set_once(&mut inferred_tie, TiePolicy::Largest) {
                                    return None;
                                }
                                continue;
                            }
                            _ => {}
                        }
                    }
            }
            // forall j in 0..out: xs[out] < xs[j] (argmin smallest) / xs[out] > xs[j] (argmax smallest) / xs[j] != xs[out]
            if is_zero(&lo.node)
                && is_var(&hi.node, out)
                && let Some(op @ (CmpOp::Lt | CmpOp::Gt | CmpOp::Ne)) =
                    match_arr_elem_cmp(&body.node, arr, out, j)
            {
                if !set_once(&mut inferred_tie, TiePolicy::Smallest) {
                    return None;
                }
                tie_strict_cmps.push(op);
                continue;
            }
            // forall j in out + 1..len(arr): xs[out] < xs[j] / xs[out] > xs[j] / xs[j] != xs[out]
            if is_var_plus_one(&lo.node, out)
                && is_len(&hi.node, arr)
                && let Some(op @ (CmpOp::Lt | CmpOp::Gt | CmpOp::Ne)) =
                    match_arr_elem_cmp(&body.node, arr, out, j)
            {
                if !set_once(&mut inferred_tie, TiePolicy::Largest) {
                    return None;
                }
                tie_strict_cmps.push(op);
                continue;
            }
        }
        // Unrecognized ensure clause -> do not misclassify!
        return None;
    }

    if !has_bound {
        return None;
    }
    let is_min = direction?;
    for op in tie_strict_cmps {
        let valid = if is_min {
            matches!(op, CmpOp::Lt | CmpOp::Ne)
        } else {
            matches!(op, CmpOp::Gt | CmpOp::Ne)
        };
        if !valid {
            return None;
        }
    }
    let tie = match (explicit_tie, inferred_tie) {
        (Some(e), Some(i)) if e != i => return None,
        (Some(e), _) => e,
        (None, Some(i)) => i,
        (None, None) => TiePolicy::Any,
    };
    Some(if is_min {
        PureTask::Argmin(tie)
    } else {
        PureTask::Argmax(tie)
    })
}

fn match_exists_over_full_array(expr: &Expr, arr: &str, scalar: &str) -> Option<CmpOp> {
    match expr {
        Expr::Exists { var, lo, hi, body } if is_zero(&lo.node) && is_len(&hi.node, arr) => {
            match_arr_cmp_scalar(&body.node, arr, &var.node, scalar)
        }
        Expr::Not(inner) => match &inner.node {
            Expr::Forall { var, lo, hi, body } if is_zero(&lo.node) && is_len(&hi.node, arr) => {
                match_arr_cmp_scalar(&body.node, arr, &var.node, scalar).map(CmpOp::negate)
            }
            _ => None,
        },
        _ => None,
    }
}

fn match_forall_not_over_range(
    expr: &Expr,
    arr: &str,
    scalar: &str,
    hi_match: impl Fn(&Expr) -> bool,
) -> Option<CmpOp> {
    match expr {
        Expr::Forall { var, lo, hi, body } if is_zero(&lo.node) && hi_match(&hi.node) => {
            match_arr_cmp_scalar(&body.node, arr, &var.node, scalar).map(CmpOp::negate)
        }
        Expr::Not(inner) => match &inner.node {
            Expr::Exists { var, lo, hi, body } if is_zero(&lo.node) && hi_match(&hi.node) => {
                match_arr_cmp_scalar(&body.node, arr, &var.node, scalar)
            }
            _ => None,
        },
        _ => None,
    }
}

fn is_var_eq_u64(expr: &Expr, name: &str, val: u64) -> bool {
    matches!(
        expr,
        Expr::Binary { op: BinOp::Eq, lhs, rhs }
            if (is_var(&lhs.node, name) && matches!(rhs.node, Expr::Int(v) if v == val))
                || (is_var(&rhs.node, name) && matches!(lhs.node, Expr::Int(v) if v == val))
    )
}

fn is_bool_u64_bound(expr: &Expr, name: &str) -> bool {
    if matches!(
        is_var_cmp(expr, |e| is_var(e, name), |e| matches!(e, Expr::Int(1))),
        Some(CmpOp::Le)
    ) || matches!(
        is_var_cmp(expr, |e| is_var(e, name), |e| matches!(e, Expr::Int(2))),
        Some(CmpOp::Lt)
    ) {
        return true;
    }
    matches!(
        expr,
        Expr::Binary { op: BinOp::Or, lhs, rhs }
            if (is_var_eq_u64(&lhs.node, name, 0) && is_var_eq_u64(&rhs.node, name, 1))
                || (is_var_eq_u64(&lhs.node, name, 1) && is_var_eq_u64(&rhs.node, name, 0))
    )
}

fn match_contains_u64(
    conjuncts: &[&Spanned<Expr>],
    arr: &str,
    scalar: &str,
    out: &str,
) -> Option<CmpOp> {
    if conjuncts.len() != 2 {
        return None;
    }
    let mut has_bound = false;
    let mut matched_op = None;
    for c in conjuncts {
        if is_bool_u64_bound(&c.node, out) {
            has_bound = true;
            continue;
        }
        if let Expr::Binary {
            op: BinOp::Iff | BinOp::Eq,
            lhs,
            rhs,
        } = &c.node
        {
            if is_var_eq_u64(&lhs.node, out, 1) {
                matched_op = match_exists_over_full_array(&rhs.node, arr, scalar);
            } else if is_var_eq_u64(&rhs.node, out, 1) {
                matched_op = match_exists_over_full_array(&lhs.node, arr, scalar);
            } else if is_var_eq_u64(&lhs.node, out, 0) {
                matched_op = match_forall_not_over_range(&rhs.node, arr, scalar, |e| is_len(e, arr));
            } else if is_var_eq_u64(&rhs.node, out, 0) {
                matched_op = match_forall_not_over_range(&lhs.node, arr, scalar, |e| is_len(e, arr));
            }
        }
    }
    if has_bound { matched_op } else { None }
}

fn match_contains(conjuncts: &[&Spanned<Expr>], arr: &str, scalar: &str, out: &str) -> Option<CmpOp> {
    if conjuncts.len() == 1
        && let Expr::Binary {
            op: BinOp::Iff | BinOp::Eq,
            lhs,
            rhs,
        } = &conjuncts[0].node
        {
            if is_var(&lhs.node, out) {
                return match_exists_over_full_array(&rhs.node, arr, scalar);
            }
            if is_var(&rhs.node, out) {
                return match_exists_over_full_array(&lhs.node, arr, scalar);
            }
            if let Expr::Not(inner) = &lhs.node
                && is_var(&inner.node, out) {
                    return match_forall_not_over_range(&rhs.node, arr, scalar, |e| is_len(e, arr));
                }
            if let Expr::Not(inner) = &rhs.node
                && is_var(&inner.node, out) {
                    return match_forall_not_over_range(&lhs.node, arr, scalar, |e| is_len(e, arr));
                }
        }
    if conjuncts.len() == 2 {
        let mut forward = None;
        let mut backward = None;
        for c in conjuncts {
            if let Expr::Binary {
                op: BinOp::Implies,
                lhs,
                rhs,
            } = &c.node
            {
                if is_var(&lhs.node, out) {
                    forward = match_exists_over_full_array(&rhs.node, arr, scalar);
                } else if is_var(&rhs.node, out) {
                    backward = match_exists_over_full_array(&lhs.node, arr, scalar);
                }
            }
        }
        if forward.is_some() && forward == backward {
            return forward;
        }
    }
    None
}

fn match_count_pred(
    conjuncts: &[&Spanned<Expr>],
    arr: &str,
    scalar: &str,
    out: &str,
) -> Option<CmpOp> {
    let mut found_op: Option<CmpOp> = None;
    for c in conjuncts {
        // Optional redundant bound `out <= len(arr)`
        if is_var_cmp(&c.node, |e| is_var(e, out), |e| is_len(e, arr)) == Some(CmpOp::Le) {
            continue;
        }
        if let Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } = &c.node
        {
            let count_expr = if is_var(&lhs.node, out) {
                &rhs.node
            } else if is_var(&rhs.node, out) {
                &lhs.node
            } else {
                return None;
            };
            if let Expr::Count { var, lo, hi, body } = count_expr
                && is_zero(&lo.node) && is_len(&hi.node, arr) {
                    let op = match_arr_cmp_scalar(&body.node, arr, &var.node, scalar)?;
                    if let Some(prev) = found_op
                        && prev != op {
                            return None;
                        }
                    found_op = Some(op);
                    continue;
                }
        }
        return None;
    }
    found_op
}

fn match_first_index_hit_branch(expr: &Spanned<Expr>, arr: &str, scalar: &str, out: &str) -> Option<CmpOp> {
    let mut parts = Vec::new();
    flatten_and(expr, &mut parts);
    let mut has_lt = false;
    let mut hit_op: Option<CmpOp> = None;
    let mut prefix_op: Option<CmpOp> = None;

    for p in parts {
        if is_var_cmp(&p.node, |e| is_var(e, out), |e| is_len(e, arr)) == Some(CmpOp::Lt) {
            has_lt = true;
            continue;
        }
        if let Some(op) = match_arr_cmp_scalar(&p.node, arr, out, scalar) {
            if !set_once(&mut hit_op, op) {
                return None;
            }
            continue;
        }
        if let Some(op) = match_forall_not_over_range(&p.node, arr, scalar, |e| is_var(e, out)) {
            if !set_once(&mut prefix_op, op) {
                return None;
            }
            continue;
        }
        return None;
    }
    if has_lt && hit_op.is_some() && hit_op == prefix_op {
        hit_op
    } else {
        None
    }
}

fn match_first_index_miss_branch(expr: &Spanned<Expr>, arr: &str, scalar: &str, out: &str) -> Option<CmpOp> {
    let mut parts = Vec::new();
    flatten_and(expr, &mut parts);
    let mut has_eq = false;
    let mut miss_op: Option<CmpOp> = None;

    for p in parts {
        if is_var_cmp(&p.node, |e| is_var(e, out), |e| is_len(e, arr)) == Some(CmpOp::Eq) {
            has_eq = true;
            continue;
        }
        if let Some(op) = match_forall_not_over_range(&p.node, arr, scalar, |e| is_len(e, arr)) {
            if !set_once(&mut miss_op, op) {
                return None;
            }
            continue;
        }
        return None;
    }
    if has_eq {
        miss_op
    } else {
        None
    }
}

fn match_first_index(
    conjuncts: &[&Spanned<Expr>],
    arr: &str,
    scalar: &str,
    out: &str,
) -> Option<CmpOp> {
    // Form A: disjunction `(hit) || (miss)` with optional `out <= len(arr)`
    {
        let mut disj_op: Option<CmpOp> = None;
        let mut all_ok = true;
        for c in conjuncts {
            if is_var_cmp(&c.node, |e| is_var(e, out), |e| is_len(e, arr)) == Some(CmpOp::Le) {
                continue;
            }
            if let Expr::Binary {
                op: BinOp::Or,
                lhs,
                rhs,
            } = &c.node
            {
                if let (Some(op1), Some(op2)) = (
                    match_first_index_hit_branch(lhs, arr, scalar, out),
                    match_first_index_miss_branch(rhs, arr, scalar, out),
                )
                    && op1 == op2
                {
                    if !set_once(&mut disj_op, op1) {
                        all_ok = false;
                        break;
                    }
                    continue;
                }
                if let (Some(op1), Some(op2)) = (
                    match_first_index_miss_branch(lhs, arr, scalar, out),
                    match_first_index_hit_branch(rhs, arr, scalar, out),
                )
                    && op1 == op2
                {
                    if !set_once(&mut disj_op, op1) {
                        all_ok = false;
                        break;
                    }
                    continue;
                }
            }
            all_ok = false;
            break;
        }
        if all_ok
            && let Some(op) = disj_op {
                return Some(op);
            }
    }

    // Form B: factored clauses
    // - explicit bound: `out <= len(arr)` (required unless bidirectional `<->` covers BOTH `out < len(arr)` and `out == len(arr)`)
    // - hit/miss link: (out < len(arr)) <-> exists j in 0..len(arr): pred(j)
    //   OR (out == len(arr)) <-> forall j in 0..len(arr): !pred(j)
    //   OR (exists j in 0..len(arr): pred(j)) -> out < len(arr)
    // - hit property: (out < len(arr)) -> pred(out)  OR  out == len(arr) || pred(out)
    // - minimality: forall j in 0..out: !pred(j)
    let mut has_le_bound = false;
    let mut has_lt_iff = false;
    let mut has_eq_iff = false;
    let mut exists_op: Option<CmpOp> = None;
    let mut hit_prop_op: Option<CmpOp> = None;
    let mut prefix_op: Option<CmpOp> = None;

    for c in conjuncts {
        if is_var_cmp(&c.node, |e| is_var(e, out), |e| is_len(e, arr)) == Some(CmpOp::Le) {
            has_le_bound = true;
            continue;
        }
        // Minimality: forall j in 0..out: !pred(j)
        if let Some(op) = match_forall_not_over_range(&c.node, arr, scalar, |e| is_var(e, out)) {
            if !set_once(&mut prefix_op, op) {
                return None;
            }
            continue;
        }
        // Minimality variant: forall j in 0..len(arr): (j < out -> !pred(j))
        if let Expr::Forall { var, lo, hi, body } = &c.node
            && is_zero(&lo.node) && is_len(&hi.node, arr)
                && let Expr::Binary {
                    op: BinOp::Implies,
                    lhs,
                    rhs,
                } = &body.node
                    && is_var_cmp(&lhs.node, |e| is_var(e, &var.node), |e| is_var(e, out))
                        == Some(CmpOp::Lt)
                        && let Some(op) =
                            match_arr_cmp_scalar(&rhs.node, arr, &var.node, scalar).map(CmpOp::negate)
                        {
                            if !set_once(&mut prefix_op, op) {
                                return None;
                            }
                            continue;
                        }
        // Hit/miss equivalence via <-> or ==
        if let Expr::Binary {
            op: BinOp::Iff | BinOp::Eq,
            lhs,
            rhs,
        } = &c.node
        {
            if is_var_cmp(&lhs.node, |e| is_var(e, out), |e| is_len(e, arr)) == Some(CmpOp::Lt)
                && let Some(op) = match_exists_over_full_array(&rhs.node, arr, scalar) {
                    if !set_once(&mut exists_op, op) {
                        return None;
                    }
                    has_lt_iff = true;
                    continue;
                }
            if is_var_cmp(&rhs.node, |e| is_var(e, out), |e| is_len(e, arr)) == Some(CmpOp::Lt)
                && let Some(op) = match_exists_over_full_array(&lhs.node, arr, scalar) {
                    if !set_once(&mut exists_op, op) {
                        return None;
                    }
                    has_lt_iff = true;
                    continue;
                }
            if is_var_cmp(&lhs.node, |e| is_var(e, out), |e| is_len(e, arr)) == Some(CmpOp::Eq)
                && let Some(op) =
                    match_forall_not_over_range(&rhs.node, arr, scalar, |e| is_len(e, arr))
                {
                    if !set_once(&mut exists_op, op) {
                        return None;
                    }
                    has_eq_iff = true;
                    continue;
                }
            if is_var_cmp(&rhs.node, |e| is_var(e, out), |e| is_len(e, arr)) == Some(CmpOp::Eq)
                && let Some(op) =
                    match_forall_not_over_range(&lhs.node, arr, scalar, |e| is_len(e, arr))
                {
                    if !set_once(&mut exists_op, op) {
                        return None;
                    }
                    has_eq_iff = true;
                    continue;
                }
        }
        // Hit property or implication
        if let Expr::Binary {
            op: BinOp::Implies,
            lhs,
            rhs,
        } = &c.node
        {
            if is_var_cmp(&lhs.node, |e| is_var(e, out), |e| is_len(e, arr)) == Some(CmpOp::Lt)
                && let Some(op) = match_arr_cmp_scalar(&rhs.node, arr, out, scalar) {
                    if !set_once(&mut hit_prop_op, op) {
                        return None;
                    }
                    continue;
                }
            if is_var_cmp(&rhs.node, |e| is_var(e, out), |e| is_len(e, arr)) == Some(CmpOp::Lt)
                && let Some(op) = match_exists_over_full_array(&lhs.node, arr, scalar) {
                    if !set_once(&mut exists_op, op) {
                        return None;
                    }
                    continue;
                }
            if is_var_cmp(&lhs.node, |e| is_var(e, out), |e| is_len(e, arr)) == Some(CmpOp::Eq)
                && let Some(op) =
                    match_forall_not_over_range(&rhs.node, arr, scalar, |e| is_len(e, arr))
                {
                    if !set_once(&mut exists_op, op) {
                        return None;
                    }
                    continue;
                }
        }
        // Hit property via disjunction: `out == len(arr) || pred(out)` or `!(out < len(arr)) || pred(out)`
        if let Expr::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
        } = &c.node
        {
            let lhs_is_miss = is_var_cmp(&lhs.node, |e| is_var(e, out), |e| is_len(e, arr))
                == Some(CmpOp::Eq)
                || matches!(&lhs.node, Expr::Not(i) if is_var_cmp(&i.node, |e| is_var(e, out), |e| is_len(e, arr)) == Some(CmpOp::Lt));
            let rhs_is_miss = is_var_cmp(&rhs.node, |e| is_var(e, out), |e| is_len(e, arr))
                == Some(CmpOp::Eq)
                || matches!(&rhs.node, Expr::Not(i) if is_var_cmp(&i.node, |e| is_var(e, out), |e| is_len(e, arr)) == Some(CmpOp::Lt));
            if lhs_is_miss
                && let Some(op) = match_arr_cmp_scalar(&rhs.node, arr, out, scalar) {
                    if !set_once(&mut hit_prop_op, op) {
                        return None;
                    }
                    continue;
                }
            if rhs_is_miss
                && let Some(op) = match_arr_cmp_scalar(&lhs.node, arr, out, scalar) {
                    if !set_once(&mut hit_prop_op, op) {
                        return None;
                    }
                    continue;
                }
        }
        return None;
    }

    let bound_covered = has_le_bound || (has_lt_iff && has_eq_iff);
    if bound_covered && exists_op.is_some() && exists_op == hit_prop_op && hit_prop_op == prefix_op {
        exists_op
    } else {
        None
    }
}

fn lower_machine_spec(
    spec: &MachineSpec,
    states: &[(String, Durability, Type, Option<&Spanned<Expr>>)],
    params: &HashMap<String, u64>,
    budget: BudgetSpec,
) -> Result<Option<LoweredSpec>, SpecError> {
    if states.len() != 1 {
        return Ok(None);
    }
    let (state_name, durability, state_ty, init) = &states[0];

    // 1. Seats machine pattern: 1 Bitset<W> state + 2 handlers (reserve, release)
    if let Type::Bitset { width } = *state_ty
        && let Some(cap) =
            match_seats_machine(spec, state_name, *durability, *init, width, params)?
    {
        return Ok(Some(LoweredSpec::Machine {
            name: spec.name.node.clone(),
            task: MachineTask::Seats { cap },
            budget,
        }));
    }

    // 2. Ledger machine pattern: 1 fixed-length Array<U64>[N] state + 1 3-arg transfer handler
    if let Type::ArrayU64 { min_len, max_len } = *state_ty
        && min_len == max_len
        && let Some(accounts) =
            match_ledger_machine(spec, state_name, *durability, *init, min_len, params)?
    {
        return Ok(Some(LoweredSpec::Machine {
            name: spec.name.node.clone(),
            task: MachineTask::Ledger { accounts },
            budget,
        }));
    }

    Ok(None)
}

fn eval_const_from_params(expr: &Expr, params: &HashMap<String, u64>, arr_len: Option<(&str, u64)>) -> Option<u64> {
    match expr {
        Expr::Int(v) => Some(*v),
        Expr::Var(name) => params.get(name).copied(),
        Expr::Len(ident) => arr_len.and_then(|(a, n)| (a == ident.node).then_some(n)),
        _ => None,
    }
}

fn is_bit_call(expr: &Expr, state: &str, idx_var: &str) -> bool {
    matches!(
        expr,
        Expr::Bit { target, index } if is_var(&target.node, state) && is_var(&index.node, idx_var)
    )
}

fn is_not_bit_call(expr: &Expr, state: &str, idx_var: &str) -> bool {
    match expr {
        Expr::Not(inner) => is_bit_call(&inner.node, state, idx_var),
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            (is_bit_call(&lhs.node, state, idx_var) && matches!(rhs.node, Expr::Bool(false)))
                || (is_bit_call(&rhs.node, state, idx_var) && matches!(lhs.node, Expr::Bool(false)))
        }
        _ => false,
    }
}

fn match_seats_machine(
    spec: &MachineSpec,
    state_name: &str,
    durability: Durability,
    init: Option<&Spanned<Expr>>,
    bitset_width: u64,
    params: &HashMap<String, u64>,
) -> Result<Option<u64>, SpecError> {
    if durability != Durability::Durable {
        return Ok(None);
    }
    if let Some(init_expr) = init
        && !matches!(init_expr.node, Expr::Int(0))
    {
        return Ok(None);
    }
    if spec.handlers.len() != 2 {
        return Ok(None);
    }

    // Require canonical ABI handler order: reserve FIRST (cmd = 0), release SECOND (cmd = 1).
    let reserve_h = &spec.handlers[0];
    let release_h = &spec.handlers[1];

    if !(reserve_h.params.is_empty() && matches!(reserve_h.ok_type.node, TypeExpr::U64)) {
        return Ok(None);
    }
    if !(release_h.params.len() == 1
        && matches!(release_h.params[0].ty.node, TypeExpr::U64)
        && matches!(release_h.ok_type.node, TypeExpr::Unit))
    {
        return Ok(None);
    }

    // Reserve pattern (cmd = 0):
    //   optional single `require exists s in 0..cap: !bit(state, s)`
    //   EXACTLY ONE `pick s in 0..cap where !bit(state, s) tie smallest`
    //   EXACTLY ONE `next state = set_bit(state, s)`
    //   EXACTLY ONE `reply ok(s)` as the LAST semantic statement
    let (rcap, rspan) = {
        let mut reqs: Vec<&Spanned<Expr>> = Vec::new();
        let mut picked: Option<(String, u64, Span)> = None;
        let mut has_set = false;
        let mut has_reply = false;
        for stmt in &reserve_h.body {
            match stmt {
                HandlerStmt::Require(e) => {
                    if has_reply {
                        return Ok(None);
                    }
                    flatten_and(e, &mut reqs);
                }
                HandlerStmt::Pick {
                    var,
                    lo,
                    hi,
                    pred,
                    tie,
                    span,
                } => {
                    if has_reply || picked.is_some() {
                        return Ok(None);
                    }
                    if *tie != Some(PickTiePolicy::Smallest) {
                        return Ok(None);
                    }
                    if !is_zero(&lo.node) || !is_not_bit_call(&pred.node, state_name, &var.node) {
                        return Ok(None);
                    }
                    let Some(cap) = eval_const_from_params(&hi.node, params, None) else {
                        return Ok(None);
                    };
                    picked = Some((var.node.clone(), cap, *span));
                }
                HandlerStmt::Next { target, value, .. } => {
                    if has_reply || has_set {
                        return Ok(None);
                    }
                    let (Some((pick_var, _, _)), LValue::Var(lhs)) = (&picked, target) else {
                        return Ok(None);
                    };
                    if lhs.node != state_name {
                        return Ok(None);
                    }
                    let Expr::SetBit { target: bt, index } = &value.node else {
                        return Ok(None);
                    };
                    if !is_var(&bt.node, state_name) || !is_var(&index.node, pick_var) {
                        return Ok(None);
                    }
                    has_set = true;
                }
                HandlerStmt::Reply {
                    kind: ReplyKind::Ok(expr),
                    ..
                } => {
                    if has_reply {
                        return Ok(None);
                    }
                    let Some((pick_var, _, _)) = &picked else {
                        return Ok(None);
                    };
                    if !is_var(&expr.node, pick_var) {
                        return Ok(None);
                    }
                    has_reply = true;
                }
                HandlerStmt::Reply {
                    kind: ReplyKind::Reject,
                    ..
                } => return Ok(None),
                HandlerStmt::Label(_) => {}
            }
        }
        let (Some((_, cap, span)), true, true) = (picked, has_set, has_reply) else {
            return Ok(None);
        };
        // Allow zero requires, or at most the single exact `exists x in 0..cap: !bit(state, x)`.
        if reqs.len() > 1 {
            return Ok(None);
        }
        if let Some(req) = reqs.first() {
            let Expr::Exists { var, lo, hi, body } = &req.node else {
                return Ok(None);
            };
            if !is_zero(&lo.node)
                || eval_const_from_params(&hi.node, params, None) != Some(cap)
                || !is_not_bit_call(&body.node, state_name, &var.node)
            {
                return Ok(None);
            }
        }
        (cap, span)
    };

    // Release pattern (cmd = 1):
    //   `require seat < cap` and `require bit(state, seat)`
    //   EXACTLY ONE `next state = clear_bit(state, seat)`
    //   EXACTLY ONE `reply ok(())` as the LAST semantic statement
    let lcap = {
        let seat_param = &release_h.params[0].name.node;
        let mut reqs = Vec::new();
        let mut has_clear = false;
        let mut has_reply = false;
        for stmt in &release_h.body {
            match stmt {
                HandlerStmt::Require(e) => {
                    if has_reply {
                        return Ok(None);
                    }
                    flatten_and(e, &mut reqs);
                }
                HandlerStmt::Pick { .. } => return Ok(None),
                HandlerStmt::Next { target, value, .. } => {
                    if has_reply || has_clear {
                        return Ok(None);
                    }
                    let LValue::Var(lhs) = target else {
                        return Ok(None);
                    };
                    if lhs.node != state_name {
                        return Ok(None);
                    }
                    let Expr::ClearBit { target: bt, index } = &value.node else {
                        return Ok(None);
                    };
                    if !is_var(&bt.node, state_name) || !is_var(&index.node, seat_param) {
                        return Ok(None);
                    }
                    has_clear = true;
                }
                HandlerStmt::Reply {
                    kind: ReplyKind::Ok(expr),
                    ..
                } if matches!(expr.node, Expr::Unit) => {
                    if has_reply {
                        return Ok(None);
                    }
                    has_reply = true;
                }
                HandlerStmt::Reply { .. } => return Ok(None),
                HandlerStmt::Label(_) => {}
            }
        }
        let mut bound_cap: Option<(u64, Span)> = None;
        let mut has_bit_req = false;
        for r in reqs {
            if is_bit_call(&r.node, state_name, seat_param)
                || matches!(
                    &r.node,
                    Expr::Binary { op: BinOp::Eq, lhs, rhs }
                        if (is_bit_call(&lhs.node, state_name, seat_param) && matches!(rhs.node, Expr::Bool(true)))
                            || (is_bit_call(&rhs.node, state_name, seat_param) && matches!(lhs.node, Expr::Bool(true)))
                )
            {
                has_bit_req = true;
            } else if let Expr::Binary { op, lhs, rhs } = &r.node
                && let Some(cmp) = CmpOp::from_binop(*op)
            {
                let matched_c = if is_var(&lhs.node, seat_param) && cmp == CmpOp::Lt {
                    eval_const_from_params(&rhs.node, params, None)
                } else if is_var(&rhs.node, seat_param) && cmp == CmpOp::Gt {
                    eval_const_from_params(&lhs.node, params, None)
                } else {
                    None
                };
                let Some(c) = matched_c else {
                    return Ok(None);
                };
                if let Some((prev_c, _)) = bound_cap
                    && prev_c != c
                {
                    return Ok(None);
                }
                bound_cap = Some((c, r.span));
            } else {
                return Ok(None);
            }
        }
        let (Some((cap, _)), true, true, true) = (bound_cap, has_bit_req, has_clear, has_reply)
        else {
            return Ok(None);
        };
        cap
    };

    // Invariants must be empty OR contain ONLY `popcount(state) <= cap`.
    let mut inv_conjuncts = Vec::new();
    for inv in &spec.invariants {
        flatten_and(inv, &mut inv_conjuncts);
    }
    for inv in inv_conjuncts {
        let is_popcount_state = |e: &Expr| {
            matches!(e, Expr::Popcount(inner) if is_var(&inner.node, state_name))
        };
        let is_cap_const = |e: &Expr| {
            eval_const_from_params(e, params, None).is_some_and(|v| v == rcap)
        };
        if is_var_cmp(&inv.node, is_popcount_state, is_cap_const) != Some(CmpOp::Le) {
            return Ok(None);
        }
    }

    if rcap != lcap {
        return Err(SpecError::InvalidDomain {
            span: rspan,
            message: format!("seats handlers disagree on capacity ({rcap} vs {lcap})"),
        });
    }
    if rcap == 0 || rcap > MAX_SEATS_CAP || rcap > bitset_width {
        return Err(SpecError::InvalidDomain {
            span: rspan,
            message: format!(
                "seats capacity ({rcap}) must satisfy 1 <= cap <= min({MAX_SEATS_CAP}, bitset width {bitset_width})"
            ),
        });
    }
    // Require exact `cap == bitset_width` so lowering never silently tightens `machineDomain`.
    if rcap != bitset_width {
        return Ok(None);
    }
    Ok(Some(rcap))
}

fn match_ledger_machine(
    spec: &MachineSpec,
    state_name: &str,
    durability: Durability,
    init: Option<&Spanned<Expr>>,
    array_len: u64,
    params: &HashMap<String, u64>,
) -> Result<Option<u64>, SpecError> {
    if durability != Durability::Durable || init.is_some() {
        return Ok(None);
    }
    // Invariants must be empty OR contain ONLY trivial conservation `sum(bal) == sum(bal)`.
    let mut inv_conjuncts = Vec::new();
    for inv in &spec.invariants {
        flatten_and(inv, &mut inv_conjuncts);
    }
    for inv in inv_conjuncts {
        let is_trivial_sum_eq = matches!(
            &inv.node,
            Expr::Binary { op: BinOp::Eq, lhs, rhs }
                if matches!(&lhs.node, Expr::Sum(a) if a.node == state_name)
                    && matches!(&rhs.node, Expr::Sum(b) if b.node == state_name)
        );
        if !is_trivial_sum_eq {
            return Ok(None);
        }
    }

    if spec.handlers.len() != 1 {
        return Ok(None);
    }
    let h = &spec.handlers[0];
    if h.params.len() != 3
        || !h
            .params
            .iter()
            .all(|p| matches!(p.ty.node, TypeExpr::U64))
        || !matches!(h.ok_type.node, TypeExpr::Unit)
    {
        return Ok(None);
    }

    // Exact ABI parameter order: (from_v, to_v, amt_v) all distinct.
    let from_v = h.params[0].name.node.as_str();
    let to_v = h.params[1].name.node.as_str();
    let amt_v = h.params[2].name.node.as_str();
    if from_v == to_v || from_v == amt_v || to_v == amt_v {
        return Ok(None);
    }

    // Require EXACTLY 2 `next` statements (debit `bal[from] = bal[from] - amt`,
    // credit `bal[to] = bal[to] + amt`), ZERO extra/duplicate `next`, ZERO `pick`,
    // and EXACTLY 1 `reply ok(())`.
    let mut has_debit = false;
    let mut has_credit = false;
    let mut reqs = Vec::new();
    let mut has_ok_unit = false;

    for stmt in &h.body {
        match stmt {
            HandlerStmt::Require(e) => {
                if has_ok_unit {
                    return Ok(None);
                }
                flatten_and(e, &mut reqs);
            }
            HandlerStmt::Pick { .. } => return Ok(None),
            HandlerStmt::Next { target, value, .. } => {
                if has_ok_unit {
                    return Ok(None);
                }
                let LValue::Index { array, index, .. } = target else {
                    return Ok(None);
                };
                if array.node != state_name {
                    return Ok(None);
                }
                let is_debit = is_var(&index.node, from_v)
                    && matches!(
                        &value.node,
                        Expr::Binary { op: BinOp::Sub, lhs, rhs }
                            if is_arr_idx(&lhs.node, state_name, from_v)
                                && is_var(&rhs.node, amt_v)
                    );
                let is_credit = is_var(&index.node, to_v)
                    && is_add_of(
                        &value.node,
                        |e| is_arr_idx(e, state_name, to_v),
                        |e| is_var(e, amt_v),
                    );
                if is_debit {
                    if has_debit {
                        return Ok(None);
                    }
                    has_debit = true;
                } else if is_credit {
                    if has_credit {
                        return Ok(None);
                    }
                    has_credit = true;
                } else {
                    return Ok(None);
                }
            }
            HandlerStmt::Reply {
                kind: ReplyKind::Ok(expr),
                ..
            } if matches!(expr.node, Expr::Unit) => {
                if has_ok_unit {
                    return Ok(None);
                }
                has_ok_unit = true;
            }
            HandlerStmt::Reply { .. } => return Ok(None),
            HandlerStmt::Label(_) => {}
        }
    }

    if !has_debit || !has_credit || !has_ok_unit {
        return Ok(None);
    }

    // Verify `require` clauses match EXACTLY the 5 guards (with ZERO extra/unrecognized guards):
    // 1. `from < accounts`
    // 2. `to < accounts`
    // 3. `from != to` (or `to != from`)
    // 4. `amt <= bal[from]` (or `bal[from] >= amt`)
    // 5. no-overflow: `bal[to] + amt >= bal[to]` (or `amt + bal[to] >= bal[to]` or
    //    `bal[to] <= bal[to] + amt` or `bal[to] + amt >= amt`)
    let mut from_bound: Option<(u64, Span)> = None;
    let mut to_bound: Option<(u64, Span)> = None;
    let mut has_distinct_check = false;
    let mut has_balance_check = false;
    let mut has_overflow_check = false;

    let is_credit_sum = |e: &Expr| {
        is_add_of(
            e,
            |x| is_arr_idx(x, state_name, to_v),
            |x| is_var(x, amt_v),
        )
    };

    for r in reqs {
        // Guard 3: `from != to` / `to != from` / `!(from == to)`
        let is_distinct = is_var_cmp(&r.node, |e| is_var(e, from_v), |e| is_var(e, to_v))
            == Some(CmpOp::Ne)
            || matches!(
                &r.node,
                Expr::Not(inner)
                    if is_var_cmp(&inner.node, |e| is_var(e, from_v), |e| is_var(e, to_v))
                        == Some(CmpOp::Eq)
            );
        if is_distinct {
            has_distinct_check = true;
            continue;
        }

        // Guard 4: `amt <= bal[from]` or `bal[from] >= amt`
        if is_var_cmp(
            &r.node,
            |e| is_var(e, amt_v),
            |e| is_arr_idx(e, state_name, from_v),
        ) == Some(CmpOp::Le)
        {
            has_balance_check = true;
            continue;
        }

        // Guard 5: no-overflow guard
        if is_var_cmp(&r.node, is_credit_sum, |e| is_arr_idx(e, state_name, to_v))
            == Some(CmpOp::Ge)
            || is_var_cmp(&r.node, is_credit_sum, |e| is_var(e, amt_v)) == Some(CmpOp::Ge)
        {
            has_overflow_check = true;
            continue;
        }

        // Guards 1 & 2: `from < N` or `to < N`
        if let Expr::Binary { op, lhs, rhs } = &r.node
            && let Some(cmp) = CmpOp::from_binop(*op)
        {
            if let Some(n) = if is_var(&lhs.node, from_v) && cmp == CmpOp::Lt {
                eval_const_from_params(&rhs.node, params, Some((state_name, array_len)))
            } else if is_var(&rhs.node, from_v) && cmp == CmpOp::Gt {
                eval_const_from_params(&lhs.node, params, Some((state_name, array_len)))
            } else {
                None
            } {
                if let Some((prev, _)) = from_bound
                    && prev != n
                {
                    return Ok(None);
                }
                from_bound = Some((n, r.span));
                continue;
            }
            if let Some(n) = if is_var(&lhs.node, to_v) && cmp == CmpOp::Lt {
                eval_const_from_params(&rhs.node, params, Some((state_name, array_len)))
            } else if is_var(&rhs.node, to_v) && cmp == CmpOp::Gt {
                eval_const_from_params(&lhs.node, params, Some((state_name, array_len)))
            } else {
                None
            } {
                if let Some((prev, _)) = to_bound
                    && prev != n
                {
                    return Ok(None);
                }
                to_bound = Some((n, r.span));
                continue;
            }
        }

        // Unrecognized extra `require` guard -> do not lower!
        return Ok(None);
    }

    let (Some((fb, fspan)), Some((tb, _)), true, true, true) = (
        from_bound,
        to_bound,
        has_distinct_check,
        has_balance_check,
        has_overflow_check,
    ) else {
        return Ok(None);
    };
    if fb != tb || fb != array_len {
        return Err(SpecError::InvalidDomain {
            span: fspan,
            message: format!(
                "ledger account bounds ({fb}, {tb}) must match state array length ({array_len})"
            ),
        });
    }
    if !(MIN_LEDGER_ACCOUNTS..=MAX_LEDGER_ACCOUNTS).contains(&array_len) {
        return Err(SpecError::InvalidDomain {
            span: fspan,
            message: format!(
                "ledger account count ({array_len}) must satisfy {MIN_LEDGER_ACCOUNTS} <= accounts <= {MAX_LEDGER_ACCOUNTS}"
            ),
        });
    }
    Ok(Some(array_len))
}
