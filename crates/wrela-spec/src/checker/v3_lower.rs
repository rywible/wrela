use std::collections::{HashMap, HashSet};

use crate::ast::{
    BinOp, BudgetClause, ChunkStmt, ComposeEnsureClause, ComposeSpec, CrnSpec, DefDecl,
    DeployBlock, DimExpr, Durability, EntropyDecl, EnumDecl, Expr, ExternPortDecl, FaultModel,
    HandlerStmt, HyperBody, HyperClause, HyperpropertyBlock, InductiveDecl, LValue, LValueSegment,
    MachineSpec, NetworkModel, OnHandler, ParamDecl, ProtocolBlock, PureSpec, RelateSpec,
    ReplyKind, Secrecy, SpecError, SpecFile, Spanned, StateDecl, StreamSpec, StructDecl, TopItem,
    TypeExpr, UseVocabDecl, VarDecl, VocabItem,
};
use crate::canonical::canonical_type_string;
use crate::token::Span;

use super::v3::{eval_param_u64, lower_v3_budget_expr, type_len_bounds};
use super::{
    BudgetExpr, DEFAULT_MAX_HOPS, ExtendedSpecKind, LoweredSpec, MAX_ARRAY_LEN, SpecV3Metadata,
    TiePolicy, gcd_u128, nat_log2,
};

/// Maximum recursion depth for lossless v3/v4/v5 type, expression, and statement lowering.
const MAX_V3_LOWER_DEPTH: usize = 128;

// ---------------------------------------------------------------------------
// Frozen `Wrela.Constitution.V3Semantics` Rust Mirror Types
// ---------------------------------------------------------------------------

/// Secrecy grade matching `Wrela.Constitution.V3Semantics.V3Secrecy`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LoweredV3Secrecy {
    Pub,
    Sec,
}

/// State durability matching `Wrela.Constitution.V3Semantics.V3Durability`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LoweredV3Durability {
    Durable,
    Ephemeral,
}

impl From<Durability> for LoweredV3Durability {
    fn from(value: Durability) -> Self {
        match value {
            Durability::Durable => Self::Durable,
            Durability::Ephemeral => Self::Ephemeral,
        }
    }
}

/// Full v3/v4/v5 type AST matching `Wrela.Constitution.V3Semantics.V3Type`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum LoweredV3Type {
    U64,
    I64,
    U8,
    Bool,
    Unit,
    Rat,
    Fixed {
        scale: u64,
    },
    RealEps {
        eps_num: u64,
        eps_den: u64,
    },
    Bytes {
        min_len: u64,
        max_len: u64,
    },
    Array {
        elem: Box<LoweredV3Type>,
        min_len: u64,
        max_len: u64,
    },
    Bitset {
        width: u64,
    },
    Map {
        key_ty: Box<LoweredV3Type>,
        val_ty: Box<LoweredV3Type>,
    },
    Set {
        elem: Box<LoweredV3Type>,
    },
    Option {
        inner: Box<LoweredV3Type>,
    },
    Result {
        ok_ty: Box<LoweredV3Type>,
        err_ty: Box<LoweredV3Type>,
    },
    Named(String),
    Entropy {
        len: u64,
    },
    Dist {
        inner: Box<LoweredV3Type>,
    },
    SpecLevel {
        lvl: u64,
    },
    Bag {
        inner: Box<LoweredV3Type>,
    },
    Chan {
        inner: Box<LoweredV3Type>,
    },
    Graded {
        is_linear: bool,
        secrecy: LoweredV3Secrecy,
        inner: Box<LoweredV3Type>,
    },
}

/// Unary operator matching `Wrela.Constitution.V3Semantics.V3UnOp`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LoweredV3UnOp {
    Not,
    Neg,
    BitNot,
}

/// Binary operator matching `Wrela.Constitution.V3Semantics.V3BinOp`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LoweredV3BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Implies,
    Iff,
}

impl From<BinOp> for LoweredV3BinOp {
    fn from(op: BinOp) -> Self {
        match op {
            BinOp::Add => Self::Add,
            BinOp::Sub => Self::Sub,
            BinOp::Mul => Self::Mul,
            BinOp::Div => Self::Div,
            BinOp::Mod => Self::Rem,
            BinOp::BitAnd => Self::BitAnd,
            BinOp::BitOr => Self::BitOr,
            BinOp::BitXor => Self::BitXor,
            BinOp::Shl => Self::Shl,
            BinOp::Shr => Self::Shr,
            BinOp::Eq => Self::Eq,
            BinOp::Ne => Self::Ne,
            BinOp::Lt => Self::Lt,
            BinOp::Le => Self::Le,
            BinOp::Gt => Self::Gt,
            BinOp::Ge => Self::Ge,
            BinOp::And => Self::And,
            BinOp::Or => Self::Or,
            BinOp::Implies => Self::Implies,
            BinOp::Iff => Self::Iff,
        }
    }
}

/// Full lossless v3/v4/v5 expression AST matching `Wrela.Constitution.V3Semantics.V3Expr`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum LoweredV3Expr {
    U64Lit(u64),
    I64Lit(i64),
    RatLit {
        num: i64,
        den: u64,
    },
    BoolLit(bool),
    UnitLit,
    StrLit(String),
    Var(String),
    Old(Box<LoweredV3Expr>),
    UnOp {
        op: LoweredV3UnOp,
        expr: Box<LoweredV3Expr>,
    },
    BinOp {
        op: LoweredV3BinOp,
        lhs: Box<LoweredV3Expr>,
        rhs: Box<LoweredV3Expr>,
    },
    Ite {
        cond: Box<LoweredV3Expr>,
        then_expr: Box<LoweredV3Expr>,
        else_expr: Box<LoweredV3Expr>,
    },
    LetIn {
        name: String,
        val: Box<LoweredV3Expr>,
        body: Box<LoweredV3Expr>,
    },
    Index {
        base: Box<LoweredV3Expr>,
        idx: Box<LoweredV3Expr>,
    },
    Field {
        base: Box<LoweredV3Expr>,
        field_name: String,
    },
    Len(Box<LoweredV3Expr>),
    StructLit {
        name: String,
        fields: Vec<(String, LoweredV3Expr)>,
    },
    ArrayLit(Vec<LoweredV3Expr>),
    EnumLit {
        enum_name: String,
        variant: String,
        args: Vec<LoweredV3Expr>,
    },
    Call {
        fn_name: String,
        args: Vec<LoweredV3Expr>,
    },
    ForallRange {
        var: String,
        lo: Box<LoweredV3Expr>,
        hi: Box<LoweredV3Expr>,
        body: Box<LoweredV3Expr>,
    },
    ExistsRange {
        var: String,
        lo: Box<LoweredV3Expr>,
        hi: Box<LoweredV3Expr>,
        body: Box<LoweredV3Expr>,
    },
    SumRange {
        var: String,
        lo: Box<LoweredV3Expr>,
        hi: Box<LoweredV3Expr>,
        body: Box<LoweredV3Expr>,
    },
    CountRange {
        var: String,
        lo: Box<LoweredV3Expr>,
        hi: Box<LoweredV3Expr>,
        body: Box<LoweredV3Expr>,
    },
    ForallTyped {
        var: String,
        ty: LoweredV3Type,
        body: Box<LoweredV3Expr>,
    },
    ExistsTyped {
        var: String,
        ty: LoweredV3Type,
        body: Box<LoweredV3Expr>,
    },
    CausalDo {
        var: String,
        val: Box<LoweredV3Expr>,
        target: Box<LoweredV3Expr>,
    },
    HyperField {
        run_var: String,
        field_name: String,
    },
}

/// Parameter declaration matching `Wrela.Constitution.V3Semantics.V3ParamDecl`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredV3ParamDecl {
    pub name: String,
    pub ty: LoweredV3Type,
    pub val: LoweredV3Expr,
}

/// Named variable / parameter / field declaration matching `Wrela.Constitution.V3Semantics.V3VarDecl`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredV3VarDecl {
    pub name: String,
    pub ty: LoweredV3Type,
}

/// Struct declaration matching `Wrela.Constitution.V3Semantics.V3StructDecl`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredV3StructDecl {
    pub name: String,
    pub is_linear: bool,
    pub fields: Vec<LoweredV3VarDecl>,
}

/// Enum declaration matching `Wrela.Constitution.V3Semantics.V3EnumDecl`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredV3EnumDecl {
    pub name: String,
    pub variants: Vec<(String, Vec<LoweredV3Type>)>,
}

/// Helper definition matching `Wrela.Constitution.V3Semantics.V3DefDecl`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredV3DefDecl {
    pub name: String,
    pub params: Vec<LoweredV3VarDecl>,
    pub ret_ty: LoweredV3Type,
    pub body: LoweredV3Expr,
}

/// State variable declaration matching `Wrela.Constitution.V3Semantics.V3StateDecl`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredV3StateDecl {
    pub name: String,
    pub durability: LoweredV3Durability,
    pub ty: LoweredV3Type,
    pub init: Option<LoweredV3Expr>,
}

/// Effect declaration matching `Wrela.Constitution.V3Semantics.V3EffectDecl`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredV3EffectDecl {
    pub name: String,
    pub tag: u64,
    pub params: Vec<LoweredV3VarDecl>,
}

/// External port trust boundary matching `Wrela.Constitution.V3Semantics.V3ExternPort`.
/// Assumptions ALWAYS carry lossless formal `LoweredV3Expr` predicates — NEVER untrusted `label` prose.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredV3ExternPort {
    pub name: String,
    pub effects: Vec<String>,
    pub events: Vec<String>,
    pub assumptions: Vec<LoweredV3Expr>,
}

/// Two-run hyperproperty clause matching `Wrela.Constitution.V3Semantics.V3HyperClause`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredV3HyperClause {
    pub run1: String,
    pub run2: String,
    pub body: LoweredV3Expr,
}

/// Self-stabilizing recovery clause matching `Wrela.Constitution.V3Semantics.V3RecoverClause`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredV3RecoverClause {
    pub steps: u64,
    pub via_handler: Option<String>,
}

/// Assignment lvalue matching `Wrela.Constitution.V3Semantics.V3LValue`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum LoweredV3LValue {
    Var(String),
    Index {
        base: Box<LoweredV3LValue>,
        idx: LoweredV3Expr,
    },
    Field {
        base: Box<LoweredV3LValue>,
        field_name: String,
    },
}

/// Handler / stream-chunk statement matching `Wrela.Constitution.V3Semantics.V3Stmt`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum LoweredV3Stmt {
    Req(LoweredV3Expr),
    Ens(LoweredV3Expr),
    LetBind {
        name: String,
        val: LoweredV3Expr,
    },
    Pick {
        var: String,
        lo: LoweredV3Expr,
        hi: LoweredV3Expr,
        pred: LoweredV3Expr,
        tie: TiePolicy,
    },
    NextAssign {
        lv: LoweredV3LValue,
        val: LoweredV3Expr,
    },
    EmitEff {
        name: String,
        tag: u64,
        args: Vec<LoweredV3Expr>,
    },
    Declassify {
        expr: LoweredV3Expr,
        when_opt: Option<LoweredV3Expr>,
        to_opt: Option<String>,
    },
    PersistBarrier,
    IfElse {
        cond: LoweredV3Expr,
        thens: Vec<LoweredV3Stmt>,
        elses: Vec<LoweredV3Stmt>,
    },
    ReplyOk(LoweredV3Expr),
    ReplyReject,
}

/// Command handler or protocol step matching `Wrela.Constitution.V3Semantics.V3HandlerDef`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredV3HandlerDef {
    pub name: String,
    pub cmd_id: u64,
    pub params: Vec<LoweredV3VarDecl>,
    pub ok_ty: LoweredV3Type,
    pub stmts: Vec<LoweredV3Stmt>,
}

/// Bidirectional roundtrip obligation matching `Wrela.Constitution.V3Semantics.V3Roundtrip`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredV3Roundtrip {
    pub name: String,
    pub body: LoweredV3Expr,
}

/// Composition route edge matching `Wrela.Constitution.V3Semantics.V3RouteEdge`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredV3RouteEdge {
    pub src_alias: String,
    pub src_eff: String,
    pub dst_alias: String,
    pub dst_cmd: String,
}

/// Composition exposed handler matching `Wrela.Constitution.V3Semantics.V3ExposedHandler`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredV3ExposedHandler {
    pub name: String,
    pub cmd_id: u64,
    pub params: Vec<LoweredV3VarDecl>,
    pub target_alias: String,
    pub target_cmd: String,
    pub arg_exprs: Vec<LoweredV3Expr>,
}

/// Anonymous CRN reaction rule matching `Wrela.Constitution.V3Semantics.V3CrnRule`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredV3CrnRule {
    pub reactants: Vec<String>,
    pub products: Vec<String>,
    pub rate_num: u64,
    pub rate_den: u64,
}

/// Pure behavioral v3/v4/v5 spec matching `Wrela.Constitution.V3Semantics.V3PureSpec`
/// (ZERO deploy-only fields).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredV3PureSpec {
    pub name: String,
    pub params: Vec<LoweredV3ParamDecl>,
    pub structs: Vec<LoweredV3StructDecl>,
    pub enums: Vec<LoweredV3EnumDecl>,
    pub defs: Vec<LoweredV3DefDecl>,
    pub vocabs: Vec<String>,
    pub inputs: Vec<LoweredV3VarDecl>,
    pub outputs: Vec<LoweredV3VarDecl>,
    pub entropies: Vec<(String, u64)>,
    pub requires: Vec<LoweredV3Expr>,
    pub ensures: Vec<LoweredV3Expr>,
    pub tie: TiePolicy,
    pub hypers: Vec<LoweredV3HyperClause>,
}

/// Stateful machine behavioral v3/v4/v5 spec matching `Wrela.Constitution.V3Semantics.V3MachineSpec`
/// (ZERO deploy-only fields).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredV3MachineSpec {
    pub name: String,
    pub params: Vec<LoweredV3ParamDecl>,
    pub structs: Vec<LoweredV3StructDecl>,
    pub enums: Vec<LoweredV3EnumDecl>,
    pub defs: Vec<LoweredV3DefDecl>,
    pub vocabs: Vec<String>,
    pub states: Vec<LoweredV3StateDecl>,
    pub effects: Vec<LoweredV3EffectDecl>,
    pub extern_ports: Vec<LoweredV3ExternPort>,
    pub entropies: Vec<(String, u64)>,
    pub invariants: Vec<LoweredV3Expr>,
    pub recovers: Vec<LoweredV3RecoverClause>,
    pub hypers: Vec<LoweredV3HyperClause>,
    pub handlers: Vec<LoweredV3HandlerDef>,
}

/// Productive coinductive stream behavioral spec matching `Wrela.Constitution.V3Semantics.V3StreamSpec`
/// (ZERO deploy-only fields; numeric `within B steps` lives strictly in `DeployBudgetV3Spec`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredV3StreamSpec {
    pub name: String,
    pub params: Vec<LoweredV3ParamDecl>,
    pub structs: Vec<LoweredV3StructDecl>,
    pub enums: Vec<LoweredV3EnumDecl>,
    pub defs: Vec<LoweredV3DefDecl>,
    pub vocabs: Vec<String>,
    pub states: Vec<LoweredV3StateDecl>,
    pub inputs: Vec<LoweredV3VarDecl>,
    pub outputs: Vec<LoweredV3VarDecl>,
    pub entropies: Vec<(String, u64)>,
    pub invariants: Vec<LoweredV3Expr>,
    pub chunk_stmts: Vec<LoweredV3Stmt>,
    pub requires: Vec<LoweredV3Expr>,
    pub ensures: Vec<LoweredV3Expr>,
    pub hypers: Vec<LoweredV3HyperClause>,
    pub productive: bool,
}

/// Bidirectional relation behavioral spec matching `Wrela.Constitution.V3Semantics.V3RelateSpec`
/// (ZERO deploy-only fields).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredV3RelateSpec {
    pub name: String,
    pub params: Vec<LoweredV3ParamDecl>,
    pub structs: Vec<LoweredV3StructDecl>,
    pub enums: Vec<LoweredV3EnumDecl>,
    pub defs: Vec<LoweredV3DefDecl>,
    pub vocabs: Vec<String>,
    pub lhs: LoweredV3VarDecl,
    pub rhs: LoweredV3VarDecl,
    pub requires: Vec<LoweredV3Expr>,
    pub ensures: Vec<LoweredV3Expr>,
    pub roundtrips: Vec<LoweredV3Roundtrip>,
}

/// Multiparty session protocol behavioral spec matching `Wrela.Constitution.V3Semantics.V3ProtocolSpec`
/// (ZERO deploy-only fields).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredV3ProtocolSpec {
    pub name: String,
    pub params: Vec<LoweredV3ParamDecl>,
    pub structs: Vec<LoweredV3StructDecl>,
    pub enums: Vec<LoweredV3EnumDecl>,
    pub defs: Vec<LoweredV3DefDecl>,
    pub vocabs: Vec<String>,
    pub roles: Vec<String>,
    pub states: Vec<LoweredV3StateDecl>,
    pub effects: Vec<LoweredV3EffectDecl>,
    pub invariants: Vec<LoweredV3Expr>,
    pub steps: Vec<LoweredV3HandlerDef>,
}

/// Sync/async multi-machine composition behavioral spec matching
/// `Wrela.Constitution.V3Semantics.V3ComposeSpec` (ZERO deploy-only fields).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredV3ComposeSpec {
    pub name: String,
    pub is_async: bool,
    pub params: Vec<LoweredV3ParamDecl>,
    pub structs: Vec<LoweredV3StructDecl>,
    pub enums: Vec<LoweredV3EnumDecl>,
    pub defs: Vec<LoweredV3DefDecl>,
    pub vocabs: Vec<String>,
    pub children: Vec<(String, LoweredV3MachineSpec)>,
    pub spawns: Vec<(String, String)>,
    pub routes: Vec<LoweredV3RouteEdge>,
    pub exposed_handlers: Vec<LoweredV3ExposedHandler>,
    pub exposed_effects: Vec<(String, String, String)>,
    pub invariants: Vec<LoweredV3Expr>,
    pub ensures: Vec<LoweredV3Expr>,
    pub max_hops: u64,
}

/// Anonymous multiset / CRN behavioral spec matching `Wrela.Constitution.V3Semantics.V3CrnSpec`
/// (ZERO deploy-only fields).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredV3CrnSpec {
    pub name: String,
    pub params: Vec<LoweredV3ParamDecl>,
    pub structs: Vec<LoweredV3StructDecl>,
    pub enums: Vec<LoweredV3EnumDecl>,
    pub defs: Vec<LoweredV3DefDecl>,
    pub vocabs: Vec<String>,
    pub populations: Vec<(String, u64)>,
    pub rules: Vec<LoweredV3CrnRule>,
    pub states: Vec<LoweredV3StateDecl>,
    pub invariants: Vec<LoweredV3Expr>,
    pub ensures: Vec<LoweredV3Expr>,
    pub handlers: Vec<LoweredV3HandlerDef>,
}

/// Unified lossless behavioral v3/v4/v5 specification matching `Wrela.Constitution.V3Semantics.V3Spec`.
/// Strictly separated from `DeployId` — contains ZERO deploy-only budgets, targets, telemetry,
/// topology, optimize, or critic clauses.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum LoweredSpecV3 {
    Pure(LoweredV3PureSpec),
    Machine(LoweredV3MachineSpec),
    Stream(LoweredV3StreamSpec),
    Relate(LoweredV3RelateSpec),
    Protocol(LoweredV3ProtocolSpec),
    Compose(LoweredV3ComposeSpec),
    Crn(LoweredV3CrnSpec),
}

impl LoweredSpecV3 {
    pub fn name(&self) -> &str {
        match self {
            Self::Pure(s) => &s.name,
            Self::Machine(s) => &s.name,
            Self::Stream(s) => &s.name,
            Self::Relate(s) => &s.name,
            Self::Protocol(s) => &s.name,
            Self::Compose(s) => &s.name,
            Self::Crn(s) => &s.name,
        }
    }

    /// Returns `true` iff this lowered v3+ specification has genuine non-empty behavioral clauses
    /// (never a hollow stub).
    pub fn has_non_empty_behavior(&self) -> bool {
        match self {
            Self::Pure(p) => !p.inputs.is_empty() && !p.outputs.is_empty() && !p.ensures.is_empty(),
            Self::Machine(m) => {
                !m.handlers.is_empty() && m.handlers.iter().all(|h| !h.stmts.is_empty())
            }
            Self::Stream(s) => {
                s.productive
                    && !s.outputs.is_empty()
                    && (!s.chunk_stmts.is_empty() || !s.ensures.is_empty())
            }
            Self::Relate(r) => !r.ensures.is_empty() || !r.roundtrips.is_empty(),
            Self::Protocol(p) => {
                !p.roles.is_empty()
                    && !p.steps.is_empty()
                    && p.steps.iter().all(|st| !st.stmts.is_empty())
            }
            Self::Compose(c) => {
                !c.children.is_empty()
                    && c.children
                        .iter()
                        .all(|(_, ch)| !ch.handlers.is_empty() && ch.handlers.iter().all(|h| !h.stmts.is_empty()))
            }
            Self::Crn(crn) => {
                !crn.populations.is_empty() && (!crn.rules.is_empty() || !crn.handlers.is_empty())
            }
        }
    }
}

/// Strictly deploy-only resource budget specification matching
/// `Wrela.Constitution.V3Semantics.DeployBudgetV3Spec` (`DeployId` layer).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct DeployBudgetV3Spec {
    pub step_budget: BudgetExpr,
    pub max_effects: u64,
    pub stream_within_steps: Option<BudgetExpr>,
    pub encode_step_budget: Option<BudgetExpr>,
    pub decode_step_budget: Option<BudgetExpr>,
    pub expected_steps_num: Option<u64>,
    pub expected_steps_den: Option<u64>,
}

impl DeployBudgetV3Spec {
    pub const fn is_valid(&self) -> bool {
        self.step_budget.is_valid()
            && match (self.expected_steps_num, self.expected_steps_den) {
                (Some(n), Some(d)) => n > 0 && d >= 1,
                (None, None) => true,
                _ => false,
            }
            && match self.stream_within_steps {
                Some(b) => b.is_valid(),
                None => true,
            }
            && match self.encode_step_budget {
                Some(b) => b.is_valid(),
                None => true,
            }
            && match self.decode_step_budget {
                Some(b) => b.is_valid(),
                None => true,
            }
    }
}

// ---------------------------------------------------------------------------
// File-Level Top Declarations & Context
// ---------------------------------------------------------------------------

struct FileTopContext<'a> {
    param_vals: HashMap<String, u64>,
    params: Vec<LoweredV3ParamDecl>,
    structs: Vec<LoweredV3StructDecl>,
    enums: Vec<LoweredV3EnumDecl>,
    defs: Vec<LoweredV3DefDecl>,
    vocabs: Vec<String>,
    extern_ports: Vec<LoweredV3ExternPort>,
    hyperprops_by_target: HashMap<String, Vec<&'a HyperpropertyBlock>>,
    machines_by_name: HashMap<String, &'a MachineSpec>,
    deploys_by_name: HashMap<String, &'a DeployBlock>,
}

struct ExprLowerCtx<'a> {
    params: &'a HashMap<String, u64>,
    hyper_runs: &'a [&'a str],
    depth: usize,
}

impl<'a> ExprLowerCtx<'a> {
    fn new(params: &'a HashMap<String, u64>, hyper_runs: &'a [&'a str]) -> Self {
        Self {
            params,
            hyper_runs,
            depth: 0,
        }
    }

    fn enter(&mut self, span: Span) -> Result<(), SpecError> {
        if self.depth >= MAX_V3_LOWER_DEPTH {
            return Err(SpecError::Parse {
                span,
                message: format!(
                    "v3 lowering nesting depth exceeds limit ({MAX_V3_LOWER_DEPTH})"
                ),
            });
        }
        self.depth += 1;
        Ok(())
    }

    fn exit(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    fn is_hyper_run(&self, name: &str) -> bool {
        self.hyper_runs.contains(&name)
    }
}

/// Losslessly lowers any executable v3/v4/v5 `SpecFile` into strictly separated behavioral
/// (`LoweredSpecV3`) and deploy-budget (`DeployBudgetV3Spec`) structures matching the frozen
/// `Wrela.Constitution.V3Semantics` Lean schema.
///
/// Fails closed with `Err(SpecError::...)` on vocab-only files, empty `ensures`, empty `handlers`,
/// unbound type dimensions, or unsupported AST constructs — NEVER emits hollow stubs.
pub fn lower_v3_file(
    ast: &SpecFile,
    v3_meta: &SpecV3Metadata,
    lowered_v2: &LoweredSpec,
    explicit_effect_budget: Option<u64>,
) -> Result<(LoweredSpecV3, DeployBudgetV3Spec), SpecError> {
    if v3_meta.spec_kind == ExtendedSpecKind::Vocab {
        return Err(SpecError::VacuousSpec {
            span: Span::new(1, 1, 0, 0),
            message: "vocab-only specification library has no primary executable v3+ spec to lower"
                .to_string(),
        });
    }

    let top = collect_file_top_context(ast)?;

    // Deterministic primary-item selection strictly mirroring `checker::v3::check_v3_file` Pass 3
    // (behavioral items only, zero dependence on deploy blocks!).
    let mut composes: Vec<&ComposeSpec> = Vec::new();
    let mut machines: Vec<&MachineSpec> = Vec::new();
    let mut streams: Vec<&StreamSpec> = Vec::new();
    let mut protocols: Vec<&ProtocolBlock> = Vec::new();
    let mut crns: Vec<&CrnSpec> = Vec::new();
    let mut relates: Vec<&RelateSpec> = Vec::new();
    let mut pures: Vec<&PureSpec> = Vec::new();

    for item in &ast.items {
        match item {
            TopItem::Compose(c) => composes.push(c),
            TopItem::Machine(m) => machines.push(m),
            TopItem::Stream(s) => streams.push(s),
            TopItem::Protocol(pr) => protocols.push(pr),
            TopItem::Crn(crn) => crns.push(crn),
            TopItem::Relate(r) => relates.push(r),
            TopItem::Pure(p) => pures.push(p),
            _ => {}
        }
    }

    let (lowered_v3, primary_name, local_params, array_lens, inline_budgets) =
        if let Some(&comp) = composes.first() {
            let lowered = lower_compose_spec(comp, &top)?;
            (
                LoweredSpecV3::Compose(lowered),
                comp.name.node.as_str(),
                top.param_vals.clone(),
                HashMap::new(),
                comp.budgets.as_slice(),
            )
        } else if let Some(&m) = machines.first() {
            let (lowered, lparams) = lower_machine_spec(m, &top, true)?;
            (
                LoweredSpecV3::Machine(lowered),
                m.name.node.as_str(),
                lparams,
                HashMap::new(),
                m.budgets.as_slice(),
            )
        } else if let Some(&s) = streams.first() {
            let (lowered, lparams, alens) = lower_stream_spec(s, &top, v3_meta)?;
            (
                LoweredSpecV3::Stream(lowered),
                s.name.node.as_str(),
                lparams,
                alens,
                &[][..],
            )
        } else if let Some(&pr) = protocols.first() {
            let (lowered, lparams) = lower_protocol_spec(pr, &top)?;
            (
                LoweredSpecV3::Protocol(lowered),
                pr.name.node.as_str(),
                lparams,
                HashMap::new(),
                &[][..],
            )
        } else if let Some(&crn) = crns.first() {
            let (lowered, lparams) = lower_crn_spec(crn, &top)?;
            (
                LoweredSpecV3::Crn(lowered),
                crn.name.node.as_str(),
                lparams,
                HashMap::new(),
                &[][..],
            )
        } else if let Some(&r) = relates.first() {
            let (lowered, lparams, alens) = lower_relate_spec(r, &top)?;
            (
                LoweredSpecV3::Relate(lowered),
                r.name.node.as_str(),
                lparams,
                alens,
                &[][..],
            )
        } else if let Some(&p) = pures.first() {
            let (lowered, lparams, alens) = lower_pure_spec(p, &top)?;
            (
                LoweredSpecV3::Pure(lowered),
                p.name.node.as_str(),
                lparams,
                alens,
                p.budgets.as_slice(),
            )
        } else {
            return Err(SpecError::VacuousSpec {
                span: Span::new(1, 1, 0, 0),
                message: "specification file contains no executable v3+ behavioral block to lower"
                    .to_string(),
            });
        };

    if !lowered_v3.has_non_empty_behavior() {
        return Err(SpecError::VacuousSpec {
            span: Span::new(1, 1, 0, 0),
            message: format!(
                "v3+ specification '{}' lowered without non-empty behavioral obligations",
                lowered_v3.name()
            ),
        });
    }

    let deploy = top.deploys_by_name.get(primary_name).copied();
    let deploy_budget = extract_deploy_budget_v3(
        inline_budgets,
        deploy,
        v3_meta,
        lowered_v2,
        explicit_effect_budget,
        &local_params,
        &array_lens,
    )?;

    Ok((lowered_v3, deploy_budget))
}

// ---------------------------------------------------------------------------
// Top-level File Context Collection
// ---------------------------------------------------------------------------

fn collect_file_top_context(ast: &SpecFile) -> Result<FileTopContext<'_>, SpecError> {
    let mut param_vals: HashMap<String, u64> = HashMap::new();
    let mut params: Vec<LoweredV3ParamDecl> = Vec::new();
    let mut structs: Vec<LoweredV3StructDecl> = Vec::new();
    let mut enums: Vec<LoweredV3EnumDecl> = Vec::new();
    let mut defs: Vec<LoweredV3DefDecl> = Vec::new();
    let mut vocabs: Vec<String> = Vec::new();
    let mut extern_ports: Vec<LoweredV3ExternPort> = Vec::new();
    let mut hyperprops_by_target: HashMap<String, Vec<&HyperpropertyBlock>> = HashMap::new();
    let mut machines_by_name: HashMap<String, &MachineSpec> = HashMap::new();
    let mut deploys_by_name: HashMap<String, &DeployBlock> = HashMap::new();

    for item in &ast.items {
        match item {
            TopItem::Import(imp) => {
                let entry = format_import_vocab(&imp.name.node, imp.alias.as_ref());
                push_unique(&mut vocabs, &entry);
            }
            TopItem::UseVocab(uv) => {
                let entry = format_use_vocab(uv);
                push_unique(&mut vocabs, &entry);
            }
            TopItem::Stratified(s) => {
                params.push(LoweredV3ParamDecl {
                    name: "__stratified_level".to_string(),
                    ty: LoweredV3Type::SpecLevel { lvl: s.level },
                    val: LoweredV3Expr::U64Lit(s.level),
                });
            }
            TopItem::Param(p) => {
                let lowered = lower_param_decl(p, &param_vals)?;
                if let Some(v) = eval_param_u64(p, &param_vals) {
                    param_vals.insert(p.name.node.clone(), v);
                }
                params.push(lowered);
            }
            TopItem::Principal(pr) => {
                let count_expr = match &pr.count {
                    Some(dim) => LoweredV3Expr::U64Lit(resolve_dim_strict(dim, &param_vals)?),
                    None => LoweredV3Expr::U64Lit(1),
                };
                params.push(LoweredV3ParamDecl {
                    name: format!("__principal_{}", pr.name.node),
                    ty: LoweredV3Type::Named("Principal".to_string()),
                    val: count_expr,
                });
            }
            TopItem::Struct(st) => {
                structs.push(lower_struct_decl(st, &param_vals)?);
            }
            TopItem::Enum(en) => {
                enums.push(lower_enum_decl(en, &param_vals)?);
            }
            TopItem::Def(d) => {
                defs.push(lower_def_decl(d, &param_vals)?);
            }
            TopItem::Inductive(ind) => {
                defs.push(lower_inductive_as_def(ind, &param_vals)?);
            }
            TopItem::ExternPort(ep) => {
                extern_ports.push(lower_extern_port(ep, &param_vals)?);
            }
            TopItem::Vocab(vb) => {
                push_unique(&mut vocabs, &vb.name.node);
                for vi in &vb.items {
                    match vi {
                        VocabItem::UseVocab(uv) => {
                            let entry = format_use_vocab(uv);
                            push_unique(&mut vocabs, &entry);
                        }
                        VocabItem::Param(p) => {
                            let lowered = lower_param_decl(p, &param_vals)?;
                            if let Some(v) = eval_param_u64(p, &param_vals) {
                                param_vals.insert(p.name.node.clone(), v);
                            }
                            params.push(lowered);
                        }
                        VocabItem::Struct(st) => {
                            structs.push(lower_struct_decl(st, &param_vals)?);
                        }
                        VocabItem::Enum(en) => {
                            enums.push(lower_enum_decl(en, &param_vals)?);
                        }
                        VocabItem::Def(d) => {
                            defs.push(lower_def_decl(d, &param_vals)?);
                        }
                        VocabItem::Inductive(ind) => {
                            defs.push(lower_inductive_as_def(ind, &param_vals)?);
                        }
                        VocabItem::ExternPort(ep) => {
                            extern_ports.push(lower_extern_port(ep, &param_vals)?);
                        }
                        VocabItem::Assume(a) => {
                            let mut ectx = ExprLowerCtx::new(&param_vals, &[]);
                            extern_ports.push(LoweredV3ExternPort {
                                name: format!("{}_assume", vb.name.node),
                                effects: Vec::new(),
                                events: Vec::new(),
                                assumptions: vec![lower_expr(&a.expr, &mut ectx)?],
                            });
                        }
                        VocabItem::Invariant(inv) => {
                            let mut ectx = ExprLowerCtx::new(&param_vals, &[]);
                            defs.push(LoweredV3DefDecl {
                                name: format!("__vocab_{}_inv_{}", vb.name.node, defs.len()),
                                params: Vec::new(),
                                ret_ty: LoweredV3Type::Bool,
                                body: lower_expr(inv, &mut ectx)?,
                            });
                        }
                        VocabItem::Label(_) => {}
                    }
                }
            }
            TopItem::Hyperproperty(hp) => {
                hyperprops_by_target
                    .entry(hp.target.node.clone())
                    .or_default()
                    .push(hp);
            }
            TopItem::Machine(m) => {
                machines_by_name.insert(m.name.node.clone(), m);
            }
            TopItem::Deploy(d) => {
                deploys_by_name.insert(d.name.node.clone(), d);
            }
            TopItem::Defaults(_)
            | TopItem::Pure(_)
            | TopItem::Stream(_)
            | TopItem::Relate(_)
            | TopItem::Protocol(_)
            | TopItem::Compose(_)
            | TopItem::Crn(_) => {}
        }
    }

    Ok(FileTopContext {
        param_vals,
        params,
        structs,
        enums,
        defs,
        vocabs,
        extern_ports,
        hyperprops_by_target,
        machines_by_name,
        deploys_by_name,
    })
}

// ---------------------------------------------------------------------------
// Per-Construct Lossless Behavioral Lowerers
// ---------------------------------------------------------------------------

type PureLowerResult = (
    LoweredV3PureSpec,
    HashMap<String, u64>,
    HashMap<String, (u64, u64)>,
);

fn lower_pure_spec(spec: &PureSpec, top: &FileTopContext<'_>) -> Result<PureLowerResult, SpecError> {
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

    let (params, param_vals) = extend_lowered_params(&top.params, &top.param_vals, &spec.params)?;
    let vocabs = merge_vocabs(&top.vocabs, &spec.vocab_uses);

    let mut inputs = Vec::with_capacity(spec.inputs.len());
    let mut array_lens = HashMap::new();
    for inp in &spec.inputs {
        if let Some(bounds) = type_len_bounds(&inp.ty.node, &param_vals) {
            array_lens.insert(inp.name.node.clone(), bounds);
        }
        inputs.push(lower_var_decl(inp, &param_vals)?);
    }

    let mut outputs = Vec::with_capacity(spec.outputs.len());
    for out in &spec.outputs {
        outputs.push(lower_var_decl(out, &param_vals)?);
    }

    let entropies = lower_entropy_decls(&spec.entropies, &param_vals)?;

    let mut ectx = ExprLowerCtx::new(&param_vals, &[]);
    let mut requires = Vec::with_capacity(spec.requires.len());
    for req in &spec.requires {
        requires.push(lower_expr(req, &mut ectx)?);
    }
    let mut ensures = Vec::with_capacity(spec.ensures.len());
    for ens in &spec.ensures {
        ensures.push(lower_expr(ens, &mut ectx)?);
    }

    let tie = spec
        .ties
        .first()
        .map_or(TiePolicy::Any, |t| TiePolicy::from(t.node));
    let hypers = lower_all_hypers(&spec.hypers, &spec.name.node, top, &param_vals)?;

    Ok((
        LoweredV3PureSpec {
            name: spec.name.node.clone(),
            params,
            structs: top.structs.clone(),
            enums: top.enums.clone(),
            defs: top.defs.clone(),
            vocabs,
            inputs,
            outputs,
            entropies,
            requires,
            ensures,
            tie,
            hypers,
        },
        param_vals,
        array_lens,
    ))
}

fn lower_machine_spec(
    spec: &MachineSpec,
    top: &FileTopContext<'_>,
    include_top_decls: bool,
) -> Result<(LoweredV3MachineSpec, HashMap<String, u64>), SpecError> {
    if spec.handlers.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: spec.span,
            message: format!(
                "machine '{}' must declare at least one 'on' handler",
                spec.name.node
            ),
        });
    }

    let (base_params, base_structs, base_enums, mut defs, base_vocabs, mut extern_ports) =
        if include_top_decls {
            (
                top.params.as_slice(),
                top.structs.clone(),
                top.enums.clone(),
                top.defs.clone(),
                top.vocabs.as_slice(),
                top.extern_ports.clone(),
            )
        } else {
            (
                &[][..],
                Vec::new(),
                Vec::new(),
                Vec::new(),
                &[][..],
                Vec::new(),
            )
        };

    let (params, param_vals) = extend_lowered_params(base_params, &top.param_vals, &spec.params)?;
    let vocabs = merge_vocabs(base_vocabs, &spec.vocab_uses);

    let mut states = Vec::with_capacity(spec.states.len());
    for st in &spec.states {
        states.push(lower_state_decl(st, &param_vals)?);
    }

    let mut effects = Vec::with_capacity(spec.effects.len());
    let mut effect_tags: HashMap<String, u64> = HashMap::new();
    for (idx, eff) in spec.effects.iter().enumerate() {
        let tag = idx as u64;
        effect_tags.insert(eff.name.node.clone(), tag);
        let mut eff_params = Vec::with_capacity(eff.params.len());
        for p in &eff.params {
            eff_params.push(lower_var_decl(p, &param_vals)?);
        }
        effects.push(LoweredV3EffectDecl {
            name: eff.name.node.clone(),
            tag,
            params: eff_params,
        });
    }

    for ep in &spec.extern_ports {
        extern_ports.push(lower_extern_port(ep, &param_vals)?);
    }
    if !spec.assumes.is_empty() {
        let mut ectx = ExprLowerCtx::new(&param_vals, &[]);
        let mut assumptions = Vec::with_capacity(spec.assumes.len());
        for a in &spec.assumes {
            assumptions.push(lower_expr(&a.expr, &mut ectx)?);
        }
        extern_ports.push(LoweredV3ExternPort {
            name: format!("{}_assumptions", spec.name.node),
            effects: Vec::new(),
            events: Vec::new(),
            assumptions,
        });
    }

    // Preserve ODE clauses losslessly as typed helper definitions.
    let mut ectx = ExprLowerCtx::new(&param_vals, &[]);
    for ode in &spec.odes {
        defs.push(LoweredV3DefDecl {
            name: format!("__ode_{}", ode.var.node),
            params: Vec::new(),
            ret_ty: LoweredV3Type::RealEps {
                eps_num: 0,
                eps_den: 1,
            },
            body: lower_expr(&ode.rhs, &mut ectx)?,
        });
    }

    let entropies = lower_entropy_decls(&spec.entropies, &param_vals)?;

    let mut invariants = Vec::with_capacity(spec.invariants.len());
    for inv in &spec.invariants {
        invariants.push(lower_expr(inv, &mut ectx)?);
    }

    let recovers: Vec<LoweredV3RecoverClause> = spec
        .recovers
        .iter()
        .map(|r| LoweredV3RecoverClause {
            steps: r.steps,
            via_handler: r.via_handler.as_ref().map(|h| h.node.clone()),
        })
        .collect();

    let hypers = lower_all_hypers(&spec.hypers, &spec.name.node, top, &param_vals)?;

    let mut handlers = Vec::with_capacity(spec.handlers.len());
    for (idx, h) in spec.handlers.iter().enumerate() {
        handlers.push(lower_handler_def(
            h,
            idx as u64,
            &param_vals,
            &mut effect_tags,
        )?);
    }

    Ok((
        LoweredV3MachineSpec {
            name: spec.name.node.clone(),
            params,
            structs: base_structs,
            enums: base_enums,
            defs,
            vocabs,
            states,
            effects,
            extern_ports,
            entropies,
            invariants,
            recovers,
            hypers,
            handlers,
        },
        param_vals,
    ))
}

type StreamLowerResult = (
    LoweredV3StreamSpec,
    HashMap<String, u64>,
    HashMap<String, (u64, u64)>,
);

fn lower_stream_spec(
    spec: &StreamSpec,
    top: &FileTopContext<'_>,
    v3_meta: &SpecV3Metadata,
) -> Result<StreamLowerResult, SpecError> {
    if !v3_meta.productive_stream {
        return Err(SpecError::NonProductiveStream {
            span: spec.span,
            message: format!("stream '{}' is not productive", spec.name.node),
        });
    }
    if spec.outputs.is_empty() {
        return Err(SpecError::NonProductiveStream {
            span: spec.span,
            message: format!(
                "stream '{}' must declare at least one output",
                spec.name.node
            ),
        });
    }

    let (params, param_vals) = extend_lowered_params(&top.params, &top.param_vals, &spec.params)?;
    let vocabs = merge_vocabs(&top.vocabs, &spec.vocab_uses);

    let mut states = Vec::with_capacity(spec.states.len());
    for st in &spec.states {
        states.push(lower_state_decl(st, &param_vals)?);
    }

    let mut inputs = Vec::with_capacity(spec.inputs.len());
    let mut array_lens = HashMap::new();
    for inp in &spec.inputs {
        if let Some(bounds) = type_len_bounds(&inp.ty.node, &param_vals) {
            array_lens.insert(inp.name.node.clone(), bounds);
        }
        inputs.push(lower_var_decl(inp, &param_vals)?);
    }

    let mut outputs = Vec::with_capacity(spec.outputs.len());
    for out in &spec.outputs {
        outputs.push(lower_var_decl(out, &param_vals)?);
    }

    let entropies = lower_entropy_decls(&spec.entropies, &param_vals)?;

    let mut ectx = ExprLowerCtx::new(&param_vals, &[]);
    let mut invariants = Vec::with_capacity(spec.invariants.len());
    for inv in &spec.invariants {
        invariants.push(lower_expr(inv, &mut ectx)?);
    }

    let mut requires = Vec::with_capacity(spec.requires.len());
    for req in &spec.requires {
        requires.push(lower_expr(req, &mut ectx)?);
    }

    let mut ensures = Vec::with_capacity(spec.ensures.len());
    for ens in &spec.ensures {
        ensures.push(lower_expr(ens, &mut ectx)?);
    }

    let mut effect_tags: HashMap<String, u64> = HashMap::new();
    let mut chunk_stmts = Vec::new();
    if let Some(ref chunk) = spec.chunk {
        for stmt in &chunk.body {
            if let Some(lowered) = lower_chunk_stmt(stmt, &param_vals, &mut effect_tags)? {
                chunk_stmts.push(lowered);
            }
        }
    }

    if chunk_stmts.is_empty() && ensures.is_empty() {
        return Err(SpecError::NonProductiveStream {
            span: spec.span,
            message: format!(
                "stream '{}' must have at least one chunk statement or ensure clause",
                spec.name.node
            ),
        });
    }

    let hypers = lower_all_hypers(&spec.hypers, &spec.name.node, top, &param_vals)?;

    Ok((
        LoweredV3StreamSpec {
            name: spec.name.node.clone(),
            params,
            structs: top.structs.clone(),
            enums: top.enums.clone(),
            defs: top.defs.clone(),
            vocabs,
            states,
            inputs,
            outputs,
            entropies,
            invariants,
            chunk_stmts,
            requires,
            ensures,
            hypers,
            productive: v3_meta.productive_stream,
        },
        param_vals,
        array_lens,
    ))
}

type RelateLowerResult = (
    LoweredV3RelateSpec,
    HashMap<String, u64>,
    HashMap<String, (u64, u64)>,
);

fn lower_relate_spec(
    spec: &RelateSpec,
    top: &FileTopContext<'_>,
) -> Result<RelateLowerResult, SpecError> {
    if spec.ensures.is_empty() && spec.roundtrips.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: spec.span,
            message: format!(
                "relate spec '{}' must declare at least one 'ensure' or 'roundtrip' clause",
                spec.name.node
            ),
        });
    }

    let (params, param_vals) = extend_lowered_params(&top.params, &top.param_vals, &spec.params)?;
    let vocabs = merge_vocabs(&top.vocabs, &spec.vocab_uses);

    let mut array_lens = HashMap::new();
    if let Some(bounds) = type_len_bounds(&spec.lhs.ty.node, &param_vals) {
        array_lens.insert(spec.lhs.name.node.clone(), bounds);
    }
    if let Some(bounds) = type_len_bounds(&spec.rhs.ty.node, &param_vals) {
        array_lens.insert(spec.rhs.name.node.clone(), bounds);
    }

    let lhs = lower_var_decl(&spec.lhs, &param_vals)?;
    let rhs = lower_var_decl(&spec.rhs, &param_vals)?;

    let mut ectx = ExprLowerCtx::new(&param_vals, &[]);
    let mut requires = Vec::with_capacity(spec.requires.len());
    for req in &spec.requires {
        requires.push(lower_expr(req, &mut ectx)?);
    }
    let mut ensures = Vec::with_capacity(spec.ensures.len());
    for ens in &spec.ensures {
        ensures.push(lower_expr(ens, &mut ectx)?);
    }

    let mut roundtrips = Vec::with_capacity(spec.roundtrips.len());
    for rt in &spec.roundtrips {
        roundtrips.push(LoweredV3Roundtrip {
            name: rt.name.node.clone(),
            body: lower_expr(&rt.expr, &mut ectx)?,
        });
    }

    // Preserve any inline or top-level hyperproperties on `relate` via helper defs so nothing is dropped.
    let mut defs = top.defs.clone();
    let hypers = lower_all_hypers(&spec.hypers, &spec.name.node, top, &param_vals)?;
    for (idx, hc) in hypers.into_iter().enumerate() {
        defs.push(LoweredV3DefDecl {
            name: format!("__relate_hyper_{idx}_{}_{}", hc.run1, hc.run2),
            params: Vec::new(),
            ret_ty: LoweredV3Type::Bool,
            body: hc.body,
        });
    }

    Ok((
        LoweredV3RelateSpec {
            name: spec.name.node.clone(),
            params,
            structs: top.structs.clone(),
            enums: top.enums.clone(),
            defs,
            vocabs,
            lhs,
            rhs,
            requires,
            ensures,
            roundtrips,
        },
        param_vals,
        array_lens,
    ))
}

fn lower_protocol_spec(
    proto: &ProtocolBlock,
    top: &FileTopContext<'_>,
) -> Result<(LoweredV3ProtocolSpec, HashMap<String, u64>), SpecError> {
    if proto.roles.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: proto.span,
            message: format!(
                "protocol '{}' must declare at least one 'role'",
                proto.name.node
            ),
        });
    }
    if proto.steps.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: proto.span,
            message: format!(
                "protocol '{}' must declare at least one 'step'",
                proto.name.node
            ),
        });
    }

    let (params, param_vals) = extend_lowered_params(&top.params, &top.param_vals, &proto.params)?;
    let vocabs = merge_vocabs(&top.vocabs, &proto.vocab_uses);
    let roles: Vec<String> = proto.roles.iter().map(|r| r.node.clone()).collect();

    let mut states = Vec::with_capacity(proto.states.len());
    for st in &proto.states {
        states.push(lower_state_decl(st, &param_vals)?);
    }

    let mut effects = Vec::with_capacity(proto.effects.len());
    let mut effect_tags: HashMap<String, u64> = HashMap::new();
    for (idx, eff) in proto.effects.iter().enumerate() {
        let tag = idx as u64;
        effect_tags.insert(eff.name.node.clone(), tag);
        let mut eff_params = Vec::with_capacity(eff.params.len());
        for p in &eff.params {
            eff_params.push(lower_var_decl(p, &param_vals)?);
        }
        effects.push(LoweredV3EffectDecl {
            name: eff.name.node.clone(),
            tag,
            params: eff_params,
        });
    }

    let mut ectx = ExprLowerCtx::new(&param_vals, &[]);
    let mut invariants = Vec::with_capacity(proto.invariants.len());
    for inv in &proto.invariants {
        invariants.push(lower_expr(inv, &mut ectx)?);
    }

    let mut defs = top.defs.clone();
    let hypers = lower_all_hypers(&proto.hypers, &proto.name.node, top, &param_vals)?;
    for (idx, hc) in hypers.into_iter().enumerate() {
        defs.push(LoweredV3DefDecl {
            name: format!("__protocol_hyper_{idx}_{}_{}", hc.run1, hc.run2),
            params: Vec::new(),
            ret_ty: LoweredV3Type::Bool,
            body: hc.body,
        });
    }

    let mut steps = Vec::with_capacity(proto.steps.len());
    for (idx, step) in proto.steps.iter().enumerate() {
        let mut step_params = Vec::with_capacity(step.params.len());
        for p in &step.params {
            step_params.push(lower_var_decl(p, &param_vals)?);
        }
        let ok_ty = lower_type(&step.ok_type, &param_vals, 0)?;

        let mut stmts = Vec::with_capacity(step.whens.len() + step.body.len());
        let mut wctx = ExprLowerCtx::new(&param_vals, &[]);
        for w in &step.whens {
            stmts.push(LoweredV3Stmt::Req(lower_expr(w, &mut wctx)?));
        }
        for stmt in &step.body {
            if let Some(lowered) = lower_handler_stmt(stmt, &param_vals, &mut effect_tags, 0)? {
                stmts.push(lowered);
            }
        }
        if stmts.is_empty() {
            return Err(SpecError::VacuousSpec {
                span: step.span,
                message: format!(
                    "protocol '{}' step '{}' must contain at least one behavioral statement",
                    proto.name.node, step.name.node
                ),
            });
        }
        steps.push(LoweredV3HandlerDef {
            name: step.name.node.clone(),
            cmd_id: idx as u64,
            params: step_params,
            ok_ty,
            stmts,
        });
    }

    Ok((
        LoweredV3ProtocolSpec {
            name: proto.name.node.clone(),
            params,
            structs: top.structs.clone(),
            enums: top.enums.clone(),
            defs,
            vocabs,
            roles,
            states,
            effects,
            invariants,
            steps,
        },
        param_vals,
    ))
}

fn lower_compose_spec(
    comp: &ComposeSpec,
    top: &FileTopContext<'_>,
) -> Result<LoweredV3ComposeSpec, SpecError> {
    if comp.uses.is_empty() && comp.spawns.is_empty() {
        return Err(SpecError::InvalidComposition {
            span: comp.span,
            message: format!(
                "compose '{}' must declare at least one 'use' or 'spawn' child machine",
                comp.name.node
            ),
        });
    }

    let mut params = top.params.clone();
    let mut defs = top.defs.clone();
    let vocabs = merge_vocabs(&top.vocabs, &comp.vocab_uses);

    // Preserve compose-local principals, channels, fault/network models, at_most, utilities, refines
    // losslessly so zero behavioral clauses are dropped.
    for pr in &comp.principals {
        let count_expr = match &pr.count {
            Some(dim) => LoweredV3Expr::U64Lit(resolve_dim_strict(dim, &top.param_vals)?),
            None => LoweredV3Expr::U64Lit(1),
        };
        params.push(LoweredV3ParamDecl {
            name: format!("__principal_{}", pr.name.node),
            ty: LoweredV3Type::Named("Principal".to_string()),
            val: count_expr,
        });
    }
    if let Some(ref fm) = comp.fault_model {
        let label = match fm.node {
            FaultModel::CrashStop => "crash_stop",
            FaultModel::CrashRecovery => "crash_recovery",
            FaultModel::Byzantine => "byzantine",
        };
        params.push(LoweredV3ParamDecl {
            name: "__fault_model".to_string(),
            ty: LoweredV3Type::Named("FaultModel".to_string()),
            val: LoweredV3Expr::StrLit(label.to_string()),
        });
    }
    if let Some(ref nm) = comp.network_model {
        let label = match nm.node {
            NetworkModel::Synchronous => "synchronous",
            NetworkModel::PartialSynchrony => "partial_synchrony",
            NetworkModel::Asynchronous => "asynchronous",
        };
        params.push(LoweredV3ParamDecl {
            name: "__network_model".to_string(),
            ty: LoweredV3Type::Named("NetworkModel".to_string()),
            val: LoweredV3Expr::StrLit(label.to_string()),
        });
    }
    for (idx, am) in comp.at_most.iter().enumerate() {
        let mut args = vec![
            LoweredV3Expr::U64Lit(am.faulty),
            LoweredV3Expr::U64Lit(am.total),
        ];
        if let Some(ref among) = am.among {
            args.push(LoweredV3Expr::StrLit(among.node.clone()));
        }
        params.push(LoweredV3ParamDecl {
            name: format!("__at_most_{idx}"),
            ty: LoweredV3Type::Bool,
            val: LoweredV3Expr::Call {
                fn_name: "at_most_faulty".to_string(),
                args,
            },
        });
    }
    for ch in &comp.channels {
        let elem = lower_type(&ch.elem_ty, &top.param_vals, 0)?;
        let mode_strs: Vec<LoweredV3Expr> = ch
            .modes
            .iter()
            .map(|m| LoweredV3Expr::StrLit(format!("{m:?}")))
            .collect();
        params.push(LoweredV3ParamDecl {
            name: format!("__channel_{}", ch.name.node),
            ty: LoweredV3Type::Chan {
                inner: Box::new(elem),
            },
            val: LoweredV3Expr::ArrayLit(mode_strs),
        });
    }
    for nc in &comp.new_channels {
        let elem = lower_type(&nc.elem_ty, &top.param_vals, 0)?;
        params.push(LoweredV3ParamDecl {
            name: format!("__new_channel_{}", nc.name.node),
            ty: LoweredV3Type::Chan {
                inner: Box::new(elem),
            },
            val: LoweredV3Expr::UnitLit,
        });
    }
    for (idx, rf) in comp.refines.iter().enumerate() {
        params.push(LoweredV3ParamDecl {
            name: format!("__refines_{idx}"),
            ty: LoweredV3Type::Named("Refines".to_string()),
            val: LoweredV3Expr::StrLit(rf.node.clone()),
        });
    }
    for util in &comp.utilities {
        let mut u_params = Vec::with_capacity(util.params.len());
        for p in &util.params {
            u_params.push(lower_var_decl(p, &top.param_vals)?);
        }
        let mut ectx = ExprLowerCtx::new(&top.param_vals, &[]);
        defs.push(LoweredV3DefDecl {
            name: format!("__utility_{}", util.principal.node),
            params: u_params,
            ret_ty: LoweredV3Type::U64,
            body: lower_expr(&util.expr, &mut ectx)?,
        });
    }

    // Recursively lower EVERY `use` child machine as a full `LoweredV3MachineSpec`.
    let mut children = Vec::with_capacity(comp.uses.len());
    for u in &comp.uses {
        let Some(&m) = top.machines_by_name.get(&u.machine.node) else {
            return Err(SpecError::InvalidComposition {
                span: u.machine.span,
                message: format!(
                    "compose '{}' references unknown child machine '{}'",
                    comp.name.node, u.machine.node
                ),
            });
        };
        let (child_v3, _) = lower_machine_spec(m, top, false)?;
        children.push((u.alias.node.clone(), child_v3));
    }

    // Recursively lower EVERY `spawn` child machine into `children` AND record `(alias, machine)` in `spawns`.
    let mut spawns = Vec::with_capacity(comp.spawns.len());
    for sp in &comp.spawns {
        let Some(&m) = top.machines_by_name.get(&sp.machine.node) else {
            return Err(SpecError::InvalidComposition {
                span: sp.machine.span,
                message: format!(
                    "compose '{}' spawns unknown child machine '{}'",
                    comp.name.node, sp.machine.node
                ),
            });
        };
        let (mut child_v3, _) = lower_machine_spec(m, top, false)?;
        if !sp.args.is_empty() {
            let mut ectx = ExprLowerCtx::new(&top.param_vals, &[]);
            for (arg_idx, arg) in sp.args.iter().enumerate() {
                child_v3.params.push(LoweredV3ParamDecl {
                    name: format!("__spawn_arg_{arg_idx}"),
                    ty: LoweredV3Type::U64,
                    val: lower_expr(arg, &mut ectx)?,
                });
            }
        }
        if !children.iter().any(|(a, _)| a == &sp.alias.node) {
            children.push((sp.alias.node.clone(), child_v3));
        }
        spawns.push((sp.alias.node.clone(), sp.machine.node.clone()));
    }

    let routes: Vec<LoweredV3RouteEdge> = comp
        .routes
        .iter()
        .map(|r| LoweredV3RouteEdge {
            src_alias: r.src_alias.node.clone(),
            src_eff: r.src_effect.node.clone(),
            dst_alias: r.dst_alias.node.clone(),
            dst_cmd: r.dst_handler.node.clone(),
        })
        .collect();

    let mut exposed_handlers = Vec::with_capacity(comp.exposed_handlers.len());
    for (idx, eh) in comp.exposed_handlers.iter().enumerate() {
        let mut h_params = Vec::with_capacity(eh.params.len());
        for p in &eh.params {
            h_params.push(lower_var_decl(p, &top.param_vals)?);
        }
        let arg_exprs: Vec<LoweredV3Expr> = eh
            .dst_args
            .iter()
            .map(|a| LoweredV3Expr::Var(a.node.clone()))
            .collect();
        exposed_handlers.push(LoweredV3ExposedHandler {
            name: eh.name.node.clone(),
            cmd_id: idx as u64,
            params: h_params,
            target_alias: eh.dst_alias.node.clone(),
            target_cmd: eh.dst_handler.node.clone(),
            arg_exprs,
        });
    }

    let exposed_effects: Vec<(String, String, String)> = comp
        .exposed_effects
        .iter()
        .map(|ee| {
            let ext_name = ee
                .external_name
                .as_ref()
                .map_or_else(|| ee.src_effect.node.clone(), |s| s.node.clone());
            (
                ee.src_alias.node.clone(),
                ee.src_effect.node.clone(),
                ext_name,
            )
        })
        .collect();

    let mut ectx = ExprLowerCtx::new(&top.param_vals, &[]);
    let mut invariants = Vec::with_capacity(comp.invariants.len());
    for inv in &comp.invariants {
        invariants.push(lower_expr(inv, &mut ectx)?);
    }

    let mut ensures = Vec::with_capacity(comp.ensures.len());
    for ens in &comp.ensures {
        ensures.push(match ens {
            ComposeEnsureClause::IncentiveCompatible { principal, .. } => LoweredV3Expr::Call {
                fn_name: "incentive_compatible".to_string(),
                args: vec![LoweredV3Expr::Var(principal.node.clone())],
            },
            ComposeEnsureClause::NashEquilibrium { .. } => LoweredV3Expr::Call {
                fn_name: "nash_equilibrium".to_string(),
                args: Vec::new(),
            },
            ComposeEnsureClause::Accountable {
                principal, pred, ..
            } => LoweredV3Expr::Call {
                fn_name: "accountable".to_string(),
                args: vec![
                    LoweredV3Expr::Var(principal.node.clone()),
                    lower_expr(pred, &mut ectx)?,
                ],
            },
            ComposeEnsureClause::Expr(e) => lower_expr(e, &mut ectx)?,
        });
    }

    // Preserve compose hyperproperties losslessly as helper definitions.
    let hypers = lower_all_hypers(&comp.hypers, &comp.name.node, top, &top.param_vals)?;
    for (idx, hc) in hypers.into_iter().enumerate() {
        defs.push(LoweredV3DefDecl {
            name: format!("__compose_hyper_{idx}_{}_{}", hc.run1, hc.run2),
            params: Vec::new(),
            ret_ty: LoweredV3Type::Bool,
            body: hc.body,
        });
    }

    let max_hops = comp.max_hops.first().map_or(DEFAULT_MAX_HOPS, |m| m.node);

    Ok(LoweredV3ComposeSpec {
        name: comp.name.node.clone(),
        is_async: comp.is_async,
        params,
        structs: top.structs.clone(),
        enums: top.enums.clone(),
        defs,
        vocabs,
        children,
        spawns,
        routes,
        exposed_handlers,
        exposed_effects,
        invariants,
        ensures,
        max_hops,
    })
}

fn lower_crn_spec(
    crn: &CrnSpec,
    top: &FileTopContext<'_>,
) -> Result<(LoweredV3CrnSpec, HashMap<String, u64>), SpecError> {
    if crn.populations.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: crn.span,
            message: format!(
                "CRN '{}' must declare at least one 'population'",
                crn.name.node
            ),
        });
    }
    if crn.rules.is_empty() && crn.handlers.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: crn.span,
            message: format!(
                "CRN '{}' must declare at least one 'rule' or 'on' handler",
                crn.name.node
            ),
        });
    }

    let (mut params, param_vals) = extend_lowered_params(&top.params, &top.param_vals, &crn.params)?;
    let vocabs = merge_vocabs(&top.vocabs, &crn.vocab_uses);

    let mut enums = top.enums.clone();
    for en in &crn.enums {
        enums.push(lower_enum_decl(en, &param_vals)?);
    }

    let mut populations = Vec::with_capacity(crn.populations.len());
    for pop in &crn.populations {
        let cap_val = if let Some(ref cap) = pop.cap {
            let v = resolve_dim_strict(cap, &param_vals)?;
            params.push(LoweredV3ParamDecl {
                name: format!("__pop_cap_{}", pop.name.node),
                ty: LoweredV3Type::U64,
                val: LoweredV3Expr::U64Lit(v),
            });
            v
        } else {
            1
        };
        populations.push((pop.name.node.clone(), cap_val));
    }

    let mut rules = Vec::with_capacity(crn.rules.len());
    for rule in &crn.rules {
        if rule.rate.num < 0 || rule.rate.den == 0 {
            return Err(SpecError::InvalidDomain {
                span: rule.rate.span,
                message: format!(
                    "CRN rule '{}' rate must be non-negative with denominator >= 1",
                    rule.name.node
                ),
            });
        }
        let (num, den) = rule.rate.normalized_parts();
        rules.push(LoweredV3CrnRule {
            reactants: rule.reactants.iter().map(|r| r.node.clone()).collect(),
            products: rule.products.iter().map(|p| p.node.clone()).collect(),
            rate_num: num as u64,
            rate_den: den,
        });
    }

    let mut states = Vec::with_capacity(crn.states.len());
    for st in &crn.states {
        states.push(lower_state_decl(st, &param_vals)?);
    }

    let mut ectx = ExprLowerCtx::new(&param_vals, &[]);
    let mut invariants = Vec::with_capacity(crn.invariants.len());
    for inv in &crn.invariants {
        invariants.push(lower_expr(inv, &mut ectx)?);
    }

    let mut ensures = Vec::with_capacity(crn.ensures.len());
    for ens in &crn.ensures {
        ensures.push(lower_expr(ens, &mut ectx)?);
    }

    let mut effect_tags: HashMap<String, u64> = HashMap::new();
    let mut handlers = Vec::with_capacity(crn.handlers.len());
    for (idx, h) in crn.handlers.iter().enumerate() {
        handlers.push(lower_handler_def(
            h,
            idx as u64,
            &param_vals,
            &mut effect_tags,
        )?);
    }

    Ok((
        LoweredV3CrnSpec {
            name: crn.name.node.clone(),
            params,
            structs: top.structs.clone(),
            enums,
            defs: top.defs.clone(),
            vocabs,
            populations,
            rules,
            states,
            invariants,
            ensures,
            handlers,
        },
        param_vals,
    ))
}

// ---------------------------------------------------------------------------
// Deploy-Only Budget Extraction (`DeployBudgetV3Spec`)
// ---------------------------------------------------------------------------

fn extract_deploy_budget_v3(
    inline_budgets: &[BudgetClause],
    deploy: Option<&DeployBlock>,
    v3_meta: &SpecV3Metadata,
    lowered_v2: &LoweredSpec,
    explicit_effect_budget: Option<u64>,
    params: &HashMap<String, u64>,
    array_lens: &HashMap<String, (u64, u64)>,
) -> Result<DeployBudgetV3Spec, SpecError> {
    let step_budget = lowered_v2.budget_expr().normalize();
    let max_effects = explicit_effect_budget.unwrap_or_else(|| lowered_v2.max_effects());
    let stream_within_steps = v3_meta.stream_within_steps.map(BudgetExpr::normalize);

    let mut encode_step_budget: Option<BudgetExpr> = None;
    let mut decode_step_budget: Option<BudgetExpr> = None;
    let mut expected_budget: Option<BudgetExpr> = None;

    let all_clauses = inline_budgets
        .iter()
        .chain(deploy.into_iter().flat_map(|d| d.budgets.iter()));

    for clause in all_clauses {
        match clause {
            BudgetClause::DirSteps { dir, expr, .. } => {
                let lowered = lower_v3_budget_expr(expr, params, array_lens)?.normalize();
                match dir.node.as_str() {
                    "encode" | "forward" => encode_step_budget = Some(lowered),
                    "decode" | "inverse" => decode_step_budget = Some(lowered),
                    _ => {}
                }
            }
            BudgetClause::ExpectedSteps { expr, .. } => {
                expected_budget = Some(lower_v3_budget_expr(expr, params, array_lens)?.normalize());
            }
            _ => {}
        }
    }

    let (expected_steps_num, expected_steps_den) = if let Some(eb) = expected_budget {
        let rep_n = lowered_v2.representative_n();
        let lin_den = eb.lin_den.max(1) as u128;
        let non_lin = (eb.log_mul as u128)
            .saturating_mul(nat_log2(rep_n) as u128)
            .saturating_add(
                (eb.quad_mul as u128)
                    .saturating_mul((rep_n as u128).saturating_mul(rep_n as u128)),
            )
            .saturating_add(eb.const_val as u128);
        let raw_num = (eb.lin_num as u128)
            .saturating_mul(rep_n as u128)
            .saturating_add(non_lin.saturating_mul(lin_den));
        if raw_num == 0 {
            (Some(1), Some(1))
        } else {
            let g = gcd_u128(raw_num, lin_den).max(1);
            (
                Some((raw_num / g).min(u64::MAX as u128) as u64),
                Some((lin_den / g).max(1).min(u64::MAX as u128) as u64),
            )
        }
    } else {
        (None, None)
    };

    Ok(DeployBudgetV3Spec {
        step_budget,
        max_effects,
        stream_within_steps,
        encode_step_budget,
        decode_step_budget,
        expected_steps_num,
        expected_steps_den,
    })
}

// ---------------------------------------------------------------------------
// Declaration, Type, Expression, LValue, and Statement Lowerers
// ---------------------------------------------------------------------------

fn extend_lowered_params(
    base_decls: &[LoweredV3ParamDecl],
    base_vals: &HashMap<String, u64>,
    local_decls: &[ParamDecl],
) -> Result<(Vec<LoweredV3ParamDecl>, HashMap<String, u64>), SpecError> {
    let mut decls = base_decls.to_vec();
    let mut vals = base_vals.clone();
    for p in local_decls {
        let lowered = lower_param_decl(p, &vals)?;
        if let Some(v) = eval_param_u64(p, &vals) {
            vals.insert(p.name.node.clone(), v);
        }
        decls.push(lowered);
    }
    Ok((decls, vals))
}

fn lower_param_decl(
    p: &ParamDecl,
    params: &HashMap<String, u64>,
) -> Result<LoweredV3ParamDecl, SpecError> {
    let ty = lower_type(&p.ty, params, 0)?;
    let mut ectx = ExprLowerCtx::new(params, &[]);
    let val = lower_expr_with_type_hint(&p.expr, &p.ty.node, &mut ectx)?;
    Ok(LoweredV3ParamDecl {
        name: p.name.node.clone(),
        ty,
        val,
    })
}

fn lower_var_decl(
    v: &VarDecl,
    params: &HashMap<String, u64>,
) -> Result<LoweredV3VarDecl, SpecError> {
    Ok(LoweredV3VarDecl {
        name: v.name.node.clone(),
        ty: lower_type(&v.ty, params, 0)?,
    })
}

fn lower_struct_decl(
    st: &StructDecl,
    params: &HashMap<String, u64>,
) -> Result<LoweredV3StructDecl, SpecError> {
    let mut fields = Vec::with_capacity(st.fields.len());
    for f in &st.fields {
        fields.push(lower_var_decl(f, params)?);
    }
    Ok(LoweredV3StructDecl {
        name: st.name.node.clone(),
        is_linear: st.is_linear,
        fields,
    })
}

fn lower_enum_decl(
    en: &EnumDecl,
    params: &HashMap<String, u64>,
) -> Result<LoweredV3EnumDecl, SpecError> {
    let mut variants = Vec::with_capacity(en.variants.len());
    for v in &en.variants {
        let mut payload_tys = Vec::with_capacity(v.payload_types.len());
        for pt in &v.payload_types {
            payload_tys.push(lower_type(pt, params, 0)?);
        }
        variants.push((v.name.node.clone(), payload_tys));
    }
    Ok(LoweredV3EnumDecl {
        name: en.name.node.clone(),
        variants,
    })
}

fn lower_def_decl(
    d: &DefDecl,
    params: &HashMap<String, u64>,
) -> Result<LoweredV3DefDecl, SpecError> {
    let mut fn_params = Vec::with_capacity(d.params.len());
    for p in &d.params {
        fn_params.push(lower_var_decl(p, params)?);
    }
    let ret_ty = lower_type(&d.ret_ty, params, 0)?;
    let mut ectx = ExprLowerCtx::new(params, &[]);
    let body = lower_expr_with_type_hint(&d.body, &d.ret_ty.node, &mut ectx)?;
    Ok(LoweredV3DefDecl {
        name: d.name.node.clone(),
        params: fn_params,
        ret_ty,
        body,
    })
}

fn lower_inductive_as_def(
    ind: &InductiveDecl,
    params: &HashMap<String, u64>,
) -> Result<LoweredV3DefDecl, SpecError> {
    if ind.rules.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: ind.span,
            message: format!(
                "inductive predicate '{}' must declare at least one case rule",
                ind.name.node
            ),
        });
    }
    let mut fn_params = Vec::with_capacity(ind.params.len());
    for p in &ind.params {
        fn_params.push(lower_var_decl(p, params)?);
    }
    let mut ectx = ExprLowerCtx::new(params, &[]);
    let mut iter = ind.rules.iter();
    let first = iter.next().expect("non-empty rules checked above");
    let mut acc = lower_expr(&first.body, &mut ectx)?;
    for rule in iter {
        let rhs = lower_expr(&rule.body, &mut ectx)?;
        acc = LoweredV3Expr::BinOp {
            op: LoweredV3BinOp::Or,
            lhs: Box::new(acc),
            rhs: Box::new(rhs),
        };
    }
    Ok(LoweredV3DefDecl {
        name: ind.name.node.clone(),
        params: fn_params,
        ret_ty: LoweredV3Type::Bool,
        body: acc,
    })
}

fn lower_state_decl(
    st: &StateDecl,
    params: &HashMap<String, u64>,
) -> Result<LoweredV3StateDecl, SpecError> {
    let ty = lower_type(&st.ty, params, 0)?;
    let init = match &st.init {
        Some(expr) => {
            let mut ectx = ExprLowerCtx::new(params, &[]);
            Some(lower_expr_with_type_hint(expr, &st.ty.node, &mut ectx)?)
        }
        None => None,
    };
    Ok(LoweredV3StateDecl {
        name: st.name.node.clone(),
        durability: LoweredV3Durability::from(st.durability),
        ty,
        init,
    })
}

fn lower_extern_port(
    ep: &ExternPortDecl,
    params: &HashMap<String, u64>,
) -> Result<LoweredV3ExternPort, SpecError> {
    let mut ectx = ExprLowerCtx::new(params, &[]);
    let mut assumptions = Vec::with_capacity(ep.assumes.len());
    for a in &ep.assumes {
        assumptions.push(lower_expr(&a.expr, &mut ectx)?);
    }
    Ok(LoweredV3ExternPort {
        name: ep.name.node.clone(),
        effects: ep.effects.iter().map(|e| e.name.node.clone()).collect(),
        events: ep.events.iter().map(|e| e.name.node.clone()).collect(),
        // NEVER emit untrusted `a.label` prose; ALWAYS emit lossless formal `V3Expr` predicates!
        assumptions,
    })
}

fn lower_entropy_decls(
    decls: &[EntropyDecl],
    params: &HashMap<String, u64>,
) -> Result<Vec<(String, u64)>, SpecError> {
    let mut out = Vec::with_capacity(decls.len());
    for ent in decls {
        let len = match &ent.len {
            Some(d) => resolve_dim_strict(d, params)?,
            None => 0,
        };
        out.push((ent.name.node.clone(), len));
    }
    Ok(out)
}

fn lower_all_hypers(
    inline: &[HyperClause],
    target_name: &str,
    top: &FileTopContext<'_>,
    params: &HashMap<String, u64>,
) -> Result<Vec<LoweredV3HyperClause>, SpecError> {
    let mut out = Vec::new();
    for h in inline {
        out.push(lower_hyper_body(&h.body, params)?);
    }
    if let Some(hps) = top.hyperprops_by_target.get(target_name) {
        for hp in hps {
            out.push(lower_hyper_body(&hp.body, params)?);
        }
    }
    Ok(out)
}

fn lower_hyper_body(
    body: &HyperBody,
    params: &HashMap<String, u64>,
) -> Result<LoweredV3HyperClause, SpecError> {
    match body {
        HyperBody::ForallRuns { run1, run2, body } => {
            let runs = [run1.node.as_str(), run2.node.as_str()];
            let mut ectx = ExprLowerCtx::new(params, &runs);
            Ok(LoweredV3HyperClause {
                run1: run1.node.clone(),
                run2: run2.node.clone(),
                body: lower_expr(body, &mut ectx)?,
            })
        }
        HyperBody::ConstantTime => Ok(LoweredV3HyperClause {
            run1: "run1".to_string(),
            run2: "run2".to_string(),
            body: LoweredV3Expr::Call {
                fn_name: "constant_time".to_string(),
                args: vec![
                    LoweredV3Expr::Var("run1".to_string()),
                    LoweredV3Expr::Var("run2".to_string()),
                ],
            },
        }),
        HyperBody::DiffPrivate(rat) => {
            if rat.den == 0 || rat.num < 0 {
                return Err(SpecError::InvalidDomain {
                    span: rat.span,
                    message: "diff_private epsilon must be non-negative with denominator >= 1"
                        .to_string(),
                });
            }
            let (num, den) = rat.normalized_parts();
            Ok(LoweredV3HyperClause {
                run1: "run1".to_string(),
                run2: "run2".to_string(),
                body: LoweredV3Expr::Call {
                    fn_name: "diff_private".to_string(),
                    args: vec![
                        LoweredV3Expr::Var("run1".to_string()),
                        LoweredV3Expr::Var("run2".to_string()),
                        LoweredV3Expr::RatLit { num, den },
                    ],
                },
            })
        }
    }
}

fn lower_handler_def(
    handler: &OnHandler,
    cmd_id: u64,
    params: &HashMap<String, u64>,
    effect_tags: &mut HashMap<String, u64>,
) -> Result<LoweredV3HandlerDef, SpecError> {
    let mut h_params = Vec::with_capacity(handler.params.len());
    for p in &handler.params {
        h_params.push(lower_var_decl(p, params)?);
    }
    let ok_ty = lower_type(&handler.ok_type, params, 0)?;

    let mut stmts = Vec::with_capacity(handler.body.len());
    for stmt in &handler.body {
        if let Some(lowered) = lower_handler_stmt(stmt, params, effect_tags, 0)? {
            stmts.push(lowered);
        }
    }
    if stmts.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: handler.span,
            message: format!(
                "handler '{}' must contain at least one behavioral statement",
                handler.name.node
            ),
        });
    }

    Ok(LoweredV3HandlerDef {
        name: handler.name.node.clone(),
        cmd_id,
        params: h_params,
        ok_ty,
        stmts,
    })
}

fn resolve_effect_tag(effect_tags: &mut HashMap<String, u64>, name: &str) -> u64 {
    if let Some(&tag) = effect_tags.get(name) {
        tag
    } else {
        let next = effect_tags.len() as u64;
        effect_tags.insert(name.to_string(), next);
        next
    }
}

fn lower_handler_stmt(
    stmt: &HandlerStmt,
    params: &HashMap<String, u64>,
    effect_tags: &mut HashMap<String, u64>,
    depth: usize,
) -> Result<Option<LoweredV3Stmt>, SpecError> {
    if depth >= MAX_V3_LOWER_DEPTH {
        return Err(SpecError::Parse {
            span: Span::new(1, 1, 0, 0),
            message: format!("handler statement nesting depth exceeds limit ({MAX_V3_LOWER_DEPTH})"),
        });
    }
    let mut ectx = ExprLowerCtx::new(params, &[]);
    let lowered = match stmt {
        HandlerStmt::Require(e) => LoweredV3Stmt::Req(lower_expr(e, &mut ectx)?),
        HandlerStmt::Ensure(e) => LoweredV3Stmt::Ens(lower_expr(e, &mut ectx)?),
        HandlerStmt::Let { name, value, .. } => LoweredV3Stmt::LetBind {
            name: name.node.clone(),
            val: lower_expr(value, &mut ectx)?,
        },
        HandlerStmt::Pick {
            var,
            lo,
            hi,
            pred,
            tie,
            ..
        } => LoweredV3Stmt::Pick {
            var: var.node.clone(),
            lo: lower_expr(lo, &mut ectx)?,
            hi: lower_expr(hi, &mut ectx)?,
            pred: lower_expr(pred, &mut ectx)?,
            tie: tie.map_or(TiePolicy::Any, TiePolicy::from),
        },
        HandlerStmt::Declassify {
            expr,
            to_principal,
            when_cond,
            ..
        } => LoweredV3Stmt::Declassify {
            expr: lower_expr(expr, &mut ectx)?,
            when_opt: match when_cond {
                Some(w) => Some(lower_expr(w, &mut ectx)?),
                None => None,
            },
            to_opt: to_principal.as_ref().map(|p| p.node.clone()),
        },
        HandlerStmt::PersistBarrier { .. } => LoweredV3Stmt::PersistBarrier,
        HandlerStmt::Next { target, value, .. } => LoweredV3Stmt::NextAssign {
            lv: lower_lvalue(target, &mut ectx)?,
            val: lower_expr(value, &mut ectx)?,
        },
        HandlerStmt::Emit { port, args, .. } => {
            let tag = resolve_effect_tag(effect_tags, &port.node);
            let mut lowered_args = Vec::with_capacity(args.len());
            for a in args {
                lowered_args.push(lower_expr(a, &mut ectx)?);
            }
            LoweredV3Stmt::EmitEff {
                name: port.node.clone(),
                tag,
                args: lowered_args,
            }
        }
        HandlerStmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            let lowered_cond = lower_expr(cond, &mut ectx)?;
            let mut thens = Vec::with_capacity(then_body.len());
            for s in then_body {
                if let Some(ls) = lower_handler_stmt(s, params, effect_tags, depth + 1)? {
                    thens.push(ls);
                }
            }
            let mut elses = Vec::new();
            if let Some(eb) = else_body {
                for s in eb {
                    if let Some(ls) = lower_handler_stmt(s, params, effect_tags, depth + 1)? {
                        elses.push(ls);
                    }
                }
            }
            LoweredV3Stmt::IfElse {
                cond: lowered_cond,
                thens,
                elses,
            }
        }
        HandlerStmt::Reply { kind, .. } => match kind {
            ReplyKind::Ok(e) => LoweredV3Stmt::ReplyOk(lower_expr(e, &mut ectx)?),
            ReplyKind::Reject => LoweredV3Stmt::ReplyReject,
        },
        // Untrusted prose labels are strictly excluded from behavioral semantics.
        HandlerStmt::Label(_) => return Ok(None),
    };
    Ok(Some(lowered))
}

fn lower_chunk_stmt(
    stmt: &ChunkStmt,
    params: &HashMap<String, u64>,
    effect_tags: &mut HashMap<String, u64>,
) -> Result<Option<LoweredV3Stmt>, SpecError> {
    let mut ectx = ExprLowerCtx::new(params, &[]);
    let lowered = match stmt {
        ChunkStmt::Require(e) => LoweredV3Stmt::Req(lower_expr(e, &mut ectx)?),
        ChunkStmt::Ensure(e) => LoweredV3Stmt::Ens(lower_expr(e, &mut ectx)?),
        ChunkStmt::Let { name, value, .. } => LoweredV3Stmt::LetBind {
            name: name.node.clone(),
            val: lower_expr(value, &mut ectx)?,
        },
        ChunkStmt::Next { target, value, .. } => LoweredV3Stmt::NextAssign {
            lv: lower_lvalue(target, &mut ectx)?,
            val: lower_expr(value, &mut ectx)?,
        },
        ChunkStmt::Emit { port, args, .. } => {
            let tag = resolve_effect_tag(effect_tags, &port.node);
            let mut lowered_args = Vec::with_capacity(args.len());
            for a in args {
                lowered_args.push(lower_expr(a, &mut ectx)?);
            }
            LoweredV3Stmt::EmitEff {
                name: port.node.clone(),
                tag,
                args: lowered_args,
            }
        }
        ChunkStmt::Reply { value, .. } => LoweredV3Stmt::ReplyOk(lower_expr(value, &mut ectx)?),
        ChunkStmt::Label(_) => return Ok(None),
    };
    Ok(Some(lowered))
}

fn lower_lvalue(lv: &LValue, ctx: &mut ExprLowerCtx<'_>) -> Result<LoweredV3LValue, SpecError> {
    match lv {
        LValue::Var(v) => Ok(LoweredV3LValue::Var(v.node.clone())),
        LValue::Index { array, index, .. } => Ok(LoweredV3LValue::Index {
            base: Box::new(LoweredV3LValue::Var(array.node.clone())),
            idx: lower_expr(index, ctx)?,
        }),
        LValue::Chain { base, segments, .. } => {
            let mut acc = LoweredV3LValue::Var(base.node.clone());
            for seg in segments {
                acc = match seg {
                    LValueSegment::Field(f) => LoweredV3LValue::Field {
                        base: Box::new(acc),
                        field_name: f.node.clone(),
                    },
                    LValueSegment::Index(idx) => LoweredV3LValue::Index {
                        base: Box::new(acc),
                        idx: lower_expr(idx, ctx)?,
                    },
                };
            }
            Ok(acc)
        }
    }
}

fn resolve_dim_strict(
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

fn lower_type(
    ty: &Spanned<TypeExpr>,
    params: &HashMap<String, u64>,
    depth: usize,
) -> Result<LoweredV3Type, SpecError> {
    if depth >= MAX_V3_LOWER_DEPTH {
        return Err(SpecError::Parse {
            span: ty.span,
            message: format!("type nesting depth exceeds limit ({MAX_V3_LOWER_DEPTH})"),
        });
    }
    match &ty.node {
        TypeExpr::U64 => Ok(LoweredV3Type::U64),
        TypeExpr::I64 => Ok(LoweredV3Type::I64),
        TypeExpr::U8 => Ok(LoweredV3Type::U8),
        TypeExpr::Bool => Ok(LoweredV3Type::Bool),
        TypeExpr::Unit => Ok(LoweredV3Type::Unit),
        TypeExpr::Rat => Ok(LoweredV3Type::Rat),
        TypeExpr::Fixed { scale } => {
            if *scale == 0 {
                return Err(SpecError::InvalidDomain {
                    span: ty.span,
                    message: "Fixed<S> scale must be at least 1".to_string(),
                });
            }
            Ok(LoweredV3Type::Fixed { scale: *scale })
        }
        TypeExpr::Real { eps } => match eps {
            Some(r) => {
                if r.den == 0 || r.num < 0 {
                    return Err(SpecError::InvalidDomain {
                        span: r.span,
                        message: "Real +- eps error bound must be non-negative with denominator >= 1"
                            .to_string(),
                    });
                }
                let (num, den) = r.normalized_parts();
                Ok(LoweredV3Type::RealEps {
                    eps_num: num as u64,
                    eps_den: den,
                })
            }
            None => Ok(LoweredV3Type::RealEps {
                eps_num: 0,
                eps_den: 1,
            }),
        },
        TypeExpr::Bytes { min_len, max_len } => {
            let min = match min_len {
                Some(d) => resolve_dim_strict(d, params)?,
                None => 0,
            };
            let max = match max_len {
                Some(d) => resolve_dim_strict(d, params)?,
                None => MAX_ARRAY_LEN,
            };
            Ok(LoweredV3Type::Bytes {
                min_len: min,
                max_len: max,
            })
        }
        TypeExpr::ArrayU64 { min_len, max_len } => {
            let min = resolve_dim_strict(min_len, params)?;
            let max = resolve_dim_strict(max_len, params)?;
            Ok(LoweredV3Type::Array {
                elem: Box::new(LoweredV3Type::U64),
                min_len: min,
                max_len: max,
            })
        }
        TypeExpr::Array {
            elem,
            min_len,
            max_len,
        } => {
            let min = resolve_dim_strict(min_len, params)?;
            let max = resolve_dim_strict(max_len, params)?;
            Ok(LoweredV3Type::Array {
                elem: Box::new(lower_type(elem, params, depth + 1)?),
                min_len: min,
                max_len: max,
            })
        }
        TypeExpr::Bitset { width } => Ok(LoweredV3Type::Bitset {
            width: resolve_dim_strict(width, params)?,
        }),
        TypeExpr::Map { key, val, .. } => Ok(LoweredV3Type::Map {
            key_ty: Box::new(lower_type(key, params, depth + 1)?),
            val_ty: Box::new(lower_type(val, params, depth + 1)?),
        }),
        TypeExpr::Set { elem, .. } => Ok(LoweredV3Type::Set {
            elem: Box::new(lower_type(elem, params, depth + 1)?),
        }),
        TypeExpr::Option { inner } => Ok(LoweredV3Type::Option {
            inner: Box::new(lower_type(inner, params, depth + 1)?),
        }),
        TypeExpr::Result { ok, err } => {
            let ok_ty = lower_type(ok, params, depth + 1)?;
            let err_ty = match err {
                Some(e) => lower_type(e, params, depth + 1)?,
                None => LoweredV3Type::Named("Reject".to_string()),
            };
            Ok(LoweredV3Type::Result {
                ok_ty: Box::new(ok_ty),
                err_ty: Box::new(err_ty),
            })
        }
        TypeExpr::Named(name) => Ok(LoweredV3Type::Named(name.clone())),
        TypeExpr::Cert => Ok(LoweredV3Type::Named("Cert".to_string())),
        TypeExpr::Entropy => Ok(LoweredV3Type::Entropy { len: 0 }),
        TypeExpr::Dist { inner } => Ok(LoweredV3Type::Dist {
            inner: Box::new(lower_type(inner, params, depth + 1)?),
        }),
        TypeExpr::Spec { level } => Ok(LoweredV3Type::SpecLevel {
            lvl: level.unwrap_or(0),
        }),
        TypeExpr::Bag { species, .. } => Ok(LoweredV3Type::Bag {
            inner: Box::new(LoweredV3Type::Named(species.node.clone())),
        }),
        TypeExpr::Chan { elem } => Ok(LoweredV3Type::Chan {
            inner: Box::new(lower_type(elem, params, depth + 1)?),
        }),
        TypeExpr::Graded {
            linear,
            inner,
            secrecy,
        } => {
            let sec = match secrecy {
                Some(Secrecy::Secret) => LoweredV3Secrecy::Sec,
                _ => LoweredV3Secrecy::Pub,
            };
            Ok(LoweredV3Type::Graded {
                is_linear: *linear,
                secrecy: sec,
                inner: Box::new(lower_type(inner, params, depth + 1)?),
            })
        }
    }
}

fn lower_expr_with_type_hint(
    expr: &Spanned<Expr>,
    ty: &TypeExpr,
    ctx: &mut ExprLowerCtx<'_>,
) -> Result<LoweredV3Expr, SpecError> {
    match ty.strip_grade() {
        TypeExpr::Rat | TypeExpr::Real { .. } => {
            if let Expr::Binary {
                op: BinOp::Div,
                lhs,
                rhs,
            } = &expr.node
                && let Expr::Int(den) = rhs.node
                && den >= 1
            {
                let signed_num = match &lhs.node {
                    Expr::Int(n) => i64::try_from(*n).ok(),
                    Expr::Neg(inner) => match inner.node {
                        Expr::Int(n) => {
                            if n <= i64::MAX as u64 {
                                Some(-(n as i64))
                            } else if n == (i64::MAX as u64) + 1 {
                                Some(i64::MIN)
                            } else {
                                None
                            }
                        }
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(num) = signed_num {
                    let rat = crate::ast::RatLit {
                        num,
                        den,
                        span: expr.span,
                    };
                    let (n, d) = rat.normalized_parts();
                    return Ok(LoweredV3Expr::RatLit { num: n, den: d });
                }
            }
        }
        TypeExpr::I64 => {
            if let Expr::Int(n) = expr.node
                && let Ok(v) = i64::try_from(n)
            {
                return Ok(LoweredV3Expr::I64Lit(v));
            }
        }
        _ => {}
    }
    lower_expr(expr, ctx)
}

fn lower_field_access(alias: &str, field: &str, ctx: &ExprLowerCtx<'_>) -> LoweredV3Expr {
    if ctx.is_hyper_run(alias) {
        LoweredV3Expr::HyperField {
            run_var: alias.to_string(),
            field_name: field.to_string(),
        }
    } else {
        LoweredV3Expr::Field {
            base: Box::new(LoweredV3Expr::Var(alias.to_string())),
            field_name: field.to_string(),
        }
    }
}

fn lower_expr(expr: &Spanned<Expr>, ctx: &mut ExprLowerCtx<'_>) -> Result<LoweredV3Expr, SpecError> {
    ctx.enter(expr.span)?;
    let res = lower_expr_inner(expr, ctx);
    ctx.exit();
    res
}

fn lower_expr_inner(
    expr: &Spanned<Expr>,
    ctx: &mut ExprLowerCtx<'_>,
) -> Result<LoweredV3Expr, SpecError> {
    match &expr.node {
        Expr::Int(v) => Ok(LoweredV3Expr::U64Lit(*v)),
        Expr::Bool(b) => Ok(LoweredV3Expr::BoolLit(*b)),
        Expr::Unit => Ok(LoweredV3Expr::UnitLit),
        Expr::Var(name) => Ok(LoweredV3Expr::Var(name.clone())),
        Expr::FieldAccess { alias, field } => {
            Ok(lower_field_access(&alias.node, &field.node, ctx))
        }
        Expr::Index { array, index } => Ok(LoweredV3Expr::Index {
            base: Box::new(LoweredV3Expr::Var(array.node.clone())),
            idx: Box::new(lower_expr(index, ctx)?),
        }),
        Expr::FieldIndex {
            alias,
            field,
            index,
        } => Ok(LoweredV3Expr::Index {
            base: Box::new(lower_field_access(&alias.node, &field.node, ctx)),
            idx: Box::new(lower_expr(index, ctx)?),
        }),
        Expr::Len(ident) => Ok(LoweredV3Expr::Len(Box::new(LoweredV3Expr::Var(
            ident.node.clone(),
        )))),
        Expr::LenExpr(inner) => Ok(LoweredV3Expr::Len(Box::new(lower_expr(inner, ctx)?))),
        Expr::OldVar(ident) => Ok(LoweredV3Expr::Old(Box::new(LoweredV3Expr::Var(
            ident.node.clone(),
        )))),
        Expr::OldField { alias, field } => Ok(LoweredV3Expr::Old(Box::new(lower_field_access(
            &alias.node,
            &field.node,
            ctx,
        )))),
        Expr::OldIndex { array, index } => Ok(LoweredV3Expr::Old(Box::new(LoweredV3Expr::Index {
            base: Box::new(LoweredV3Expr::Var(array.node.clone())),
            idx: Box::new(lower_expr(index, ctx)?),
        }))),
        Expr::OldFieldIndex {
            alias,
            field,
            index,
        } => Ok(LoweredV3Expr::Old(Box::new(LoweredV3Expr::Index {
            base: Box::new(lower_field_access(&alias.node, &field.node, ctx)),
            idx: Box::new(lower_expr(index, ctx)?),
        }))),
        Expr::OldExpr(inner) => Ok(LoweredV3Expr::Old(Box::new(lower_expr(inner, ctx)?))),
        Expr::Bit { target, index } => Ok(LoweredV3Expr::Call {
            fn_name: "bit".to_string(),
            args: vec![lower_expr(target, ctx)?, lower_expr(index, ctx)?],
        }),
        Expr::SetBit { target, index } => Ok(LoweredV3Expr::Call {
            fn_name: "set_bit".to_string(),
            args: vec![lower_expr(target, ctx)?, lower_expr(index, ctx)?],
        }),
        Expr::ClearBit { target, index } => Ok(LoweredV3Expr::Call {
            fn_name: "clear_bit".to_string(),
            args: vec![lower_expr(target, ctx)?, lower_expr(index, ctx)?],
        }),
        Expr::Popcount(inner) => Ok(LoweredV3Expr::Call {
            fn_name: "popcount".to_string(),
            args: vec![lower_expr(inner, ctx)?],
        }),
        Expr::Min { lhs, rhs } => Ok(LoweredV3Expr::Call {
            fn_name: "min".to_string(),
            args: vec![lower_expr(lhs, ctx)?, lower_expr(rhs, ctx)?],
        }),
        Expr::Max { lhs, rhs } => Ok(LoweredV3Expr::Call {
            fn_name: "max".to_string(),
            args: vec![lower_expr(lhs, ctx)?, lower_expr(rhs, ctx)?],
        }),
        Expr::Log2(inner) => Ok(LoweredV3Expr::Call {
            fn_name: "log2".to_string(),
            args: vec![lower_expr(inner, ctx)?],
        }),
        Expr::Sum(ident) => Ok(LoweredV3Expr::Call {
            fn_name: "sum".to_string(),
            args: vec![LoweredV3Expr::Var(ident.node.clone())],
        }),
        Expr::SumField { alias, field } => Ok(LoweredV3Expr::Call {
            fn_name: "sum".to_string(),
            args: vec![lower_field_access(&alias.node, &field.node, ctx)],
        }),
        Expr::SumExpr(inner) => Ok(LoweredV3Expr::Call {
            fn_name: "sum".to_string(),
            args: vec![lower_expr(inner, ctx)?],
        }),
        Expr::SumRange { var, lo, hi, body } => Ok(LoweredV3Expr::SumRange {
            var: var.node.clone(),
            lo: Box::new(lower_expr(lo, ctx)?),
            hi: Box::new(lower_expr(hi, ctx)?),
            body: Box::new(lower_expr(body, ctx)?),
        }),
        Expr::Count { var, lo, hi, body } => Ok(LoweredV3Expr::CountRange {
            var: var.node.clone(),
            lo: Box::new(lower_expr(lo, ctx)?),
            hi: Box::new(lower_expr(hi, ctx)?),
            body: Box::new(lower_expr(body, ctx)?),
        }),
        Expr::Not(inner) => Ok(LoweredV3Expr::UnOp {
            op: LoweredV3UnOp::Not,
            expr: Box::new(lower_expr(inner, ctx)?),
        }),
        Expr::Neg(inner) => {
            if let Expr::Int(v) = inner.node {
                if v <= i64::MAX as u64 {
                    return Ok(LoweredV3Expr::I64Lit(-(v as i64)));
                }
                if v == (i64::MAX as u64) + 1 {
                    return Ok(LoweredV3Expr::I64Lit(i64::MIN));
                }
            }
            Ok(LoweredV3Expr::UnOp {
                op: LoweredV3UnOp::Neg,
                expr: Box::new(lower_expr(inner, ctx)?),
            })
        }
        Expr::BitNot(inner) => Ok(LoweredV3Expr::UnOp {
            op: LoweredV3UnOp::BitNot,
            expr: Box::new(lower_expr(inner, ctx)?),
        }),
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => Ok(LoweredV3Expr::Ite {
            cond: Box::new(lower_expr(cond, ctx)?),
            then_expr: Box::new(lower_expr(then_branch, ctx)?),
            else_expr: Box::new(lower_expr(else_branch, ctx)?),
        }),
        Expr::Let { var, value, body } => Ok(LoweredV3Expr::LetIn {
            name: var.node.clone(),
            val: Box::new(lower_expr(value, ctx)?),
            body: Box::new(lower_expr(body, ctx)?),
        }),
        Expr::Forall { var, lo, hi, body } => Ok(LoweredV3Expr::ForallRange {
            var: var.node.clone(),
            lo: Box::new(lower_expr(lo, ctx)?),
            hi: Box::new(lower_expr(hi, ctx)?),
            body: Box::new(lower_expr(body, ctx)?),
        }),
        Expr::Exists { var, lo, hi, body } => Ok(LoweredV3Expr::ExistsRange {
            var: var.node.clone(),
            lo: Box::new(lower_expr(lo, ctx)?),
            hi: Box::new(lower_expr(hi, ctx)?),
            body: Box::new(lower_expr(body, ctx)?),
        }),
        Expr::Binary { op, lhs, rhs } => Ok(LoweredV3Expr::BinOp {
            op: LoweredV3BinOp::from(*op),
            lhs: Box::new(lower_expr(lhs, ctx)?),
            rhs: Box::new(lower_expr(rhs, ctx)?),
        }),
        Expr::ArrayLit(elems) => {
            let mut out = Vec::with_capacity(elems.len());
            for e in elems {
                out.push(lower_expr(e, ctx)?);
            }
            Ok(LoweredV3Expr::ArrayLit(out))
        }
        Expr::StructLit { name, fields } => {
            let mut out = Vec::with_capacity(fields.len());
            for (fname, fexpr) in fields {
                out.push((fname.node.clone(), lower_expr(fexpr, ctx)?));
            }
            Ok(LoweredV3Expr::StructLit {
                name: name.node.clone(),
                fields: out,
            })
        }
        Expr::EnumVariant {
            enum_name,
            variant,
            args,
        } => {
            let mut out = Vec::with_capacity(args.len());
            for a in args {
                out.push(lower_expr(a, ctx)?);
            }
            Ok(LoweredV3Expr::EnumLit {
                enum_name: enum_name.node.clone(),
                variant: variant.node.clone(),
                args: out,
            })
        }
        Expr::Call { name, args } => {
            let mut out = Vec::with_capacity(args.len());
            for a in args {
                out.push(lower_expr(a, ctx)?);
            }
            Ok(LoweredV3Expr::Call {
                fn_name: name.node.clone(),
                args: out,
            })
        }
        Expr::PostfixField { base, field } => {
            if let Expr::Var(ref name) = base.node
                && ctx.is_hyper_run(name)
            {
                return Ok(LoweredV3Expr::HyperField {
                    run_var: name.clone(),
                    field_name: field.node.clone(),
                });
            }
            Ok(LoweredV3Expr::Field {
                base: Box::new(lower_expr(base, ctx)?),
                field_name: field.node.clone(),
            })
        }
        Expr::PostfixIndex { base, index } => Ok(LoweredV3Expr::Index {
            base: Box::new(lower_expr(base, ctx)?),
            idx: Box::new(lower_expr(index, ctx)?),
        }),
        Expr::ForallTyped { binders, body } => {
            if binders.is_empty() {
                return Err(SpecError::Parse {
                    span: expr.span,
                    message: "typed forall quantifier must bind at least one variable".to_string(),
                });
            }
            let mut acc = lower_expr(body, ctx)?;
            for (bvar, bty) in binders.iter().rev() {
                let lty = lower_type(bty, ctx.params, ctx.depth)?;
                acc = LoweredV3Expr::ForallTyped {
                    var: bvar.node.clone(),
                    ty: lty,
                    body: Box::new(acc),
                };
            }
            Ok(acc)
        }
        Expr::ExistsTyped { binders, body } => {
            if binders.is_empty() {
                return Err(SpecError::Parse {
                    span: expr.span,
                    message: "typed exists quantifier must bind at least one variable".to_string(),
                });
            }
            let mut acc = lower_expr(body, ctx)?;
            for (bvar, bty) in binders.iter().rev() {
                let lty = lower_type(bty, ctx.params, ctx.depth)?;
                acc = LoweredV3Expr::ExistsTyped {
                    var: bvar.node.clone(),
                    ty: lty,
                    body: Box::new(acc),
                };
            }
            Ok(acc)
        }
        Expr::NewChan(elem_ty) => Ok(LoweredV3Expr::Call {
            fn_name: "new_chan".to_string(),
            args: vec![LoweredV3Expr::StrLit(canonical_type_string(&elem_ty.node))],
        }),
        Expr::Prob(inner) => Ok(LoweredV3Expr::Call {
            fn_name: "prob".to_string(),
            args: vec![lower_expr(inner, ctx)?],
        }),
        Expr::Expected(inner) => Ok(LoweredV3Expr::Call {
            fn_name: "expected".to_string(),
            args: vec![lower_expr(inner, ctx)?],
        }),
        Expr::DistOver { target, over } => {
            let mut args = Vec::with_capacity(1 + over.len());
            args.push(lower_expr(target, ctx)?);
            for o in over {
                args.push(lower_expr(o, ctx)?);
            }
            Ok(LoweredV3Expr::Call {
                fn_name: "dist_over".to_string(),
                args,
            })
        }
        Expr::DoIntervene { run, var, value } => {
            let target = match run {
                Some(r) => LoweredV3Expr::Var(r.node.clone()),
                None => LoweredV3Expr::UnitLit,
            };
            Ok(LoweredV3Expr::CausalDo {
                var: var.node.clone(),
                val: Box::new(lower_expr(value, ctx)?),
                target: Box::new(target),
            })
        }
        Expr::HappensBefore { first, second } => Ok(LoweredV3Expr::Call {
            fn_name: "happens_before".to_string(),
            args: vec![lower_expr(first, ctx)?, lower_expr(second, ctx)?],
        }),
        Expr::Always(inner) => Ok(LoweredV3Expr::Call {
            fn_name: "always".to_string(),
            args: vec![lower_expr(inner, ctx)?],
        }),
        Expr::Eventually(inner) => Ok(LoweredV3Expr::Call {
            fn_name: "eventually".to_string(),
            args: vec![lower_expr(inner, ctx)?],
        }),
        Expr::Until { lhs, rhs } => Ok(LoweredV3Expr::Call {
            fn_name: "until".to_string(),
            args: vec![lower_expr(lhs, ctx)?, lower_expr(rhs, ctx)?],
        }),
        Expr::Fair(inner) => Ok(LoweredV3Expr::Call {
            fn_name: "fair".to_string(),
            args: vec![lower_expr(inner, ctx)?],
        }),
        Expr::Knows { principal, pred } => Ok(LoweredV3Expr::Call {
            fn_name: "knows".to_string(),
            args: vec![
                LoweredV3Expr::StrLit(principal.node.clone()),
                lower_expr(pred, ctx)?,
            ],
        }),
        Expr::CommonKnowledge(inner) => Ok(LoweredV3Expr::Call {
            fn_name: "common_knowledge".to_string(),
            args: vec![lower_expr(inner, ctx)?],
        }),
        Expr::FrameOwns(inner) => Ok(LoweredV3Expr::Call {
            fn_name: "owns".to_string(),
            args: vec![lower_expr(inner, ctx)?],
        }),
        Expr::FrameRegion { base, len } => Ok(LoweredV3Expr::Call {
            fn_name: "mem_range".to_string(),
            args: vec![lower_expr(base, ctx)?, lower_expr(len, ctx)?],
        }),
        Expr::FrameEmp => Ok(LoweredV3Expr::Call {
            fn_name: "emp".to_string(),
            args: Vec::new(),
        }),
        Expr::FrameDisjoint { lhs, rhs } => Ok(LoweredV3Expr::Call {
            fn_name: "disjoint".to_string(),
            args: vec![lower_expr(lhs, ctx)?, lower_expr(rhs, ctx)?],
        }),
    }
}

fn format_import_vocab(name: &str, alias: Option<&Spanned<String>>) -> String {
    match alias {
        Some(a) => format!("{name} as {}", a.node),
        None => name.to_string(),
    }
}

fn format_use_vocab(uv: &UseVocabDecl) -> String {
    format_import_vocab(&uv.name.node, uv.alias.as_ref())
}

fn merge_vocabs(base: &[String], local: &[UseVocabDecl]) -> Vec<String> {
    let mut out = base.to_vec();
    let mut seen: HashSet<String> = base.iter().cloned().collect();
    for uv in local {
        let entry = format_use_vocab(uv);
        if seen.insert(entry.clone()) {
            out.push(entry);
        }
    }
    out
}

fn push_unique(list: &mut Vec<String>, item: &str) {
    if !list.iter().any(|x| x == item) {
        list.push(item.to_string());
    }
}
