use std::fmt;

use crate::token::{LexError, LexErrorKind, Span};

/// A value annotated with its source span.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Spanned<T> {
    pub node: T,
    pub span: Span,
}

impl<T> Spanned<T> {
    pub const fn new(node: T, span: Span) -> Self {
        Self { node, span }
    }
}

/// Top-level error type across lexing, parsing, typechecking, non-vacuity checking, and lowering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SpecError {
    Lex {
        span: Span,
        kind: LexErrorKind,
        message: String,
    },
    Parse {
        span: Span,
        message: String,
    },
    Type {
        span: Span,
        message: String,
    },
    DuplicateIdent {
        span: Span,
        name: String,
    },
    UnboundIdent {
        span: Span,
        name: String,
    },
    InvalidDomain {
        span: Span,
        message: String,
    },
    DeadGuard {
        span: Span,
        message: String,
    },
    VacuousSpec {
        span: Span,
        message: String,
    },
    MissingReply {
        span: Span,
        handler: String,
    },
    UnlowerableSpec {
        name: String,
        reason: String,
    },
    InvalidProgram {
        message: String,
    },
    InvalidCostBound {
        message: String,
    },
}

impl SpecError {
    pub fn span(&self) -> Option<Span> {
        match self {
            Self::Lex { span, .. }
            | Self::Parse { span, .. }
            | Self::Type { span, .. }
            | Self::DuplicateIdent { span, .. }
            | Self::UnboundIdent { span, .. }
            | Self::InvalidDomain { span, .. }
            | Self::DeadGuard { span, .. }
            | Self::VacuousSpec { span, .. }
            | Self::MissingReply { span, .. } => Some(*span),
            Self::UnlowerableSpec { .. }
            | Self::InvalidProgram { .. }
            | Self::InvalidCostBound { .. } => None,
        }
    }
}

impl From<LexError> for SpecError {
    fn from(err: LexError) -> Self {
        Self::Lex {
            span: err.span,
            kind: err.kind,
            message: err.message,
        }
    }
}

impl fmt::Display for SpecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Lex { span, message, .. } => write!(f, "lex error at {span}: {message}"),
            Self::Parse { span, message } => write!(f, "parse error at {span}: {message}"),
            Self::Type { span, message } => write!(f, "type error at {span}: {message}"),
            Self::DuplicateIdent { span, name } => {
                write!(f, "duplicate identifier '{name}' at {span}")
            }
            Self::UnboundIdent { span, name } => {
                write!(f, "unbound identifier '{name}' at {span}")
            }
            Self::InvalidDomain { span, message } => {
                write!(f, "invalid domain at {span}: {message}")
            }
            Self::DeadGuard { span, message } => {
                write!(f, "dead or contradictory guard at {span}: {message}")
            }
            Self::VacuousSpec { span, message } => {
                write!(f, "vacuous specification at {span}: {message}")
            }
            Self::MissingReply { span, handler } => {
                write!(f, "handler '{handler}' at {span} has no reply statement")
            }
            Self::UnlowerableSpec { name, reason } => {
                write!(
                    f,
                    "specification '{name}' is valid Wrela syntax but does not lower to a built-in Wrela.Semantics task: {reason}"
                )
            }
            Self::InvalidProgram { message } => write!(f, "invalid candidate program: {message}"),
            Self::InvalidCostBound { message } => write!(f, "invalid cost bound: {message}"),
        }
    }
}

impl std::error::Error for SpecError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpecFile {
    pub items: Vec<TopItem>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TopItem {
    Pure(PureSpec),
    Machine(MachineSpec),
    Deploy(DeployBlock),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PureSpec {
    pub name: Spanned<String>,
    pub inputs: Vec<VarDecl>,
    pub outputs: Vec<VarDecl>,
    pub ensures: Vec<Spanned<Expr>>,
    pub ties: Vec<Spanned<PureTiePolicy>>,
    pub budgets: Vec<BudgetClause>,
    pub labels: Vec<Spanned<String>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineSpec {
    pub name: Spanned<String>,
    pub params: Vec<ParamDecl>,
    pub states: Vec<StateDecl>,
    pub invariants: Vec<Spanned<Expr>>,
    pub handlers: Vec<OnHandler>,
    pub budgets: Vec<BudgetClause>,
    pub labels: Vec<Spanned<String>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeployBlock {
    pub name: Spanned<String>,
    pub budgets: Vec<BudgetClause>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VarDecl {
    pub name: Spanned<String>,
    pub ty: Spanned<TypeExpr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParamDecl {
    pub name: Spanned<String>,
    pub value: u64,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Durability {
    Durable,
    Ephemeral,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StateDecl {
    pub durability: Durability,
    pub name: Spanned<String>,
    pub ty: Spanned<TypeExpr>,
    pub init: Option<Spanned<Expr>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OnHandler {
    pub name: Spanned<String>,
    pub params: Vec<VarDecl>,
    pub ok_type: Spanned<TypeExpr>,
    pub body: Vec<HandlerStmt>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PureTiePolicy {
    Any,
    SmallestIndex,
    LargestIndex,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PickTiePolicy {
    Any,
    Smallest,
    Largest,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HandlerStmt {
    Require(Spanned<Expr>),
    Pick {
        var: Spanned<String>,
        lo: Spanned<Expr>,
        hi: Spanned<Expr>,
        pred: Spanned<Expr>,
        tie: Option<PickTiePolicy>,
        span: Span,
    },
    Next {
        target: LValue,
        value: Spanned<Expr>,
        span: Span,
    },
    Reply {
        kind: ReplyKind,
        span: Span,
    },
    Label(Spanned<String>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LValue {
    Var(Spanned<String>),
    Index {
        array: Spanned<String>,
        index: Spanned<Expr>,
        span: Span,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReplyKind {
    Ok(Spanned<Expr>),
    Reject,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BudgetClause {
    pub expr: LinearExpr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinearExpr {
    pub per_n: u64,
    pub array_ident: Option<Spanned<String>>,
    pub constant: u64,
    pub span: Span,
}

/// Dimension in a type expression: literal integer or machine parameter reference.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DimExpr {
    Lit(u64),
    Param(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeExpr {
    U64,
    Bool,
    Unit,
    ArrayU64 {
        min_len: Spanned<DimExpr>,
        max_len: Spanned<DimExpr>,
    },
    Bitset {
        width: Spanned<DimExpr>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BinOp {
    Iff,
    Implies,
    Or,
    And,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Add,
    Sub,
    Mul,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    Int(u64),
    Bool(bool),
    Unit,
    Var(String),
    Index {
        array: Spanned<String>,
        index: Box<Spanned<Expr>>,
    },
    Len(Spanned<String>),
    Bit {
        target: Box<Spanned<Expr>>,
        index: Box<Spanned<Expr>>,
    },
    SetBit {
        target: Box<Spanned<Expr>>,
        index: Box<Spanned<Expr>>,
    },
    ClearBit {
        target: Box<Spanned<Expr>>,
        index: Box<Spanned<Expr>>,
    },
    Popcount(Box<Spanned<Expr>>),
    Sum(Spanned<String>),
    Count {
        var: Spanned<String>,
        lo: Box<Spanned<Expr>>,
        hi: Box<Spanned<Expr>>,
        body: Box<Spanned<Expr>>,
    },
    Not(Box<Spanned<Expr>>),
    Forall {
        var: Spanned<String>,
        lo: Box<Spanned<Expr>>,
        hi: Box<Spanned<Expr>>,
        body: Box<Spanned<Expr>>,
    },
    Exists {
        var: Spanned<String>,
        lo: Box<Spanned<Expr>>,
        hi: Box<Spanned<Expr>>,
        body: Box<Spanned<Expr>>,
    },
    Binary {
        op: BinOp,
        lhs: Box<Spanned<Expr>>,
        rhs: Box<Spanned<Expr>>,
    },
}
