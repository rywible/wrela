use std::collections::{HashMap, HashSet};

use crate::ast::{
    BinOp, BudgetClause, ChannelMode, ChunkStmt, ComposeEnsureClause, ComposeSpec, CrnSpec,
    DefDecl, DeployBlock, DimExpr, Durability, EffectDecl, EntropyDecl, EnumDecl, Expr,
    ExternPortDecl, FaultModel, HandlerStmt, HyperBody, HyperClause, HyperpropertyBlock,
    InductiveDecl, LValue, LValueSegment, MachineSpec, NetworkModel, OnHandler, ParamDecl,
    ProtocolBlock, PureSpec, RelateSpec, ReplyKind, Secrecy, Spanned, SpecError, SpecFile,
    StateDecl, StreamSpec, StructDecl, TopItem, TypeExpr, UseVocabDecl, VarDecl, VocabBlock,
    VocabItem,
};
use crate::audit::canonical_type_string;
use crate::token::Span;
use crate::vocab::{ResolvedVocabs, resolve_vocabs_for_file};

use super::extended::{eval_param_u64, lower_ext_budget_expr, type_len_bounds};
use super::{
    BudgetExpr, DEFAULT_MAX_HOPS, ExtendedSpecKind, ExtendedSpecMeta, LoweredSpec, MAX_ARRAY_LEN,
    TiePolicy, gcd_u128, nat_log2,
};

/// Maximum recursion depth for lossless extended expression and statement lowering.
const MAX_EXT_LOWER_DEPTH: usize = 128;

/// Maximum type nesting depth matching `WrelaCore.Constitution.ExtendedSpec.EXT_TYPE_FUEL = 32`.
const MAX_EXT_TYPE_DEPTH: usize = 32;

/// Canonical non-zero entropy word count for unsized `entropy rng : Entropy`, matching
/// `WrelaCore.Constitution.ExtendedSpec.DEFAULT_EXT_ENTROPY_WORDS = 16`.
pub const DEFAULT_EXT_ENTROPY_WORDS: u64 = 16;

// ---------------------------------------------------------------------------
// Frozen `WrelaCore.Constitution.ExtendedSpec` Rust Mirror Types
// ---------------------------------------------------------------------------

/// Secrecy grade matching `WrelaCore.Constitution.ExtendedSpec.ExtSecrecy`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LoweredExtSecrecy {
    Pub,
    Sec,
}

/// State durability matching `WrelaCore.Constitution.ExtendedSpec.ExtDurability`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LoweredExtDurability {
    Durable,
    Ephemeral,
}

impl From<Durability> for LoweredExtDurability {
    fn from(value: Durability) -> Self {
        match value {
            Durability::Durable => Self::Durable,
            Durability::Ephemeral => Self::Ephemeral,
        }
    }
}

/// Full extended type AST matching `WrelaCore.Constitution.ExtendedSpec.ExtType`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum LoweredExtType {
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
        elem: Box<LoweredExtType>,
        min_len: u64,
        max_len: u64,
    },
    Bitset {
        width: u64,
    },
    Map {
        key_ty: Box<LoweredExtType>,
        val_ty: Box<LoweredExtType>,
    },
    Set {
        elem: Box<LoweredExtType>,
    },
    Option {
        inner: Box<LoweredExtType>,
    },
    Result {
        ok_ty: Box<LoweredExtType>,
        err_ty: Box<LoweredExtType>,
    },
    Named(String),
    Entropy {
        len: u64,
    },
    Dist {
        inner: Box<LoweredExtType>,
    },
    SpecLevel {
        lvl: u64,
    },
    Bag {
        inner: Box<LoweredExtType>,
    },
    Chan {
        inner: Box<LoweredExtType>,
    },
    Graded {
        is_linear: bool,
        secrecy: LoweredExtSecrecy,
        inner: Box<LoweredExtType>,
    },
}

/// Unary operator matching `WrelaCore.Constitution.ExtendedSpec.ExtUnOp`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LoweredExtUnOp {
    Not,
    Neg,
    BitNot,
}

/// Binary operator matching `WrelaCore.Constitution.ExtendedSpec.ExtBinOp`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LoweredExtBinOp {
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

impl From<BinOp> for LoweredExtBinOp {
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

/// Full lossless extended expression AST matching `WrelaCore.Constitution.ExtendedSpec.ExtExpr`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum LoweredExtExpr {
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
    Old(Box<LoweredExtExpr>),
    UnOp {
        op: LoweredExtUnOp,
        expr: Box<LoweredExtExpr>,
    },
    BinOp {
        op: LoweredExtBinOp,
        lhs: Box<LoweredExtExpr>,
        rhs: Box<LoweredExtExpr>,
    },
    Ite {
        cond: Box<LoweredExtExpr>,
        then_expr: Box<LoweredExtExpr>,
        else_expr: Box<LoweredExtExpr>,
    },
    LetIn {
        name: String,
        val: Box<LoweredExtExpr>,
        body: Box<LoweredExtExpr>,
    },
    Index {
        base: Box<LoweredExtExpr>,
        idx: Box<LoweredExtExpr>,
    },
    Field {
        base: Box<LoweredExtExpr>,
        field_name: String,
    },
    Len(Box<LoweredExtExpr>),
    StructLit {
        name: String,
        fields: Vec<(String, LoweredExtExpr)>,
    },
    ArrayLit(Vec<LoweredExtExpr>),
    EnumLit {
        enum_name: String,
        variant: String,
        args: Vec<LoweredExtExpr>,
    },
    Call {
        fn_name: String,
        args: Vec<LoweredExtExpr>,
    },
    ForallRange {
        var: String,
        lo: Box<LoweredExtExpr>,
        hi: Box<LoweredExtExpr>,
        body: Box<LoweredExtExpr>,
    },
    ExistsRange {
        var: String,
        lo: Box<LoweredExtExpr>,
        hi: Box<LoweredExtExpr>,
        body: Box<LoweredExtExpr>,
    },
    SumRange {
        var: String,
        lo: Box<LoweredExtExpr>,
        hi: Box<LoweredExtExpr>,
        body: Box<LoweredExtExpr>,
    },
    CountRange {
        var: String,
        lo: Box<LoweredExtExpr>,
        hi: Box<LoweredExtExpr>,
        body: Box<LoweredExtExpr>,
    },
    ForallTyped {
        var: String,
        ty: LoweredExtType,
        body: Box<LoweredExtExpr>,
    },
    ExistsTyped {
        var: String,
        ty: LoweredExtType,
        body: Box<LoweredExtExpr>,
    },
    CausalDo {
        var: String,
        val: Box<LoweredExtExpr>,
        target: Box<LoweredExtExpr>,
    },
    HyperField {
        run_var: String,
        field_name: String,
    },
}

/// Parameter declaration matching `WrelaCore.Constitution.ExtendedSpec.ExtParamDecl`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExtParamDecl {
    pub name: String,
    pub ty: LoweredExtType,
    pub val: LoweredExtExpr,
}

/// Named variable / parameter / field declaration matching `WrelaCore.Constitution.ExtendedSpec.ExtVarDecl`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExtVarDecl {
    pub name: String,
    pub ty: LoweredExtType,
}

/// Struct declaration matching `WrelaCore.Constitution.ExtendedSpec.ExtStructDecl`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExtStructDecl {
    pub name: String,
    pub is_linear: bool,
    pub fields: Vec<LoweredExtVarDecl>,
}

/// Enum declaration matching `WrelaCore.Constitution.ExtendedSpec.ExtEnumDecl`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExtEnumDecl {
    pub name: String,
    pub variants: Vec<(String, Vec<LoweredExtType>)>,
}

/// Helper definition matching `WrelaCore.Constitution.ExtendedSpec.ExtDefDecl`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExtDefDecl {
    pub name: String,
    pub params: Vec<LoweredExtVarDecl>,
    pub ret_ty: LoweredExtType,
    pub body: LoweredExtExpr,
}

/// State variable declaration matching `WrelaCore.Constitution.ExtendedSpec.ExtStateDecl`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExtStateDecl {
    pub name: String,
    pub durability: LoweredExtDurability,
    pub ty: LoweredExtType,
    pub init: Option<LoweredExtExpr>,
}

/// Effect declaration matching `WrelaCore.Constitution.ExtendedSpec.ExtEffectDecl`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExtEffectDecl {
    pub name: String,
    pub tag: u64,
    pub params: Vec<LoweredExtVarDecl>,
}

/// External port trust boundary matching `WrelaCore.Constitution.ExtendedSpec.ExtExternPort`.
/// Assumptions ALWAYS carry lossless formal `LoweredExtExpr` predicates — NEVER untrusted `label` prose.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExtExternPort {
    pub name: String,
    pub effects: Vec<String>,
    pub events: Vec<String>,
    pub assumptions: Vec<LoweredExtExpr>,
}

/// Two-run hyperproperty clause matching `WrelaCore.Constitution.ExtendedSpec.ExtHyperClause`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExtHyperClause {
    pub run1: String,
    pub run2: String,
    pub body: LoweredExtExpr,
}

/// Self-stabilizing recovery clause matching `WrelaCore.Constitution.ExtendedSpec.ExtRecoverClause`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExtRecoverClause {
    pub steps: u64,
    pub via_handler: Option<String>,
}

/// Assignment lvalue matching `WrelaCore.Constitution.ExtendedSpec.ExtLValue`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum LoweredExtLValue {
    Var(String),
    Index {
        base: Box<LoweredExtLValue>,
        idx: LoweredExtExpr,
    },
    Field {
        base: Box<LoweredExtLValue>,
        field_name: String,
    },
}

/// Handler / stream-chunk statement matching `WrelaCore.Constitution.ExtendedSpec.ExtStmt`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum LoweredExtStmt {
    Req(LoweredExtExpr),
    Ens(LoweredExtExpr),
    LetBind {
        name: String,
        val: LoweredExtExpr,
    },
    Pick {
        var: String,
        lo: LoweredExtExpr,
        hi: LoweredExtExpr,
        pred: LoweredExtExpr,
        tie: TiePolicy,
    },
    NextAssign {
        lv: LoweredExtLValue,
        val: LoweredExtExpr,
    },
    EmitEff {
        name: String,
        tag: u64,
        args: Vec<LoweredExtExpr>,
    },
    Declassify {
        expr: LoweredExtExpr,
        when_opt: Option<LoweredExtExpr>,
        to_opt: Option<String>,
    },
    PersistBarrier,
    IfElse {
        cond: LoweredExtExpr,
        thens: Vec<LoweredExtStmt>,
        elses: Vec<LoweredExtStmt>,
    },
    ReplyOk(LoweredExtExpr),
    ReplyReject,
}

/// Command handler or protocol step matching `WrelaCore.Constitution.ExtendedSpec.ExtHandlerDef`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExtHandlerDef {
    pub name: String,
    pub cmd_id: u64,
    pub params: Vec<LoweredExtVarDecl>,
    pub ok_ty: LoweredExtType,
    pub stmts: Vec<LoweredExtStmt>,
}

/// Bidirectional roundtrip obligation matching `WrelaCore.Constitution.ExtendedSpec.ExtRoundtrip`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExtRoundtrip {
    pub name: String,
    pub body: LoweredExtExpr,
}

/// Composition route edge matching `WrelaCore.Constitution.ExtendedSpec.ExtRouteEdge`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExtRouteEdge {
    pub src_alias: String,
    pub src_eff: String,
    pub dst_alias: String,
    pub dst_cmd: String,
    pub arg_map: Vec<u64>,
}

/// Composition exposed handler matching `WrelaCore.Constitution.ExtendedSpec.ExtExposedHandler`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExtExposedHandler {
    pub name: String,
    pub cmd_id: u64,
    pub params: Vec<LoweredExtVarDecl>,
    pub target_alias: String,
    pub target_cmd: String,
    pub arg_exprs: Vec<LoweredExtExpr>,
}

/// Anonymous CRN reaction rule matching `WrelaCore.Constitution.ExtendedSpec.ExtCrnRule`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExtCrnRule {
    pub reactants: Vec<String>,
    pub products: Vec<String>,
    pub rate_num: u64,
    pub rate_den: u64,
}

/// Pure behavioral extended spec matching `WrelaCore.Constitution.ExtendedSpec.ExtPureSpec`
/// (ZERO deploy-only fields).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExtPureSpec {
    pub name: String,
    pub params: Vec<LoweredExtParamDecl>,
    pub structs: Vec<LoweredExtStructDecl>,
    pub enums: Vec<LoweredExtEnumDecl>,
    pub defs: Vec<LoweredExtDefDecl>,
    pub vocabs: Vec<String>,
    pub inputs: Vec<LoweredExtVarDecl>,
    pub outputs: Vec<LoweredExtVarDecl>,
    pub entropies: Vec<(String, u64)>,
    pub requires: Vec<LoweredExtExpr>,
    pub ensures: Vec<LoweredExtExpr>,
    pub tie: TiePolicy,
    pub hypers: Vec<LoweredExtHyperClause>,
}

/// Stateful machine behavioral extended spec matching `WrelaCore.Constitution.ExtendedSpec.ExtMachineSpec`
/// (ZERO deploy-only fields).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExtMachineSpec {
    pub name: String,
    pub params: Vec<LoweredExtParamDecl>,
    pub structs: Vec<LoweredExtStructDecl>,
    pub enums: Vec<LoweredExtEnumDecl>,
    pub defs: Vec<LoweredExtDefDecl>,
    pub vocabs: Vec<String>,
    pub states: Vec<LoweredExtStateDecl>,
    pub effects: Vec<LoweredExtEffectDecl>,
    pub extern_ports: Vec<LoweredExtExternPort>,
    pub entropies: Vec<(String, u64)>,
    pub invariants: Vec<LoweredExtExpr>,
    pub recovers: Vec<LoweredExtRecoverClause>,
    pub hypers: Vec<LoweredExtHyperClause>,
    pub handlers: Vec<LoweredExtHandlerDef>,
}

/// Productive coinductive stream behavioral spec matching `WrelaCore.Constitution.ExtendedSpec.ExtStreamSpec`
/// (ZERO deploy-only fields; numeric `within B steps` lives strictly in `DeployBudgetSpec`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExtStreamSpec {
    pub name: String,
    pub params: Vec<LoweredExtParamDecl>,
    pub structs: Vec<LoweredExtStructDecl>,
    pub enums: Vec<LoweredExtEnumDecl>,
    pub defs: Vec<LoweredExtDefDecl>,
    pub vocabs: Vec<String>,
    pub states: Vec<LoweredExtStateDecl>,
    pub inputs: Vec<LoweredExtVarDecl>,
    pub outputs: Vec<LoweredExtVarDecl>,
    pub entropies: Vec<(String, u64)>,
    pub invariants: Vec<LoweredExtExpr>,
    pub chunk_stmts: Vec<LoweredExtStmt>,
    pub requires: Vec<LoweredExtExpr>,
    pub ensures: Vec<LoweredExtExpr>,
    pub hypers: Vec<LoweredExtHyperClause>,
    pub productive: bool,
}

/// Bidirectional relation behavioral spec matching `WrelaCore.Constitution.ExtendedSpec.ExtRelateSpec`
/// (ZERO deploy-only fields).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExtRelateSpec {
    pub name: String,
    pub params: Vec<LoweredExtParamDecl>,
    pub structs: Vec<LoweredExtStructDecl>,
    pub enums: Vec<LoweredExtEnumDecl>,
    pub defs: Vec<LoweredExtDefDecl>,
    pub vocabs: Vec<String>,
    pub lhs: LoweredExtVarDecl,
    pub rhs: LoweredExtVarDecl,
    pub requires: Vec<LoweredExtExpr>,
    pub ensures: Vec<LoweredExtExpr>,
    pub roundtrips: Vec<LoweredExtRoundtrip>,
}

/// Multiparty session protocol behavioral spec matching `WrelaCore.Constitution.ExtendedSpec.ExtProtocolSpec`
/// (ZERO deploy-only fields).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExtProtocolSpec {
    pub name: String,
    pub params: Vec<LoweredExtParamDecl>,
    pub structs: Vec<LoweredExtStructDecl>,
    pub enums: Vec<LoweredExtEnumDecl>,
    pub defs: Vec<LoweredExtDefDecl>,
    pub vocabs: Vec<String>,
    pub roles: Vec<String>,
    pub states: Vec<LoweredExtStateDecl>,
    pub effects: Vec<LoweredExtEffectDecl>,
    pub invariants: Vec<LoweredExtExpr>,
    pub steps: Vec<LoweredExtHandlerDef>,
}

/// Sync/async multi-machine composition behavioral spec matching
/// `WrelaCore.Constitution.ExtendedSpec.ExtComposeSpec` (ZERO deploy-only fields).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExtComposeSpec {
    pub name: String,
    pub is_async: bool,
    pub params: Vec<LoweredExtParamDecl>,
    pub structs: Vec<LoweredExtStructDecl>,
    pub enums: Vec<LoweredExtEnumDecl>,
    pub defs: Vec<LoweredExtDefDecl>,
    pub vocabs: Vec<String>,
    pub children: Vec<(String, LoweredExtMachineSpec)>,
    pub spawns: Vec<(String, String)>,
    pub routes: Vec<LoweredExtRouteEdge>,
    pub exposed_handlers: Vec<LoweredExtExposedHandler>,
    pub exposed_effects: Vec<(String, String, String)>,
    pub invariants: Vec<LoweredExtExpr>,
    pub ensures: Vec<LoweredExtExpr>,
    pub max_hops: u64,
}

/// Anonymous multiset / CRN behavioral spec matching `WrelaCore.Constitution.ExtendedSpec.ExtCrnSpec`
/// (ZERO deploy-only fields).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExtCrnSpec {
    pub name: String,
    pub params: Vec<LoweredExtParamDecl>,
    pub structs: Vec<LoweredExtStructDecl>,
    pub enums: Vec<LoweredExtEnumDecl>,
    pub defs: Vec<LoweredExtDefDecl>,
    pub vocabs: Vec<String>,
    pub populations: Vec<(String, u64)>,
    pub rules: Vec<LoweredExtCrnRule>,
    pub states: Vec<LoweredExtStateDecl>,
    pub invariants: Vec<LoweredExtExpr>,
    pub ensures: Vec<LoweredExtExpr>,
    pub handlers: Vec<LoweredExtHandlerDef>,
}

/// Unified lossless behavioral extended specification matching `WrelaCore.Constitution.ExtendedSpec.ExtSpec`.
/// Strictly separated from `DeployId` — contains ZERO deploy-only budgets, targets, telemetry,
/// topology, optimize, or critic clauses.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum LoweredExtendedSpec {
    Pure(LoweredExtPureSpec),
    Machine(LoweredExtMachineSpec),
    Stream(LoweredExtStreamSpec),
    Relate(LoweredExtRelateSpec),
    Protocol(LoweredExtProtocolSpec),
    Compose(LoweredExtComposeSpec),
    Crn(LoweredExtCrnSpec),
}

impl LoweredExtendedSpec {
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
                    && c.children.iter().all(|(_, ch)| {
                        !ch.handlers.is_empty() && ch.handlers.iter().all(|h| !h.stmts.is_empty())
                    })
            }
            Self::Crn(crn) => {
                !crn.populations.is_empty() && (!crn.rules.is_empty() || !crn.handlers.is_empty())
            }
        }
    }
}

/// Strictly deploy-only resource budget specification matching
/// `WrelaCore.Constitution.ExtendedSpec.DeployBudgetExtSpec` (`DeployId` layer).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct DeployBudgetSpec {
    pub step_budget: BudgetExpr,
    pub max_effects: u64,
    pub stream_within_steps: Option<BudgetExpr>,
    pub encode_step_budget: Option<BudgetExpr>,
    pub decode_step_budget: Option<BudgetExpr>,
    pub expected_steps_num: Option<u64>,
    pub expected_steps_den: Option<u64>,
    pub expected_step_budget: Option<BudgetExpr>,
}

impl DeployBudgetSpec {
    pub const fn is_valid(&self) -> bool {
        self.step_budget.is_valid()
            && match (self.expected_steps_num, self.expected_steps_den) {
                (Some(n), Some(d)) => n > 0 && d >= 1,
                (None, None) => true,
                _ => false,
            }
            && match self.expected_step_budget {
                Some(b) => b.is_valid(),
                None => true,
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
    params: Vec<LoweredExtParamDecl>,
    structs: Vec<LoweredExtStructDecl>,
    enums: Vec<LoweredExtEnumDecl>,
    defs: Vec<LoweredExtDefDecl>,
    vocabs: Vec<String>,
    extern_ports: Vec<LoweredExtExternPort>,
    port_effects: Vec<&'a EffectDecl>,
    vocab_invariants: Vec<LoweredExtExpr>,
    var_types: HashMap<String, TypeExpr>,
    def_ret_types: HashMap<String, TypeExpr>,
    def_param_types: HashMap<String, Vec<TypeExpr>>,
    struct_field_types: HashMap<(String, String), TypeExpr>,
    hyperprops_by_target: HashMap<String, Vec<&'a HyperpropertyBlock>>,
    machines_by_name: HashMap<String, &'a MachineSpec>,
    deploys_by_name: HashMap<String, &'a DeployBlock>,
}

struct ExprLowerCtx<'a> {
    params: &'a HashMap<String, u64>,
    hyper_runs: &'a [&'a str],
    var_types: HashMap<String, TypeExpr>,
    def_ret_types: &'a HashMap<String, TypeExpr>,
    def_param_types: &'a HashMap<String, Vec<TypeExpr>>,
    struct_field_types: &'a HashMap<(String, String), TypeExpr>,
    alias_field_types: HashMap<(String, String), TypeExpr>,
    depth: usize,
}

impl<'a> ExprLowerCtx<'a> {
    fn from_maps(
        params: &'a HashMap<String, u64>,
        hyper_runs: &'a [&'a str],
        var_types: HashMap<String, TypeExpr>,
        def_ret_types: &'a HashMap<String, TypeExpr>,
        def_param_types: &'a HashMap<String, Vec<TypeExpr>>,
        struct_field_types: &'a HashMap<(String, String), TypeExpr>,
    ) -> Self {
        Self {
            params,
            hyper_runs,
            var_types,
            def_ret_types,
            def_param_types,
            struct_field_types,
            alias_field_types: HashMap::new(),
            depth: 0,
        }
    }

    fn enter(&mut self, span: Span) -> Result<(), SpecError> {
        if self.depth >= MAX_EXT_LOWER_DEPTH {
            return Err(SpecError::Parse {
                span,
                message: format!("v3 lowering nesting depth exceeds limit ({MAX_EXT_LOWER_DEPTH})"),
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

/// Losslessly lowers any executable extended `SpecFile` into strictly separated behavioral
/// (`LoweredExtendedSpec`) and deploy-budget (`DeployBudgetSpec`) structures matching the frozen
/// `WrelaCore.Constitution.ExtendedSpec` Lean schema.
///
/// Resolves built-in external vocabularies automatically; callers that already resolved disk and
/// built-in vocabularies via `resolve_vocabs_for_file` should call `lower_ext_file_with_vocabs`.
///
/// Fails closed with `Err(SpecError::...)` on vocab-only files, empty `ensures`, empty `handlers`,
/// unbound type dimensions, or unsupported AST constructs — NEVER emits hollow stubs.
pub fn lower_ext_file(
    ast: &SpecFile,
    spec_meta: &ExtendedSpecMeta,
    lowered_base: &LoweredSpec,
    explicit_effect_budget: Option<u64>,
) -> Result<(LoweredExtendedSpec, DeployBudgetSpec), SpecError> {
    let resolved_vocabs = resolve_vocabs_for_file(ast, None)?;
    lower_ext_file_with_vocabs(
        ast,
        &resolved_vocabs,
        spec_meta,
        lowered_base,
        explicit_effect_budget,
    )
}

pub(super) fn lower_ext_file_with_vocabs(
    ast: &SpecFile,
    resolved_vocabs: &ResolvedVocabs,
    spec_meta: &ExtendedSpecMeta,
    lowered_base: &LoweredSpec,
    explicit_effect_budget: Option<u64>,
) -> Result<(LoweredExtendedSpec, DeployBudgetSpec), SpecError> {
    if spec_meta.spec_kind == ExtendedSpecKind::Vocab {
        return Err(SpecError::VacuousSpec {
            span: Span::new(1, 1, 0, 0),
            message: "vocab-only specification library has no primary executable v3+ spec to lower"
                .to_string(),
        });
    }

    let top = collect_file_top_context(ast, resolved_vocabs)?;

    // Deterministic primary-item selection strictly mirroring `checker::extended::check_ext_file` Pass 3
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

    let (lowered_spec, primary_name, local_params, array_lens, inline_budgets) =
        if let Some(&comp) = composes.first() {
            let lowered = lower_compose_spec(comp, &top)?;
            (
                LoweredExtendedSpec::Compose(lowered),
                comp.name.node.as_str(),
                top.param_vals.clone(),
                HashMap::new(),
                comp.budgets.as_slice(),
            )
        } else if let Some(&m) = machines.first() {
            let (lowered, lparams) = lower_machine_spec(m, &top)?;
            (
                LoweredExtendedSpec::Machine(lowered),
                m.name.node.as_str(),
                lparams,
                HashMap::new(),
                m.budgets.as_slice(),
            )
        } else if let Some(&s) = streams.first() {
            let (lowered, lparams, alens) = lower_stream_spec(s, &top, spec_meta)?;
            (
                LoweredExtendedSpec::Stream(lowered),
                s.name.node.as_str(),
                lparams,
                alens,
                &[][..],
            )
        } else if let Some(&pr) = protocols.first() {
            let (lowered, lparams) = lower_protocol_spec(pr, &top)?;
            (
                LoweredExtendedSpec::Protocol(lowered),
                pr.name.node.as_str(),
                lparams,
                HashMap::new(),
                &[][..],
            )
        } else if let Some(&crn) = crns.first() {
            let (lowered, lparams) = lower_crn_spec(crn, &top)?;
            (
                LoweredExtendedSpec::Crn(lowered),
                crn.name.node.as_str(),
                lparams,
                HashMap::new(),
                &[][..],
            )
        } else if let Some(&r) = relates.first() {
            let (lowered, lparams, alens) = lower_relate_spec(r, &top)?;
            (
                LoweredExtendedSpec::Relate(lowered),
                r.name.node.as_str(),
                lparams,
                alens,
                &[][..],
            )
        } else if let Some(&p) = pures.first() {
            let (lowered, lparams, alens) = lower_pure_spec(p, &top)?;
            (
                LoweredExtendedSpec::Pure(lowered),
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

    if !lowered_spec.has_non_empty_behavior() {
        return Err(SpecError::VacuousSpec {
            span: Span::new(1, 1, 0, 0),
            message: format!(
                "v3+ specification '{}' lowered without non-empty behavioral obligations",
                lowered_spec.name()
            ),
        });
    }

    let deploy = top.deploys_by_name.get(primary_name).copied();
    let deploy_budget = extract_deploy_budget(
        inline_budgets,
        deploy,
        spec_meta,
        lowered_base,
        explicit_effect_budget,
        &local_params,
        &array_lens,
    )?;

    Ok((lowered_spec, deploy_budget))
}

// ---------------------------------------------------------------------------
// Top-level File Context Collection
// ---------------------------------------------------------------------------

fn prescan_vocab_types(
    vb: &VocabBlock,
    var_types: &mut HashMap<String, TypeExpr>,
    def_ret_types: &mut HashMap<String, TypeExpr>,
    def_param_types: &mut HashMap<String, Vec<TypeExpr>>,
    struct_field_types: &mut HashMap<(String, String), TypeExpr>,
) {
    for vi in &vb.items {
        match vi {
            VocabItem::Param(p) => {
                var_types.insert(p.name.node.clone(), p.ty.node.clone());
            }
            VocabItem::Struct(st) => {
                for f in &st.fields {
                    struct_field_types.insert(
                        (st.name.node.clone(), f.name.node.clone()),
                        f.ty.node.clone(),
                    );
                }
            }
            VocabItem::Def(d) => {
                def_ret_types.insert(d.name.node.clone(), d.ret_ty.node.clone());
                def_param_types.insert(
                    d.name.node.clone(),
                    d.params.iter().map(|p| p.ty.node.clone()).collect(),
                );
            }
            VocabItem::Inductive(ind) => {
                def_ret_types.insert(ind.name.node.clone(), TypeExpr::Bool);
                def_param_types.insert(
                    ind.name.node.clone(),
                    ind.params.iter().map(|p| p.ty.node.clone()).collect(),
                );
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_vocab_block<'a>(
    vb: &'a VocabBlock,
    param_vals: &mut HashMap<String, u64>,
    params: &mut Vec<LoweredExtParamDecl>,
    structs: &mut Vec<LoweredExtStructDecl>,
    enums: &mut Vec<LoweredExtEnumDecl>,
    defs: &mut Vec<LoweredExtDefDecl>,
    vocabs: &mut Vec<String>,
    extern_ports: &mut Vec<LoweredExtExternPort>,
    port_effects: &mut Vec<&'a EffectDecl>,
    vocab_invariants: &mut Vec<LoweredExtExpr>,
    var_types: &HashMap<String, TypeExpr>,
    def_ret_types: &HashMap<String, TypeExpr>,
    def_param_types: &HashMap<String, Vec<TypeExpr>>,
    struct_field_types: &HashMap<(String, String), TypeExpr>,
) -> Result<(), SpecError> {
    push_unique(vocabs, &vb.name.node);
    let mut vocab_assumes: Vec<LoweredExtExpr> = Vec::new();
    for vi in &vb.items {
        match vi {
            VocabItem::UseVocab(uv) => {
                let entry = format_use_vocab(uv);
                push_unique(vocabs, &entry);
            }
            VocabItem::Param(p) => {
                let lowered = lower_param_decl(
                    p,
                    param_vals,
                    var_types,
                    def_ret_types,
                    def_param_types,
                    struct_field_types,
                )?;
                if let Some(v) = eval_param_u64(p, param_vals) {
                    param_vals.insert(p.name.node.clone(), v);
                }
                upsert_param(params, lowered);
            }
            VocabItem::Struct(st) => {
                upsert_struct(structs, lower_struct_decl(st, param_vals)?);
            }
            VocabItem::Enum(en) => {
                upsert_enum(enums, lower_enum_decl(en, param_vals)?);
            }
            VocabItem::Def(d) => {
                upsert_def(
                    defs,
                    lower_def_decl(
                        d,
                        param_vals,
                        var_types,
                        def_ret_types,
                        def_param_types,
                        struct_field_types,
                    )?,
                );
            }
            VocabItem::Inductive(ind) => {
                upsert_def(
                    defs,
                    lower_inductive_as_def(
                        ind,
                        param_vals,
                        var_types,
                        def_ret_types,
                        def_param_types,
                        struct_field_types,
                    )?,
                );
            }
            VocabItem::ExternPort(ep) => {
                for eff in &ep.effects {
                    push_unique_port_effect(port_effects, eff);
                }
                upsert_extern_port(
                    extern_ports,
                    lower_extern_port(
                        ep,
                        param_vals,
                        var_types,
                        def_ret_types,
                        def_param_types,
                        struct_field_types,
                    )?,
                );
            }
            VocabItem::Assume(a) => {
                let mut ectx = ExprLowerCtx::from_maps(
                    param_vals,
                    &[],
                    var_types.clone(),
                    def_ret_types,
                    def_param_types,
                    struct_field_types,
                );
                vocab_assumes.push(lower_expr(&a.expr, &mut ectx)?);
            }
            VocabItem::Invariant(inv) => {
                let mut ectx = ExprLowerCtx::from_maps(
                    param_vals,
                    &[],
                    var_types.clone(),
                    def_ret_types,
                    def_param_types,
                    struct_field_types,
                );
                vocab_invariants.push(lower_expr(inv, &mut ectx)?);
            }
            VocabItem::Label(_) => {}
        }
    }
    if !vocab_assumes.is_empty() {
        upsert_extern_port(
            extern_ports,
            LoweredExtExternPort {
                name: format!("{}_assumptions", vb.name.node),
                effects: Vec::new(),
                events: Vec::new(),
                assumptions: vocab_assumes,
            },
        );
    }
    Ok(())
}

fn collect_file_top_context<'a>(
    ast: &'a SpecFile,
    resolved_vocabs: &'a ResolvedVocabs,
) -> Result<FileTopContext<'a>, SpecError> {
    let mut param_vals: HashMap<String, u64> = HashMap::new();
    let mut params: Vec<LoweredExtParamDecl> = Vec::new();
    let mut structs: Vec<LoweredExtStructDecl> = Vec::new();
    let mut enums: Vec<LoweredExtEnumDecl> = Vec::new();
    let mut defs: Vec<LoweredExtDefDecl> = Vec::new();
    let mut vocabs: Vec<String> = Vec::new();
    let mut extern_ports: Vec<LoweredExtExternPort> = Vec::new();
    let mut port_effects: Vec<&'a EffectDecl> = Vec::new();
    let mut vocab_invariants: Vec<LoweredExtExpr> = Vec::new();
    let mut var_types: HashMap<String, TypeExpr> = HashMap::new();
    let mut def_ret_types: HashMap<String, TypeExpr> = HashMap::new();
    let mut def_param_types: HashMap<String, Vec<TypeExpr>> = HashMap::new();
    let mut struct_field_types: HashMap<(String, String), TypeExpr> = HashMap::new();
    let mut hyperprops_by_target: HashMap<String, Vec<&'a HyperpropertyBlock>> = HashMap::new();
    let mut machines_by_name: HashMap<String, &'a MachineSpec> = HashMap::new();
    let mut deploys_by_name: HashMap<String, &'a DeployBlock> = HashMap::new();

    // Pre-scan all external vocabularies and top-level declarations so expression type inference
    // (especially Rat/Real propagation for `1 / 4`, `1 / 2`) sees forward-referenced defs & structs.
    for ext_vb in &resolved_vocabs.external_vocabs {
        prescan_vocab_types(
            ext_vb,
            &mut var_types,
            &mut def_ret_types,
            &mut def_param_types,
            &mut struct_field_types,
        );
    }
    for item in &ast.items {
        match item {
            TopItem::Param(p) => {
                var_types.insert(p.name.node.clone(), p.ty.node.clone());
            }
            TopItem::Struct(st) => {
                for f in &st.fields {
                    struct_field_types.insert(
                        (st.name.node.clone(), f.name.node.clone()),
                        f.ty.node.clone(),
                    );
                }
            }
            TopItem::Def(d) => {
                def_ret_types.insert(d.name.node.clone(), d.ret_ty.node.clone());
                def_param_types.insert(
                    d.name.node.clone(),
                    d.params.iter().map(|p| p.ty.node.clone()).collect(),
                );
            }
            TopItem::Inductive(ind) => {
                def_ret_types.insert(ind.name.node.clone(), TypeExpr::Bool);
                def_param_types.insert(
                    ind.name.node.clone(),
                    ind.params.iter().map(|p| p.ty.node.clone()).collect(),
                );
            }
            TopItem::Vocab(vb) => {
                prescan_vocab_types(
                    vb,
                    &mut var_types,
                    &mut def_ret_types,
                    &mut def_param_types,
                    &mut struct_field_types,
                );
            }
            _ => {}
        }
    }

    // Load resolved external vocabularies first (topologically ordered) so imported enums,
    // structs, params, defs, extern ports, and port effects are present in `LoweredExtendedSpec`.
    for ext_vb in &resolved_vocabs.external_vocabs {
        collect_vocab_block(
            ext_vb,
            &mut param_vals,
            &mut params,
            &mut structs,
            &mut enums,
            &mut defs,
            &mut vocabs,
            &mut extern_ports,
            &mut port_effects,
            &mut vocab_invariants,
            &var_types,
            &def_ret_types,
            &def_param_types,
            &struct_field_types,
        )?;
    }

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
                upsert_param(
                    &mut params,
                    LoweredExtParamDecl {
                        name: "__stratified_level".to_string(),
                        ty: LoweredExtType::SpecLevel { lvl: s.level },
                        val: LoweredExtExpr::U64Lit(s.level),
                    },
                );
            }
            TopItem::Param(p) => {
                let lowered = lower_param_decl(
                    p,
                    &param_vals,
                    &var_types,
                    &def_ret_types,
                    &def_param_types,
                    &struct_field_types,
                )?;
                if let Some(v) = eval_param_u64(p, &param_vals) {
                    param_vals.insert(p.name.node.clone(), v);
                }
                upsert_param(&mut params, lowered);
            }
            TopItem::Principal(pr) => {
                // Emit a strictly valid `U64` principal cardinality param (never ill-typed
                // `Named("Principal")` which collapses `v3ParamsValid` to `False`!).
                let count_expr = match &pr.count {
                    Some(dim) => LoweredExtExpr::U64Lit(resolve_dim_strict(dim, &param_vals)?),
                    None => LoweredExtExpr::U64Lit(1),
                };
                upsert_param(
                    &mut params,
                    LoweredExtParamDecl {
                        name: format!("__principal_{}", pr.name.node),
                        ty: LoweredExtType::U64,
                        val: count_expr,
                    },
                );
            }
            TopItem::Struct(st) => {
                upsert_struct(&mut structs, lower_struct_decl(st, &param_vals)?);
            }
            TopItem::Enum(en) => {
                upsert_enum(&mut enums, lower_enum_decl(en, &param_vals)?);
            }
            TopItem::Def(d) => {
                upsert_def(
                    &mut defs,
                    lower_def_decl(
                        d,
                        &param_vals,
                        &var_types,
                        &def_ret_types,
                        &def_param_types,
                        &struct_field_types,
                    )?,
                );
            }
            TopItem::Inductive(ind) => {
                upsert_def(
                    &mut defs,
                    lower_inductive_as_def(
                        ind,
                        &param_vals,
                        &var_types,
                        &def_ret_types,
                        &def_param_types,
                        &struct_field_types,
                    )?,
                );
            }
            TopItem::ExternPort(ep) => {
                for eff in &ep.effects {
                    push_unique_port_effect(&mut port_effects, eff);
                }
                upsert_extern_port(
                    &mut extern_ports,
                    lower_extern_port(
                        ep,
                        &param_vals,
                        &var_types,
                        &def_ret_types,
                        &def_param_types,
                        &struct_field_types,
                    )?,
                );
            }
            TopItem::Vocab(vb) => {
                collect_vocab_block(
                    vb,
                    &mut param_vals,
                    &mut params,
                    &mut structs,
                    &mut enums,
                    &mut defs,
                    &mut vocabs,
                    &mut extern_ports,
                    &mut port_effects,
                    &mut vocab_invariants,
                    &var_types,
                    &def_ret_types,
                    &def_param_types,
                    &struct_field_types,
                )?;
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
        port_effects,
        vocab_invariants,
        var_types,
        def_ret_types,
        def_param_types,
        struct_field_types,
        hyperprops_by_target,
        machines_by_name,
        deploys_by_name,
    })
}

// ---------------------------------------------------------------------------
// Per-Construct Lossless Behavioral Lowerers
// ---------------------------------------------------------------------------

type PureLowerResult = (
    LoweredExtPureSpec,
    HashMap<String, u64>,
    HashMap<String, (u64, u64)>,
);

fn lower_pure_spec(
    spec: &PureSpec,
    top: &FileTopContext<'_>,
) -> Result<PureLowerResult, SpecError> {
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

    let (params, param_vals, local_var_types) =
        extend_lowered_params(&top.params, &top.param_vals, &spec.params, top)?;
    let vocabs = merge_vocabs(&top.vocabs, &spec.vocab_uses);

    let mut ectx = ExprLowerCtx::from_maps(
        &param_vals,
        &[],
        local_var_types,
        &top.def_ret_types,
        &top.def_param_types,
        &top.struct_field_types,
    );

    let mut inputs = Vec::with_capacity(spec.inputs.len());
    let mut array_lens = HashMap::new();
    for inp in &spec.inputs {
        if let Some(bounds) = type_len_bounds(&inp.ty.node, &param_vals) {
            array_lens.insert(inp.name.node.clone(), bounds);
        }
        ectx.var_types
            .insert(inp.name.node.clone(), inp.ty.node.clone());
        inputs.push(lower_var_decl(inp, &param_vals)?);
    }

    let mut outputs = Vec::with_capacity(spec.outputs.len());
    for out in &spec.outputs {
        ectx.var_types
            .insert(out.name.node.clone(), out.ty.node.clone());
        outputs.push(lower_var_decl(out, &param_vals)?);
    }

    let entropies = lower_entropy_decls(&spec.entropies, &param_vals)?;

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
    let hypers = lower_all_hypers(
        &spec.hypers,
        &spec.name.node,
        top,
        &param_vals,
        &ectx.var_types,
    )?;

    Ok((
        LoweredExtPureSpec {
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
) -> Result<(LoweredExtMachineSpec, HashMap<String, u64>), SpecError> {
    if spec.handlers.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: spec.span,
            message: format!(
                "machine '{}' must declare at least one 'on' handler",
                spec.name.node
            ),
        });
    }

    let mut defs = top.defs.clone();
    let mut extern_ports = top.extern_ports.clone();

    let (params, param_vals, mut machine_var_types) =
        extend_lowered_params(&top.params, &top.param_vals, &spec.params, top)?;
    let vocabs = merge_vocabs(&top.vocabs, &spec.vocab_uses);

    let mut states = Vec::with_capacity(spec.states.len());
    for st in &spec.states {
        machine_var_types.insert(st.name.node.clone(), st.ty.node.clone());
        states.push(lower_state_decl(
            st,
            &param_vals,
            &machine_var_types,
            &top.def_ret_types,
            &top.def_param_types,
            &top.struct_field_types,
        )?);
    }

    // Collect local `spec.effects` first (tags 0..spec.effects.len()) and gather all available
    // imported / extern-port effects so emitted imported effects receive real tags & param types.
    let mut effects = Vec::with_capacity(spec.effects.len());
    let mut effect_tags: HashMap<String, u64> = HashMap::new();
    let mut effect_param_types: HashMap<String, Vec<TypeExpr>> = HashMap::new();
    for (idx, eff) in spec.effects.iter().enumerate() {
        let tag = idx as u64;
        effect_tags.insert(eff.name.node.clone(), tag);
        effect_param_types.insert(
            eff.name.node.clone(),
            eff.params.iter().map(|p| p.ty.node.clone()).collect(),
        );
        let mut eff_params = Vec::with_capacity(eff.params.len());
        for p in &eff.params {
            eff_params.push(lower_var_decl(p, &param_vals)?);
        }
        effects.push(LoweredExtEffectDecl {
            name: eff.name.node.clone(),
            tag,
            params: eff_params,
        });
    }

    let mut available_port_effects: Vec<&EffectDecl> = top.port_effects.clone();
    for ep in &spec.extern_ports {
        for eff in &ep.effects {
            push_unique_port_effect(&mut available_port_effects, eff);
        }
        upsert_extern_port(
            &mut extern_ports,
            lower_extern_port(
                ep,
                &param_vals,
                &machine_var_types,
                &top.def_ret_types,
                &top.def_param_types,
                &top.struct_field_types,
            )?,
        );
    }
    for eff in &available_port_effects {
        effect_param_types
            .entry(eff.name.node.clone())
            .or_insert_with(|| eff.params.iter().map(|p| p.ty.node.clone()).collect());
    }

    let mut ectx = ExprLowerCtx::from_maps(
        &param_vals,
        &[],
        machine_var_types.clone(),
        &top.def_ret_types,
        &top.def_param_types,
        &top.struct_field_types,
    );

    if !spec.assumes.is_empty() {
        let mut assumptions = Vec::with_capacity(spec.assumes.len());
        for a in &spec.assumes {
            assumptions.push(lower_expr(&a.expr, &mut ectx)?);
        }
        // Aligns directly with `ExtendedSpec.extExternPortTriggered` (`effects = [] ∧ events = [] ∧
        // assumptions ≠ []` triggers on every accepting transition).
        upsert_extern_port(
            &mut extern_ports,
            LoweredExtExternPort {
                name: format!("{}_assumptions", spec.name.node),
                effects: Vec::new(),
                events: Vec::new(),
                assumptions,
            },
        );
    }

    // Preserve ODE clauses losslessly as typed helper definitions (in `Real` expression context).
    let real_hint = TypeExpr::Real { eps: None };
    for ode in &spec.odes {
        defs.push(LoweredExtDefDecl {
            name: format!("__ode_{}", ode.var.node),
            params: Vec::new(),
            ret_ty: LoweredExtType::RealEps {
                eps_num: 0,
                eps_den: 1,
            },
            body: lower_expr_expected(&ode.rhs, Some(&real_hint), &mut ectx)?,
        });
    }

    let entropies = lower_entropy_decls(&spec.entropies, &param_vals)?;

    let mut invariants = Vec::with_capacity(top.vocab_invariants.len() + spec.invariants.len());
    invariants.extend(top.vocab_invariants.iter().cloned());
    for inv in &spec.invariants {
        invariants.push(lower_expr(inv, &mut ectx)?);
    }

    let recovers: Vec<LoweredExtRecoverClause> = spec
        .recovers
        .iter()
        .map(|r| LoweredExtRecoverClause {
            steps: r.steps,
            via_handler: r.via_handler.as_ref().map(|h| h.node.clone()),
        })
        .collect();

    let hypers = lower_all_hypers(
        &spec.hypers,
        &spec.name.node,
        top,
        &param_vals,
        &machine_var_types,
    )?;

    let mut handlers = Vec::with_capacity(spec.handlers.len());
    for (idx, h) in spec.handlers.iter().enumerate() {
        handlers.push(lower_handler_def(
            h,
            idx as u64,
            &param_vals,
            &machine_var_types,
            top,
            &mut effect_tags,
            &effect_param_types,
        )?);
    }

    // Populate `effects` with emitted imported effects (preserving their exact handler emission
    // tags) and any remaining declared extern-port effects so `decodeV3EffectRecord?` succeeds.
    append_port_and_emitted_effects(
        &mut effects,
        &mut effect_tags,
        &available_port_effects,
        &param_vals,
    )?;

    Ok((
        LoweredExtMachineSpec {
            name: spec.name.node.clone(),
            params,
            structs: top.structs.clone(),
            enums: top.enums.clone(),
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
    LoweredExtStreamSpec,
    HashMap<String, u64>,
    HashMap<String, (u64, u64)>,
);

fn lower_stream_spec(
    spec: &StreamSpec,
    top: &FileTopContext<'_>,
    spec_meta: &ExtendedSpecMeta,
) -> Result<StreamLowerResult, SpecError> {
    if !spec_meta.productive_stream {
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

    let (params, param_vals, mut stream_var_types) =
        extend_lowered_params(&top.params, &top.param_vals, &spec.params, top)?;
    let vocabs = merge_vocabs(&top.vocabs, &spec.vocab_uses);

    let mut states = Vec::with_capacity(spec.states.len());
    for st in &spec.states {
        stream_var_types.insert(st.name.node.clone(), st.ty.node.clone());
        states.push(lower_state_decl(
            st,
            &param_vals,
            &stream_var_types,
            &top.def_ret_types,
            &top.def_param_types,
            &top.struct_field_types,
        )?);
    }

    let mut inputs = Vec::with_capacity(spec.inputs.len());
    let mut array_lens = HashMap::new();
    for inp in &spec.inputs {
        if let Some(bounds) = type_len_bounds(&inp.ty.node, &param_vals) {
            array_lens.insert(inp.name.node.clone(), bounds);
        }
        stream_var_types.insert(inp.name.node.clone(), inp.ty.node.clone());
        inputs.push(lower_var_decl(inp, &param_vals)?);
    }

    let mut outputs = Vec::with_capacity(spec.outputs.len());
    for out in &spec.outputs {
        stream_var_types.insert(out.name.node.clone(), out.ty.node.clone());
        outputs.push(lower_var_decl(out, &param_vals)?);
    }

    let entropies = lower_entropy_decls(&spec.entropies, &param_vals)?;

    let mut ectx = ExprLowerCtx::from_maps(
        &param_vals,
        &[],
        stream_var_types.clone(),
        &top.def_ret_types,
        &top.def_param_types,
        &top.struct_field_types,
    );
    let mut invariants = Vec::with_capacity(top.vocab_invariants.len() + spec.invariants.len());
    invariants.extend(top.vocab_invariants.iter().cloned());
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
    let effect_param_types: HashMap<String, Vec<TypeExpr>> = top
        .port_effects
        .iter()
        .map(|eff| {
            (
                eff.name.node.clone(),
                eff.params.iter().map(|p| p.ty.node.clone()).collect(),
            )
        })
        .collect();
    let reply_ty = spec.outputs.first().map(|o| &o.ty.node);
    let mut chunk_stmts = Vec::new();
    if let Some(ref chunk) = spec.chunk {
        let mut cctx = ExprLowerCtx::from_maps(
            &param_vals,
            &[],
            stream_var_types.clone(),
            &top.def_ret_types,
            &top.def_param_types,
            &top.struct_field_types,
        );
        for stmt in &chunk.body {
            if let Some(lowered) = lower_chunk_stmt(
                stmt,
                &mut cctx,
                &mut effect_tags,
                &effect_param_types,
                reply_ty,
            )? {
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

    let hypers = lower_all_hypers(
        &spec.hypers,
        &spec.name.node,
        top,
        &param_vals,
        &stream_var_types,
    )?;

    Ok((
        LoweredExtStreamSpec {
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
            productive: spec_meta.productive_stream,
        },
        param_vals,
        array_lens,
    ))
}

type RelateLowerResult = (
    LoweredExtRelateSpec,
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

    let (params, param_vals, mut relate_var_types) =
        extend_lowered_params(&top.params, &top.param_vals, &spec.params, top)?;
    let vocabs = merge_vocabs(&top.vocabs, &spec.vocab_uses);

    let mut array_lens = HashMap::new();
    if let Some(bounds) = type_len_bounds(&spec.lhs.ty.node, &param_vals) {
        array_lens.insert(spec.lhs.name.node.clone(), bounds);
    }
    if let Some(bounds) = type_len_bounds(&spec.rhs.ty.node, &param_vals) {
        array_lens.insert(spec.rhs.name.node.clone(), bounds);
    }

    relate_var_types.insert(spec.lhs.name.node.clone(), spec.lhs.ty.node.clone());
    relate_var_types.insert(spec.rhs.name.node.clone(), spec.rhs.ty.node.clone());
    let lhs = lower_var_decl(&spec.lhs, &param_vals)?;
    let rhs = lower_var_decl(&spec.rhs, &param_vals)?;

    let mut ectx = ExprLowerCtx::from_maps(
        &param_vals,
        &[],
        relate_var_types.clone(),
        &top.def_ret_types,
        &top.def_param_types,
        &top.struct_field_types,
    );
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
        roundtrips.push(LoweredExtRoundtrip {
            name: rt.name.node.clone(),
            body: lower_expr(&rt.expr, &mut ectx)?,
        });
    }

    // Preserve any inline or top-level hyperproperties on `relate` via helper defs so nothing is dropped.
    let mut defs = top.defs.clone();
    let hypers = lower_all_hypers(
        &spec.hypers,
        &spec.name.node,
        top,
        &param_vals,
        &relate_var_types,
    )?;
    for (idx, hc) in hypers.into_iter().enumerate() {
        defs.push(LoweredExtDefDecl {
            name: format!("__relate_hyper_{idx}_{}_{}", hc.run1, hc.run2),
            params: Vec::new(),
            ret_ty: LoweredExtType::Bool,
            body: hc.body,
        });
    }

    Ok((
        LoweredExtRelateSpec {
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
) -> Result<(LoweredExtProtocolSpec, HashMap<String, u64>), SpecError> {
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

    let (params, param_vals, mut proto_var_types) =
        extend_lowered_params(&top.params, &top.param_vals, &proto.params, top)?;
    let vocabs = merge_vocabs(&top.vocabs, &proto.vocab_uses);
    let roles: Vec<String> = proto.roles.iter().map(|r| r.node.clone()).collect();

    let mut states = Vec::with_capacity(proto.states.len());
    for st in &proto.states {
        proto_var_types.insert(st.name.node.clone(), st.ty.node.clone());
        states.push(lower_state_decl(
            st,
            &param_vals,
            &proto_var_types,
            &top.def_ret_types,
            &top.def_param_types,
            &top.struct_field_types,
        )?);
    }

    let mut effects = Vec::with_capacity(proto.effects.len());
    let mut effect_tags: HashMap<String, u64> = HashMap::new();
    let mut effect_param_types: HashMap<String, Vec<TypeExpr>> = HashMap::new();
    for (idx, eff) in proto.effects.iter().enumerate() {
        let tag = idx as u64;
        effect_tags.insert(eff.name.node.clone(), tag);
        effect_param_types.insert(
            eff.name.node.clone(),
            eff.params.iter().map(|p| p.ty.node.clone()).collect(),
        );
        let mut eff_params = Vec::with_capacity(eff.params.len());
        for p in &eff.params {
            eff_params.push(lower_var_decl(p, &param_vals)?);
        }
        effects.push(LoweredExtEffectDecl {
            name: eff.name.node.clone(),
            tag,
            params: eff_params,
        });
    }
    for eff in &top.port_effects {
        effect_param_types
            .entry(eff.name.node.clone())
            .or_insert_with(|| eff.params.iter().map(|p| p.ty.node.clone()).collect());
    }

    let mut ectx = ExprLowerCtx::from_maps(
        &param_vals,
        &[],
        proto_var_types.clone(),
        &top.def_ret_types,
        &top.def_param_types,
        &top.struct_field_types,
    );
    let mut invariants = Vec::with_capacity(top.vocab_invariants.len() + proto.invariants.len());
    invariants.extend(top.vocab_invariants.iter().cloned());
    for inv in &proto.invariants {
        invariants.push(lower_expr(inv, &mut ectx)?);
    }

    let mut defs = top.defs.clone();
    let hypers = lower_all_hypers(
        &proto.hypers,
        &proto.name.node,
        top,
        &param_vals,
        &proto_var_types,
    )?;
    for (idx, hc) in hypers.into_iter().enumerate() {
        defs.push(LoweredExtDefDecl {
            name: format!("__protocol_hyper_{idx}_{}_{}", hc.run1, hc.run2),
            params: Vec::new(),
            ret_ty: LoweredExtType::Bool,
            body: hc.body,
        });
    }

    let mut steps = Vec::with_capacity(proto.steps.len());
    for (idx, step) in proto.steps.iter().enumerate() {
        let mut step_var_types = proto_var_types.clone();
        let mut step_params = Vec::with_capacity(step.params.len());
        for p in &step.params {
            step_var_types.insert(p.name.node.clone(), p.ty.node.clone());
            step_params.push(lower_var_decl(p, &param_vals)?);
        }
        let ok_ty = lower_type(&step.ok_type, &param_vals, 0)?;

        let mut stmts = Vec::with_capacity(step.whens.len() + step.body.len());
        let mut wctx = ExprLowerCtx::from_maps(
            &param_vals,
            &[],
            step_var_types,
            &top.def_ret_types,
            &top.def_param_types,
            &top.struct_field_types,
        );
        for w in &step.whens {
            stmts.push(LoweredExtStmt::Req(lower_expr(w, &mut wctx)?));
        }
        for stmt in &step.body {
            if let Some(lowered) = lower_handler_stmt(
                stmt,
                &mut wctx,
                &mut effect_tags,
                &effect_param_types,
                &step.ok_type.node,
                0,
            )? {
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
        steps.push(LoweredExtHandlerDef {
            name: step.name.node.clone(),
            cmd_id: idx as u64,
            params: step_params,
            ok_ty,
            stmts,
        });
    }

    append_port_and_emitted_effects(
        &mut effects,
        &mut effect_tags,
        &top.port_effects,
        &param_vals,
    )?;

    Ok((
        LoweredExtProtocolSpec {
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

fn channel_mode_mask(is_async: bool, modes: &[ChannelMode]) -> u64 {
    let mut mask = if is_async { 16u64 } else { 0u64 };
    for m in modes {
        match m {
            ChannelMode::Lossy => mask |= 1,
            ChannelMode::Duplicating => mask |= 2,
            ChannelMode::Reordering => mask |= 4,
            ChannelMode::Reliable => mask |= 8,
        }
    }
    mask
}

fn lower_compose_spec(
    comp: &ComposeSpec,
    top: &FileTopContext<'_>,
) -> Result<LoweredExtComposeSpec, SpecError> {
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
    let mut compose_var_types = top.var_types.clone();
    let mut channel_ids: HashMap<String, (u64, TypeExpr)> = HashMap::new();

    // Preserve compose-local metadata ONLY via strictly `V3Val.hasTypeBool`-valid typed params
    // (`U64`, `Bool`, `Chan<T> = U64Lit`, `Bytes = StrLit`) so `v3ParamsValid` NEVER collapses!
    for pr in &comp.principals {
        let count_expr = match &pr.count {
            Some(dim) => LoweredExtExpr::U64Lit(resolve_dim_strict(dim, &top.param_vals)?),
            None => LoweredExtExpr::U64Lit(1),
        };
        upsert_param(
            &mut params,
            LoweredExtParamDecl {
                name: format!("__principal_{}", pr.name.node),
                ty: LoweredExtType::U64,
                val: count_expr,
            },
        );
    }
    if let Some(ref fm) = comp.fault_model {
        let code = match fm.node {
            FaultModel::CrashStop => 0u64,
            FaultModel::CrashRecovery => 1u64,
            FaultModel::Byzantine => 2u64,
        };
        upsert_param(
            &mut params,
            LoweredExtParamDecl {
                name: "__fault_model".to_string(),
                ty: LoweredExtType::U64,
                val: LoweredExtExpr::U64Lit(code),
            },
        );
    }
    if let Some(ref nm) = comp.network_model {
        let code = match nm.node {
            NetworkModel::Synchronous => 0u64,
            NetworkModel::PartialSynchrony => 1u64,
            NetworkModel::Asynchronous => 2u64,
        };
        upsert_param(
            &mut params,
            LoweredExtParamDecl {
                name: "__network_model".to_string(),
                ty: LoweredExtType::U64,
                val: LoweredExtExpr::U64Lit(code),
            },
        );
    }
    for (idx, am) in comp.at_most.iter().enumerate() {
        upsert_param(
            &mut params,
            LoweredExtParamDecl {
                name: format!("__at_most_{idx}"),
                ty: LoweredExtType::Bool,
                val: LoweredExtExpr::BinOp {
                    op: LoweredExtBinOp::Le,
                    lhs: Box::new(LoweredExtExpr::U64Lit(am.faulty)),
                    rhs: Box::new(LoweredExtExpr::U64Lit(am.total)),
                },
            },
        );
    }
    for ch in &comp.channels {
        let elem = lower_type(&ch.elem_ty, &top.param_vals, 0)?;
        let mode_mask = channel_mode_mask(ch.is_async, &ch.modes);
        channel_ids.insert(
            ch.name.node.clone(),
            (
                mode_mask,
                TypeExpr::Chan {
                    elem: Box::new(ch.elem_ty.clone()),
                },
            ),
        );
        compose_var_types.insert(
            ch.name.node.clone(),
            TypeExpr::Chan {
                elem: Box::new(ch.elem_ty.clone()),
            },
        );
        upsert_param(
            &mut params,
            LoweredExtParamDecl {
                name: format!("__channel_{}", ch.name.node),
                ty: LoweredExtType::Chan {
                    inner: Box::new(elem),
                },
                val: LoweredExtExpr::U64Lit(mode_mask),
            },
        );
    }
    for (idx, nc) in comp.new_channels.iter().enumerate() {
        let elem = lower_type(&nc.elem_ty, &top.param_vals, 0)?;
        let chan_id = idx as u64;
        channel_ids.insert(
            nc.name.node.clone(),
            (
                chan_id,
                TypeExpr::Chan {
                    elem: Box::new(nc.elem_ty.clone()),
                },
            ),
        );
        compose_var_types.insert(
            nc.name.node.clone(),
            TypeExpr::Chan {
                elem: Box::new(nc.elem_ty.clone()),
            },
        );
        upsert_param(
            &mut params,
            LoweredExtParamDecl {
                name: format!("__new_channel_{}", nc.name.node),
                ty: LoweredExtType::Chan {
                    inner: Box::new(elem),
                },
                val: LoweredExtExpr::U64Lit(chan_id),
            },
        );
    }
    for (idx, rf) in comp.refines.iter().enumerate() {
        upsert_param(
            &mut params,
            LoweredExtParamDecl {
                name: format!("__refines_{idx}"),
                ty: LoweredExtType::Bytes {
                    min_len: 0,
                    max_len: rf.node.len() as u64,
                },
                val: LoweredExtExpr::StrLit(rf.node.clone()),
            },
        );
    }
    for util in &comp.utilities {
        let mut u_var_types = compose_var_types.clone();
        let mut u_params = Vec::with_capacity(util.params.len());
        for p in &util.params {
            u_var_types.insert(p.name.node.clone(), p.ty.node.clone());
            u_params.push(lower_var_decl(p, &top.param_vals)?);
        }
        let mut ectx = ExprLowerCtx::from_maps(
            &top.param_vals,
            &[],
            u_var_types,
            &top.def_ret_types,
            &top.def_param_types,
            &top.struct_field_types,
        );
        defs.push(LoweredExtDefDecl {
            name: format!("__utility_{}", util.principal.node),
            params: u_params,
            ret_ty: LoweredExtType::U64,
            body: lower_expr(&util.expr, &mut ectx)?,
        });
    }

    let mut alias_field_types: HashMap<(String, String), TypeExpr> = HashMap::new();

    // Recursively lower EVERY `use` child machine WITH full top-level params/structs/enums/defs!
    let mut children = Vec::with_capacity(comp.uses.len() + comp.spawns.len());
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
        for st in &m.states {
            alias_field_types.insert(
                (u.alias.node.clone(), st.name.node.clone()),
                st.ty.node.clone(),
            );
        }
        let (child_ext, _) = lower_machine_spec(m, top)?;
        children.push((u.alias.node.clone(), child_ext));
    }

    // Recursively lower EVERY `spawn` child machine WITH full top-level decls AND record in `spawns`.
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
        for st in &m.states {
            alias_field_types.insert(
                (sp.alias.node.clone(), st.name.node.clone()),
                st.ty.node.clone(),
            );
        }
        let (mut child_ext, _) = lower_machine_spec(m, top)?;
        if !sp.args.is_empty() {
            let mut ectx = ExprLowerCtx::from_maps(
                &top.param_vals,
                &[],
                compose_var_types.clone(),
                &top.def_ret_types,
                &top.def_param_types,
                &top.struct_field_types,
            );
            for (arg_idx, arg) in sp.args.iter().enumerate() {
                let (arg_ty, arg_val) = if let Expr::Var(ref name) = arg.node
                    && let Some(&(cid, ref cty)) = channel_ids.get(name)
                {
                    let lowered_ty =
                        lower_type(&Spanned::new(cty.clone(), arg.span), &top.param_vals, 0)?;
                    (lowered_ty, LoweredExtExpr::U64Lit(cid))
                } else {
                    let inferred = infer_expr_type(&arg.node, &ectx, 0);
                    let lowered_ty = match &inferred {
                        Some(t) => {
                            lower_type(&Spanned::new(t.clone(), arg.span), &top.param_vals, 0)?
                        }
                        None => LoweredExtType::U64,
                    };
                    let val = lower_expr_expected(arg, inferred.as_ref(), &mut ectx)?;
                    (lowered_ty, val)
                };
                upsert_param(
                    &mut child_ext.params,
                    LoweredExtParamDecl {
                        name: format!("__spawn_arg_{arg_idx}"),
                        ty: arg_ty,
                        val: arg_val,
                    },
                );
            }
        }
        if !children.iter().any(|(a, _)| a == &sp.alias.node) {
            children.push((sp.alias.node.clone(), child_ext));
        }
        spawns.push((sp.alias.node.clone(), sp.machine.node.clone()));
    }

    // Preserve explicit `RouteDecl` argument-index projection (`arg_map`) matching
    // `WrelaCore.Constitution.ExtendedSpec.ExtRouteEdge.argMap`.
    let mut routes = Vec::with_capacity(comp.routes.len());
    for r in &comp.routes {
        let mut arg_map = Vec::with_capacity(r.dst_args.len());
        for dst_arg in &r.dst_args {
            let Some(pos) = r.src_params.iter().position(|sp| sp.node == dst_arg.node) else {
                return Err(SpecError::InvalidComposition {
                    span: dst_arg.span,
                    message: format!(
                        "route '{}.{} -> {}.{}' references argument '{}' not bound in source effect parameters",
                        r.src_alias.node,
                        r.src_effect.node,
                        r.dst_alias.node,
                        r.dst_handler.node,
                        dst_arg.node
                    ),
                });
            };
            arg_map.push(pos as u64);
        }
        routes.push(LoweredExtRouteEdge {
            src_alias: r.src_alias.node.clone(),
            src_eff: r.src_effect.node.clone(),
            dst_alias: r.dst_alias.node.clone(),
            dst_cmd: r.dst_handler.node.clone(),
            arg_map,
        });
    }

    let mut exposed_handlers = Vec::with_capacity(comp.exposed_handlers.len());
    for (idx, eh) in comp.exposed_handlers.iter().enumerate() {
        let mut h_params = Vec::with_capacity(eh.params.len());
        for p in &eh.params {
            h_params.push(lower_var_decl(p, &top.param_vals)?);
        }
        let arg_exprs: Vec<LoweredExtExpr> = eh
            .dst_args
            .iter()
            .map(|a| LoweredExtExpr::Var(a.node.clone()))
            .collect();
        exposed_handlers.push(LoweredExtExposedHandler {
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

    let mut ectx = ExprLowerCtx::from_maps(
        &top.param_vals,
        &[],
        compose_var_types.clone(),
        &top.def_ret_types,
        &top.def_param_types,
        &top.struct_field_types,
    );
    ectx.alias_field_types = alias_field_types;

    let mut invariants = Vec::with_capacity(top.vocab_invariants.len() + comp.invariants.len());
    invariants.extend(top.vocab_invariants.iter().cloned());
    for inv in &comp.invariants {
        invariants.push(lower_expr(inv, &mut ectx)?);
    }

    let mut ensures = Vec::with_capacity(comp.ensures.len());
    for ens in &comp.ensures {
        ensures.push(match ens {
            ComposeEnsureClause::IncentiveCompatible { principal, .. } => LoweredExtExpr::Call {
                fn_name: "incentive_compatible".to_string(),
                args: vec![LoweredExtExpr::Var(principal.node.clone())],
            },
            ComposeEnsureClause::NashEquilibrium { .. } => LoweredExtExpr::Call {
                fn_name: "nash_equilibrium".to_string(),
                args: Vec::new(),
            },
            ComposeEnsureClause::Accountable {
                principal, pred, ..
            } => LoweredExtExpr::Call {
                fn_name: "accountable".to_string(),
                args: vec![
                    LoweredExtExpr::Var(principal.node.clone()),
                    lower_expr(pred, &mut ectx)?,
                ],
            },
            ComposeEnsureClause::Expr(e) => lower_expr(e, &mut ectx)?,
        });
    }

    // Preserve compose hyperproperties losslessly as helper definitions.
    let hypers = lower_all_hypers(
        &comp.hypers,
        &comp.name.node,
        top,
        &top.param_vals,
        &compose_var_types,
    )?;
    for (idx, hc) in hypers.into_iter().enumerate() {
        defs.push(LoweredExtDefDecl {
            name: format!("__compose_hyper_{idx}_{}_{}", hc.run1, hc.run2),
            params: Vec::new(),
            ret_ty: LoweredExtType::Bool,
            body: hc.body,
        });
    }

    let max_hops = comp.max_hops.first().map_or(DEFAULT_MAX_HOPS, |m| m.node);

    Ok(LoweredExtComposeSpec {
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
) -> Result<(LoweredExtCrnSpec, HashMap<String, u64>), SpecError> {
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

    let (mut params, param_vals, mut crn_var_types) =
        extend_lowered_params(&top.params, &top.param_vals, &crn.params, top)?;
    let vocabs = merge_vocabs(&top.vocabs, &crn.vocab_uses);

    let mut enums = top.enums.clone();
    for en in &crn.enums {
        upsert_enum(&mut enums, lower_enum_decl(en, &param_vals)?);
    }

    // Place the primary declared `PopulationDecl.species` enum at index `0` so
    // `ExtendedSpec.extCrnSpeciesNames` / `extCrnAllStates` (`d.enums.head?`) ALWAYS selects
    // the exact population species enum rather than an unrelated top-level enum!
    if let Some(first_pop) = crn.populations.first()
        && let Some(pos) = enums.iter().position(|e| e.name == first_pop.species.node)
        && pos > 0
    {
        let species_enum = enums.remove(pos);
        enums.insert(0, species_enum);
    }

    let mut populations = Vec::with_capacity(crn.populations.len());
    for pop in &crn.populations {
        crn_var_types.insert(
            pop.name.node.clone(),
            TypeExpr::Bag {
                species: pop.species.clone(),
                cap: pop.cap.clone(),
            },
        );
        let cap_val = if let Some(ref cap) = pop.cap {
            let v = resolve_dim_strict(cap, &param_vals)?;
            upsert_param(
                &mut params,
                LoweredExtParamDecl {
                    name: format!("__pop_cap_{}", pop.name.node),
                    ty: LoweredExtType::U64,
                    val: LoweredExtExpr::U64Lit(v),
                },
            );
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
        rules.push(LoweredExtCrnRule {
            reactants: rule.reactants.iter().map(|r| r.node.clone()).collect(),
            products: rule.products.iter().map(|p| p.node.clone()).collect(),
            rate_num: num as u64,
            rate_den: den,
        });
    }

    let mut states = Vec::with_capacity(crn.states.len());
    for st in &crn.states {
        crn_var_types.insert(st.name.node.clone(), st.ty.node.clone());
        states.push(lower_state_decl(
            st,
            &param_vals,
            &crn_var_types,
            &top.def_ret_types,
            &top.def_param_types,
            &top.struct_field_types,
        )?);
    }

    let mut ectx = ExprLowerCtx::from_maps(
        &param_vals,
        &[],
        crn_var_types.clone(),
        &top.def_ret_types,
        &top.def_param_types,
        &top.struct_field_types,
    );
    let mut invariants = Vec::with_capacity(top.vocab_invariants.len() + crn.invariants.len());
    invariants.extend(top.vocab_invariants.iter().cloned());
    for inv in &crn.invariants {
        invariants.push(lower_expr(inv, &mut ectx)?);
    }

    let mut ensures = Vec::with_capacity(crn.ensures.len());
    for ens in &crn.ensures {
        ensures.push(lower_expr(ens, &mut ectx)?);
    }

    let mut effect_tags: HashMap<String, u64> = HashMap::new();
    let effect_param_types: HashMap<String, Vec<TypeExpr>> = HashMap::new();
    let mut handlers = Vec::with_capacity(crn.handlers.len());
    for (idx, h) in crn.handlers.iter().enumerate() {
        handlers.push(lower_handler_def(
            h,
            idx as u64,
            &param_vals,
            &crn_var_types,
            top,
            &mut effect_tags,
            &effect_param_types,
        )?);
    }

    Ok((
        LoweredExtCrnSpec {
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
// Deploy-Only Budget Extraction (`DeployBudgetSpec`)
// ---------------------------------------------------------------------------

fn extract_deploy_budget(
    inline_budgets: &[BudgetClause],
    deploy: Option<&DeployBlock>,
    spec_meta: &ExtendedSpecMeta,
    lowered_base: &LoweredSpec,
    explicit_effect_budget: Option<u64>,
    params: &HashMap<String, u64>,
    array_lens: &HashMap<String, (u64, u64)>,
) -> Result<DeployBudgetSpec, SpecError> {
    let step_budget = lowered_base.budget_expr().normalize();
    let max_effects = explicit_effect_budget.unwrap_or_else(|| lowered_base.max_effects());
    let stream_within_steps = spec_meta.stream_within_steps.map(BudgetExpr::normalize);

    let mut encode_step_budget: Option<BudgetExpr> = None;
    let mut decode_step_budget: Option<BudgetExpr> = None;
    let mut expected_budget: Option<BudgetExpr> = None;

    let all_clauses = inline_budgets
        .iter()
        .chain(deploy.into_iter().flat_map(|d| d.budgets.iter()));

    for clause in all_clauses {
        match clause {
            BudgetClause::DirSteps { dir, expr, .. } => {
                let lowered = lower_ext_budget_expr(expr, params, array_lens)?.normalize();
                match dir.node.as_str() {
                    "encode" | "forward" => encode_step_budget = Some(lowered),
                    "decode" | "inverse" => decode_step_budget = Some(lowered),
                    _ => {}
                }
            }
            BudgetClause::ExpectedSteps { expr, .. } => {
                expected_budget =
                    Some(lower_ext_budget_expr(expr, params, array_lens)?.normalize());
            }
            _ => {}
        }
    }

    let (expected_steps_num, expected_steps_den) = if let Some(eb) = expected_budget {
        let rep_n = lowered_base.representative_n();
        let lin_den = eb.lin_den.max(1) as u128;
        let non_lin = (eb.log_mul as u128)
            .saturating_mul(nat_log2(rep_n) as u128)
            .saturating_add(
                (eb.quad_mul as u128).saturating_mul((rep_n as u128).saturating_mul(rep_n as u128)),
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

    Ok(DeployBudgetSpec {
        step_budget,
        max_effects,
        stream_within_steps,
        encode_step_budget,
        decode_step_budget,
        expected_steps_num,
        expected_steps_den,
        expected_step_budget: expected_budget,
    })
}

// ---------------------------------------------------------------------------
// Declaration, Type, Expression, LValue, and Statement Lowerers
// ---------------------------------------------------------------------------

type ExtendedParamsResult = (
    Vec<LoweredExtParamDecl>,
    HashMap<String, u64>,
    HashMap<String, TypeExpr>,
);

fn extend_lowered_params(
    base_decls: &[LoweredExtParamDecl],
    base_vals: &HashMap<String, u64>,
    local_decls: &[ParamDecl],
    top: &FileTopContext<'_>,
) -> Result<ExtendedParamsResult, SpecError> {
    let mut decls = base_decls.to_vec();
    let mut vals = base_vals.clone();
    let mut var_types = top.var_types.clone();
    for p in local_decls {
        let lowered = lower_param_decl(
            p,
            &vals,
            &var_types,
            &top.def_ret_types,
            &top.def_param_types,
            &top.struct_field_types,
        )?;
        if let Some(v) = eval_param_u64(p, &vals) {
            vals.insert(p.name.node.clone(), v);
        }
        var_types.insert(p.name.node.clone(), p.ty.node.clone());
        upsert_param(&mut decls, lowered);
    }
    Ok((decls, vals, var_types))
}

fn lower_param_decl(
    p: &ParamDecl,
    params: &HashMap<String, u64>,
    var_types: &HashMap<String, TypeExpr>,
    def_ret_types: &HashMap<String, TypeExpr>,
    def_param_types: &HashMap<String, Vec<TypeExpr>>,
    struct_field_types: &HashMap<(String, String), TypeExpr>,
) -> Result<LoweredExtParamDecl, SpecError> {
    let ty = lower_type(&p.ty, params, 0)?;
    let mut ectx = ExprLowerCtx::from_maps(
        params,
        &[],
        var_types.clone(),
        def_ret_types,
        def_param_types,
        struct_field_types,
    );
    let val = lower_expr_expected(&p.expr, Some(&p.ty.node), &mut ectx)?;
    Ok(LoweredExtParamDecl {
        name: p.name.node.clone(),
        ty,
        val,
    })
}

fn lower_var_decl(
    v: &VarDecl,
    params: &HashMap<String, u64>,
) -> Result<LoweredExtVarDecl, SpecError> {
    Ok(LoweredExtVarDecl {
        name: v.name.node.clone(),
        ty: lower_type(&v.ty, params, 0)?,
    })
}

fn lower_struct_decl(
    st: &StructDecl,
    params: &HashMap<String, u64>,
) -> Result<LoweredExtStructDecl, SpecError> {
    let mut fields = Vec::with_capacity(st.fields.len());
    for f in &st.fields {
        fields.push(lower_var_decl(f, params)?);
    }
    Ok(LoweredExtStructDecl {
        name: st.name.node.clone(),
        is_linear: st.is_linear,
        fields,
    })
}

fn lower_enum_decl(
    en: &EnumDecl,
    params: &HashMap<String, u64>,
) -> Result<LoweredExtEnumDecl, SpecError> {
    let mut variants = Vec::with_capacity(en.variants.len());
    for v in &en.variants {
        let mut payload_tys = Vec::with_capacity(v.payload_types.len());
        for pt in &v.payload_types {
            payload_tys.push(lower_type(pt, params, 0)?);
        }
        variants.push((v.name.node.clone(), payload_tys));
    }
    Ok(LoweredExtEnumDecl {
        name: en.name.node.clone(),
        variants,
    })
}

fn lower_def_decl(
    d: &DefDecl,
    params: &HashMap<String, u64>,
    var_types: &HashMap<String, TypeExpr>,
    def_ret_types: &HashMap<String, TypeExpr>,
    def_param_types: &HashMap<String, Vec<TypeExpr>>,
    struct_field_types: &HashMap<(String, String), TypeExpr>,
) -> Result<LoweredExtDefDecl, SpecError> {
    let mut local_var_types = var_types.clone();
    let mut fn_params = Vec::with_capacity(d.params.len());
    for p in &d.params {
        local_var_types.insert(p.name.node.clone(), p.ty.node.clone());
        fn_params.push(lower_var_decl(p, params)?);
    }
    let ret_ty = lower_type(&d.ret_ty, params, 0)?;
    let mut ectx = ExprLowerCtx::from_maps(
        params,
        &[],
        local_var_types,
        def_ret_types,
        def_param_types,
        struct_field_types,
    );
    let body = lower_expr_expected(&d.body, Some(&d.ret_ty.node), &mut ectx)?;
    Ok(LoweredExtDefDecl {
        name: d.name.node.clone(),
        params: fn_params,
        ret_ty,
        body,
    })
}

/// Folds a slice of expressions into a balanced binary `Or` tree (depth `ceil(log2(N))`),
/// eliminating linear stack-overflow / Lean evaluation-fuel DoS and panic-prone `.expect()`.
fn fold_balanced_or(exprs: &mut [Option<LoweredExtExpr>]) -> Option<LoweredExtExpr> {
    match exprs.len() {
        0 => None,
        1 => exprs[0].take(),
        n => {
            let mid = n / 2;
            let (left, right) = exprs.split_at_mut(mid);
            let lhs = fold_balanced_or(left)?;
            let rhs = fold_balanced_or(right)?;
            Some(LoweredExtExpr::BinOp {
                op: LoweredExtBinOp::Or,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            })
        }
    }
}

fn lower_inductive_as_def(
    ind: &InductiveDecl,
    params: &HashMap<String, u64>,
    var_types: &HashMap<String, TypeExpr>,
    def_ret_types: &HashMap<String, TypeExpr>,
    def_param_types: &HashMap<String, Vec<TypeExpr>>,
    struct_field_types: &HashMap<(String, String), TypeExpr>,
) -> Result<LoweredExtDefDecl, SpecError> {
    if ind.rules.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: ind.span,
            message: format!(
                "inductive predicate '{}' must declare at least one case rule",
                ind.name.node
            ),
        });
    }
    if ind.rules.len() > MAX_EXT_LOWER_DEPTH {
        return Err(SpecError::Parse {
            span: ind.span,
            message: format!(
                "inductive predicate '{}' rule count ({}) exceeds limit ({MAX_EXT_LOWER_DEPTH})",
                ind.name.node,
                ind.rules.len()
            ),
        });
    }
    let mut local_var_types = var_types.clone();
    let mut fn_params = Vec::with_capacity(ind.params.len());
    for p in &ind.params {
        local_var_types.insert(p.name.node.clone(), p.ty.node.clone());
        fn_params.push(lower_var_decl(p, params)?);
    }
    let mut ectx = ExprLowerCtx::from_maps(
        params,
        &[],
        local_var_types,
        def_ret_types,
        def_param_types,
        struct_field_types,
    );
    let mut lowered_rules: Vec<Option<LoweredExtExpr>> = Vec::with_capacity(ind.rules.len());
    for rule in &ind.rules {
        lowered_rules.push(Some(lower_expr(&rule.body, &mut ectx)?));
    }
    let Some(body) = fold_balanced_or(&mut lowered_rules) else {
        return Err(SpecError::VacuousSpec {
            span: ind.span,
            message: format!(
                "inductive predicate '{}' must declare at least one case rule",
                ind.name.node
            ),
        });
    };
    Ok(LoweredExtDefDecl {
        name: ind.name.node.clone(),
        params: fn_params,
        ret_ty: LoweredExtType::Bool,
        body,
    })
}

fn lower_state_decl(
    st: &StateDecl,
    params: &HashMap<String, u64>,
    var_types: &HashMap<String, TypeExpr>,
    def_ret_types: &HashMap<String, TypeExpr>,
    def_param_types: &HashMap<String, Vec<TypeExpr>>,
    struct_field_types: &HashMap<(String, String), TypeExpr>,
) -> Result<LoweredExtStateDecl, SpecError> {
    let ty = lower_type(&st.ty, params, 0)?;
    let init = match &st.init {
        Some(expr) => {
            let mut ectx = ExprLowerCtx::from_maps(
                params,
                &[],
                var_types.clone(),
                def_ret_types,
                def_param_types,
                struct_field_types,
            );
            Some(lower_expr_expected(expr, Some(&st.ty.node), &mut ectx)?)
        }
        None => None,
    };
    Ok(LoweredExtStateDecl {
        name: st.name.node.clone(),
        durability: LoweredExtDurability::from(st.durability),
        ty,
        init,
    })
}

fn lower_extern_port(
    ep: &ExternPortDecl,
    params: &HashMap<String, u64>,
    var_types: &HashMap<String, TypeExpr>,
    def_ret_types: &HashMap<String, TypeExpr>,
    def_param_types: &HashMap<String, Vec<TypeExpr>>,
    struct_field_types: &HashMap<(String, String), TypeExpr>,
) -> Result<LoweredExtExternPort, SpecError> {
    let mut ectx = ExprLowerCtx::from_maps(
        params,
        &[],
        var_types.clone(),
        def_ret_types,
        def_param_types,
        struct_field_types,
    );
    let mut assumptions = Vec::with_capacity(ep.assumes.len());
    for a in &ep.assumes {
        assumptions.push(lower_expr(&a.expr, &mut ectx)?);
    }
    Ok(LoweredExtExternPort {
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
            Some(d) => {
                let resolved = resolve_dim_strict(d, params)?;
                if resolved == 0 {
                    DEFAULT_EXT_ENTROPY_WORDS
                } else {
                    resolved
                }
            }
            None => DEFAULT_EXT_ENTROPY_WORDS,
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
    var_types: &HashMap<String, TypeExpr>,
) -> Result<Vec<LoweredExtHyperClause>, SpecError> {
    let mut out = Vec::new();
    for h in inline {
        out.push(lower_hyper_body(&h.body, params, var_types, top)?);
    }
    if let Some(hps) = top.hyperprops_by_target.get(target_name) {
        for hp in hps {
            out.push(lower_hyper_body(&hp.body, params, var_types, top)?);
        }
    }
    Ok(out)
}

fn lower_hyper_body(
    body: &HyperBody,
    params: &HashMap<String, u64>,
    var_types: &HashMap<String, TypeExpr>,
    top: &FileTopContext<'_>,
) -> Result<LoweredExtHyperClause, SpecError> {
    match body {
        HyperBody::ForallRuns { run1, run2, body } => {
            let runs = [run1.node.as_str(), run2.node.as_str()];
            let mut ectx = ExprLowerCtx::from_maps(
                params,
                &runs,
                var_types.clone(),
                &top.def_ret_types,
                &top.def_param_types,
                &top.struct_field_types,
            );
            Ok(LoweredExtHyperClause {
                run1: run1.node.clone(),
                run2: run2.node.clone(),
                body: lower_expr(body, &mut ectx)?,
            })
        }
        HyperBody::ConstantTime => {
            // Desugar directly into the canonical 2-run constant-time noninterference formula
            // matching `WrelaCore.Constitution.ExtendedSpec` (`extHyperRunBindings` & `constant_time`).
            let eq_field = |field: &str| LoweredExtExpr::BinOp {
                op: LoweredExtBinOp::Eq,
                lhs: Box::new(LoweredExtExpr::HyperField {
                    run_var: "run1".to_string(),
                    field_name: field.to_string(),
                }),
                rhs: Box::new(LoweredExtExpr::HyperField {
                    run_var: "run2".to_string(),
                    field_name: field.to_string(),
                }),
            };
            let and_expr = |lhs: LoweredExtExpr, rhs: LoweredExtExpr| LoweredExtExpr::BinOp {
                op: LoweredExtBinOp::And,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
            let premise = and_expr(eq_field("public_inputs"), eq_field("declassified"));
            let conclusion = and_expr(
                eq_field("public_outputs"),
                and_expr(
                    eq_field("branch_trace"),
                    and_expr(eq_field("mem_trace"), eq_field("cost")),
                ),
            );
            Ok(LoweredExtHyperClause {
                run1: "run1".to_string(),
                run2: "run2".to_string(),
                body: LoweredExtExpr::BinOp {
                    op: LoweredExtBinOp::Implies,
                    lhs: Box::new(premise),
                    rhs: Box::new(conclusion),
                },
            })
        }
        HyperBody::DiffPrivate(rat) => {
            if rat.den == 0 || rat.num < 0 {
                return Err(SpecError::InvalidDomain {
                    span: rat.span,
                    message: "diff_private epsilon must be non-negative with denominator >= 1"
                        .to_string(),
                });
            }
            let (num, den) = rat.normalized_parts();
            Ok(LoweredExtHyperClause {
                run1: "run1".to_string(),
                run2: "run2".to_string(),
                body: LoweredExtExpr::Call {
                    fn_name: "diff_private".to_string(),
                    args: vec![
                        LoweredExtExpr::Var("run1".to_string()),
                        LoweredExtExpr::Var("run2".to_string()),
                        LoweredExtExpr::RatLit { num, den },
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
    base_var_types: &HashMap<String, TypeExpr>,
    top: &FileTopContext<'_>,
    effect_tags: &mut HashMap<String, u64>,
    effect_param_types: &HashMap<String, Vec<TypeExpr>>,
) -> Result<LoweredExtHandlerDef, SpecError> {
    let mut h_var_types = base_var_types.clone();
    let mut h_params = Vec::with_capacity(handler.params.len());
    for p in &handler.params {
        h_var_types.insert(p.name.node.clone(), p.ty.node.clone());
        h_params.push(lower_var_decl(p, params)?);
    }
    let ok_ty = lower_type(&handler.ok_type, params, 0)?;

    let mut ectx = ExprLowerCtx::from_maps(
        params,
        &[],
        h_var_types,
        &top.def_ret_types,
        &top.def_param_types,
        &top.struct_field_types,
    );
    let mut stmts = Vec::with_capacity(handler.body.len());
    for stmt in &handler.body {
        if let Some(lowered) = lower_handler_stmt(
            stmt,
            &mut ectx,
            effect_tags,
            effect_param_types,
            &handler.ok_type.node,
            0,
        )? {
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

    Ok(LoweredExtHandlerDef {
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

fn append_port_and_emitted_effects(
    effects: &mut Vec<LoweredExtEffectDecl>,
    effect_tags: &mut HashMap<String, u64>,
    port_effects: &[&EffectDecl],
    params: &HashMap<String, u64>,
) -> Result<(), SpecError> {
    let mut existing: HashSet<String> = effects.iter().map(|e| e.name.clone()).collect();
    let port_by_name: HashMap<&str, &EffectDecl> = port_effects
        .iter()
        .map(|e| (e.name.node.as_str(), *e))
        .collect();

    // 1. Add every effect emitted by handlers that was not locally declared in `spec.effects`,
    //    strictly ordered by its assigned emission tag so tag numbering stays deterministic.
    let mut emitted_missing: Vec<(u64, String)> = effect_tags
        .iter()
        .filter(|(name, _)| !existing.contains(*name))
        .map(|(name, &tag)| (tag, name.clone()))
        .collect();
    emitted_missing.sort_by_key(|(tag, _)| *tag);

    for (tag, name) in emitted_missing {
        let mut eff_params = Vec::new();
        if let Some(decl) = port_by_name.get(name.as_str()) {
            for p in &decl.params {
                eff_params.push(lower_var_decl(p, params)?);
            }
        }
        existing.insert(name.clone());
        effects.push(LoweredExtEffectDecl {
            name,
            tag,
            params: eff_params,
        });
    }

    // 2. Append any remaining declared extern-port / imported-vocab effects not emitted directly.
    for decl in port_effects {
        if existing.insert(decl.name.node.clone()) {
            let tag = resolve_effect_tag(effect_tags, &decl.name.node);
            let mut eff_params = Vec::with_capacity(decl.params.len());
            for p in &decl.params {
                eff_params.push(lower_var_decl(p, params)?);
            }
            effects.push(LoweredExtEffectDecl {
                name: decl.name.node.clone(),
                tag,
                params: eff_params,
            });
        }
    }

    Ok(())
}

fn lower_handler_stmt(
    stmt: &HandlerStmt,
    ectx: &mut ExprLowerCtx<'_>,
    effect_tags: &mut HashMap<String, u64>,
    effect_param_types: &HashMap<String, Vec<TypeExpr>>,
    ok_ty: &TypeExpr,
    depth: usize,
) -> Result<Option<LoweredExtStmt>, SpecError> {
    if depth >= MAX_EXT_LOWER_DEPTH {
        return Err(SpecError::Parse {
            span: Span::new(1, 1, 0, 0),
            message: format!(
                "handler statement nesting depth exceeds limit ({MAX_EXT_LOWER_DEPTH})"
            ),
        });
    }
    let lowered = match stmt {
        HandlerStmt::Require(e) => LoweredExtStmt::Req(lower_expr(e, ectx)?),
        HandlerStmt::Ensure(e) => LoweredExtStmt::Ens(lower_expr(e, ectx)?),
        HandlerStmt::Let { name, value, .. } => {
            let inferred = infer_expr_type(&value.node, ectx, 0);
            let val = lower_expr_expected(value, inferred.as_ref(), ectx)?;
            if let Some(ty) = inferred {
                ectx.var_types.insert(name.node.clone(), ty);
            }
            LoweredExtStmt::LetBind {
                name: name.node.clone(),
                val,
            }
        }
        HandlerStmt::Pick {
            var,
            lo,
            hi,
            pred,
            tie,
            ..
        } => {
            let lowered_lo = lower_expr(lo, ectx)?;
            let lowered_hi = lower_expr(hi, ectx)?;
            let prev = ectx.var_types.insert(var.node.clone(), TypeExpr::U64);
            let lowered_pred = lower_expr(pred, ectx)?;
            restore_var_type(&mut ectx.var_types, &var.node, prev);
            ectx.var_types.insert(var.node.clone(), TypeExpr::U64);
            LoweredExtStmt::Pick {
                var: var.node.clone(),
                lo: lowered_lo,
                hi: lowered_hi,
                pred: lowered_pred,
                tie: tie.map_or(TiePolicy::Any, TiePolicy::from),
            }
        }
        HandlerStmt::Declassify {
            expr,
            to_principal,
            when_cond,
            ..
        } => LoweredExtStmt::Declassify {
            expr: lower_expr(expr, ectx)?,
            when_opt: match when_cond {
                Some(w) => Some(lower_expr(w, ectx)?),
                None => None,
            },
            to_opt: to_principal.as_ref().map(|p| p.node.clone()),
        },
        HandlerStmt::PersistBarrier { .. } => LoweredExtStmt::PersistBarrier,
        HandlerStmt::Next { target, value, .. } => {
            let target_ty = infer_lvalue_type(target, ectx);
            let lv = lower_lvalue(target, ectx)?;
            let val = lower_expr_expected(value, target_ty.as_ref(), ectx)?;
            LoweredExtStmt::NextAssign { lv, val }
        }
        HandlerStmt::Emit { port, args, .. } => {
            let tag = resolve_effect_tag(effect_tags, &port.node);
            let param_tys = effect_param_types.get(&port.node);
            let mut lowered_args = Vec::with_capacity(args.len());
            for (idx, a) in args.iter().enumerate() {
                let expected = param_tys.and_then(|tys| tys.get(idx));
                lowered_args.push(lower_expr_expected(a, expected, ectx)?);
            }
            LoweredExtStmt::EmitEff {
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
            let lowered_cond = lower_expr(cond, ectx)?;
            let saved_var_types = ectx.var_types.clone();
            let mut thens = Vec::with_capacity(then_body.len());
            for s in then_body {
                if let Some(ls) =
                    lower_handler_stmt(s, ectx, effect_tags, effect_param_types, ok_ty, depth + 1)?
                {
                    thens.push(ls);
                }
            }
            ectx.var_types = saved_var_types.clone();
            let mut elses = Vec::new();
            if let Some(eb) = else_body {
                for s in eb {
                    if let Some(ls) = lower_handler_stmt(
                        s,
                        ectx,
                        effect_tags,
                        effect_param_types,
                        ok_ty,
                        depth + 1,
                    )? {
                        elses.push(ls);
                    }
                }
            }
            ectx.var_types = saved_var_types;
            LoweredExtStmt::IfElse {
                cond: lowered_cond,
                thens,
                elses,
            }
        }
        HandlerStmt::Reply { kind, .. } => match kind {
            ReplyKind::Ok(e) => LoweredExtStmt::ReplyOk(lower_expr_expected(e, Some(ok_ty), ectx)?),
            ReplyKind::Reject => LoweredExtStmt::ReplyReject,
        },
        // Untrusted prose labels are strictly excluded from behavioral semantics.
        HandlerStmt::Label(_) => return Ok(None),
    };
    Ok(Some(lowered))
}

fn lower_chunk_stmt(
    stmt: &ChunkStmt,
    ectx: &mut ExprLowerCtx<'_>,
    effect_tags: &mut HashMap<String, u64>,
    effect_param_types: &HashMap<String, Vec<TypeExpr>>,
    reply_ty: Option<&TypeExpr>,
) -> Result<Option<LoweredExtStmt>, SpecError> {
    let lowered = match stmt {
        ChunkStmt::Require(e) => LoweredExtStmt::Req(lower_expr(e, ectx)?),
        ChunkStmt::Ensure(e) => LoweredExtStmt::Ens(lower_expr(e, ectx)?),
        ChunkStmt::Let { name, value, .. } => {
            let inferred = infer_expr_type(&value.node, ectx, 0);
            let val = lower_expr_expected(value, inferred.as_ref(), ectx)?;
            if let Some(ty) = inferred {
                ectx.var_types.insert(name.node.clone(), ty);
            }
            LoweredExtStmt::LetBind {
                name: name.node.clone(),
                val,
            }
        }
        ChunkStmt::Next { target, value, .. } => {
            let target_ty = infer_lvalue_type(target, ectx);
            let lv = lower_lvalue(target, ectx)?;
            let val = lower_expr_expected(value, target_ty.as_ref(), ectx)?;
            LoweredExtStmt::NextAssign { lv, val }
        }
        ChunkStmt::Emit { port, args, .. } => {
            let tag = resolve_effect_tag(effect_tags, &port.node);
            let param_tys = effect_param_types.get(&port.node);
            let mut lowered_args = Vec::with_capacity(args.len());
            for (idx, a) in args.iter().enumerate() {
                let expected = param_tys.and_then(|tys| tys.get(idx));
                lowered_args.push(lower_expr_expected(a, expected, ectx)?);
            }
            LoweredExtStmt::EmitEff {
                name: port.node.clone(),
                tag,
                args: lowered_args,
            }
        }
        ChunkStmt::Reply { value, .. } => {
            LoweredExtStmt::ReplyOk(lower_expr_expected(value, reply_ty, ectx)?)
        }
        ChunkStmt::Label(_) => return Ok(None),
    };
    Ok(Some(lowered))
}

fn lower_lvalue(lv: &LValue, ctx: &mut ExprLowerCtx<'_>) -> Result<LoweredExtLValue, SpecError> {
    match lv {
        LValue::Var(v) => Ok(LoweredExtLValue::Var(v.node.clone())),
        LValue::Index { array, index, .. } => Ok(LoweredExtLValue::Index {
            base: Box::new(LoweredExtLValue::Var(array.node.clone())),
            idx: lower_expr(index, ctx)?,
        }),
        LValue::Chain {
            base,
            segments,
            span,
        } => {
            if segments.len() > MAX_EXT_LOWER_DEPTH {
                return Err(SpecError::Parse {
                    span: *span,
                    message: format!(
                        "lvalue chain depth ({}) exceeds limit ({MAX_EXT_LOWER_DEPTH})",
                        segments.len()
                    ),
                });
            }
            let mut acc = LoweredExtLValue::Var(base.node.clone());
            for seg in segments {
                acc = match seg {
                    LValueSegment::Field(f) => LoweredExtLValue::Field {
                        base: Box::new(acc),
                        field_name: f.node.clone(),
                    },
                    LValueSegment::Index(idx) => LoweredExtLValue::Index {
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
) -> Result<LoweredExtType, SpecError> {
    if depth >= MAX_EXT_TYPE_DEPTH {
        return Err(SpecError::Parse {
            span: ty.span,
            message: format!("type nesting depth exceeds limit ({MAX_EXT_TYPE_DEPTH})"),
        });
    }
    match &ty.node {
        TypeExpr::U64 => Ok(LoweredExtType::U64),
        TypeExpr::I64 => Ok(LoweredExtType::I64),
        TypeExpr::U8 => Ok(LoweredExtType::U8),
        TypeExpr::Bool => Ok(LoweredExtType::Bool),
        TypeExpr::Unit => Ok(LoweredExtType::Unit),
        TypeExpr::Rat => Ok(LoweredExtType::Rat),
        TypeExpr::Fixed { scale } => {
            if *scale == 0 {
                return Err(SpecError::InvalidDomain {
                    span: ty.span,
                    message: "Fixed<S> scale must be at least 1".to_string(),
                });
            }
            Ok(LoweredExtType::Fixed { scale: *scale })
        }
        TypeExpr::Real { eps } => match eps {
            Some(r) => {
                if r.den == 0 || r.num < 0 {
                    return Err(SpecError::InvalidDomain {
                        span: r.span,
                        message:
                            "Real +- eps error bound must be non-negative with denominator >= 1"
                                .to_string(),
                    });
                }
                let (num, den) = r.normalized_parts();
                Ok(LoweredExtType::RealEps {
                    eps_num: num as u64,
                    eps_den: den,
                })
            }
            None => Ok(LoweredExtType::RealEps {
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
            Ok(LoweredExtType::Bytes {
                min_len: min,
                max_len: max,
            })
        }
        TypeExpr::ArrayU64 { min_len, max_len } => {
            let min = resolve_dim_strict(min_len, params)?;
            let max = resolve_dim_strict(max_len, params)?;
            Ok(LoweredExtType::Array {
                elem: Box::new(LoweredExtType::U64),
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
            Ok(LoweredExtType::Array {
                elem: Box::new(lower_type(elem, params, depth + 1)?),
                min_len: min,
                max_len: max,
            })
        }
        TypeExpr::Bitset { width } => Ok(LoweredExtType::Bitset {
            width: resolve_dim_strict(width, params)?,
        }),
        TypeExpr::Map { key, val, .. } => Ok(LoweredExtType::Map {
            key_ty: Box::new(lower_type(key, params, depth + 1)?),
            val_ty: Box::new(lower_type(val, params, depth + 1)?),
        }),
        TypeExpr::Set { elem, .. } => Ok(LoweredExtType::Set {
            elem: Box::new(lower_type(elem, params, depth + 1)?),
        }),
        TypeExpr::Option { inner } => Ok(LoweredExtType::Option {
            inner: Box::new(lower_type(inner, params, depth + 1)?),
        }),
        TypeExpr::Result { ok, err } => {
            let ok_ty = lower_type(ok, params, depth + 1)?;
            let err_ty = match err {
                Some(e) => lower_type(e, params, depth + 1)?,
                None => LoweredExtType::Named("Reject".to_string()),
            };
            Ok(LoweredExtType::Result {
                ok_ty: Box::new(ok_ty),
                err_ty: Box::new(err_ty),
            })
        }
        TypeExpr::Named(name) => Ok(LoweredExtType::Named(name.clone())),
        TypeExpr::Cert => Ok(LoweredExtType::Named("Cert".to_string())),
        TypeExpr::Entropy => Ok(LoweredExtType::Entropy {
            len: DEFAULT_EXT_ENTROPY_WORDS,
        }),
        TypeExpr::Dist { inner } => Ok(LoweredExtType::Dist {
            inner: Box::new(lower_type(inner, params, depth + 1)?),
        }),
        TypeExpr::Spec { level } => Ok(LoweredExtType::SpecLevel {
            lvl: level.unwrap_or(0),
        }),
        TypeExpr::Bag { species, .. } => Ok(LoweredExtType::Bag {
            inner: Box::new(LoweredExtType::Named(species.node.clone())),
        }),
        TypeExpr::Chan { elem } => Ok(LoweredExtType::Chan {
            inner: Box::new(lower_type(elem, params, depth + 1)?),
        }),
        TypeExpr::Graded {
            linear,
            inner,
            secrecy,
        } => {
            let sec = match secrecy {
                Some(Secrecy::Secret) => LoweredExtSecrecy::Sec,
                _ => LoweredExtSecrecy::Pub,
            };
            Ok(LoweredExtType::Graded {
                is_linear: *linear,
                secrecy: sec,
                inner: Box::new(lower_type(inner, params, depth + 1)?),
            })
        }
    }
}

fn is_rat_or_real_type(ty: &TypeExpr) -> bool {
    matches!(ty.strip_grade(), TypeExpr::Rat | TypeExpr::Real { .. })
}

fn container_elem_type(ty: &TypeExpr) -> Option<TypeExpr> {
    match ty.strip_grade() {
        TypeExpr::Array { elem, .. } => Some(elem.node.clone()),
        TypeExpr::ArrayU64 { .. } => Some(TypeExpr::U64),
        TypeExpr::Bytes { .. } => Some(TypeExpr::U8),
        TypeExpr::Map { val, .. } => Some(val.node.clone()),
        TypeExpr::Set { elem, .. } | TypeExpr::Dist { inner: elem } => Some(elem.node.clone()),
        _ => None,
    }
}

fn infer_lvalue_type(lv: &LValue, ctx: &ExprLowerCtx<'_>) -> Option<TypeExpr> {
    match lv {
        LValue::Var(v) => ctx.var_types.get(&v.node).cloned(),
        LValue::Index { array, .. } => ctx.var_types.get(&array.node).and_then(container_elem_type),
        LValue::Chain { base, segments, .. } => {
            let mut cur = ctx.var_types.get(&base.node).cloned()?;
            for seg in segments {
                cur = match seg {
                    LValueSegment::Field(f) => match cur.strip_grade() {
                        TypeExpr::Named(sname) => ctx
                            .struct_field_types
                            .get(&(sname.clone(), f.node.clone()))
                            .cloned()?,
                        _ => return None,
                    },
                    LValueSegment::Index(_) => container_elem_type(&cur)?,
                };
            }
            Some(cur)
        }
    }
}

fn infer_field_type(base_ty: &TypeExpr, field: &str, ctx: &ExprLowerCtx<'_>) -> Option<TypeExpr> {
    match base_ty.strip_grade() {
        TypeExpr::Named(sname) => ctx
            .struct_field_types
            .get(&(sname.clone(), field.to_string()))
            .cloned(),
        _ => None,
    }
}

fn infer_expr_type(expr: &Expr, ctx: &ExprLowerCtx<'_>, depth: usize) -> Option<TypeExpr> {
    if depth >= MAX_EXT_TYPE_DEPTH {
        return None;
    }
    match expr {
        Expr::Bool(_) => Some(TypeExpr::Bool),
        Expr::Unit => Some(TypeExpr::Unit),
        Expr::Var(name) => ctx.var_types.get(name).cloned(),
        Expr::OldVar(ident) => ctx.var_types.get(&ident.node).cloned(),
        Expr::OldExpr(inner) => infer_expr_type(&inner.node, ctx, depth + 1),
        Expr::FieldAccess { alias, field } | Expr::OldField { alias, field } => {
            if let Some(ty) = ctx
                .alias_field_types
                .get(&(alias.node.clone(), field.node.clone()))
            {
                return Some(ty.clone());
            }
            if ctx.is_hyper_run(&alias.node) {
                return ctx.var_types.get(&field.node).cloned();
            }
            ctx.var_types
                .get(&alias.node)
                .and_then(|bt| infer_field_type(bt, &field.node, ctx))
        }
        Expr::FieldIndex { alias, field, .. } | Expr::OldFieldIndex { alias, field, .. } => {
            let ft = if let Some(ty) = ctx
                .alias_field_types
                .get(&(alias.node.clone(), field.node.clone()))
            {
                Some(ty.clone())
            } else {
                ctx.var_types
                    .get(&alias.node)
                    .and_then(|bt| infer_field_type(bt, &field.node, ctx))
            }?;
            container_elem_type(&ft)
        }
        Expr::Index { array, .. } | Expr::OldIndex { array, .. } => {
            ctx.var_types.get(&array.node).and_then(container_elem_type)
        }
        Expr::PostfixField { base, field } => {
            if let Expr::Var(ref alias) = base.node {
                if let Some(ty) = ctx
                    .alias_field_types
                    .get(&(alias.clone(), field.node.clone()))
                {
                    return Some(ty.clone());
                }
                if ctx.is_hyper_run(alias) {
                    return ctx.var_types.get(&field.node).cloned();
                }
            }
            let bt = infer_expr_type(&base.node, ctx, depth + 1)?;
            infer_field_type(&bt, &field.node, ctx)
        }
        Expr::PostfixIndex { base, .. } => {
            let bt = infer_expr_type(&base.node, ctx, depth + 1)?;
            container_elem_type(&bt)
        }
        Expr::Prob(_) | Expr::Expected(_) => Some(TypeExpr::Rat),
        Expr::Len(_)
        | Expr::LenExpr(_)
        | Expr::Popcount(_)
        | Expr::Log2(_)
        | Expr::Count { .. } => Some(TypeExpr::U64),
        Expr::Not(_)
        | Expr::Bit { .. }
        | Expr::Forall { .. }
        | Expr::Exists { .. }
        | Expr::ForallTyped { .. }
        | Expr::ExistsTyped { .. }
        | Expr::HappensBefore { .. }
        | Expr::Always(_)
        | Expr::Eventually(_)
        | Expr::Until { .. }
        | Expr::Fair(_)
        | Expr::Knows { .. }
        | Expr::CommonKnowledge(_)
        | Expr::FrameOwns(_)
        | Expr::FrameEmp
        | Expr::FrameDisjoint { .. } => Some(TypeExpr::Bool),
        Expr::Neg(inner) => infer_expr_type(&inner.node, ctx, depth + 1),
        Expr::Min { lhs, rhs } | Expr::Max { lhs, rhs } => {
            let lt = infer_expr_type(&lhs.node, ctx, depth + 1);
            let rt = infer_expr_type(&rhs.node, ctx, depth + 1);
            if lt.as_ref().is_some_and(is_rat_or_real_type)
                || rt.as_ref().is_some_and(is_rat_or_real_type)
            {
                Some(TypeExpr::Rat)
            } else {
                lt.or(rt)
            }
        }
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::And
            | BinOp::Or
            | BinOp::Implies
            | BinOp::Iff => Some(TypeExpr::Bool),
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => {
                let lt = infer_expr_type(&lhs.node, ctx, depth + 1);
                let rt = infer_expr_type(&rhs.node, ctx, depth + 1);
                if lt.as_ref().is_some_and(is_rat_or_real_type)
                    || rt.as_ref().is_some_and(is_rat_or_real_type)
                {
                    Some(TypeExpr::Rat)
                } else {
                    lt.or(rt)
                }
            }
            _ => Some(TypeExpr::U64),
        },
        Expr::Ite {
            then_branch,
            else_branch,
            ..
        } => {
            let tt = infer_expr_type(&then_branch.node, ctx, depth + 1);
            let et = infer_expr_type(&else_branch.node, ctx, depth + 1);
            if tt.as_ref().is_some_and(is_rat_or_real_type)
                || et.as_ref().is_some_and(is_rat_or_real_type)
            {
                Some(TypeExpr::Rat)
            } else {
                tt.or(et)
            }
        }
        Expr::Let { var, value, body } => {
            if let Some(vt) = infer_expr_type(&value.node, ctx, depth + 1) {
                let mut child_ctx = ExprLowerCtx::from_maps(
                    ctx.params,
                    ctx.hyper_runs,
                    ctx.var_types.clone(),
                    ctx.def_ret_types,
                    ctx.def_param_types,
                    ctx.struct_field_types,
                );
                child_ctx.alias_field_types = ctx.alias_field_types.clone();
                child_ctx.var_types.insert(var.node.clone(), vt);
                infer_expr_type(&body.node, &child_ctx, depth + 1)
            } else {
                infer_expr_type(&body.node, ctx, depth + 1)
            }
        }
        Expr::StructLit { name, .. } => Some(TypeExpr::Named(name.node.clone())),
        Expr::EnumVariant { enum_name, .. } => Some(TypeExpr::Named(enum_name.node.clone())),
        Expr::Call { name, args } => match name.node.as_str() {
            "to_real" | "prob" | "expected" => Some(TypeExpr::Rat),
            "to_i64" => Some(TypeExpr::I64),
            "abs" | "min" | "max" | "clamp" => {
                for a in args {
                    if let Some(at) = infer_expr_type(&a.node, ctx, depth + 1)
                        && is_rat_or_real_type(&at)
                    {
                        return Some(TypeExpr::Rat);
                    }
                }
                args.first()
                    .and_then(|a| infer_expr_type(&a.node, ctx, depth + 1))
            }
            other => ctx.def_ret_types.get(other).cloned(),
        },
        Expr::NewChan(elem_ty) => Some(TypeExpr::Chan {
            elem: elem_ty.clone(),
        }),
        _ => None,
    }
}

fn try_extract_rat_lit(lhs: &Spanned<Expr>, rhs: &Spanned<Expr>, span: Span) -> Option<(i64, u64)> {
    let Expr::Int(den) = rhs.node else {
        return None;
    };
    if den == 0 {
        return None;
    }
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
    }?;
    let rat = crate::ast::RatLit {
        num: signed_num,
        den,
        span,
    };
    Some(rat.normalized_parts())
}

fn lower_field_access(alias: &str, field: &str, ctx: &ExprLowerCtx<'_>) -> LoweredExtExpr {
    if ctx.is_hyper_run(alias) {
        LoweredExtExpr::HyperField {
            run_var: alias.to_string(),
            field_name: field.to_string(),
        }
    } else {
        LoweredExtExpr::Field {
            base: Box::new(LoweredExtExpr::Var(alias.to_string())),
            field_name: field.to_string(),
        }
    }
}

fn lower_expr(
    expr: &Spanned<Expr>,
    ctx: &mut ExprLowerCtx<'_>,
) -> Result<LoweredExtExpr, SpecError> {
    lower_expr_expected(expr, None, ctx)
}

fn lower_expr_expected(
    expr: &Spanned<Expr>,
    expected: Option<&TypeExpr>,
    ctx: &mut ExprLowerCtx<'_>,
) -> Result<LoweredExtExpr, SpecError> {
    ctx.enter(expr.span)?;
    let res = lower_expr_inner(expr, expected, ctx);
    ctx.exit();
    res
}

fn lower_expr_inner(
    expr: &Spanned<Expr>,
    expected: Option<&TypeExpr>,
    ctx: &mut ExprLowerCtx<'_>,
) -> Result<LoweredExtExpr, SpecError> {
    let is_rat_ctx = expected.is_some_and(is_rat_or_real_type);

    match &expr.node {
        Expr::Int(v) => {
            if expected.is_some_and(|t| matches!(t.strip_grade(), TypeExpr::I64))
                && let Ok(signed) = i64::try_from(*v)
            {
                return Ok(LoweredExtExpr::I64Lit(signed));
            }
            Ok(LoweredExtExpr::U64Lit(*v))
        }
        Expr::Bool(b) => Ok(LoweredExtExpr::BoolLit(*b)),
        Expr::Unit => Ok(LoweredExtExpr::UnitLit),
        Expr::Var(name) => Ok(LoweredExtExpr::Var(name.clone())),
        Expr::FieldAccess { alias, field } => Ok(lower_field_access(&alias.node, &field.node, ctx)),
        Expr::Index { array, index } => Ok(LoweredExtExpr::Index {
            base: Box::new(LoweredExtExpr::Var(array.node.clone())),
            idx: Box::new(lower_expr(index, ctx)?),
        }),
        Expr::FieldIndex {
            alias,
            field,
            index,
        } => Ok(LoweredExtExpr::Index {
            base: Box::new(lower_field_access(&alias.node, &field.node, ctx)),
            idx: Box::new(lower_expr(index, ctx)?),
        }),
        Expr::Len(ident) => Ok(LoweredExtExpr::Len(Box::new(LoweredExtExpr::Var(
            ident.node.clone(),
        )))),
        Expr::LenExpr(inner) => Ok(LoweredExtExpr::Len(Box::new(lower_expr(inner, ctx)?))),
        Expr::OldVar(ident) => Ok(LoweredExtExpr::Old(Box::new(LoweredExtExpr::Var(
            ident.node.clone(),
        )))),
        Expr::OldField { alias, field } => Ok(LoweredExtExpr::Old(Box::new(lower_field_access(
            &alias.node,
            &field.node,
            ctx,
        )))),
        Expr::OldIndex { array, index } => {
            Ok(LoweredExtExpr::Old(Box::new(LoweredExtExpr::Index {
                base: Box::new(LoweredExtExpr::Var(array.node.clone())),
                idx: Box::new(lower_expr(index, ctx)?),
            })))
        }
        Expr::OldFieldIndex {
            alias,
            field,
            index,
        } => Ok(LoweredExtExpr::Old(Box::new(LoweredExtExpr::Index {
            base: Box::new(lower_field_access(&alias.node, &field.node, ctx)),
            idx: Box::new(lower_expr(index, ctx)?),
        }))),
        Expr::OldExpr(inner) => Ok(LoweredExtExpr::Old(Box::new(lower_expr_expected(
            inner, expected, ctx,
        )?))),
        Expr::Bit { target, index } => Ok(LoweredExtExpr::Call {
            fn_name: "bit".to_string(),
            args: vec![lower_expr(target, ctx)?, lower_expr(index, ctx)?],
        }),
        Expr::SetBit { target, index } => Ok(LoweredExtExpr::Call {
            fn_name: "set_bit".to_string(),
            args: vec![lower_expr(target, ctx)?, lower_expr(index, ctx)?],
        }),
        Expr::ClearBit { target, index } => Ok(LoweredExtExpr::Call {
            fn_name: "clear_bit".to_string(),
            args: vec![lower_expr(target, ctx)?, lower_expr(index, ctx)?],
        }),
        Expr::Popcount(inner) => Ok(LoweredExtExpr::Call {
            fn_name: "popcount".to_string(),
            args: vec![lower_expr(inner, ctx)?],
        }),
        Expr::Min { lhs, rhs } => {
            let rat_op = is_rat_ctx
                || infer_expr_type(&lhs.node, ctx, 0)
                    .as_ref()
                    .is_some_and(is_rat_or_real_type)
                || infer_expr_type(&rhs.node, ctx, 0)
                    .as_ref()
                    .is_some_and(is_rat_or_real_type);
            let child_exp = if rat_op { Some(&TypeExpr::Rat) } else { None };
            Ok(LoweredExtExpr::Call {
                fn_name: "min".to_string(),
                args: vec![
                    lower_expr_expected(lhs, child_exp, ctx)?,
                    lower_expr_expected(rhs, child_exp, ctx)?,
                ],
            })
        }
        Expr::Max { lhs, rhs } => {
            let rat_op = is_rat_ctx
                || infer_expr_type(&lhs.node, ctx, 0)
                    .as_ref()
                    .is_some_and(is_rat_or_real_type)
                || infer_expr_type(&rhs.node, ctx, 0)
                    .as_ref()
                    .is_some_and(is_rat_or_real_type);
            let child_exp = if rat_op { Some(&TypeExpr::Rat) } else { None };
            Ok(LoweredExtExpr::Call {
                fn_name: "max".to_string(),
                args: vec![
                    lower_expr_expected(lhs, child_exp, ctx)?,
                    lower_expr_expected(rhs, child_exp, ctx)?,
                ],
            })
        }
        Expr::Log2(inner) => Ok(LoweredExtExpr::Call {
            fn_name: "log2".to_string(),
            args: vec![lower_expr(inner, ctx)?],
        }),
        Expr::Sum(ident) => Ok(LoweredExtExpr::Call {
            fn_name: "sum".to_string(),
            args: vec![LoweredExtExpr::Var(ident.node.clone())],
        }),
        Expr::SumField { alias, field } => Ok(LoweredExtExpr::Call {
            fn_name: "sum".to_string(),
            args: vec![lower_field_access(&alias.node, &field.node, ctx)],
        }),
        Expr::SumExpr(inner) => Ok(LoweredExtExpr::Call {
            fn_name: "sum".to_string(),
            args: vec![lower_expr(inner, ctx)?],
        }),
        Expr::SumRange { var, lo, hi, body } => {
            let lowered_lo = lower_expr(lo, ctx)?;
            let lowered_hi = lower_expr(hi, ctx)?;
            let prev = ctx.var_types.insert(var.node.clone(), TypeExpr::U64);
            let lowered_body = lower_expr_expected(body, expected, ctx)?;
            restore_var_type(&mut ctx.var_types, &var.node, prev);
            Ok(LoweredExtExpr::SumRange {
                var: var.node.clone(),
                lo: Box::new(lowered_lo),
                hi: Box::new(lowered_hi),
                body: Box::new(lowered_body),
            })
        }
        Expr::Count { var, lo, hi, body } => {
            let lowered_lo = lower_expr(lo, ctx)?;
            let lowered_hi = lower_expr(hi, ctx)?;
            let prev = ctx.var_types.insert(var.node.clone(), TypeExpr::U64);
            let lowered_body = lower_expr(body, ctx)?;
            restore_var_type(&mut ctx.var_types, &var.node, prev);
            Ok(LoweredExtExpr::CountRange {
                var: var.node.clone(),
                lo: Box::new(lowered_lo),
                hi: Box::new(lowered_hi),
                body: Box::new(lowered_body),
            })
        }
        Expr::Not(inner) => Ok(LoweredExtExpr::UnOp {
            op: LoweredExtUnOp::Not,
            expr: Box::new(lower_expr(inner, ctx)?),
        }),
        Expr::Neg(inner) => {
            if is_rat_ctx
                && let Expr::Binary {
                    op: BinOp::Div,
                    lhs,
                    rhs,
                } = &inner.node
                && let Some((num, den)) = try_extract_rat_lit(lhs, rhs, inner.span)
                && let Some(neg_num) = num.checked_neg()
            {
                return Ok(LoweredExtExpr::RatLit { num: neg_num, den });
            }
            if let Expr::Int(v) = inner.node {
                if v <= i64::MAX as u64 {
                    return Ok(LoweredExtExpr::I64Lit(-(v as i64)));
                }
                if v == (i64::MAX as u64) + 1 {
                    return Ok(LoweredExtExpr::I64Lit(i64::MIN));
                }
            }
            Ok(LoweredExtExpr::UnOp {
                op: LoweredExtUnOp::Neg,
                expr: Box::new(lower_expr_expected(
                    inner,
                    if is_rat_ctx {
                        Some(&TypeExpr::Rat)
                    } else {
                        None
                    },
                    ctx,
                )?),
            })
        }
        Expr::BitNot(inner) => Ok(LoweredExtExpr::UnOp {
            op: LoweredExtUnOp::BitNot,
            expr: Box::new(lower_expr(inner, ctx)?),
        }),
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => {
            let lowered_cond = lower_expr(cond, ctx)?;
            let branch_exp = if expected.is_some() {
                expected.cloned()
            } else {
                let tt = infer_expr_type(&then_branch.node, ctx, 0);
                let et = infer_expr_type(&else_branch.node, ctx, 0);
                if tt.as_ref().is_some_and(is_rat_or_real_type)
                    || et.as_ref().is_some_and(is_rat_or_real_type)
                {
                    Some(TypeExpr::Rat)
                } else {
                    None
                }
            };
            Ok(LoweredExtExpr::Ite {
                cond: Box::new(lowered_cond),
                then_expr: Box::new(lower_expr_expected(then_branch, branch_exp.as_ref(), ctx)?),
                else_expr: Box::new(lower_expr_expected(else_branch, branch_exp.as_ref(), ctx)?),
            })
        }
        Expr::Let { var, value, body } => {
            let val_ty = infer_expr_type(&value.node, ctx, 0);
            let lowered_val = lower_expr_expected(value, val_ty.as_ref(), ctx)?;
            let prev = match val_ty {
                Some(ty) => ctx.var_types.insert(var.node.clone(), ty),
                None => ctx.var_types.remove(&var.node),
            };
            let lowered_body = lower_expr_expected(body, expected, ctx)?;
            restore_var_type(&mut ctx.var_types, &var.node, prev);
            Ok(LoweredExtExpr::LetIn {
                name: var.node.clone(),
                val: Box::new(lowered_val),
                body: Box::new(lowered_body),
            })
        }
        Expr::Forall { var, lo, hi, body } => {
            let lowered_lo = lower_expr(lo, ctx)?;
            let lowered_hi = lower_expr(hi, ctx)?;
            let prev = ctx.var_types.insert(var.node.clone(), TypeExpr::U64);
            let lowered_body = lower_expr(body, ctx)?;
            restore_var_type(&mut ctx.var_types, &var.node, prev);
            Ok(LoweredExtExpr::ForallRange {
                var: var.node.clone(),
                lo: Box::new(lowered_lo),
                hi: Box::new(lowered_hi),
                body: Box::new(lowered_body),
            })
        }
        Expr::Exists { var, lo, hi, body } => {
            let lowered_lo = lower_expr(lo, ctx)?;
            let lowered_hi = lower_expr(hi, ctx)?;
            let prev = ctx.var_types.insert(var.node.clone(), TypeExpr::U64);
            let lowered_body = lower_expr(body, ctx)?;
            restore_var_type(&mut ctx.var_types, &var.node, prev);
            Ok(LoweredExtExpr::ExistsRange {
                var: var.node.clone(),
                lo: Box::new(lowered_lo),
                hi: Box::new(lowered_hi),
                body: Box::new(lowered_body),
            })
        }
        Expr::Binary { op, lhs, rhs } => {
            if is_rat_ctx
                && *op == BinOp::Div
                && let Some((num, den)) = try_extract_rat_lit(lhs, rhs, expr.span)
            {
                return Ok(LoweredExtExpr::RatLit { num, den });
            }
            let operand_exp = match op {
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    let lt = infer_expr_type(&lhs.node, ctx, 0);
                    let rt = infer_expr_type(&rhs.node, ctx, 0);
                    if lt.as_ref().is_some_and(is_rat_or_real_type)
                        || rt.as_ref().is_some_and(is_rat_or_real_type)
                    {
                        Some(&TypeExpr::Rat)
                    } else {
                        None
                    }
                }
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => {
                    if is_rat_ctx
                        || infer_expr_type(&lhs.node, ctx, 0)
                            .as_ref()
                            .is_some_and(is_rat_or_real_type)
                        || infer_expr_type(&rhs.node, ctx, 0)
                            .as_ref()
                            .is_some_and(is_rat_or_real_type)
                    {
                        Some(&TypeExpr::Rat)
                    } else {
                        None
                    }
                }
                _ => None,
            };
            Ok(LoweredExtExpr::BinOp {
                op: LoweredExtBinOp::from(*op),
                lhs: Box::new(lower_expr_expected(lhs, operand_exp, ctx)?),
                rhs: Box::new(lower_expr_expected(rhs, operand_exp, ctx)?),
            })
        }
        Expr::ArrayLit(elems) => {
            let elem_exp = expected.and_then(container_elem_type);
            let mut out = Vec::with_capacity(elems.len());
            for e in elems {
                out.push(lower_expr_expected(e, elem_exp.as_ref(), ctx)?);
            }
            Ok(LoweredExtExpr::ArrayLit(out))
        }
        Expr::StructLit { name, fields } => {
            let mut out = Vec::with_capacity(fields.len());
            for (fname, fexpr) in fields {
                let f_exp = ctx
                    .struct_field_types
                    .get(&(name.node.clone(), fname.node.clone()))
                    .cloned();
                out.push((
                    fname.node.clone(),
                    lower_expr_expected(fexpr, f_exp.as_ref(), ctx)?,
                ));
            }
            Ok(LoweredExtExpr::StructLit {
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
            for (idx, a) in args.iter().enumerate() {
                let arg_exp = if idx == 0 {
                    match (expected.map(TypeExpr::strip_grade), variant.node.as_str()) {
                        (Some(TypeExpr::Option { inner }), "Some") => Some(inner.node.clone()),
                        (Some(TypeExpr::Result { ok, .. }), "Ok") => Some(ok.node.clone()),
                        (Some(TypeExpr::Result { err: Some(e), .. }), "Err") => {
                            Some(e.node.clone())
                        }
                        _ => None,
                    }
                } else {
                    None
                };
                out.push(lower_expr_expected(a, arg_exp.as_ref(), ctx)?);
            }
            Ok(LoweredExtExpr::EnumLit {
                enum_name: enum_name.node.clone(),
                variant: variant.node.clone(),
                args: out,
            })
        }
        Expr::Call { name, args } => {
            let poly_rat = matches!(name.node.as_str(), "abs" | "min" | "max" | "clamp")
                && (is_rat_ctx
                    || args.iter().any(|a| {
                        infer_expr_type(&a.node, ctx, 0)
                            .as_ref()
                            .is_some_and(is_rat_or_real_type)
                    }));
            let param_tys = ctx.def_param_types.get(&name.node).cloned();
            let mut out = Vec::with_capacity(args.len());
            for (idx, a) in args.iter().enumerate() {
                let arg_exp = if poly_rat {
                    Some(&TypeExpr::Rat)
                } else {
                    param_tys.as_ref().and_then(|tys| tys.get(idx))
                };
                out.push(lower_expr_expected(a, arg_exp, ctx)?);
            }
            Ok(LoweredExtExpr::Call {
                fn_name: name.node.clone(),
                args: out,
            })
        }
        Expr::PostfixField { base, field } => {
            if let Expr::Var(ref name) = base.node
                && ctx.is_hyper_run(name)
            {
                return Ok(LoweredExtExpr::HyperField {
                    run_var: name.clone(),
                    field_name: field.node.clone(),
                });
            }
            Ok(LoweredExtExpr::Field {
                base: Box::new(lower_expr(base, ctx)?),
                field_name: field.node.clone(),
            })
        }
        Expr::PostfixIndex { base, index } => Ok(LoweredExtExpr::Index {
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
            let extra_depth = binders.len().saturating_sub(1);
            if ctx.depth.saturating_add(extra_depth) >= MAX_EXT_LOWER_DEPTH {
                return Err(SpecError::Parse {
                    span: expr.span,
                    message: format!(
                        "typed forall binder depth exceeds limit ({MAX_EXT_LOWER_DEPTH})"
                    ),
                });
            }
            let mut saved_types: Vec<(String, Option<TypeExpr>)> =
                Vec::with_capacity(binders.len());
            for (bvar, bty) in binders {
                let prev = ctx.var_types.insert(bvar.node.clone(), bty.node.clone());
                saved_types.push((bvar.node.clone(), prev));
            }
            ctx.depth += extra_depth;
            let body_res = lower_expr(body, ctx);
            ctx.depth = ctx.depth.saturating_sub(extra_depth);
            for (name, prev) in saved_types.into_iter().rev() {
                restore_var_type(&mut ctx.var_types, &name, prev);
            }
            let mut acc = body_res?;
            for (bvar, bty) in binders.iter().rev() {
                let lty = lower_type(bty, ctx.params, 0)?;
                acc = LoweredExtExpr::ForallTyped {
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
            let extra_depth = binders.len().saturating_sub(1);
            if ctx.depth.saturating_add(extra_depth) >= MAX_EXT_LOWER_DEPTH {
                return Err(SpecError::Parse {
                    span: expr.span,
                    message: format!(
                        "typed exists binder depth exceeds limit ({MAX_EXT_LOWER_DEPTH})"
                    ),
                });
            }
            let mut saved_types: Vec<(String, Option<TypeExpr>)> =
                Vec::with_capacity(binders.len());
            for (bvar, bty) in binders {
                let prev = ctx.var_types.insert(bvar.node.clone(), bty.node.clone());
                saved_types.push((bvar.node.clone(), prev));
            }
            ctx.depth += extra_depth;
            let body_res = lower_expr(body, ctx);
            ctx.depth = ctx.depth.saturating_sub(extra_depth);
            for (name, prev) in saved_types.into_iter().rev() {
                restore_var_type(&mut ctx.var_types, &name, prev);
            }
            let mut acc = body_res?;
            for (bvar, bty) in binders.iter().rev() {
                let lty = lower_type(bty, ctx.params, 0)?;
                acc = LoweredExtExpr::ExistsTyped {
                    var: bvar.node.clone(),
                    ty: lty,
                    body: Box::new(acc),
                };
            }
            Ok(acc)
        }
        Expr::NewChan(elem_ty) => Ok(LoweredExtExpr::Call {
            fn_name: "new_chan".to_string(),
            args: vec![LoweredExtExpr::StrLit(canonical_type_string(&elem_ty.node))],
        }),
        Expr::Prob(inner) => Ok(LoweredExtExpr::Call {
            fn_name: "prob".to_string(),
            args: vec![lower_expr(inner, ctx)?],
        }),
        Expr::Expected(inner) => Ok(LoweredExtExpr::Call {
            fn_name: "expected".to_string(),
            args: vec![lower_expr(inner, ctx)?],
        }),
        Expr::DistOver { target, over } => {
            let mut args = Vec::with_capacity(1 + over.len());
            args.push(lower_expr(target, ctx)?);
            for o in over {
                args.push(lower_expr(o, ctx)?);
            }
            Ok(LoweredExtExpr::Call {
                fn_name: "dist_over".to_string(),
                args,
            })
        }
        Expr::DoIntervene { run, var, value } => {
            let target = match run {
                Some(r) => LoweredExtExpr::Var(r.node.clone()),
                None => LoweredExtExpr::UnitLit,
            };
            let var_ty = ctx.var_types.get(&var.node).cloned();
            Ok(LoweredExtExpr::CausalDo {
                var: var.node.clone(),
                val: Box::new(lower_expr_expected(value, var_ty.as_ref(), ctx)?),
                target: Box::new(target),
            })
        }
        Expr::HappensBefore { first, second } => Ok(LoweredExtExpr::Call {
            fn_name: "happens_before".to_string(),
            args: vec![lower_expr(first, ctx)?, lower_expr(second, ctx)?],
        }),
        Expr::Always(inner) => Ok(LoweredExtExpr::Call {
            fn_name: "always".to_string(),
            args: vec![lower_expr(inner, ctx)?],
        }),
        Expr::Eventually(inner) => Ok(LoweredExtExpr::Call {
            fn_name: "eventually".to_string(),
            args: vec![lower_expr(inner, ctx)?],
        }),
        Expr::Until { lhs, rhs } => Ok(LoweredExtExpr::Call {
            fn_name: "until".to_string(),
            args: vec![lower_expr(lhs, ctx)?, lower_expr(rhs, ctx)?],
        }),
        Expr::Fair(inner) => Ok(LoweredExtExpr::Call {
            fn_name: "fair".to_string(),
            args: vec![lower_expr(inner, ctx)?],
        }),
        Expr::Knows { principal, pred } => Ok(LoweredExtExpr::Call {
            fn_name: "knows".to_string(),
            args: vec![
                LoweredExtExpr::StrLit(principal.node.clone()),
                lower_expr(pred, ctx)?,
            ],
        }),
        Expr::CommonKnowledge(inner) => Ok(LoweredExtExpr::Call {
            fn_name: "common_knowledge".to_string(),
            args: vec![lower_expr(inner, ctx)?],
        }),
        Expr::FrameOwns(inner) => Ok(LoweredExtExpr::Call {
            fn_name: "owns".to_string(),
            args: vec![lower_expr(inner, ctx)?],
        }),
        Expr::FrameRegion { base, len } => Ok(LoweredExtExpr::Call {
            fn_name: "mem_range".to_string(),
            args: vec![lower_expr(base, ctx)?, lower_expr(len, ctx)?],
        }),
        Expr::FrameEmp => Ok(LoweredExtExpr::Call {
            fn_name: "emp".to_string(),
            args: Vec::new(),
        }),
        Expr::FrameDisjoint { lhs, rhs } => Ok(LoweredExtExpr::Call {
            fn_name: "disjoint".to_string(),
            args: vec![lower_expr(lhs, ctx)?, lower_expr(rhs, ctx)?],
        }),
    }
}

fn restore_var_type(var_types: &mut HashMap<String, TypeExpr>, name: &str, prev: Option<TypeExpr>) {
    match prev {
        Some(ty) => {
            var_types.insert(name.to_string(), ty);
        }
        None => {
            var_types.remove(name);
        }
    }
}

fn upsert_param(list: &mut Vec<LoweredExtParamDecl>, item: LoweredExtParamDecl) {
    if let Some(slot) = list.iter_mut().find(|p| p.name == item.name) {
        *slot = item;
    } else {
        list.push(item);
    }
}

fn upsert_struct(list: &mut Vec<LoweredExtStructDecl>, item: LoweredExtStructDecl) {
    if let Some(slot) = list.iter_mut().find(|s| s.name == item.name) {
        *slot = item;
    } else {
        list.push(item);
    }
}

fn upsert_enum(list: &mut Vec<LoweredExtEnumDecl>, item: LoweredExtEnumDecl) {
    if let Some(slot) = list.iter_mut().find(|e| e.name == item.name) {
        *slot = item;
    } else {
        list.push(item);
    }
}

fn upsert_def(list: &mut Vec<LoweredExtDefDecl>, item: LoweredExtDefDecl) {
    if let Some(slot) = list.iter_mut().find(|d| d.name == item.name) {
        *slot = item;
    } else {
        list.push(item);
    }
}

fn upsert_extern_port(list: &mut Vec<LoweredExtExternPort>, item: LoweredExtExternPort) {
    if let Some(slot) = list.iter_mut().find(|p| p.name == item.name) {
        *slot = item;
    } else {
        list.push(item);
    }
}

fn push_unique_port_effect<'a>(list: &mut Vec<&'a EffectDecl>, item: &'a EffectDecl) {
    if !list.iter().any(|e| e.name.node == item.name.node) {
        list.push(item);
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
