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

/// Top-level error type across lexing, parsing, typechecking, validation, composition, and emission.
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
    InvalidComposition {
        span: Span,
        message: String,
    },
    InvalidProgram {
        message: String,
    },
    InvalidCostBound {
        message: String,
    },
    LinearDoubleUse {
        span: Span,
        name: String,
        message: String,
    },
    LinearLeak {
        span: Span,
        name: String,
        message: String,
    },
    NonProductiveStream {
        span: Span,
        message: String,
    },
    SecretLeakViolation {
        span: Span,
        message: String,
    },
    StratificationViolation {
        span: Span,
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
            | Self::MissingReply { span, .. }
            | Self::InvalidComposition { span, .. }
            | Self::LinearDoubleUse { span, .. }
            | Self::LinearLeak { span, .. }
            | Self::NonProductiveStream { span, .. }
            | Self::SecretLeakViolation { span, .. }
            | Self::StratificationViolation { span, .. } => Some(*span),
            Self::InvalidProgram { .. } | Self::InvalidCostBound { .. } => None,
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
            Self::InvalidComposition { span, message } => {
                write!(f, "invalid composition at {span}: {message}")
            }
            Self::InvalidProgram { message } => write!(f, "invalid candidate program: {message}"),
            Self::InvalidCostBound { message } => write!(f, "invalid cost bound: {message}"),
            Self::LinearDoubleUse {
                span,
                name,
                message,
            } => write!(
                f,
                "linear ownership double-use of '{name}' at {span}: {message}"
            ),
            Self::LinearLeak {
                span,
                name,
                message,
            } => write!(f, "linear ownership leak of '{name}' at {span}: {message}"),
            Self::NonProductiveStream { span, message } => {
                write!(f, "non-productive stream at {span}: {message}")
            }
            Self::SecretLeakViolation { span, message } => {
                write!(f, "secret information-flow leak at {span}: {message}")
            }
            Self::StratificationViolation { span, message } => {
                write!(f, "stratified reflection violation at {span}: {message}")
            }
        }
    }
}

impl std::error::Error for SpecError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpecFile {
    pub items: Vec<TopItem>,
}

impl SpecFile {
    /// Returns `true` if any non-deploy behavioral item uses extended constructs.
    /// Strictly ignores `deploy` blocks and `budget` clauses so `BehaviorId` domain/encoding
    /// is never perturbed by deployment edits.
    pub fn has_extended_behavior(&self) -> bool {
        let mut pure_count = 0usize;
        let mut machine_count = 0usize;
        let mut has_compose = false;
        for item in &self.items {
            match item {
                TopItem::Pure(p) => {
                    pure_count += 1;
                    if p.is_extended_behavior() {
                        return true;
                    }
                }
                TopItem::Machine(m) => {
                    machine_count += 1;
                    if m.is_extended_behavior() {
                        return true;
                    }
                }
                TopItem::Compose(c) => {
                    has_compose = true;
                    if c.is_extended_behavior() {
                        return true;
                    }
                }
                TopItem::Deploy(_) => {}
                _ => return true,
            }
        }
        // In v2, mixing spec + machine in one file without compose is invalid; in v4 (e.g. delegated_cert)
        // or standalone v3+ files it indicates v3+ behavior only when accompanied by v3+ items (handled above),
        // so preserve v2 rejection when pure_count + machine_count > 1 and no v3+ syntax is used.
        let _ = (pure_count, machine_count, has_compose);
        false
    }

    /// Returns `true` if any `deploy` block or `budget` clause uses extended deployment features.
    pub fn has_extended_deploy(&self) -> bool {
        for item in &self.items {
            match item {
                TopItem::Deploy(d) if d.is_extended() => return true,
                TopItem::Pure(p) if p.budgets.iter().any(BudgetClause::is_extended) => return true,
                TopItem::Machine(m) if m.budgets.iter().any(BudgetClause::is_extended) => {
                    return true;
                }
                TopItem::Compose(c) if c.budgets.iter().any(BudgetClause::is_extended) => {
                    return true;
                }
                TopItem::Stream(_) => return true,
                _ => {}
            }
        }
        false
    }

    /// Returns `true` if this file uses any extended behavioral or deployment feature.
    pub fn is_extended(&self) -> bool {
        self.has_extended_behavior() || self.has_extended_deploy()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TopItem {
    // v2 top-level items
    Pure(PureSpec),
    Machine(MachineSpec),
    Compose(ComposeSpec),
    Deploy(DeployBlock),

    // extended top-level items
    Defaults(DefaultsBlock),
    Import(ImportDecl),
    UseVocab(UseVocabDecl),
    Stratified(StratifiedDecl),
    Param(ParamDecl),
    Principal(PrincipalDecl),
    Vocab(VocabBlock),
    ExternPort(ExternPortDecl),
    Struct(StructDecl),
    Enum(EnumDecl),
    Def(DefDecl),
    Inductive(InductiveDecl),
    Relate(RelateSpec),
    Stream(StreamSpec),
    Protocol(ProtocolBlock),
    Crn(CrnSpec),
    Hyperproperty(HyperpropertyBlock),
}

// ---------------------------------------------------------------------------
// Constitutional Defaults Block (`wrela/defaults.wrela`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DefaultKind {
    Core,
    Default,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DefaultEntry {
    pub kind: DefaultKind,
    pub name: Spanned<String>,
    pub value: bool,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DefaultsBlock {
    pub name: Spanned<String>,
    pub entries: Vec<DefaultEntry>,
    pub span: Span,
}

// ---------------------------------------------------------------------------
// extended Declarations: Imports, Vocab, Stratification, Principals, ADTs
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImportDecl {
    pub name: Spanned<String>,
    pub alias: Option<Spanned<String>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UseVocabDecl {
    pub name: Spanned<String>,
    pub alias: Option<Spanned<String>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StratifiedDecl {
    pub level: u64,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PrincipalDecl {
    pub name: Spanned<String>,
    pub count: Option<Spanned<DimExpr>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VocabBlock {
    pub name: Spanned<String>,
    pub items: Vec<VocabItem>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VocabItem {
    UseVocab(UseVocabDecl),
    Param(ParamDecl),
    Struct(StructDecl),
    Enum(EnumDecl),
    Def(DefDecl),
    Inductive(InductiveDecl),
    ExternPort(ExternPortDecl),
    Assume(AssumeClause),
    Invariant(Spanned<Expr>),
    Label(Spanned<String>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructDecl {
    pub is_linear: bool,
    pub name: Spanned<String>,
    pub fields: Vec<VarDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumVariantDecl {
    pub name: Spanned<String>,
    pub payload_types: Vec<Spanned<TypeExpr>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumDecl {
    pub name: Spanned<String>,
    pub variants: Vec<EnumVariantDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DefDecl {
    pub name: Spanned<String>,
    pub params: Vec<VarDecl>,
    pub ret_ty: Spanned<TypeExpr>,
    pub body: Spanned<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InductiveRule {
    pub name: Spanned<String>,
    pub body: Spanned<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InductiveDecl {
    pub name: Spanned<String>,
    pub params: Vec<VarDecl>,
    pub labels: Vec<Spanned<String>>,
    pub rules: Vec<InductiveRule>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EventDecl {
    pub name: Spanned<String>,
    pub params: Vec<VarDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AssumeClause {
    pub label: Option<Spanned<String>>,
    pub expr: Spanned<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExternPortDecl {
    pub name: Spanned<String>,
    pub effects: Vec<EffectDecl>,
    pub events: Vec<EventDecl>,
    pub assumes: Vec<AssumeClause>,
    pub labels: Vec<Spanned<String>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EntropyDecl {
    pub name: Spanned<String>,
    pub len: Option<Spanned<DimExpr>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OdeClause {
    pub var: Spanned<String>,
    pub rhs: Spanned<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecoverClause {
    pub steps: u64,
    pub via_handler: Option<Spanned<String>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RatLit {
    pub num: i64,
    pub den: u64,
    pub span: Span,
}

impl RatLit {
    /// Returns the GCD-reduced `(num, den)` representation with `0 / d -> (0, 1)`.
    pub const fn normalized_parts(&self) -> (i64, u64) {
        if self.num == 0 {
            return (0, 1);
        }
        let den = if self.den == 0 { 1 } else { self.den };
        let abs_num = self.num.unsigned_abs() as u128;
        let g = crate::checker::gcd_u128(abs_num, den as u128);
        let norm_abs = (abs_num / g) as u64;
        let norm_den = (den as u128 / g) as u64;
        let norm_num = if self.num < 0 {
            0u64.wrapping_sub(norm_abs) as i64
        } else {
            norm_abs as i64
        };
        (norm_num, norm_den)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HyperBody {
    ForallRuns {
        run1: Spanned<String>,
        run2: Spanned<String>,
        body: Box<Spanned<Expr>>,
    },
    ConstantTime,
    DiffPrivate(RatLit),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HyperClause {
    pub label: Option<Spanned<String>>,
    pub body: HyperBody,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HyperpropertyBlock {
    pub name: Spanned<String>,
    pub target: Spanned<String>,
    pub labels: Vec<Spanned<String>>,
    pub body: HyperBody,
    pub span: Span,
}

// ---------------------------------------------------------------------------
// Core #1: Pure Spec, Core #2: Relate, Core #1: Stream
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PureSpec {
    pub name: Spanned<String>,
    pub vocab_uses: Vec<UseVocabDecl>,
    pub params: Vec<ParamDecl>,
    pub inputs: Vec<VarDecl>,
    pub outputs: Vec<VarDecl>,
    pub entropies: Vec<EntropyDecl>,
    pub requires: Vec<Spanned<Expr>>,
    pub ensures: Vec<Spanned<Expr>>,
    pub hypers: Vec<HyperClause>,
    pub ties: Vec<Spanned<PureTiePolicy>>,
    pub budgets: Vec<BudgetClause>,
    pub labels: Vec<Spanned<String>>,
    pub span: Span,
}

impl PureSpec {
    pub fn is_extended_behavior(&self) -> bool {
        !self.vocab_uses.is_empty()
            || !self.params.is_empty()
            || !self.entropies.is_empty()
            || !self.hypers.is_empty()
            || self.outputs.len() > 1
            || self.inputs.iter().any(|v| !v.ty.node.is_base_type())
            || self.outputs.iter().any(|v| !v.ty.node.is_base_type())
            || self.requires.iter().any(|e| !e.node.is_base_expr())
            || self.ensures.iter().any(|e| !e.node.is_base_expr())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RoundtripClause {
    pub name: Spanned<String>,
    pub expr: Spanned<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RelateSpec {
    pub name: Spanned<String>,
    pub lhs: VarDecl,
    pub rhs: VarDecl,
    pub vocab_uses: Vec<UseVocabDecl>,
    pub params: Vec<ParamDecl>,
    pub requires: Vec<Spanned<Expr>>,
    pub ensures: Vec<Spanned<Expr>>,
    pub roundtrips: Vec<RoundtripClause>,
    pub hypers: Vec<HyperClause>,
    pub labels: Vec<Spanned<String>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WithinStepsBound {
    Finite(BudgetExprAst),
    Unbounded,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WithinStepsClause {
    pub bound: WithinStepsBound,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ChunkStmt {
    Require(Spanned<Expr>),
    Let {
        name: Spanned<String>,
        value: Spanned<Expr>,
        span: Span,
    },
    Next {
        target: LValue,
        value: Spanned<Expr>,
        span: Span,
    },
    Ensure(Spanned<Expr>),
    Emit {
        port: Spanned<String>,
        args: Vec<Spanned<Expr>>,
        span: Span,
    },
    Reply {
        value: Spanned<Expr>,
        span: Span,
    },
    Label(Spanned<String>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StreamChunk {
    pub body: Vec<ChunkStmt>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StreamSpec {
    pub name: Spanned<String>,
    pub vocab_uses: Vec<UseVocabDecl>,
    pub params: Vec<ParamDecl>,
    pub states: Vec<StateDecl>,
    pub inputs: Vec<VarDecl>,
    pub outputs: Vec<VarDecl>,
    pub entropies: Vec<EntropyDecl>,
    pub invariants: Vec<Spanned<Expr>>,
    pub requires: Vec<Spanned<Expr>>,
    pub ensures: Vec<Spanned<Expr>>,
    pub chunk: Option<StreamChunk>,
    pub within_steps: Option<WithinStepsClause>,
    pub hypers: Vec<HyperClause>,
    pub labels: Vec<Spanned<String>>,
    pub span: Span,
}

// ---------------------------------------------------------------------------
// Core #4: Machine & Protocol
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EffectDecl {
    pub name: Spanned<String>,
    pub params: Vec<VarDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineSpec {
    pub name: Spanned<String>,
    pub vocab_uses: Vec<UseVocabDecl>,
    pub params: Vec<ParamDecl>,
    pub states: Vec<StateDecl>,
    pub entropies: Vec<EntropyDecl>,
    pub effects: Vec<EffectDecl>,
    pub extern_ports: Vec<ExternPortDecl>,
    pub assumes: Vec<AssumeClause>,
    pub odes: Vec<OdeClause>,
    pub recovers: Vec<RecoverClause>,
    pub invariants: Vec<Spanned<Expr>>,
    pub hypers: Vec<HyperClause>,
    pub handlers: Vec<OnHandler>,
    pub budgets: Vec<BudgetClause>,
    pub labels: Vec<Spanned<String>>,
    pub span: Span,
}

impl MachineSpec {
    pub fn is_extended_behavior(&self) -> bool {
        !self.vocab_uses.is_empty()
            || !self.entropies.is_empty()
            || !self.extern_ports.is_empty()
            || !self.assumes.is_empty()
            || !self.odes.is_empty()
            || !self.recovers.is_empty()
            || !self.hypers.is_empty()
            || self.params.iter().any(|p| !p.is_base_u64_lit())
            || self.states.iter().any(|s| !s.is_base_state())
            || self
                .effects
                .iter()
                .any(|eff| eff.params.iter().any(|p| !p.ty.node.is_base_type()))
            || self.invariants.iter().any(|e| !e.node.is_base_expr())
            || self.handlers.iter().any(OnHandler::is_extended)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProtocolStep {
    pub name: Spanned<String>,
    pub from_role: Spanned<String>,
    pub to_roles: Vec<Spanned<String>>,
    pub params: Vec<VarDecl>,
    pub ok_type: Spanned<TypeExpr>,
    pub whens: Vec<Spanned<Expr>>,
    pub body: Vec<HandlerStmt>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProtocolBlock {
    pub name: Spanned<String>,
    pub vocab_uses: Vec<UseVocabDecl>,
    pub params: Vec<ParamDecl>,
    pub roles: Vec<Spanned<String>>,
    pub states: Vec<StateDecl>,
    pub effects: Vec<EffectDecl>,
    pub invariants: Vec<Spanned<Expr>>,
    pub hypers: Vec<HyperClause>,
    pub steps: Vec<ProtocolStep>,
    pub labels: Vec<Spanned<String>>,
    pub span: Span,
}

// ---------------------------------------------------------------------------
// Core #5: Compose (sync v2 + async distributed v4)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UseDecl {
    pub alias: Spanned<String>,
    pub machine: Spanned<String>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RouteDecl {
    pub src_alias: Spanned<String>,
    pub src_effect: Spanned<String>,
    pub src_params: Vec<Spanned<String>>,
    pub dst_alias: Spanned<String>,
    pub dst_handler: Spanned<String>,
    pub dst_args: Vec<Spanned<String>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExposeHandlerDecl {
    pub name: Spanned<String>,
    pub params: Vec<VarDecl>,
    pub dst_alias: Spanned<String>,
    pub dst_handler: Spanned<String>,
    pub dst_args: Vec<Spanned<String>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExposeEffectDecl {
    pub src_alias: Spanned<String>,
    pub src_effect: Spanned<String>,
    pub external_name: Option<Spanned<String>>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ChannelMode {
    Lossy,
    Duplicating,
    Reordering,
    Reliable,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChannelDecl {
    pub name: Spanned<String>,
    pub is_async: bool,
    pub elem_ty: Spanned<TypeExpr>,
    pub modes: Vec<ChannelMode>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NewChannelDecl {
    pub name: Spanned<String>,
    pub elem_ty: Spanned<TypeExpr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpawnDecl {
    pub alias: Spanned<String>,
    pub machine: Spanned<String>,
    pub args: Vec<Spanned<Expr>>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FaultModel {
    CrashStop,
    CrashRecovery,
    Byzantine,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NetworkModel {
    Synchronous,
    PartialSynchrony,
    Asynchronous,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AtMostClause {
    pub faulty: u64,
    pub total: u64,
    pub among: Option<Spanned<String>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UtilityDecl {
    pub principal: Spanned<String>,
    pub params: Vec<VarDecl>,
    pub expr: Spanned<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ComposeEnsureClause {
    IncentiveCompatible {
        principal: Spanned<String>,
        span: Span,
    },
    NashEquilibrium {
        span: Span,
    },
    Accountable {
        principal: Spanned<String>,
        pred: Spanned<Expr>,
        span: Span,
    },
    Expr(Spanned<Expr>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ComposeSpec {
    pub is_async: bool,
    pub name: Spanned<String>,
    pub vocab_uses: Vec<UseVocabDecl>,
    pub uses: Vec<UseDecl>,
    pub principals: Vec<PrincipalDecl>,
    pub channels: Vec<ChannelDecl>,
    pub new_channels: Vec<NewChannelDecl>,
    pub spawns: Vec<SpawnDecl>,
    pub fault_model: Option<Spanned<FaultModel>>,
    pub network_model: Option<Spanned<NetworkModel>>,
    pub at_most: Vec<AtMostClause>,
    pub routes: Vec<RouteDecl>,
    pub exposed_handlers: Vec<ExposeHandlerDecl>,
    pub exposed_effects: Vec<ExposeEffectDecl>,
    pub utilities: Vec<UtilityDecl>,
    pub ensures: Vec<ComposeEnsureClause>,
    pub refines: Vec<Spanned<String>>,
    pub invariants: Vec<Spanned<Expr>>,
    pub hypers: Vec<HyperClause>,
    pub max_hops: Vec<Spanned<u64>>,
    pub budgets: Vec<BudgetClause>,
    pub labels: Vec<Spanned<String>>,
    pub span: Span,
}

impl ComposeSpec {
    pub fn is_extended_behavior(&self) -> bool {
        self.is_async
            || !self.vocab_uses.is_empty()
            || !self.principals.is_empty()
            || !self.channels.is_empty()
            || !self.new_channels.is_empty()
            || !self.spawns.is_empty()
            || self.fault_model.is_some()
            || self.network_model.is_some()
            || !self.at_most.is_empty()
            || !self.utilities.is_empty()
            || !self.ensures.is_empty()
            || !self.refines.is_empty()
            || !self.hypers.is_empty()
            || self
                .exposed_handlers
                .iter()
                .any(|h| h.params.iter().any(|p| !p.ty.node.is_base_type()))
            || self.invariants.iter().any(|e| !e.node.is_base_expr())
    }
}

// ---------------------------------------------------------------------------
// Core #7: Anonymous Multiset / CRN Spec (v5)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PopulationDecl {
    pub name: Spanned<String>,
    pub species: Spanned<String>,
    pub cap: Option<Spanned<DimExpr>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrnRuleDecl {
    pub name: Spanned<String>,
    pub reactants: Vec<Spanned<String>>,
    pub products: Vec<Spanned<String>>,
    pub rate: RatLit,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrnSpec {
    pub name: Spanned<String>,
    pub vocab_uses: Vec<UseVocabDecl>,
    pub params: Vec<ParamDecl>,
    pub enums: Vec<EnumDecl>,
    pub populations: Vec<PopulationDecl>,
    pub states: Vec<StateDecl>,
    pub rules: Vec<CrnRuleDecl>,
    pub invariants: Vec<Spanned<Expr>>,
    pub ensures: Vec<Spanned<Expr>>,
    pub handlers: Vec<OnHandler>,
    pub labels: Vec<Spanned<String>>,
    pub span: Span,
}

// ---------------------------------------------------------------------------
// Strictly Deploy-Only Block (Zero Effect on BehaviorId)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DurationUnit {
    Ns,
    Us,
    Ms,
    Sec,
    Min,
    Hours,
    Days,
}

impl DurationUnit {
    pub const fn to_ns(self, val: u64) -> Option<u64> {
        let mul: u64 = match self {
            Self::Ns => 1,
            Self::Us => 1_000,
            Self::Ms => 1_000_000,
            Self::Sec => 1_000_000_000,
            Self::Min => 60_000_000_000,
            Self::Hours => 3_600_000_000_000,
            Self::Days => 86_400_000_000_000,
        };
        val.checked_mul(mul)
    }

    pub const fn to_secs(self, val: u64) -> Option<u64> {
        match self {
            Self::Ns => Some(val / 1_000_000_000),
            Self::Us => Some(val / 1_000_000),
            Self::Ms => Some(val / 1_000),
            Self::Sec => Some(val),
            Self::Min => val.checked_mul(60),
            Self::Hours => val.checked_mul(3_600),
            Self::Days => val.checked_mul(86_400),
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Ns => "ns",
            Self::Us => "us",
            Self::Ms => "ms",
            Self::Sec => "s",
            Self::Min => "min",
            Self::Hours => "hours",
            Self::Days => "days",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SizeUnit {
    B,
    KiB,
    MiB,
    GiB,
    TiB,
}

impl SizeUnit {
    pub const fn to_bytes(self, val: u64) -> Option<u64> {
        let mul: u64 = match self {
            Self::B => 1,
            Self::KiB => 1024,
            Self::MiB => 1024 * 1024,
            Self::GiB => 1024 * 1024 * 1024,
            Self::TiB => 1024 * 1024 * 1024 * 1024,
        };
        val.checked_mul(mul)
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::B => "B",
            Self::KiB => "KiB",
            Self::MiB => "MiB",
            Self::GiB => "GiB",
            Self::TiB => "TiB",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct DurationLit {
    pub value: u64,
    pub unit: DurationUnit,
}

impl DurationLit {
    pub const fn to_ns(self) -> Option<u64> {
        self.unit.to_ns(self.value)
    }

    pub const fn to_secs(self) -> Option<u64> {
        self.unit.to_secs(self.value)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct SizeLit {
    pub value: u64,
    pub unit: SizeUnit,
}

impl SizeLit {
    pub const fn to_bytes(self) -> Option<u64> {
        self.unit.to_bytes(self.value)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DeadlineClause {
    Within { duration: DurationLit, span: Span },
    Jitter { duration: DurationLit, span: Span },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetOptValue {
    Str(String),
    Bool(bool),
    Ident(String),
    Duration(DurationLit),
    Size(SizeLit),
    Int(i64),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetOpt {
    pub key: Spanned<String>,
    pub value: TargetOptValue,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetClause {
    pub name: Spanned<String>,
    pub options: Vec<TargetOpt>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum OptDirection {
    Minimize,
    Maximize,
}

impl OptDirection {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Minimize => "minimize",
            Self::Maximize => "maximize",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OptGoal {
    pub dir: OptDirection,
    pub metric: Spanned<String>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OptimizeClause {
    pub is_pareto: bool,
    pub goals: Vec<OptGoal>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CriticMetric {
    pub name: Spanned<String>,
    pub expr: Spanned<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CriticBlock {
    pub name: Spanned<String>,
    pub dataset: Option<Spanned<String>>,
    pub min_samples: Option<u64>,
    pub confidence: Option<RatLit>,
    pub metrics: Vec<CriticMetric>,
    pub labels: Vec<Spanned<String>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DeployMetricValue {
    Duration(DurationLit),
    Size(SizeLit),
    Rat(RatLit),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeployRequireClause {
    pub metric: Spanned<String>,
    pub op: BinOp,
    pub value: DeployMetricValue,
    pub confidence: Option<RatLit>,
    pub under: Option<Spanned<String>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlacementEntry {
    pub role: Spanned<String>,
    pub target: TargetClause,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TransportEntry {
    pub scope: Spanned<String>,
    pub protocol: Spanned<String>,
    pub options: Vec<TargetOpt>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TopologyBlock {
    pub nodes: Option<u64>,
    pub replicas: Vec<(Spanned<String>, u64)>,
    pub failure_domains: Option<(Spanned<String>, Vec<TargetOpt>)>,
    pub placements: Vec<PlacementEntry>,
    pub transports: Vec<TransportEntry>,
    pub coord: Option<(u64, u64)>,
    pub neighborhood: Option<u64>,
    pub max_wire_length: Option<u64>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TelemetryBlock {
    pub retention: Option<DurationLit>,
    pub max_size: Option<SizeLit>,
    pub replays: Option<Spanned<String>>,
    pub sink: Option<Spanned<String>>,
    pub sink_endpoint: Option<Spanned<String>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeployBlock {
    pub name: Spanned<String>,
    pub budgets: Vec<BudgetClause>,
    pub deadlines: Vec<DeadlineClause>,
    pub targets: Vec<TargetClause>,
    pub optimizes: Vec<OptimizeClause>,
    pub critics: Vec<CriticBlock>,
    pub requires: Vec<DeployRequireClause>,
    pub topology: Option<TopologyBlock>,
    pub telemetry: Option<TelemetryBlock>,
    pub labels: Vec<Spanned<String>>,
    pub span: Span,
}

impl DeployBlock {
    pub fn is_extended(&self) -> bool {
        !self.deadlines.is_empty()
            || !self.targets.is_empty()
            || !self.optimizes.is_empty()
            || !self.critics.is_empty()
            || !self.requires.is_empty()
            || self.topology.is_some()
            || self.telemetry.is_some()
            || self.budgets.iter().any(BudgetClause::is_extended)
    }
}

// ---------------------------------------------------------------------------
// Shared Declarations, Handlers, Budgets, Types, Expressions
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VarDecl {
    pub name: Spanned<String>,
    pub ty: Spanned<TypeExpr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParamDecl {
    pub name: Spanned<String>,
    pub ty: Spanned<TypeExpr>,
    pub expr: Spanned<Expr>,
    pub value: u64,
    pub span: Span,
}

impl ParamDecl {
    pub fn is_base_u64_lit(&self) -> bool {
        matches!(self.ty.node, TypeExpr::U64) && matches!(self.expr.node, Expr::Int(_))
    }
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

impl StateDecl {
    /// Returns `true` if this state declaration stays within pure Wrela behavior.
    /// Fixed-size `Array<U64>[N]` fields accept either a scalar v2 broadcast initializer
    /// (`= 0`) or a constant v2 element-wise `Expr::ArrayLit` (`= [100, 50, 0, 0]`).
    pub fn is_base_state(&self) -> bool {
        if !self.ty.node.is_base_type() {
            return false;
        }
        let Some(ref init) = self.init else {
            return true;
        };
        if init.node.is_base_expr() {
            return true;
        }
        matches!(
            self.ty.node.strip_grade(),
            TypeExpr::ArrayU64 { .. } | TypeExpr::Array { .. }
        ) && matches!(
            &init.node,
            Expr::ArrayLit(elems) if elems.iter().all(|e| e.node.is_base_expr())
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OnHandler {
    pub name: Spanned<String>,
    pub params: Vec<VarDecl>,
    pub ok_type: Spanned<TypeExpr>,
    pub body: Vec<HandlerStmt>,
    pub span: Span,
}

impl OnHandler {
    pub fn is_extended(&self) -> bool {
        !self.ok_type.node.is_base_type()
            || self.params.iter().any(|p| !p.ty.node.is_base_type())
            || self.body.iter().any(HandlerStmt::is_extended)
    }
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
    Ensure(Spanned<Expr>),
    Let {
        name: Spanned<String>,
        value: Spanned<Expr>,
        span: Span,
    },
    Pick {
        var: Spanned<String>,
        lo: Spanned<Expr>,
        hi: Spanned<Expr>,
        pred: Spanned<Expr>,
        tie: Option<PickTiePolicy>,
        span: Span,
    },
    Declassify {
        expr: Spanned<Expr>,
        to_principal: Option<Spanned<String>>,
        when_cond: Option<Spanned<Expr>>,
        span: Span,
    },
    PersistBarrier {
        span: Span,
    },
    Next {
        target: LValue,
        value: Spanned<Expr>,
        span: Span,
    },
    Emit {
        port: Spanned<String>,
        args: Vec<Spanned<Expr>>,
        span: Span,
    },
    If {
        cond: Spanned<Expr>,
        then_body: Vec<HandlerStmt>,
        else_body: Option<Vec<HandlerStmt>>,
        span: Span,
    },
    Reply {
        kind: ReplyKind,
        span: Span,
    },
    Label(Spanned<String>),
}

impl HandlerStmt {
    pub fn is_extended(&self) -> bool {
        match self {
            Self::Require(e) => !e.node.is_base_expr(),
            Self::Pick { lo, hi, pred, .. } => {
                !lo.node.is_base_expr() || !hi.node.is_base_expr() || !pred.node.is_base_expr()
            }
            Self::Next { target, value, .. } => {
                !target.is_base_lvalue() || !value.node.is_base_expr()
            }
            Self::Emit { args, .. } => args.iter().any(|a| !a.node.is_base_expr()),
            Self::Reply { kind, .. } => match kind {
                ReplyKind::Ok(e) => !e.node.is_base_expr(),
                ReplyKind::Reject => false,
            },
            Self::Label(_) => false,
            Self::Ensure(_)
            | Self::Let { .. }
            | Self::Declassify { .. }
            | Self::PersistBarrier { .. }
            | Self::If { .. } => true,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LValueSegment {
    Field(Spanned<String>),
    Index(Spanned<Expr>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LValue {
    Var(Spanned<String>),
    Index {
        array: Spanned<String>,
        index: Spanned<Expr>,
        span: Span,
    },
    Chain {
        base: Spanned<String>,
        segments: Vec<LValueSegment>,
        span: Span,
    },
}

impl LValue {
    pub fn base_ident(&self) -> &Spanned<String> {
        match self {
            Self::Var(v) => v,
            Self::Index { array, .. } => array,
            Self::Chain { base, .. } => base,
        }
    }

    pub fn is_base_lvalue(&self) -> bool {
        match self {
            Self::Var(_) => true,
            Self::Index { index, .. } => index.node.is_base_expr(),
            Self::Chain { .. } => false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReplyKind {
    Ok(Spanned<Expr>),
    Reject,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BudgetClause {
    Steps {
        expr: BudgetExprAst,
        span: Span,
    },
    Effects {
        max_effects: u64,
        span: Span,
    },
    DirSteps {
        dir: Spanned<String>,
        expr: BudgetExprAst,
        span: Span,
    },
    ExpectedSteps {
        expr: BudgetExprAst,
        span: Span,
    },
    DeltaLen {
        name: Spanned<String>,
        max_len: u64,
        span: Span,
    },
    Queries {
        max_queries: u64,
        span: Span,
    },
    ErasedBits {
        max_erased_bits: u64,
        span: Span,
    },
}

impl BudgetClause {
    pub const fn span(&self) -> Span {
        match self {
            Self::Steps { span, .. }
            | Self::Effects { span, .. }
            | Self::DirSteps { span, .. }
            | Self::ExpectedSteps { span, .. }
            | Self::DeltaLen { span, .. }
            | Self::Queries { span, .. }
            | Self::ErasedBits { span, .. } => *span,
        }
    }

    pub fn is_extended(&self) -> bool {
        match self {
            Self::Steps { expr, .. } => expr.terms.iter().any(|t| !t.node.is_base_term()),
            Self::Effects { .. } => false,
            _ => true,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BudgetExprAst {
    pub terms: Vec<Spanned<BudgetTerm>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BudgetDim {
    Len(Spanned<String>),
    Param(Spanned<String>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BudgetTerm {
    // v2 variants (preserved verbatim)
    Linear {
        num: u64,
        den: u64,
        array: Spanned<String>,
    },
    Quadratic {
        coeff: u64,
        array1: Spanned<String>,
        array2: Spanned<String>,
    },
    Log2 {
        coeff: u64,
        array: Spanned<String>,
    },
    Const(u64),

    // extended extensions
    DimLinear {
        num: u64,
        den: u64,
        dim: BudgetDim,
    },
    DimQuadratic {
        coeff: u64,
        dim1: BudgetDim,
        dim2: BudgetDim,
    },
    DimLog2 {
        coeff: u64,
        dim: BudgetDim,
    },
    NLogN {
        num: u64,
        den: u64,
        dim1: BudgetDim,
        dim2: BudgetDim,
    },
}

impl BudgetTerm {
    pub const fn is_base_term(&self) -> bool {
        matches!(
            self,
            Self::Linear { .. } | Self::Quadratic { .. } | Self::Log2 { .. } | Self::Const(_)
        )
    }
}

/// Dimension in a type expression: literal integer or parameter reference.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DimExpr {
    Lit(u64),
    Param(String),
}

/// Secrecy grade qualifier on a type (`secret` or `public`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Secrecy {
    Public,
    Secret,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeExpr {
    // v2 types (preserved verbatim)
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

    // extended types
    U8,
    I64,
    Rat,
    Real {
        eps: Option<RatLit>,
    },
    Fixed {
        scale: u64,
    },
    Entropy,
    Bytes {
        min_len: Option<Spanned<DimExpr>>,
        max_len: Option<Spanned<DimExpr>>,
    },
    Array {
        elem: Box<Spanned<TypeExpr>>,
        min_len: Spanned<DimExpr>,
        max_len: Spanned<DimExpr>,
    },
    Map {
        key: Box<Spanned<TypeExpr>>,
        val: Box<Spanned<TypeExpr>>,
        cap: Option<Spanned<DimExpr>>,
    },
    Set {
        elem: Box<Spanned<TypeExpr>>,
        cap: Option<Spanned<DimExpr>>,
    },
    Option {
        inner: Box<Spanned<TypeExpr>>,
    },
    Result {
        ok: Box<Spanned<TypeExpr>>,
        err: Option<Box<Spanned<TypeExpr>>>, // None => Reject
    },
    Dist {
        inner: Box<Spanned<TypeExpr>>,
    },
    Bag {
        species: Spanned<String>,
        cap: Option<Spanned<DimExpr>>,
    },
    Chan {
        elem: Box<Spanned<TypeExpr>>,
    },
    Spec {
        level: Option<u64>,
    },
    Cert,
    Named(String),
    Graded {
        linear: bool,
        inner: Box<Spanned<TypeExpr>>,
        secrecy: Option<Secrecy>,
    },
}

impl TypeExpr {
    pub fn is_base_type(&self) -> bool {
        match self {
            Self::U64 | Self::Bool | Self::Unit | Self::ArrayU64 { .. } | Self::Bitset { .. } => {
                true
            }
            // Bare `public` (the default v2 secrecy grade, non-linear) MUST NOT silently
            // flip a v2 spec into v3 hollow lowering.
            Self::Graded {
                linear: false,
                inner,
                secrecy: None | Some(Secrecy::Public),
            } => inner.node.is_base_type(),
            _ => false,
        }
    }

    pub fn is_linear(&self) -> bool {
        match self {
            Self::Graded { linear, inner, .. } => *linear || inner.node.is_linear(),
            _ => false,
        }
    }

    /// Returns `true` if this type or any nested container element is syntactically `linear`.
    pub fn contains_linear(&self) -> bool {
        match self {
            Self::Graded { linear, inner, .. } => *linear || inner.node.contains_linear(),
            Self::Array { elem, .. } | Self::Set { elem, .. } | Self::Chan { elem } => {
                elem.node.contains_linear()
            }
            Self::Map { key, val, .. } => key.node.contains_linear() || val.node.contains_linear(),
            Self::Option { inner } | Self::Dist { inner } => inner.node.contains_linear(),
            Self::Result { ok, err } => {
                ok.node.contains_linear() || err.as_ref().is_some_and(|e| e.node.contains_linear())
            }
            _ => false,
        }
    }

    pub fn is_secret(&self) -> bool {
        match self {
            Self::Graded { secrecy, inner, .. } => {
                *secrecy == Some(Secrecy::Secret) || inner.node.is_secret()
            }
            Self::Array { elem, .. } | Self::Set { elem, .. } | Self::Chan { elem } => {
                elem.node.is_secret()
            }
            Self::Map { key, val, .. } => key.node.is_secret() || val.node.is_secret(),
            Self::Option { inner } | Self::Dist { inner } => inner.node.is_secret(),
            Self::Result { ok, err } => {
                ok.node.is_secret() || err.as_ref().is_some_and(|e| e.node.is_secret())
            }
            _ => false,
        }
    }

    pub fn strip_grade(&self) -> &Self {
        match self {
            Self::Graded { inner, .. } => inner.node.strip_grade(),
            other => other,
        }
    }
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
    BitOr,
    BitXor,
    BitAnd,
    Shl,
    Shr,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    // v2 expressions (preserved verbatim)
    Int(u64),
    Bool(bool),
    Unit,
    Var(String),
    FieldAccess {
        alias: Spanned<String>,
        field: Spanned<String>,
    },
    Index {
        array: Spanned<String>,
        index: Box<Spanned<Expr>>,
    },
    FieldIndex {
        alias: Spanned<String>,
        field: Spanned<String>,
        index: Box<Spanned<Expr>>,
    },
    Len(Spanned<String>),
    OldVar(Spanned<String>),
    OldField {
        alias: Spanned<String>,
        field: Spanned<String>,
    },
    OldIndex {
        array: Spanned<String>,
        index: Box<Spanned<Expr>>,
    },
    OldFieldIndex {
        alias: Spanned<String>,
        field: Spanned<String>,
        index: Box<Spanned<Expr>>,
    },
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
    Min {
        lhs: Box<Spanned<Expr>>,
        rhs: Box<Spanned<Expr>>,
    },
    Max {
        lhs: Box<Spanned<Expr>>,
        rhs: Box<Spanned<Expr>>,
    },
    Sum(Spanned<String>),
    SumField {
        alias: Spanned<String>,
        field: Spanned<String>,
    },
    SumRange {
        var: Spanned<String>,
        lo: Box<Spanned<Expr>>,
        hi: Box<Spanned<Expr>>,
        body: Box<Spanned<Expr>>,
    },
    Count {
        var: Spanned<String>,
        lo: Box<Spanned<Expr>>,
        hi: Box<Spanned<Expr>>,
        body: Box<Spanned<Expr>>,
    },
    Not(Box<Spanned<Expr>>),
    Ite {
        cond: Box<Spanned<Expr>>,
        then_branch: Box<Spanned<Expr>>,
        else_branch: Box<Spanned<Expr>>,
    },
    Let {
        var: Spanned<String>,
        value: Box<Spanned<Expr>>,
        body: Box<Spanned<Expr>>,
    },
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

    // extended expressions
    Neg(Box<Spanned<Expr>>),
    BitNot(Box<Spanned<Expr>>),
    ArrayLit(Vec<Spanned<Expr>>),
    StructLit {
        name: Spanned<String>,
        fields: Vec<(Spanned<String>, Spanned<Expr>)>,
    },
    EnumVariant {
        enum_name: Spanned<String>,
        variant: Spanned<String>,
        args: Vec<Spanned<Expr>>,
    },
    Call {
        name: Spanned<String>,
        args: Vec<Spanned<Expr>>,
    },
    Log2(Box<Spanned<Expr>>),
    LenExpr(Box<Spanned<Expr>>),
    OldExpr(Box<Spanned<Expr>>),
    SumExpr(Box<Spanned<Expr>>),
    PostfixField {
        base: Box<Spanned<Expr>>,
        field: Spanned<String>,
    },
    PostfixIndex {
        base: Box<Spanned<Expr>>,
        index: Box<Spanned<Expr>>,
    },
    ForallTyped {
        binders: Vec<(Spanned<String>, Spanned<TypeExpr>)>,
        body: Box<Spanned<Expr>>,
    },
    ExistsTyped {
        binders: Vec<(Spanned<String>, Spanned<TypeExpr>)>,
        body: Box<Spanned<Expr>>,
    },
    NewChan(Box<Spanned<TypeExpr>>),
    Prob(Box<Spanned<Expr>>),
    Expected(Box<Spanned<Expr>>),
    DistOver {
        target: Box<Spanned<Expr>>,
        over: Vec<Spanned<Expr>>,
    },
    DoIntervene {
        run: Option<Spanned<String>>,
        var: Spanned<String>,
        value: Box<Spanned<Expr>>,
    },
    HappensBefore {
        first: Box<Spanned<Expr>>,
        second: Box<Spanned<Expr>>,
    },
    Always(Box<Spanned<Expr>>),
    Eventually(Box<Spanned<Expr>>),
    Until {
        lhs: Box<Spanned<Expr>>,
        rhs: Box<Spanned<Expr>>,
    },
    Fair(Box<Spanned<Expr>>),
    Knows {
        principal: Spanned<String>,
        pred: Box<Spanned<Expr>>,
    },
    CommonKnowledge(Box<Spanned<Expr>>),
    FrameOwns(Box<Spanned<Expr>>),
    FrameRegion {
        base: Box<Spanned<Expr>>,
        len: Box<Spanned<Expr>>,
    },
    FrameEmp,
    FrameDisjoint {
        lhs: Box<Spanned<Expr>>,
        rhs: Box<Spanned<Expr>>,
    },
}

impl Expr {
    pub fn is_base_expr(&self) -> bool {
        match self {
            Self::Int(_)
            | Self::Bool(_)
            | Self::Unit
            | Self::Var(_)
            | Self::FieldAccess { .. }
            | Self::Len(_)
            | Self::OldVar(_)
            | Self::OldField { .. }
            | Self::Sum(_)
            | Self::SumField { .. } => true,
            Self::Index { index, .. }
            | Self::FieldIndex { index, .. }
            | Self::OldIndex { index, .. }
            | Self::OldFieldIndex { index, .. }
            | Self::Popcount(index)
            | Self::Not(index) => index.node.is_base_expr(),
            Self::Bit { target, index }
            | Self::SetBit { target, index }
            | Self::ClearBit { target, index } => {
                target.node.is_base_expr() && index.node.is_base_expr()
            }
            Self::Min { lhs, rhs } | Self::Max { lhs, rhs } | Self::Binary { lhs, rhs, .. } => {
                lhs.node.is_base_expr() && rhs.node.is_base_expr()
            }
            Self::SumRange { lo, hi, body, .. }
            | Self::Count { lo, hi, body, .. }
            | Self::Forall { lo, hi, body, .. }
            | Self::Exists { lo, hi, body, .. } => {
                lo.node.is_base_expr() && hi.node.is_base_expr() && body.node.is_base_expr()
            }
            Self::Ite {
                cond,
                then_branch,
                else_branch,
            } => {
                cond.node.is_base_expr()
                    && then_branch.node.is_base_expr()
                    && else_branch.node.is_base_expr()
            }
            Self::Let { value, body, .. } => value.node.is_base_expr() && body.node.is_base_expr(),
            _ => false,
        }
    }
}
