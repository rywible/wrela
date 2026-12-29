mod extended;
mod linearity;
mod lower;
pub mod lower_ext;
mod secrecy;
mod strat;
mod typecheck;
mod validate;

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::path::Path;

use crate::ast::{
    BinOp, BudgetExprAst, ComposeSpec, DeployBlock, Durability, MachineSpec, PickTiePolicy,
    PureSpec, PureTiePolicy, SpecError, SpecFile, TopItem,
};
use crate::sha256::BehaviorId;
use crate::token::Span;

pub use self::extended::{CANONICAL_TARGETS, target_wire_id};
use self::lower::{check_compose_spec, check_machine_spec, check_pure_spec};
pub use self::lower_ext::{
    DeployBudgetSpec, LoweredExtBinOp, LoweredExtComposeSpec, LoweredExtCrnRule, LoweredExtCrnSpec,
    LoweredExtDefDecl, LoweredExtDurability, LoweredExtEffectDecl, LoweredExtEnumDecl,
    LoweredExtExposedHandler, LoweredExtExpr, LoweredExtExternPort, LoweredExtHandlerDef,
    LoweredExtHyperClause, LoweredExtLValue, LoweredExtMachineSpec, LoweredExtParamDecl,
    LoweredExtProtocolSpec, LoweredExtPureSpec, LoweredExtRecoverClause, LoweredExtRelateSpec,
    LoweredExtRoundtrip, LoweredExtRouteEdge, LoweredExtSecrecy, LoweredExtStateDecl,
    LoweredExtStmt, LoweredExtStreamSpec, LoweredExtStructDecl, LoweredExtType, LoweredExtUnOp,
    LoweredExtVarDecl, LoweredExtendedSpec, lower_ext_file,
};

pub const MAX_ARRAY_LEN: u64 = 1024;
pub const MAX_BITSET_WIDTH: u64 = 64;
pub const MAX_EFFECTS: u64 = 64;
pub const MAX_HOPS_LIMIT: u64 = 16;
pub const DEFAULT_MAX_HOPS: u64 = 8;
pub const MAX_PURE_ABI_ARGS: usize = 5;
pub const MAX_HANDLER_ARGS: usize = 3;
pub const MAX_EFFECT_ARGS: usize = 3;
pub const MAX_CHECK_DEPTH: usize = 64;

pub const DEFAULT_PURE_BUDGET: BudgetExpr = BudgetExpr {
    lin_num: 64,
    lin_den: 1,
    log_mul: 0,
    quad_mul: 0,
    const_val: 256,
};

pub const DEFAULT_MACHINE_BUDGET: BudgetExpr = BudgetExpr {
    lin_num: 0,
    lin_den: 1,
    log_mul: 0,
    quad_mul: 0,
    const_val: 1024,
};

pub const DEFAULT_COMPOSE_BUDGET: BudgetExpr = BudgetExpr {
    lin_num: 0,
    lin_den: 1,
    log_mul: 0,
    quad_mul: 0,
    const_val: 4096,
};

/// Total floor binary logarithm matching `WrelaCore.Semantics.natLog2`.
/// Returns `0` for `n == 0` and `floor(log2(n))` for `n >= 1`.
pub const fn nat_log2(n: u64) -> u64 {
    if n == 0 {
        0
    } else {
        63 - n.leading_zeros() as u64
    }
}

/// Exact ceiling division `(num + den - 1) / den` in `u128` without overflow,
/// returning `0` when `den == 0`.
pub const fn ceil_div_u128_exact(num: u128, den: u128) -> u128 {
    if den == 0 {
        return 0;
    }
    let q = num / den;
    if !num.is_multiple_of(den) { q + 1 } else { q }
}

/// Total ceiling division `(num + den - 1) / den`, returning `0` when `den == 0` and saturating to `u64::MAX`.
pub const fn ceil_div_u128(num: u128, den: u128) -> u64 {
    let q = ceil_div_u128_exact(num, den);
    if q > u64::MAX as u128 {
        u64::MAX
    } else {
        q as u64
    }
}

/// Greatest common divisor for unsigned 128-bit integers.
pub const fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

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

/// Total unsigned 64-bit arithmetic and bitwise operator matching `WrelaCore.Semantics.ArithOp`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ArithOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Min,
    Max,
}

impl ArithOp {
    pub const fn from_binop(op: BinOp) -> Option<Self> {
        match op {
            BinOp::Add => Some(Self::Add),
            BinOp::Sub => Some(Self::Sub),
            BinOp::Mul => Some(Self::Mul),
            BinOp::Div => Some(Self::Div),
            BinOp::Mod => Some(Self::Mod),
            BinOp::BitAnd => Some(Self::BitAnd),
            BinOp::BitOr => Some(Self::BitOr),
            BinOp::BitXor => Some(Self::BitXor),
            BinOp::Shl => Some(Self::Shl),
            BinOp::Shr => Some(Self::Shr),
            _ => None,
        }
    }
}

/// Unsigned 64-bit comparison operator matching `WrelaCore.Semantics.CmpOp`.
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

/// Tie-breaking policy matching `WrelaCore.Semantics.TiePolicy`.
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

/// Monotone rational / log / quadratic step-budget expression matching `WrelaCore.Semantics.BudgetExpr`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct BudgetExpr {
    pub lin_num: u64,
    pub lin_den: u64,
    pub log_mul: u64,
    pub quad_mul: u64,
    pub const_val: u64,
}

impl Default for BudgetExpr {
    fn default() -> Self {
        Self::zero()
    }
}

impl BudgetExpr {
    pub const fn zero() -> Self {
        Self {
            lin_num: 0,
            lin_den: 1,
            log_mul: 0,
            quad_mul: 0,
            const_val: 0,
        }
    }

    pub const fn constant(c: u64) -> Self {
        Self {
            lin_num: 0,
            lin_den: 1,
            log_mul: 0,
            quad_mul: 0,
            const_val: c,
        }
    }

    pub const fn is_valid(&self) -> bool {
        self.lin_den >= 1
    }

    pub const fn is_zero(&self) -> bool {
        self.lin_num == 0 && self.log_mul == 0 && self.quad_mul == 0 && self.const_val == 0
    }

    /// Reduces `lin_num / lin_den` to lowest terms (with `0 / d -> 0 / 1`).
    pub const fn normalize(self) -> Self {
        if self.lin_num == 0 {
            Self {
                lin_num: 0,
                lin_den: 1,
                log_mul: self.log_mul,
                quad_mul: self.quad_mul,
                const_val: self.const_val,
            }
        } else {
            let den = if self.lin_den == 0 { 1 } else { self.lin_den };
            let g = gcd_u128(self.lin_num as u128, den as u128) as u64;
            Self {
                lin_num: self.lin_num / g,
                lin_den: den / g,
                log_mul: self.log_mul,
                quad_mul: self.quad_mul,
                const_val: self.const_val,
            }
        }
    }

    /// Evaluates `ceil(lin_num * n / lin_den) + log_mul * natLog2(n) + quad_mul * n^2 + const_val`
    /// exactly in `u128` (never saturating for any valid `n <= MAX_ARRAY_LEN`).
    pub const fn eval_u128(&self, n: u64) -> u128 {
        let lin_part =
            ceil_div_u128_exact((self.lin_num as u128) * (n as u128), self.lin_den as u128);
        let log_part = (self.log_mul as u128).saturating_mul(nat_log2(n) as u128);
        let quad_part =
            (self.quad_mul as u128).saturating_mul((n as u128).saturating_mul(n as u128));
        lin_part
            .saturating_add(log_part)
            .saturating_add(quad_part)
            .saturating_add(self.const_val as u128)
    }

    /// Evaluates `ceil(lin_num * n / lin_den) + log_mul * natLog2(n) + quad_mul * n^2 + const_val`
    /// using `u128` intermediates and saturating to `u64::MAX`.
    pub const fn eval(&self, n: u64) -> u64 {
        let total = self.eval_u128(n);
        if total > u64::MAX as u128 {
            u64::MAX
        } else {
            total as u64
        }
    }
}

/// Positional (de Bruijn) open-world `U64` expression matching `WrelaCore.Semantics.WExpr`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum WExpr {
    Lit(u64),
    Scalar(usize),
    ArrLen(usize),
    ArrElem {
        arr_idx: usize,
        idx: Box<WExpr>,
    },
    OutWord(usize),
    State {
        field_idx: usize,
        idx: Box<WExpr>,
    },
    OldState {
        field_idx: usize,
        idx: Box<WExpr>,
    },
    BVar(usize),
    BinOp {
        op: ArithOp,
        lhs: Box<WExpr>,
        rhs: Box<WExpr>,
    },
    Bit {
        word: Box<WExpr>,
        bit_idx: Box<WExpr>,
    },
    SetBit {
        word: Box<WExpr>,
        bit_idx: Box<WExpr>,
    },
    ClearBit {
        word: Box<WExpr>,
        bit_idx: Box<WExpr>,
    },
    Popcount(Box<WExpr>),
    Ite {
        cond: Box<WPred>,
        then_expr: Box<WExpr>,
        else_expr: Box<WExpr>,
    },
    LetIn {
        val: Box<WExpr>,
        body: Box<WExpr>,
    },
    SumRange {
        lo: Box<WExpr>,
        hi: Box<WExpr>,
        body: Box<WExpr>,
    },
    CountRange {
        lo: Box<WExpr>,
        hi: Box<WExpr>,
        body: Box<WPred>,
    },
}

/// Positional (de Bruijn) open-world boolean predicate matching `WrelaCore.Semantics.WPred`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum WPred {
    Tt,
    Ff,
    Cmp {
        op: CmpOp,
        lhs: Box<WExpr>,
        rhs: Box<WExpr>,
    },
    Not(Box<WPred>),
    And(Box<WPred>, Box<WPred>),
    Or(Box<WPred>, Box<WPred>),
    Imp(Box<WPred>, Box<WPred>),
    Iff(Box<WPred>, Box<WPred>),
    ForallR {
        lo: Box<WExpr>,
        hi: Box<WExpr>,
        body: Box<WPred>,
    },
    ExistsR {
        lo: Box<WExpr>,
        hi: Box<WExpr>,
        body: Box<WPred>,
    },
    LetIn {
        val: Box<WExpr>,
        body: Box<WPred>,
    },
}

/// Metadata for a pure specification input array.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct PureArrayMeta {
    pub name: String,
    pub min_len: u64,
    pub max_len: u64,
}

/// Metadata for a single state field in a machine or flattened composition.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct StateFieldMeta {
    pub name: String,
    pub durability: Durability,
    pub offset: usize,
    pub word_count: usize,
    pub ty: Type,
    pub init_words: Vec<u64>,
    pub has_explicit_init: bool,
}

impl StateFieldMeta {
    /// Returns the explicit initializer word slice if one was declared in the `.wrela` source.
    pub fn explicit_init_words(&self) -> Option<&[u64]> {
        self.has_explicit_init.then_some(self.init_words.as_slice())
    }
}

/// Metadata for a declared or externally exposed effect port.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct EffectMeta {
    pub name: String,
    pub tag: u64,
    pub arity: usize,
    pub param_names: Vec<String>,
}

/// Metadata for a declared or externally exposed command handler.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct HandlerMeta {
    pub name: String,
    pub cmd_id: u64,
    pub arg_count: usize,
    pub arg_names: Vec<String>,
    pub ok_type: Type,
}

/// Lowered bounded existential `pick` clause matching `WrelaCore.Semantics.PickDef`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredPickDef {
    pub lo: WExpr,
    pub hi: WExpr,
    pub pred: WPred,
    pub tie: TiePolicy,
}

/// Lowered sequential state update matching `WrelaCore.Semantics.StateUpdate`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredStateUpdate {
    pub field_idx: usize,
    pub elem_idx: WExpr,
    pub value: WExpr,
}

/// Lowered outbound effect emission matching `WrelaCore.Semantics.EmitDef`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredEmitDef {
    pub tag: u64,
    pub args: Vec<WExpr>,
}

/// Lowered machine handler matching `WrelaCore.Semantics.HandlerDef`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredHandlerDef {
    pub name: String,
    pub cmd_id: u64,
    pub arg_count: usize,
    pub arg_names: Vec<String>,
    pub ok_type: Type,
    pub requires: Vec<WPred>,
    pub pick: Option<LoweredPickDef>,
    pub post_reqs: Vec<WPred>,
    pub updates: Vec<LoweredStateUpdate>,
    pub emits: Vec<LoweredEmitDef>,
    pub reply: WExpr,
}

/// Lowered routed effect edge matching `WrelaCore.Semantics.RouteEdge`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredRouteEdge {
    pub src_child: usize,
    pub src_eff_tag: u64,
    pub dst_child: usize,
    pub dst_cmd_id: u64,
    pub arg_map: Vec<usize>,
}

/// Lowered externally exposed handler matching `WrelaCore.Semantics.ExposedHandler`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExposedHandler {
    pub name: String,
    pub cmd_id: u64,
    pub arg_count: usize,
    pub arg_names: Vec<String>,
    pub ok_type: Type,
    pub dst_child: usize,
    pub dst_cmd_id: u64,
    pub arg_map: Vec<usize>,
}

/// Lowered externally exposed effect matching `WrelaCore.Semantics.ExposedEffect`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExposedEffect {
    pub src_child: usize,
    pub src_eff_tag: u64,
    pub ext_tag: u64,
    pub ext_name: String,
    pub arity: usize,
    pub param_names: Vec<String>,
}

/// Open-world directly lowered pure specification matching `WrelaCore.Semantics.PureSpecDef`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredPureSpec {
    pub name: String,
    pub array_bounds: Vec<(u64, u64)>,
    pub input_arrays: Vec<PureArrayMeta>,
    pub scalar_names: Vec<String>,
    pub scalar_count: usize,
    pub output_name: String,
    pub output_type: Type,
    pub out_words: usize,
    pub out_is_array: bool,
    pub requires: Vec<WPred>,
    pub ensures: Vec<WPred>,
    pub tie: TiePolicy,
    pub budget: BudgetExpr,
}

/// Open-world directly lowered stateful machine matching `WrelaCore.Semantics.MachineSpecDef`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredMachineSpec {
    pub name: String,
    pub fields: Vec<StateFieldMeta>,
    pub state_word_count: usize,
    pub invariants: Vec<WPred>,
    pub effects: Vec<EffectMeta>,
    pub handlers: Vec<LoweredHandlerDef>,
    pub handler_metas: Vec<HandlerMeta>,
    pub max_effects: u64,
    pub budget: BudgetExpr,
}

/// Open-world directly lowered multi-machine composition matching `WrelaCore.Semantics.ComposeSpecDef`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredComposeSpec {
    pub name: String,
    pub child_aliases: Vec<String>,
    pub child_machine_names: Vec<String>,
    pub child_behavior_ids: Vec<(String, BehaviorId)>,
    pub children: Vec<LoweredMachineSpec>,
    pub flattened_fields: Vec<StateFieldMeta>,
    pub state_word_count: usize,
    pub routes: Vec<LoweredRouteEdge>,
    pub exposed_handlers: Vec<LoweredExposedHandler>,
    pub handler_metas: Vec<HandlerMeta>,
    pub exposed_effects: Vec<LoweredExposedEffect>,
    pub external_effects: Vec<EffectMeta>,
    pub invariants: Vec<WPred>,
    pub max_hops: u64,
    pub max_effects: u64,
    pub budget: BudgetExpr,
}

/// Unified open-world lowered specification matching `WrelaCore.Semantics.WrelaSpec`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum LoweredSpec {
    Pure(LoweredPureSpec),
    Machine(LoweredMachineSpec),
    Compose(LoweredComposeSpec),
}

impl LoweredSpec {
    pub fn name(&self) -> &str {
        match self {
            Self::Pure(p) => &p.name,
            Self::Machine(m) => &m.name,
            Self::Compose(c) => &c.name,
        }
    }

    pub const fn is_pure(&self) -> bool {
        matches!(self, Self::Pure(_))
    }

    pub const fn is_machine(&self) -> bool {
        matches!(self, Self::Machine(_))
    }

    pub const fn is_compose(&self) -> bool {
        matches!(self, Self::Compose(_))
    }

    /// Representative size `n`: `max_len` of first input array (or `1`) for pure specs;
    /// flattened `state_word_count` for machines and compositions.
    pub fn representative_n(&self) -> u64 {
        match self {
            Self::Pure(p) => p.array_bounds.first().map_or(1, |&(_, max_len)| max_len),
            Self::Machine(m) => m.state_word_count as u64,
            Self::Compose(c) => c.state_word_count as u64,
        }
    }

    /// Size range `(min_n, max_n)` over which `WithinBudget` and monotone dominance are evaluated.
    pub fn size_range(&self) -> (u64, u64) {
        match self {
            Self::Pure(p) => p.array_bounds.first().copied().unwrap_or((1, 1)),
            Self::Machine(m) => {
                let n = m.state_word_count as u64;
                (n, n)
            }
            Self::Compose(c) => {
                let n = c.state_word_count as u64;
                (n, n)
            }
        }
    }

    pub const fn budget_expr(&self) -> BudgetExpr {
        match self {
            Self::Pure(p) => p.budget,
            Self::Machine(m) => m.budget,
            Self::Compose(c) => c.budget,
        }
    }

    pub const fn max_effects(&self) -> u64 {
        match self {
            Self::Pure(_) => 0,
            Self::Machine(m) => m.max_effects,
            Self::Compose(c) => c.max_effects,
        }
    }

    pub const fn state_word_count(&self) -> usize {
        match self {
            Self::Pure(_) => 0,
            Self::Machine(m) => m.state_word_count,
            Self::Compose(c) => c.state_word_count,
        }
    }

    pub fn state_fields(&self) -> &[StateFieldMeta] {
        match self {
            Self::Pure(_) => &[],
            Self::Machine(m) => &m.fields,
            Self::Compose(c) => &c.flattened_fields,
        }
    }

    pub fn effect_decls(&self) -> &[EffectMeta] {
        match self {
            Self::Pure(_) => &[],
            Self::Machine(m) => &m.effects,
            Self::Compose(c) => &c.external_effects,
        }
    }

    pub fn handlers(&self) -> &[HandlerMeta] {
        match self {
            Self::Pure(_) => &[],
            Self::Machine(m) => &m.handler_metas,
            Self::Compose(c) => &c.handler_metas,
        }
    }
}

/// Kind of primary specification block across v2, v3, v4, and v5.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum ExtendedSpecKind {
    #[default]
    Pure,
    Machine,
    Compose,
    Stream,
    Relate,
    Protocol,
    Crn,
    Vocab,
    AsyncCompose,
}

/// Extracted metadata for an external service port (`extern port` / `assume`, marked `[ASSUMED]`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ExternPortMeta {
    pub name: String,
    pub effects: Vec<String>,
    pub events: Vec<String>,
    pub assumptions: Vec<String>,
}

/// Typed `deploy telemetry { ... }` configuration extracted for `wrela-serve` / `wrela-obs`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct DeployTelemetryConfig {
    pub retention_secs: u64,
    pub retention_ns: u64,
    pub max_size_bytes: u64,
    pub replays: String,
    pub sink: String,
    pub sink_endpoint: Option<String>,
}

/// Typed `deploy topology { ... }` configuration extracted for distributed deployments.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct DeployTopologyConfig {
    pub nodes: Option<u64>,
    pub replicas: Vec<(String, u64)>,
    pub failure_domains: Option<String>,
    pub placements: Vec<(String, String)>,
    pub transports: Vec<(String, String)>,
    pub coord: Option<(u64, u64)>,
    pub neighborhood: Option<u64>,
    pub max_wire_length: Option<u64>,
}

/// Typed `deploy optimize` / `critic` configuration (`[CRITIC]` objectives).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct DeployOptimizeConfig {
    pub is_pareto: bool,
    pub goals: Vec<(String, String)>,
    pub critics: Vec<String>,
}

/// Additive extended metadata extracted alongside `LoweredSpec` without altering v2 variants.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
pub struct ExtendedSpecMeta {
    pub is_extended: bool,
    pub has_extended_behavior: bool,
    pub has_extended_deploy: bool,
    pub spec_kind: ExtendedSpecKind,
    pub stratification_level: u64,
    pub secret_fields: Vec<String>,
    pub secret_word_indices: Vec<usize>,
    pub linear_types: Vec<String>,
    pub extern_ports: Vec<ExternPortMeta>,
    pub vocab_imports: Vec<String>,
    pub has_critic: bool,
    pub deploy_telemetry: Option<DeployTelemetryConfig>,
    pub deploy_topology: Option<DeployTopologyConfig>,
    pub deploy_optimize: Option<DeployOptimizeConfig>,
    pub target_isa: Option<String>,
    pub recover_steps: Option<u64>,
    pub productive_stream: bool,
    pub stream_within_steps: Option<BudgetExpr>,
    pub has_hyperproperty: bool,
    pub has_persist_barrier: bool,
    pub has_ode: bool,
    pub erased_bits_budget: Option<u64>,
    pub queries_budget: Option<u64>,
    pub delta_len_budget: Option<u64>,
    pub expected_steps_budget: Option<BudgetExpr>,
    pub deadline_ns: Option<u64>,
    pub jitter_ns: Option<u64>,
}

/// Output of static checking and direct open-world lowering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckOutput {
    pub spec_name: String,
    pub lowered: LoweredSpec,
    pub explicit_step_budget: Option<BudgetExprAst>,
    pub explicit_effect_budget: Option<u64>,
    pub effective_max_hops: Option<u64>,
    pub spec_meta: ExtendedSpecMeta,
    pub lowered_spec: Option<LoweredExtendedSpec>,
    pub deploy_budget: Option<DeployBudgetSpec>,
}

/// Typechecks `file`, runs dead-guard, vacuity, budget, composition, linearity, secrecy,
/// productivity, and stratification checks, and directly lowers into `LoweredSpec` + `ExtendedSpecMeta`.
pub fn check_file(file: &SpecFile) -> Result<CheckOutput, SpecError> {
    check_file_with_dir(file, None)
}

/// Same as `check_file`, additionally searching `vocab_dir` for sibling `vocab_*.wrela` files
/// before falling back to built-in standard vocab contracts.
pub fn check_file_with_dir(
    file: &SpecFile,
    vocab_dir: Option<&Path>,
) -> Result<CheckOutput, SpecError> {
    if file.has_extended_behavior() {
        return extended::check_ext_file_with_dir(file, vocab_dir);
    }

    let mut pures: Vec<&PureSpec> = Vec::new();
    let mut machines: Vec<&MachineSpec> = Vec::new();
    let mut composes: Vec<&ComposeSpec> = Vec::new();
    let mut deploys: Vec<&DeployBlock> = Vec::new();

    let mut top_names: HashSet<&str> = HashSet::new();
    for item in &file.items {
        match item {
            TopItem::Pure(p) => {
                if !top_names.insert(p.name.node.as_str()) {
                    return Err(SpecError::DuplicateIdent {
                        span: p.name.span,
                        name: p.name.node.clone(),
                    });
                }
                pures.push(p);
            }
            TopItem::Machine(m) => {
                if !top_names.insert(m.name.node.as_str()) {
                    return Err(SpecError::DuplicateIdent {
                        span: m.name.span,
                        name: m.name.node.clone(),
                    });
                }
                machines.push(m);
            }
            TopItem::Compose(c) => {
                if !top_names.insert(c.name.node.as_str()) {
                    return Err(SpecError::DuplicateIdent {
                        span: c.name.span,
                        name: c.name.node.clone(),
                    });
                }
                composes.push(c);
            }
            TopItem::Deploy(d) => deploys.push(d),
            _ => return extended::check_ext_file_with_dir(file, vocab_dir),
        }
    }

    // Reject duplicate deploy blocks for the same target.
    let mut deploy_map: HashMap<&str, &DeployBlock> = HashMap::new();
    for d in &deploys {
        if deploy_map.insert(d.name.node.as_str(), d).is_some() {
            return Err(SpecError::DuplicateIdent {
                span: d.name.span,
                name: d.name.node.clone(),
            });
        }
    }

    if composes.len() > 1 {
        return Err(SpecError::InvalidComposition {
            span: composes[1].span,
            message: "at most one 'compose' block is allowed per file".to_string(),
        });
    }

    let mut out = if let Some(&compose) = composes.first() {
        if !pures.is_empty() {
            return Err(SpecError::InvalidComposition {
                span: pures[0].span,
                message: "cannot mix top-level 'spec' and 'compose' declarations in the same file"
                    .to_string(),
            });
        }
        let used_machines: HashSet<&str> = compose
            .uses
            .iter()
            .map(|u| u.machine.node.as_str())
            .collect();
        // Validate every deploy block targets either the compose block or a referenced machine.
        for d in &deploys {
            if d.name.node != compose.name.node
                && !machines.iter().any(|m| m.name.node == d.name.node)
            {
                return Err(SpecError::UnboundIdent {
                    span: d.name.span,
                    name: d.name.node.clone(),
                });
            }
            if d.name.node != compose.name.node && !used_machines.contains(d.name.node.as_str()) {
                return Err(SpecError::InvalidComposition {
                    span: d.span,
                    message: format!(
                        "deploy block '{}' targets machine not referenced by compose '{}'",
                        d.name.node, compose.name.node
                    ),
                });
            }
        }
        check_compose_spec(compose, &machines, &deploy_map)?
    } else if pures.len() + machines.len() > 1 {
        let extra_span = if pures.len() > 1 {
            pures[1].span
        } else if machines.len() > 1 {
            machines[1].span
        } else {
            machines[0].span
        };
        return Err(SpecError::Parse {
            span: extra_span,
            message:
                "expected at most one 'spec' or 'machine' declaration per file without 'compose'"
                    .to_string(),
        });
    } else if let Some(&pure) = pures.first() {
        for d in &deploys {
            if d.name.node != pure.name.node {
                return Err(SpecError::UnboundIdent {
                    span: d.name.span,
                    name: d.name.node.clone(),
                });
            }
        }
        let deploy = deploy_map.get(pure.name.node.as_str()).copied();
        check_pure_spec(pure, deploy)?
    } else if let Some(&machine) = machines.first() {
        for d in &deploys {
            if d.name.node != machine.name.node {
                return Err(SpecError::UnboundIdent {
                    span: d.name.span,
                    name: d.name.node.clone(),
                });
            }
        }
        let deploy = deploy_map.get(machine.name.node.as_str()).copied();
        check_machine_spec(machine, deploy)?
    } else {
        let span = deploys.first().map_or(Span::new(1, 1, 0, 0), |d| d.span);
        return Err(SpecError::VacuousSpec {
            span,
            message: "file contains 'deploy' without a matching 'spec', 'machine', or 'compose'"
                .to_string(),
        });
    };

    // If a pure v2 spec carries v3+ deploy clauses (telemetry, topology, target, optimize, critic),
    // validate and attach those into `spec_meta` while keeping v2 `BehaviorId` 100% untouched.
    if file.has_extended_deploy() {
        out.spec_meta.is_extended = true;
        out.spec_meta.has_extended_deploy = true;
        let mut params = HashMap::new();
        for m in &machines {
            for p in &m.params {
                params.insert(p.name.node.clone(), p.value);
            }
        }
        let mut arrs = HashMap::new();
        if let LoweredSpec::Pure(ref p) = out.lowered {
            for a in &p.input_arrays {
                arrs.insert(a.name.clone(), (a.min_len, a.max_len));
            }
        }
        let min_n = out.lowered.size_range().0;
        for d in &deploys {
            let _ = extended::validate_and_extract_deploy_meta(
                d,
                &params,
                &arrs,
                min_n,
                &mut out.spec_meta,
            )?;
        }
    }

    Ok(out)
}
