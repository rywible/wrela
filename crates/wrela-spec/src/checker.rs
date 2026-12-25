use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt;

use crate::ast::{
    BinOp, BudgetClause, BudgetExprAst, BudgetTerm, ComposeSpec, DeployBlock, DimExpr, Durability,
    Expr, HandlerStmt, LValue, MachineSpec, OnHandler, PickTiePolicy, PureSpec, PureTiePolicy,
    ReplyKind, SpecError, SpecFile, Spanned, TopItem, TypeExpr,
};
use crate::sha256::BehaviorId;
use crate::token::Span;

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

/// Total floor binary logarithm matching `Wrela.Semantics.natLog2`.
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

/// Resolved static type in Wrela v2.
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

/// Total unsigned 64-bit arithmetic and bitwise operator matching `Wrela.Semantics.ArithOp`.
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

/// Unsigned 64-bit comparison operator matching `Wrela.Semantics.CmpOp`.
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

/// Monotone rational / log / quadratic step-budget expression matching `Wrela.Semantics.BudgetExpr`.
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
        let quad_part = (self.quad_mul as u128)
            .saturating_mul((n as u128).saturating_mul(n as u128));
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

/// Positional (de Bruijn) open-world `U64` expression matching `Wrela.Semantics.WExpr`.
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

/// Positional (de Bruijn) open-world boolean predicate matching `Wrela.Semantics.WPred`.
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

/// Lowered bounded existential `pick` clause matching `Wrela.Semantics.PickDef`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredPickDef {
    pub lo: WExpr,
    pub hi: WExpr,
    pub pred: WPred,
    pub tie: TiePolicy,
}

/// Lowered sequential state update matching `Wrela.Semantics.StateUpdate`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredStateUpdate {
    pub field_idx: usize,
    pub elem_idx: WExpr,
    pub value: WExpr,
}

/// Lowered outbound effect emission matching `Wrela.Semantics.EmitDef`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredEmitDef {
    pub tag: u64,
    pub args: Vec<WExpr>,
}

/// Lowered machine handler matching `Wrela.Semantics.HandlerDef`.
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

/// Lowered routed effect edge matching `Wrela.Semantics.RouteEdge`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredRouteEdge {
    pub src_child: usize,
    pub src_eff_tag: u64,
    pub dst_child: usize,
    pub dst_cmd_id: u64,
    pub arg_map: Vec<usize>,
}

/// Lowered externally exposed handler matching `Wrela.Semantics.ExposedHandler`.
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

/// Lowered externally exposed effect matching `Wrela.Semantics.ExposedEffect`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoweredExposedEffect {
    pub src_child: usize,
    pub src_eff_tag: u64,
    pub ext_tag: u64,
    pub ext_name: String,
    pub arity: usize,
    pub param_names: Vec<String>,
}

/// Open-world directly lowered pure specification matching `Wrela.Semantics.PureSpecDef`.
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

/// Open-world directly lowered stateful machine matching `Wrela.Semantics.MachineSpecDef`.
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

/// Open-world directly lowered multi-machine composition matching `Wrela.Semantics.ComposeSpecDef`.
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

/// Unified open-world lowered specification matching `Wrela.Semantics.WrelaSpec`.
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

/// Output of static checking and direct open-world lowering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckOutput {
    pub spec_name: String,
    pub lowered: LoweredSpec,
    pub explicit_step_budget: Option<BudgetExprAst>,
    pub explicit_effect_budget: Option<u64>,
    pub effective_max_hops: Option<u64>,
}

/// Typechecks `file`, runs dead-guard, vacuity, budget, and composition routing checks,
/// and directly lowers the primary specification to `LoweredSpec`.
pub fn check_file(file: &SpecFile) -> Result<CheckOutput, SpecError> {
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

    if let Some(&compose) = composes.first() {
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
        return check_compose_spec(compose, &machines, &deploy_map);
    }

    if pures.len() + machines.len() > 1 {
        let extra_span = if pures.len() > 1 {
            pures[1].span
        } else if machines.len() > 1 {
            machines[1].span
        } else {
            machines[0].span
        };
        return Err(SpecError::Parse {
            span: extra_span,
            message: "expected at most one 'spec' or 'machine' declaration per file without 'compose'"
                .to_string(),
        });
    }

    if let Some(&pure) = pures.first() {
        for d in &deploys {
            if d.name.node != pure.name.node {
                return Err(SpecError::UnboundIdent {
                    span: d.name.span,
                    name: d.name.node.clone(),
                });
            }
        }
        let deploy = deploy_map.get(pure.name.node.as_str()).copied();
        check_pure_spec(pure, deploy)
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
        check_machine_spec(machine, deploy)
    } else {
        let span = deploys.first().map_or(Span::new(1, 1, 0, 0), |d| d.span);
        Err(SpecError::VacuousSpec {
            span,
            message: "file contains 'deploy' without a matching 'spec', 'machine', or 'compose'"
                .to_string(),
        })
    }
}

// ---------------------------------------------------------------------------
// Typing environment & lowering contexts
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ExprMode {
    Pure { output_allowed: bool },
    Machine,
    Compose,
}

#[derive(Debug, Clone)]
struct ChildEnvInfo {
    params: HashMap<String, u64>,
    fields: HashMap<String, (usize, Type)>, // field_name -> (global_field_idx, Type)
}

struct Env {
    mode: ExprMode,
    vars: HashMap<String, Type>,
    consts: HashMap<String, u64>,
    state_names: HashMap<String, (usize, Type)>,
    output_name: Option<String>,
    children: HashMap<String, ChildEnvInfo>,
    depth: usize,
}

impl Env {
    fn new(mode: ExprMode) -> Self {
        Self {
            mode,
            vars: HashMap::new(),
            consts: HashMap::new(),
            state_names: HashMap::new(),
            output_name: None,
            children: HashMap::new(),
            depth: 0,
        }
    }

    fn enter_depth(&mut self, span: Span) -> Result<(), SpecError> {
        if self.depth >= MAX_CHECK_DEPTH {
            return Err(SpecError::Parse {
                span,
                message: format!("expression nesting depth exceeds limit ({MAX_CHECK_DEPTH})"),
            });
        }
        self.depth += 1;
        Ok(())
    }

    fn exit_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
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

    fn with_bound_var<T>(
        &mut self,
        name: &Spanned<String>,
        ty: Type,
        f: impl FnOnce(&mut Self) -> Result<T, SpecError>,
    ) -> Result<T, SpecError> {
        if self.vars.contains_key(&name.node) {
            return Err(SpecError::DuplicateIdent {
                span: name.span,
                name: name.node.clone(),
            });
        }
        self.vars.insert(name.node.clone(), ty);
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
                    message: format!("bitset width ({w}) must be in 1..={MAX_BITSET_WIDTH}"),
                });
            }
            Ok(Type::Bitset { width: w })
        }
    }
}

// ---------------------------------------------------------------------------
// Budget extraction & normalization
// ---------------------------------------------------------------------------

struct ResolvedBudgets {
    steps: BudgetExpr,
    explicit_steps: Option<BudgetExprAst>,
    explicit_effects: Option<u64>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BudgetLenResolution {
    PrimaryN,
    FixedConst(u64),
}

enum BudgetLenPolicy<'a> {
    Pure {
        input_arrays: &'a [PureArrayMeta],
        scalars: &'a HashMap<String, (usize, Type)>,
        output_name: &'a str,
        equal_to_primary: HashSet<String>,
    },
    Machine {
        env: &'a Env,
    },
    Compose,
}

fn collect_equal_to_primary(requires: &[Spanned<Expr>], primary: &str) -> HashSet<String> {
    let mut edges: Vec<(&str, &str)> = Vec::new();
    let mut atoms: Vec<&Spanned<Expr>> = Vec::new();
    for req in requires {
        flatten_and(req, &mut atoms);
    }
    for atom in atoms {
        if let Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } = &atom.node
            && let (Expr::Len(a), Expr::Len(b)) = (&lhs.node, &rhs.node)
        {
            edges.push((a.node.as_str(), b.node.as_str()));
        }
    }
    let mut equal: HashSet<String> = HashSet::new();
    equal.insert(primary.to_string());
    let mut changed = true;
    while changed {
        changed = false;
        for &(a, b) in &edges {
            if equal.contains(a) && !equal.contains(b) {
                equal.insert(b.to_string());
                changed = true;
            } else if equal.contains(b) && !equal.contains(a) {
                equal.insert(a.to_string());
                changed = true;
            }
        }
    }
    equal
}

fn resolve_budgets(
    spec_name: &str,
    inline_budgets: &[BudgetClause],
    deploy: Option<&DeployBlock>,
    budget_policy: &BudgetLenPolicy<'_>,
    min_n: u64,
    allow_effects: bool,
    default_steps: BudgetExpr,
) -> Result<ResolvedBudgets, SpecError> {
    let mut inline_steps: Option<&BudgetExprAst> = None;
    let mut inline_effects: Option<(u64, Span)> = None;

    for b in inline_budgets {
        match b {
            BudgetClause::Steps { expr, span } => {
                if inline_steps.is_some() {
                    return Err(SpecError::Parse {
                        span: *span,
                        message: format!("spec '{spec_name}' has duplicate 'budget steps' clause"),
                    });
                }
                inline_steps = Some(expr);
            }
            BudgetClause::Effects { max_effects, span } => {
                if !allow_effects {
                    return Err(SpecError::InvalidDomain {
                        span: *span,
                        message: format!(
                            "pure spec '{spec_name}' cannot declare 'budget effects'"
                        ),
                    });
                }
                if inline_effects.is_some() {
                    return Err(SpecError::Parse {
                        span: *span,
                        message: format!(
                            "spec '{spec_name}' has duplicate 'budget effects' clause"
                        ),
                    });
                }
                inline_effects = Some((*max_effects, *span));
            }
        }
    }

    let mut deploy_steps: Option<&BudgetExprAst> = None;
    let mut deploy_effects: Option<(u64, Span)> = None;

    if let Some(d) = deploy {
        for b in &d.budgets {
            match b {
                BudgetClause::Steps { expr, span } => {
                    if deploy_steps.is_some() {
                        return Err(SpecError::Parse {
                            span: *span,
                            message: format!(
                                "deploy '{spec_name}' has duplicate 'budget steps' clause"
                            ),
                        });
                    }
                    deploy_steps = Some(expr);
                }
                BudgetClause::Effects { max_effects, span } => {
                    if !allow_effects {
                        return Err(SpecError::InvalidDomain {
                            span: *span,
                            message: format!(
                                "deploy for pure spec '{spec_name}' cannot declare 'budget effects'"
                            ),
                        });
                    }
                    if deploy_effects.is_some() {
                        return Err(SpecError::Parse {
                            span: *span,
                            message: format!(
                                "deploy '{spec_name}' has duplicate 'budget effects' clause"
                            ),
                        });
                    }
                    deploy_effects = Some((*max_effects, *span));
                }
            }
        }
    }

    if inline_steps.is_some()
        && let Some(d_steps) = deploy_steps
    {
        return Err(SpecError::InvalidDomain {
            span: d_steps.span,
            message: format!(
                "spec '{spec_name}' declares 'budget steps' both inline and in 'deploy'; specify only one"
            ),
        });
    }

    if inline_effects.is_some()
        && let Some((_, d_span)) = deploy_effects
    {
        return Err(SpecError::InvalidDomain {
            span: d_span,
            message: format!(
                "spec '{spec_name}' declares 'budget effects' both inline and in 'deploy'; specify only one"
            ),
        });
    }

    let chosen_steps = inline_steps.or(deploy_steps);
    let steps = if let Some(ast_expr) = chosen_steps {
        let normalized = validate_and_lower_budget_expr(ast_expr, budget_policy)?;
        if normalized.is_zero() || normalized.eval_u128(min_n) == 0 {
            return Err(SpecError::InvalidDomain {
                span: ast_expr.span,
                message: format!(
                    "spec '{spec_name}' step budget must be strictly positive at minimum size n={min_n}"
                ),
            });
        }
        normalized
    } else {
        default_steps
    };

    let chosen_effects = inline_effects.or(deploy_effects);
    let explicit_effects = if let Some((max_eff, span)) = chosen_effects {
        if max_eff > MAX_EFFECTS {
            return Err(SpecError::InvalidDomain {
                span,
                message: format!(
                    "budget effects ({max_eff}) exceeds ABI limit ({MAX_EFFECTS})"
                ),
            });
        }
        Some(max_eff)
    } else {
        None
    };

    Ok(ResolvedBudgets {
        steps,
        explicit_steps: chosen_steps.cloned(),
        explicit_effects,
    })
}

fn resolve_budget_array_ident(
    arr: &Spanned<String>,
    policy: &BudgetLenPolicy<'_>,
) -> Result<BudgetLenResolution, SpecError> {
    match policy {
        BudgetLenPolicy::Pure {
            input_arrays,
            scalars,
            output_name,
            equal_to_primary,
        } => {
            if arr.node == *output_name {
                return Err(SpecError::InvalidDomain {
                    span: arr.span,
                    message: format!(
                        "budget 'len({})' cannot reference output '{}'; only input arrays are allowed",
                        arr.node, arr.node
                    ),
                });
            }
            if let Some((idx, meta)) = input_arrays
                .iter()
                .enumerate()
                .find(|(_, a)| a.name == arr.node)
            {
                if idx == 0 {
                    return Ok(BudgetLenResolution::PrimaryN);
                }
                if meta.min_len == meta.max_len {
                    return Ok(BudgetLenResolution::FixedConst(meta.min_len));
                }
                if equal_to_primary.contains(&arr.node) {
                    return Ok(BudgetLenResolution::PrimaryN);
                }
                let primary_name = &input_arrays[0].name;
                return Err(SpecError::InvalidDomain {
                    span: arr.span,
                    message: format!(
                        "budget 'len({})' references secondary variable-length input array without 'require len({}) == len({primary_name})'",
                        arr.node, arr.node
                    ),
                });
            }
            if let Some(&(_, ty)) = scalars.get(&arr.node) {
                return Err(SpecError::Type {
                    span: arr.span,
                    message: format!("budget 'len({})' requires Array<U64>, found {ty}", arr.node),
                });
            }
            Err(SpecError::InvalidDomain {
                span: arr.span,
                message: format!("budget 'len({})' references unknown array '{}'", arr.node, arr.node),
            })
        }
        BudgetLenPolicy::Machine { env } => {
            let Some(&ty) = env.vars.get(&arr.node) else {
                return Err(SpecError::InvalidDomain {
                    span: arr.span,
                    message: format!(
                        "machine budget 'len({})' references unknown state array '{}'",
                        arr.node, arr.node
                    ),
                });
            };
            match ty {
                Type::ArrayU64 { min_len, max_len } if min_len == max_len => {
                    Ok(BudgetLenResolution::FixedConst(min_len))
                }
                Type::ArrayU64 { .. } => Err(SpecError::InvalidDomain {
                    span: arr.span,
                    message: format!(
                        "machine budget 'len({})' requires a fixed-size state array",
                        arr.node
                    ),
                }),
                other => Err(SpecError::Type {
                    span: arr.span,
                    message: format!(
                        "budget 'len({})' requires Array<U64>, found {other}",
                        arr.node
                    ),
                }),
            }
        }
        BudgetLenPolicy::Compose => Err(SpecError::InvalidDomain {
            span: arr.span,
            message: format!(
                "compose step budget cannot reference 'len({})'; use a constant step bound",
                arr.node
            ),
        }),
    }
}

fn add_linear_rational_u128(
    lin_num: &mut u128,
    lin_den: &mut u128,
    num: u128,
    den: u128,
    span: Span,
) -> Result<(), SpecError> {
    if num == 0 {
        return Ok(());
    }
    let a_num = lin_num
        .checked_mul(den)
        .ok_or_else(|| SpecError::InvalidDomain {
            span,
            message: "linear budget rational numerator overflow".to_string(),
        })?;
    let b_num = num
        .checked_mul(*lin_den)
        .ok_or_else(|| SpecError::InvalidDomain {
            span,
            message: "linear budget rational numerator overflow".to_string(),
        })?;
    let new_num = a_num
        .checked_add(b_num)
        .ok_or_else(|| SpecError::InvalidDomain {
            span,
            message: "linear budget rational numerator overflow".to_string(),
        })?;
    let new_den = lin_den
        .checked_mul(den)
        .ok_or_else(|| SpecError::InvalidDomain {
            span,
            message: "linear budget rational denominator overflow".to_string(),
        })?;
    let g = gcd_u128(new_num, new_den);
    *lin_num = new_num / g;
    *lin_den = new_den / g;
    Ok(())
}

fn validate_and_lower_budget_expr(
    expr: &BudgetExprAst,
    policy: &BudgetLenPolicy<'_>,
) -> Result<BudgetExpr, SpecError> {
    let mut lin_num: u128 = 0;
    let mut lin_den: u128 = 1;
    let mut log_mul: u64 = 0;
    let mut quad_mul: u64 = 0;
    let mut const_val: u64 = 0;

    for term in &expr.terms {
        match &term.node {
            BudgetTerm::Linear { num, den, array } => {
                if *den == 0 {
                    return Err(SpecError::InvalidDomain {
                        span: term.span,
                        message: "budget denominator must be at least 1".to_string(),
                    });
                }
                match resolve_budget_array_ident(array, policy)? {
                    BudgetLenResolution::PrimaryN => {
                        add_linear_rational_u128(
                            &mut lin_num,
                            &mut lin_den,
                            *num as u128,
                            *den as u128,
                            term.span,
                        )?;
                    }
                    BudgetLenResolution::FixedConst(fixed_len) => {
                        let prod = (*num as u128)
                            .checked_mul(fixed_len as u128)
                            .ok_or_else(|| SpecError::InvalidDomain {
                                span: term.span,
                                message: "fixed-length linear budget term overflow".to_string(),
                            })?;
                        let folded_u128 = ceil_div_u128_exact(prod, *den as u128);
                        let folded =
                            u64::try_from(folded_u128).map_err(|_| SpecError::InvalidDomain {
                                span: term.span,
                                message: "fixed-length linear budget term exceeds U64".to_string(),
                            })?;
                        const_val = const_val.checked_add(folded).ok_or_else(|| {
                            SpecError::InvalidDomain {
                                span: term.span,
                                message: "constant budget term overflow".to_string(),
                            }
                        })?;
                    }
                }
            }
            BudgetTerm::Quadratic {
                coeff,
                array1,
                array2,
            } => {
                let r1 = resolve_budget_array_ident(array1, policy)?;
                let r2 = resolve_budget_array_ident(array2, policy)?;
                match (r1, r2) {
                    (BudgetLenResolution::PrimaryN, BudgetLenResolution::PrimaryN) => {
                        quad_mul = quad_mul.checked_add(*coeff).ok_or_else(|| {
                            SpecError::InvalidDomain {
                                span: term.span,
                                message: "quadratic budget coefficient overflow".to_string(),
                            }
                        })?;
                    }
                    (BudgetLenResolution::FixedConst(c1), BudgetLenResolution::FixedConst(c2)) => {
                        let prod = (*coeff as u128)
                            .checked_mul(c1 as u128)
                            .and_then(|v| v.checked_mul(c2 as u128))
                            .ok_or_else(|| SpecError::InvalidDomain {
                                span: term.span,
                                message: "fixed-length quadratic budget term overflow".to_string(),
                            })?;
                        let folded = u64::try_from(prod).map_err(|_| SpecError::InvalidDomain {
                            span: term.span,
                            message: "fixed-length quadratic budget term exceeds U64".to_string(),
                        })?;
                        const_val = const_val.checked_add(folded).ok_or_else(|| {
                            SpecError::InvalidDomain {
                                span: term.span,
                                message: "constant budget term overflow".to_string(),
                            }
                        })?;
                    }
                    (BudgetLenResolution::PrimaryN, BudgetLenResolution::FixedConst(c))
                    | (BudgetLenResolution::FixedConst(c), BudgetLenResolution::PrimaryN) => {
                        let lin_c = (*coeff as u128)
                            .checked_mul(c as u128)
                            .ok_or_else(|| SpecError::InvalidDomain {
                                span: term.span,
                                message: "mixed quadratic budget term overflow".to_string(),
                            })?;
                        add_linear_rational_u128(&mut lin_num, &mut lin_den, lin_c, 1, term.span)?;
                    }
                }
            }
            BudgetTerm::Log2 { coeff, array } => match resolve_budget_array_ident(array, policy)? {
                BudgetLenResolution::PrimaryN => {
                    log_mul = log_mul.checked_add(*coeff).ok_or_else(|| {
                        SpecError::InvalidDomain {
                            span: term.span,
                            message: "logarithmic budget coefficient overflow".to_string(),
                        }
                    })?;
                }
                BudgetLenResolution::FixedConst(fixed_len) => {
                    let folded = (*coeff)
                        .checked_mul(nat_log2(fixed_len))
                        .ok_or_else(|| SpecError::InvalidDomain {
                            span: term.span,
                            message: "fixed-length logarithmic budget term overflow".to_string(),
                        })?;
                    const_val = const_val.checked_add(folded).ok_or_else(|| {
                        SpecError::InvalidDomain {
                            span: term.span,
                            message: "constant budget term overflow".to_string(),
                        }
                    })?;
                }
            },
            BudgetTerm::Const(c) => {
                const_val = const_val.checked_add(*c).ok_or_else(|| {
                    SpecError::InvalidDomain {
                        span: term.span,
                        message: "constant budget term overflow".to_string(),
                    }
                })?;
            }
        }
    }

    if lin_num > u64::MAX as u128 || lin_den > u64::MAX as u128 {
        return Err(SpecError::InvalidDomain {
            span: expr.span,
            message: "normalized rational budget coefficient exceeds U64".to_string(),
        });
    }

    Ok(BudgetExpr {
        lin_num: lin_num as u64,
        lin_den: lin_den as u64,
        log_mul,
        quad_mul,
        const_val,
    }
    .normalize())
}

// ---------------------------------------------------------------------------
// Pure specification checking & direct lowering
// ---------------------------------------------------------------------------

fn check_pure_spec(
    spec: &PureSpec,
    deploy: Option<&DeployBlock>,
) -> Result<CheckOutput, SpecError> {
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
            message: format!("pure spec '{}' may declare at most one 'tie' clause", spec.name.node),
        });
    }

    let empty_params = HashMap::new();
    let mut env = Env::new(ExprMode::Pure {
        output_allowed: false,
    });

    let mut input_arrays: Vec<PureArrayMeta> = Vec::new();
    let mut array_bounds: Vec<(u64, u64)> = Vec::new();
    let mut array_index_map: HashMap<String, usize> = HashMap::new();
    let mut scalar_names: Vec<String> = Vec::new();
    let mut scalar_index_map: HashMap<String, (usize, Type)> = HashMap::new();
    let mut total_max_array_words: u64 = 0;

    for inp in &spec.inputs {
        let ty = resolve_type(&inp.ty, &empty_params)?;
        match ty {
            Type::ArrayU64 { min_len, max_len } => {
                total_max_array_words = total_max_array_words
                    .checked_add(max_len)
                    .ok_or_else(|| SpecError::InvalidDomain {
                        span: inp.ty.span,
                        message: "total input array length overflows U64".to_string(),
                    })?;
                if total_max_array_words > MAX_ARRAY_LEN {
                    return Err(SpecError::InvalidDomain {
                        span: inp.ty.span,
                        message: format!(
                            "sum of input array max lengths ({total_max_array_words}) exceeds ABI limit ({MAX_ARRAY_LEN})"
                        ),
                    });
                }
                let arr_idx = input_arrays.len();
                array_index_map.insert(inp.name.node.clone(), arr_idx);
                array_bounds.push((min_len, max_len));
                input_arrays.push(PureArrayMeta {
                    name: inp.name.node.clone(),
                    min_len,
                    max_len,
                });
            }
            Type::U64 | Type::Bool => {
                let s_idx = scalar_names.len();
                scalar_index_map.insert(inp.name.node.clone(), (s_idx, ty));
                scalar_names.push(inp.name.node.clone());
            }
            other => {
                return Err(SpecError::Type {
                    span: inp.ty.span,
                    message: format!(
                        "pure input '{}' cannot have type {other}; expected U64, Bool, or Array<U64>[min..max]",
                        inp.name.node
                    ),
                });
            }
        }
        env.insert_var(&inp.name, ty)?;
    }

    if input_arrays.len() + scalar_names.len() > MAX_PURE_ABI_ARGS {
        return Err(SpecError::InvalidDomain {
            span: spec.span,
            message: format!(
                "pure spec '{}' has {} inputs (arrays + scalars), exceeding ABI register limit ({MAX_PURE_ABI_ARGS})",
                spec.name.node,
                input_arrays.len() + scalar_names.len()
            ),
        });
    }

    let out_decl = &spec.outputs[0];
    let out_ty = resolve_type(&out_decl.ty, &empty_params)?;
    let (out_words, out_is_array) = match out_ty {
        Type::U64 | Type::Bool => (1usize, false),
        Type::ArrayU64 { min_len, max_len } => {
            if min_len != max_len {
                return Err(SpecError::InvalidDomain {
                    span: out_decl.ty.span,
                    message: format!(
                        "pure array output '{}' must have fixed size [N], found [{min_len}..{max_len}]",
                        out_decl.name.node
                    ),
                });
            }
            (min_len as usize, true)
        }
        other => {
            return Err(SpecError::Type {
                span: out_decl.ty.span,
                message: format!(
                    "pure output '{}' cannot have type {other}; expected U64, Bool, or fixed-size Array<U64>[N]",
                    out_decl.name.node
                ),
            });
        }
    };

    let tie = spec
        .ties
        .first()
        .map_or(TiePolicy::Any, |t| TiePolicy::from(t.node));
    if out_is_array && tie != TiePolicy::Any {
        return Err(SpecError::InvalidDomain {
            span: spec.ties[0].span,
            message: "array outputs only support 'tie any' (or no tie clause)".to_string(),
        });
    }

    // Typecheck requires BEFORE inserting output into env (requires may only mention inputs).
    for req in &spec.requires {
        let ty = check_expr(req, &mut env)?;
        if ty != Type::Bool {
            return Err(SpecError::Type {
                span: req.span,
                message: format!("'require' clause must have type Bool, found {ty}"),
            });
        }
    }
    check_guard_conjunction(&spec.requires, &env, "require", false)?;

    // Register output for ensures.
    env.mode = ExprMode::Pure {
        output_allowed: true,
    };
    env.output_name = Some(out_decl.name.node.clone());
    env.insert_var(&out_decl.name, out_ty)?;

    for ens in &spec.ensures {
        let ty = check_expr(ens, &mut env)?;
        if ty != Type::Bool {
            return Err(SpecError::Type {
                span: ens.span,
                message: format!("'ensure' clause must have type Bool, found {ty}"),
            });
        }
    }
    check_guard_conjunction(&spec.ensures, &env, "ensure", true)?;

    let equal_to_primary = input_arrays
        .first()
        .map(|primary| collect_equal_to_primary(&spec.requires, &primary.name))
        .unwrap_or_default();
    let budget_policy = BudgetLenPolicy::Pure {
        input_arrays: &input_arrays,
        scalars: &scalar_index_map,
        output_name: &out_decl.name.node,
        equal_to_primary,
    };
    let min_n = array_bounds.first().map_or(1, |&(min_len, _)| min_len);
    let budgets = resolve_budgets(
        &spec.name.node,
        &spec.budgets,
        deploy,
        &budget_policy,
        min_n,
        false,
        DEFAULT_PURE_BUDGET,
    )?;

    // Direct open-world AST lowering into Wrela.Semantics.PureSpecDef.
    let lower_ctx = LowerCtx::Pure {
        arrays: &array_index_map,
        scalars: &scalar_index_map,
        output_name: &out_decl.name.node,
        output_type: out_ty,
        out_words,
    };

    let mut lowered_requires = Vec::new();
    // Implicit 0/1 domain constraint for Bool scalar inputs.
    for (s_idx, name) in scalar_names.iter().enumerate() {
        if let Some(&(_, Type::Bool)) = scalar_index_map.get(name) {
            lowered_requires.push(WPred::Cmp {
                op: CmpOp::Le,
                lhs: Box::new(WExpr::Scalar(s_idx)),
                rhs: Box::new(WExpr::Lit(1)),
            });
        }
    }
    let mut bvars = Vec::new();
    for req in &spec.requires {
        lowered_requires.push(lower_pred(&req.node, &lower_ctx, &mut bvars));
    }

    let mut lowered_ensures = Vec::new();
    if out_ty == Type::Bool {
        lowered_ensures.push(WPred::Cmp {
            op: CmpOp::Le,
            lhs: Box::new(WExpr::OutWord(0)),
            rhs: Box::new(WExpr::Lit(1)),
        });
    }
    for ens in &spec.ensures {
        lowered_ensures.push(lower_pred(&ens.node, &lower_ctx, &mut bvars));
    }

    let lowered = LoweredSpec::Pure(LoweredPureSpec {
        name: spec.name.node.clone(),
        array_bounds,
        input_arrays,
        scalar_count: scalar_names.len(),
        scalar_names,
        output_name: out_decl.name.node.clone(),
        output_type: out_ty,
        out_words,
        out_is_array,
        requires: lowered_requires,
        ensures: lowered_ensures,
        tie,
        budget: budgets.steps,
    });

    Ok(CheckOutput {
        spec_name: spec.name.node.clone(),
        lowered,
        explicit_step_budget: budgets.explicit_steps,
        explicit_effect_budget: None,
        effective_max_hops: None,
    })
}

// ---------------------------------------------------------------------------
// Machine specification checking & direct lowering
// ---------------------------------------------------------------------------

struct CheckedMachineInternal {
    lowered: LoweredMachineSpec,
    params: HashMap<String, u64>,
    effect_param_types: Vec<Vec<Type>>,
    handler_param_types: Vec<Vec<Type>>,
    explicit_steps: Option<BudgetExprAst>,
    explicit_effects: Option<u64>,
}

fn check_machine_spec(
    spec: &MachineSpec,
    deploy: Option<&DeployBlock>,
) -> Result<CheckOutput, SpecError> {
    let checked = check_machine_internal(spec, deploy)?;
    Ok(CheckOutput {
        spec_name: spec.name.node.clone(),
        lowered: LoweredSpec::Machine(checked.lowered),
        explicit_step_budget: checked.explicit_steps,
        explicit_effect_budget: checked.explicit_effects,
        effective_max_hops: None,
    })
}

fn check_machine_internal(
    spec: &MachineSpec,
    deploy: Option<&DeployBlock>,
) -> Result<CheckedMachineInternal, SpecError> {
    if spec.handlers.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: spec.span,
            message: format!(
                "machine '{}' must declare at least one 'on' handler",
                spec.name.node
            ),
        });
    }

    let mut env = Env::new(ExprMode::Machine);
    for p in &spec.params {
        env.insert_var(&p.name, Type::U64)?;
        env.consts.insert(p.name.node.clone(), p.value);
    }

    // Parameter-only environment for evaluating state initializers.
    let mut param_only_env = Env::new(ExprMode::Machine);
    param_only_env.vars = env.vars.clone();
    param_only_env.consts = env.consts.clone();

    let mut fields: Vec<StateFieldMeta> = Vec::new();
    let mut field_map: HashMap<String, (usize, Type)> = HashMap::new();
    let mut state_word_offset: usize = 0;

    for st in &spec.states {
        let ty = resolve_type(&st.ty, &env.consts)?;
        let word_count = match ty {
            Type::U64 | Type::Bool | Type::Bitset { .. } => 1usize,
            Type::ArrayU64 { min_len, max_len } => {
                if min_len != max_len {
                    return Err(SpecError::InvalidDomain {
                        span: st.ty.span,
                        message: format!(
                            "state array '{}' must have fixed size [N], found [{min_len}..{max_len}]",
                            st.name.node
                        ),
                    });
                }
                min_len as usize
            }
            Type::Unit => {
                return Err(SpecError::Type {
                    span: st.ty.span,
                    message: format!("state variable '{}' cannot have type Unit", st.name.node),
                });
            }
        };

        let (init_words, has_explicit_init) = if let Some(ref init_expr) = st.init {
            let init_ty = match ty {
                Type::ArrayU64 { .. } => {
                    check_assignable_expr(init_expr, Type::U64, &mut param_only_env)?;
                    Type::U64
                }
                other => {
                    check_assignable_expr(init_expr, other, &mut param_only_env)?;
                    other
                }
            };
            let word = match init_ty {
                Type::Bool => {
                    let b = eval_const_bool(&init_expr.node, &param_only_env).ok_or_else(|| {
                        SpecError::InvalidDomain {
                            span: init_expr.span,
                            message: format!(
                                "state '{}' initializer must be a compile-time constant",
                                st.name.node
                            ),
                        }
                    })?;
                    u64::from(b)
                }
                _ => {
                    let v = eval_const_u64(&init_expr.node, &param_only_env).ok_or_else(|| {
                        SpecError::InvalidDomain {
                            span: init_expr.span,
                            message: format!(
                                "state '{}' initializer must be a compile-time constant",
                                st.name.node
                            ),
                        }
                    })?;
                    if let Type::Bitset { width } = ty
                        && width < 64
                        && (v >> width) != 0
                    {
                        return Err(SpecError::InvalidDomain {
                            span: init_expr.span,
                            message: format!(
                                "initial bitset value 0x{v:x} for '{}' sets bits >= width {width}",
                                st.name.node
                            ),
                        });
                    }
                    v
                }
            };
            (vec![word; word_count], true)
        } else {
            (vec![0u64; word_count], false)
        };

        let field_idx = fields.len();
        env.insert_var(&st.name, ty)?;
        env.state_names.insert(st.name.node.clone(), (field_idx, ty));
        field_map.insert(st.name.node.clone(), (field_idx, ty));

        fields.push(StateFieldMeta {
            name: st.name.node.clone(),
            durability: st.durability,
            offset: state_word_offset,
            word_count,
            ty,
            init_words,
            has_explicit_init,
        });
        state_word_offset = state_word_offset.saturating_add(word_count);
    }

    if state_word_offset as u64 > MAX_ARRAY_LEN {
        return Err(SpecError::InvalidDomain {
            span: spec.span,
            message: format!(
                "machine '{}' total state size ({state_word_offset} words) exceeds ABI limit ({MAX_ARRAY_LEN})",
                spec.name.node
            ),
        });
    }

    // Check effect declarations.
    let mut effects: Vec<EffectMeta> = Vec::new();
    let mut effect_map: HashMap<String, (u64, Vec<Type>)> = HashMap::new();
    let mut effect_param_types: Vec<Vec<Type>> = Vec::new();
    for eff in &spec.effects {
        if effect_map.contains_key(&eff.name.node) {
            return Err(SpecError::DuplicateIdent {
                span: eff.name.span,
                name: eff.name.node.clone(),
            });
        }
        if eff.params.len() > MAX_EFFECT_ARGS {
            return Err(SpecError::InvalidDomain {
                span: eff.span,
                message: format!(
                    "effect '{}' declares {} parameters, exceeding ABI limit ({MAX_EFFECT_ARGS})",
                    eff.name.node,
                    eff.params.len()
                ),
            });
        }
        let mut seen_p = HashSet::new();
        let mut p_types = Vec::new();
        let mut p_names = Vec::new();
        for p in &eff.params {
            if !seen_p.insert(p.name.node.as_str()) {
                return Err(SpecError::DuplicateIdent {
                    span: p.name.span,
                    name: p.name.node.clone(),
                });
            }
            let p_ty = resolve_type(&p.ty, &env.consts)?;
            if !matches!(p_ty, Type::U64 | Type::Bool) {
                return Err(SpecError::Type {
                    span: p.ty.span,
                    message: format!(
                        "effect '{}' parameter '{}' must have type U64 or Bool, found {p_ty}",
                        eff.name.node, p.name.node
                    ),
                });
            }
            p_types.push(p_ty);
            p_names.push(p.name.node.clone());
        }
        let tag = effects.len() as u64;
        effect_map.insert(eff.name.node.clone(), (tag, p_types.clone()));
        effect_param_types.push(p_types);
        effects.push(EffectMeta {
            name: eff.name.node.clone(),
            tag,
            arity: eff.params.len(),
            param_names: p_names,
        });
    }

    // Check invariants.
    for inv in &spec.invariants {
        let ty = check_expr(inv, &mut env)?;
        if ty != Type::Bool {
            return Err(SpecError::Type {
                span: inv.span,
                message: format!("'invariant' must have type Bool, found {ty}"),
            });
        }
    }
    check_guard_conjunction(&spec.invariants, &env, "invariant", false)?;

    // Resolve budgets first so we know explicit `max_effects` if declared.
    let budget_policy = BudgetLenPolicy::Machine { env: &env };
    let budgets = resolve_budgets(
        &spec.name.node,
        &spec.budgets,
        deploy,
        &budget_policy,
        state_word_offset as u64,
        true,
        DEFAULT_MACHINE_BUDGET,
    )?;

    // Check and lower handlers.
    let mut seen_handlers: HashSet<&str> = HashSet::new();
    let mut lowered_handlers: Vec<LoweredHandlerDef> = Vec::new();
    let mut handler_metas: Vec<HandlerMeta> = Vec::new();
    let mut handler_param_types: Vec<Vec<Type>> = Vec::new();
    let mut max_observed_emits: u64 = 0;

    for (cmd_idx, h) in spec.handlers.iter().enumerate() {
        if !seen_handlers.insert(h.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: h.name.span,
                name: h.name.node.clone(),
            });
        }
        let (lowered_h, p_types) = check_and_lower_handler(
            h,
            cmd_idx as u64,
            &env,
            &field_map,
            &effect_map,
        )?;
        let emit_count = lowered_h.emits.len() as u64;
        if emit_count > MAX_EFFECTS {
            return Err(SpecError::InvalidDomain {
                span: h.span,
                message: format!(
                    "handler '{}' emits {emit_count} effects, exceeding ABI limit ({MAX_EFFECTS})",
                    h.name.node
                ),
            });
        }
        if let Some(limit) = budgets.explicit_effects
            && emit_count > limit
        {
            return Err(SpecError::InvalidDomain {
                span: h.span,
                message: format!(
                    "handler '{}' emits {emit_count} effects, exceeding 'budget effects <= {limit}'",
                    h.name.node
                ),
            });
        }
        max_observed_emits = max_observed_emits.max(emit_count);
        handler_metas.push(HandlerMeta {
            name: lowered_h.name.clone(),
            cmd_id: lowered_h.cmd_id,
            arg_count: lowered_h.arg_count,
            arg_names: lowered_h.arg_names.clone(),
            ok_type: lowered_h.ok_type,
        });
        handler_param_types.push(p_types);
        lowered_handlers.push(lowered_h);
    }

    let max_effects = budgets.explicit_effects.unwrap_or(max_observed_emits);

    // Lower invariants (plus implicit Bitset<W> upper-bit invariants for W < 64 and Bool <= 1).
    let inv_ctx = LowerCtx::Machine {
        consts: &env.consts,
        fields: &field_map,
        scalars: &HashMap::new(),
    };
    let mut lowered_invariants = Vec::new();
    for (field_idx, field) in fields.iter().enumerate() {
        match field.ty {
            Type::Bitset { width } if width < 64 => {
                lowered_invariants.push(WPred::ForallR {
                    lo: Box::new(WExpr::Lit(width)),
                    hi: Box::new(WExpr::Lit(64)),
                    body: Box::new(WPred::Cmp {
                        op: CmpOp::Eq,
                        lhs: Box::new(WExpr::Bit {
                            word: Box::new(WExpr::State {
                                field_idx,
                                idx: Box::new(WExpr::Lit(0)),
                            }),
                            bit_idx: Box::new(WExpr::BVar(0)),
                        }),
                        rhs: Box::new(WExpr::Lit(0)),
                    }),
                });
            }
            Type::Bool => {
                lowered_invariants.push(WPred::Cmp {
                    op: CmpOp::Le,
                    lhs: Box::new(WExpr::State {
                        field_idx,
                        idx: Box::new(WExpr::Lit(0)),
                    }),
                    rhs: Box::new(WExpr::Lit(1)),
                });
            }
            _ => {}
        }
    }
    let mut bvars = Vec::new();
    for inv in &spec.invariants {
        lowered_invariants.push(lower_pred(&inv.node, &inv_ctx, &mut bvars));
    }

    Ok(CheckedMachineInternal {
        lowered: LoweredMachineSpec {
            name: spec.name.node.clone(),
            fields,
            state_word_count: state_word_offset,
            invariants: lowered_invariants,
            effects,
            handlers: lowered_handlers,
            handler_metas,
            max_effects,
            budget: budgets.steps,
        },
        params: env.consts,
        effect_param_types,
        handler_param_types,
        explicit_steps: budgets.explicit_steps,
        explicit_effects: budgets.explicit_effects,
    })
}

fn check_and_lower_handler(
    handler: &OnHandler,
    cmd_id: u64,
    base_env: &Env,
    field_map: &HashMap<String, (usize, Type)>,
    effect_map: &HashMap<String, (u64, Vec<Type>)>,
) -> Result<(LoweredHandlerDef, Vec<Type>), SpecError> {
    if handler.params.len() > MAX_HANDLER_ARGS {
        return Err(SpecError::InvalidDomain {
            span: handler.span,
            message: format!(
                "handler '{}' declares {} parameters, exceeding ABI limit ({MAX_HANDLER_ARGS})",
                handler.name.node,
                handler.params.len()
            ),
        });
    }

    let ok_ty = resolve_type(&handler.ok_type, &base_env.consts)?;
    if !matches!(ok_ty, Type::U64 | Type::Bool | Type::Unit) {
        return Err(SpecError::Type {
            span: handler.ok_type.span,
            message: format!(
                "handler '{}' Ok return type must be U64, Bool, or Unit, found {ok_ty}",
                handler.name.node
            ),
        });
    }

    let mut env = Env {
        mode: ExprMode::Machine,
        vars: base_env.vars.clone(),
        consts: base_env.consts.clone(),
        state_names: base_env.state_names.clone(),
        output_name: None,
        children: HashMap::new(),
        depth: 0,
    };

    let mut scalar_map: HashMap<String, (usize, Type)> = HashMap::new();
    let mut param_names = Vec::new();
    let mut param_types = Vec::new();
    for (idx, p) in handler.params.iter().enumerate() {
        let ty = resolve_type(&p.ty, &env.consts)?;
        if !matches!(ty, Type::U64 | Type::Bool) {
            return Err(SpecError::Type {
                span: p.ty.span,
                message: format!(
                    "handler '{}' parameter '{}' must have type U64 or Bool, found {ty}",
                    handler.name.node, p.name.node
                ),
            });
        }
        env.insert_var(&p.name, ty)?;
        scalar_map.insert(p.name.node.clone(), (idx, ty));
        param_names.push(p.name.node.clone());
        param_types.push(ty);
    }

    let lower_ctx = LowerCtx::Machine {
        consts: &base_env.consts,
        fields: field_map,
        scalars: &scalar_map,
    };

    let mut pre_requires_ast: Vec<Spanned<Expr>> = Vec::new();
    let mut post_requires_ast: Vec<Spanned<Expr>> = Vec::new();
    let mut lowered_pre_reqs: Vec<WPred> = Vec::new();
    // Implicit 0/1 domain constraint for Bool handler parameters.
    for (idx, &ty) in param_types.iter().enumerate() {
        if ty == Type::Bool {
            lowered_pre_reqs.push(WPred::Cmp {
                op: CmpOp::Le,
                lhs: Box::new(WExpr::Scalar(idx)),
                rhs: Box::new(WExpr::Lit(1)),
            });
        }
    }
    let mut lowered_pick: Option<LoweredPickDef> = None;
    let mut lowered_post_reqs: Vec<WPred> = Vec::new();
    let mut lowered_updates: Vec<LoweredStateUpdate> = Vec::new();
    let mut lowered_emits: Vec<LoweredEmitDef> = Vec::new();
    let mut lowered_reply: Option<WExpr> = None;

    let mut seen_next = false;
    let mut seen_emit = false;
    let mut seen_reply = false;
    let mut bvars: Vec<(String, Type)> = Vec::new();

    for stmt in &handler.body {
        if seen_reply && !matches!(stmt, HandlerStmt::Label(_)) {
            let span = stmt_span(stmt);
            return Err(SpecError::Parse {
                span,
                message: format!(
                    "handler '{}' must have 'reply' as its final semantic statement",
                    handler.name.node
                ),
            });
        }

        match stmt {
            HandlerStmt::Require(expr) => {
                if seen_next || seen_emit {
                    return Err(SpecError::Parse {
                        span: expr.span,
                        message: format!(
                            "'require' in handler '{}' must precede 'next' and 'emit' statements",
                            handler.name.node
                        ),
                    });
                }
                let ty = check_expr(expr, &mut env)?;
                if ty != Type::Bool {
                    return Err(SpecError::Type {
                        span: expr.span,
                        message: format!("'require' guard must have type Bool, found {ty}"),
                    });
                }
                let pred = lower_pred(&expr.node, &lower_ctx, &mut bvars);
                if lowered_pick.is_none() {
                    pre_requires_ast.push(expr.clone());
                    lowered_pre_reqs.push(pred);
                } else {
                    post_requires_ast.push(expr.clone());
                    lowered_post_reqs.push(pred);
                }
            }
            HandlerStmt::Pick {
                var,
                lo,
                hi,
                pred,
                tie,
                span,
            } => {
                if seen_next || seen_emit {
                    return Err(SpecError::Parse {
                        span: *span,
                        message: format!(
                            "'pick' in handler '{}' must precede 'next' and 'emit' statements",
                            handler.name.node
                        ),
                    });
                }
                if lowered_pick.is_some() {
                    return Err(SpecError::Parse {
                        span: *span,
                        message: format!(
                            "handler '{}' may declare at most one 'pick' statement",
                            handler.name.node
                        ),
                    });
                }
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

                let lo_w = lower_expr(&lo.node, &lower_ctx, &mut bvars);
                let hi_w = lower_expr(&hi.node, &lower_ctx, &mut bvars);

                env.insert_var(var, Type::U64)?;
                bvars.push((var.node.clone(), Type::U64));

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

                let pred_w = lower_pred(&pred.node, &lower_ctx, &mut bvars);
                let tie_policy = tie.map_or(TiePolicy::Any, TiePolicy::from);
                lowered_pick = Some(LoweredPickDef {
                    lo: lo_w,
                    hi: hi_w,
                    pred: pred_w,
                    tie: tie_policy,
                });
            }
            HandlerStmt::Next {
                target,
                value,
                span,
            } => {
                if seen_emit {
                    return Err(SpecError::Parse {
                        span: *span,
                        message: format!(
                            "'next' in handler '{}' must precede 'emit' statements",
                            handler.name.node
                        ),
                    });
                }
                seen_next = true;
                match target {
                    LValue::Var(name) => {
                        let Some(&(field_idx, state_ty)) = env.state_names.get(&name.node) else {
                            return Err(SpecError::UnboundIdent {
                                span: name.span,
                                name: name.node.clone(),
                            });
                        };
                        if matches!(state_ty, Type::ArrayU64 { .. }) {
                            return Err(SpecError::Type {
                                span: name.span,
                                message: format!(
                                    "array state '{}' must be updated by element index (e.g. '{}[i] = ...')",
                                    name.node, name.node
                                ),
                            });
                        }
                        check_assignable_expr(value, state_ty, &mut env)?;
                        let val_w = if state_ty == Type::Bool {
                            WExpr::Ite {
                                cond: Box::new(lower_pred(&value.node, &lower_ctx, &mut bvars)),
                                then_expr: Box::new(WExpr::Lit(1)),
                                else_expr: Box::new(WExpr::Lit(0)),
                            }
                        } else {
                            lower_expr(&value.node, &lower_ctx, &mut bvars)
                        };
                        lowered_updates.push(LoweredStateUpdate {
                            field_idx,
                            elem_idx: WExpr::Lit(0),
                            value: val_w,
                        });
                    }
                    LValue::Index {
                        array,
                        index,
                        span,
                    } => {
                        let Some(&(field_idx, state_ty)) = env.state_names.get(&array.node) else {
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
                        let idx_w = lower_expr(&index.node, &lower_ctx, &mut bvars);
                        let val_w = lower_expr(&value.node, &lower_ctx, &mut bvars);
                        lowered_updates.push(LoweredStateUpdate {
                            field_idx,
                            elem_idx: idx_w,
                            value: val_w,
                        });
                    }
                }
            }
            HandlerStmt::Emit { port, args, span } => {
                seen_emit = true;
                let Some((tag, expected_types)) = effect_map.get(&port.node) else {
                    return Err(SpecError::UnboundIdent {
                        span: port.span,
                        name: port.node.clone(),
                    });
                };
                if args.len() != expected_types.len() {
                    return Err(SpecError::Type {
                        span: *span,
                        message: format!(
                            "effect '{}' expects {} argument(s), found {}",
                            port.node,
                            expected_types.len(),
                            args.len()
                        ),
                    });
                }
                let mut lowered_args = Vec::with_capacity(args.len());
                for (arg_expr, &expected_ty) in args.iter().zip(expected_types.iter()) {
                    check_assignable_expr(arg_expr, expected_ty, &mut env)?;
                    let w = if expected_ty == Type::Bool {
                        WExpr::Ite {
                            cond: Box::new(lower_pred(&arg_expr.node, &lower_ctx, &mut bvars)),
                            then_expr: Box::new(WExpr::Lit(1)),
                            else_expr: Box::new(WExpr::Lit(0)),
                        }
                    } else {
                        lower_expr(&arg_expr.node, &lower_ctx, &mut bvars)
                    };
                    lowered_args.push(w);
                }
                lowered_emits.push(LoweredEmitDef {
                    tag: *tag,
                    args: lowered_args,
                });
            }
            HandlerStmt::Reply { kind, span } => {
                seen_reply = true;
                match kind {
                    ReplyKind::Ok(expr) => {
                        check_assignable_expr(expr, ok_ty, &mut env)?;
                        let reply_w = match ok_ty {
                            Type::Unit => WExpr::Lit(0),
                            Type::Bool => WExpr::Ite {
                                cond: Box::new(lower_pred(&expr.node, &lower_ctx, &mut bvars)),
                                then_expr: Box::new(WExpr::Lit(1)),
                                else_expr: Box::new(WExpr::Lit(0)),
                            },
                            _ => lower_expr(&expr.node, &lower_ctx, &mut bvars),
                        };
                        lowered_reply = Some(reply_w);
                    }
                    ReplyKind::Reject => {
                        return Err(SpecError::DeadGuard {
                            span: *span,
                            message: format!(
                                "handler '{}' unconditionally replies 'reject' and can never accept",
                                handler.name.node
                            ),
                        });
                    }
                }
            }
            HandlerStmt::Label(_) => {}
        }
    }

    let Some(reply_expr) = lowered_reply else {
        return Err(SpecError::MissingReply {
            span: handler.span,
            handler: handler.name.node.clone(),
        });
    };

    // Dead-guard checks across all requires.
    let mut all_reqs = pre_requires_ast;
    all_reqs.extend(post_requires_ast);
    check_guard_conjunction(&all_reqs, &env, "require", false)?;

    Ok((
        LoweredHandlerDef {
            name: handler.name.node.clone(),
            cmd_id,
            arg_count: handler.params.len(),
            arg_names: param_names,
            ok_type: ok_ty,
            requires: lowered_pre_reqs,
            pick: lowered_pick,
            post_reqs: lowered_post_reqs,
            updates: lowered_updates,
            emits: lowered_emits,
            reply: reply_expr,
        },
        param_types,
    ))
}

fn stmt_span(stmt: &HandlerStmt) -> Span {
    match stmt {
        HandlerStmt::Require(e) => e.span,
        HandlerStmt::Pick { span, .. }
        | HandlerStmt::Next { span, .. }
        | HandlerStmt::Emit { span, .. }
        | HandlerStmt::Reply { span, .. } => *span,
        HandlerStmt::Label(s) => s.span,
    }
}

// ---------------------------------------------------------------------------
// Compose specification checking & direct lowering
// ---------------------------------------------------------------------------

fn check_compose_spec(
    spec: &ComposeSpec,
    machines: &[&MachineSpec],
    deploy_map: &HashMap<&str, &DeployBlock>,
) -> Result<CheckOutput, SpecError> {
    if spec.uses.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: spec.span,
            message: format!(
                "compose '{}' must declare at least one 'use' child machine",
                spec.name.node
            ),
        });
    }
    if spec.exposed_handlers.is_empty() {
        return Err(SpecError::VacuousSpec {
            span: spec.span,
            message: format!(
                "compose '{}' must declare at least one 'expose on' handler",
                spec.name.node
            ),
        });
    }
    if spec.max_hops.len() > 1 {
        return Err(SpecError::Parse {
            span: spec.max_hops[1].span,
            message: format!(
                "compose '{}' may declare at most one 'max_hops' clause",
                spec.name.node
            ),
        });
    }

    let machine_by_name: HashMap<&str, &MachineSpec> = machines
        .iter()
        .map(|m| (m.name.node.as_str(), *m))
        .collect();

    let used_machine_names: HashSet<&str> = spec
        .uses
        .iter()
        .map(|u| u.machine.node.as_str())
        .collect();
    for m in machines {
        if !used_machine_names.contains(m.name.node.as_str()) {
            return Err(SpecError::InvalidComposition {
                span: m.span,
                message: format!(
                    "top-level machine '{}' is not referenced by compose '{}'",
                    m.name.node, spec.name.node
                ),
            });
        }
    }
    for (&target, &d) in deploy_map {
        if target != spec.name.node && !used_machine_names.contains(target) {
            return Err(SpecError::InvalidComposition {
                span: d.span,
                message: format!(
                    "deploy block '{target}' targets a machine not referenced by compose '{}'",
                    spec.name.node
                ),
            });
        }
    }

    // Check every referenced machine and instantiate children in `use` declaration order.
    let mut alias_to_idx: HashMap<String, usize> = HashMap::new();
    let mut child_aliases: Vec<String> = Vec::new();
    let mut child_machine_names: Vec<String> = Vec::new();
    let mut checked_children: Vec<CheckedMachineInternal> = Vec::new();
    let mut flattened_fields: Vec<StateFieldMeta> = Vec::new();
    let mut global_word_offset: usize = 0;
    let mut global_field_offset: usize = 0;
    let mut env = Env::new(ExprMode::Compose);

    for u in &spec.uses {
        if alias_to_idx.contains_key(&u.alias.node) {
            return Err(SpecError::DuplicateIdent {
                span: u.alias.span,
                name: u.alias.node.clone(),
            });
        }
        let Some(&mach_ast) = machine_by_name.get(u.machine.node.as_str()) else {
            return Err(SpecError::InvalidComposition {
                span: u.machine.span,
                message: format!(
                    "compose '{}' references unknown machine '{}'",
                    spec.name.node, u.machine.node
                ),
            });
        };
        let child_deploy = deploy_map.get(mach_ast.name.node.as_str()).copied();
        let checked_child = check_machine_internal(mach_ast, child_deploy)?;

        let mut child_field_map: HashMap<String, (usize, Type)> = HashMap::new();
        for (local_f_idx, f) in checked_child.lowered.fields.iter().enumerate() {
            let global_f_idx = global_field_offset + local_f_idx;
            child_field_map.insert(f.name.clone(), (global_f_idx, f.ty));
            flattened_fields.push(StateFieldMeta {
                name: format!("{}.{}", u.alias.node, f.name),
                durability: f.durability,
                offset: global_word_offset + f.offset,
                word_count: f.word_count,
                ty: f.ty,
                init_words: f.init_words.clone(),
                has_explicit_init: f.has_explicit_init,
            });
        }

        global_field_offset += checked_child.lowered.fields.len();
        global_word_offset = global_word_offset.saturating_add(checked_child.lowered.state_word_count);

        env.children.insert(
            u.alias.node.clone(),
            ChildEnvInfo {
                params: checked_child.params.clone(),
                fields: child_field_map,
            },
        );

        let child_idx = checked_children.len();
        alias_to_idx.insert(u.alias.node.clone(), child_idx);
        child_aliases.push(u.alias.node.clone());
        child_machine_names.push(u.machine.node.clone());
        checked_children.push(checked_child);
    }

    if global_word_offset as u64 > MAX_ARRAY_LEN {
        return Err(SpecError::InvalidDomain {
            span: spec.span,
            message: format!(
                "compose '{}' total product state size ({global_word_offset} words) exceeds ABI limit ({MAX_ARRAY_LEN})",
                spec.name.node
            ),
        });
    }

    // Validate routes.
    let mut routed_effects: HashSet<(usize, u64)> = HashSet::new();
    let mut lowered_routes: Vec<LoweredRouteEdge> = Vec::new();
    let mut route_adj: Vec<Vec<usize>> = vec![Vec::new(); checked_children.len()];

    for r in &spec.routes {
        let Some(&src_idx) = alias_to_idx.get(&r.src_alias.node) else {
            return Err(SpecError::InvalidComposition {
                span: r.src_alias.span,
                message: format!("route references unknown child alias '{}'", r.src_alias.node),
            });
        };
        let Some(&dst_idx) = alias_to_idx.get(&r.dst_alias.node) else {
            return Err(SpecError::InvalidComposition {
                span: r.dst_alias.span,
                message: format!("route references unknown child alias '{}'", r.dst_alias.node),
            });
        };

        let src_child = &checked_children[src_idx];
        let Some((eff_pos, src_eff_meta)) = src_child
            .lowered
            .effects
            .iter()
            .enumerate()
            .find(|(_, e)| e.name == r.src_effect.node)
        else {
            return Err(SpecError::InvalidComposition {
                span: r.src_effect.span,
                message: format!(
                    "child '{}' has no declared effect '{}'",
                    r.src_alias.node, r.src_effect.node
                ),
            });
        };

        if !routed_effects.insert((src_idx, src_eff_meta.tag)) {
            return Err(SpecError::InvalidComposition {
                span: r.span,
                message: format!(
                    "duplicate route for effect '{}.{}'",
                    r.src_alias.node, r.src_effect.node
                ),
            });
        }

        if r.src_params.len() != src_eff_meta.arity {
            return Err(SpecError::InvalidComposition {
                span: r.span,
                message: format!(
                    "route source '{}.{}' binds {} parameter(s), but effect declares {}",
                    r.src_alias.node,
                    r.src_effect.node,
                    r.src_params.len(),
                    src_eff_meta.arity
                ),
            });
        }

        let mut src_param_idx: HashMap<&str, usize> = HashMap::new();
        for (i, p) in r.src_params.iter().enumerate() {
            if src_param_idx.insert(p.node.as_str(), i).is_some() {
                return Err(SpecError::DuplicateIdent {
                    span: p.span,
                    name: p.node.clone(),
                });
            }
        }

        let dst_child = &checked_children[dst_idx];
        let Some((dst_h_pos, dst_handler)) = dst_child
            .lowered
            .handlers
            .iter()
            .enumerate()
            .find(|(_, h)| h.name == r.dst_handler.node)
        else {
            return Err(SpecError::InvalidComposition {
                span: r.dst_handler.span,
                message: format!(
                    "child '{}' has no declared handler '{}'",
                    r.dst_alias.node, r.dst_handler.node
                ),
            });
        };

        if r.dst_args.len() != dst_handler.arg_count {
            return Err(SpecError::InvalidComposition {
                span: r.span,
                message: format!(
                    "route target '{}.{}' expects {} argument(s), found {}",
                    r.dst_alias.node,
                    r.dst_handler.node,
                    dst_handler.arg_count,
                    r.dst_args.len()
                ),
            });
        }

        let mut arg_map = Vec::with_capacity(r.dst_args.len());
        for (k, arg) in r.dst_args.iter().enumerate() {
            let Some(&p_i) = src_param_idx.get(arg.node.as_str()) else {
                return Err(SpecError::UnboundIdent {
                    span: arg.span,
                    name: arg.node.clone(),
                });
            };
            let src_ty = src_child.effect_param_types[eff_pos][p_i];
            let dst_ty = dst_child.handler_param_types[dst_h_pos][k];
            if src_ty != dst_ty {
                return Err(SpecError::Type {
                    span: arg.span,
                    message: format!(
                        "route argument '{}' has type {src_ty}, expected {dst_ty} for '{}.{}'",
                        arg.node, r.dst_alias.node, r.dst_handler.node
                    ),
                });
            }
            arg_map.push(p_i);
        }

        route_adj[src_idx].push(dst_idx);
        lowered_routes.push(LoweredRouteEdge {
            src_child: src_idx,
            src_eff_tag: src_eff_meta.tag,
            dst_child: dst_idx,
            dst_cmd_id: dst_handler.cmd_id,
            arg_map,
        });
    }

    // Validate exposed handlers.
    let mut seen_exposed_handlers: HashSet<&str> = HashSet::new();
    let mut lowered_exposed_handlers: Vec<LoweredExposedHandler> = Vec::new();
    let mut handler_metas: Vec<HandlerMeta> = Vec::new();
    let empty_params = HashMap::new();

    for (cmd_idx, eh) in spec.exposed_handlers.iter().enumerate() {
        if !seen_exposed_handlers.insert(eh.name.node.as_str()) {
            return Err(SpecError::DuplicateIdent {
                span: eh.name.span,
                name: eh.name.node.clone(),
            });
        }
        if eh.params.len() > MAX_HANDLER_ARGS {
            return Err(SpecError::InvalidDomain {
                span: eh.span,
                message: format!(
                    "exposed handler '{}' declares {} parameters, exceeding ABI limit ({MAX_HANDLER_ARGS})",
                    eh.name.node,
                    eh.params.len()
                ),
            });
        }
        let mut param_idx_map: HashMap<&str, (usize, Type)> = HashMap::new();
        let mut arg_names = Vec::with_capacity(eh.params.len());
        for (i, p) in eh.params.iter().enumerate() {
            let ty = resolve_type(&p.ty, &empty_params)?;
            if !matches!(ty, Type::U64 | Type::Bool) {
                return Err(SpecError::Type {
                    span: p.ty.span,
                    message: format!(
                        "exposed handler '{}' parameter '{}' must have type U64 or Bool, found {ty}",
                        eh.name.node, p.name.node
                    ),
                });
            }
            if param_idx_map.insert(p.name.node.as_str(), (i, ty)).is_some() {
                return Err(SpecError::DuplicateIdent {
                    span: p.name.span,
                    name: p.name.node.clone(),
                });
            }
            arg_names.push(p.name.node.clone());
        }

        let Some(&dst_idx) = alias_to_idx.get(&eh.dst_alias.node) else {
            return Err(SpecError::InvalidComposition {
                span: eh.dst_alias.span,
                message: format!(
                    "exposed handler '{}' targets unknown child alias '{}'",
                    eh.name.node, eh.dst_alias.node
                ),
            });
        };
        let dst_child = &checked_children[dst_idx];
        let Some((dst_h_pos, dst_handler)) = dst_child
            .lowered
            .handlers
            .iter()
            .enumerate()
            .find(|(_, h)| h.name == eh.dst_handler.node)
        else {
            return Err(SpecError::InvalidComposition {
                span: eh.dst_handler.span,
                message: format!(
                    "child '{}' has no declared handler '{}'",
                    eh.dst_alias.node, eh.dst_handler.node
                ),
            });
        };

        if eh.dst_args.len() != dst_handler.arg_count {
            return Err(SpecError::InvalidComposition {
                span: eh.span,
                message: format!(
                    "exposed handler '{}' forwards {} argument(s), but '{}.{}' expects {}",
                    eh.name.node,
                    eh.dst_args.len(),
                    eh.dst_alias.node,
                    eh.dst_handler.node,
                    dst_handler.arg_count
                ),
            });
        }

        let mut arg_map = Vec::with_capacity(eh.dst_args.len());
        for (k, arg) in eh.dst_args.iter().enumerate() {
            let Some(&(p_i, p_ty)) = param_idx_map.get(arg.node.as_str()) else {
                return Err(SpecError::UnboundIdent {
                    span: arg.span,
                    name: arg.node.clone(),
                });
            };
            let dst_ty = dst_child.handler_param_types[dst_h_pos][k];
            if p_ty != dst_ty {
                return Err(SpecError::Type {
                    span: arg.span,
                    message: format!(
                        "forwarded argument '{}' has type {p_ty}, expected {dst_ty} for '{}.{}'",
                        arg.node, eh.dst_alias.node, eh.dst_handler.node
                    ),
                });
            }
            arg_map.push(p_i);
        }

        let cmd_id = cmd_idx as u64;
        handler_metas.push(HandlerMeta {
            name: eh.name.node.clone(),
            cmd_id,
            arg_count: eh.params.len(),
            arg_names: arg_names.clone(),
            ok_type: dst_handler.ok_type,
        });
        lowered_exposed_handlers.push(LoweredExposedHandler {
            name: eh.name.node.clone(),
            cmd_id,
            arg_count: eh.params.len(),
            arg_names,
            ok_type: dst_handler.ok_type,
            dst_child: dst_idx,
            dst_cmd_id: dst_handler.cmd_id,
            arg_map,
        });
    }

    // Validate exposed effects.
    let mut exposed_effect_keys: HashSet<(usize, u64)> = HashSet::new();
    let mut seen_ext_names: HashSet<String> = HashSet::new();
    let mut lowered_exposed_effects: Vec<LoweredExposedEffect> = Vec::new();
    let mut external_effects: Vec<EffectMeta> = Vec::new();

    for ee in &spec.exposed_effects {
        let Some(&src_idx) = alias_to_idx.get(&ee.src_alias.node) else {
            return Err(SpecError::InvalidComposition {
                span: ee.src_alias.span,
                message: format!(
                    "expose effect references unknown child alias '{}'",
                    ee.src_alias.node
                ),
            });
        };
        let src_child = &checked_children[src_idx];
        let Some(src_eff_meta) = src_child
            .lowered
            .effects
            .iter()
            .find(|e| e.name == ee.src_effect.node)
        else {
            return Err(SpecError::InvalidComposition {
                span: ee.src_effect.span,
                message: format!(
                    "child '{}' has no declared effect '{}'",
                    ee.src_alias.node, ee.src_effect.node
                ),
            });
        };
        if routed_effects.contains(&(src_idx, src_eff_meta.tag)) {
            return Err(SpecError::InvalidComposition {
                span: ee.span,
                message: format!(
                    "effect '{}.{}' cannot be both routed and exposed",
                    ee.src_alias.node, ee.src_effect.node
                ),
            });
        }
        if !exposed_effect_keys.insert((src_idx, src_eff_meta.tag)) {
            return Err(SpecError::InvalidComposition {
                span: ee.span,
                message: format!(
                    "effect '{}.{}' is exposed more than once",
                    ee.src_alias.node, ee.src_effect.node
                ),
            });
        }
        let ext_name = ee
            .external_name
            .as_ref()
            .map_or_else(|| ee.src_effect.node.clone(), |s| s.node.clone());
        let ext_span = ee
            .external_name
            .as_ref()
            .map_or(ee.src_effect.span, |s| s.span);
        if !seen_ext_names.insert(ext_name.clone()) {
            return Err(SpecError::DuplicateIdent {
                span: ext_span,
                name: ext_name,
            });
        }
        let ext_tag = external_effects.len() as u64;
        external_effects.push(EffectMeta {
            name: ext_name.clone(),
            tag: ext_tag,
            arity: src_eff_meta.arity,
            param_names: src_eff_meta.param_names.clone(),
        });
        lowered_exposed_effects.push(LoweredExposedEffect {
            src_child: src_idx,
            src_eff_tag: src_eff_meta.tag,
            ext_tag,
            ext_name,
            arity: src_eff_meta.arity,
            param_names: src_eff_meta.param_names.clone(),
        });
    }

    // Static check: every child machine's declared effect must be either routed OR exposed.
    for (child_idx, child) in checked_children.iter().enumerate() {
        for eff in &child.lowered.effects {
            let key = (child_idx, eff.tag);
            if !routed_effects.contains(&key) && !exposed_effect_keys.contains(&key) {
                return Err(SpecError::InvalidComposition {
                    span: spec.span,
                    message: format!(
                        "child effect '{}.{}' is neither routed nor exposed in compose '{}'",
                        child_aliases[child_idx], eff.name, spec.name.node
                    ),
                });
            }
        }
    }

    // Validate max_hops & cycle check.
    let has_cycle = route_graph_has_cycle(&route_adj);
    let effective_max_hops = if let Some(mh) = spec.max_hops.first() {
        if mh.node == 0 || mh.node > MAX_HOPS_LIMIT {
            return Err(SpecError::InvalidDomain {
                span: mh.span,
                message: format!(
                    "compose '{}' max_hops ({}) must be in 1..={MAX_HOPS_LIMIT}",
                    spec.name.node, mh.node
                ),
            });
        }
        mh.node
    } else {
        if has_cycle {
            return Err(SpecError::InvalidComposition {
                span: spec.span,
                message: format!(
                    "compose '{}' route graph contains a cycle; declare an explicit 'max_hops' bound (1..={MAX_HOPS_LIMIT})",
                    spec.name.node
                ),
            });
        }
        DEFAULT_MAX_HOPS
    };

    // Check composite invariants.
    for inv in &spec.invariants {
        let ty = check_expr(inv, &mut env)?;
        if ty != Type::Bool {
            return Err(SpecError::Type {
                span: inv.span,
                message: format!("compose 'invariant' must have type Bool, found {ty}"),
            });
        }
    }
    check_guard_conjunction(&spec.invariants, &env, "invariant", false)?;

    // Resolve compose budgets.
    let compose_deploy = deploy_map.get(spec.name.node.as_str()).copied();
    let budgets = resolve_budgets(
        &spec.name.node,
        &spec.budgets,
        compose_deploy,
        &BudgetLenPolicy::Compose,
        global_word_offset as u64,
        true,
        DEFAULT_COMPOSE_BUDGET,
    )?;

    let default_compose_effects = if external_effects.is_empty() {
        0
    } else {
        let child_max = checked_children
            .iter()
            .map(|c| c.lowered.max_effects)
            .max()
            .unwrap_or(1)
            .max(1);
        child_max
            .saturating_mul(effective_max_hops.saturating_add(1))
            .min(MAX_EFFECTS)
    };
    let max_effects = budgets.explicit_effects.unwrap_or(default_compose_effects);

    // Lower composite invariants against flattened `composeAllFields`.
    let lower_ctx = LowerCtx::Compose {
        children: &env.children,
    };
    let mut bvars = Vec::new();
    let mut lowered_invariants = Vec::new();
    for inv in &spec.invariants {
        lowered_invariants.push(lower_pred(&inv.node, &lower_ctx, &mut bvars));
    }

    let children_lowered = checked_children.into_iter().map(|c| c.lowered).collect();

    Ok(CheckOutput {
        spec_name: spec.name.node.clone(),
        lowered: LoweredSpec::Compose(LoweredComposeSpec {
            name: spec.name.node.clone(),
            child_aliases,
            child_machine_names,
            child_behavior_ids: Vec::new(),
            children: children_lowered,
            flattened_fields,
            state_word_count: global_word_offset,
            routes: lowered_routes,
            exposed_handlers: lowered_exposed_handlers,
            handler_metas,
            exposed_effects: lowered_exposed_effects,
            external_effects,
            invariants: lowered_invariants,
            max_hops: effective_max_hops,
            max_effects,
            budget: budgets.steps,
        }),
        explicit_step_budget: budgets.explicit_steps,
        explicit_effect_budget: budgets.explicit_effects,
        effective_max_hops: Some(effective_max_hops),
    })
}

fn route_graph_has_cycle(adj: &[Vec<usize>]) -> bool {
    let n = adj.len();
    // 0 = unvisited, 1 = visiting (on stack), 2 = visited
    let mut color = vec![0u8; n];
    for start in 0..n {
        if color[start] != 0 {
            continue;
        }
        let mut stack: Vec<(usize, usize)> = vec![(start, 0)];
        color[start] = 1;
        while let Some((u, idx)) = stack.last_mut() {
            let u_val = *u;
            if *idx < adj[u_val].len() {
                let v = adj[u_val][*idx];
                *idx += 1;
                if color[v] == 1 {
                    return true;
                }
                if color[v] == 0 {
                    color[v] = 1;
                    stack.push((v, 0));
                }
            } else {
                color[u_val] = 2;
                stack.pop();
            }
        }
    }
    false
}

// ---------------------------------------------------------------------------
// Typechecking expressions
// ---------------------------------------------------------------------------

fn check_assignable_expr(
    expr: &Spanned<Expr>,
    expected: Type,
    env: &mut Env,
) -> Result<(), SpecError> {
    if matches!(expected, Type::Bitset { .. }) {
        let found = check_expr(expr, env)?;
        if found != expected && found != Type::U64 {
            return Err(SpecError::Type {
                span: expr.span,
                message: format!("expected {expected} or U64, found {found}"),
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

fn check_expr(expr: &Spanned<Expr>, env: &mut Env) -> Result<Type, SpecError> {
    env.enter_depth(expr.span)?;
    let res = check_expr_inner(expr, env);
    env.exit_depth();
    res
}

fn check_expr_inner(expr: &Spanned<Expr>, env: &mut Env) -> Result<Type, SpecError> {
    match &expr.node {
        Expr::Int(_) => Ok(Type::U64),
        Expr::Bool(_) => Ok(Type::Bool),
        Expr::Unit => Ok(Type::Unit),
        Expr::Var(name) => env.vars.get(name).copied().ok_or_else(|| SpecError::UnboundIdent {
            span: expr.span,
            name: name.clone(),
        }),
        Expr::FieldAccess { alias, field } => {
            if env.mode != ExprMode::Compose {
                return Err(SpecError::Type {
                    span: expr.span,
                    message: format!(
                        "qualified field '{}.{}' is only valid inside a 'compose' invariant",
                        alias.node, field.node
                    ),
                });
            }
            let Some(child) = env.children.get(&alias.node) else {
                return Err(SpecError::UnboundIdent {
                    span: alias.span,
                    name: alias.node.clone(),
                });
            };
            if let Some(&(_, ty)) = child.fields.get(&field.node) {
                Ok(ty)
            } else if child.params.contains_key(&field.node) {
                Ok(Type::U64)
            } else {
                Err(SpecError::UnboundIdent {
                    span: field.span,
                    name: format!("{}.{}", alias.node, field.node),
                })
            }
        }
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
                    message: format!("cannot index non-array '{}' of type {arr_ty}", array.node),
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
        Expr::FieldIndex {
            alias,
            field,
            index,
        } => {
            if env.mode != ExprMode::Compose {
                return Err(SpecError::Type {
                    span: expr.span,
                    message: format!(
                        "qualified field index '{}.{}[...]' is only valid inside a 'compose' invariant",
                        alias.node, field.node
                    ),
                });
            }
            let Some(child) = env.children.get(&alias.node) else {
                return Err(SpecError::UnboundIdent {
                    span: alias.span,
                    name: alias.node.clone(),
                });
            };
            let Some(&(_, ty)) = child.fields.get(&field.node) else {
                return Err(SpecError::UnboundIdent {
                    span: field.span,
                    name: format!("{}.{}", alias.node, field.node),
                });
            };
            if !matches!(ty, Type::ArrayU64 { .. }) {
                return Err(SpecError::Type {
                    span: field.span,
                    message: format!(
                        "cannot index non-array child field '{}.{}' of type {ty}",
                        alias.node, field.node
                    ),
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
        Expr::OldVar(ident) => {
            if env.mode != ExprMode::Machine {
                return Err(SpecError::Type {
                    span: expr.span,
                    message: "'old(...)' is only valid inside 'machine' or 'compose' specifications"
                        .to_string(),
                });
            }
            let Some(&(_, ty)) = env.state_names.get(&ident.node) else {
                return Err(SpecError::Type {
                    span: ident.span,
                    message: format!("'old({})' requires a machine state variable", ident.node),
                });
            };
            if matches!(ty, Type::ArrayU64 { .. }) {
                return Err(SpecError::Type {
                    span: ident.span,
                    message: format!(
                        "'old({})' on array state requires an index: 'old({}[i])'",
                        ident.node, ident.node
                    ),
                });
            }
            Ok(ty)
        }
        Expr::OldIndex { array, index } => {
            if env.mode != ExprMode::Machine {
                return Err(SpecError::Type {
                    span: expr.span,
                    message: "'old(...)' is only valid inside 'machine' or 'compose' specifications"
                        .to_string(),
                });
            }
            let Some(&(_, ty)) = env.state_names.get(&array.node) else {
                return Err(SpecError::Type {
                    span: array.span,
                    message: format!("'old({}[...])' requires a machine state array", array.node),
                });
            };
            if !matches!(ty, Type::ArrayU64 { .. }) {
                return Err(SpecError::Type {
                    span: array.span,
                    message: format!(
                        "cannot index non-array state '{}' of type {ty} inside 'old(...)'",
                        array.node
                    ),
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
        Expr::OldField { alias, field } => {
            if env.mode != ExprMode::Compose {
                return Err(SpecError::Type {
                    span: expr.span,
                    message: "'old(alias.field)' is only valid inside 'compose' invariants"
                        .to_string(),
                });
            }
            let Some(child) = env.children.get(&alias.node) else {
                return Err(SpecError::UnboundIdent {
                    span: alias.span,
                    name: alias.node.clone(),
                });
            };
            let Some(&(_, ty)) = child.fields.get(&field.node) else {
                return Err(SpecError::UnboundIdent {
                    span: field.span,
                    name: format!("{}.{}", alias.node, field.node),
                });
            };
            if matches!(ty, Type::ArrayU64 { .. }) {
                return Err(SpecError::Type {
                    span: field.span,
                    message: format!(
                        "'old({}.{})' on array field requires an index",
                        alias.node, field.node
                    ),
                });
            }
            Ok(ty)
        }
        Expr::OldFieldIndex {
            alias,
            field,
            index,
        } => {
            if env.mode != ExprMode::Compose {
                return Err(SpecError::Type {
                    span: expr.span,
                    message: "'old(alias.field[i])' is only valid inside 'compose' invariants"
                        .to_string(),
                });
            }
            let Some(child) = env.children.get(&alias.node) else {
                return Err(SpecError::UnboundIdent {
                    span: alias.span,
                    name: alias.node.clone(),
                });
            };
            let Some(&(_, ty)) = child.fields.get(&field.node) else {
                return Err(SpecError::UnboundIdent {
                    span: field.span,
                    name: format!("{}.{}", alias.node, field.node),
                });
            };
            if !matches!(ty, Type::ArrayU64 { .. }) {
                return Err(SpecError::Type {
                    span: field.span,
                    message: format!(
                        "cannot index non-array field '{}.{}' of type {ty} inside 'old(...)'",
                        alias.node, field.node
                    ),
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
        Expr::SumField { alias, field } => {
            if env.mode != ExprMode::Compose {
                return Err(SpecError::Type {
                    span: expr.span,
                    message: "'sum(alias.field)' is only valid inside 'compose' invariants"
                        .to_string(),
                });
            }
            let Some(child) = env.children.get(&alias.node) else {
                return Err(SpecError::UnboundIdent {
                    span: alias.span,
                    name: alias.node.clone(),
                });
            };
            let Some(&(_, ty)) = child.fields.get(&field.node) else {
                return Err(SpecError::UnboundIdent {
                    span: field.span,
                    name: format!("{}.{}", alias.node, field.node),
                });
            };
            if !matches!(ty, Type::ArrayU64 { .. }) {
                return Err(SpecError::Type {
                    span: field.span,
                    message: format!(
                        "'sum({}.{})' requires Array<U64>, found {ty}",
                        alias.node, field.node
                    ),
                });
            }
            Ok(Type::U64)
        }
        Expr::SumRange { var, lo, hi, body } => {
            let lo_ty = check_expr(lo, env)?;
            if lo_ty != Type::U64 {
                return Err(SpecError::Type {
                    span: lo.span,
                    message: format!("'sum' lower bound must have type U64, found {lo_ty}"),
                });
            }
            let hi_ty = check_expr(hi, env)?;
            if hi_ty != Type::U64 {
                return Err(SpecError::Type {
                    span: hi.span,
                    message: format!("'sum' upper bound must have type U64, found {hi_ty}"),
                });
            }
            check_non_empty_const_range(lo, hi, env, expr.span, "sum")?;
            env.with_bound_var(var, Type::U64, |env| {
                let body_ty = check_expr(body, env)?;
                if body_ty != Type::U64 {
                    return Err(SpecError::Type {
                        span: body.span,
                        message: format!("'sum' body must have type U64, found {body_ty}"),
                    });
                }
                Ok(Type::U64)
            })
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
            let op_name = if matches!(expr.node, Expr::SetBit { .. }) {
                "set_bit"
            } else {
                "clear_bit"
            };
            let t_ty = check_expr(target, env)?;
            if !matches!(t_ty, Type::Bitset { .. } | Type::U64) {
                return Err(SpecError::Type {
                    span: target.span,
                    message: format!(
                        "'{op_name}' first argument must be Bitset or U64, found {t_ty}"
                    ),
                });
            }
            let i_ty = check_expr(index, env)?;
            if i_ty != Type::U64 {
                return Err(SpecError::Type {
                    span: index.span,
                    message: format!("'{op_name}' index must have type U64, found {i_ty}"),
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
        Expr::Min { lhs, rhs } | Expr::Max { lhs, rhs } => {
            let op_name = if matches!(expr.node, Expr::Min { .. }) {
                "min"
            } else {
                "max"
            };
            let l_ty = check_expr(lhs, env)?;
            let r_ty = check_expr(rhs, env)?;
            if l_ty != Type::U64 || r_ty != Type::U64 {
                return Err(SpecError::Type {
                    span: expr.span,
                    message: format!(
                        "'{op_name}' requires U64 operands, found {l_ty} and {r_ty}"
                    ),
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
            env.with_bound_var(var, Type::U64, |env| {
                let body_ty = check_expr(body, env)?;
                if body_ty != Type::Bool {
                    return Err(SpecError::Type {
                        span: body.span,
                        message: format!("'count' predicate must have type Bool, found {body_ty}"),
                    });
                }
                Ok(Type::U64)
            })
        }
        Expr::Not(inner) => {
            let ty = check_expr(inner, env)?;
            if ty != Type::Bool {
                return Err(SpecError::Type {
                    span: inner.span,
                    message: format!("logical '!' requires Bool operand, found {ty}"),
                });
            }
            Ok(Type::Bool)
        }
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => {
            let c_ty = check_expr(cond, env)?;
            if c_ty != Type::Bool {
                return Err(SpecError::Type {
                    span: cond.span,
                    message: format!("'if' condition must have type Bool, found {c_ty}"),
                });
            }
            let t_ty = check_expr(then_branch, env)?;
            let e_ty = check_expr(else_branch, env)?;
            if t_ty == e_ty && matches!(t_ty, Type::U64 | Type::Bool | Type::Bitset { .. }) {
                Ok(t_ty)
            } else if matches!(
                (t_ty, e_ty),
                (Type::U64, Type::Bitset { .. }) | (Type::Bitset { .. }, Type::U64)
            ) {
                Ok(Type::U64)
            } else {
                Err(SpecError::Type {
                    span: expr.span,
                    message: format!(
                        "'if' branches must have matching U64, Bool, or Bitset types, found {t_ty} and {e_ty}"
                    ),
                })
            }
        }
        Expr::Let { var, value, body } => {
            let val_ty = check_expr(value, env)?;
            if !matches!(val_ty, Type::U64 | Type::Bool | Type::Bitset { .. }) {
                return Err(SpecError::Type {
                    span: value.span,
                    message: format!(
                        "'let' binding '{}' must have type U64, Bool, or Bitset, found {val_ty}",
                        var.node
                    ),
                });
            }
            env.with_bound_var(var, val_ty, |env| check_expr(body, env))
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
            env.with_bound_var(var, Type::U64, |env| {
                let body_ty = check_expr(body, env)?;
                if body_ty != Type::Bool {
                    return Err(SpecError::Type {
                        span: body.span,
                        message: format!("'{kind}' body must have type Bool, found {body_ty}"),
                    });
                }
                Ok(Type::Bool)
            })
        }
        Expr::Binary { op, lhs, rhs } => {
            let l_ty = check_expr(lhs, env)?;
            let r_ty = check_expr(rhs, env)?;
            match op {
                BinOp::Iff | BinOp::Implies | BinOp::Or | BinOp::And => {
                    if l_ty != Type::Bool || r_ty != Type::Bool {
                        return Err(SpecError::Type {
                            span: expr.span,
                            message: format!(
                                "logical operator {op:?} requires Bool operands, found {l_ty} and {r_ty}"
                            ),
                        });
                    }
                    Ok(Type::Bool)
                }
                BinOp::Eq | BinOp::Ne => {
                    let compat = l_ty == r_ty
                        && matches!(l_ty, Type::U64 | Type::Bool | Type::Bitset { .. })
                        || matches!(
                            (l_ty, r_ty),
                            (Type::U64, Type::Bitset { .. }) | (Type::Bitset { .. }, Type::U64)
                        );
                    if !compat {
                        return Err(SpecError::Type {
                            span: expr.span,
                            message: format!(
                                "equality comparison {op:?} requires matching scalar types, found {l_ty} and {r_ty}"
                            ),
                        });
                    }
                    Ok(Type::Bool)
                }
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    if l_ty != Type::U64 || r_ty != Type::U64 {
                        return Err(SpecError::Type {
                            span: expr.span,
                            message: format!(
                                "ordered comparison {op:?} requires U64 operands, found {l_ty} and {r_ty}"
                            ),
                        });
                    }
                    Ok(Type::Bool)
                }
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                    if l_ty != Type::U64 || r_ty != Type::U64 {
                        return Err(SpecError::Type {
                            span: expr.span,
                            message: format!(
                                "arithmetic operator {op:?} requires U64 operands, found {l_ty} and {r_ty}"
                            ),
                        });
                    }
                    Ok(Type::U64)
                }
                BinOp::BitOr | BinOp::BitXor | BinOp::BitAnd | BinOp::Shl | BinOp::Shr => {
                    let l_ok = matches!(l_ty, Type::U64 | Type::Bitset { .. });
                    let r_ok = matches!(r_ty, Type::U64 | Type::Bitset { .. });
                    if !l_ok || !r_ok {
                        return Err(SpecError::Type {
                            span: expr.span,
                            message: format!(
                                "bitwise operator {op:?} requires U64 or Bitset operands, found {l_ty} and {r_ty}"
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
    if let (Some(lo_val), Some(hi_val)) =
        (eval_const_u64(&lo.node, env), eval_const_u64(&hi.node, env))
        && lo_val >= hi_val
    {
        return Err(SpecError::DeadGuard {
            span,
            message: format!("empty constant '{kind}' range {lo_val}..{hi_val}"),
        });
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Direct open-world AST lowering (`Expr` -> `WExpr` / `WPred`)
// ---------------------------------------------------------------------------

enum LowerCtx<'a> {
    Pure {
        arrays: &'a HashMap<String, usize>,
        scalars: &'a HashMap<String, (usize, Type)>,
        output_name: &'a str,
        output_type: Type,
        out_words: usize,
    },
    Machine {
        consts: &'a HashMap<String, u64>,
        fields: &'a HashMap<String, (usize, Type)>,
        scalars: &'a HashMap<String, (usize, Type)>,
    },
    Compose {
        children: &'a HashMap<String, ChildEnvInfo>,
    },
}

fn lookup_bvar(name: &str, bvars: &[(String, Type)]) -> Option<(usize, Type)> {
    for (depth, (bname, bty)) in bvars.iter().rev().enumerate() {
        if bname == name {
            return Some((depth, *bty));
        }
    }
    None
}

/// Builds a balanced `ite` dispatch tree selecting `WExpr::OutWord(k)` for dynamic index `idx_bvar`
/// across `[lo, hi)`, returning `Lit(0)` out of bounds. Tree depth is `<= log2(out_words) + 1 <= 11`.
fn build_out_word_tree(idx_bvar: usize, lo: usize, hi: usize) -> WExpr {
    debug_assert!(lo < hi);
    if lo + 1 == hi {
        return WExpr::OutWord(lo);
    }
    let mid = lo + (hi - lo) / 2;
    WExpr::Ite {
        cond: Box::new(WPred::Cmp {
            op: CmpOp::Lt,
            lhs: Box::new(WExpr::BVar(idx_bvar)),
            rhs: Box::new(WExpr::Lit(mid as u64)),
        }),
        then_expr: Box::new(build_out_word_tree(idx_bvar, lo, mid)),
        else_expr: Box::new(build_out_word_tree(idx_bvar, mid, hi)),
    }
}

fn lower_dynamic_out_word(out_words: usize, idx_expr: WExpr) -> WExpr {
    if let WExpr::Lit(k) = idx_expr {
        return if (k as usize) < out_words {
            WExpr::OutWord(k as usize)
        } else {
            WExpr::Lit(0)
        };
    }
    if let WExpr::BVar(d) = idx_expr {
        return WExpr::Ite {
            cond: Box::new(WPred::Cmp {
                op: CmpOp::Lt,
                lhs: Box::new(WExpr::BVar(d)),
                rhs: Box::new(WExpr::Lit(out_words as u64)),
            }),
            then_expr: Box::new(build_out_word_tree(d, 0, out_words)),
            else_expr: Box::new(WExpr::Lit(0)),
        };
    }
    WExpr::LetIn {
        val: Box::new(idx_expr),
        body: Box::new(WExpr::Ite {
            cond: Box::new(WPred::Cmp {
                op: CmpOp::Lt,
                lhs: Box::new(WExpr::BVar(0)),
                rhs: Box::new(WExpr::Lit(out_words as u64)),
            }),
            then_expr: Box::new(build_out_word_tree(0, 0, out_words)),
            else_expr: Box::new(WExpr::Lit(0)),
        }),
    }
}

fn infer_lowered_type(expr: &Expr, ctx: &LowerCtx<'_>, bvars: &[(String, Type)]) -> Type {
    match expr {
        Expr::Int(_)
        | Expr::Len(_)
        | Expr::Popcount(_)
        | Expr::Min { .. }
        | Expr::Max { .. }
        | Expr::Sum(_)
        | Expr::SumField { .. }
        | Expr::SumRange { .. }
        | Expr::Count { .. }
        | Expr::Index { .. }
        | Expr::FieldIndex { .. }
        | Expr::OldIndex { .. }
        | Expr::OldFieldIndex { .. } => Type::U64,
        Expr::Bool(_)
        | Expr::Bit { .. }
        | Expr::Not(_)
        | Expr::Forall { .. }
        | Expr::Exists { .. } => Type::Bool,
        Expr::Unit => Type::Unit,
        Expr::SetBit { target, .. } | Expr::ClearBit { target, .. } => {
            infer_lowered_type(&target.node, ctx, bvars)
        }
        Expr::Ite { then_branch, .. } => infer_lowered_type(&then_branch.node, ctx, bvars),
        Expr::Let { var, value, body } => {
            let v_ty = infer_lowered_type(&value.node, ctx, bvars);
            let mut tmp = bvars.to_vec();
            tmp.push((var.node.clone(), v_ty));
            infer_lowered_type(&body.node, ctx, &tmp)
        }
        Expr::Binary { op, .. } => match op {
            BinOp::Iff
            | BinOp::Implies
            | BinOp::Or
            | BinOp::And
            | BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge => Type::Bool,
            _ => Type::U64,
        },
        Expr::Var(name) => {
            if let Some((_, ty)) = lookup_bvar(name, bvars) {
                return ty;
            }
            match ctx {
                LowerCtx::Pure {
                    scalars,
                    output_name,
                    output_type,
                    ..
                } => {
                    if name == output_name {
                        *output_type
                    } else if let Some(&(_, ty)) = scalars.get(name) {
                        ty
                    } else {
                        Type::U64
                    }
                }
                LowerCtx::Machine {
                    fields, scalars, ..
                } => {
                    if let Some(&(_, ty)) = scalars.get(name) {
                        ty
                    } else if let Some(&(_, ty)) = fields.get(name) {
                        ty
                    } else {
                        Type::U64
                    }
                }
                LowerCtx::Compose { .. } => Type::U64,
            }
        }
        Expr::OldVar(ident) => match ctx {
            LowerCtx::Machine { fields, .. } => {
                fields.get(&ident.node).map_or(Type::U64, |&(_, ty)| ty)
            }
            _ => Type::U64,
        },
        Expr::FieldAccess { alias, field } | Expr::OldField { alias, field } => match ctx {
            LowerCtx::Compose { children } => children
                .get(&alias.node)
                .and_then(|c| c.fields.get(&field.node))
                .map_or(Type::U64, |&(_, ty)| ty),
            _ => Type::U64,
        },
    }
}

fn lower_expr(expr: &Expr, ctx: &LowerCtx<'_>, bvars: &mut Vec<(String, Type)>) -> WExpr {
    match expr {
        Expr::Int(v) => WExpr::Lit(*v),
        Expr::Bool(b) => WExpr::Lit(u64::from(*b)),
        Expr::Unit => WExpr::Lit(0),
        Expr::Var(name) => {
            if let Some((depth, _)) = lookup_bvar(name, bvars) {
                return WExpr::BVar(depth);
            }
            match ctx {
                LowerCtx::Pure {
                    scalars,
                    output_name,
                    ..
                } => {
                    if name == output_name {
                        WExpr::OutWord(0)
                    } else if let Some(&(idx, _)) = scalars.get(name) {
                        WExpr::Scalar(idx)
                    } else {
                        WExpr::Lit(0)
                    }
                }
                LowerCtx::Machine {
                    consts,
                    fields,
                    scalars,
                } => {
                    if let Some(&(idx, _)) = scalars.get(name) {
                        WExpr::Scalar(idx)
                    } else if let Some(&(field_idx, _)) = fields.get(name) {
                        WExpr::State {
                            field_idx,
                            idx: Box::new(WExpr::Lit(0)),
                        }
                    } else if let Some(&c) = consts.get(name) {
                        WExpr::Lit(c)
                    } else {
                        WExpr::Lit(0)
                    }
                }
                LowerCtx::Compose { .. } => WExpr::Lit(0),
            }
        }
        Expr::FieldAccess { alias, field } => {
            if let LowerCtx::Compose { children } = ctx
                && let Some(child) = children.get(&alias.node)
            {
                if let Some(&(field_idx, _)) = child.fields.get(&field.node) {
                    return WExpr::State {
                        field_idx,
                        idx: Box::new(WExpr::Lit(0)),
                    };
                }
                if let Some(&c) = child.params.get(&field.node) {
                    return WExpr::Lit(c);
                }
            }
            WExpr::Lit(0)
        }
        Expr::Index { array, index } => {
            let idx_w = lower_expr(&index.node, ctx, bvars);
            match ctx {
                LowerCtx::Pure {
                    arrays,
                    output_name,
                    out_words,
                    ..
                } => {
                    if let Some(&arr_idx) = arrays.get(&array.node) {
                        WExpr::ArrElem {
                            arr_idx,
                            idx: Box::new(idx_w),
                        }
                    } else if array.node == *output_name {
                        lower_dynamic_out_word(*out_words, idx_w)
                    } else {
                        WExpr::Lit(0)
                    }
                }
                LowerCtx::Machine { fields, .. } => {
                    if let Some(&(field_idx, _)) = fields.get(&array.node) {
                        WExpr::State {
                            field_idx,
                            idx: Box::new(idx_w),
                        }
                    } else {
                        WExpr::Lit(0)
                    }
                }
                LowerCtx::Compose { .. } => WExpr::Lit(0),
            }
        }
        Expr::FieldIndex {
            alias,
            field,
            index,
        } => {
            let idx_w = lower_expr(&index.node, ctx, bvars);
            if let LowerCtx::Compose { children } = ctx
                && let Some(child) = children.get(&alias.node)
                && let Some(&(field_idx, _)) = child.fields.get(&field.node)
            {
                return WExpr::State {
                    field_idx,
                    idx: Box::new(idx_w),
                };
            }
            WExpr::Lit(0)
        }
        Expr::Len(ident) => match ctx {
            LowerCtx::Pure {
                arrays,
                output_name,
                out_words,
                ..
            } => {
                if let Some(&arr_idx) = arrays.get(&ident.node) {
                    WExpr::ArrLen(arr_idx)
                } else if ident.node == *output_name {
                    WExpr::Lit(*out_words as u64)
                } else {
                    WExpr::Lit(0)
                }
            }
            LowerCtx::Machine { fields, .. } => {
                if let Some(&(_, Type::ArrayU64 { min_len, .. })) = fields.get(&ident.node) {
                    WExpr::Lit(min_len)
                } else {
                    WExpr::Lit(0)
                }
            }
            LowerCtx::Compose { .. } => WExpr::Lit(0),
        },
        Expr::OldVar(ident) => {
            if let LowerCtx::Machine { fields, .. } = ctx
                && let Some(&(field_idx, _)) = fields.get(&ident.node)
            {
                return WExpr::OldState {
                    field_idx,
                    idx: Box::new(WExpr::Lit(0)),
                };
            }
            WExpr::Lit(0)
        }
        Expr::OldIndex { array, index } => {
            let idx_w = lower_expr(&index.node, ctx, bvars);
            if let LowerCtx::Machine { fields, .. } = ctx
                && let Some(&(field_idx, _)) = fields.get(&array.node)
            {
                return WExpr::OldState {
                    field_idx,
                    idx: Box::new(idx_w),
                };
            }
            WExpr::Lit(0)
        }
        Expr::OldField { alias, field } => {
            if let LowerCtx::Compose { children } = ctx
                && let Some(child) = children.get(&alias.node)
                && let Some(&(field_idx, _)) = child.fields.get(&field.node)
            {
                return WExpr::OldState {
                    field_idx,
                    idx: Box::new(WExpr::Lit(0)),
                };
            }
            WExpr::Lit(0)
        }
        Expr::OldFieldIndex {
            alias,
            field,
            index,
        } => {
            let idx_w = lower_expr(&index.node, ctx, bvars);
            if let LowerCtx::Compose { children } = ctx
                && let Some(child) = children.get(&alias.node)
                && let Some(&(field_idx, _)) = child.fields.get(&field.node)
            {
                return WExpr::OldState {
                    field_idx,
                    idx: Box::new(idx_w),
                };
            }
            WExpr::Lit(0)
        }
        Expr::Bit { target, index } => WExpr::Bit {
            word: Box::new(lower_expr(&target.node, ctx, bvars)),
            bit_idx: Box::new(lower_expr(&index.node, ctx, bvars)),
        },
        Expr::SetBit { target, index } => WExpr::SetBit {
            word: Box::new(lower_expr(&target.node, ctx, bvars)),
            bit_idx: Box::new(lower_expr(&index.node, ctx, bvars)),
        },
        Expr::ClearBit { target, index } => WExpr::ClearBit {
            word: Box::new(lower_expr(&target.node, ctx, bvars)),
            bit_idx: Box::new(lower_expr(&index.node, ctx, bvars)),
        },
        Expr::Popcount(target) => WExpr::Popcount(Box::new(lower_expr(&target.node, ctx, bvars))),
        Expr::Min { lhs, rhs } => WExpr::BinOp {
            op: ArithOp::Min,
            lhs: Box::new(lower_expr(&lhs.node, ctx, bvars)),
            rhs: Box::new(lower_expr(&rhs.node, ctx, bvars)),
        },
        Expr::Max { lhs, rhs } => WExpr::BinOp {
            op: ArithOp::Max,
            lhs: Box::new(lower_expr(&lhs.node, ctx, bvars)),
            rhs: Box::new(lower_expr(&rhs.node, ctx, bvars)),
        },
        Expr::Sum(ident) => match ctx {
            LowerCtx::Pure {
                arrays,
                output_name,
                out_words,
                ..
            } => {
                if let Some(&arr_idx) = arrays.get(&ident.node) {
                    WExpr::SumRange {
                        lo: Box::new(WExpr::Lit(0)),
                        hi: Box::new(WExpr::ArrLen(arr_idx)),
                        body: Box::new(WExpr::ArrElem {
                            arr_idx,
                            idx: Box::new(WExpr::BVar(0)),
                        }),
                    }
                } else if ident.node == *output_name {
                    WExpr::SumRange {
                        lo: Box::new(WExpr::Lit(0)),
                        hi: Box::new(WExpr::Lit(*out_words as u64)),
                        body: Box::new(lower_dynamic_out_word(*out_words, WExpr::BVar(0))),
                    }
                } else {
                    WExpr::Lit(0)
                }
            }
            LowerCtx::Machine { fields, .. } => {
                if let Some(&(field_idx, Type::ArrayU64 { min_len, .. })) = fields.get(&ident.node)
                {
                    WExpr::SumRange {
                        lo: Box::new(WExpr::Lit(0)),
                        hi: Box::new(WExpr::Lit(min_len)),
                        body: Box::new(WExpr::State {
                            field_idx,
                            idx: Box::new(WExpr::BVar(0)),
                        }),
                    }
                } else {
                    WExpr::Lit(0)
                }
            }
            LowerCtx::Compose { .. } => WExpr::Lit(0),
        },
        Expr::SumField { alias, field } => {
            if let LowerCtx::Compose { children } = ctx
                && let Some(child) = children.get(&alias.node)
                && let Some(&(field_idx, Type::ArrayU64 { min_len, .. })) =
                    child.fields.get(&field.node)
            {
                return WExpr::SumRange {
                    lo: Box::new(WExpr::Lit(0)),
                    hi: Box::new(WExpr::Lit(min_len)),
                    body: Box::new(WExpr::State {
                        field_idx,
                        idx: Box::new(WExpr::BVar(0)),
                    }),
                };
            }
            WExpr::Lit(0)
        }
        Expr::SumRange { var, lo, hi, body } => {
            let lo_w = lower_expr(&lo.node, ctx, bvars);
            let hi_w = lower_expr(&hi.node, ctx, bvars);
            bvars.push((var.node.clone(), Type::U64));
            let body_w = lower_expr(&body.node, ctx, bvars);
            bvars.pop();
            WExpr::SumRange {
                lo: Box::new(lo_w),
                hi: Box::new(hi_w),
                body: Box::new(body_w),
            }
        }
        Expr::Count { var, lo, hi, body } => {
            let lo_w = lower_expr(&lo.node, ctx, bvars);
            let hi_w = lower_expr(&hi.node, ctx, bvars);
            bvars.push((var.node.clone(), Type::U64));
            let body_w = lower_pred(&body.node, ctx, bvars);
            bvars.pop();
            WExpr::CountRange {
                lo: Box::new(lo_w),
                hi: Box::new(hi_w),
                body: Box::new(body_w),
            }
        }
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => WExpr::Ite {
            cond: Box::new(lower_pred(&cond.node, ctx, bvars)),
            then_expr: Box::new(lower_expr(&then_branch.node, ctx, bvars)),
            else_expr: Box::new(lower_expr(&else_branch.node, ctx, bvars)),
        },
        Expr::Let { var, value, body } => {
            let val_ty = infer_lowered_type(&value.node, ctx, bvars);
            let val_w = if val_ty == Type::Bool {
                WExpr::Ite {
                    cond: Box::new(lower_pred(&value.node, ctx, bvars)),
                    then_expr: Box::new(WExpr::Lit(1)),
                    else_expr: Box::new(WExpr::Lit(0)),
                }
            } else {
                lower_expr(&value.node, ctx, bvars)
            };
            bvars.push((var.node.clone(), val_ty));
            let body_w = lower_expr(&body.node, ctx, bvars);
            bvars.pop();
            WExpr::LetIn {
                val: Box::new(val_w),
                body: Box::new(body_w),
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            if let Some(arith) = ArithOp::from_binop(*op) {
                WExpr::BinOp {
                    op: arith,
                    lhs: Box::new(lower_expr(&lhs.node, ctx, bvars)),
                    rhs: Box::new(lower_expr(&rhs.node, ctx, bvars)),
                }
            } else {
                WExpr::Ite {
                    cond: Box::new(lower_pred(expr, ctx, bvars)),
                    then_expr: Box::new(WExpr::Lit(1)),
                    else_expr: Box::new(WExpr::Lit(0)),
                }
            }
        }
        Expr::Not(_) | Expr::Forall { .. } | Expr::Exists { .. } => WExpr::Ite {
            cond: Box::new(lower_pred(expr, ctx, bvars)),
            then_expr: Box::new(WExpr::Lit(1)),
            else_expr: Box::new(WExpr::Lit(0)),
        },
    }
}

fn lower_pred(expr: &Expr, ctx: &LowerCtx<'_>, bvars: &mut Vec<(String, Type)>) -> WPred {
    match expr {
        Expr::Bool(true) => WPred::Tt,
        Expr::Bool(false) => WPred::Ff,
        Expr::Not(inner) => WPred::Not(Box::new(lower_pred(&inner.node, ctx, bvars))),
        Expr::Bit { target, index } => WPred::Cmp {
            op: CmpOp::Eq,
            lhs: Box::new(WExpr::Bit {
                word: Box::new(lower_expr(&target.node, ctx, bvars)),
                bit_idx: Box::new(lower_expr(&index.node, ctx, bvars)),
            }),
            rhs: Box::new(WExpr::Lit(1)),
        },
        Expr::Forall { var, lo, hi, body } => {
            let lo_w = lower_expr(&lo.node, ctx, bvars);
            let hi_w = lower_expr(&hi.node, ctx, bvars);
            bvars.push((var.node.clone(), Type::U64));
            let body_w = lower_pred(&body.node, ctx, bvars);
            bvars.pop();
            WPred::ForallR {
                lo: Box::new(lo_w),
                hi: Box::new(hi_w),
                body: Box::new(body_w),
            }
        }
        Expr::Exists { var, lo, hi, body } => {
            let lo_w = lower_expr(&lo.node, ctx, bvars);
            let hi_w = lower_expr(&hi.node, ctx, bvars);
            bvars.push((var.node.clone(), Type::U64));
            let body_w = lower_pred(&body.node, ctx, bvars);
            bvars.pop();
            WPred::ExistsR {
                lo: Box::new(lo_w),
                hi: Box::new(hi_w),
                body: Box::new(body_w),
            }
        }
        Expr::Let { var, value, body } => {
            let val_ty = infer_lowered_type(&value.node, ctx, bvars);
            let val_w = if val_ty == Type::Bool {
                WExpr::Ite {
                    cond: Box::new(lower_pred(&value.node, ctx, bvars)),
                    then_expr: Box::new(WExpr::Lit(1)),
                    else_expr: Box::new(WExpr::Lit(0)),
                }
            } else {
                lower_expr(&value.node, ctx, bvars)
            };
            bvars.push((var.node.clone(), val_ty));
            let body_w = lower_pred(&body.node, ctx, bvars);
            bvars.pop();
            WPred::LetIn {
                val: Box::new(val_w),
                body: Box::new(body_w),
            }
        }
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => {
            let c = lower_pred(&cond.node, ctx, bvars);
            bvars.push((String::new(), Type::Bool));
            let t_shifted = lower_pred(&then_branch.node, ctx, bvars);
            let e_shifted = lower_pred(&else_branch.node, ctx, bvars);
            bvars.pop();
            WPred::LetIn {
                val: Box::new(WExpr::Ite {
                    cond: Box::new(c),
                    then_expr: Box::new(WExpr::Lit(1)),
                    else_expr: Box::new(WExpr::Lit(0)),
                }),
                body: Box::new(WPred::Or(
                    Box::new(WPred::And(
                        Box::new(WPred::Cmp {
                            op: CmpOp::Eq,
                            lhs: Box::new(WExpr::BVar(0)),
                            rhs: Box::new(WExpr::Lit(1)),
                        }),
                        Box::new(t_shifted),
                    )),
                    Box::new(WPred::And(
                        Box::new(WPred::Cmp {
                            op: CmpOp::Eq,
                            lhs: Box::new(WExpr::BVar(0)),
                            rhs: Box::new(WExpr::Lit(0)),
                        }),
                        Box::new(e_shifted),
                    )),
                )),
            }
        }
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::And => WPred::And(
                Box::new(lower_pred(&lhs.node, ctx, bvars)),
                Box::new(lower_pred(&rhs.node, ctx, bvars)),
            ),
            BinOp::Or => WPred::Or(
                Box::new(lower_pred(&lhs.node, ctx, bvars)),
                Box::new(lower_pred(&rhs.node, ctx, bvars)),
            ),
            BinOp::Implies => WPred::Imp(
                Box::new(lower_pred(&lhs.node, ctx, bvars)),
                Box::new(lower_pred(&rhs.node, ctx, bvars)),
            ),
            BinOp::Iff => WPred::Iff(
                Box::new(lower_pred(&lhs.node, ctx, bvars)),
                Box::new(lower_pred(&rhs.node, ctx, bvars)),
            ),
            BinOp::Eq | BinOp::Ne => {
                let l_ty = infer_lowered_type(&lhs.node, ctx, bvars);
                if l_ty == Type::Bool {
                    let iff = WPred::Iff(
                        Box::new(lower_pred(&lhs.node, ctx, bvars)),
                        Box::new(lower_pred(&rhs.node, ctx, bvars)),
                    );
                    if *op == BinOp::Eq {
                        iff
                    } else {
                        WPred::Not(Box::new(iff))
                    }
                } else {
                    WPred::Cmp {
                        op: CmpOp::from_binop(*op).unwrap(),
                        lhs: Box::new(lower_expr(&lhs.node, ctx, bvars)),
                        rhs: Box::new(lower_expr(&rhs.node, ctx, bvars)),
                    }
                }
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => WPred::Cmp {
                op: CmpOp::from_binop(*op).unwrap(),
                lhs: Box::new(lower_expr(&lhs.node, ctx, bvars)),
                rhs: Box::new(lower_expr(&rhs.node, ctx, bvars)),
            },
            _ => WPred::Cmp {
                op: CmpOp::Ne,
                lhs: Box::new(lower_expr(expr, ctx, bvars)),
                rhs: Box::new(WExpr::Lit(0)),
            },
        },
        // Bool-typed variable, old state, or child field -> `val == 1`.
        _ => WPred::Cmp {
            op: CmpOp::Eq,
            lhs: Box::new(lower_expr(expr, ctx, bvars)),
            rhs: Box::new(WExpr::Lit(1)),
        },
    }
}

// ---------------------------------------------------------------------------
// Static constant evaluation, dead-guard, & vacuity pre-checks
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TrivialTruth {
    AlwaysFalse,
    AlwaysTrue,
    Unknown,
}

fn eval_const_bool(expr: &Expr, env: &Env) -> Option<bool> {
    match eval_trivial_truth(expr, env) {
        TrivialTruth::AlwaysTrue => Some(true),
        TrivialTruth::AlwaysFalse => Some(false),
        TrivialTruth::Unknown => None,
    }
}

fn eval_const_u64(expr: &Expr, env: &Env) -> Option<u64> {
    match expr {
        Expr::Int(v) => Some(*v),
        Expr::Var(name) => env.consts.get(name).copied(),
        Expr::FieldAccess { alias, field } => {
            env.children.get(&alias.node)?.params.get(&field.node).copied()
        }
        Expr::Len(ident) => match env.vars.get(&ident.node) {
            Some(Type::ArrayU64 { min_len, max_len }) if min_len == max_len => Some(*min_len),
            _ => None,
        },
        Expr::Min { lhs, rhs } => Some(eval_const_u64(&lhs.node, env)?.min(eval_const_u64(&rhs.node, env)?)),
        Expr::Max { lhs, rhs } => Some(eval_const_u64(&lhs.node, env)?.max(eval_const_u64(&rhs.node, env)?)),
        Expr::Popcount(inner) => Some(eval_const_u64(&inner.node, env)?.count_ones() as u64),
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => match eval_trivial_truth(&cond.node, env) {
            TrivialTruth::AlwaysTrue => eval_const_u64(&then_branch.node, env),
            TrivialTruth::AlwaysFalse => eval_const_u64(&else_branch.node, env),
            TrivialTruth::Unknown => None,
        },
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_const_u64(&lhs.node, env)?;
            let r = eval_const_u64(&rhs.node, env)?;
            match op {
                BinOp::Add => Some(l.wrapping_add(r)),
                BinOp::Sub => Some(l.wrapping_sub(r)),
                BinOp::Mul => Some(l.wrapping_mul(r)),
                BinOp::Div => Some(l.checked_div(r).unwrap_or(0)),
                BinOp::Mod => Some(l.checked_rem(r).unwrap_or(l)),
                BinOp::BitAnd => Some(l & r),
                BinOp::BitOr => Some(l | r),
                BinOp::BitXor => Some(l ^ r),
                BinOp::Shl => Some(l.wrapping_shl((r % 64) as u32)),
                BinOp::Shr => Some(l.wrapping_shr((r % 64) as u32)),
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
        (
            Expr::FieldAccess { alias: a1, field: f1 },
            Expr::FieldAccess { alias: a2, field: f2 },
        )
        | (
            Expr::OldField { alias: a1, field: f1 },
            Expr::OldField { alias: a2, field: f2 },
        )
        | (
            Expr::SumField { alias: a1, field: f1 },
            Expr::SumField { alias: a2, field: f2 },
        ) => a1.node == a2.node && f1.node == f2.node,
        (Expr::Len(x), Expr::Len(y))
        | (Expr::Sum(x), Expr::Sum(y))
        | (Expr::OldVar(x), Expr::OldVar(y)) => x.node == y.node,
        (
            Expr::Index { array: a1, index: i1 },
            Expr::Index { array: a2, index: i2 },
        )
        | (
            Expr::OldIndex { array: a1, index: i1 },
            Expr::OldIndex { array: a2, index: i2 },
        ) => a1.node == a2.node && expr_eq_structural(&i1.node, &i2.node),
        (
            Expr::FieldIndex { alias: a1, field: f1, index: i1 },
            Expr::FieldIndex { alias: a2, field: f2, index: i2 },
        )
        | (
            Expr::OldFieldIndex { alias: a1, field: f1, index: i1 },
            Expr::OldFieldIndex { alias: a2, field: f2, index: i2 },
        ) => a1.node == a2.node && f1.node == f2.node && expr_eq_structural(&i1.node, &i2.node),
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
        (Expr::Min { lhs: l1, rhs: r1 }, Expr::Min { lhs: l2, rhs: r2 })
        | (Expr::Max { lhs: l1, rhs: r1 }, Expr::Max { lhs: l2, rhs: r2 }) => {
            expr_eq_structural(&l1.node, &l2.node) && expr_eq_structural(&r1.node, &r2.node)
        }
        (Expr::Popcount(x), Expr::Popcount(y)) | (Expr::Not(x), Expr::Not(y)) => {
            expr_eq_structural(&x.node, &y.node)
        }
        (
            Expr::Ite { cond: c1, then_branch: t1, else_branch: e1 },
            Expr::Ite { cond: c2, then_branch: t2, else_branch: e2 },
        ) => {
            expr_eq_structural(&c1.node, &c2.node)
                && expr_eq_structural(&t1.node, &t2.node)
                && expr_eq_structural(&e1.node, &e2.node)
        }
        (
            Expr::Let { var: v1, value: val1, body: b1 },
            Expr::Let { var: v2, value: val2, body: b2 },
        ) => {
            v1.node == v2.node
                && expr_eq_structural(&val1.node, &val2.node)
                && expr_eq_structural(&b1.node, &b2.node)
        }
        (
            Expr::Binary { op: o1, lhs: l1, rhs: r1 },
            Expr::Binary { op: o2, lhs: l2, rhs: r2 },
        ) => {
            o1 == o2
                && expr_eq_structural(&l1.node, &l2.node)
                && expr_eq_structural(&r1.node, &r2.node)
        }
        (
            Expr::Forall { var: v1, lo: lo1, hi: hi1, body: b1 },
            Expr::Forall { var: v2, lo: lo2, hi: hi2, body: b2 },
        )
        | (
            Expr::Exists { var: v1, lo: lo1, hi: hi1, body: b1 },
            Expr::Exists { var: v2, lo: lo2, hi: hi2, body: b2 },
        )
        | (
            Expr::SumRange { var: v1, lo: lo1, hi: hi1, body: b1 },
            Expr::SumRange { var: v2, lo: lo2, hi: hi2, body: b2 },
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
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => match eval_trivial_truth(&cond.node, env) {
            TrivialTruth::AlwaysTrue => eval_trivial_truth(&then_branch.node, env),
            TrivialTruth::AlwaysFalse => eval_trivial_truth(&else_branch.node, env),
            TrivialTruth::Unknown => {
                let t = eval_trivial_truth(&then_branch.node, env);
                let e = eval_trivial_truth(&else_branch.node, env);
                if t == e { t } else { TrivialTruth::Unknown }
            }
        },
        Expr::Let { body, .. } => eval_trivial_truth(&body.node, env),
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
                let lt = eval_trivial_truth(&lhs.node, env);
                let rt = eval_trivial_truth(&rhs.node, env);
                if matches!(lt, TrivialTruth::AlwaysTrue | TrivialTruth::AlwaysFalse)
                    && matches!(rt, TrivialTruth::AlwaysTrue | TrivialTruth::AlwaysFalse)
                {
                    let same = lt == rt;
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
        let same_dir =
            expr_eq_structural(&l1.node, &l2.node) && expr_eq_structural(&r1.node, &r2.node);
        let rev_dir =
            expr_eq_structural(&l1.node, &r2.node) && expr_eq_structural(&r1.node, &l2.node);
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
        let same_dir =
            expr_eq_structural(&l1.node, &l2.node) && expr_eq_structural(&r1.node, &r2.node);
        let rev_dir =
            expr_eq_structural(&l1.node, &r2.node) && expr_eq_structural(&r1.node, &l2.node);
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

    let mut intervals: BTreeMap<String, (u64, u64)> = BTreeMap::new();
    let mut neq_consts: Vec<(String, u64, Span)> = Vec::new();
    let mut neq_vars: Vec<(String, String, Span)> = Vec::new();

    for atom in &atoms {
        if let Expr::Binary { op, lhs, rhs } = &atom.node
            && let Some(cmp) = CmpOp::from_binop(*op)
        {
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
            && lo == hi
            && lo == c
        {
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
            && la == ha
            && lb == hb
            && la == lb
        {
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
            message: format!("all '{kind}' clauses are trivially true (vacuous specification)"),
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
            let Some(upper) = c.checked_sub(1) else {
                return Err(SpecError::DeadGuard {
                    span,
                    message: format!("unsatisfiable U64 bound '{var} < 0'"),
                });
            };
            entry.1 = entry.1.min(upper);
        }
        CmpOp::Le => {
            entry.1 = entry.1.min(c);
        }
        CmpOp::Gt => {
            let Some(lower) = c.checked_add(1) else {
                return Err(SpecError::DeadGuard {
                    span,
                    message: format!("unsatisfiable U64 bound '{var} > {}'", u64::MAX),
                });
            };
            entry.0 = entry.0.max(lower);
        }
        CmpOp::Ge => {
            entry.0 = entry.0.max(c);
        }
    }
    if entry.0 > entry.1 {
        return Err(SpecError::DeadGuard {
            span,
            message: format!(
                "contradictory bounds on '{var}': lower bound {} exceeds upper bound {}",
                entry.0, entry.1
            ),
        });
    }
    Ok(())
}
