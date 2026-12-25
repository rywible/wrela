use std::fmt::Write;

use crate::ast::{
    BinOp, DimExpr, Durability, Expr, HandlerStmt, LValue, LinearExpr, MachineSpec, OnHandler,
    PickTiePolicy, PureSpec, PureTiePolicy, ReplyKind, SpecError, SpecFile, Spanned, TopItem,
    TypeExpr,
};
use crate::checker::{
    BudgetSpec, CmpOp, DEFAULT_MACHINE_BUDGET, DEFAULT_PURE_BUDGET, LoweredSpec, MachineTask,
    PureTask, TiePolicy,
};
use crate::lean_emit::{LinearCostBound, emit_challenge_lean, emit_wrela_spec_lean};
use crate::sha256::{BehaviorId, DeployId, Hasher};

const BEHAVIOR_DOMAIN_TAG: &str = "wrela.behavior.v1";
const DEPLOY_DOMAIN_TAG: &str = "wrela.deploy.v1";

/// Fully validated Wrela specification with canonical serializations,
/// separated `BehaviorId` and `DeployId` digests, optional Lean lowering,
/// and deterministic controlled-English audit projection.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedSpec {
    pub ast: SpecFile,
    pub lowered: Option<LoweredSpec>,
    pub behavior_id: BehaviorId,
    pub deploy_id: DeployId,
    pub canonical_behavior: String,
    pub canonical_deploy: String,
    pub english_audit: String,
}

impl CheckedSpec {
    /// Returns the name of the primary `spec` or `machine` block.
    pub fn name(&self) -> &str {
        for item in &self.ast.items {
            match item {
                TopItem::Pure(p) => return &p.name.node,
                TopItem::Machine(m) => return &m.name.node,
                TopItem::Deploy(_) => {}
            }
        }
        ""
    }

    /// Emits the canonical `Wrela.Semantics.WrelaSpec` Lean term if this spec lowered to a built-in task.
    pub fn emit_wrela_spec_lean(&self) -> Result<String, SpecError> {
        let lowered = self.lowered.as_ref().ok_or_else(|| SpecError::UnlowerableSpec {
            name: self.name().to_string(),
            reason: "clauses do not match any built-in PureTask or MachineTask family".to_string(),
        })?;
        Ok(emit_wrela_spec_lean(lowered))
    }

    /// Emits a `Challenge.lean` file binding `words` and `cost` to this specification.
    pub fn emit_challenge_lean(
        &self,
        words: &[u32],
        cost: &LinearCostBound,
    ) -> Result<String, SpecError> {
        let lowered = self.lowered.as_ref().ok_or_else(|| SpecError::UnlowerableSpec {
            name: self.name().to_string(),
            reason: "clauses do not match any built-in PureTask or MachineTask family".to_string(),
        })?;
        emit_challenge_lean(lowered, words, cost)
    }
}

/// Computes `BehaviorId` from raw `defaults.wrela` bytes and canonical behavior serialization.
pub fn compute_behavior_id(defaults_bytes: &[u8], canonical_behavior: &str) -> BehaviorId {
    let mut hasher = Hasher::new();
    hasher.update_domain(BEHAVIOR_DOMAIN_TAG);
    hasher.update_len_prefixed(defaults_bytes);
    hasher.update_len_prefixed(canonical_behavior.as_bytes());
    BehaviorId(hasher.finalize())
}

/// Computes `DeployId` from `BehaviorId` and canonical deploy/budget serialization.
pub fn compute_deploy_id(behavior_id: BehaviorId, canonical_deploy: &str) -> DeployId {
    let mut hasher = Hasher::new();
    hasher.update_domain(DEPLOY_DOMAIN_TAG);
    hasher.update_len_prefixed(behavior_id.as_bytes());
    hasher.update_len_prefixed(canonical_deploy.as_bytes());
    DeployId(hasher.finalize())
}

/// Serializes the semantic behavior of a `SpecFile` canonically, strictly excluding
/// comments, whitespace, `label` strings, `budget` clauses, and `deploy` blocks.
pub fn canonicalize_behavior(file: &SpecFile) -> String {
    let mut out = String::new();
    for item in &file.items {
        match item {
            TopItem::Pure(p) => write_canonical_pure(&mut out, p),
            TopItem::Machine(m) => write_canonical_machine(&mut out, m),
            TopItem::Deploy(_) => {}
        }
    }
    out
}

/// Serializes the effective deployment/budget constraint canonically from the
/// normalized `BudgetSpec`, strictly excluding comments, whitespace, and `label` strings.
///
/// Equivalent expressions (e.g. `0 * len(xs) + 100` vs `100`, or omitted vs explicit
/// default budget) serialize identically and produce the same `DeployId`.
/// When a `PureSpec` declares more than one `Array<U64>` input, non-zero slope terms
/// preserve `len(<ident>)` so budgets referencing distinct input arrays never collide.
pub fn canonicalize_deploy(file: &SpecFile) -> String {
    let mut default_budget: Option<BudgetSpec> = None;
    let mut explicit_budget: Option<&LinearExpr> = None;
    let mut pure_array_count = 0usize;

    for item in &file.items {
        match item {
            TopItem::Pure(p) => {
                pure_array_count = p
                    .inputs
                    .iter()
                    .filter(|inp| matches!(inp.ty.node, TypeExpr::ArrayU64 { .. }))
                    .count();
                default_budget = Some(DEFAULT_PURE_BUDGET);
                if let Some(b) = p.budgets.last() {
                    explicit_budget = Some(&b.expr);
                }
            }
            TopItem::Machine(m) => {
                default_budget = Some(DEFAULT_MACHINE_BUDGET);
                if let Some(b) = m.budgets.last() {
                    explicit_budget = Some(&b.expr);
                }
            }
            TopItem::Deploy(d) => {
                if let Some(b) = d.budgets.last() {
                    explicit_budget = Some(&b.expr);
                }
            }
        }
    }

    let effective = match (explicit_budget, default_budget) {
        (Some(b), _) => BudgetSpec {
            max_steps_per_n: b.per_n,
            max_steps_const: b.constant,
        },
        (None, Some(def)) => def,
        (None, None) => return "deploy none\n".to_string(),
    };

    if effective.max_steps_per_n == 0 {
        format!("budget steps <= {}\n", effective.max_steps_const)
    } else if pure_array_count > 1
        && let Some(arr) = explicit_budget.and_then(|b| b.array_ident.as_ref())
    {
        format!(
            "budget steps <= {}*len({})+{}\n",
            effective.max_steps_per_n, arr.node, effective.max_steps_const
        )
    } else {
        format!(
            "budget steps <= {}*n+{}\n",
            effective.max_steps_per_n, effective.max_steps_const
        )
    }
}

fn write_canonical_pure(out: &mut String, spec: &PureSpec) {
    let _ = writeln!(out, "spec {} {{", spec.name.node);
    for inp in &spec.inputs {
        let _ = write!(out, "  input {}: ", inp.name.node);
        write_canonical_type(out, &inp.ty.node);
        out.push('\n');
    }
    for o in &spec.outputs {
        let _ = write!(out, "  output {}: ", o.name.node);
        write_canonical_type(out, &o.ty.node);
        out.push('\n');
    }
    for e in &spec.ensures {
        out.push_str("  ensure ");
        write_canonical_expr(out, &e.node);
        out.push('\n');
    }
    for t in &spec.ties {
        let s = match t.node {
            PureTiePolicy::Any => "any",
            PureTiePolicy::SmallestIndex => "smallest_index",
            PureTiePolicy::LargestIndex => "largest_index",
        };
        let _ = writeln!(out, "  tie {s}");
    }
    out.push_str("}\n");
}

fn write_canonical_machine(out: &mut String, spec: &MachineSpec) {
    let _ = writeln!(out, "machine {} {{", spec.name.node);
    for p in &spec.params {
        let _ = writeln!(out, "  param {}: U64 = {}", p.name.node, p.value);
    }
    for s in &spec.states {
        let dur = match s.durability {
            Durability::Durable => "durable",
            Durability::Ephemeral => "ephemeral",
        };
        let _ = write!(out, "  state {dur} {}: ", s.name.node);
        write_canonical_type(out, &s.ty.node);
        if let Some(ref init) = s.init {
            out.push_str(" = ");
            write_canonical_expr(out, &init.node);
        }
        out.push('\n');
    }
    for inv in &spec.invariants {
        out.push_str("  invariant ");
        write_canonical_expr(out, &inv.node);
        out.push('\n');
    }
    for h in &spec.handlers {
        write_canonical_handler(out, h);
    }
    out.push_str("}\n");
}

fn write_canonical_handler(out: &mut String, h: &OnHandler) {
    let _ = write!(out, "  on {}(", h.name.node);
    for (i, p) in h.params.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{}: ", p.name.node);
        write_canonical_type(out, &p.ty.node);
    }
    out.push_str(") -> Result<");
    write_canonical_type(out, &h.ok_type.node);
    out.push_str(", Reject> {\n");
    for stmt in &h.body {
        match stmt {
            HandlerStmt::Require(e) => {
                out.push_str("    require ");
                write_canonical_expr(out, &e.node);
                out.push('\n');
            }
            HandlerStmt::Pick {
                var,
                lo,
                hi,
                pred,
                tie,
                ..
            } => {
                let _ = write!(out, "    pick {} in ", var.node);
                write_canonical_expr(out, &lo.node);
                out.push_str("..");
                write_canonical_expr(out, &hi.node);
                out.push_str(" where ");
                write_canonical_expr(out, &pred.node);
                if let Some(t) = tie {
                    let s = match t {
                        PickTiePolicy::Any => "any",
                        PickTiePolicy::Smallest => "smallest",
                        PickTiePolicy::Largest => "largest",
                    };
                    let _ = write!(out, " tie {s}");
                }
                out.push('\n');
            }
            HandlerStmt::Next { target, value, .. } => {
                out.push_str("    next ");
                match target {
                    LValue::Var(v) => out.push_str(&v.node),
                    LValue::Index { array, index, .. } => {
                        out.push_str(&array.node);
                        out.push('[');
                        write_canonical_expr(out, &index.node);
                        out.push(']');
                    }
                }
                out.push_str(" = ");
                write_canonical_expr(out, &value.node);
                out.push('\n');
            }
            HandlerStmt::Reply { kind, .. } => match kind {
                ReplyKind::Ok(e) => {
                    out.push_str("    reply ok(");
                    write_canonical_expr(out, &e.node);
                    out.push_str(")\n");
                }
                ReplyKind::Reject => out.push_str("    reply reject\n"),
            },
            HandlerStmt::Label(_) => {}
        }
    }
    out.push_str("  }\n");
}

fn write_canonical_dim(out: &mut String, dim: &DimExpr) {
    match dim {
        DimExpr::Lit(v) => {
            let _ = write!(out, "{v}");
        }
        DimExpr::Param(name) => out.push_str(name),
    }
}

fn write_canonical_type(out: &mut String, ty: &TypeExpr) {
    match ty {
        TypeExpr::U64 => out.push_str("U64"),
        TypeExpr::Bool => out.push_str("Bool"),
        TypeExpr::Unit => out.push_str("Unit"),
        TypeExpr::ArrayU64 { min_len, max_len } => {
            out.push_str("Array<U64>[");
            write_canonical_dim(out, &min_len.node);
            if min_len.node != max_len.node {
                out.push_str("..");
                write_canonical_dim(out, &max_len.node);
            }
            out.push(']');
        }
        TypeExpr::Bitset { width } => {
            out.push_str("Bitset<");
            write_canonical_dim(out, &width.node);
            out.push('>');
        }
    }
}

fn write_canonical_expr(out: &mut String, expr: &Expr) {
    match expr {
        Expr::Int(v) => {
            let _ = write!(out, "{v}");
        }
        Expr::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Expr::Unit => out.push_str("()"),
        Expr::Var(v) => out.push_str(v),
        Expr::Index { array, index } => {
            out.push_str(&array.node);
            out.push('[');
            write_canonical_expr(out, &index.node);
            out.push(']');
        }
        Expr::Len(a) => {
            let _ = write!(out, "len({})", a.node);
        }
        Expr::Sum(a) => {
            let _ = write!(out, "sum({})", a.node);
        }
        Expr::Bit { target, index } => {
            out.push_str("bit(");
            write_canonical_expr(out, &target.node);
            out.push_str(", ");
            write_canonical_expr(out, &index.node);
            out.push(')');
        }
        Expr::SetBit { target, index } => {
            out.push_str("set_bit(");
            write_canonical_expr(out, &target.node);
            out.push_str(", ");
            write_canonical_expr(out, &index.node);
            out.push(')');
        }
        Expr::ClearBit { target, index } => {
            out.push_str("clear_bit(");
            write_canonical_expr(out, &target.node);
            out.push_str(", ");
            write_canonical_expr(out, &index.node);
            out.push(')');
        }
        Expr::Popcount(target) => {
            out.push_str("popcount(");
            write_canonical_expr(out, &target.node);
            out.push(')');
        }
        Expr::Count { var, lo, hi, body } => {
            let _ = write!(out, "count({} in ", var.node);
            write_canonical_expr(out, &lo.node);
            out.push_str("..");
            write_canonical_expr(out, &hi.node);
            out.push_str(": ");
            write_canonical_expr(out, &body.node);
            out.push(')');
        }
        Expr::Not(inner) => {
            out.push_str("(!");
            write_canonical_expr(out, &inner.node);
            out.push(')');
        }
        Expr::Forall { var, lo, hi, body } => {
            let _ = write!(out, "(forall {} in ", var.node);
            write_canonical_expr(out, &lo.node);
            out.push_str("..");
            write_canonical_expr(out, &hi.node);
            out.push_str(": ");
            write_canonical_expr(out, &body.node);
            out.push(')');
        }
        Expr::Exists { var, lo, hi, body } => {
            let _ = write!(out, "(exists {} in ", var.node);
            write_canonical_expr(out, &lo.node);
            out.push_str("..");
            write_canonical_expr(out, &hi.node);
            out.push_str(": ");
            write_canonical_expr(out, &body.node);
            out.push(')');
        }
        Expr::Binary { op, lhs, rhs } => {
            let sym = match op {
                BinOp::Iff => "<->",
                BinOp::Implies => "->",
                BinOp::Or => "||",
                BinOp::And => "&&",
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
            };
            out.push('(');
            write_canonical_expr(out, &lhs.node);
            let _ = write!(out, " {sym} ");
            write_canonical_expr(out, &rhs.node);
            out.push(')');
        }
    }
}

// ---------------------------------------------------------------------------
// Deterministic Controlled-English Audit Projection
// ---------------------------------------------------------------------------

/// Renders a deterministic, human-auditable controlled-English reading derived solely
/// from the formal specification clauses (ignoring untrusted comments and labels).
pub fn render_english_audit(
    file: &SpecFile,
    lowered: Option<&LoweredSpec>,
    effective_budgets: &[LinearExpr],
) -> String {
    let mut out = String::new();
    for item in &file.items {
        match item {
            TopItem::Pure(p) => render_pure_english(&mut out, p, lowered, effective_budgets),
            TopItem::Machine(m) => render_machine_english(&mut out, m, lowered, effective_budgets),
            TopItem::Deploy(_) => {}
        }
    }
    out
}

fn render_pure_english(
    out: &mut String,
    spec: &PureSpec,
    lowered: Option<&LoweredSpec>,
    budgets: &[LinearExpr],
) {
    let _ = writeln!(out, "Pure specification \"{}\".", spec.name.node);
    if let Some(LoweredSpec::Pure {
        min_len,
        max_len,
        task,
        ..
    }) = lowered
    {
        let _ = writeln!(
            out,
            "Lowered task family: {} over array lengths {} to {}.",
            describe_pure_task(*task),
            min_len,
            max_len
        );
    }

    for inp in &spec.inputs {
        let _ = writeln!(
            out,
            "Input \"{}\": {}.",
            inp.name.node,
            describe_type(&inp.ty.node)
        );
    }
    for o in &spec.outputs {
        let _ = writeln!(
            out,
            "Output \"{}\": {}.",
            o.name.node,
            describe_type(&o.ty.node)
        );
    }
    for e in &spec.ensures {
        let _ = writeln!(out, "Postcondition: {}.", describe_expr(&e.node));
    }

    let tie_desc = match spec.ties.first().map(|t| t.node) {
        Some(PureTiePolicy::Any) => "any valid output satisfying all postconditions",
        Some(PureTiePolicy::SmallestIndex) => "smallest matching index",
        Some(PureTiePolicy::LargestIndex) => "largest matching index",
        None => "determined by postconditions (unspecified tie-breaking allows any valid output)",
    };
    let _ = writeln!(out, "Tie-breaking: {tie_desc}.");

    render_budget_english(out, budgets);
    let mut guarantees = vec!["deterministic total execution"];
    if lowered.is_some() {
        guarantees.push("non-vacuity verified");
    } else {
        guarantees.push(
            "syntactic dead-guard checks passed (unlowered spec; formal Lean non-vacuity not generated)",
        );
    }
    if !matches!(
        lowered,
        Some(LoweredSpec::Pure {
            task: PureTask::SumMod64,
            ..
        })
    ) {
        guarantees.push("no silent overflow");
    }
    guarantees.push("flat-memory RV64IM ABI");
    let _ = writeln!(
        out,
        "Ambient constitutional guarantees (wrela_v1): {}.",
        guarantees.join(", ")
    );
}

fn render_machine_english(
    out: &mut String,
    spec: &MachineSpec,
    lowered: Option<&LoweredSpec>,
    budgets: &[LinearExpr],
) {
    let _ = writeln!(out, "State machine specification \"{}\".", spec.name.node);
    if let Some(LoweredSpec::Machine { task, .. }) = lowered {
        let _ = writeln!(
            out,
            "Lowered task family: {}.",
            describe_machine_task(*task)
        );
    }

    for p in &spec.params {
        let _ = writeln!(
            out,
            "Parameter \"{}\": unsigned 64-bit integer fixed to {}.",
            p.name.node, p.value
        );
    }
    for s in &spec.states {
        let dur = match s.durability {
            Durability::Durable => "Durable",
            Durability::Ephemeral => "Ephemeral",
        };
        let init_desc = match &s.init {
            Some(e) => format!(" (initial value: {})", describe_expr(&e.node)),
            None => String::new(),
        };
        let _ = writeln!(
            out,
            "{dur} state \"{}\": {}{}.",
            s.name.node,
            describe_type(&s.ty.node),
            init_desc
        );
    }
    for inv in &spec.invariants {
        let _ = writeln!(out, "Invariant: {}.", describe_expr(&inv.node));
    }
    for h in &spec.handlers {
        let params_str = if h.params.is_empty() {
            "no arguments".to_string()
        } else {
            h.params
                .iter()
                .map(|p| format!("{} ({})", p.name.node, describe_type(&p.ty.node)))
                .collect::<Vec<_>>()
                .join(", ")
        };
        let _ = writeln!(
            out,
            "Handler \"{}\" taking {} returning Result<{}, Reject>:",
            h.name.node,
            params_str,
            describe_type_short(&h.ok_type.node)
        );
        for stmt in &h.body {
            match stmt {
                HandlerStmt::Require(e) => {
                    let _ = writeln!(out, "  - Requires {}.", describe_expr(&e.node));
                }
                HandlerStmt::Pick {
                    var,
                    lo,
                    hi,
                    pred,
                    tie,
                    ..
                } => {
                    let tie_str = match tie {
                        Some(PickTiePolicy::Any) => " (tie-breaking: any)",
                        Some(PickTiePolicy::Smallest) => " (tie-breaking: smallest)",
                        Some(PickTiePolicy::Largest) => " (tie-breaking: largest)",
                        None => "",
                    };
                    let _ = writeln!(
                        out,
                        "  - Picks {} from {} up to (excluding) {} where {}{}.",
                        var.node,
                        describe_expr(&lo.node),
                        describe_expr(&hi.node),
                        describe_expr(&pred.node),
                        tie_str
                    );
                }
                HandlerStmt::Next { target, value, .. } => {
                    let lhs = match target {
                        LValue::Var(v) => v.node.clone(),
                        LValue::Index { array, index, .. } => {
                            format!("{}[{}]", array.node, describe_expr(&index.node))
                        }
                    };
                    let _ = writeln!(out, "  - Updates {} to {}.", lhs, describe_expr(&value.node));
                }
                HandlerStmt::Reply { kind, .. } => match kind {
                    ReplyKind::Ok(Spanned {
                        node: Expr::Unit, ..
                    }) => {
                        out.push_str("  - Replies ok(()).\n");
                    }
                    ReplyKind::Ok(e) => {
                        let _ = writeln!(out, "  - Replies ok({}).", describe_expr(&e.node));
                    }
                    ReplyKind::Reject => {
                        out.push_str("  - Replies reject.\n");
                    }
                },
                HandlerStmt::Label(_) => {}
            }
        }
        out.push_str("  - If any requirement or pick fails, rejects and atomically rolls back all state.\n");
    }

    render_budget_english(out, budgets);
    let mut guarantees = vec!["deterministic total execution", "atomic rollback on rejection"];
    if lowered.is_some() {
        guarantees.push("non-vacuity verified");
    } else {
        guarantees.push(
            "syntactic dead-guard checks passed (unlowered spec; formal Lean non-vacuity not generated)",
        );
    }
    guarantees.push("no silent overflow");
    if spec
        .states
        .iter()
        .any(|s| s.durability == Durability::Durable)
    {
        guarantees.push("durable state on acknowledgment");
    }
    let _ = writeln!(
        out,
        "Ambient constitutional guarantees (wrela_v1): {}.",
        guarantees.join(", ")
    );
}

fn render_budget_english(out: &mut String, budgets: &[LinearExpr]) {
    if budgets.is_empty() {
        out.push_str("Step budget: unspecified (default deployment budget applies).\n");
        return;
    }
    for b in budgets {
        if let Some(ref arr) = b.array_ident {
            if b.constant > 0 {
                let _ = writeln!(
                    out,
                    "Step budget: at most {} * length({}) + {} steps.",
                    b.per_n, arr.node, b.constant
                );
            } else {
                let _ = writeln!(
                    out,
                    "Step budget: at most {} * length({}) steps.",
                    b.per_n, arr.node
                );
            }
        } else {
            let _ = writeln!(out, "Step budget: at most {} steps.", b.constant);
        }
    }
}

fn describe_pure_task(task: PureTask) -> String {
    match task {
        PureTask::Argmin(tie) => format!("argmin ({})", describe_tie_policy(tie)),
        PureTask::Argmax(tie) => format!("argmax ({})", describe_tie_policy(tie)),
        PureTask::Contains(op) => format!("contains element {}", describe_cmp_op(op)),
        PureTask::FirstIndex(op) => format!("first index {}", describe_cmp_op(op)),
        PureTask::CountPred(op) => format!("count elements {}", describe_cmp_op(op)),
        PureTask::SumMod64 => "wrapping 64-bit array sum".to_string(),
    }
}

fn describe_machine_task(task: MachineTask) -> String {
    match task {
        MachineTask::Seats { cap } => format!("bitset seat allocator with capacity {cap}"),
        MachineTask::Ledger { accounts } => format!("conservative balance ledger with {accounts} accounts"),
    }
}

fn describe_tie_policy(tie: TiePolicy) -> &'static str {
    match tie {
        TiePolicy::Any => "any tie-breaking",
        TiePolicy::Smallest => "smallest-index tie-breaking",
        TiePolicy::Largest => "largest-index tie-breaking",
    }
}

fn describe_cmp_op(op: CmpOp) -> &'static str {
    match op {
        CmpOp::Eq => "equal to target",
        CmpOp::Ne => "not equal to target",
        CmpOp::Lt => "strictly less than target",
        CmpOp::Le => "at most target",
        CmpOp::Gt => "strictly greater than target",
        CmpOp::Ge => "at least target",
    }
}

fn describe_dim(dim: &DimExpr) -> String {
    match dim {
        DimExpr::Lit(v) => v.to_string(),
        DimExpr::Param(name) => name.clone(),
    }
}

fn describe_type(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::U64 => "unsigned 64-bit integer".to_string(),
        TypeExpr::Bool => "boolean".to_string(),
        TypeExpr::Unit => "unit".to_string(),
        TypeExpr::ArrayU64 { min_len, max_len } if min_len.node == max_len.node => {
            format!(
                "fixed-length array of {} unsigned 64-bit integers",
                describe_dim(&min_len.node)
            )
        }
        TypeExpr::ArrayU64 { min_len, max_len } => format!(
            "array of unsigned 64-bit integers with length from {} to {} (inclusive)",
            describe_dim(&min_len.node),
            describe_dim(&max_len.node)
        ),
        TypeExpr::Bitset { width } => format!("{}-bit bitset", describe_dim(&width.node)),
    }
}

fn describe_type_short(ty: &TypeExpr) -> String {
    let mut s = String::new();
    write_canonical_type(&mut s, ty);
    s
}

fn describe_expr(expr: &Expr) -> String {
    match expr {
        Expr::Int(v) => v.to_string(),
        Expr::Bool(b) => if *b { "true" } else { "false" }.to_string(),
        Expr::Unit => "()".to_string(),
        Expr::Var(v) => v.clone(),
        Expr::Index { array, index } => format!("{}[{}]", array.node, describe_expr(&index.node)),
        Expr::Len(a) => format!("length({})", a.node),
        Expr::Sum(a) => format!("wrapping 64-bit sum of {}", a.node),
        Expr::Bit { target, index } => {
            format!(
                "bit {} of {}",
                describe_expr(&index.node),
                describe_expr(&target.node)
            )
        }
        Expr::SetBit { target, index } => {
            format!(
                "{} with bit {} set",
                describe_expr(&target.node),
                describe_expr(&index.node)
            )
        }
        Expr::ClearBit { target, index } => {
            format!(
                "{} with bit {} cleared",
                describe_expr(&target.node),
                describe_expr(&index.node)
            )
        }
        Expr::Popcount(target) => format!("popcount({})", describe_expr(&target.node)),
        Expr::Count { var, lo, hi, body } => format!(
            "count of {} in {}..{} where {}",
            var.node,
            describe_expr(&lo.node),
            describe_expr(&hi.node),
            describe_expr(&body.node)
        ),
        Expr::Not(inner) => format!("not ({})", describe_expr(&inner.node)),
        Expr::Forall { var, lo, hi, body } => format!(
            "for every {} from {} up to (excluding) {}, {}",
            var.node,
            describe_expr(&lo.node),
            describe_expr(&hi.node),
            describe_expr(&body.node)
        ),
        Expr::Exists { var, lo, hi, body } => format!(
            "there exists {} from {} up to (excluding) {} such that {}",
            var.node,
            describe_expr(&lo.node),
            describe_expr(&hi.node),
            describe_expr(&body.node)
        ),
        Expr::Binary { op, lhs, rhs } => {
            let l = describe_expr(&lhs.node);
            let r = describe_expr(&rhs.node);
            match op {
                BinOp::Iff => format!("({l}) if and only if ({r})"),
                BinOp::Implies => format!("if ({l}) then ({r})"),
                BinOp::Or => format!("({l}) or ({r})"),
                BinOp::And => format!("({l}) and ({r})"),
                BinOp::Eq => format!("{l} equals {r}"),
                BinOp::Ne => format!("{l} does not equal {r}"),
                BinOp::Lt => format!("{l} is less than {r}"),
                BinOp::Le => format!("{l} is at most {r}"),
                BinOp::Gt => format!("{l} is greater than {r}"),
                BinOp::Ge => format!("{l} is at least {r}"),
                BinOp::Add => format!("({l} + {r})"),
                BinOp::Sub => format!("({l} - {r})"),
                BinOp::Mul => format!("({l} * {r})"),
            }
        }
    }
}
