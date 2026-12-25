use std::collections::HashMap;
use std::fmt::Write;

use crate::ast::{
    BinOp, BudgetExprAst, ComposeSpec, DimExpr, Durability, Expr, HandlerStmt, LValue, MachineSpec,
    OnHandler, PickTiePolicy, PureSpec, PureTiePolicy, ReplyKind, SpecError, SpecFile, Spanned,
    TopItem, TypeExpr,
};
use crate::checker::{
    BudgetExpr, EffectMeta, HandlerMeta, LoweredSpec, StateFieldMeta,
};
use crate::lean_emit::{CostBound, emit_challenge_lean, emit_wrela_spec_lean};
use crate::sha256::{BehaviorId, DeployId, Hasher};

const BEHAVIOR_DOMAIN_TAG: &str = "wrela.behavior.v2";
const DEPLOY_DOMAIN_TAG: &str = "wrela.deploy.v2";

/// Fully validated Wrela v2 specification with canonical serializations,
/// separated `BehaviorId` and `DeployId` digests, direct open-world Lean lowering,
/// and deterministic controlled-English audit projection.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedSpec {
    pub ast: SpecFile,
    pub lowered: LoweredSpec,
    pub behavior_id: BehaviorId,
    pub deploy_id: DeployId,
    pub canonical_behavior: String,
    pub canonical_deploy: String,
    pub english_audit: String,
}

impl CheckedSpec {
    /// Returns the name of the primary `spec`, `machine`, or `compose` block.
    pub fn name(&self) -> &str {
        self.lowered.name()
    }

    /// Representative size `n`: `max_len` of first input array (or `1`) for pure specs;
    /// flattened `state_word_count` for machines and compositions.
    pub fn representative_n(&self) -> u64 {
        self.lowered.representative_n()
    }

    /// Size range `(min_n, max_n)` over which `WithinBudget` and monotone dominance are evaluated.
    pub fn size_range(&self) -> (u64, u64) {
        self.lowered.size_range()
    }

    pub const fn budget_expr(&self) -> BudgetExpr {
        self.lowered.budget_expr()
    }

    pub const fn max_effects(&self) -> u64 {
        self.lowered.max_effects()
    }

    pub fn state_fields(&self) -> &[StateFieldMeta] {
        self.lowered.state_fields()
    }

    pub fn effect_decls(&self) -> &[EffectMeta] {
        self.lowered.effect_decls()
    }

    pub fn handlers(&self) -> &[HandlerMeta] {
        self.lowered.handlers()
    }

    /// Emits the canonical `Wrela.Semantics.WrelaSpec` Lean 4.37.1 term.
    pub fn emit_wrela_spec_lean(&self) -> String {
        emit_wrela_spec_lean(&self.lowered)
    }

    /// Emits a `Challenge.lean` file binding `words` and `cost` to this specification.
    pub fn emit_challenge_lean(
        &self,
        words: &[u32],
        cost: &CostBound,
    ) -> Result<String, SpecError> {
        emit_challenge_lean(&self.lowered, words, cost)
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

/// Computes `(alias, BehaviorId)` pairs for every `use alias : MachineName` in a `ComposeSpec`.
pub fn compute_compose_child_behavior_ids(
    file: &SpecFile,
    compose: &ComposeSpec,
    defaults_bytes: &[u8],
) -> Vec<(String, BehaviorId)> {
    let machines: HashMap<&str, &MachineSpec> = file
        .items
        .iter()
        .filter_map(|item| match item {
            TopItem::Machine(m) => Some((m.name.node.as_str(), m)),
            _ => None,
        })
        .collect();

    let mut out = Vec::with_capacity(compose.uses.len());
    for u in &compose.uses {
        if let Some(&m) = machines.get(u.machine.node.as_str()) {
            let mut m_canon = String::new();
            write_canonical_machine(&mut m_canon, m);
            let bid = compute_behavior_id(defaults_bytes, &m_canon);
            out.push((u.alias.node.clone(), bid));
        }
    }
    out
}

/// Serializes the semantic behavior of a `SpecFile` canonically, strictly excluding
/// comments, whitespace, `label` strings, `budget` clauses, and `deploy` blocks.
///
/// For `compose` files, each child machine is incorporated via its own `BehaviorId`
/// (never child binary hashes), and effective `max_hops` is included.
pub fn canonicalize_behavior(
    file: &SpecFile,
    defaults_bytes: &[u8],
    effective_max_hops: Option<u64>,
) -> String {
    let mut out = String::new();
    if let Some(compose) = file.items.iter().find_map(|item| match item {
        TopItem::Compose(c) => Some(c),
        _ => None,
    }) {
        let child_bids = compute_compose_child_behavior_ids(file, compose, defaults_bytes);
        write_canonical_compose(&mut out, compose, &child_bids, effective_max_hops);
        return out;
    }

    for item in &file.items {
        match item {
            TopItem::Pure(p) => write_canonical_pure(&mut out, p),
            TopItem::Machine(m) => write_canonical_machine(&mut out, m),
            TopItem::Compose(_) | TopItem::Deploy(_) => {}
        }
    }
    out
}

/// Serializes the effective deployment constraints canonically from the normalized
/// `BudgetExpr` and `max_effects`, strictly excluding comments, whitespace, and `label` strings.
///
/// Equivalent expressions (e.g. `0 * len(xs) + 100` vs `100`, `4/2 * len(xs)` vs `2 * len(xs)`,
/// `1 * len(xs) + 1 * len(xs) + 8` vs `2 * len(xs) + 8`, inline vs `deploy` block, or omitted
/// vs explicit default budget) serialize identically across all spec kinds.
/// For `compose` specifications, every child machine's normalized `(budget_expr, max_effects)`
/// is also included in canonical child order so any change to `Challenge.lean` or
/// `encode_spec_wire` changes `DeployId`.
pub fn canonicalize_deploy(
    lowered: &LoweredSpec,
    _explicit_step_budget: Option<&BudgetExprAst>,
) -> String {
    let norm = lowered.budget_expr().normalize();
    let max_effects = lowered.max_effects();

    let mut out = String::new();
    let _ = writeln!(
        out,
        "budget steps <= {}/{}*n+{}*log2(n)+{}*n^2+{}",
        norm.lin_num, norm.lin_den, norm.log_mul, norm.quad_mul, norm.const_val
    );
    let _ = writeln!(out, "budget effects <= {max_effects}");
    if let LoweredSpec::Compose(comp) = lowered {
        for (i, child) in comp.children.iter().enumerate() {
            let alias = comp
                .child_aliases
                .get(i)
                .map_or(child.name.as_str(), String::as_str);
            let c_norm = child.budget.normalize();
            let _ = writeln!(
                out,
                "child {alias} budget steps <= {}/{}*n+{}*log2(n)+{}*n^2+{}",
                c_norm.lin_num, c_norm.lin_den, c_norm.log_mul, c_norm.quad_mul, c_norm.const_val
            );
            let _ = writeln!(out, "child {alias} budget effects <= {}", child.max_effects);
        }
    }
    out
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
    for req in &spec.requires {
        out.push_str("  require ");
        write_canonical_expr(out, &req.node);
        out.push('\n');
    }
    for e in &spec.ensures {
        out.push_str("  ensure ");
        write_canonical_expr(out, &e.node);
        out.push('\n');
    }
    let effective_tie = match spec.ties.first().map(|t| t.node) {
        None | Some(PureTiePolicy::Any) => "any",
        Some(PureTiePolicy::SmallestIndex) => "smallest_index",
        Some(PureTiePolicy::LargestIndex) => "largest_index",
    };
    let _ = writeln!(out, "  tie {effective_tie}");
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
    for eff in &spec.effects {
        let _ = write!(out, "  effect {}(", eff.name.node);
        for (i, p) in eff.params.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            let _ = write!(out, "{}: ", p.name.node);
            write_canonical_type(out, &p.ty.node);
        }
        out.push_str(")\n");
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

fn write_canonical_compose(
    out: &mut String,
    spec: &ComposeSpec,
    child_bids: &[(String, BehaviorId)],
    effective_max_hops: Option<u64>,
) {
    let _ = writeln!(out, "compose {} {{", spec.name.node);
    for (alias, bid) in child_bids {
        let _ = writeln!(out, "  use {alias}: behavior({})", bid.to_hex());
    }
    for r in &spec.routes {
        let src_p = r
            .src_params
            .iter()
            .map(|p| p.node.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let dst_a = r
            .dst_args
            .iter()
            .map(|a| a.node.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(
            out,
            "  route {}.{}({src_p}) -> {}.{}({dst_a})",
            r.src_alias.node, r.src_effect.node, r.dst_alias.node, r.dst_handler.node
        );
    }
    for eh in &spec.exposed_handlers {
        let _ = write!(out, "  expose on {}(", eh.name.node);
        for (i, p) in eh.params.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            let _ = write!(out, "{}: ", p.name.node);
            write_canonical_type(out, &p.ty.node);
        }
        let dst_a = eh
            .dst_args
            .iter()
            .map(|a| a.node.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(
            out,
            ") -> {}.{}({dst_a})",
            eh.dst_alias.node, eh.dst_handler.node
        );
    }
    for ee in &spec.exposed_effects {
        let ext = ee
            .external_name
            .as_ref()
            .map_or(ee.src_effect.node.as_str(), |s| s.node.as_str());
        let _ = writeln!(
            out,
            "  expose effect {}.{} as {ext}",
            ee.src_alias.node, ee.src_effect.node
        );
    }
    for inv in &spec.invariants {
        out.push_str("  invariant ");
        write_canonical_expr(out, &inv.node);
        out.push('\n');
    }
    if let Some(mh) = effective_max_hops.or_else(|| spec.max_hops.first().map(|m| m.node)) {
        let _ = writeln!(out, "  max_hops {mh}");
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
                let effective_tie = match tie {
                    None | Some(PickTiePolicy::Any) => "any",
                    Some(PickTiePolicy::Smallest) => "smallest",
                    Some(PickTiePolicy::Largest) => "largest",
                };
                let _ = write!(out, " tie {effective_tie}");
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
            HandlerStmt::Emit { port, args, .. } => {
                let _ = write!(out, "    emit {}(", port.node);
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    write_canonical_expr(out, &a.node);
                }
                out.push_str(")\n");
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
        Expr::FieldAccess { alias, field } => {
            let _ = write!(out, "{}.{}", alias.node, field.node);
        }
        Expr::Index { array, index } => {
            out.push_str(&array.node);
            out.push('[');
            write_canonical_expr(out, &index.node);
            out.push(']');
        }
        Expr::FieldIndex {
            alias,
            field,
            index,
        } => {
            let _ = write!(out, "{}.{}[", alias.node, field.node);
            write_canonical_expr(out, &index.node);
            out.push(']');
        }
        Expr::Len(a) => {
            let _ = write!(out, "len({})", a.node);
        }
        Expr::OldVar(v) => {
            let _ = write!(out, "old({})", v.node);
        }
        Expr::OldField { alias, field } => {
            let _ = write!(out, "old({}.{})", alias.node, field.node);
        }
        Expr::OldIndex { array, index } => {
            let _ = write!(out, "old({}[", array.node);
            write_canonical_expr(out, &index.node);
            out.push_str("])");
        }
        Expr::OldFieldIndex {
            alias,
            field,
            index,
        } => {
            let _ = write!(out, "old({}.{}[", alias.node, field.node);
            write_canonical_expr(out, &index.node);
            out.push_str("])");
        }
        Expr::Sum(a) => {
            let _ = write!(out, "sum({})", a.node);
        }
        Expr::SumField { alias, field } => {
            let _ = write!(out, "sum({}.{})", alias.node, field.node);
        }
        Expr::SumRange { var, lo, hi, body } => {
            let _ = write!(out, "sum({} in ", var.node);
            write_canonical_expr(out, &lo.node);
            out.push_str("..");
            write_canonical_expr(out, &hi.node);
            out.push_str(": ");
            write_canonical_expr(out, &body.node);
            out.push(')');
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
        Expr::Min { lhs, rhs } => {
            out.push_str("min(");
            write_canonical_expr(out, &lhs.node);
            out.push_str(", ");
            write_canonical_expr(out, &rhs.node);
            out.push(')');
        }
        Expr::Max { lhs, rhs } => {
            out.push_str("max(");
            write_canonical_expr(out, &lhs.node);
            out.push_str(", ");
            write_canonical_expr(out, &rhs.node);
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
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => {
            out.push_str("(if ");
            write_canonical_expr(out, &cond.node);
            out.push_str(" then ");
            write_canonical_expr(out, &then_branch.node);
            out.push_str(" else ");
            write_canonical_expr(out, &else_branch.node);
            out.push(')');
        }
        Expr::Let { var, value, body } => {
            let _ = write!(out, "(let {} = ", var.node);
            write_canonical_expr(out, &value.node);
            out.push_str(" in ");
            write_canonical_expr(out, &body.node);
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
                BinOp::BitOr => "|",
                BinOp::BitXor => "^",
                BinOp::BitAnd => "&",
                BinOp::Shl => "<<",
                BinOp::Shr => ">>",
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Mod => "%",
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
/// from the formal specification clauses (strictly ignoring comments and untrusted `label` prose).
pub fn render_english_audit(
    file: &SpecFile,
    lowered: &LoweredSpec,
    explicit_step_budget: Option<&BudgetExprAst>,
) -> String {
    let mut out = String::new();
    match lowered {
        LoweredSpec::Pure(_) => {
            if let Some(p) = file.items.iter().find_map(|item| match item {
                TopItem::Pure(p) => Some(p),
                _ => None,
            }) {
                render_pure_english(&mut out, p, lowered, explicit_step_budget);
            }
        }
        LoweredSpec::Machine(_) => {
            if let Some(m) = file.items.iter().find_map(|item| match item {
                TopItem::Machine(m) => Some(m),
                _ => None,
            }) {
                render_machine_english(&mut out, m, lowered, explicit_step_budget);
            }
        }
        LoweredSpec::Compose(_) => {
            if let Some(c) = file.items.iter().find_map(|item| match item {
                TopItem::Compose(c) => Some(c),
                _ => None,
            }) {
                render_compose_english(&mut out, c, lowered, explicit_step_budget);
            }
        }
    }
    out
}

fn render_pure_english(
    out: &mut String,
    spec: &PureSpec,
    lowered: &LoweredSpec,
    explicit_step_budget: Option<&BudgetExprAst>,
) {
    let _ = writeln!(out, "Pure specification \"{}\".", spec.name.node);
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
    for req in &spec.requires {
        let _ = writeln!(out, "Precondition: {}.", describe_expr(&req.node));
    }
    for e in &spec.ensures {
        let _ = writeln!(out, "Postcondition: {}.", describe_expr(&e.node));
    }
    let tie_desc = match spec.ties.first().map(|t| t.node) {
        Some(PureTiePolicy::Any) => "any valid output satisfying all postconditions",
        Some(PureTiePolicy::SmallestIndex) => "smallest matching index",
        Some(PureTiePolicy::LargestIndex) => "largest matching index",
        None => "any valid output satisfying all postconditions",
    };
    let _ = writeln!(out, "Tie-breaking: {tie_desc}.");
    render_budget_english(out, lowered.budget_expr(), None, explicit_step_budget);
    let _ = writeln!(
        out,
        "Constitutional guarantees (wrela v2): deterministic total execution, pointwise non-vacuity verified, flat-memory RV64IM ABI."
    );
}

fn render_machine_english(
    out: &mut String,
    spec: &MachineSpec,
    lowered: &LoweredSpec,
    explicit_step_budget: Option<&BudgetExprAst>,
) {
    let _ = writeln!(out, "State machine specification \"{}\".", spec.name.node);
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
    for eff in &spec.effects {
        let params_str = if eff.params.is_empty() {
            "no arguments".to_string()
        } else {
            eff.params
                .iter()
                .map(|p| format!("{} ({})", p.name.node, describe_type(&p.ty.node)))
                .collect::<Vec<_>>()
                .join(", ")
        };
        let _ = writeln!(out, "Effect port \"{}\" taking {}.", eff.name.node, params_str);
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
                        None | Some(PickTiePolicy::Any) => " (tie-breaking: any)",
                        Some(PickTiePolicy::Smallest) => " (tie-breaking: smallest)",
                        Some(PickTiePolicy::Largest) => " (tie-breaking: largest)",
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
                HandlerStmt::Emit { port, args, .. } => {
                    let args_str = args
                        .iter()
                        .map(|a| describe_expr(&a.node))
                        .collect::<Vec<_>>()
                        .join(", ");
                    let _ = writeln!(out, "  - Emits {}({args_str}).", port.node);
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
        out.push_str(
            "  - If any requirement or pick fails, rejects, atomically rolls back all state, and emits zero effects.\n",
        );
    }

    render_budget_english(
        out,
        lowered.budget_expr(),
        Some(lowered.max_effects()),
        explicit_step_budget,
    );
    let mut guarantees = vec![
        "deterministic total execution",
        "per-handler non-vacuity verified",
        "atomic rollback on rejection",
        "exact effect order",
    ];
    if spec
        .states
        .iter()
        .any(|s| s.durability == Durability::Durable)
    {
        guarantees.push("durable state committed before effects");
    }
    let _ = writeln!(
        out,
        "Constitutional guarantees (wrela v2): {}.",
        guarantees.join(", ")
    );
}

fn render_compose_english(
    out: &mut String,
    spec: &ComposeSpec,
    lowered: &LoweredSpec,
    explicit_step_budget: Option<&BudgetExprAst>,
) {
    let LoweredSpec::Compose(c) = lowered else {
        return;
    };
    let _ = writeln!(out, "Composed machine specification \"{}\".", spec.name.node);
    for (i, u) in spec.uses.iter().enumerate() {
        if let Some((_, bid)) = c.child_behavior_ids.get(i) {
            let _ = writeln!(
                out,
                "Child \"{}\" instantiating machine \"{}\" (BehaviorId {}).",
                u.alias.node,
                u.machine.node,
                bid.to_hex()
            );
        } else {
            let _ = writeln!(
                out,
                "Child \"{}\" instantiating machine \"{}\" (BehaviorId uncomputed).",
                u.alias.node, u.machine.node
            );
        }
    }
    for r in &spec.routes {
        let src_p = r
            .src_params
            .iter()
            .map(|p| p.node.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let dst_a = r
            .dst_args
            .iter()
            .map(|a| a.node.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(
            out,
            "Route {}.{}({src_p}) -> {}.{}({dst_a}).",
            r.src_alias.node, r.src_effect.node, r.dst_alias.node, r.dst_handler.node
        );
    }
    for eh in &spec.exposed_handlers {
        let params_str = if eh.params.is_empty() {
            "no arguments".to_string()
        } else {
            eh.params
                .iter()
                .map(|p| format!("{} ({})", p.name.node, describe_type(&p.ty.node)))
                .collect::<Vec<_>>()
                .join(", ")
        };
        let dst_a = eh
            .dst_args
            .iter()
            .map(|a| a.node.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(
            out,
            "Exposed handler \"{}\" taking {} -> {}.{}({dst_a}).",
            eh.name.node, params_str, eh.dst_alias.node, eh.dst_handler.node
        );
    }
    for ee in &spec.exposed_effects {
        let ext = ee
            .external_name
            .as_ref()
            .map_or(ee.src_effect.node.as_str(), |s| s.node.as_str());
        let _ = writeln!(
            out,
            "Exposed effect {}.{} as \"{}\".",
            ee.src_alias.node, ee.src_effect.node, ext
        );
    }
    for inv in &spec.invariants {
        let _ = writeln!(out, "Composite invariant: {}.", describe_expr(&inv.node));
    }
    let _ = writeln!(out, "Routing hop limit: at most {} hops.", c.max_hops);
    render_budget_english(
        out,
        lowered.budget_expr(),
        Some(lowered.max_effects()),
        explicit_step_budget,
    );
    let _ = writeln!(
        out,
        "Constitutional guarantees (wrela v2): deterministic depth-first routed execution, per-handler non-vacuity verified, atomic product-state rollback on rejection or hop overflow, exact external effect order."
    );
}

fn render_budget_english(
    out: &mut String,
    budget: BudgetExpr,
    max_effects: Option<u64>,
    explicit_step_budget: Option<&BudgetExprAst>,
) {
    let norm = budget.normalize();
    if explicit_step_budget.is_some() {
        let _ = writeln!(
            out,
            "Step budget: at most {}/{}*n + {}*log2(n) + {}*n^2 + {} steps.",
            norm.lin_num, norm.lin_den, norm.log_mul, norm.quad_mul, norm.const_val
        );
    } else {
        let _ = writeln!(
            out,
            "Step budget: default ({}/{}*n + {}*log2(n) + {}*n^2 + {} steps).",
            norm.lin_num, norm.lin_den, norm.log_mul, norm.quad_mul, norm.const_val
        );
    }
    if let Some(eff) = max_effects {
        let _ = writeln!(out, "Effect budget: at most {eff} effect record(s) per call.");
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
        Expr::FieldAccess { alias, field } => format!("{}.{}", alias.node, field.node),
        Expr::Index { array, index } => format!("{}[{}]", array.node, describe_expr(&index.node)),
        Expr::FieldIndex {
            alias,
            field,
            index,
        } => format!(
            "{}.{}[{}]",
            alias.node,
            field.node,
            describe_expr(&index.node)
        ),
        Expr::Len(a) => format!("length({})", a.node),
        Expr::OldVar(v) => format!("previous {}", v.node),
        Expr::OldField { alias, field } => format!("previous {}.{}", alias.node, field.node),
        Expr::OldIndex { array, index } => {
            format!("previous {}[{}]", array.node, describe_expr(&index.node))
        }
        Expr::OldFieldIndex {
            alias,
            field,
            index,
        } => format!(
            "previous {}.{}[{}]",
            alias.node,
            field.node,
            describe_expr(&index.node)
        ),
        Expr::Sum(a) => format!("wrapping 64-bit sum of {}", a.node),
        Expr::SumField { alias, field } => {
            format!("wrapping 64-bit sum of {}.{}", alias.node, field.node)
        }
        Expr::SumRange { var, lo, hi, body } => format!(
            "sum for {} in {}..{} of {}",
            var.node,
            describe_expr(&lo.node),
            describe_expr(&hi.node),
            describe_expr(&body.node)
        ),
        Expr::Bit { target, index } => format!(
            "bit {} of {}",
            describe_expr(&index.node),
            describe_expr(&target.node)
        ),
        Expr::SetBit { target, index } => format!(
            "{} with bit {} set",
            describe_expr(&target.node),
            describe_expr(&index.node)
        ),
        Expr::ClearBit { target, index } => format!(
            "{} with bit {} cleared",
            describe_expr(&target.node),
            describe_expr(&index.node)
        ),
        Expr::Popcount(target) => format!("popcount({})", describe_expr(&target.node)),
        Expr::Min { lhs, rhs } => format!(
            "min({}, {})",
            describe_expr(&lhs.node),
            describe_expr(&rhs.node)
        ),
        Expr::Max { lhs, rhs } => format!(
            "max({}, {})",
            describe_expr(&lhs.node),
            describe_expr(&rhs.node)
        ),
        Expr::Count { var, lo, hi, body } => format!(
            "count of {} in {}..{} where {}",
            var.node,
            describe_expr(&lo.node),
            describe_expr(&hi.node),
            describe_expr(&body.node)
        ),
        Expr::Not(inner) => format!("not ({})", describe_expr(&inner.node)),
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => format!(
            "(if {} then {} else {})",
            describe_expr(&cond.node),
            describe_expr(&then_branch.node),
            describe_expr(&else_branch.node)
        ),
        Expr::Let { var, value, body } => format!(
            "(let {} = {} in {})",
            var.node,
            describe_expr(&value.node),
            describe_expr(&body.node)
        ),
        Expr::Forall { var, lo, hi, body } => format!(
            "for all {} in {}..{}, {}",
            var.node,
            describe_expr(&lo.node),
            describe_expr(&hi.node),
            describe_expr(&body.node)
        ),
        Expr::Exists { var, lo, hi, body } => format!(
            "there exists {} in {}..{} such that {}",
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
                BinOp::Eq => format!("{l} == {r}"),
                BinOp::Ne => format!("{l} != {r}"),
                BinOp::Lt => format!("{l} < {r}"),
                BinOp::Le => format!("{l} <= {r}"),
                BinOp::Gt => format!("{l} > {r}"),
                BinOp::Ge => format!("{l} >= {r}"),
                BinOp::BitOr => format!("({l} | {r})"),
                BinOp::BitXor => format!("({l} ^ {r})"),
                BinOp::BitAnd => format!("({l} & {r})"),
                BinOp::Shl => format!("({l} << {r})"),
                BinOp::Shr => format!("({l} >> {r})"),
                BinOp::Add => format!("({l} + {r})"),
                BinOp::Sub => format!("({l} - {r})"),
                BinOp::Mul => format!("({l} * {r})"),
                BinOp::Div => format!("({l} / {r})"),
                BinOp::Mod => format!("({l} % {r})"),
            }
        }
    }
}
