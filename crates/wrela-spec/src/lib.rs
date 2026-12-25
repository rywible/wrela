#![forbid(unsafe_code)]

pub mod ast;
pub mod canonical;
pub mod checker;
pub mod lean_emit;
pub mod parser;
pub mod sha256;
pub mod token;

pub use ast::{
    BinOp, BudgetClause, BudgetExprAst, BudgetTerm, ComposeSpec, DeployBlock, DimExpr, Durability,
    EffectDecl, ExposeEffectDecl, ExposeHandlerDecl, Expr, HandlerStmt, LValue, MachineSpec,
    OnHandler, ParamDecl, PickTiePolicy, PureSpec, PureTiePolicy, ReplyKind, RouteDecl, SpecError,
    SpecFile, Spanned, StateDecl, TopItem, TypeExpr, UseDecl, VarDecl,
};
pub use canonical::{
    CheckedSpec, canonicalize_behavior, canonicalize_deploy, compute_behavior_id,
    compute_compose_child_behavior_ids, compute_deploy_id, render_english_audit,
};
pub use checker::{
    ArithOp, BudgetExpr, CheckOutput, CmpOp, DEFAULT_COMPOSE_BUDGET, DEFAULT_MACHINE_BUDGET,
    DEFAULT_MAX_HOPS, DEFAULT_PURE_BUDGET, EffectMeta, HandlerMeta, LoweredComposeSpec,
    LoweredEmitDef, LoweredExposedEffect, LoweredExposedHandler, LoweredHandlerDef,
    LoweredMachineSpec, LoweredPickDef, LoweredPureSpec, LoweredRouteEdge, LoweredSpec,
    LoweredStateUpdate, MAX_ARRAY_LEN, MAX_BITSET_WIDTH, MAX_CHECK_DEPTH, MAX_EFFECT_ARGS,
    MAX_EFFECTS, MAX_HANDLER_ARGS, MAX_HOPS_LIMIT, MAX_PURE_ABI_ARGS, PureArrayMeta,
    StateFieldMeta, TiePolicy, Type, WExpr, WPred, ceil_div_u128, ceil_div_u128_exact, check_file,
    gcd_u128, nat_log2,
};
pub use lean_emit::{
    AxisBound, CHALLENGE_DEF_NAMES, CHALLENGE_THEOREM_NAMES, CostBound, CostVec,
    LEAN_SPECIAL_CONSTS, MAX_PROGRAM_WORDS, PERMITTED_AXIOMS, emit_challenge_lean,
    emit_wrela_spec_lean, encode_cost_bound_wire, encode_spec_wire,
};
pub use parser::{MAX_PARSE_DEPTH, parse_bytes, parse_source, parse_tokens};
pub use sha256::{BehaviorId, DeployId, Digest, DigestParseError, Hasher, sha256};
pub use token::{LexError, LexErrorKind, Span, Token, TokenKind, tokenize, tokenize_bytes};

/// Lexes, parses, typechecks, runs static dead-guard, vacuity, budget, and composition
/// validation, directly lowers into the open-world `LoweredSpec` AST, computes separated
/// `BehaviorId` and `DeployId` digests, and renders the deterministic controlled-English audit.
pub fn check_source(source: &str, defaults_bytes: &[u8]) -> Result<CheckedSpec, SpecError> {
    let ast = parse_source(source)?;
    finish_check(ast, defaults_bytes)
}

/// Validates UTF-8 on raw source bytes and runs the full Wrela v2 frontend check pipeline.
pub fn check_bytes(source_bytes: &[u8], defaults_bytes: &[u8]) -> Result<CheckedSpec, SpecError> {
    let ast = parse_bytes(source_bytes)?;
    finish_check(ast, defaults_bytes)
}

fn finish_check(ast: SpecFile, defaults_bytes: &[u8]) -> Result<CheckedSpec, SpecError> {
    let mut checked = check_file(&ast)?;

    // Populate child BehaviorIds on compose specs before computing canonical behavior / audit.
    if let LoweredSpec::Compose(ref mut comp) = checked.lowered
        && let Some(compose_ast) = ast.items.iter().find_map(|item| match item {
            TopItem::Compose(c) => Some(c),
            _ => None,
        })
    {
        comp.child_behavior_ids =
            compute_compose_child_behavior_ids(&ast, compose_ast, defaults_bytes);
    }

    let canonical_behavior =
        canonicalize_behavior(&ast, defaults_bytes, checked.effective_max_hops);
    let canonical_deploy =
        canonicalize_deploy(&checked.lowered, checked.explicit_step_budget.as_ref());
    let behavior_id = compute_behavior_id(defaults_bytes, &canonical_behavior);
    let deploy_id = compute_deploy_id(behavior_id, &canonical_deploy);
    let english_audit = render_english_audit(
        &ast,
        &checked.lowered,
        checked.explicit_step_budget.as_ref(),
    );

    Ok(CheckedSpec {
        ast,
        lowered: checked.lowered,
        behavior_id,
        deploy_id,
        canonical_behavior,
        canonical_deploy,
        english_audit,
    })
}
