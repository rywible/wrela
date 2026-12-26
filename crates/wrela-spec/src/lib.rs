#![forbid(unsafe_code)]

pub mod ast;
pub mod canonical;
pub mod checker;
pub mod lean_emit;
pub mod parser;
pub mod sha256;
pub mod token;

pub use ast::{
    AssumeClause, AtMostClause, BinOp, BudgetClause, BudgetDim, BudgetExprAst, BudgetTerm,
    ChannelDecl, ChannelMode, ChunkStmt, ComposeEnsureClause, ComposeSpec, CriticBlock,
    CriticMetric, CrnRuleDecl, CrnSpec, DeadlineClause, DefDecl, DeployBlock, DeployMetricValue,
    DeployRequireClause, DimExpr, Durability, DurationLit, DurationUnit, EffectDecl, EnumDecl,
    EnumVariantDecl, EntropyDecl, EventDecl, ExposeEffectDecl, ExposeHandlerDecl, Expr,
    ExternPortDecl, FaultModel, HandlerStmt, HyperBody, HyperClause, HyperpropertyBlock,
    ImportDecl, InductiveDecl, InductiveRule, LValue, LValueSegment, MachineSpec, NetworkModel,
    NewChannelDecl, OdeClause, OnHandler, OptDirection, OptGoal, OptimizeClause, ParamDecl,
    PickTiePolicy, PlacementEntry, PopulationDecl, PrincipalDecl, ProtocolBlock, ProtocolStep,
    PureSpec, PureTiePolicy, RatLit, RecoverClause, RelateSpec, ReplyKind, RoundtripClause,
    RouteDecl, Secrecy, SizeLit, SizeUnit, SpawnDecl, SpecError, SpecFile, Spanned, StateDecl,
    StratifiedDecl, StreamChunk, StreamSpec, StructDecl, TargetClause, TargetOpt, TargetOptValue,
    TelemetryBlock, TopItem, TopologyBlock, TransportEntry, TypeExpr, UseDecl, UseVocabDecl,
    UtilityDecl, VarDecl, VocabBlock, VocabItem, WithinStepsBound, WithinStepsClause,
};
pub use canonical::{
    AuditZoom, CheckedSpec, canonicalize_behavior, canonicalize_deploy, canonicalize_deploy_v3,
    compute_behavior_id, compute_behavior_id_v3, compute_compose_child_behavior_ids,
    compute_deploy_id, compute_deploy_id_v3, render_english_audit, render_english_audit_zoomed,
};
pub use checker::{
    ArithOp, BudgetExpr, CANONICAL_TARGETS, CheckOutput, CmpOp, DEFAULT_COMPOSE_BUDGET,
    DEFAULT_MACHINE_BUDGET, DEFAULT_MAX_HOPS, DEFAULT_PURE_BUDGET, DeployBudgetV3Spec,
    DeployOptimizeConfig, DeployTelemetryConfig, DeployTopologyConfig, EffectMeta,
    ExtendedSpecKind, ExternPortMeta, HandlerMeta, LoweredComposeSpec, LoweredEmitDef,
    LoweredExposedEffect, LoweredExposedHandler, LoweredHandlerDef, LoweredMachineSpec,
    LoweredPickDef, LoweredPureSpec, LoweredRouteEdge, LoweredSpec, LoweredSpecV3,
    LoweredStateUpdate, LoweredV3BinOp, LoweredV3ComposeSpec, LoweredV3CrnRule, LoweredV3CrnSpec,
    LoweredV3DefDecl, LoweredV3Durability, LoweredV3EffectDecl, LoweredV3EnumDecl,
    LoweredV3ExposedHandler, LoweredV3Expr, LoweredV3ExternPort, LoweredV3HandlerDef,
    LoweredV3HyperClause, LoweredV3LValue, LoweredV3MachineSpec, LoweredV3ParamDecl,
    LoweredV3ProtocolSpec, LoweredV3PureSpec, LoweredV3RecoverClause, LoweredV3RelateSpec,
    LoweredV3Roundtrip, LoweredV3RouteEdge, LoweredV3Secrecy, LoweredV3StateDecl, LoweredV3Stmt,
    LoweredV3StreamSpec, LoweredV3StructDecl, LoweredV3Type, LoweredV3UnOp, LoweredV3VarDecl,
    MAX_ARRAY_LEN, MAX_BITSET_WIDTH, MAX_CHECK_DEPTH, MAX_EFFECT_ARGS, MAX_EFFECTS,
    MAX_HANDLER_ARGS, MAX_HOPS_LIMIT, MAX_PURE_ABI_ARGS, PureArrayMeta, SpecV3Metadata,
    StateFieldMeta, TiePolicy, Type, WExpr, WPred, ceil_div_u128, ceil_div_u128_exact, check_file,
    gcd_u128, lower_v3_file, nat_log2, target_wire_id,
};
pub use lean_emit::{
    AxisBound, CHALLENGE_DEF_NAMES, CHALLENGE_THEOREM_NAMES, CostBound, CostVec,
    LEAN_SPECIAL_CONSTS, MAX_PROGRAM_WORDS, MAX_V3_PROGRAM_WORDS, PERMITTED_AXIOMS,
    emit_challenge_lean, emit_v3_challenge_lean, emit_v3_deploy_budget_lean,
    emit_v3_refute_challenge_lean, emit_v3_spec_lean, emit_wrela_spec_lean, encode_behavior_wire,
    encode_cost_bound_wire, encode_deploy_wire, encode_spec_wire,
};
pub use parser::{MAX_PARSE_DEPTH, parse_bytes, parse_source, parse_tokens};
pub use sha256::{BehaviorId, DeployId, Digest, DigestParseError, Hasher, sha256};
pub use token::{LexError, LexErrorKind, Span, Token, TokenKind, tokenize, tokenize_bytes};

/// Lexes, parses, typechecks, runs static dead-guard, vacuity, budget, composition,
/// linearity, secrecy, productivity, and stratification validation, directly lowers into
/// `LoweredSpec` + `SpecV3Metadata`, computes strictly separated `BehaviorId` and `DeployId`
/// digests, and renders the deterministic Zoomable Controlled-English audit.
pub fn check_source(source: &str, defaults_bytes: &[u8]) -> Result<CheckedSpec, SpecError> {
    let ast = parse_source(source)?;
    finish_check(ast, defaults_bytes)
}

/// Validates UTF-8 on raw source bytes and runs the full Wrela v2/v3/v4/v5 frontend check pipeline.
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

    let behavior_id = if checked.v3_meta.has_v3_plus_behavior {
        let beh_wire = encode_behavior_wire(&canonical_behavior, &checked.v3_meta);
        compute_behavior_id_v3(defaults_bytes, &beh_wire)
    } else {
        compute_behavior_id(defaults_bytes, &canonical_behavior)
    };

    let (canonical_deploy, deploy_id) = if checked.v3_meta.is_v3_plus {
        let canon = canonicalize_deploy_v3(
            &ast,
            &checked.lowered,
            checked.explicit_step_budget.as_ref(),
        );
        let dep_wire = encode_deploy_wire(&ast, &checked.lowered, &checked.v3_meta);
        let did = compute_deploy_id_v3(behavior_id, &canon, &dep_wire);
        (canon, did)
    } else {
        let canon = canonicalize_deploy(&checked.lowered, checked.explicit_step_budget.as_ref());
        let did = compute_deploy_id(behavior_id, &canon);
        (canon, did)
    };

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
        explicit_step_budget: checked.explicit_step_budget,
        v3_meta: checked.v3_meta,
        lowered_v3: checked.lowered_v3,
        deploy_budget_v3: checked.deploy_budget_v3,
    })
}
