#![forbid(unsafe_code)]

use std::path::Path;

pub mod assumptions;
pub mod ast;
pub mod audit;
pub mod authoring;
pub mod canonical;
pub mod checker;
pub mod lean_emit;
pub mod parser;
pub mod sha256;
pub mod token;
pub mod vocab;

pub use ast::{
    AssumeClause, AtMostClause, BinOp, BudgetClause, BudgetDim, BudgetExprAst, BudgetTerm,
    ChannelDecl, ChannelMode, ChunkStmt, ComposeEnsureClause, ComposeSpec, CriticBlock,
    CriticMetric, CrnRuleDecl, CrnSpec, DeadlineClause, DefDecl, DefaultEntry, DefaultKind,
    DefaultsBlock, DeployBlock, DeployMetricValue, DeployRequireClause, DimExpr, Durability,
    DurationLit, DurationUnit, EffectDecl, EntropyDecl, EnumDecl, EnumVariantDecl, EventDecl,
    ExposeEffectDecl, ExposeHandlerDecl, Expr, ExternPortDecl, FaultModel, HandlerStmt, HyperBody,
    HyperClause, HyperpropertyBlock, ImportDecl, InductiveDecl, InductiveRule, LValue,
    LValueSegment, MachineSpec, NetworkModel, NewChannelDecl, OdeClause, OnHandler, OptDirection,
    OptGoal, OptimizeClause, ParamDecl, PickTiePolicy, PlacementEntry, PopulationDecl,
    PrincipalDecl, ProtocolBlock, ProtocolStep, PureSpec, PureTiePolicy, RatLit, RecoverClause,
    RelateSpec, ReplyKind, RoundtripClause, RouteDecl, Secrecy, SizeLit, SizeUnit, Spanned,
    SpawnDecl, SpecError, SpecFile, StateDecl, StratifiedDecl, StreamChunk, StreamSpec, StructDecl,
    TargetClause, TargetOpt, TargetOptValue, TelemetryBlock, TopItem, TopologyBlock,
    TransportEntry, TypeExpr, UseDecl, UseVocabDecl, UtilityDecl, VarDecl, VocabBlock, VocabItem,
    WithinStepsBound, WithinStepsClause,
};
pub use audit::{
    AuditZoom, CheckedSpec, canonicalize_behavior, canonicalize_deploy, canonicalize_deploy_ext,
    compute_behavior_id, compute_behavior_id_ext, compute_compose_child_behavior_ids,
    compute_compose_child_behavior_ids_with_vocabs, compute_deploy_id, compute_deploy_id_ext,
    compute_deploy_id_tlv, deploy_wire_base_prefix_info, render_english_audit,
    render_english_audit_zoomed,
};
pub use checker::{
    ArithOp, BudgetExpr, CANONICAL_TARGETS, CheckOutput, CmpOp, DEFAULT_COMPOSE_BUDGET,
    DEFAULT_MACHINE_BUDGET, DEFAULT_MAX_HOPS, DEFAULT_PURE_BUDGET, DeployBudgetSpec,
    DeployOptimizeConfig, DeployTelemetryConfig, DeployTopologyConfig, EffectMeta,
    ExtendedSpecKind, ExtendedSpecMeta, ExternPortMeta, HandlerMeta, LoweredComposeSpec,
    LoweredEmitDef, LoweredExposedEffect, LoweredExposedHandler, LoweredExtBinOp,
    LoweredExtComposeSpec, LoweredExtCrnRule, LoweredExtCrnSpec, LoweredExtDefDecl,
    LoweredExtDurability, LoweredExtEffectDecl, LoweredExtEnumDecl, LoweredExtExposedHandler,
    LoweredExtExpr, LoweredExtExternPort, LoweredExtHandlerDef, LoweredExtHyperClause,
    LoweredExtLValue, LoweredExtMachineSpec, LoweredExtParamDecl, LoweredExtProtocolSpec,
    LoweredExtPureSpec, LoweredExtRecoverClause, LoweredExtRelateSpec, LoweredExtRoundtrip,
    LoweredExtRouteEdge, LoweredExtSecrecy, LoweredExtStateDecl, LoweredExtStmt,
    LoweredExtStreamSpec, LoweredExtStructDecl, LoweredExtType, LoweredExtUnOp, LoweredExtVarDecl,
    LoweredExtendedSpec, LoweredHandlerDef, LoweredMachineSpec, LoweredPickDef, LoweredPureSpec,
    LoweredRouteEdge, LoweredSpec, LoweredStateUpdate, MAX_ARRAY_LEN, MAX_BITSET_WIDTH,
    MAX_CHECK_DEPTH, MAX_EFFECT_ARGS, MAX_EFFECTS, MAX_HANDLER_ARGS, MAX_HOPS_LIMIT,
    MAX_PURE_ABI_ARGS, PureArrayMeta, StateFieldMeta, TiePolicy, Type, WExpr, WPred, ceil_div_u128,
    ceil_div_u128_exact, check_file, check_file_with_dir, gcd_u128, lower_ext_file, nat_log2,
    target_wire_id,
};
pub use lean_emit::{
    AxisBound, BULK_64M_MAX_PROGRAM_WORDS, CHALLENGE_DEF_NAMES, CHALLENGE_THEOREM_NAMES, CostBound,
    CostVec, LEAN_SPECIAL_CONSTS, MAX_EXT_PROGRAM_WORDS, MAX_PROGRAM_WORDS, PERMITTED_AXIOMS,
    STANDARD_16M_MAX_PROGRAM_WORDS, emit_challenge_lean, emit_ext_challenge_lean,
    emit_ext_deploy_budget_lean, emit_ext_refute_challenge_lean, emit_ext_spec_lean,
    emit_wrela_spec_lean, encode_behavior_wire, encode_behavior_wire_tlv,
    encode_behavior_wire_tlv_with_vocabs, encode_cost_bound_wire, encode_deploy_wire,
    encode_spec_wire,
};
pub use parser::{MAX_PARSE_DEPTH, parse_bytes, parse_source, parse_tokens};
pub use sha256::{BehaviorId, DeployId, Digest, DigestParseError, Hasher, sha256};
pub use token::{LexError, LexErrorKind, Span, Token, TokenKind, tokenize, tokenize_bytes};
pub use vocab::{ResolvedVocabs, resolve_vocabs_for_file};

/// Lexes, parses, typechecks, runs static dead-guard, vacuity, budget, composition,
/// linearity, secrecy, productivity, and stratification validation, directly lowers into
/// `LoweredSpec` + `ExtendedSpecMeta`, computes strictly separated `BehaviorId` and `DeployId`
/// digests, and renders the deterministic Zoomable Controlled-English audit.
pub fn check_source(source: &str, defaults_bytes: &[u8]) -> Result<CheckedSpec, SpecError> {
    check_source_with_dir(source, defaults_bytes, None)
}

/// Like [`check_source`], but also resolves sibling `vocab_*.wrela` files from `vocab_dir`
/// before falling back to embedded standard vocabularies.
pub fn check_source_with_dir(
    source: &str,
    defaults_bytes: &[u8],
    vocab_dir: Option<&Path>,
) -> Result<CheckedSpec, SpecError> {
    let ast = parse_source(source)?;
    finish_check_with_dir(ast, defaults_bytes, vocab_dir)
}

/// Validates UTF-8 on raw source bytes and runs the full Wrela frontend check pipeline.
pub fn check_bytes(source_bytes: &[u8], defaults_bytes: &[u8]) -> Result<CheckedSpec, SpecError> {
    check_bytes_with_dir(source_bytes, defaults_bytes, None)
}

/// Like [`check_bytes`], resolving sibling `vocab_*.wrela` files from `vocab_dir`.
pub fn check_bytes_with_dir(
    source_bytes: &[u8],
    defaults_bytes: &[u8],
    vocab_dir: Option<&Path>,
) -> Result<CheckedSpec, SpecError> {
    let ast = parse_bytes(source_bytes)?;
    finish_check_with_dir(ast, defaults_bytes, vocab_dir)
}

/// Reads a `.wrela` file from disk and checks it with automatic sibling `vocab_*.wrela` resolution
/// in its parent directory.
pub fn check_file_on_disk(path: &Path, defaults_bytes: &[u8]) -> Result<CheckedSpec, SpecError> {
    let bytes = std::fs::read(path).map_err(|err| SpecError::InvalidDomain {
        span: Span::new(1, 1, 0, 0),
        message: format!("failed to read spec file '{}': {err}", path.display()),
    })?;
    check_bytes_with_dir(&bytes, defaults_bytes, path.parent())
}

fn finish_check_with_dir(
    ast: SpecFile,
    defaults_bytes: &[u8],
    vocab_dir: Option<&Path>,
) -> Result<CheckedSpec, SpecError> {
    let mut checked = check_file_with_dir(&ast, vocab_dir)?;
    let resolved_vocabs = resolve_vocabs_for_file(&ast, vocab_dir)?;

    // Populate child BehaviorIds on compose specs before computing canonical behavior / audit.
    if let LoweredSpec::Compose(ref mut comp) = checked.lowered
        && let Some(compose_ast) = ast.items.iter().find_map(|item| match item {
            TopItem::Compose(c) => Some(c),
            _ => None,
        })
    {
        comp.child_behavior_ids = compute_compose_child_behavior_ids_with_vocabs(
            &ast,
            compose_ast,
            defaults_bytes,
            &resolved_vocabs.external_vocabs,
        );
    }

    let canonical_behavior =
        canonicalize_behavior(&ast, defaults_bytes, checked.effective_max_hops);

    let child_bids: &[(String, BehaviorId)] = match &checked.lowered {
        LoweredSpec::Compose(c) => &c.child_behavior_ids,
        _ => &[],
    };
    let beh_wire = encode_behavior_wire_tlv_with_vocabs(
        &ast,
        &checked.spec_meta,
        child_bids,
        checked.effective_max_hops,
        &resolved_vocabs.external_vocabs,
    );
    let behavior_id = compute_behavior_id_ext(defaults_bytes, &beh_wire);

    let canonical_deploy = if checked.spec_meta.is_extended {
        canonicalize_deploy_ext(
            &ast,
            &checked.lowered,
            checked.explicit_step_budget.as_ref(),
        )
    } else {
        canonicalize_deploy(&checked.lowered, checked.explicit_step_budget.as_ref())
    };
    let dep_wire = encode_deploy_wire(&ast, &checked.lowered, &checked.spec_meta);
    let (prefix_len, is_base_only) =
        deploy_wire_base_prefix_info(&ast, &checked.lowered, &checked.spec_meta);
    let deploy_id = compute_deploy_id_tlv(behavior_id, &dep_wire, prefix_len, is_base_only);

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
        spec_meta: checked.spec_meta,
        lowered_spec: checked.lowered_spec,
        deploy_budget: checked.deploy_budget,
        external_vocabs: resolved_vocabs.external_vocabs,
        vocab_source_paths: resolved_vocabs.disk_source_paths,
    })
}
