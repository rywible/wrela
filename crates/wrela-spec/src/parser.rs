use crate::ast::{
    AssumeClause, AtMostClause, BinOp, BudgetClause, BudgetDim, BudgetExprAst, BudgetTerm,
    ChannelDecl, ChannelMode, ChunkStmt, ComposeEnsureClause, ComposeSpec, CriticBlock,
    CriticMetric, CrnRuleDecl, CrnSpec, DeadlineClause, DefDecl, DefaultEntry, DefaultKind,
    DefaultsBlock, DeployBlock, DeployMetricValue,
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
use crate::token::{Span, Token, TokenKind, tokenize, tokenize_bytes};

/// Maximum expression nesting depth accepted by the recursive-descent parser.
pub const MAX_PARSE_DEPTH: usize = 64;

/// Parses UTF-8 source text into a `SpecFile` AST.
pub fn parse_source(source: &str) -> Result<SpecFile, SpecError> {
    let tokens = tokenize(source)?;
    parse_tokens(&tokens)
}

/// Validates UTF-8 and parses raw source bytes into a `SpecFile` AST.
pub fn parse_bytes(bytes: &[u8]) -> Result<SpecFile, SpecError> {
    let tokens = tokenize_bytes(bytes)?;
    parse_tokens(&tokens)
}

static EOF_TOKEN: Token = Token {
    kind: TokenKind::Eof,
    span: Span::new(1, 1, 0, 0),
};

/// Parses a slice of tokens produced by `token::tokenize` into a `SpecFile` AST.
pub fn parse_tokens(tokens: &[Token]) -> Result<SpecFile, SpecError> {
    if tokens.is_empty() {
        return Err(SpecError::Parse {
            span: Span::new(1, 1, 0, 0),
            message: "empty token stream".to_string(),
        });
    }
    let mut parser = Parser::new(tokens);
    parser.parse_file()
}

struct Parser<'a> {
    tokens: &'a [Token],
    pos: usize,
    depth: usize,
    allow_struct_lit: bool,
    pending_gt: Option<Token>,
}

impl<'a> Parser<'a> {
    fn new(tokens: &'a [Token]) -> Self {
        Self {
            tokens,
            pos: 0,
            depth: 0,
            allow_struct_lit: true,
            pending_gt: None,
        }
    }

    fn enter_depth(&mut self, span: Span) -> Result<(), SpecError> {
        if self.depth >= MAX_PARSE_DEPTH {
            return Err(SpecError::Parse {
                span,
                message: format!("expression nesting depth exceeds limit ({MAX_PARSE_DEPTH})"),
            });
        }
        self.depth += 1;
        Ok(())
    }

    fn exit_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    fn peek(&self) -> &Token {
        if let Some(ref gt) = self.pending_gt {
            return gt;
        }
        self.tokens.get(self.pos).unwrap_or(&EOF_TOKEN)
    }

    fn peek_at(&self, delta: usize) -> &Token {
        if let Some(ref gt) = self.pending_gt {
            if delta == 0 {
                return gt;
            }
            return self.tokens.get(self.pos + delta - 1).unwrap_or(&EOF_TOKEN);
        }
        self.tokens.get(self.pos + delta).unwrap_or(&EOF_TOKEN)
    }

    fn bump(&mut self) -> Token {
        if let Some(gt) = self.pending_gt.take() {
            return gt;
        }
        let tok = self.tokens.get(self.pos).unwrap_or(&EOF_TOKEN).clone();
        if self.pos < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn check(&self, expected: &TokenKind) -> bool {
        &self.peek().kind == expected
    }

    fn check_ident(&self, expected: &str) -> bool {
        matches!(&self.peek().kind, TokenKind::Ident(s) if s == expected)
    }

    fn eat(&mut self, expected: &TokenKind) -> Option<Span> {
        if self.check(expected) {
            Some(self.bump().span)
        } else {
            None
        }
    }

    fn eat_ident(&mut self, expected: &str) -> Option<Span> {
        if self.check_ident(expected) {
            Some(self.bump().span)
        } else {
            None
        }
    }

    fn skip_semicolons(&mut self) {
        while self.eat(&TokenKind::Semicolon).is_some() {}
    }

    fn expect(&mut self, expected: &TokenKind, label: &str) -> Result<Span, SpecError> {
        if self.check(expected) {
            Ok(self.bump().span)
        } else {
            let tok = self.peek();
            Err(SpecError::Parse {
                span: tok.span,
                message: format!("expected {label}, found {:?}", tok.kind),
            })
        }
    }

    fn expect_contextual(&mut self, expected: &str) -> Result<Span, SpecError> {
        if self.check_ident(expected) {
            Ok(self.bump().span)
        } else {
            let tok = self.peek();
            Err(SpecError::Parse {
                span: tok.span,
                message: format!("expected '{expected}', found {:?}", tok.kind),
            })
        }
    }

    /// Consumes a closing `>` in generic type arguments, deterministically splitting `>>` (`Shr`)
    /// into two consecutive `>` tokens (matching Rust / C++11 and Grammar Spec Rule 8).
    fn expect_type_gt(&mut self) -> Result<Span, SpecError> {
        match self.peek().kind {
            TokenKind::Gt => Ok(self.bump().span),
            TokenKind::Shr => {
                let tok = self.bump();
                let first = Span::new(tok.span.line, tok.span.col, tok.span.offset, 1);
                let second = Span::new(
                    tok.span.line,
                    tok.span.col + 1,
                    tok.span.offset + 1,
                    1,
                );
                self.pending_gt = Some(Token {
                    kind: TokenKind::Gt,
                    span: second,
                });
                Ok(first)
            }
            _ => {
                let tok = self.peek();
                Err(SpecError::Parse {
                    span: tok.span,
                    message: format!("expected '>', found {:?}", tok.kind),
                })
            }
        }
    }

    fn expect_ident(&mut self, context: &str) -> Result<Spanned<String>, SpecError> {
        let tok = self.peek().clone();
        if let Some(name) = tok.kind.as_contextual_ident() {
            let name = name.to_string();
            self.bump();
            Ok(Spanned::new(name, tok.span))
        } else {
            Err(SpecError::Parse {
                span: tok.span,
                message: format!("expected {context} identifier, found {:?}", tok.kind),
            })
        }
    }

    fn expect_int(&mut self, context: &str) -> Result<Spanned<u64>, SpecError> {
        let tok = self.peek().clone();
        if let TokenKind::Int(v) = tok.kind {
            self.bump();
            Ok(Spanned::new(v, tok.span))
        } else {
            Err(SpecError::Parse {
                span: tok.span,
                message: format!("expected {context} integer literal, found {:?}", tok.kind),
            })
        }
    }

    fn expect_string(&mut self, context: &str) -> Result<Spanned<String>, SpecError> {
        let tok = self.peek().clone();
        if let TokenKind::Str(s) = tok.kind {
            self.bump();
            Ok(Spanned::new(s, tok.span))
        } else {
            Err(SpecError::Parse {
                span: tok.span,
                message: format!("expected {context} string literal, found {:?}", tok.kind),
            })
        }
    }

    fn parse_signed_int(&mut self, context: &str) -> Result<Spanned<i64>, SpecError> {
        if let Some(neg_span) = self.eat(&TokenKind::Minus) {
            let val = self.expect_int(context)?;
            let span = neg_span.merge(val.span);
            let signed = if val.node == (i64::MAX as u64) + 1 {
                i64::MIN
            } else {
                let pos = i64::try_from(val.node).map_err(|_| SpecError::Parse {
                    span,
                    message: format!("signed integer literal '-{}' overflows I64", val.node),
                })?;
                -pos
            };
            Ok(Spanned::new(signed, span))
        } else {
            let val = self.expect_int(context)?;
            let signed = i64::try_from(val.node).map_err(|_| SpecError::Parse {
                span: val.span,
                message: format!("signed integer literal '{}' overflows I64", val.node),
            })?;
            Ok(Spanned::new(signed, val.span))
        }
    }

    fn parse_rat_lit(&mut self, context: &str) -> Result<RatLit, SpecError> {
        let num = self.parse_signed_int(context)?;
        if self.eat(&TokenKind::Slash).is_some() {
            let den = self.expect_int("rational denominator")?;
            if den.node == 0 {
                return Err(SpecError::InvalidDomain {
                    span: den.span,
                    message: "rational denominator must be at least 1".to_string(),
                });
            }
            Ok(RatLit {
                num: num.node,
                den: den.node,
                span: num.span.merge(den.span),
            })
        } else {
            Ok(RatLit {
                num: num.node,
                den: 1,
                span: num.span,
            })
        }
    }

    fn parse_duration_unit_opt(&mut self) -> Option<(DurationUnit, Span)> {
        let tok = self.peek().clone();
        let unit = match &tok.kind {
            TokenKind::Ident(s) => match s.as_str() {
                "ns" => Some(DurationUnit::Ns),
                "us" => Some(DurationUnit::Us),
                "ms" => Some(DurationUnit::Ms),
                "s" => Some(DurationUnit::Sec),
                "min" => Some(DurationUnit::Min),
                "hours" => Some(DurationUnit::Hours),
                "days" => Some(DurationUnit::Days),
                _ => None,
            },
            TokenKind::KwMin => Some(DurationUnit::Min),
            _ => None,
        }?;
        self.bump();
        Some((unit, tok.span))
    }

    fn parse_size_unit_opt(&mut self) -> Option<(SizeUnit, Span)> {
        let tok = self.peek().clone();
        let unit = match &tok.kind {
            TokenKind::Ident(s) => match s.as_str() {
                "B" => Some(SizeUnit::B),
                "KiB" => Some(SizeUnit::KiB),
                "MiB" => Some(SizeUnit::MiB),
                "GiB" => Some(SizeUnit::GiB),
                "TiB" => Some(SizeUnit::TiB),
                _ => None,
            },
            _ => None,
        }?;
        self.bump();
        Some((unit, tok.span))
    }

    fn parse_duration_lit(&mut self, context: &str) -> Result<Spanned<DurationLit>, SpecError> {
        let val = self.expect_int(context)?;
        let Some((unit, unit_span)) = self.parse_duration_unit_opt() else {
            let tok = self.peek();
            return Err(SpecError::Parse {
                span: tok.span,
                message: format!(
                    "expected duration unit ('ns', 'us', 'ms', 's', 'min', 'hours', 'days'), found {:?}",
                    tok.kind
                ),
            });
        };
        let span = val.span.merge(unit_span);
        let lit = DurationLit {
            value: val.node,
            unit,
        };
        if lit.to_ns().is_none() || lit.to_secs().is_none() {
            return Err(SpecError::InvalidDomain {
                span,
                message: format!(
                    "duration literal '{} {}' overflows U64 nanoseconds",
                    lit.value,
                    lit.unit.as_str()
                ),
            });
        }
        Ok(Spanned::new(lit, span))
    }

    fn parse_size_lit(&mut self, context: &str) -> Result<Spanned<SizeLit>, SpecError> {
        let val = self.expect_int(context)?;
        let Some((unit, unit_span)) = self.parse_size_unit_opt() else {
            let tok = self.peek();
            return Err(SpecError::Parse {
                span: tok.span,
                message: format!(
                    "expected size unit ('B', 'KiB', 'MiB', 'GiB', 'TiB'), found {:?}",
                    tok.kind
                ),
            });
        };
        let span = val.span.merge(unit_span);
        let lit = SizeLit {
            value: val.node,
            unit,
        };
        if lit.to_bytes().is_none() {
            return Err(SpecError::InvalidDomain {
                span,
                message: format!(
                    "size literal '{} {}' overflows U64 bytes",
                    lit.value,
                    lit.unit.as_str()
                ),
            });
        }
        Ok(Spanned::new(lit, span))
    }

    // -----------------------------------------------------------------------
    // File & Top-Level Items
    // -----------------------------------------------------------------------

    fn parse_file(&mut self) -> Result<SpecFile, SpecError> {
        let mut items = Vec::new();
        self.skip_semicolons();
        while !self.check(&TokenKind::Eof) {
            match self.peek().kind {
                TokenKind::KwDefaults => {
                    items.push(TopItem::Defaults(self.parse_defaults_block()?))
                }
                TokenKind::KwImport => items.push(TopItem::Import(self.parse_import_decl()?)),
                TokenKind::KwUse => items.push(TopItem::UseVocab(self.parse_use_vocab_clause()?)),
                TokenKind::KwStratified => {
                    items.push(TopItem::Stratified(self.parse_stratified_decl()?))
                }
                TokenKind::KwParam => items.push(TopItem::Param(self.parse_param_decl()?)),
                TokenKind::KwPrincipal => {
                    items.push(TopItem::Principal(self.parse_principal_decl()?))
                }
                TokenKind::KwVocab => items.push(TopItem::Vocab(self.parse_vocab_block()?)),
                TokenKind::KwExtern => {
                    items.push(TopItem::ExternPort(self.parse_extern_port_decl()?))
                }
                TokenKind::KwLinear | TokenKind::KwStruct => {
                    items.push(TopItem::Struct(self.parse_struct_decl()?))
                }
                TokenKind::KwEnum => items.push(TopItem::Enum(self.parse_enum_decl()?)),
                TokenKind::KwDef => items.push(TopItem::Def(self.parse_def_decl()?)),
                TokenKind::KwInductive => {
                    items.push(TopItem::Inductive(self.parse_inductive_decl()?))
                }
                TokenKind::KwSpec => items.push(TopItem::Pure(self.parse_pure_spec()?)),
                TokenKind::KwRelate => items.push(TopItem::Relate(self.parse_relate_spec()?)),
                TokenKind::KwStream => items.push(TopItem::Stream(self.parse_stream_spec()?)),
                TokenKind::KwMachine => items.push(TopItem::Machine(self.parse_machine_spec()?)),
                TokenKind::KwProtocol => {
                    items.push(TopItem::Protocol(self.parse_protocol_block()?))
                }
                TokenKind::KwAsync | TokenKind::KwCompose => {
                    items.push(TopItem::Compose(self.parse_compose_spec()?))
                }
                TokenKind::KwCrn => items.push(TopItem::Crn(self.parse_crn_spec()?)),
                TokenKind::KwHyperproperty => {
                    items.push(TopItem::Hyperproperty(self.parse_hyperproperty_block()?))
                }
                TokenKind::KwDeploy => items.push(TopItem::Deploy(self.parse_deploy_block()?)),
                _ => {
                    let tok = self.peek();
                    return Err(SpecError::Parse {
                        span: tok.span,
                        message: format!(
                            "expected top-level declaration ('defaults', 'spec', 'machine', 'compose', 'deploy', 'stream', 'relate', 'protocol', 'crn', 'vocab', 'struct', 'enum', 'def', 'inductive', 'param', 'extern', 'import', 'use vocab', 'principal', 'stratified', or 'hyperproperty'), found {:?}",
                            tok.kind
                        ),
                    });
                }
            }
            self.skip_semicolons();
        }
        if items.is_empty() {
            return Err(SpecError::Parse {
                span: self.peek().span,
                message: "empty specification file; expected 'spec', 'machine', or 'compose'"
                    .to_string(),
            });
        }
        Ok(SpecFile { items })
    }

    fn parse_defaults_block(&mut self) -> Result<DefaultsBlock, SpecError> {
        let start = self.expect(&TokenKind::KwDefaults, "'defaults'")?;
        let name = self.expect_ident("defaults block")?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut entries = Vec::new();
        self.skip_semicolons();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            let kind_tok = self.expect_ident("defaults entry kind ('core' or 'default')")?;
            let kind = match kind_tok.node.as_str() {
                "core" => DefaultKind::Core,
                "default" => DefaultKind::Default,
                other => {
                    return Err(SpecError::Parse {
                        span: kind_tok.span,
                        message: format!(
                            "expected 'core' or 'default' inside 'defaults' block, found '{other}'"
                        ),
                    });
                }
            };
            let entry_name = self.expect_ident("defaults flag")?;
            self.expect(&TokenKind::Eq, "'='")?;
            let (value, val_span) = if let Some(s) = self.eat(&TokenKind::KwTrue) {
                (true, s)
            } else if let Some(s) = self.eat(&TokenKind::KwFalse) {
                (false, s)
            } else {
                let tok = self.peek();
                return Err(SpecError::Parse {
                    span: tok.span,
                    message: format!(
                        "expected boolean literal ('true' or 'false') for defaults entry '{}', found {:?}",
                        entry_name.node, tok.kind
                    ),
                });
            };
            entries.push(DefaultEntry {
                kind,
                name: entry_name,
                value,
                span: kind_tok.span.merge(val_span),
            });
            self.skip_semicolons();
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(DefaultsBlock {
            name,
            entries,
            span: start.merge(end),
        })
    }

    fn parse_import_decl(&mut self) -> Result<ImportDecl, SpecError> {
        let start = self.expect(&TokenKind::KwImport, "'import'")?;
        let name = self.expect_ident("import module")?;
        let mut end = name.span;
        let alias = if self.eat(&TokenKind::KwAs).is_some() {
            let a = self.expect_ident("import alias")?;
            end = a.span;
            Some(a)
        } else {
            None
        };
        Ok(ImportDecl {
            name,
            alias,
            span: start.merge(end),
        })
    }

    fn parse_use_vocab_clause(&mut self) -> Result<UseVocabDecl, SpecError> {
        let start = self.expect(&TokenKind::KwUse, "'use'")?;
        self.expect(&TokenKind::KwVocab, "'vocab'")?;
        let name = self.expect_ident("vocab")?;
        let mut end = name.span;
        let alias = if self.eat(&TokenKind::KwAs).is_some() {
            let a = self.expect_ident("vocab alias")?;
            end = a.span;
            Some(a)
        } else {
            None
        };
        Ok(UseVocabDecl {
            name,
            alias,
            span: start.merge(end),
        })
    }

    fn parse_stratified_decl(&mut self) -> Result<StratifiedDecl, SpecError> {
        let start = self.expect(&TokenKind::KwStratified, "'stratified'")?;
        self.expect_contextual("level")?;
        let level = self.expect_int("stratification level")?;
        Ok(StratifiedDecl {
            level: level.node,
            span: start.merge(level.span),
        })
    }

    fn parse_principal_decl(&mut self) -> Result<PrincipalDecl, SpecError> {
        let start = self.expect(&TokenKind::KwPrincipal, "'principal'")?;
        let name = self.expect_ident("principal")?;
        let mut end = name.span;
        let count = if self.eat(&TokenKind::LBracket).is_some() {
            let dim = self.parse_dim_expr("principal count")?;
            end = self.expect(&TokenKind::RBracket, "']'")?;
            Some(dim)
        } else {
            None
        };
        Ok(PrincipalDecl {
            name,
            count,
            span: start.merge(end),
        })
    }

    fn parse_vocab_block(&mut self) -> Result<VocabBlock, SpecError> {
        let start = self.expect(&TokenKind::KwVocab, "'vocab'")?;
        let name = self.expect_ident("vocab")?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut items = Vec::new();
        self.skip_semicolons();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            match self.peek().kind {
                TokenKind::KwUse => items.push(VocabItem::UseVocab(self.parse_use_vocab_clause()?)),
                TokenKind::KwParam => items.push(VocabItem::Param(self.parse_param_decl()?)),
                TokenKind::KwLinear | TokenKind::KwStruct => {
                    items.push(VocabItem::Struct(self.parse_struct_decl()?))
                }
                TokenKind::KwEnum => items.push(VocabItem::Enum(self.parse_enum_decl()?)),
                TokenKind::KwDef => items.push(VocabItem::Def(self.parse_def_decl()?)),
                TokenKind::KwInductive => {
                    items.push(VocabItem::Inductive(self.parse_inductive_decl()?))
                }
                TokenKind::KwExtern => {
                    items.push(VocabItem::ExternPort(self.parse_extern_port_decl()?))
                }
                TokenKind::KwAssume => items.push(VocabItem::Assume(self.parse_assume_clause()?)),
                TokenKind::KwInvariant => {
                    self.bump();
                    items.push(VocabItem::Invariant(self.parse_expr()?));
                }
                TokenKind::KwLabel => {
                    let ls = self.bump().span;
                    let text = self.expect_string("label")?;
                    items.push(VocabItem::Label(Spanned::new(text.node, ls.merge(text.span))));
                }
                _ => {
                    let tok = self.peek();
                    return Err(SpecError::Parse {
                        span: tok.span,
                        message: format!("unexpected token {:?} inside 'vocab' block", tok.kind),
                    });
                }
            }
            self.skip_semicolons();
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(VocabBlock {
            name,
            items,
            span: start.merge(end),
        })
    }

    fn parse_struct_decl(&mut self) -> Result<StructDecl, SpecError> {
        let linear_span = self.eat(&TokenKind::KwLinear);
        let struct_span = self.expect(&TokenKind::KwStruct, "'struct'")?;
        let start = linear_span.unwrap_or(struct_span);
        let name = self.expect_ident("struct")?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut fields = Vec::new();
        self.skip_semicolons();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            let f_name = self.expect_ident("struct field")?;
            self.expect(&TokenKind::Colon, "':'")?;
            let f_ty = self.parse_graded_type()?;
            let f_span = f_name.span.merge(f_ty.span);
            fields.push(VarDecl {
                name: f_name,
                ty: f_ty,
                span: f_span,
            });
            self.eat(&TokenKind::Comma);
            self.skip_semicolons();
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(StructDecl {
            is_linear: linear_span.is_some(),
            name,
            fields,
            span: start.merge(end),
        })
    }

    fn parse_enum_decl(&mut self) -> Result<EnumDecl, SpecError> {
        let start = self.expect(&TokenKind::KwEnum, "'enum'")?;
        let name = self.expect_ident("enum")?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut variants = Vec::new();
        self.skip_semicolons();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            let v_name = self.expect_ident("enum variant")?;
            let mut v_end = v_name.span;
            let mut payload_types = Vec::new();
            if self.eat(&TokenKind::LParen).is_some() {
                if !self.check(&TokenKind::RParen) {
                    loop {
                        payload_types.push(self.parse_graded_type()?);
                        if self.eat(&TokenKind::Comma).is_none() {
                            break;
                        }
                        if self.check(&TokenKind::RParen) {
                            break;
                        }
                    }
                }
                v_end = self.expect(&TokenKind::RParen, "')'")?;
            }
            let v_span = v_name.span.merge(v_end);
            variants.push(EnumVariantDecl {
                name: v_name,
                payload_types,
                span: v_span,
            });
            self.eat(&TokenKind::Comma);
            self.skip_semicolons();
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(EnumDecl {
            name,
            variants,
            span: start.merge(end),
        })
    }

    fn parse_def_decl(&mut self) -> Result<DefDecl, SpecError> {
        let start = self.expect(&TokenKind::KwDef, "'def'")?;
        let name = self.expect_ident("def")?;
        self.expect(&TokenKind::LParen, "'('")?;
        let params = self.parse_param_list("def parameter")?;
        self.expect(&TokenKind::RParen, "')'")?;
        self.expect(&TokenKind::Arrow, "'->'")?;
        let ret_ty = self.parse_graded_type()?;
        self.expect(&TokenKind::Eq, "'='")?;
        let body = self.parse_expr()?;
        let span = start.merge(body.span);
        Ok(DefDecl {
            name,
            params,
            ret_ty,
            body,
            span,
        })
    }

    fn parse_inductive_decl(&mut self) -> Result<InductiveDecl, SpecError> {
        let start = self.expect(&TokenKind::KwInductive, "'inductive'")?;
        let name = self.expect_ident("inductive predicate")?;
        self.expect(&TokenKind::LParen, "'('")?;
        let params = self.parse_param_list("inductive parameter")?;
        self.expect(&TokenKind::RParen, "')'")?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut labels = Vec::new();
        let mut rules = Vec::new();
        self.skip_semicolons();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            match self.peek().kind {
                TokenKind::KwLabel => {
                    let ls = self.bump().span;
                    let text = self.expect_string("label")?;
                    labels.push(Spanned::new(text.node, ls.merge(text.span)));
                }
                TokenKind::KwCase => {
                    let cs = self.bump().span;
                    let r_name = self.expect_ident("inductive case")?;
                    self.expect(&TokenKind::Colon, "':'")?;
                    let body = self.parse_expr()?;
                    let span = cs.merge(body.span);
                    rules.push(InductiveRule {
                        name: r_name,
                        body,
                        span,
                    });
                }
                _ => {
                    let tok = self.peek();
                    return Err(SpecError::Parse {
                        span: tok.span,
                        message: format!(
                            "expected 'case' or 'label' inside 'inductive', found {:?}",
                            tok.kind
                        ),
                    });
                }
            }
            self.skip_semicolons();
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(InductiveDecl {
            name,
            params,
            labels,
            rules,
            span: start.merge(end),
        })
    }

    fn parse_extern_port_decl(&mut self) -> Result<ExternPortDecl, SpecError> {
        let start = self.expect(&TokenKind::KwExtern, "'extern'")?;
        self.expect(&TokenKind::KwPort, "'port'")?;
        let name = self.expect_ident("extern port")?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut effects = Vec::new();
        let mut events = Vec::new();
        let mut assumes = Vec::new();
        let mut labels = Vec::new();
        self.skip_semicolons();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            match self.peek().kind {
                TokenKind::KwEffect => effects.push(self.parse_effect_decl()?),
                TokenKind::KwEvent => events.push(self.parse_event_decl()?),
                TokenKind::KwAssume => assumes.push(self.parse_assume_clause()?),
                TokenKind::KwLabel => {
                    let ls = self.bump().span;
                    let text = self.expect_string("label")?;
                    labels.push(Spanned::new(text.node, ls.merge(text.span)));
                }
                _ => {
                    let tok = self.peek();
                    return Err(SpecError::Parse {
                        span: tok.span,
                        message: format!(
                            "expected 'effect', 'event', 'assume', or 'label' inside 'extern port', found {:?}",
                            tok.kind
                        ),
                    });
                }
            }
            self.skip_semicolons();
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(ExternPortDecl {
            name,
            effects,
            events,
            assumes,
            labels,
            span: start.merge(end),
        })
    }

    fn parse_event_decl(&mut self) -> Result<EventDecl, SpecError> {
        let start = self.expect(&TokenKind::KwEvent, "'event'")?;
        let name = self.expect_ident("event")?;
        self.expect(&TokenKind::LParen, "'('")?;
        let params = self.parse_param_list("event parameter")?;
        let end = self.expect(&TokenKind::RParen, "')'")?;
        Ok(EventDecl {
            name,
            params,
            span: start.merge(end),
        })
    }

    fn parse_assume_clause(&mut self) -> Result<AssumeClause, SpecError> {
        let start = self.expect(&TokenKind::KwAssume, "'assume'")?;
        let label = if matches!(self.peek().kind, TokenKind::Str(_)) {
            let s = self.expect_string("assume label")?;
            self.expect(&TokenKind::Colon, "':'")?;
            Some(s)
        } else {
            None
        };
        let expr = self.parse_expr()?;
        let span = start.merge(expr.span);
        Ok(AssumeClause { label, expr, span })
    }

    fn parse_entropy_decl(&mut self) -> Result<EntropyDecl, SpecError> {
        let start = self.expect(&TokenKind::KwEntropy, "'entropy'")?;
        let name = self.expect_ident("entropy tape")?;
        self.expect(&TokenKind::Colon, "':'")?;
        let mut end = self.expect(&TokenKind::KwEntropyType, "'Entropy'")?;
        let len = if self.eat(&TokenKind::LBracket).is_some() {
            let dim = self.parse_dim_expr("entropy length")?;
            end = self.expect(&TokenKind::RBracket, "']'")?;
            Some(dim)
        } else {
            None
        };
        Ok(EntropyDecl {
            name,
            len,
            span: start.merge(end),
        })
    }

    fn parse_ode_clause(&mut self) -> Result<OdeClause, SpecError> {
        let start = self.expect(&TokenKind::KwOde, "'ode'")?;
        self.expect_contextual("d")?;
        self.expect(&TokenKind::LParen, "'('")?;
        let var = self.expect_ident("ODE state variable")?;
        self.expect(&TokenKind::RParen, "')'")?;
        self.expect(&TokenKind::Slash, "'/'")?;
        self.expect_contextual("dt")?;
        self.expect(&TokenKind::EqEq, "'=='")?;
        let rhs = self.parse_expr()?;
        let span = start.merge(rhs.span);
        Ok(OdeClause { var, rhs, span })
    }

    fn parse_recover_clause(&mut self) -> Result<RecoverClause, SpecError> {
        let start = self.expect(&TokenKind::KwRecover, "'recover'")?;
        self.expect(&TokenKind::KwWithin, "'within'")?;
        let steps = self.expect_int("recover steps")?;
        let mut end = self.expect(&TokenKind::KwSteps, "'steps'")?;
        let via_handler = if self.eat(&TokenKind::KwVia).is_some() {
            let h = self.expect_ident("recovery handler")?;
            self.expect(&TokenKind::LParen, "'('")?;
            end = self.expect(&TokenKind::RParen, "')'")?;
            Some(h)
        } else {
            None
        };
        Ok(RecoverClause {
            steps: steps.node,
            via_handler,
            span: start.merge(end),
        })
    }

    fn parse_hyper_body(&mut self) -> Result<(HyperBody, Span), SpecError> {
        match self.peek().kind {
            TokenKind::KwForall => {
                let start = self.bump().span;
                let run1 = self.expect_ident("first run")?;
                self.expect(&TokenKind::Comma, "','")?;
                let run2 = self.expect_ident("second run")?;
                self.expect(&TokenKind::Colon, "':'")?;
                let body = self.parse_expr()?;
                let span = start.merge(body.span);
                Ok((
                    HyperBody::ForallRuns {
                        run1,
                        run2,
                        body: Box::new(body),
                    },
                    span,
                ))
            }
            TokenKind::KwConstantTime => {
                let span = self.bump().span;
                Ok((HyperBody::ConstantTime, span))
            }
            TokenKind::KwDiffPrivate => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let eps = self.parse_rat_lit("differential privacy epsilon")?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok((HyperBody::DiffPrivate(eps), start.merge(end)))
            }
            _ => {
                let tok = self.peek();
                Err(SpecError::Parse {
                    span: tok.span,
                    message: format!(
                        "expected 'forall run1, run2:', 'constant_time', or 'diff_private(...)', found {:?}",
                        tok.kind
                    ),
                })
            }
        }
    }

    fn parse_hyper_clause(&mut self) -> Result<HyperClause, SpecError> {
        let start = self.expect(&TokenKind::KwHyper, "'hyper'")?;
        let label = if matches!(self.peek().kind, TokenKind::Str(_)) {
            Some(self.expect_string("hyper label")?)
        } else {
            None
        };
        let (body, body_span) = self.parse_hyper_body()?;
        Ok(HyperClause {
            label,
            body,
            span: start.merge(body_span),
        })
    }

    fn parse_hyperproperty_block(&mut self) -> Result<HyperpropertyBlock, SpecError> {
        let start = self.expect(&TokenKind::KwHyperproperty, "'hyperproperty'")?;
        let name = self.expect_ident("hyperproperty")?;
        self.expect(&TokenKind::KwOn, "'on'")?;
        let target = self.expect_ident("hyperproperty target")?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut labels = Vec::new();
        self.skip_semicolons();
        while self.check(&TokenKind::KwLabel) {
            let ls = self.bump().span;
            let text = self.expect_string("label")?;
            labels.push(Spanned::new(text.node, ls.merge(text.span)));
            self.skip_semicolons();
        }
        let (body, _) = self.parse_hyper_body()?;
        self.skip_semicolons();
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(HyperpropertyBlock {
            name,
            target,
            labels,
            body,
            span: start.merge(end),
        })
    }

    // -----------------------------------------------------------------------
    // Core #1: Pure Spec, Core #2: Relate, Core #1: Stream
    // -----------------------------------------------------------------------

    fn parse_pure_spec(&mut self) -> Result<PureSpec, SpecError> {
        let start = self.expect(&TokenKind::KwSpec, "'spec'")?;
        let name = self.expect_ident("spec name")?;
        self.expect(&TokenKind::LBrace, "'{'")?;

        let mut vocab_uses = Vec::new();
        let mut params = Vec::new();
        let mut inputs = Vec::new();
        let mut outputs = Vec::new();
        let mut entropies = Vec::new();
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        let mut hypers = Vec::new();
        let mut ties = Vec::new();
        let mut budgets = Vec::new();
        let mut labels = Vec::new();

        self.skip_semicolons();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            match self.peek().kind {
                TokenKind::KwUse => vocab_uses.push(self.parse_use_vocab_clause()?),
                TokenKind::KwParam => params.push(self.parse_param_decl()?),
                TokenKind::KwInput => {
                    inputs.push(self.parse_var_decl(&TokenKind::KwInput, "'input'")?);
                }
                TokenKind::KwOutput => {
                    outputs.push(self.parse_var_decl(&TokenKind::KwOutput, "'output'")?);
                }
                TokenKind::KwEntropy => entropies.push(self.parse_entropy_decl()?),
                TokenKind::KwRequire => {
                    self.bump();
                    requires.push(self.parse_expr()?);
                }
                TokenKind::KwEnsure => {
                    self.bump();
                    ensures.push(self.parse_expr()?);
                }
                TokenKind::KwHyper => hypers.push(self.parse_hyper_clause()?),
                TokenKind::KwTie => {
                    let tie_start = self.bump().span;
                    let tok = self.peek().clone();
                    let policy = match tok.kind {
                        TokenKind::KwAny => PureTiePolicy::Any,
                        TokenKind::KwSmallestIndex => PureTiePolicy::SmallestIndex,
                        TokenKind::KwLargestIndex => PureTiePolicy::LargestIndex,
                        _ => {
                            return Err(SpecError::Parse {
                                span: tok.span,
                                message: format!(
                                    "expected 'any', 'smallest_index', or 'largest_index' after 'tie', found {:?}",
                                    tok.kind
                                ),
                            });
                        }
                    };
                    self.bump();
                    ties.push(Spanned::new(policy, tie_start.merge(tok.span)));
                }
                TokenKind::KwBudget => budgets.push(self.parse_budget_clause()?),
                TokenKind::KwLabel => {
                    let label_start = self.bump().span;
                    let text = self.expect_string("label")?;
                    labels.push(Spanned::new(text.node, label_start.merge(text.span)));
                }
                _ => {
                    let tok = self.peek();
                    return Err(SpecError::Parse {
                        span: tok.span,
                        message: format!(
                            "unexpected token {:?} inside 'spec' block; expected 'input', 'output', 'require', 'ensure', 'tie', 'budget', 'hyper', 'entropy', 'param', 'use vocab', or 'label'",
                            tok.kind
                        ),
                    });
                }
            }
            self.skip_semicolons();
        }

        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(PureSpec {
            name,
            vocab_uses,
            params,
            inputs,
            outputs,
            entropies,
            requires,
            ensures,
            hypers,
            ties,
            budgets,
            labels,
            span: start.merge(end),
        })
    }

    fn parse_relate_spec(&mut self) -> Result<RelateSpec, SpecError> {
        let start = self.expect(&TokenKind::KwRelate, "'relate'")?;
        let name = self.expect_ident("relate name")?;
        self.expect(&TokenKind::LParen, "'('")?;
        let lhs_name = self.expect_ident("relate lhs")?;
        self.expect(&TokenKind::Colon, "':'")?;
        let lhs_ty = self.parse_graded_type()?;
        let lhs_span = lhs_name.span.merge(lhs_ty.span);
        let lhs = VarDecl {
            name: lhs_name,
            ty: lhs_ty,
            span: lhs_span,
        };
        self.expect(&TokenKind::Comma, "','")?;
        let rhs_name = self.expect_ident("relate rhs")?;
        self.expect(&TokenKind::Colon, "':'")?;
        let rhs_ty = self.parse_graded_type()?;
        let rhs_span = rhs_name.span.merge(rhs_ty.span);
        let rhs = VarDecl {
            name: rhs_name,
            ty: rhs_ty,
            span: rhs_span,
        };
        self.expect(&TokenKind::RParen, "')'")?;
        self.expect(&TokenKind::LBrace, "'{'")?;

        let mut vocab_uses = Vec::new();
        let mut params = Vec::new();
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        let mut roundtrips = Vec::new();
        let mut hypers = Vec::new();
        let mut labels = Vec::new();

        self.skip_semicolons();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            match self.peek().kind {
                TokenKind::KwUse => vocab_uses.push(self.parse_use_vocab_clause()?),
                TokenKind::KwParam => params.push(self.parse_param_decl()?),
                TokenKind::KwRequire => {
                    self.bump();
                    requires.push(self.parse_expr()?);
                }
                TokenKind::KwEnsure => {
                    self.bump();
                    ensures.push(self.parse_expr()?);
                }
                TokenKind::KwRoundtrip => {
                    let rt_start = self.bump().span;
                    let rt_name = self.expect_ident("roundtrip")?;
                    self.expect(&TokenKind::Colon, "':'")?;
                    let expr = self.parse_expr()?;
                    let span = rt_start.merge(expr.span);
                    roundtrips.push(RoundtripClause {
                        name: rt_name,
                        expr,
                        span,
                    });
                }
                TokenKind::KwHyper => hypers.push(self.parse_hyper_clause()?),
                TokenKind::KwLabel => {
                    let ls = self.bump().span;
                    let text = self.expect_string("label")?;
                    labels.push(Spanned::new(text.node, ls.merge(text.span)));
                }
                _ => {
                    let tok = self.peek();
                    return Err(SpecError::Parse {
                        span: tok.span,
                        message: format!("unexpected token {:?} inside 'relate' block", tok.kind),
                    });
                }
            }
            self.skip_semicolons();
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(RelateSpec {
            name,
            lhs,
            rhs,
            vocab_uses,
            params,
            requires,
            ensures,
            roundtrips,
            hypers,
            labels,
            span: start.merge(end),
        })
    }

    fn parse_stream_spec(&mut self) -> Result<StreamSpec, SpecError> {
        let start = self.expect(&TokenKind::KwStream, "'stream'")?;
        let name = self.expect_ident("stream name")?;
        self.expect(&TokenKind::LBrace, "'{'")?;

        let mut vocab_uses = Vec::new();
        let mut params = Vec::new();
        let mut states = Vec::new();
        let mut inputs = Vec::new();
        let mut outputs = Vec::new();
        let mut entropies = Vec::new();
        let mut invariants = Vec::new();
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        let mut chunk: Option<StreamChunk> = None;
        let mut within_steps: Option<WithinStepsClause> = None;
        let mut hypers = Vec::new();
        let mut labels = Vec::new();

        self.skip_semicolons();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            match self.peek().kind {
                TokenKind::KwUse => vocab_uses.push(self.parse_use_vocab_clause()?),
                TokenKind::KwParam => params.push(self.parse_param_decl()?),
                TokenKind::KwState => states.push(self.parse_state_decl()?),
                TokenKind::KwInput => {
                    inputs.push(self.parse_var_decl(&TokenKind::KwInput, "'input'")?);
                }
                TokenKind::KwOutput => {
                    outputs.push(self.parse_var_decl(&TokenKind::KwOutput, "'output'")?);
                }
                TokenKind::KwEntropy => entropies.push(self.parse_entropy_decl()?),
                TokenKind::KwInvariant => {
                    self.bump();
                    invariants.push(self.parse_expr()?);
                }
                TokenKind::KwRequire => {
                    self.bump();
                    requires.push(self.parse_expr()?);
                }
                TokenKind::KwEnsure => {
                    self.bump();
                    ensures.push(self.parse_expr()?);
                }
                TokenKind::KwOn => {
                    let parsed_chunk = self.parse_stream_chunk()?;
                    if chunk.is_some() {
                        return Err(SpecError::Parse {
                            span: parsed_chunk.span,
                            message: "stream may declare at most one 'on chunk' block".to_string(),
                        });
                    }
                    chunk = Some(parsed_chunk);
                }
                TokenKind::KwWithin => {
                    let ws = self.parse_within_steps_clause()?;
                    if within_steps.is_some() {
                        return Err(SpecError::Parse {
                            span: ws.span,
                            message: "stream has duplicate 'within ... steps' clause".to_string(),
                        });
                    }
                    within_steps = Some(ws);
                }
                TokenKind::KwHyper => hypers.push(self.parse_hyper_clause()?),
                TokenKind::KwLabel => {
                    let ls = self.bump().span;
                    let text = self.expect_string("label")?;
                    labels.push(Spanned::new(text.node, ls.merge(text.span)));
                }
                _ => {
                    let tok = self.peek();
                    return Err(SpecError::Parse {
                        span: tok.span,
                        message: format!("unexpected token {:?} inside 'stream' block", tok.kind),
                    });
                }
            }
            self.skip_semicolons();
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(StreamSpec {
            name,
            vocab_uses,
            params,
            states,
            inputs,
            outputs,
            entropies,
            invariants,
            requires,
            ensures,
            chunk,
            within_steps,
            hypers,
            labels,
            span: start.merge(end),
        })
    }

    fn parse_stream_chunk(&mut self) -> Result<StreamChunk, SpecError> {
        let start = self.expect(&TokenKind::KwOn, "'on'")?;
        self.expect_contextual("chunk")?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut body = Vec::new();
        self.skip_semicolons();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            match self.peek().kind {
                TokenKind::KwRequire => {
                    self.bump();
                    body.push(ChunkStmt::Require(self.parse_expr()?));
                }
                TokenKind::KwLet => {
                    let ls = self.bump().span;
                    let name = self.expect_ident("let variable")?;
                    self.expect(&TokenKind::Eq, "'='")?;
                    let value = self.parse_expr()?;
                    let span = ls.merge(value.span);
                    body.push(ChunkStmt::Let { name, value, span });
                }
                TokenKind::KwNext => {
                    let ns = self.bump().span;
                    let target = self.parse_lvalue()?;
                    self.expect(&TokenKind::Eq, "'='")?;
                    let value = self.parse_expr()?;
                    let span = ns.merge(value.span);
                    body.push(ChunkStmt::Next {
                        target,
                        value,
                        span,
                    });
                }
                TokenKind::KwEnsure => {
                    self.bump();
                    body.push(ChunkStmt::Ensure(self.parse_expr()?));
                }
                TokenKind::KwEmit => {
                    let es = self.bump().span;
                    let port = self.expect_ident("effect port")?;
                    self.expect(&TokenKind::LParen, "'('")?;
                    let args = self.parse_expr_list_until(&TokenKind::RParen)?;
                    let end = self.expect(&TokenKind::RParen, "')'")?;
                    body.push(ChunkStmt::Emit {
                        port,
                        args,
                        span: es.merge(end),
                    });
                }
                TokenKind::KwReply => {
                    let rs = self.bump().span;
                    let value = self.parse_expr()?;
                    let span = rs.merge(value.span);
                    body.push(ChunkStmt::Reply { value, span });
                }
                TokenKind::KwLabel => {
                    let ls = self.bump().span;
                    let text = self.expect_string("label")?;
                    body.push(ChunkStmt::Label(Spanned::new(
                        text.node,
                        ls.merge(text.span),
                    )));
                }
                _ => {
                    let tok = self.peek();
                    return Err(SpecError::Parse {
                        span: tok.span,
                        message: format!(
                            "unexpected token {:?} inside 'on chunk' block",
                            tok.kind
                        ),
                    });
                }
            }
            self.skip_semicolons();
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(StreamChunk {
            body,
            span: start.merge(end),
        })
    }

    fn parse_within_steps_clause(&mut self) -> Result<WithinStepsClause, SpecError> {
        let start = self.expect(&TokenKind::KwWithin, "'within'")?;
        let bound = if self.eat(&TokenKind::KwUnbounded).is_some() {
            WithinStepsBound::Unbounded
        } else {
            WithinStepsBound::Finite(self.parse_budget_expr()?)
        };
        let end = self.expect(&TokenKind::KwSteps, "'steps'")?;
        Ok(WithinStepsClause {
            bound,
            span: start.merge(end),
        })
    }

    // -----------------------------------------------------------------------
    // Core #4: Machine & Protocol
    // -----------------------------------------------------------------------

    fn parse_machine_spec(&mut self) -> Result<MachineSpec, SpecError> {
        let start = self.expect(&TokenKind::KwMachine, "'machine'")?;
        let name = self.expect_ident("machine name")?;
        self.expect(&TokenKind::LBrace, "'{'")?;

        let mut vocab_uses = Vec::new();
        let mut params = Vec::new();
        let mut states = Vec::new();
        let mut entropies = Vec::new();
        let mut effects = Vec::new();
        let mut extern_ports = Vec::new();
        let mut assumes = Vec::new();
        let mut odes = Vec::new();
        let mut recovers = Vec::new();
        let mut invariants = Vec::new();
        let mut hypers = Vec::new();
        let mut handlers = Vec::new();
        let mut budgets = Vec::new();
        let mut labels = Vec::new();

        self.skip_semicolons();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            match self.peek().kind {
                TokenKind::KwUse => vocab_uses.push(self.parse_use_vocab_clause()?),
                TokenKind::KwParam => params.push(self.parse_param_decl()?),
                TokenKind::KwState => states.push(self.parse_state_decl()?),
                TokenKind::KwEntropy => entropies.push(self.parse_entropy_decl()?),
                TokenKind::KwEffect => effects.push(self.parse_effect_decl()?),
                TokenKind::KwExtern => extern_ports.push(self.parse_extern_port_decl()?),
                TokenKind::KwAssume => assumes.push(self.parse_assume_clause()?),
                TokenKind::KwOde => odes.push(self.parse_ode_clause()?),
                TokenKind::KwRecover => recovers.push(self.parse_recover_clause()?),
                TokenKind::KwInvariant => {
                    self.bump();
                    invariants.push(self.parse_expr()?);
                }
                TokenKind::KwHyper => hypers.push(self.parse_hyper_clause()?),
                TokenKind::KwOn => handlers.push(self.parse_on_handler()?),
                TokenKind::KwBudget => budgets.push(self.parse_budget_clause()?),
                TokenKind::KwLabel => {
                    let label_start = self.bump().span;
                    let text = self.expect_string("label")?;
                    labels.push(Spanned::new(text.node, label_start.merge(text.span)));
                }
                _ => {
                    let tok = self.peek();
                    return Err(SpecError::Parse {
                        span: tok.span,
                        message: format!(
                            "unexpected token {:?} inside 'machine' block",
                            tok.kind
                        ),
                    });
                }
            }
            self.skip_semicolons();
        }

        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(MachineSpec {
            name,
            vocab_uses,
            params,
            states,
            entropies,
            effects,
            extern_ports,
            assumes,
            odes,
            recovers,
            invariants,
            hypers,
            handlers,
            budgets,
            labels,
            span: start.merge(end),
        })
    }

    fn parse_protocol_block(&mut self) -> Result<ProtocolBlock, SpecError> {
        let start = self.expect(&TokenKind::KwProtocol, "'protocol'")?;
        let name = self.expect_ident("protocol name")?;
        self.expect(&TokenKind::LBrace, "'{'")?;

        let mut vocab_uses = Vec::new();
        let mut params = Vec::new();
        let mut roles = Vec::new();
        let mut states = Vec::new();
        let mut effects = Vec::new();
        let mut invariants = Vec::new();
        let mut hypers = Vec::new();
        let mut steps = Vec::new();
        let mut labels = Vec::new();

        self.skip_semicolons();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            match &self.peek().kind {
                TokenKind::KwUse => vocab_uses.push(self.parse_use_vocab_clause()?),
                TokenKind::KwParam => params.push(self.parse_param_decl()?),
                TokenKind::KwRole => {
                    self.bump();
                    roles.push(self.expect_ident("protocol role")?);
                }
                TokenKind::KwState => states.push(self.parse_state_decl()?),
                TokenKind::KwEffect => effects.push(self.parse_effect_decl()?),
                TokenKind::KwInvariant => {
                    self.bump();
                    invariants.push(self.parse_expr()?);
                }
                TokenKind::KwHyper => hypers.push(self.parse_hyper_clause()?),
                TokenKind::Ident(s) if s == "step" => steps.push(self.parse_protocol_step()?),
                TokenKind::KwLabel => {
                    let ls = self.bump().span;
                    let text = self.expect_string("label")?;
                    labels.push(Spanned::new(text.node, ls.merge(text.span)));
                }
                _ => {
                    let tok = self.peek();
                    return Err(SpecError::Parse {
                        span: tok.span,
                        message: format!(
                            "unexpected token {:?} inside 'protocol' block",
                            tok.kind
                        ),
                    });
                }
            }
            self.skip_semicolons();
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(ProtocolBlock {
            name,
            vocab_uses,
            params,
            roles,
            states,
            effects,
            invariants,
            hypers,
            steps,
            labels,
            span: start.merge(end),
        })
    }

    fn parse_protocol_step(&mut self) -> Result<ProtocolStep, SpecError> {
        let start = self.expect_contextual("step")?;
        let name = self.expect_ident("protocol step")?;
        self.expect(&TokenKind::KwFrom, "'from'")?;
        let from_role = self.expect_ident("source role")?;
        self.expect(&TokenKind::KwTo, "'to'")?;
        let mut to_roles = vec![self.expect_ident("target role")?];
        while self.eat(&TokenKind::Comma).is_some() {
            to_roles.push(self.expect_ident("target role")?);
        }
        self.expect(&TokenKind::LParen, "'('")?;
        let params = self.parse_param_list("protocol step parameter")?;
        self.expect(&TokenKind::RParen, "')'")?;
        self.expect(&TokenKind::Arrow, "'->'")?;
        self.expect(&TokenKind::KwResult, "'Result'")?;
        self.expect(&TokenKind::Lt, "'<'")?;
        let ok_type = self.parse_graded_type()?;
        self.expect(&TokenKind::Comma, "','")?;
        self.expect(&TokenKind::KwRejectType, "'Reject'")?;
        self.expect_type_gt()?;
        self.expect(&TokenKind::LBrace, "'{'")?;

        let mut whens = Vec::new();
        let mut body = Vec::new();
        self.skip_semicolons();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            if self.eat(&TokenKind::KwWhen).is_some() {
                whens.push(self.parse_expr()?);
            } else {
                body.push(self.parse_handler_stmt()?);
            }
            self.skip_semicolons();
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(ProtocolStep {
            name,
            from_role,
            to_roles,
            params,
            ok_type,
            whens,
            body,
            span: start.merge(end),
        })
    }

    // -----------------------------------------------------------------------
    // Core #5: Compose (sync v2 + async v4)
    // -----------------------------------------------------------------------

    fn parse_compose_spec(&mut self) -> Result<ComposeSpec, SpecError> {
        let async_span = self.eat(&TokenKind::KwAsync);
        let compose_span = self.expect(&TokenKind::KwCompose, "'compose'")?;
        let start = async_span.unwrap_or(compose_span);
        let name = self.expect_ident("compose name")?;
        self.expect(&TokenKind::LBrace, "'{'")?;

        let mut vocab_uses = Vec::new();
        let mut uses = Vec::new();
        let mut principals = Vec::new();
        let mut channels = Vec::new();
        let mut new_channels = Vec::new();
        let mut spawns = Vec::new();
        let mut fault_model = None;
        let mut network_model = None;
        let mut at_most = Vec::new();
        let mut routes = Vec::new();
        let mut exposed_handlers = Vec::new();
        let mut exposed_effects = Vec::new();
        let mut utilities = Vec::new();
        let mut ensures = Vec::new();
        let mut refines = Vec::new();
        let mut invariants = Vec::new();
        let mut hypers = Vec::new();
        let mut max_hops = Vec::new();
        let mut budgets = Vec::new();
        let mut labels = Vec::new();

        self.skip_semicolons();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            match &self.peek().kind {
                TokenKind::KwUse if self.peek_at(1).kind == TokenKind::KwVocab => {
                    vocab_uses.push(self.parse_use_vocab_clause()?);
                }
                TokenKind::KwUse => {
                    let u_start = self.bump().span;
                    let alias = self.expect_ident("child alias")?;
                    self.expect(&TokenKind::Colon, "':'")?;
                    let machine = self.expect_ident("machine name")?;
                    let span = u_start.merge(machine.span);
                    uses.push(UseDecl {
                        alias,
                        machine,
                        span,
                    });
                }
                TokenKind::KwPrincipal => principals.push(self.parse_principal_decl()?),
                TokenKind::Ident(s) if s == "channel" => {
                    channels.push(self.parse_channel_decl()?);
                }
                TokenKind::KwNew => {
                    let ns = self.bump().span;
                    let ch_name = self.expect_ident("channel name")?;
                    self.expect(&TokenKind::Colon, "':'")?;
                    self.expect(&TokenKind::KwChan, "'Chan'")?;
                    self.expect(&TokenKind::Lt, "'<'")?;
                    let elem_ty = self.parse_graded_type()?;
                    let end = self.expect_type_gt()?;
                    new_channels.push(NewChannelDecl {
                        name: ch_name,
                        elem_ty,
                        span: ns.merge(end),
                    });
                }
                TokenKind::KwSpawn => {
                    let ss = self.bump().span;
                    let alias = self.expect_ident("spawn alias")?;
                    self.expect(&TokenKind::Colon, "':'")?;
                    let machine = self.expect_ident("spawn machine")?;
                    self.expect(&TokenKind::LParen, "'('")?;
                    let args = self.parse_expr_list_until(&TokenKind::RParen)?;
                    let end = self.expect(&TokenKind::RParen, "')'")?;
                    spawns.push(SpawnDecl {
                        alias,
                        machine,
                        args,
                        span: ss.merge(end),
                    });
                }
                TokenKind::KwFaultModel => {
                    let fs = self.bump().span;
                    let kind_ident = self.expect_ident("fault model")?;
                    let fm = match kind_ident.node.as_str() {
                        "crash_stop" => FaultModel::CrashStop,
                        "crash_recovery" => FaultModel::CrashRecovery,
                        "byzantine" => FaultModel::Byzantine,
                        other => {
                            return Err(SpecError::Parse {
                                span: kind_ident.span,
                                message: format!(
                                    "unknown fault_model '{other}'; expected 'crash_stop', 'crash_recovery', or 'byzantine'"
                                ),
                            });
                        }
                    };
                    fault_model = Some(Spanned::new(fm, fs.merge(kind_ident.span)));
                }
                TokenKind::KwNetworkModel => {
                    let ns = self.bump().span;
                    let kind_ident = self.expect_ident("network model")?;
                    let nm = match kind_ident.node.as_str() {
                        "synchronous" => NetworkModel::Synchronous,
                        "partial_synchrony" => NetworkModel::PartialSynchrony,
                        "asynchronous" => NetworkModel::Asynchronous,
                        other => {
                            return Err(SpecError::Parse {
                                span: kind_ident.span,
                                message: format!(
                                    "unknown network_model '{other}'; expected 'synchronous', 'partial_synchrony', or 'asynchronous'"
                                ),
                            });
                        }
                    };
                    network_model = Some(Spanned::new(nm, ns.merge(kind_ident.span)));
                }
                TokenKind::KwAtMost => {
                    let as_span = self.bump().span;
                    let faulty = self.expect_int("faulty threshold")?;
                    self.expect(&TokenKind::KwOf, "'of'")?;
                    let total = self.expect_int("total nodes")?;
                    let mut end = self.expect(&TokenKind::KwFaulty, "'faulty'")?;
                    let among = if self.eat(&TokenKind::KwAmong).is_some() {
                        let p = self.expect_ident("principal group")?;
                        end = p.span;
                        Some(p)
                    } else {
                        None
                    };
                    at_most.push(AtMostClause {
                        faulty: faulty.node,
                        total: total.node,
                        among,
                        span: as_span.merge(end),
                    });
                }
                TokenKind::KwRoute => {
                    routes.push(self.parse_route_decl()?);
                }
                TokenKind::KwExpose => {
                    let ex_start = self.bump().span;
                    match self.peek().kind {
                        TokenKind::KwOn => {
                            exposed_handlers.push(self.parse_expose_handler(ex_start)?);
                        }
                        TokenKind::KwEffect => {
                            exposed_effects.push(self.parse_expose_effect(ex_start)?);
                        }
                        _ => {
                            let tok = self.peek();
                            return Err(SpecError::Parse {
                                span: tok.span,
                                message: format!(
                                    "expected 'on' or 'effect' after 'expose', found {:?}",
                                    tok.kind
                                ),
                            });
                        }
                    }
                }
                TokenKind::KwUtility => {
                    let us = self.bump().span;
                    let principal = self.expect_ident("utility principal")?;
                    let params = if self.eat(&TokenKind::LParen).is_some() {
                        let ps = self.parse_param_list("utility parameter")?;
                        self.expect(&TokenKind::RParen, "')'")?;
                        ps
                    } else {
                        Vec::new()
                    };
                    self.expect(&TokenKind::Eq, "'='")?;
                    let expr = self.parse_expr()?;
                    let span = us.merge(expr.span);
                    utilities.push(UtilityDecl {
                        principal,
                        params,
                        expr,
                        span,
                    });
                }
                TokenKind::KwEnsure => {
                    let es = self.bump().span;
                    if self.eat_ident("incentive_compatible").is_some() {
                        self.expect(&TokenKind::LParen, "'('")?;
                        let principal = self.expect_ident("principal")?;
                        let end = self.expect(&TokenKind::RParen, "')'")?;
                        ensures.push(ComposeEnsureClause::IncentiveCompatible {
                            principal,
                            span: es.merge(end),
                        });
                    } else if let Some(ne_span) = self.eat_ident("nash_equilibrium") {
                        ensures.push(ComposeEnsureClause::NashEquilibrium {
                            span: es.merge(ne_span),
                        });
                    } else if self.eat_ident("accountable").is_some() {
                        self.expect(&TokenKind::LParen, "'('")?;
                        let principal = self.expect_ident("principal")?;
                        self.expect(&TokenKind::Comma, "','")?;
                        let pred = self.parse_expr()?;
                        let end = self.expect(&TokenKind::RParen, "')'")?;
                        ensures.push(ComposeEnsureClause::Accountable {
                            principal,
                            pred,
                            span: es.merge(end),
                        });
                    } else {
                        ensures.push(ComposeEnsureClause::Expr(self.parse_expr()?));
                    }
                }
                TokenKind::KwRefines => {
                    self.bump();
                    refines.push(self.expect_ident("ideal functionality")?);
                }
                TokenKind::KwInvariant => {
                    self.bump();
                    invariants.push(self.parse_expr()?);
                }
                TokenKind::KwHyper => hypers.push(self.parse_hyper_clause()?),
                TokenKind::KwMaxHops => {
                    let mh_start = self.bump().span;
                    let val = self.expect_int("max_hops")?;
                    max_hops.push(Spanned::new(val.node, mh_start.merge(val.span)));
                }
                TokenKind::KwBudget => budgets.push(self.parse_budget_clause()?),
                TokenKind::KwLabel => {
                    let label_start = self.bump().span;
                    let text = self.expect_string("label")?;
                    labels.push(Spanned::new(text.node, label_start.merge(text.span)));
                }
                _ => {
                    let tok = self.peek();
                    return Err(SpecError::Parse {
                        span: tok.span,
                        message: format!(
                            "unexpected token {:?} inside 'compose' block",
                            tok.kind
                        ),
                    });
                }
            }
            self.skip_semicolons();
        }

        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(ComposeSpec {
            is_async: async_span.is_some(),
            name,
            vocab_uses,
            uses,
            principals,
            channels,
            new_channels,
            spawns,
            fault_model,
            network_model,
            at_most,
            routes,
            exposed_handlers,
            exposed_effects,
            utilities,
            ensures,
            refines,
            invariants,
            hypers,
            max_hops,
            budgets,
            labels,
            span: start.merge(end),
        })
    }

    fn parse_channel_decl(&mut self) -> Result<ChannelDecl, SpecError> {
        let start = self.expect_contextual("channel")?;
        let name = self.expect_ident("channel name")?;
        self.expect(&TokenKind::Colon, "':'")?;
        let is_async = self.eat(&TokenKind::KwAsync).is_some();
        self.expect(&TokenKind::KwChan, "'Chan'")?;
        self.expect(&TokenKind::Lt, "'<'")?;
        let elem_ty = self.parse_graded_type()?;
        let mut end = self.expect_type_gt()?;
        let mut modes = Vec::new();
        loop {
            let mode = match &self.peek().kind {
                TokenKind::Ident(s) => match s.as_str() {
                    "lossy" => Some(ChannelMode::Lossy),
                    "duplicating" => Some(ChannelMode::Duplicating),
                    "reordering" => Some(ChannelMode::Reordering),
                    "reliable" => Some(ChannelMode::Reliable),
                    _ => None,
                },
                _ => None,
            };
            if let Some(m) = mode {
                end = self.bump().span;
                modes.push(m);
            } else {
                break;
            }
        }
        Ok(ChannelDecl {
            name,
            is_async,
            elem_ty,
            modes,
            span: start.merge(end),
        })
    }

    fn parse_route_decl(&mut self) -> Result<RouteDecl, SpecError> {
        let start = self.expect(&TokenKind::KwRoute, "'route'")?;
        let src_alias = self.expect_ident("source child alias")?;
        self.expect(&TokenKind::Dot, "'.'")?;
        let src_effect = self.expect_ident("source effect")?;
        self.expect(&TokenKind::LParen, "'('")?;
        let src_params = self.parse_ident_list("route parameter")?;
        self.expect(&TokenKind::RParen, "')'")?;
        self.expect(&TokenKind::Arrow, "'->'")?;
        let dst_alias = self.expect_ident("target child alias")?;
        self.expect(&TokenKind::Dot, "'.'")?;
        let dst_handler = self.expect_ident("target handler")?;
        self.expect(&TokenKind::LParen, "'('")?;
        let dst_args = self.parse_ident_list("route argument")?;
        let end = self.expect(&TokenKind::RParen, "')'")?;
        Ok(RouteDecl {
            src_alias,
            src_effect,
            src_params,
            dst_alias,
            dst_handler,
            dst_args,
            span: start.merge(end),
        })
    }

    fn parse_expose_handler(&mut self, start: Span) -> Result<ExposeHandlerDecl, SpecError> {
        self.expect(&TokenKind::KwOn, "'on'")?;
        let name = self.expect_ident("exposed handler")?;
        self.expect(&TokenKind::LParen, "'('")?;
        let params = self.parse_param_list("exposed handler parameter")?;
        self.expect(&TokenKind::RParen, "')'")?;
        self.expect(&TokenKind::Arrow, "'->'")?;
        let dst_alias = self.expect_ident("target child alias")?;
        self.expect(&TokenKind::Dot, "'.'")?;
        let dst_handler = self.expect_ident("target handler")?;
        self.expect(&TokenKind::LParen, "'('")?;
        let dst_args = self.parse_ident_list("forwarded argument")?;
        let end = self.expect(&TokenKind::RParen, "')'")?;
        Ok(ExposeHandlerDecl {
            name,
            params,
            dst_alias,
            dst_handler,
            dst_args,
            span: start.merge(end),
        })
    }

    fn parse_expose_effect(&mut self, start: Span) -> Result<ExposeEffectDecl, SpecError> {
        self.expect(&TokenKind::KwEffect, "'effect'")?;
        let src_alias = self.expect_ident("source child alias")?;
        self.expect(&TokenKind::Dot, "'.'")?;
        let src_effect = self.expect_ident("source effect")?;
        let mut end = src_effect.span;
        let external_name = if self.eat(&TokenKind::KwAs).is_some() {
            let ext = self.expect_ident("external effect name")?;
            end = ext.span;
            Some(ext)
        } else {
            None
        };
        Ok(ExposeEffectDecl {
            src_alias,
            src_effect,
            external_name,
            span: start.merge(end),
        })
    }

    // -----------------------------------------------------------------------
    // Core #7: Anonymous Multiset / CRN Spec (v5)
    // -----------------------------------------------------------------------

    fn parse_crn_spec(&mut self) -> Result<CrnSpec, SpecError> {
        let start = self.expect(&TokenKind::KwCrn, "'crn'")?;
        let name = self.expect_ident("crn name")?;
        self.expect(&TokenKind::LBrace, "'{'")?;

        let mut vocab_uses = Vec::new();
        let mut params = Vec::new();
        let mut enums = Vec::new();
        let mut populations = Vec::new();
        let mut states = Vec::new();
        let mut rules = Vec::new();
        let mut invariants = Vec::new();
        let mut ensures = Vec::new();
        let mut handlers = Vec::new();
        let mut labels = Vec::new();

        self.skip_semicolons();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            match self.peek().kind {
                TokenKind::KwUse => vocab_uses.push(self.parse_use_vocab_clause()?),
                TokenKind::KwParam => params.push(self.parse_param_decl()?),
                TokenKind::KwEnum => enums.push(self.parse_enum_decl()?),
                TokenKind::KwPopulation => populations.push(self.parse_population_decl()?),
                TokenKind::KwState => states.push(self.parse_state_decl()?),
                TokenKind::KwRule => rules.push(self.parse_crn_rule_decl()?),
                TokenKind::KwInvariant => {
                    self.bump();
                    invariants.push(self.parse_expr()?);
                }
                TokenKind::KwEnsure => {
                    self.bump();
                    ensures.push(self.parse_expr()?);
                }
                TokenKind::KwOn => handlers.push(self.parse_on_handler()?),
                TokenKind::KwLabel => {
                    let ls = self.bump().span;
                    let text = self.expect_string("label")?;
                    labels.push(Spanned::new(text.node, ls.merge(text.span)));
                }
                _ => {
                    let tok = self.peek();
                    return Err(SpecError::Parse {
                        span: tok.span,
                        message: format!("unexpected token {:?} inside 'crn' block", tok.kind),
                    });
                }
            }
            self.skip_semicolons();
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(CrnSpec {
            name,
            vocab_uses,
            params,
            enums,
            populations,
            states,
            rules,
            invariants,
            ensures,
            handlers,
            labels,
            span: start.merge(end),
        })
    }

    fn parse_population_decl(&mut self) -> Result<PopulationDecl, SpecError> {
        let start = self.expect(&TokenKind::KwPopulation, "'population'")?;
        let name = self.expect_ident("population")?;
        self.expect(&TokenKind::Colon, "':'")?;
        self.expect(&TokenKind::KwBag, "'Bag'")?;
        self.expect(&TokenKind::Lt, "'<'")?;
        let species = self.expect_ident("Bag species")?;
        let mut end = self.expect_type_gt()?;
        let cap = if self.eat(&TokenKind::LBracket).is_some() {
            let dim = self.parse_dim_expr("Bag capacity")?;
            end = self.expect(&TokenKind::RBracket, "']'")?;
            Some(dim)
        } else {
            None
        };
        Ok(PopulationDecl {
            name,
            species,
            cap,
            span: start.merge(end),
        })
    }

    fn parse_crn_rule_decl(&mut self) -> Result<CrnRuleDecl, SpecError> {
        let start = self.expect(&TokenKind::KwRule, "'rule'")?;
        let name = self.expect_ident("CRN rule")?;
        self.expect(&TokenKind::Colon, "':'")?;
        let mut reactants = vec![self.expect_ident("reactant")?];
        while self.eat(&TokenKind::Plus).is_some() {
            reactants.push(self.expect_ident("reactant")?);
        }
        self.expect(&TokenKind::Arrow, "'->'")?;
        let mut products = vec![self.expect_ident("product")?];
        while self.eat(&TokenKind::Plus).is_some() {
            products.push(self.expect_ident("product")?);
        }
        self.expect(&TokenKind::KwRate, "'rate'")?;
        let rate = self.parse_rat_lit("CRN rule rate")?;
        let span = start.merge(rate.span);
        Ok(CrnRuleDecl {
            name,
            reactants,
            products,
            rate,
            span,
        })
    }

    // -----------------------------------------------------------------------
    // Strictly Deploy-Only Block
    // -----------------------------------------------------------------------

    fn parse_deploy_block(&mut self) -> Result<DeployBlock, SpecError> {
        let start = self.expect(&TokenKind::KwDeploy, "'deploy'")?;
        let name = self.expect_ident("deploy target name")?;
        self.expect(&TokenKind::LBrace, "'{'")?;

        let mut budgets = Vec::new();
        let mut deadlines = Vec::new();
        let mut targets = Vec::new();
        let mut optimizes = Vec::new();
        let mut critics = Vec::new();
        let mut requires = Vec::new();
        let mut topology = None;
        let mut telemetry = None;
        let mut labels = Vec::new();

        self.skip_semicolons();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            match &self.peek().kind {
                TokenKind::KwBudget => budgets.push(self.parse_budget_clause()?),
                TokenKind::KwWithin => {
                    let ws = self.bump().span;
                    let dur = self.parse_duration_lit("deadline duration")?;
                    deadlines.push(DeadlineClause::Within {
                        duration: dur.node,
                        span: ws.merge(dur.span),
                    });
                }
                TokenKind::Ident(s) if s == "jitter" => {
                    let js = self.bump().span;
                    self.expect(&TokenKind::Le, "'<='")?;
                    let dur = self.parse_duration_lit("jitter duration")?;
                    deadlines.push(DeadlineClause::Jitter {
                        duration: dur.node,
                        span: js.merge(dur.span),
                    });
                }
                TokenKind::Ident(s) if s == "target" => {
                    targets.push(self.parse_target_clause()?);
                }
                TokenKind::KwOptimize => optimizes.push(self.parse_optimize_clause()?),
                TokenKind::KwCritic => critics.push(self.parse_critic_block()?),
                TokenKind::KwRequire => requires.push(self.parse_deploy_require_clause()?),
                TokenKind::KwTopology => {
                    let t = self.parse_topology_block()?;
                    if topology.is_some() {
                        return Err(SpecError::Parse {
                            span: t.span,
                            message: "duplicate 'topology' block inside 'deploy'".to_string(),
                        });
                    }
                    topology = Some(t);
                }
                TokenKind::KwTelemetry => {
                    let t = self.parse_telemetry_block()?;
                    if telemetry.is_some() {
                        return Err(SpecError::Parse {
                            span: t.span,
                            message: "duplicate 'telemetry' block inside 'deploy'".to_string(),
                        });
                    }
                    telemetry = Some(t);
                }
                TokenKind::KwLabel => {
                    let ls = self.bump().span;
                    let text = self.expect_string("label")?;
                    labels.push(Spanned::new(text.node, ls.merge(text.span)));
                }
                _ => {
                    let tok = self.peek();
                    return Err(SpecError::Parse {
                        span: tok.span,
                        message: format!(
                            "unexpected token {:?} inside 'deploy' block",
                            tok.kind
                        ),
                    });
                }
            }
            self.skip_semicolons();
        }

        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(DeployBlock {
            name,
            budgets,
            deadlines,
            targets,
            optimizes,
            critics,
            requires,
            topology,
            telemetry,
            labels,
            span: start.merge(end),
        })
    }

    fn parse_target_clause(&mut self) -> Result<TargetClause, SpecError> {
        let start = self.expect_contextual("target")?;
        self.expect(&TokenKind::LParen, "'('")?;
        let name = self.expect_ident("target ISA")?;
        let mut options = Vec::new();
        while self.eat(&TokenKind::Comma).is_some() {
            if self.check(&TokenKind::RParen) {
                break;
            }
            options.push(self.parse_target_opt()?);
        }
        let end = self.expect(&TokenKind::RParen, "')'")?;
        Ok(TargetClause {
            name,
            options,
            span: start.merge(end),
        })
    }

    fn parse_target_opt(&mut self) -> Result<TargetOpt, SpecError> {
        let key = self.expect_ident("target option key")?;
        self.expect(&TokenKind::Eq, "'='")?;
        let (value, end_span) = self.parse_target_opt_value()?;
        Ok(TargetOpt {
            span: key.span.merge(end_span),
            key,
            value,
        })
    }

    fn parse_target_opt_value(&mut self) -> Result<(TargetOptValue, Span), SpecError> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::Str(s) => {
                self.bump();
                Ok((TargetOptValue::Str(s), tok.span))
            }
            TokenKind::KwTrue => {
                self.bump();
                Ok((TargetOptValue::Bool(true), tok.span))
            }
            TokenKind::KwFalse => {
                self.bump();
                Ok((TargetOptValue::Bool(false), tok.span))
            }
            TokenKind::Minus => {
                let s = self.parse_signed_int("target option integer")?;
                Ok((TargetOptValue::Int(s.node), s.span))
            }
            TokenKind::Int(v) => {
                self.bump();
                if let Some((unit, u_span)) = self.parse_duration_unit_opt() {
                    let span = tok.span.merge(u_span);
                    let lit = DurationLit { value: v, unit };
                    if lit.to_ns().is_none() || lit.to_secs().is_none() {
                        return Err(SpecError::InvalidDomain {
                            span,
                            message: format!(
                                "duration literal '{} {}' overflows U64 nanoseconds",
                                lit.value,
                                lit.unit.as_str()
                            ),
                        });
                    }
                    return Ok((TargetOptValue::Duration(lit), span));
                }
                if let Some((unit, u_span)) = self.parse_size_unit_opt() {
                    let span = tok.span.merge(u_span);
                    let lit = SizeLit { value: v, unit };
                    if lit.to_bytes().is_none() {
                        return Err(SpecError::InvalidDomain {
                            span,
                            message: format!(
                                "size literal '{} {}' overflows U64 bytes",
                                lit.value,
                                lit.unit.as_str()
                            ),
                        });
                    }
                    return Ok((TargetOptValue::Size(lit), span));
                }
                let signed = i64::try_from(v).map_err(|_| SpecError::Parse {
                    span: tok.span,
                    message: format!("integer option value '{v}' overflows I64"),
                })?;
                Ok((TargetOptValue::Int(signed), tok.span))
            }
            _ if tok.kind.as_contextual_ident().is_some() => {
                let name = tok.kind.as_contextual_ident().unwrap().to_string();
                self.bump();
                Ok((TargetOptValue::Ident(name), tok.span))
            }
            _ => Err(SpecError::Parse {
                span: tok.span,
                message: format!("expected target option value, found {:?}", tok.kind),
            }),
        }
    }

    fn parse_opt_goal(&mut self) -> Result<OptGoal, SpecError> {
        let tok = self.peek().clone();
        let dir = match &tok.kind {
            TokenKind::Ident(s) if s == "minimize" => OptDirection::Minimize,
            TokenKind::Ident(s) if s == "maximize" => OptDirection::Maximize,
            _ => {
                return Err(SpecError::Parse {
                    span: tok.span,
                    message: format!(
                        "expected 'minimize' or 'maximize', found {:?}",
                        tok.kind
                    ),
                });
            }
        };
        let start = self.bump().span;
        let metric = self.expect_ident("optimization metric")?;
        let span = start.merge(metric.span);
        Ok(OptGoal { dir, metric, span })
    }

    fn parse_optimize_clause(&mut self) -> Result<OptimizeClause, SpecError> {
        let start = self.expect(&TokenKind::KwOptimize, "'optimize'")?;
        if self.eat_ident("pareto").is_some() {
            self.expect(&TokenKind::LParen, "'('")?;
            let mut goals = Vec::new();
            if !self.check(&TokenKind::RParen) {
                loop {
                    goals.push(self.parse_opt_goal()?);
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                    if self.check(&TokenKind::RParen) {
                        break;
                    }
                }
            }
            let end = self.expect(&TokenKind::RParen, "')'")?;
            Ok(OptimizeClause {
                is_pareto: true,
                goals,
                span: start.merge(end),
            })
        } else {
            let goal = self.parse_opt_goal()?;
            let span = start.merge(goal.span);
            Ok(OptimizeClause {
                is_pareto: false,
                goals: vec![goal],
                span,
            })
        }
    }

    fn parse_critic_block(&mut self) -> Result<CriticBlock, SpecError> {
        let start = self.expect(&TokenKind::KwCritic, "'critic'")?;
        let name = self.expect_ident("critic")?;
        self.expect(&TokenKind::LBrace, "'{'")?;

        let mut dataset = None;
        let mut min_samples = None;
        let mut confidence = None;
        let mut metrics = Vec::new();
        let mut labels = Vec::new();

        self.skip_semicolons();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            match &self.peek().kind {
                TokenKind::Ident(s) if s == "dataset" => {
                    self.bump();
                    self.expect(&TokenKind::Eq, "'='")?;
                    dataset = Some(self.expect_string("dataset")?);
                }
                TokenKind::Ident(s) if s == "min_samples" => {
                    self.bump();
                    self.expect(&TokenKind::Eq, "'='")?;
                    min_samples = Some(self.expect_int("min_samples")?.node);
                }
                TokenKind::Ident(s) if s == "confidence" => {
                    self.bump();
                    self.expect(&TokenKind::Ge, "'>='")?;
                    confidence = Some(self.parse_rat_lit("critic confidence")?);
                }
                TokenKind::Ident(s) if s == "metric" => {
                    let ms = self.bump().span;
                    let m_name = self.expect_ident("metric name")?;
                    self.expect(&TokenKind::Eq, "'='")?;
                    let expr = self.parse_expr()?;
                    let span = ms.merge(expr.span);
                    metrics.push(CriticMetric {
                        name: m_name,
                        expr,
                        span,
                    });
                }
                TokenKind::KwLabel => {
                    let ls = self.bump().span;
                    let text = self.expect_string("label")?;
                    labels.push(Spanned::new(text.node, ls.merge(text.span)));
                }
                _ => {
                    let tok = self.peek();
                    return Err(SpecError::Parse {
                        span: tok.span,
                        message: format!(
                            "unexpected token {:?} inside 'critic' block",
                            tok.kind
                        ),
                    });
                }
            }
            self.skip_semicolons();
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(CriticBlock {
            name,
            dataset,
            min_samples,
            confidence,
            metrics,
            labels,
            span: start.merge(end),
        })
    }

    fn parse_deploy_require_clause(&mut self) -> Result<DeployRequireClause, SpecError> {
        let start = self.expect(&TokenKind::KwRequire, "'require'")?;
        let metric = self.expect_ident("deploy metric")?;
        let op = match self.peek().kind {
            TokenKind::Le => BinOp::Le,
            TokenKind::Ge => BinOp::Ge,
            TokenKind::Lt => BinOp::Lt,
            TokenKind::Gt => BinOp::Gt,
            TokenKind::EqEq => BinOp::Eq,
            _ => {
                let tok = self.peek();
                return Err(SpecError::Parse {
                    span: tok.span,
                    message: format!(
                        "expected comparison operator ('<=', '>=', '<', '>', '=='), found {:?}",
                        tok.kind
                    ),
                });
            }
        };
        self.bump();

        let (value, mut end) = if let TokenKind::Int(v) = self.peek().kind {
            let num_span = self.bump().span;
            if let Some((unit, u_span)) = self.parse_duration_unit_opt() {
                let sp = num_span.merge(u_span);
                let lit = DurationLit { value: v, unit };
                if lit.to_ns().is_none() || lit.to_secs().is_none() {
                    return Err(SpecError::InvalidDomain {
                        span: sp,
                        message: format!(
                            "duration literal '{} {}' overflows U64 nanoseconds",
                            lit.value,
                            lit.unit.as_str()
                        ),
                    });
                }
                (DeployMetricValue::Duration(lit), sp)
            } else if let Some((unit, u_span)) = self.parse_size_unit_opt() {
                let sp = num_span.merge(u_span);
                let lit = SizeLit { value: v, unit };
                if lit.to_bytes().is_none() {
                    return Err(SpecError::InvalidDomain {
                        span: sp,
                        message: format!(
                            "size literal '{} {}' overflows U64 bytes",
                            lit.value,
                            lit.unit.as_str()
                        ),
                    });
                }
                (DeployMetricValue::Size(lit), sp)
            } else if self.eat(&TokenKind::Slash).is_some() {
                let den = self.expect_int("rational denominator")?;
                if den.node == 0 {
                    return Err(SpecError::InvalidDomain {
                        span: den.span,
                        message: "rational denominator must be at least 1".to_string(),
                    });
                }
                let signed = i64::try_from(v).map_err(|_| SpecError::Parse {
                    span: num_span,
                    message: format!("rational numerator '{v}' overflows I64"),
                })?;
                let sp = num_span.merge(den.span);
                (
                    DeployMetricValue::Rat(RatLit {
                        num: signed,
                        den: den.node,
                        span: sp,
                    }),
                    sp,
                )
            } else {
                let signed = i64::try_from(v).map_err(|_| SpecError::Parse {
                    span: num_span,
                    message: format!("metric threshold '{v}' overflows I64"),
                })?;
                (
                    DeployMetricValue::Rat(RatLit {
                        num: signed,
                        den: 1,
                        span: num_span,
                    }),
                    num_span,
                )
            }
        } else {
            let rat = self.parse_rat_lit("deploy metric threshold")?;
            let sp = rat.span;
            (DeployMetricValue::Rat(rat), sp)
        };

        let confidence = if self.eat_ident("with").is_some() {
            self.expect_contextual("confidence")?;
            self.expect(&TokenKind::Ge, "'>='")?;
            let rat = self.parse_rat_lit("confidence bound")?;
            end = rat.span;
            Some(rat)
        } else {
            None
        };

        let under = if self.eat_ident("under").is_some() {
            let u = self.expect_ident("fault condition")?;
            end = u.span;
            Some(u)
        } else {
            None
        };

        Ok(DeployRequireClause {
            metric,
            op,
            value,
            confidence,
            under,
            span: start.merge(end),
        })
    }

    fn parse_topology_block(&mut self) -> Result<TopologyBlock, SpecError> {
        let start = self.expect(&TokenKind::KwTopology, "'topology'")?;
        self.expect(&TokenKind::LBrace, "'{'")?;

        let mut nodes = None;
        let mut replicas = Vec::new();
        let mut failure_domains = None;
        let mut placements = Vec::new();
        let mut transports = Vec::new();
        let mut coord = None;
        let mut neighborhood = None;
        let mut max_wire_length = None;

        self.skip_semicolons();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            match &self.peek().kind {
                TokenKind::Ident(s) if s == "nodes" => {
                    self.bump();
                    self.expect(&TokenKind::Eq, "'='")?;
                    nodes = Some(self.expect_int("nodes")?.node);
                }
                TokenKind::Ident(s) if s == "replicas" => {
                    self.bump();
                    self.expect(&TokenKind::Eq, "'='")?;
                    self.expect(&TokenKind::LBrace, "'{'")?;
                    while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
                        let role = self.expect_ident("replica role")?;
                        self.expect(&TokenKind::Colon, "':'")?;
                        let count = self.expect_int("replica count")?.node;
                        replicas.push((role, count));
                        self.eat(&TokenKind::Comma);
                    }
                    self.expect(&TokenKind::RBrace, "'}'")?;
                }
                TokenKind::Ident(s) if s == "failure_domains" => {
                    self.bump();
                    self.expect(&TokenKind::Eq, "'='")?;
                    let fd = self.expect_ident("failure domain policy")?;
                    let mut opts = Vec::new();
                    if self.eat(&TokenKind::LParen).is_some() {
                        if !self.check(&TokenKind::RParen) {
                            loop {
                                opts.push(self.parse_target_opt()?);
                                if self.eat(&TokenKind::Comma).is_none() {
                                    break;
                                }
                                if self.check(&TokenKind::RParen) {
                                    break;
                                }
                            }
                        }
                        self.expect(&TokenKind::RParen, "')'")?;
                    }
                    failure_domains = Some((fd, opts));
                }
                TokenKind::Ident(s) if s == "placement" => {
                    self.bump();
                    self.expect(&TokenKind::LBrace, "'{'")?;
                    self.skip_semicolons();
                    while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
                        let role = self.expect_ident("placement role")?;
                        self.expect(&TokenKind::Arrow, "'->'")?;
                        let target = self.parse_target_clause()?;
                        let span = role.span.merge(target.span);
                        placements.push(PlacementEntry { role, target, span });
                        self.skip_semicolons();
                    }
                    self.expect(&TokenKind::RBrace, "'}'")?;
                }
                TokenKind::Ident(s) if s == "transport" => {
                    self.bump();
                    self.expect(&TokenKind::LBrace, "'{'")?;
                    self.skip_semicolons();
                    while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
                        let scope = self.expect_ident("transport scope")?;
                        self.expect(&TokenKind::Arrow, "'->'")?;
                        let protocol = self.expect_ident("transport protocol")?;
                        let mut end = protocol.span;
                        let mut options = Vec::new();
                        if self.eat(&TokenKind::LParen).is_some() {
                            if !self.check(&TokenKind::RParen) {
                                loop {
                                    options.push(self.parse_target_opt()?);
                                    if self.eat(&TokenKind::Comma).is_none() {
                                        break;
                                    }
                                    if self.check(&TokenKind::RParen) {
                                        break;
                                    }
                                }
                            }
                            end = self.expect(&TokenKind::RParen, "')'")?;
                        }
                        let span = scope.span.merge(end);
                        transports.push(TransportEntry {
                            scope,
                            protocol,
                            options,
                            span,
                        });
                        self.skip_semicolons();
                    }
                    self.expect(&TokenKind::RBrace, "'}'")?;
                }
                TokenKind::Ident(s) if s == "coord" => {
                    self.bump();
                    self.expect(&TokenKind::Eq, "'='")?;
                    self.expect(&TokenKind::LParen, "'('")?;
                    let x = self.expect_int("coord x")?.node;
                    self.expect(&TokenKind::Comma, "','")?;
                    let y = self.expect_int("coord y")?.node;
                    self.expect(&TokenKind::RParen, "')'")?;
                    coord = Some((x, y));
                }
                TokenKind::Ident(s) if s == "neighborhood" => {
                    self.bump();
                    self.expect(&TokenKind::LParen, "'('")?;
                    let r = self.expect_int("neighborhood radius")?.node;
                    self.expect(&TokenKind::RParen, "')'")?;
                    neighborhood = Some(r);
                }
                TokenKind::Ident(s) if s == "max_wire_length" => {
                    self.bump();
                    self.expect(&TokenKind::Eq, "'='")?;
                    max_wire_length = Some(self.expect_int("max_wire_length")?.node);
                }
                _ => {
                    let tok = self.peek();
                    return Err(SpecError::Parse {
                        span: tok.span,
                        message: format!(
                            "unexpected token {:?} inside 'topology' block",
                            tok.kind
                        ),
                    });
                }
            }
            self.skip_semicolons();
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(TopologyBlock {
            nodes,
            replicas,
            failure_domains,
            placements,
            transports,
            coord,
            neighborhood,
            max_wire_length,
            span: start.merge(end),
        })
    }

    fn parse_telemetry_block(&mut self) -> Result<TelemetryBlock, SpecError> {
        let start = self.expect(&TokenKind::KwTelemetry, "'telemetry'")?;
        self.expect(&TokenKind::LBrace, "'{'")?;

        let mut retention = None;
        let mut max_size = None;
        let mut replays = None;
        let mut sink = None;
        let mut sink_endpoint = None;

        self.skip_semicolons();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            match &self.peek().kind {
                TokenKind::Ident(s) if s == "retention" => {
                    self.bump();
                    self.expect(&TokenKind::Eq, "'='")?;
                    retention = Some(self.parse_duration_lit("telemetry retention")?.node);
                }
                TokenKind::Ident(s) if s == "max_size" => {
                    self.bump();
                    self.expect(&TokenKind::Eq, "'='")?;
                    max_size = Some(self.parse_size_lit("telemetry max_size")?.node);
                }
                TokenKind::Ident(s) if s == "replays" => {
                    self.bump();
                    self.expect(&TokenKind::Eq, "'='")?;
                    let policy = self.expect_ident("telemetry replay policy")?;
                    if !matches!(
                        policy.node.as_str(),
                        "on_divergence_or_reject" | "on_reject" | "all" | "none"
                    ) {
                        return Err(SpecError::Parse {
                            span: policy.span,
                            message: format!(
                                "unknown telemetry replays policy '{}'; expected 'on_divergence_or_reject', 'on_reject', 'all', or 'none'",
                                policy.node
                            ),
                        });
                    }
                    replays = Some(policy);
                }
                TokenKind::Ident(s) if s == "sink" => {
                    self.bump();
                    self.expect(&TokenKind::Eq, "'='")?;
                    let s_ident = self.expect_ident("telemetry sink")?;
                    if !matches!(
                        s_ident.node.as_str(),
                        "local_ring" | "otlp" | "wrela_collector"
                    ) {
                        return Err(SpecError::Parse {
                            span: s_ident.span,
                            message: format!(
                                "unknown telemetry sink '{}'; expected 'local_ring', 'otlp', or 'wrela_collector'",
                                s_ident.node
                            ),
                        });
                    }
                    sink = Some(s_ident);
                    if self.eat(&TokenKind::LParen).is_some() {
                        sink_endpoint = Some(self.expect_string("telemetry sink endpoint")?);
                        self.expect(&TokenKind::RParen, "')'")?;
                    }
                }
                _ => {
                    let tok = self.peek();
                    return Err(SpecError::Parse {
                        span: tok.span,
                        message: format!(
                            "unexpected token {:?} inside 'telemetry' block",
                            tok.kind
                        ),
                    });
                }
            }
            self.skip_semicolons();
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(TelemetryBlock {
            retention,
            max_size,
            replays,
            sink,
            sink_endpoint,
            span: start.merge(end),
        })
    }

    // -----------------------------------------------------------------------
    // Lists, Decls, Handlers, Statements
    // -----------------------------------------------------------------------

    fn parse_ident_list(&mut self, context: &str) -> Result<Vec<Spanned<String>>, SpecError> {
        let mut idents = Vec::new();
        if !self.check(&TokenKind::RParen) {
            loop {
                idents.push(self.expect_ident(context)?);
                if self.eat(&TokenKind::Comma).is_none() {
                    break;
                }
                if self.check(&TokenKind::RParen) {
                    break;
                }
            }
        }
        Ok(idents)
    }

    fn parse_param_list(&mut self, context: &str) -> Result<Vec<VarDecl>, SpecError> {
        let mut params = Vec::new();
        if !self.check(&TokenKind::RParen) {
            loop {
                let p_name = self.expect_ident(context)?;
                self.expect(&TokenKind::Colon, "':'")?;
                let p_ty = self.parse_graded_type()?;
                let p_span = p_name.span.merge(p_ty.span);
                params.push(VarDecl {
                    name: p_name,
                    ty: p_ty,
                    span: p_span,
                });
                if self.eat(&TokenKind::Comma).is_none() {
                    break;
                }
                if self.check(&TokenKind::RParen) {
                    break;
                }
            }
        }
        Ok(params)
    }

    fn parse_expr_list_until(&mut self, closing: &TokenKind) -> Result<Vec<Spanned<Expr>>, SpecError> {
        let mut exprs = Vec::new();
        let prev = self.allow_struct_lit;
        self.allow_struct_lit = true;
        if !self.check(closing) {
            loop {
                let e = match self.parse_expr() {
                    Ok(e) => e,
                    Err(err) => {
                        self.allow_struct_lit = prev;
                        return Err(err);
                    }
                };
                exprs.push(e);
                if self.eat(&TokenKind::Comma).is_none() {
                    break;
                }
                if self.check(closing) {
                    break;
                }
            }
        }
        self.allow_struct_lit = prev;
        Ok(exprs)
    }

    fn parse_var_decl(&mut self, kw: &TokenKind, kw_label: &str) -> Result<VarDecl, SpecError> {
        let start = self.expect(kw, kw_label)?;
        let name = self.expect_ident("variable")?;
        self.expect(&TokenKind::Colon, "':'")?;
        let ty = self.parse_graded_type()?;
        let span = start.merge(ty.span);
        Ok(VarDecl { name, ty, span })
    }

    fn parse_param_decl(&mut self) -> Result<ParamDecl, SpecError> {
        let start = self.expect(&TokenKind::KwParam, "'param'")?;
        let name = self.expect_ident("parameter")?;
        self.expect(&TokenKind::Colon, "':'")?;
        let ty = self.parse_type_expr()?;
        self.expect(&TokenKind::Eq, "'='")?;
        let expr = self.parse_expr()?;
        let value = match (&ty.node, &expr.node) {
            (TypeExpr::U64, Expr::Int(v)) => *v,
            _ => 0,
        };
        let span = start.merge(expr.span);
        Ok(ParamDecl {
            name,
            ty,
            expr,
            value,
            span,
        })
    }

    fn parse_state_decl(&mut self) -> Result<StateDecl, SpecError> {
        let start = self.expect(&TokenKind::KwState, "'state'")?;
        let tok = self.peek().clone();
        let durability = match tok.kind {
            TokenKind::KwDurable => {
                self.bump();
                Durability::Durable
            }
            TokenKind::KwEphemeral => {
                self.bump();
                Durability::Ephemeral
            }
            _ => {
                return Err(SpecError::Parse {
                    span: tok.span,
                    message: format!(
                        "expected 'durable' or 'ephemeral' after 'state', found {:?}",
                        tok.kind
                    ),
                });
            }
        };
        let name = self.expect_ident("state variable")?;
        self.expect(&TokenKind::Colon, "':'")?;
        let ty = self.parse_graded_type()?;
        let init = if self.eat(&TokenKind::Eq).is_some() {
            Some(self.parse_expr()?)
        } else {
            None
        };
        let end = init.as_ref().map_or(ty.span, |e| e.span);
        Ok(StateDecl {
            durability,
            name,
            ty,
            init,
            span: start.merge(end),
        })
    }

    fn parse_effect_decl(&mut self) -> Result<EffectDecl, SpecError> {
        let start = self.expect(&TokenKind::KwEffect, "'effect'")?;
        let name = self.expect_ident("effect")?;
        self.expect(&TokenKind::LParen, "'('")?;
        let params = self.parse_param_list("effect parameter")?;
        let end = self.expect(&TokenKind::RParen, "')'")?;
        Ok(EffectDecl {
            name,
            params,
            span: start.merge(end),
        })
    }

    fn parse_on_handler(&mut self) -> Result<OnHandler, SpecError> {
        let start = self.expect(&TokenKind::KwOn, "'on'")?;
        let name = self.expect_ident("handler")?;
        self.expect(&TokenKind::LParen, "'('")?;
        let params = self.parse_param_list("handler parameter")?;
        self.expect(&TokenKind::RParen, "')'")?;
        self.expect(&TokenKind::Arrow, "'->'")?;
        self.expect(&TokenKind::KwResult, "'Result'")?;
        self.expect(&TokenKind::Lt, "'<'")?;
        let ok_type = self.parse_graded_type()?;
        self.expect(&TokenKind::Comma, "','")?;
        self.expect(&TokenKind::KwRejectType, "'Reject'")?;
        self.expect_type_gt()?;
        self.expect(&TokenKind::LBrace, "'{'")?;

        let mut body = Vec::new();
        self.skip_semicolons();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            body.push(self.parse_handler_stmt()?);
            self.skip_semicolons();
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(OnHandler {
            name,
            params,
            ok_type,
            body,
            span: start.merge(end),
        })
    }

    fn parse_lvalue(&mut self) -> Result<LValue, SpecError> {
        let base = self.expect_ident("state target")?;
        let mut segments = Vec::new();
        let mut end = base.span;
        loop {
            if self.eat(&TokenKind::Dot).is_some() {
                let field = self.expect_ident("field")?;
                end = field.span;
                segments.push(LValueSegment::Field(field));
            } else if self.eat(&TokenKind::LBracket).is_some() {
                let prev = self.allow_struct_lit;
                self.allow_struct_lit = true;
                let idx_res = self.parse_expr();
                self.allow_struct_lit = prev;
                let index = idx_res?;
                end = self.expect(&TokenKind::RBracket, "']'")?;
                segments.push(LValueSegment::Index(index));
            } else {
                break;
            }
        }
        if segments.is_empty() {
            Ok(LValue::Var(base))
        } else if segments.len() == 1
            && matches!(segments.first(), Some(LValueSegment::Index(_)))
        {
            let LValueSegment::Index(index) = segments.into_iter().next().unwrap() else {
                unreachable!()
            };
            let span = base.span.merge(end);
            Ok(LValue::Index {
                array: base,
                index,
                span,
            })
        } else {
            let span = base.span.merge(end);
            Ok(LValue::Chain {
                base,
                segments,
                span,
            })
        }
    }

    #[inline(never)]
    fn parse_if_stmt(&mut self) -> Result<HandlerStmt, SpecError> {
        let start = self.expect(&TokenKind::KwIf, "'if'")?;
        self.enter_depth(start)?;
        let prev = self.allow_struct_lit;
        self.allow_struct_lit = false;
        let cond_res = self.parse_expr();
        self.allow_struct_lit = prev;
        let cond = match cond_res {
            Ok(c) => c,
            Err(e) => {
                self.exit_depth();
                return Err(e);
            }
        };

        let then_res = self.parse_handler_block();
        let (then_body, mut end) = match then_res {
            Ok(v) => v,
            Err(e) => {
                self.exit_depth();
                return Err(e);
            }
        };

        let else_body = if self.eat(&TokenKind::KwElse).is_some() {
            if self.check(&TokenKind::KwIf) {
                let nested = match self.parse_if_stmt() {
                    Ok(n) => n,
                    Err(e) => {
                        self.exit_depth();
                        return Err(e);
                    }
                };
                if let HandlerStmt::If { span, .. } = &nested {
                    end = *span;
                }
                Some(vec![nested])
            } else {
                match self.parse_handler_block() {
                    Ok((stmts, eb_end)) => {
                        end = eb_end;
                        Some(stmts)
                    }
                    Err(e) => {
                        self.exit_depth();
                        return Err(e);
                    }
                }
            }
        } else {
            None
        };

        self.exit_depth();
        Ok(HandlerStmt::If {
            cond,
            then_body,
            else_body,
            span: start.merge(end),
        })
    }

    #[inline(never)]
    fn parse_handler_block(&mut self) -> Result<(Vec<HandlerStmt>, Span), SpecError> {
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut stmts = Vec::new();
        self.skip_semicolons();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            stmts.push(self.parse_handler_stmt()?);
            self.skip_semicolons();
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok((stmts, end))
    }

    #[inline(never)]
    fn parse_handler_stmt(&mut self) -> Result<HandlerStmt, SpecError> {
        match self.peek().kind {
            TokenKind::KwRequire => {
                self.bump();
                Ok(HandlerStmt::Require(self.parse_expr()?))
            }
            TokenKind::KwEnsure => {
                self.bump();
                Ok(HandlerStmt::Ensure(self.parse_expr()?))
            }
            TokenKind::KwLet => self.parse_handler_let_stmt(),
            TokenKind::KwPick => self.parse_handler_pick_stmt(),
            TokenKind::KwDeclassify => self.parse_handler_declassify_stmt(),
            TokenKind::KwPersistBarrier => {
                let span = self.bump().span;
                Ok(HandlerStmt::PersistBarrier { span })
            }
            TokenKind::KwNext => self.parse_handler_next_stmt(),
            TokenKind::KwEmit => self.parse_handler_emit_stmt(),
            TokenKind::KwIf => self.parse_if_stmt(),
            TokenKind::KwReply => self.parse_handler_reply_stmt(),
            TokenKind::KwLabel => {
                let start = self.bump().span;
                let text = self.expect_string("label")?;
                Ok(HandlerStmt::Label(Spanned::new(
                    text.node,
                    start.merge(text.span),
                )))
            }
            _ => {
                let tok = self.peek();
                Err(SpecError::Parse {
                    span: tok.span,
                    message: format!(
                        "unexpected token {:?} in handler body; expected 'require', 'ensure', 'let', 'pick', 'declassify', 'persist_barrier', 'next', 'emit', 'if', 'reply', or 'label'",
                        tok.kind
                    ),
                })
            }
        }
    }

    #[inline(never)]
    fn parse_handler_let_stmt(&mut self) -> Result<HandlerStmt, SpecError> {
        let start = self.bump().span;
        let name = self.expect_ident("let variable")?;
        self.expect(&TokenKind::Eq, "'='")?;
        let value = self.parse_expr()?;
        let span = start.merge(value.span);
        Ok(HandlerStmt::Let { name, value, span })
    }

    #[inline(never)]
    fn parse_handler_pick_stmt(&mut self) -> Result<HandlerStmt, SpecError> {
        let start = self.bump().span;
        let var = self.expect_ident("pick variable")?;
        self.expect(&TokenKind::KwIn, "'in'")?;
        let lo = self.parse_expr()?;
        self.expect(&TokenKind::DotDot, "'..'")?;
        let hi = self.parse_expr()?;
        self.expect(&TokenKind::KwWhere, "'where'")?;
        let pred = self.parse_expr()?;
        let mut end = pred.span;
        let tie = if self.eat(&TokenKind::KwTie).is_some() {
            let tok = self.peek().clone();
            let policy = match tok.kind {
                TokenKind::KwAny => PickTiePolicy::Any,
                TokenKind::KwSmallest => PickTiePolicy::Smallest,
                TokenKind::KwLargest => PickTiePolicy::Largest,
                _ => {
                    return Err(SpecError::Parse {
                        span: tok.span,
                        message: format!(
                            "expected 'any', 'smallest', or 'largest' after 'tie', found {:?}",
                            tok.kind
                        ),
                    });
                }
            };
            self.bump();
            end = tok.span;
            Some(policy)
        } else {
            None
        };
        Ok(HandlerStmt::Pick {
            var,
            lo,
            hi,
            pred,
            tie,
            span: start.merge(end),
        })
    }

    #[inline(never)]
    fn parse_handler_declassify_stmt(&mut self) -> Result<HandlerStmt, SpecError> {
        let start = self.bump().span;
        let expr = self.parse_expr()?;
        let mut end = expr.span;
        let to_principal = if self.eat(&TokenKind::KwTo).is_some() {
            let p = self.expect_ident("declassify principal")?;
            end = p.span;
            Some(p)
        } else {
            None
        };
        let when_cond = if self.eat(&TokenKind::KwWhen).is_some() {
            let c = self.parse_expr()?;
            end = c.span;
            Some(c)
        } else {
            None
        };
        Ok(HandlerStmt::Declassify {
            expr,
            to_principal,
            when_cond,
            span: start.merge(end),
        })
    }

    #[inline(never)]
    fn parse_handler_next_stmt(&mut self) -> Result<HandlerStmt, SpecError> {
        let start = self.bump().span;
        let target = self.parse_lvalue()?;
        self.expect(&TokenKind::Eq, "'='")?;
        let value = self.parse_expr()?;
        let span = start.merge(value.span);
        Ok(HandlerStmt::Next {
            target,
            value,
            span,
        })
    }

    #[inline(never)]
    fn parse_handler_emit_stmt(&mut self) -> Result<HandlerStmt, SpecError> {
        let start = self.bump().span;
        let port = self.expect_ident("effect port")?;
        self.expect(&TokenKind::LParen, "'('")?;
        let args = self.parse_expr_list_until(&TokenKind::RParen)?;
        let end = self.expect(&TokenKind::RParen, "')'")?;
        Ok(HandlerStmt::Emit {
            port,
            args,
            span: start.merge(end),
        })
    }

    #[inline(never)]
    fn parse_handler_reply_stmt(&mut self) -> Result<HandlerStmt, SpecError> {
        let start = self.bump().span;
        match &self.peek().kind {
            // Contextual `ok` inside `reply ok(...)`
            TokenKind::Ident(s) if s == "ok" => {
                self.bump();
                let lp = self.expect(&TokenKind::LParen, "'('")?;
                if let Some(rp) = self.eat(&TokenKind::RParen) {
                    Ok(HandlerStmt::Reply {
                        kind: ReplyKind::Ok(Spanned::new(Expr::Unit, lp.merge(rp))),
                        span: start.merge(rp),
                    })
                } else {
                    let prev = self.allow_struct_lit;
                    self.allow_struct_lit = true;
                    let val_res = self.parse_expr();
                    self.allow_struct_lit = prev;
                    let val = val_res?;
                    let rp = self.expect(&TokenKind::RParen, "')'")?;
                    Ok(HandlerStmt::Reply {
                        kind: ReplyKind::Ok(val),
                        span: start.merge(rp),
                    })
                }
            }
            TokenKind::KwReject => {
                let end = self.bump().span;
                Ok(HandlerStmt::Reply {
                    kind: ReplyKind::Reject,
                    span: start.merge(end),
                })
            }
            _ => {
                let tok = self.peek();
                Err(SpecError::Parse {
                    span: tok.span,
                    message: format!(
                        "expected 'ok(...)' or 'reject' after 'reply', found {:?}",
                        tok.kind
                    ),
                })
            }
        }
    }

    // -----------------------------------------------------------------------
    // Budgets
    // -----------------------------------------------------------------------

    fn parse_budget_clause(&mut self) -> Result<BudgetClause, SpecError> {
        let start = self.expect(&TokenKind::KwBudget, "'budget'")?;
        match &self.peek().kind {
            TokenKind::KwSteps => {
                self.bump();
                self.expect(&TokenKind::Le, "'<='")?;
                let expr = self.parse_budget_expr()?;
                let span = start.merge(expr.span);
                Ok(BudgetClause::Steps { expr, span })
            }
            TokenKind::KwEffects => {
                self.bump();
                self.expect(&TokenKind::Le, "'<='")?;
                let max_eff = self.expect_int("budget effects")?;
                let span = start.merge(max_eff.span);
                Ok(BudgetClause::Effects {
                    max_effects: max_eff.node,
                    span,
                })
            }
            TokenKind::Ident(s) if s == "expected_steps" => {
                self.bump();
                self.expect(&TokenKind::Le, "'<='")?;
                let expr = self.parse_budget_expr()?;
                let span = start.merge(expr.span);
                Ok(BudgetClause::ExpectedSteps { expr, span })
            }
            TokenKind::Ident(s) if s == "queries" => {
                self.bump();
                self.expect(&TokenKind::Le, "'<='")?;
                let max_q = self.expect_int("budget queries")?;
                let span = start.merge(max_q.span);
                Ok(BudgetClause::Queries {
                    max_queries: max_q.node,
                    span,
                })
            }
            TokenKind::Ident(s) if s == "erased_bits" => {
                self.bump();
                self.expect(&TokenKind::Le, "'<='")?;
                let max_e = self.expect_int("budget erased_bits")?;
                let span = start.merge(max_e.span);
                Ok(BudgetClause::ErasedBits {
                    max_erased_bits: max_e.node,
                    span,
                })
            }
            TokenKind::KwLen => {
                self.bump();
                self.expect(&TokenKind::LParen, "'('")?;
                let name = self.expect_ident("delta name")?;
                self.expect(&TokenKind::RParen, "')'")?;
                self.expect(&TokenKind::Le, "'<='")?;
                let max_len = self.expect_int("budget len")?;
                let span = start.merge(max_len.span);
                Ok(BudgetClause::DeltaLen {
                    name,
                    max_len: max_len.node,
                    span,
                })
            }
            TokenKind::Ident(_) if self.peek_at(1).kind == TokenKind::Dot => {
                let dir = self.expect_ident("budget direction")?;
                self.expect(&TokenKind::Dot, "'.'")?;
                self.expect(&TokenKind::KwSteps, "'steps'")?;
                self.expect(&TokenKind::Le, "'<='")?;
                let expr = self.parse_budget_expr()?;
                let span = start.merge(expr.span);
                Ok(BudgetClause::DirSteps { dir, expr, span })
            }
            _ => {
                let tok = self.peek();
                Err(SpecError::Parse {
                    span: tok.span,
                    message: format!(
                        "expected 'steps', '<dir>.steps', 'expected_steps', 'len(...)', 'effects', 'queries', or 'erased_bits' after 'budget', found {:?}",
                        tok.kind
                    ),
                })
            }
        }
    }

    fn parse_budget_expr(&mut self) -> Result<BudgetExprAst, SpecError> {
        let first = self.parse_budget_term()?;
        let start = first.span;
        let mut end = first.span;
        let mut terms = vec![first];
        while self.eat(&TokenKind::Plus).is_some() {
            let term = self.parse_budget_term()?;
            end = term.span;
            terms.push(term);
        }
        Ok(BudgetExprAst {
            terms,
            span: start.merge(end),
        })
    }

    fn parse_budget_dim(&mut self) -> Result<(BudgetDim, Span), SpecError> {
        if let Some(len_span) = self.eat(&TokenKind::KwLen) {
            self.expect(&TokenKind::LParen, "'('")?;
            let array = self.expect_ident("array")?;
            let rp = self.expect(&TokenKind::RParen, "')'")?;
            Ok((BudgetDim::Len(array), len_span.merge(rp)))
        } else {
            let param = self.expect_ident("budget dimension")?;
            let sp = param.span;
            Ok((BudgetDim::Param(param), sp))
        }
    }

    fn parse_budget_term(&mut self) -> Result<Spanned<BudgetTerm>, SpecError> {
        let num = self.expect_int("budget")?;
        let start = num.span;

        if self.eat(&TokenKind::Slash).is_some() {
            let den = self.expect_int("budget denominator")?;
            if den.node == 0 {
                return Err(SpecError::InvalidDomain {
                    span: den.span,
                    message: "budget denominator must be at least 1".to_string(),
                });
            }
            self.expect(&TokenKind::Star, "'*'")?;
            let (dim1, dim1_span) = self.parse_budget_dim()?;
            if self.eat(&TokenKind::Star).is_some() {
                if self.eat(&TokenKind::KwLog2).is_some() {
                    self.expect(&TokenKind::LParen, "'('")?;
                    let (dim2, _) = self.parse_budget_dim()?;
                    let rp = self.expect(&TokenKind::RParen, "')'")?;
                    return Ok(Spanned::new(
                        BudgetTerm::NLogN {
                            num: num.node,
                            den: den.node,
                            dim1,
                            dim2,
                        },
                        start.merge(rp),
                    ));
                }
                let (dim2, dim2_span) = self.parse_budget_dim()?;
                if num.node % den.node != 0 {
                    return Err(SpecError::InvalidDomain {
                        span: start.merge(dim2_span),
                        message: format!(
                            "quadratic budget coefficient {}/{} must be an integer",
                            num.node, den.node
                        ),
                    });
                }
                let coeff = num.node / den.node;
                let term = match (dim1, dim2) {
                    (BudgetDim::Len(array1), BudgetDim::Len(array2)) => BudgetTerm::Quadratic {
                        coeff,
                        array1,
                        array2,
                    },
                    (d1, d2) => BudgetTerm::DimQuadratic {
                        coeff,
                        dim1: d1,
                        dim2: d2,
                    },
                };
                return Ok(Spanned::new(term, start.merge(dim2_span)));
            }
            let term = match dim1 {
                BudgetDim::Len(array) => BudgetTerm::Linear {
                    num: num.node,
                    den: den.node,
                    array,
                },
                dim => BudgetTerm::DimLinear {
                    num: num.node,
                    den: den.node,
                    dim,
                },
            };
            return Ok(Spanned::new(term, start.merge(dim1_span)));
        }

        if self.eat(&TokenKind::Star).is_some() {
            if self.eat(&TokenKind::KwLog2).is_some() {
                self.expect(&TokenKind::LParen, "'('")?;
                let (dim, _) = self.parse_budget_dim()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                let term = match dim {
                    BudgetDim::Len(array) => BudgetTerm::Log2 {
                        coeff: num.node,
                        array,
                    },
                    other => BudgetTerm::DimLog2 {
                        coeff: num.node,
                        dim: other,
                    },
                };
                return Ok(Spanned::new(term, start.merge(end)));
            }
            let (dim1, dim1_span) = self.parse_budget_dim()?;
            if self.eat(&TokenKind::Star).is_some() {
                if self.eat(&TokenKind::KwLog2).is_some() {
                    self.expect(&TokenKind::LParen, "'('")?;
                    let (dim2, _) = self.parse_budget_dim()?;
                    let rp = self.expect(&TokenKind::RParen, "')'")?;
                    return Ok(Spanned::new(
                        BudgetTerm::NLogN {
                            num: num.node,
                            den: 1,
                            dim1,
                            dim2,
                        },
                        start.merge(rp),
                    ));
                }
                let (dim2, dim2_span) = self.parse_budget_dim()?;
                let term = match (dim1, dim2) {
                    (BudgetDim::Len(array1), BudgetDim::Len(array2)) => BudgetTerm::Quadratic {
                        coeff: num.node,
                        array1,
                        array2,
                    },
                    (d1, d2) => BudgetTerm::DimQuadratic {
                        coeff: num.node,
                        dim1: d1,
                        dim2: d2,
                    },
                };
                return Ok(Spanned::new(term, start.merge(dim2_span)));
            }
            let term = match dim1 {
                BudgetDim::Len(array) => BudgetTerm::Linear {
                    num: num.node,
                    den: 1,
                    array,
                },
                dim => BudgetTerm::DimLinear {
                    num: num.node,
                    den: 1,
                    dim,
                },
            };
            return Ok(Spanned::new(term, start.merge(dim1_span)));
        }

        Ok(Spanned::new(BudgetTerm::Const(num.node), start))
    }

    // -----------------------------------------------------------------------
    // Types
    // -----------------------------------------------------------------------

    fn parse_dim_expr(&mut self, context: &str) -> Result<Spanned<DimExpr>, SpecError> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::Int(v) => {
                self.bump();
                Ok(Spanned::new(DimExpr::Lit(v), tok.span))
            }
            _ if tok.kind.as_contextual_ident().is_some() => {
                let name = tok.kind.as_contextual_ident().unwrap().to_string();
                self.bump();
                Ok(Spanned::new(DimExpr::Param(name), tok.span))
            }
            _ => Err(SpecError::Parse {
                span: tok.span,
                message: format!(
                    "expected {context} integer or parameter name, found {:?}",
                    tok.kind
                ),
            }),
        }
    }

    #[inline(never)]
    fn parse_graded_type(&mut self) -> Result<Spanned<TypeExpr>, SpecError> {
        let start_span = self.peek().span;
        self.enter_depth(start_span)?;
        let linear_span = self.eat(&TokenKind::KwLinear);
        let inner = match self.parse_type_expr() {
            Ok(t) => t,
            Err(e) => {
                self.exit_depth();
                return Err(e);
            }
        };
        let (secrecy, sec_span) = if let Some(sp) = self.eat(&TokenKind::KwSecret) {
            (Some(Secrecy::Secret), Some(sp))
        } else if let Some(sp) = self.eat(&TokenKind::KwPublic) {
            (Some(Secrecy::Public), Some(sp))
        } else {
            (None, None)
        };
        self.exit_depth();
        if linear_span.is_none() && secrecy.is_none() {
            Ok(inner)
        } else {
            let start = linear_span.unwrap_or(inner.span);
            let end = sec_span.unwrap_or(inner.span);
            Ok(Spanned::new(
                TypeExpr::Graded {
                    linear: linear_span.is_some(),
                    inner: Box::new(inner),
                    secrecy,
                },
                start.merge(end),
            ))
        }
    }

    #[inline(never)]
    fn parse_type_expr(&mut self) -> Result<Spanned<TypeExpr>, SpecError> {
        let tok = self.peek().clone();
        self.enter_depth(tok.span)?;
        let res = self.parse_type_expr_inner(tok);
        self.exit_depth();
        res
    }

    #[inline(never)]
    fn parse_type_expr_inner(&mut self, tok: Token) -> Result<Spanned<TypeExpr>, SpecError> {
        match tok.kind {
            TokenKind::KwU64 => {
                self.bump();
                Ok(Spanned::new(TypeExpr::U64, tok.span))
            }
            TokenKind::KwBool => {
                self.bump();
                Ok(Spanned::new(TypeExpr::Bool, tok.span))
            }
            TokenKind::KwUnit => {
                self.bump();
                Ok(Spanned::new(TypeExpr::Unit, tok.span))
            }
            TokenKind::KwU8 => {
                self.bump();
                Ok(Spanned::new(TypeExpr::U8, tok.span))
            }
            TokenKind::KwI64 => {
                self.bump();
                Ok(Spanned::new(TypeExpr::I64, tok.span))
            }
            TokenKind::KwRat => {
                self.bump();
                Ok(Spanned::new(TypeExpr::Rat, tok.span))
            }
            TokenKind::KwReal => {
                let start = self.bump().span;
                if self.eat(&TokenKind::PlusMinus).is_some() {
                    let eps = self.parse_rat_lit("Real error bound")?;
                    let span = start.merge(eps.span);
                    Ok(Spanned::new(TypeExpr::Real { eps: Some(eps) }, span))
                } else {
                    Ok(Spanned::new(TypeExpr::Real { eps: None }, start))
                }
            }
            TokenKind::KwFixed => {
                let start = self.bump().span;
                self.expect(&TokenKind::Lt, "'<'")?;
                let scale = self.expect_int("Fixed scale")?;
                let end = self.expect_type_gt()?;
                Ok(Spanned::new(
                    TypeExpr::Fixed { scale: scale.node },
                    start.merge(end),
                ))
            }
            TokenKind::KwEntropyType => {
                self.bump();
                Ok(Spanned::new(TypeExpr::Entropy, tok.span))
            }
            TokenKind::KwBytes => {
                let start = self.bump().span;
                if self.eat(&TokenKind::LBracket).is_some() {
                    let min_len = self.parse_dim_expr("Bytes minimum length")?;
                    let max_len = if self.eat(&TokenKind::DotDot).is_some() {
                        self.parse_dim_expr("Bytes maximum length")?
                    } else {
                        min_len.clone()
                    };
                    let end = self.expect(&TokenKind::RBracket, "']'")?;
                    Ok(Spanned::new(
                        TypeExpr::Bytes {
                            min_len: Some(min_len),
                            max_len: Some(max_len),
                        },
                        start.merge(end),
                    ))
                } else {
                    Ok(Spanned::new(
                        TypeExpr::Bytes {
                            min_len: None,
                            max_len: None,
                        },
                        start,
                    ))
                }
            }
            TokenKind::KwArray => {
                let start = self.bump().span;
                self.expect(&TokenKind::Lt, "'<'")?;
                let elem = self.parse_graded_type()?;
                self.expect_type_gt()?;
                self.expect(&TokenKind::LBracket, "'['")?;
                let min_len = self.parse_dim_expr("array minimum length")?;
                let max_len = if self.eat(&TokenKind::DotDot).is_some() {
                    self.parse_dim_expr("array maximum length")?
                } else {
                    min_len.clone()
                };
                let end = self.expect(&TokenKind::RBracket, "']'")?;
                let ty = if elem.node == TypeExpr::U64 {
                    TypeExpr::ArrayU64 { min_len, max_len }
                } else {
                    TypeExpr::Array {
                        elem: Box::new(elem),
                        min_len,
                        max_len,
                    }
                };
                Ok(Spanned::new(ty, start.merge(end)))
            }
            TokenKind::KwBitset => {
                let start = self.bump().span;
                self.expect(&TokenKind::Lt, "'<'")?;
                let width = self.parse_dim_expr("bitset width")?;
                let end = self.expect_type_gt()?;
                Ok(Spanned::new(TypeExpr::Bitset { width }, start.merge(end)))
            }
            TokenKind::KwMap => {
                let start = self.bump().span;
                self.expect(&TokenKind::Lt, "'<'")?;
                let key = self.parse_graded_type()?;
                self.expect(&TokenKind::Comma, "','")?;
                let val = self.parse_graded_type()?;
                let mut end = self.expect_type_gt()?;
                let cap = if self.eat(&TokenKind::LBracket).is_some() {
                    let dim = self.parse_dim_expr("Map capacity")?;
                    end = self.expect(&TokenKind::RBracket, "']'")?;
                    Some(dim)
                } else {
                    None
                };
                Ok(Spanned::new(
                    TypeExpr::Map {
                        key: Box::new(key),
                        val: Box::new(val),
                        cap,
                    },
                    start.merge(end),
                ))
            }
            TokenKind::KwSet => {
                let start = self.bump().span;
                self.expect(&TokenKind::Lt, "'<'")?;
                let elem = self.parse_graded_type()?;
                let mut end = self.expect_type_gt()?;
                let cap = if self.eat(&TokenKind::LBracket).is_some() {
                    let dim = self.parse_dim_expr("Set capacity")?;
                    end = self.expect(&TokenKind::RBracket, "']'")?;
                    Some(dim)
                } else {
                    None
                };
                Ok(Spanned::new(
                    TypeExpr::Set {
                        elem: Box::new(elem),
                        cap,
                    },
                    start.merge(end),
                ))
            }
            TokenKind::KwOption => {
                let start = self.bump().span;
                self.expect(&TokenKind::Lt, "'<'")?;
                let inner = self.parse_graded_type()?;
                let end = self.expect_type_gt()?;
                Ok(Spanned::new(
                    TypeExpr::Option {
                        inner: Box::new(inner),
                    },
                    start.merge(end),
                ))
            }
            TokenKind::KwResult => {
                let start = self.bump().span;
                self.expect(&TokenKind::Lt, "'<'")?;
                let ok = self.parse_graded_type()?;
                self.expect(&TokenKind::Comma, "','")?;
                let err = if self.eat(&TokenKind::KwRejectType).is_some() {
                    None
                } else {
                    Some(Box::new(self.parse_graded_type()?))
                };
                let end = self.expect_type_gt()?;
                Ok(Spanned::new(
                    TypeExpr::Result {
                        ok: Box::new(ok),
                        err,
                    },
                    start.merge(end),
                ))
            }
            TokenKind::KwDist => {
                let start = self.bump().span;
                self.expect(&TokenKind::Lt, "'<'")?;
                let inner = self.parse_graded_type()?;
                let end = self.expect_type_gt()?;
                Ok(Spanned::new(
                    TypeExpr::Dist {
                        inner: Box::new(inner),
                    },
                    start.merge(end),
                ))
            }
            TokenKind::KwBag => {
                let start = self.bump().span;
                self.expect(&TokenKind::Lt, "'<'")?;
                let species = self.expect_ident("Bag species")?;
                let mut end = self.expect_type_gt()?;
                let cap = if self.eat(&TokenKind::LBracket).is_some() {
                    let dim = self.parse_dim_expr("Bag capacity")?;
                    end = self.expect(&TokenKind::RBracket, "']'")?;
                    Some(dim)
                } else {
                    None
                };
                Ok(Spanned::new(
                    TypeExpr::Bag { species, cap },
                    start.merge(end),
                ))
            }
            TokenKind::KwChan => {
                let start = self.bump().span;
                self.expect(&TokenKind::Lt, "'<'")?;
                let elem = self.parse_graded_type()?;
                let end = self.expect_type_gt()?;
                Ok(Spanned::new(
                    TypeExpr::Chan {
                        elem: Box::new(elem),
                    },
                    start.merge(end),
                ))
            }
            TokenKind::KwSpecType => {
                let start = self.bump().span;
                if self.eat(&TokenKind::Lt).is_some() {
                    let lvl = self.expect_int("Spec level")?;
                    let end = self.expect_type_gt()?;
                    Ok(Spanned::new(
                        TypeExpr::Spec {
                            level: Some(lvl.node),
                        },
                        start.merge(end),
                    ))
                } else {
                    Ok(Spanned::new(TypeExpr::Spec { level: None }, start))
                }
            }
            TokenKind::KwCert => {
                self.bump();
                Ok(Spanned::new(TypeExpr::Cert, tok.span))
            }
            TokenKind::Ident(name) => {
                self.bump();
                Ok(Spanned::new(TypeExpr::Named(name), tok.span))
            }
            _ => Err(SpecError::Parse {
                span: tok.span,
                message: format!("expected type expression, found {:?}", tok.kind),
            }),
        }
    }

    // -----------------------------------------------------------------------
    // Expressions (LL(2) precedence climbing + postfix chaining)
    // -----------------------------------------------------------------------

    fn parse_expr(&mut self) -> Result<Spanned<Expr>, SpecError> {
        let span = self.peek().span;
        self.enter_depth(span)?;
        let res = self.parse_bool_binop(1);
        self.exit_depth();
        res
    }

    fn parse_bool_binop(&mut self, min_prec: u8) -> Result<Spanned<Expr>, SpecError> {
        let mut lhs = self.parse_cmp()?;
        let mut chain_len = 0usize;
        while let Some((op, prec, right_assoc)) = bool_binop_info(&self.peek().kind) {
            if prec < min_prec {
                break;
            }
            let op_span = self.bump().span;
            chain_len += 1;
            if self.depth + chain_len > MAX_PARSE_DEPTH {
                return Err(SpecError::Parse {
                    span: op_span,
                    message: format!("expression nesting depth exceeds limit ({MAX_PARSE_DEPTH})"),
                });
            }
            let next_min = if right_assoc { prec } else { prec + 1 };
            self.enter_depth(op_span)?;
            let rhs_res = self.parse_bool_binop(next_min);
            self.exit_depth();
            let rhs = rhs_res?;
            let span = lhs.span.merge(rhs.span);
            lhs = Spanned::new(
                Expr::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            );
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<Spanned<Expr>, SpecError> {
        let lhs = self.parse_arith_binop(6)?;
        let op = match self.peek().kind {
            TokenKind::EqEq => Some(BinOp::Eq),
            TokenKind::Ne => Some(BinOp::Ne),
            TokenKind::Le => Some(BinOp::Le),
            TokenKind::Ge => Some(BinOp::Ge),
            TokenKind::Lt => Some(BinOp::Lt),
            TokenKind::Gt => Some(BinOp::Gt),
            _ => None,
        };
        if let Some(op) = op {
            self.bump();
            let rhs = self.parse_arith_binop(6)?;
            let span = lhs.span.merge(rhs.span);
            Ok(Spanned::new(
                Expr::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            ))
        } else {
            Ok(lhs)
        }
    }

    fn parse_arith_binop(&mut self, min_prec: u8) -> Result<Spanned<Expr>, SpecError> {
        let mut lhs = self.parse_unary()?;
        let mut chain_len = 0usize;
        while let Some((op, prec)) = arith_binop_info(&self.peek().kind) {
            if prec < min_prec {
                break;
            }
            let op_span = self.bump().span;
            chain_len += 1;
            if self.depth + chain_len > MAX_PARSE_DEPTH {
                return Err(SpecError::Parse {
                    span: op_span,
                    message: format!("expression nesting depth exceeds limit ({MAX_PARSE_DEPTH})"),
                });
            }
            self.enter_depth(op_span)?;
            let rhs_res = self.parse_arith_binop(prec + 1);
            self.exit_depth();
            let rhs = rhs_res?;
            let span = lhs.span.merge(rhs.span);
            lhs = Spanned::new(
                Expr::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            );
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<Spanned<Expr>, SpecError> {
        match self.peek().kind {
            TokenKind::Bang => {
                let start = self.bump().span;
                self.enter_depth(start)?;
                let inner_res = self.parse_unary();
                self.exit_depth();
                let inner = inner_res?;
                let span = start.merge(inner.span);
                Ok(Spanned::new(Expr::Not(Box::new(inner)), span))
            }
            TokenKind::Minus => {
                let start = self.bump().span;
                self.enter_depth(start)?;
                let inner_res = self.parse_unary();
                self.exit_depth();
                let inner = inner_res?;
                let span = start.merge(inner.span);
                Ok(Spanned::new(Expr::Neg(Box::new(inner)), span))
            }
            TokenKind::Tilde => {
                let start = self.bump().span;
                self.enter_depth(start)?;
                let inner_res = self.parse_unary();
                self.exit_depth();
                let inner = inner_res?;
                let span = start.merge(inner.span);
                Ok(Spanned::new(Expr::BitNot(Box::new(inner)), span))
            }
            TokenKind::KwForall | TokenKind::KwExists => self.parse_quantifier(),
            TokenKind::KwIf => self.parse_ite(),
            TokenKind::KwLet => self.parse_let(),
            _ => self.parse_postfix(),
        }
    }

    #[inline(never)]
    fn parse_quantifier(&mut self) -> Result<Spanned<Expr>, SpecError> {
        let is_forall = self.peek().kind == TokenKind::KwForall;
        let start = self.bump().span;
        let first_var = self.expect_ident("quantifier variable")?;

        // LL(2) disambiguation: `in` -> bounded range quantifier; `:` -> typed quantifier.
        if self.eat(&TokenKind::Colon).is_some() {
            let first_ty = self.parse_type_expr()?;
            let mut binders = vec![(first_var, first_ty)];
            while self.eat(&TokenKind::Comma).is_some() {
                let v = self.expect_ident("quantifier variable")?;
                self.expect(&TokenKind::Colon, "':'")?;
                let t = self.parse_type_expr()?;
                binders.push((v, t));
            }
            self.expect(&TokenKind::Colon, "':'")?;
            let body = self.parse_expr()?;
            let span = start.merge(body.span);
            let node = if is_forall {
                Expr::ForallTyped {
                    binders,
                    body: Box::new(body),
                }
            } else {
                Expr::ExistsTyped {
                    binders,
                    body: Box::new(body),
                }
            };
            return Ok(Spanned::new(node, span));
        }

        self.expect(&TokenKind::KwIn, "'in'")?;
        let lo = self.parse_expr()?;
        self.expect(&TokenKind::DotDot, "'..'")?;
        let hi = self.parse_expr()?;
        self.expect(&TokenKind::Colon, "':'")?;
        let body = self.parse_expr()?;
        let span = start.merge(body.span);
        let node = if is_forall {
            Expr::Forall {
                var: first_var,
                lo: Box::new(lo),
                hi: Box::new(hi),
                body: Box::new(body),
            }
        } else {
            Expr::Exists {
                var: first_var,
                lo: Box::new(lo),
                hi: Box::new(hi),
                body: Box::new(body),
            }
        };
        Ok(Spanned::new(node, span))
    }

    #[inline(never)]
    fn parse_ite(&mut self) -> Result<Spanned<Expr>, SpecError> {
        let start = self.bump().span;
        let cond = self.parse_expr()?;
        self.expect(&TokenKind::KwThen, "'then'")?;
        let then_branch = self.parse_expr()?;
        self.expect(&TokenKind::KwElse, "'else'")?;
        let else_branch = self.parse_expr()?;
        let span = start.merge(else_branch.span);
        Ok(Spanned::new(
            Expr::Ite {
                cond: Box::new(cond),
                then_branch: Box::new(then_branch),
                else_branch: Box::new(else_branch),
            },
            span,
        ))
    }

    #[inline(never)]
    fn parse_let(&mut self) -> Result<Spanned<Expr>, SpecError> {
        let start = self.bump().span;
        let var = self.expect_ident("let variable")?;
        self.expect(&TokenKind::Eq, "'='")?;
        let value = self.parse_expr()?;
        self.expect(&TokenKind::KwIn, "'in'")?;
        let body = self.parse_expr()?;
        let span = start.merge(body.span);
        Ok(Spanned::new(
            Expr::Let {
                var,
                value: Box::new(value),
                body: Box::new(body),
            },
            span,
        ))
    }

    fn parse_postfix(&mut self) -> Result<Spanned<Expr>, SpecError> {
        let mut expr = self.parse_atom()?;
        let mut chain_len = 0usize;
        loop {
            if let Some(dot_span) = self.eat(&TokenKind::Dot) {
                chain_len += 1;
                if self.depth + chain_len > MAX_PARSE_DEPTH {
                    return Err(SpecError::Parse {
                        span: dot_span,
                        message: format!(
                            "expression nesting depth exceeds limit ({MAX_PARSE_DEPTH})"
                        ),
                    });
                }
                let field = self.expect_ident("field")?;
                let span = expr.span.merge(field.span);
                expr = match expr.node {
                    Expr::Var(name) => Spanned::new(
                        Expr::FieldAccess {
                            alias: Spanned::new(name, expr.span),
                            field,
                        },
                        span,
                    ),
                    _ => Spanned::new(
                        Expr::PostfixField {
                            base: Box::new(expr),
                            field,
                        },
                        span,
                    ),
                };
            } else if let Some(lbrack_span) = self.eat(&TokenKind::LBracket) {
                chain_len += 1;
                if self.depth + chain_len > MAX_PARSE_DEPTH {
                    return Err(SpecError::Parse {
                        span: lbrack_span,
                        message: format!(
                            "expression nesting depth exceeds limit ({MAX_PARSE_DEPTH})"
                        ),
                    });
                }
                let prev = self.allow_struct_lit;
                self.allow_struct_lit = true;
                let idx_res = self.parse_expr();
                self.allow_struct_lit = prev;
                let index = idx_res?;
                let end = self.expect(&TokenKind::RBracket, "']'")?;
                let span = expr.span.merge(end);
                expr = match expr.node {
                    Expr::Var(name) => Spanned::new(
                        Expr::Index {
                            array: Spanned::new(name, expr.span),
                            index: Box::new(index),
                        },
                        span,
                    ),
                    Expr::FieldAccess { alias, field } => Spanned::new(
                        Expr::FieldIndex {
                            alias,
                            field,
                            index: Box::new(index),
                        },
                        span,
                    ),
                    _ => Spanned::new(
                        Expr::PostfixIndex {
                            base: Box::new(expr),
                            index: Box::new(index),
                        },
                        span,
                    ),
                };
            } else {
                break;
            }
        }
        Ok(expr)
    }

    fn parse_atom(&mut self) -> Result<Spanned<Expr>, SpecError> {
        let tok_kind = &self.peek().kind;
        let next_is_lparen = self.peek_at(1).kind == TokenKind::LParen;

        match tok_kind {
            TokenKind::Int(v) => {
                let v = *v;
                let span = self.bump().span;
                Ok(Spanned::new(Expr::Int(v), span))
            }
            TokenKind::KwTrue => {
                let span = self.bump().span;
                Ok(Spanned::new(Expr::Bool(true), span))
            }
            TokenKind::KwFalse => {
                let span = self.bump().span;
                Ok(Spanned::new(Expr::Bool(false), span))
            }
            TokenKind::LParen => {
                let start = self.bump().span;
                if let Some(end) = self.eat(&TokenKind::RParen) {
                    return Ok(Spanned::new(Expr::Unit, start.merge(end)));
                }
                let prev = self.allow_struct_lit;
                self.allow_struct_lit = true;
                let inner_res = self.parse_expr();
                self.allow_struct_lit = prev;
                let inner = inner_res?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(inner.node, start.merge(end)))
            }
            TokenKind::LBracket
            | TokenKind::KwNew
            | TokenKind::KwEmp
            | TokenKind::KwOwns
            | TokenKind::KwRegion
            | TokenKind::KwDisjoint
            | TokenKind::KwProb
            | TokenKind::KwExpected
            | TokenKind::KwDist
            | TokenKind::KwDo
            | TokenKind::KwHappensBefore
            | TokenKind::KwAlways
            | TokenKind::KwEventually
            | TokenKind::KwUntil
            | TokenKind::KwFair
            | TokenKind::KwKnows
            | TokenKind::KwCommonKnowledge => self.parse_v3_atom(),
            _ if next_is_lparen
                && matches!(
                    tok_kind,
                    TokenKind::KwLen
                        | TokenKind::KwOld
                        | TokenKind::KwSum
                        | TokenKind::KwBit
                        | TokenKind::KwSetBit
                        | TokenKind::KwClearBit
                        | TokenKind::KwPopcount
                        | TokenKind::KwMin
                        | TokenKind::KwMax
                        | TokenKind::KwCount
                        | TokenKind::KwLog2
                ) =>
            {
                self.parse_builtin_call()
            }
            _ if tok_kind.as_contextual_ident().is_some() => self.parse_ident_atom(),
            _ => {
                let tok = self.peek();
                Err(SpecError::Parse {
                    span: tok.span,
                    message: format!("expected expression, found {:?}", tok.kind),
                })
            }
        }
    }

    #[inline(never)]
    fn parse_v3_atom(&mut self) -> Result<Spanned<Expr>, SpecError> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::LBracket => {
                let start = self.bump().span;
                let elems = self.parse_expr_list_until(&TokenKind::RBracket)?;
                let end = self.expect(&TokenKind::RBracket, "']'")?;
                Ok(Spanned::new(Expr::ArrayLit(elems), start.merge(end)))
            }
            TokenKind::KwNew => {
                let start = self.bump().span;
                self.expect(&TokenKind::KwChan, "'Chan'")?;
                self.expect(&TokenKind::Lt, "'<'")?;
                let elem_ty = self.parse_graded_type()?;
                let end = self.expect_type_gt()?;
                Ok(Spanned::new(
                    Expr::NewChan(Box::new(elem_ty)),
                    start.merge(end),
                ))
            }
            TokenKind::KwEmp => {
                let span = self.bump().span;
                Ok(Spanned::new(Expr::FrameEmp, span))
            }
            TokenKind::KwOwns => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let inner = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(
                    Expr::FrameOwns(Box::new(inner)),
                    start.merge(end),
                ))
            }
            TokenKind::KwRegion => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let base = self.parse_expr()?;
                self.expect(&TokenKind::Comma, "','")?;
                let len = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(
                    Expr::FrameRegion {
                        base: Box::new(base),
                        len: Box::new(len),
                    },
                    start.merge(end),
                ))
            }
            TokenKind::KwDisjoint => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let lhs = self.parse_expr()?;
                self.expect(&TokenKind::Comma, "','")?;
                let rhs = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(
                    Expr::FrameDisjoint {
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                    },
                    start.merge(end),
                ))
            }
            TokenKind::KwProb => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let inner = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(Expr::Prob(Box::new(inner)), start.merge(end)))
            }
            TokenKind::KwExpected => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let inner = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(
                    Expr::Expected(Box::new(inner)),
                    start.merge(end),
                ))
            }
            TokenKind::KwDist => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let target = self.parse_expr()?;
                self.expect(&TokenKind::KwOver, "'over'")?;
                let over = self.parse_expr_list_until(&TokenKind::RParen)?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(
                    Expr::DistOver {
                        target: Box::new(target),
                        over,
                    },
                    start.merge(end),
                ))
            }
            TokenKind::KwDo => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let first = self.expect_ident("do target")?;
                let (run, var) = if self.eat(&TokenKind::Comma).is_some() {
                    let v = self.expect_ident("do variable")?;
                    (Some(first), v)
                } else {
                    (None, first)
                };
                self.expect(&TokenKind::Eq, "'='")?;
                let value = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(
                    Expr::DoIntervene {
                        run,
                        var,
                        value: Box::new(value),
                    },
                    start.merge(end),
                ))
            }
            TokenKind::KwHappensBefore => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let first = self.parse_expr()?;
                self.expect(&TokenKind::Comma, "','")?;
                let second = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(
                    Expr::HappensBefore {
                        first: Box::new(first),
                        second: Box::new(second),
                    },
                    start.merge(end),
                ))
            }
            TokenKind::KwAlways => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let inner = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(
                    Expr::Always(Box::new(inner)),
                    start.merge(end),
                ))
            }
            TokenKind::KwEventually => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let inner = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(
                    Expr::Eventually(Box::new(inner)),
                    start.merge(end),
                ))
            }
            TokenKind::KwUntil => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let lhs = self.parse_expr()?;
                self.expect(&TokenKind::Comma, "','")?;
                let rhs = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(
                    Expr::Until {
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                    },
                    start.merge(end),
                ))
            }
            TokenKind::KwFair => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let inner = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(Expr::Fair(Box::new(inner)), start.merge(end)))
            }
            TokenKind::KwKnows => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let principal = self.expect_ident("principal")?;
                self.expect(&TokenKind::Comma, "','")?;
                let pred = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(
                    Expr::Knows {
                        principal,
                        pred: Box::new(pred),
                    },
                    start.merge(end),
                ))
            }
            TokenKind::KwCommonKnowledge => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let inner = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(
                    Expr::CommonKnowledge(Box::new(inner)),
                    start.merge(end),
                ))
            }
            _ => unreachable!("checked by parse_atom"),
        }
    }

    #[inline(never)]
    fn parse_ident_atom(&mut self) -> Result<Spanned<Expr>, SpecError> {
        let tok = self.peek().clone();
        let name = tok.kind.as_contextual_ident().unwrap().to_string();
        let ident = Spanned::new(name, tok.span);
        self.bump();

        // Enum variant path: `Enum::Variant` or `Enum::Variant(args...)`
        if self.eat(&TokenKind::ColonColon).is_some() {
            let variant = self.expect_ident("enum variant")?;
            let mut end = variant.span;
            let args = if self.eat(&TokenKind::LParen).is_some() {
                let a = self.parse_expr_list_until(&TokenKind::RParen)?;
                end = self.expect(&TokenKind::RParen, "')'")?;
                a
            } else {
                Vec::new()
            };
            return Ok(Spanned::new(
                Expr::EnumVariant {
                    enum_name: ident,
                    variant,
                    args,
                },
                tok.span.merge(end),
            ));
        }

        // Struct literal: `Struct { field: expr, ... }` (disabled inside `if cond { ... }`)
        if self.allow_struct_lit && self.eat(&TokenKind::LBrace).is_some() {
            let mut fields = Vec::new();
            while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
                let f_name = self.expect_ident("struct field")?;
                self.expect(&TokenKind::Colon, "':'")?;
                let prev = self.allow_struct_lit;
                self.allow_struct_lit = true;
                let f_val_res = self.parse_expr();
                self.allow_struct_lit = prev;
                let f_val = f_val_res?;
                fields.push((f_name, f_val));
                if self.eat(&TokenKind::Comma).is_none() {
                    break;
                }
            }
            let end = self.expect(&TokenKind::RBrace, "'}'")?;
            return Ok(Spanned::new(
                Expr::StructLit {
                    name: ident,
                    fields,
                },
                tok.span.merge(end),
            ));
        }

        // Function/predicate call: `f(args...)`
        if self.eat(&TokenKind::LParen).is_some() {
            let args = self.parse_expr_list_until(&TokenKind::RParen)?;
            let end = self.expect(&TokenKind::RParen, "')'")?;
            return Ok(Spanned::new(
                Expr::Call { name: ident, args },
                tok.span.merge(end),
            ));
        }

        Ok(Spanned::new(Expr::Var(ident.node), ident.span))
    }

    #[inline(never)]
    fn parse_builtin_call(&mut self) -> Result<Spanned<Expr>, SpecError> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::KwLen => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let inner = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                let node = match inner.node {
                    Expr::Var(name) => Expr::Len(Spanned::new(name, inner.span)),
                    _ => Expr::LenExpr(Box::new(inner)),
                };
                Ok(Spanned::new(node, start.merge(end)))
            }
            TokenKind::KwOld => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let inner = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                let node = match inner.node {
                    Expr::Var(name) => Expr::OldVar(Spanned::new(name, inner.span)),
                    Expr::FieldAccess { alias, field } => Expr::OldField { alias, field },
                    Expr::Index { array, index } => Expr::OldIndex { array, index },
                    Expr::FieldIndex {
                        alias,
                        field,
                        index,
                    } => Expr::OldFieldIndex {
                        alias,
                        field,
                        index,
                    },
                    _ => Expr::OldExpr(Box::new(inner)),
                };
                Ok(Spanned::new(node, start.merge(end)))
            }
            TokenKind::KwSum => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                if self.peek().kind.as_contextual_ident().is_some()
                    && self.peek_at(1).kind == TokenKind::KwIn
                {
                    let var = self.expect_ident("sum variable")?;
                    self.expect(&TokenKind::KwIn, "'in'")?;
                    let lo = self.parse_expr()?;
                    self.expect(&TokenKind::DotDot, "'..'")?;
                    let hi = self.parse_expr()?;
                    self.expect(&TokenKind::Colon, "':'")?;
                    let body = self.parse_expr()?;
                    let end = self.expect(&TokenKind::RParen, "')'")?;
                    return Ok(Spanned::new(
                        Expr::SumRange {
                            var,
                            lo: Box::new(lo),
                            hi: Box::new(hi),
                            body: Box::new(body),
                        },
                        start.merge(end),
                    ));
                }
                let inner = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                let node = match inner.node {
                    Expr::Var(name) => Expr::Sum(Spanned::new(name, inner.span)),
                    Expr::FieldAccess { alias, field } => Expr::SumField { alias, field },
                    _ => Expr::SumExpr(Box::new(inner)),
                };
                Ok(Spanned::new(node, start.merge(end)))
            }
            TokenKind::KwBit => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let target = self.parse_expr()?;
                self.expect(&TokenKind::Comma, "','")?;
                let index = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(
                    Expr::Bit {
                        target: Box::new(target),
                        index: Box::new(index),
                    },
                    start.merge(end),
                ))
            }
            TokenKind::KwSetBit => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let target = self.parse_expr()?;
                self.expect(&TokenKind::Comma, "','")?;
                let index = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(
                    Expr::SetBit {
                        target: Box::new(target),
                        index: Box::new(index),
                    },
                    start.merge(end),
                ))
            }
            TokenKind::KwClearBit => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let target = self.parse_expr()?;
                self.expect(&TokenKind::Comma, "','")?;
                let index = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(
                    Expr::ClearBit {
                        target: Box::new(target),
                        index: Box::new(index),
                    },
                    start.merge(end),
                ))
            }
            TokenKind::KwPopcount => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let target = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(
                    Expr::Popcount(Box::new(target)),
                    start.merge(end),
                ))
            }
            TokenKind::KwMin => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let lhs = self.parse_expr()?;
                self.expect(&TokenKind::Comma, "','")?;
                let rhs = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(
                    Expr::Min {
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                    },
                    start.merge(end),
                ))
            }
            TokenKind::KwMax => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let lhs = self.parse_expr()?;
                self.expect(&TokenKind::Comma, "','")?;
                let rhs = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(
                    Expr::Max {
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                    },
                    start.merge(end),
                ))
            }
            TokenKind::KwLog2 => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let target = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(
                    Expr::Log2(Box::new(target)),
                    start.merge(end),
                ))
            }
            TokenKind::KwCount => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let var = self.expect_ident("count variable")?;
                self.expect(&TokenKind::KwIn, "'in'")?;
                let lo = self.parse_expr()?;
                self.expect(&TokenKind::DotDot, "'..'")?;
                let hi = self.parse_expr()?;
                self.expect(&TokenKind::Colon, "':'")?;
                let body = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(
                    Expr::Count {
                        var,
                        lo: Box::new(lo),
                        hi: Box::new(hi),
                        body: Box::new(body),
                    },
                    start.merge(end),
                ))
            }
            _ => unreachable!("checked by caller"),
        }
    }
}

const fn bool_binop_info(kind: &TokenKind) -> Option<(BinOp, u8, bool)> {
    match kind {
        TokenKind::Iff => Some((BinOp::Iff, 1, false)),
        TokenKind::Arrow => Some((BinOp::Implies, 2, true)),
        TokenKind::OrOr => Some((BinOp::Or, 3, false)),
        TokenKind::AndAnd => Some((BinOp::And, 4, false)),
        _ => None,
    }
}

const fn arith_binop_info(kind: &TokenKind) -> Option<(BinOp, u8)> {
    match kind {
        TokenKind::Pipe => Some((BinOp::BitOr, 6)),
        TokenKind::Caret => Some((BinOp::BitXor, 7)),
        TokenKind::Amp => Some((BinOp::BitAnd, 8)),
        TokenKind::Shl => Some((BinOp::Shl, 9)),
        TokenKind::Shr => Some((BinOp::Shr, 9)),
        TokenKind::Plus => Some((BinOp::Add, 10)),
        TokenKind::Minus => Some((BinOp::Sub, 10)),
        TokenKind::Star => Some((BinOp::Mul, 11)),
        TokenKind::Slash => Some((BinOp::Div, 11)),
        TokenKind::Percent => Some((BinOp::Mod, 11)),
        _ => None,
    }
}
