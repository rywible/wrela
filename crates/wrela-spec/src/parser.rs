use crate::ast::{
    BinOp, BudgetClause, BudgetExprAst, BudgetTerm, ComposeSpec, DeployBlock, DimExpr, Durability,
    EffectDecl, ExposeEffectDecl, ExposeHandlerDecl, Expr, HandlerStmt, LValue, MachineSpec,
    OnHandler, ParamDecl, PickTiePolicy, PureSpec, PureTiePolicy, ReplyKind, RouteDecl, SpecError,
    SpecFile, Spanned, StateDecl, TopItem, TypeExpr, UseDecl, VarDecl,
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

/// Parses a slice of tokens produced by `token::tokenize` into a `SpecFile` AST.
pub fn parse_tokens(tokens: &[Token]) -> Result<SpecFile, SpecError> {
    let mut parser = Parser::new(tokens);
    parser.parse_file()
}

struct Parser<'a> {
    tokens: &'a [Token],
    pos: usize,
    depth: usize,
}

impl<'a> Parser<'a> {
    fn new(tokens: &'a [Token]) -> Self {
        Self {
            tokens,
            pos: 0,
            depth: 0,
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
        self.tokens
            .get(self.pos)
            .unwrap_or_else(|| self.tokens.last().expect("token stream contains Eof"))
    }

    fn peek_at(&self, delta: usize) -> &Token {
        self.tokens
            .get(self.pos + delta)
            .unwrap_or_else(|| self.tokens.last().expect("token stream contains Eof"))
    }

    fn bump(&mut self) -> Token {
        let tok = self.peek().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn check(&self, expected: &TokenKind) -> bool {
        &self.peek().kind == expected
    }

    fn eat(&mut self, expected: &TokenKind) -> Option<Span> {
        if self.check(expected) {
            Some(self.bump().span)
        } else {
            None
        }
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

    fn parse_file(&mut self) -> Result<SpecFile, SpecError> {
        let mut items = Vec::new();
        while !self.check(&TokenKind::Eof) {
            match self.peek().kind {
                TokenKind::KwSpec => items.push(TopItem::Pure(self.parse_pure_spec()?)),
                TokenKind::KwMachine => items.push(TopItem::Machine(self.parse_machine_spec()?)),
                TokenKind::KwCompose => items.push(TopItem::Compose(self.parse_compose_spec()?)),
                TokenKind::KwDeploy => items.push(TopItem::Deploy(self.parse_deploy_block()?)),
                _ => {
                    let tok = self.peek();
                    return Err(SpecError::Parse {
                        span: tok.span,
                        message: format!(
                            "expected top-level 'spec', 'machine', 'compose', or 'deploy', found {:?}",
                            tok.kind
                        ),
                    });
                }
            }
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

    fn parse_pure_spec(&mut self) -> Result<PureSpec, SpecError> {
        let start = self.expect(&TokenKind::KwSpec, "'spec'")?;
        let name = self.expect_ident("spec name")?;
        self.expect(&TokenKind::LBrace, "'{'")?;

        let mut inputs = Vec::new();
        let mut outputs = Vec::new();
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        let mut ties = Vec::new();
        let mut budgets = Vec::new();
        let mut labels = Vec::new();

        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            match self.peek().kind {
                TokenKind::KwInput => {
                    inputs.push(self.parse_var_decl(&TokenKind::KwInput, "'input'")?);
                }
                TokenKind::KwOutput => {
                    outputs.push(self.parse_var_decl(&TokenKind::KwOutput, "'output'")?);
                }
                TokenKind::KwRequire => {
                    self.bump();
                    requires.push(self.parse_expr()?);
                }
                TokenKind::KwEnsure => {
                    self.bump();
                    ensures.push(self.parse_expr()?);
                }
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
                            "unexpected token {:?} inside 'spec' block; expected 'input', 'output', 'require', 'ensure', 'tie', 'budget', or 'label'",
                            tok.kind
                        ),
                    });
                }
            }
        }

        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(PureSpec {
            name,
            inputs,
            outputs,
            requires,
            ensures,
            ties,
            budgets,
            labels,
            span: start.merge(end),
        })
    }

    fn parse_machine_spec(&mut self) -> Result<MachineSpec, SpecError> {
        let start = self.expect(&TokenKind::KwMachine, "'machine'")?;
        let name = self.expect_ident("machine name")?;
        self.expect(&TokenKind::LBrace, "'{'")?;

        let mut params = Vec::new();
        let mut states = Vec::new();
        let mut effects = Vec::new();
        let mut invariants = Vec::new();
        let mut handlers = Vec::new();
        let mut budgets = Vec::new();
        let mut labels = Vec::new();

        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            match self.peek().kind {
                TokenKind::KwParam => params.push(self.parse_param_decl()?),
                TokenKind::KwState => states.push(self.parse_state_decl()?),
                TokenKind::KwEffect => effects.push(self.parse_effect_decl()?),
                TokenKind::KwInvariant => {
                    self.bump();
                    invariants.push(self.parse_expr()?);
                }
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
                            "unexpected token {:?} inside 'machine' block; expected 'param', 'state', 'effect', 'invariant', 'on', 'budget', or 'label'",
                            tok.kind
                        ),
                    });
                }
            }
        }

        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(MachineSpec {
            name,
            params,
            states,
            effects,
            invariants,
            handlers,
            budgets,
            labels,
            span: start.merge(end),
        })
    }

    fn parse_compose_spec(&mut self) -> Result<ComposeSpec, SpecError> {
        let start = self.expect(&TokenKind::KwCompose, "'compose'")?;
        let name = self.expect_ident("compose name")?;
        self.expect(&TokenKind::LBrace, "'{'")?;

        let mut uses = Vec::new();
        let mut routes = Vec::new();
        let mut exposed_handlers = Vec::new();
        let mut exposed_effects = Vec::new();
        let mut invariants = Vec::new();
        let mut max_hops = Vec::new();
        let mut budgets = Vec::new();
        let mut labels = Vec::new();

        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            match self.peek().kind {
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
                TokenKind::KwInvariant => {
                    self.bump();
                    invariants.push(self.parse_expr()?);
                }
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
                            "unexpected token {:?} inside 'compose' block; expected 'use', 'route', 'expose', 'invariant', 'max_hops', 'budget', or 'label'",
                            tok.kind
                        ),
                    });
                }
            }
        }

        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(ComposeSpec {
            name,
            uses,
            routes,
            exposed_handlers,
            exposed_effects,
            invariants,
            max_hops,
            budgets,
            labels,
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

    fn parse_deploy_block(&mut self) -> Result<DeployBlock, SpecError> {
        let start = self.expect(&TokenKind::KwDeploy, "'deploy'")?;
        let name = self.expect_ident("deploy target name")?;
        self.expect(&TokenKind::LBrace, "'{'")?;

        let mut budgets = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            match self.peek().kind {
                TokenKind::KwBudget => budgets.push(self.parse_budget_clause()?),
                _ => {
                    let tok = self.peek();
                    return Err(SpecError::Parse {
                        span: tok.span,
                        message: format!(
                            "unexpected token {:?} inside 'deploy' block; expected 'budget'",
                            tok.kind
                        ),
                    });
                }
            }
        }

        let end = self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(DeployBlock {
            name,
            budgets,
            span: start.merge(end),
        })
    }

    fn parse_ident_list(&mut self, context: &str) -> Result<Vec<Spanned<String>>, SpecError> {
        let mut idents = Vec::new();
        if !self.check(&TokenKind::RParen) {
            loop {
                idents.push(self.expect_ident(context)?);
                if self.eat(&TokenKind::Comma).is_none() {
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
                let p_ty = self.parse_type_expr()?;
                let p_span = p_name.span.merge(p_ty.span);
                params.push(VarDecl {
                    name: p_name,
                    ty: p_ty,
                    span: p_span,
                });
                if self.eat(&TokenKind::Comma).is_none() {
                    break;
                }
            }
        }
        Ok(params)
    }

    fn parse_var_decl(&mut self, kw: &TokenKind, kw_label: &str) -> Result<VarDecl, SpecError> {
        let start = self.expect(kw, kw_label)?;
        let name = self.expect_ident("variable")?;
        self.expect(&TokenKind::Colon, "':'")?;
        let ty = self.parse_type_expr()?;
        let span = start.merge(ty.span);
        Ok(VarDecl { name, ty, span })
    }

    fn parse_param_decl(&mut self) -> Result<ParamDecl, SpecError> {
        let start = self.expect(&TokenKind::KwParam, "'param'")?;
        let name = self.expect_ident("parameter")?;
        self.expect(&TokenKind::Colon, "':'")?;
        self.expect(&TokenKind::KwU64, "'U64'")?;
        self.expect(&TokenKind::Eq, "'='")?;
        let val = self.expect_int("parameter")?;
        let span = start.merge(val.span);
        Ok(ParamDecl {
            name,
            value: val.node,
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
        let ty = self.parse_type_expr()?;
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
        let ok_type = self.parse_type_expr()?;
        self.expect(&TokenKind::Comma, "','")?;
        self.expect(&TokenKind::KwRejectType, "'Reject'")?;
        self.expect(&TokenKind::Gt, "'>'")?;
        self.expect(&TokenKind::LBrace, "'{'")?;

        let mut body = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            body.push(self.parse_handler_stmt()?);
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

    fn parse_handler_stmt(&mut self) -> Result<HandlerStmt, SpecError> {
        match self.peek().kind {
            TokenKind::KwRequire => {
                self.bump();
                Ok(HandlerStmt::Require(self.parse_expr()?))
            }
            TokenKind::KwPick => {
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
            TokenKind::KwNext => {
                let start = self.bump().span;
                let ident = self.expect_ident("state target")?;
                let target = if self.eat(&TokenKind::LBracket).is_some() {
                    let index = self.parse_expr()?;
                    let rb = self.expect(&TokenKind::RBracket, "']'")?;
                    let span = ident.span.merge(rb);
                    LValue::Index {
                        array: ident,
                        index,
                        span,
                    }
                } else {
                    LValue::Var(ident)
                };
                self.expect(&TokenKind::Eq, "'='")?;
                let value = self.parse_expr()?;
                let span = start.merge(value.span);
                Ok(HandlerStmt::Next {
                    target,
                    value,
                    span,
                })
            }
            TokenKind::KwEmit => {
                let start = self.bump().span;
                let port = self.expect_ident("effect port")?;
                self.expect(&TokenKind::LParen, "'('")?;
                let mut args = Vec::new();
                if !self.check(&TokenKind::RParen) {
                    loop {
                        args.push(self.parse_expr()?);
                        if self.eat(&TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                }
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(HandlerStmt::Emit {
                    port,
                    args,
                    span: start.merge(end),
                })
            }
            TokenKind::KwReply => {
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
                            let val = self.parse_expr()?;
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
                        "unexpected token {:?} in handler body; expected 'require', 'pick', 'next', 'emit', 'reply', or 'label'",
                        tok.kind
                    ),
                })
            }
        }
    }

    fn parse_budget_clause(&mut self) -> Result<BudgetClause, SpecError> {
        let start = self.expect(&TokenKind::KwBudget, "'budget'")?;
        match self.peek().kind {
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
            _ => {
                let tok = self.peek();
                Err(SpecError::Parse {
                    span: tok.span,
                    message: format!(
                        "expected 'steps' or 'effects' after 'budget', found {:?}",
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
            self.expect(&TokenKind::KwLen, "'len'")?;
            self.expect(&TokenKind::LParen, "'('")?;
            let array1 = self.expect_ident("array")?;
            let rp1 = self.expect(&TokenKind::RParen, "')'")?;
            if self.eat(&TokenKind::Star).is_some() {
                self.expect(&TokenKind::KwLen, "'len'")?;
                self.expect(&TokenKind::LParen, "'('")?;
                let array2 = self.expect_ident("array")?;
                let rp2 = self.expect(&TokenKind::RParen, "')'")?;
                if num.node % den.node != 0 {
                    return Err(SpecError::InvalidDomain {
                        span: start.merge(rp2),
                        message: format!(
                            "quadratic budget coefficient {}/{} must be an integer",
                            num.node, den.node
                        ),
                    });
                }
                return Ok(Spanned::new(
                    BudgetTerm::Quadratic {
                        coeff: num.node / den.node,
                        array1,
                        array2,
                    },
                    start.merge(rp2),
                ));
            }
            return Ok(Spanned::new(
                BudgetTerm::Linear {
                    num: num.node,
                    den: den.node,
                    array: array1,
                },
                start.merge(rp1),
            ));
        }

        if self.eat(&TokenKind::Star).is_some() {
            if self.eat(&TokenKind::KwLog2).is_some() {
                self.expect(&TokenKind::LParen, "'('")?;
                self.expect(&TokenKind::KwLen, "'len'")?;
                self.expect(&TokenKind::LParen, "'('")?;
                let array = self.expect_ident("array")?;
                self.expect(&TokenKind::RParen, "')'")?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                return Ok(Spanned::new(
                    BudgetTerm::Log2 {
                        coeff: num.node,
                        array,
                    },
                    start.merge(end),
                ));
            }
            self.expect(&TokenKind::KwLen, "'len'")?;
            self.expect(&TokenKind::LParen, "'('")?;
            let array1 = self.expect_ident("array")?;
            let rp1 = self.expect(&TokenKind::RParen, "')'")?;
            if self.eat(&TokenKind::Star).is_some() {
                self.expect(&TokenKind::KwLen, "'len'")?;
                self.expect(&TokenKind::LParen, "'('")?;
                let array2 = self.expect_ident("array")?;
                let rp2 = self.expect(&TokenKind::RParen, "')'")?;
                return Ok(Spanned::new(
                    BudgetTerm::Quadratic {
                        coeff: num.node,
                        array1,
                        array2,
                    },
                    start.merge(rp2),
                ));
            }
            return Ok(Spanned::new(
                BudgetTerm::Linear {
                    num: num.node,
                    den: 1,
                    array: array1,
                },
                start.merge(rp1),
            ));
        }

        Ok(Spanned::new(BudgetTerm::Const(num.node), start))
    }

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

    fn parse_type_expr(&mut self) -> Result<Spanned<TypeExpr>, SpecError> {
        let tok = self.peek().clone();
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
            TokenKind::KwArray => {
                let start = self.bump().span;
                self.expect(&TokenKind::Lt, "'<'")?;
                self.expect(&TokenKind::KwU64, "'U64'")?;
                self.expect(&TokenKind::Gt, "'>'")?;
                self.expect(&TokenKind::LBracket, "'['")?;
                let min_len = self.parse_dim_expr("array minimum length")?;
                let max_len = if self.eat(&TokenKind::DotDot).is_some() {
                    self.parse_dim_expr("array maximum length")?
                } else {
                    min_len.clone()
                };
                let end = self.expect(&TokenKind::RBracket, "']'")?;
                Ok(Spanned::new(
                    TypeExpr::ArrayU64 { min_len, max_len },
                    start.merge(end),
                ))
            }
            TokenKind::KwBitset => {
                let start = self.bump().span;
                self.expect(&TokenKind::Lt, "'<'")?;
                let width = self.parse_dim_expr("bitset width")?;
                let end = self.expect(&TokenKind::Gt, "'>'")?;
                Ok(Spanned::new(TypeExpr::Bitset { width }, start.merge(end)))
            }
            _ => Err(SpecError::Parse {
                span: tok.span,
                message: format!(
                    "expected type ('U64', 'Bool', 'Unit', 'Array<U64>[...]', or 'Bitset<...>'), found {:?}",
                    tok.kind
                ),
            }),
        }
    }

    fn parse_expr(&mut self) -> Result<Spanned<Expr>, SpecError> {
        let span = self.peek().span;
        self.enter_depth(span)?;
        let res = self.parse_bool_binop(1);
        self.exit_depth();
        res
    }

    fn parse_bool_binop(&mut self, min_prec: u8) -> Result<Spanned<Expr>, SpecError> {
        let mut lhs = self.parse_cmp()?;
        while let Some((op, prec, right_assoc)) = bool_binop_info(&self.peek().kind) {
            if prec < min_prec {
                break;
            }
            let op_span = self.bump().span;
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
        while let Some((op, prec)) = arith_binop_info(&self.peek().kind) {
            if prec < min_prec {
                break;
            }
            let op_span = self.bump().span;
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
            TokenKind::KwForall | TokenKind::KwExists => self.parse_quantifier(),
            TokenKind::KwIf => self.parse_ite(),
            TokenKind::KwLet => self.parse_let(),
            _ => self.parse_primary(),
        }
    }

    #[inline(never)]
    fn parse_quantifier(&mut self) -> Result<Spanned<Expr>, SpecError> {
        let is_forall = self.peek().kind == TokenKind::KwForall;
        let start = self.bump().span;
        let var = self.expect_ident("quantifier variable")?;
        self.expect(&TokenKind::KwIn, "'in'")?;
        let lo = self.parse_expr()?;
        self.expect(&TokenKind::DotDot, "'..'")?;
        let hi = self.parse_expr()?;
        self.expect(&TokenKind::Colon, "':'")?;
        let body = self.parse_expr()?;
        let span = start.merge(body.span);
        let node = if is_forall {
            Expr::Forall {
                var,
                lo: Box::new(lo),
                hi: Box::new(hi),
                body: Box::new(body),
            }
        } else {
            Expr::Exists {
                var,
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

    fn parse_primary(&mut self) -> Result<Spanned<Expr>, SpecError> {
        let tok = self.peek().clone();
        let next_is_lparen = self.peek_at(1).kind == TokenKind::LParen;

        match tok.kind {
            TokenKind::Int(v) => {
                self.bump();
                Ok(Spanned::new(Expr::Int(v), tok.span))
            }
            TokenKind::KwTrue => {
                self.bump();
                Ok(Spanned::new(Expr::Bool(true), tok.span))
            }
            TokenKind::KwFalse => {
                self.bump();
                Ok(Spanned::new(Expr::Bool(false), tok.span))
            }
            TokenKind::LParen => {
                let start = self.bump().span;
                if let Some(end) = self.eat(&TokenKind::RParen) {
                    return Ok(Spanned::new(Expr::Unit, start.merge(end)));
                }
                let inner = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(inner.node, start.merge(end)))
            }
            _ if next_is_lparen
                && matches!(
                    tok.kind,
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
                ) =>
            {
                self.parse_builtin_call()
            }
            _ if tok.kind.as_contextual_ident().is_some() => {
                self.parse_ident_or_field_primary()
            }
            _ => Err(SpecError::Parse {
                span: tok.span,
                message: format!("expected expression, found {:?}", tok.kind),
            }),
        }
    }

    #[inline(never)]
    fn parse_ident_or_field_primary(&mut self) -> Result<Spanned<Expr>, SpecError> {
        let tok = self.peek().clone();
        let name = tok.kind.as_contextual_ident().unwrap().to_string();
        let ident = Spanned::new(name, tok.span);
        self.bump();
        if self.eat(&TokenKind::Dot).is_some() {
            let field = self.expect_ident("child field")?;
            if self.eat(&TokenKind::LBracket).is_some() {
                let index = self.parse_expr()?;
                let end = self.expect(&TokenKind::RBracket, "']'")?;
                let span = ident.span.merge(end);
                Ok(Spanned::new(
                    Expr::FieldIndex {
                        alias: ident,
                        field,
                        index: Box::new(index),
                    },
                    span,
                ))
            } else {
                let span = ident.span.merge(field.span);
                Ok(Spanned::new(
                    Expr::FieldAccess {
                        alias: ident,
                        field,
                    },
                    span,
                ))
            }
        } else if self.eat(&TokenKind::LBracket).is_some() {
            let index = self.parse_expr()?;
            let end = self.expect(&TokenKind::RBracket, "']'")?;
            let span = ident.span.merge(end);
            Ok(Spanned::new(
                Expr::Index {
                    array: ident,
                    index: Box::new(index),
                },
                span,
            ))
        } else {
            Ok(Spanned::new(Expr::Var(ident.node), ident.span))
        }
    }

    #[inline(never)]
    fn parse_builtin_call(&mut self) -> Result<Spanned<Expr>, SpecError> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::KwLen => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let ident = self.expect_ident("array")?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(Expr::Len(ident), start.merge(end)))
            }
            TokenKind::KwOld => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let first = self.expect_ident("state variable")?;
                let node = if self.eat(&TokenKind::Dot).is_some() {
                    let field = self.expect_ident("child state field")?;
                    if self.eat(&TokenKind::LBracket).is_some() {
                        let index = self.parse_expr()?;
                        self.expect(&TokenKind::RBracket, "']'")?;
                        Expr::OldFieldIndex {
                            alias: first,
                            field,
                            index: Box::new(index),
                        }
                    } else {
                        Expr::OldField {
                            alias: first,
                            field,
                        }
                    }
                } else if self.eat(&TokenKind::LBracket).is_some() {
                    let index = self.parse_expr()?;
                    self.expect(&TokenKind::RBracket, "']'")?;
                    Expr::OldIndex {
                        array: first,
                        index: Box::new(index),
                    }
                } else {
                    Expr::OldVar(first)
                };
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(node, start.merge(end)))
            }
            TokenKind::KwSum => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let first = self.expect_ident("sum variable or array")?;
                if self.eat(&TokenKind::KwIn).is_some() {
                    let lo = self.parse_expr()?;
                    self.expect(&TokenKind::DotDot, "'..'")?;
                    let hi = self.parse_expr()?;
                    self.expect(&TokenKind::Colon, "':'")?;
                    let body = self.parse_expr()?;
                    let end = self.expect(&TokenKind::RParen, "')'")?;
                    Ok(Spanned::new(
                        Expr::SumRange {
                            var: first,
                            lo: Box::new(lo),
                            hi: Box::new(hi),
                            body: Box::new(body),
                        },
                        start.merge(end),
                    ))
                } else if self.eat(&TokenKind::Dot).is_some() {
                    let field = self.expect_ident("child array field")?;
                    let end = self.expect(&TokenKind::RParen, "')'")?;
                    Ok(Spanned::new(
                        Expr::SumField {
                            alias: first,
                            field,
                        },
                        start.merge(end),
                    ))
                } else {
                    let end = self.expect(&TokenKind::RParen, "')'")?;
                    Ok(Spanned::new(Expr::Sum(first), start.merge(end)))
                }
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
