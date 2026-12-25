use crate::ast::{
    BinOp, BudgetClause, DeployBlock, DimExpr, Durability, Expr, HandlerStmt, LValue, LinearExpr,
    MachineSpec, OnHandler, ParamDecl, PickTiePolicy, PureSpec, PureTiePolicy, ReplyKind,
    SpecError, SpecFile, Spanned, StateDecl, TopItem, TypeExpr, VarDecl,
};
use crate::token::{Span, Token, TokenKind, tokenize, tokenize_bytes};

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
}

impl<'a> Parser<'a> {
    fn new(tokens: &'a [Token]) -> Self {
        Self { tokens, pos: 0 }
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
                TokenKind::KwDeploy => items.push(TopItem::Deploy(self.parse_deploy_block()?)),
                _ => {
                    let tok = self.peek();
                    return Err(SpecError::Parse {
                        span: tok.span,
                        message: format!(
                            "expected top-level 'spec', 'machine', or 'deploy', found {:?}",
                            tok.kind
                        ),
                    });
                }
            }
        }
        if items.is_empty() {
            return Err(SpecError::Parse {
                span: self.peek().span,
                message: "empty specification file; expected 'spec' or 'machine'".to_string(),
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
        let mut ensures = Vec::new();
        let mut ties = Vec::new();
        let mut budgets = Vec::new();
        let mut labels = Vec::new();

        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            match self.peek().kind {
                TokenKind::KwInput => inputs.push(self.parse_var_decl(&TokenKind::KwInput, "'input'")?),
                TokenKind::KwOutput => outputs.push(self.parse_var_decl(&TokenKind::KwOutput, "'output'")?),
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
                            "unexpected token {:?} inside 'spec' block; expected 'input', 'output', 'ensure', 'tie', 'budget', or 'label'",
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
        let mut invariants = Vec::new();
        let mut handlers = Vec::new();
        let mut budgets = Vec::new();
        let mut labels = Vec::new();

        while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
            match self.peek().kind {
                TokenKind::KwParam => params.push(self.parse_param_decl()?),
                TokenKind::KwState => states.push(self.parse_state_decl()?),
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
                            "unexpected token {:?} inside 'machine' block; expected 'param', 'state', 'invariant', 'on', 'budget', or 'label'",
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
            invariants,
            handlers,
            budgets,
            labels,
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

    fn parse_on_handler(&mut self) -> Result<OnHandler, SpecError> {
        let start = self.expect(&TokenKind::KwOn, "'on'")?;
        let name = self.expect_ident("handler")?;
        self.expect(&TokenKind::LParen, "'('")?;
        let mut params = Vec::new();
        if !self.check(&TokenKind::RParen) {
            loop {
                let p_name = self.expect_ident("handler parameter")?;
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
            TokenKind::KwReply => {
                let start = self.bump().span;
                match self.peek().kind {
                    TokenKind::KwOk => {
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
                        "unexpected token {:?} in handler body; expected 'require', 'pick', 'next', 'reply', or 'label'",
                        tok.kind
                    ),
                })
            }
        }
    }

    fn parse_budget_clause(&mut self) -> Result<BudgetClause, SpecError> {
        let start = self.expect(&TokenKind::KwBudget, "'budget'")?;
        self.expect(&TokenKind::KwSteps, "'steps'")?;
        self.expect(&TokenKind::Le, "'<='")?;
        let expr = self.parse_linear_expr()?;
        let span = start.merge(expr.span);
        Ok(BudgetClause { expr, span })
    }

    fn parse_linear_expr(&mut self) -> Result<LinearExpr, SpecError> {
        let coeff = self.expect_int("budget")?;
        if self.eat(&TokenKind::Star).is_some() {
            self.expect(&TokenKind::KwLen, "'len'")?;
            self.expect(&TokenKind::LParen, "'('")?;
            let array_ident = self.expect_ident("array")?;
            let rp = self.expect(&TokenKind::RParen, "')'")?;
            let (constant, end) = if self.eat(&TokenKind::Plus).is_some() {
                let c = self.expect_int("budget constant")?;
                (c.node, c.span)
            } else {
                (0, rp)
            };
            Ok(LinearExpr {
                per_n: coeff.node,
                array_ident: Some(array_ident),
                constant,
                span: coeff.span.merge(end),
            })
        } else {
            Ok(LinearExpr {
                per_n: 0,
                array_ident: None,
                constant: coeff.node,
                span: coeff.span,
            })
        }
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
        self.parse_iff()
    }

    fn parse_iff(&mut self) -> Result<Spanned<Expr>, SpecError> {
        let mut lhs = self.parse_implies()?;
        while self.eat(&TokenKind::Iff).is_some() {
            let rhs = self.parse_implies()?;
            let span = lhs.span.merge(rhs.span);
            lhs = Spanned::new(
                Expr::Binary {
                    op: BinOp::Iff,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            );
        }
        Ok(lhs)
    }

    fn parse_implies(&mut self) -> Result<Spanned<Expr>, SpecError> {
        let lhs = self.parse_or()?;
        if self.eat(&TokenKind::Arrow).is_some() {
            let rhs = self.parse_implies()?;
            let span = lhs.span.merge(rhs.span);
            Ok(Spanned::new(
                Expr::Binary {
                    op: BinOp::Implies,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            ))
        } else {
            Ok(lhs)
        }
    }

    fn parse_or(&mut self) -> Result<Spanned<Expr>, SpecError> {
        let mut lhs = self.parse_and()?;
        while self.eat(&TokenKind::OrOr).is_some() {
            let rhs = self.parse_and()?;
            let span = lhs.span.merge(rhs.span);
            lhs = Spanned::new(
                Expr::Binary {
                    op: BinOp::Or,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            );
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<Spanned<Expr>, SpecError> {
        let mut lhs = self.parse_cmp()?;
        while self.eat(&TokenKind::AndAnd).is_some() {
            let rhs = self.parse_cmp()?;
            let span = lhs.span.merge(rhs.span);
            lhs = Spanned::new(
                Expr::Binary {
                    op: BinOp::And,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            );
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<Spanned<Expr>, SpecError> {
        let lhs = self.parse_add()?;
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
            let rhs = self.parse_add()?;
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

    fn parse_add(&mut self) -> Result<Spanned<Expr>, SpecError> {
        let mut lhs = self.parse_mul()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Plus => BinOp::Add,
                TokenKind::Minus => BinOp::Sub,
                _ => break,
            };
            self.bump();
            let rhs = self.parse_mul()?;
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

    fn parse_mul(&mut self) -> Result<Spanned<Expr>, SpecError> {
        let mut lhs = self.parse_unary()?;
        while self.eat(&TokenKind::Star).is_some() {
            let rhs = self.parse_unary()?;
            let span = lhs.span.merge(rhs.span);
            lhs = Spanned::new(
                Expr::Binary {
                    op: BinOp::Mul,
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
                let inner = self.parse_unary()?;
                let span = start.merge(inner.span);
                Ok(Spanned::new(Expr::Not(Box::new(inner)), span))
            }
            TokenKind::KwForall => {
                let start = self.bump().span;
                let var = self.expect_ident("quantifier variable")?;
                self.expect(&TokenKind::KwIn, "'in'")?;
                let lo = self.parse_expr()?;
                self.expect(&TokenKind::DotDot, "'..'")?;
                let hi = self.parse_expr()?;
                self.expect(&TokenKind::Colon, "':'")?;
                let body = self.parse_expr()?;
                let span = start.merge(body.span);
                Ok(Spanned::new(
                    Expr::Forall {
                        var,
                        lo: Box::new(lo),
                        hi: Box::new(hi),
                        body: Box::new(body),
                    },
                    span,
                ))
            }
            TokenKind::KwExists => {
                let start = self.bump().span;
                let var = self.expect_ident("quantifier variable")?;
                self.expect(&TokenKind::KwIn, "'in'")?;
                let lo = self.parse_expr()?;
                self.expect(&TokenKind::DotDot, "'..'")?;
                let hi = self.parse_expr()?;
                self.expect(&TokenKind::Colon, "':'")?;
                let body = self.parse_expr()?;
                let span = start.merge(body.span);
                Ok(Spanned::new(
                    Expr::Exists {
                        var,
                        lo: Box::new(lo),
                        hi: Box::new(hi),
                        body: Box::new(body),
                    },
                    span,
                ))
            }
            _ => self.parse_primary(),
        }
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
            TokenKind::KwLen if next_is_lparen => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let ident = self.expect_ident("array")?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(Expr::Len(ident), start.merge(end)))
            }
            TokenKind::KwSum if next_is_lparen => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let ident = self.expect_ident("array")?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(Expr::Sum(ident), start.merge(end)))
            }
            TokenKind::KwBit if next_is_lparen => {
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
            TokenKind::KwSetBit if next_is_lparen => {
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
            TokenKind::KwClearBit if next_is_lparen => {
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
            TokenKind::KwPopcount if next_is_lparen => {
                let start = self.bump().span;
                self.expect(&TokenKind::LParen, "'('")?;
                let target = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(
                    Expr::Popcount(Box::new(target)),
                    start.merge(end),
                ))
            }
            TokenKind::KwCount if next_is_lparen => {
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
            TokenKind::LParen => {
                let start = self.bump().span;
                if let Some(end) = self.eat(&TokenKind::RParen) {
                    return Ok(Spanned::new(Expr::Unit, start.merge(end)));
                }
                let inner = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?;
                Ok(Spanned::new(inner.node, start.merge(end)))
            }
            _ if tok.kind.as_contextual_ident().is_some() => {
                let name = tok.kind.as_contextual_ident().unwrap().to_string();
                let ident = Spanned::new(name, tok.span);
                self.bump();
                if self.eat(&TokenKind::LBracket).is_some() {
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
            _ => Err(SpecError::Parse {
                span: tok.span,
                message: format!("expected expression, found {:?}", tok.kind),
            }),
        }
    }
}
