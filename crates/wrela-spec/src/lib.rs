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

#[cfg(test)]
mod tests {
    use super::*;

    const DEFAULTS: &[u8] = include_bytes!("../../../wrela/defaults.wrela");

    // -----------------------------------------------------------------------
    // SHA-256 NIST FIPS 180-4 vectors & domain separation
    // -----------------------------------------------------------------------

    #[test]
    fn sha256_nist_vectors_and_domain_separation() {
        assert_eq!(
            sha256(b"").to_hex(),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256(b"abc").to_hex(),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        let d = sha256(b"wrela-v2");
        assert_eq!(Digest::from_hex(&d.to_hex()).unwrap(), d);

        let mut h1 = Hasher::new();
        h1.update_domain("tag");
        h1.update_len_prefixed(b"ab");
        h1.update_len_prefixed(b"c");

        let mut h2 = Hasher::new();
        h2.update_domain("tag");
        h2.update_len_prefixed(b"a");
        h2.update_len_prefixed(b"bc");
        assert_ne!(h1.finalize(), h2.finalize());
    }

    // -----------------------------------------------------------------------
    // All 5 existing specs/*.wrela files parse, check, lower, and emit Lean
    // -----------------------------------------------------------------------

    #[test]
    fn all_five_existing_repo_specs_check_and_emit() {
        let specs = [
            ("array_contains", include_str!("../../../specs/array_contains.wrela")),
            ("search_argmin", include_str!("../../../specs/search_argmin.wrela")),
            ("search_argmax", include_str!("../../../specs/search_argmax.wrela")),
            ("seats", include_str!("../../../specs/seats.wrela")),
            ("ledger", include_str!("../../../specs/ledger.wrela")),
        ];

        for (expected_name, src) in specs {
            let checked = check_source(src, DEFAULTS)
                .unwrap_or_else(|e| panic!("existing spec '{expected_name}' failed: {e}"));
            assert_eq!(checked.name(), expected_name);
            let lean_spec = checked.emit_wrela_spec_lean();
            assert!(!lean_spec.is_empty());

            let cost = CostBound::from_linear(4, 8, 2, 4, 1, 2, 0, 0);
            let chal = checked
                .emit_challenge_lean(&[0x0000_8067], &cost)
                .expect("Challenge.lean emission should succeed");
            assert!(chal.contains("def candidateCostBound : Wrela.Constitution.CostBound := sorry"));
            assert!(chal.contains("Wrela.Constitution.TotalCorrect"));
            assert!(chal.contains("Wrela.Constitution.WithinBudget"));
            assert!(chal.contains("Wrela.Constitution.NonVacuous"));
        }

        // Verify metadata details on seats & ledger.
        let seats = check_source(include_str!("../../../specs/seats.wrela"), DEFAULTS).unwrap();
        assert_eq!(seats.representative_n(), 1);
        assert_eq!(seats.size_range(), (1, 1));
        assert_eq!(seats.max_effects(), 0);
        assert_eq!(seats.state_fields().len(), 1);
        assert_eq!(seats.state_fields()[0].durability, Durability::Durable);
        assert_eq!(seats.state_fields()[0].init_words, vec![0]);
        assert_eq!(seats.handlers().len(), 2);
        assert_eq!(seats.handlers()[0].name, "reserve");
        assert_eq!(seats.handlers()[0].cmd_id, 0);
        assert_eq!(seats.handlers()[1].name, "release");
        assert_eq!(seats.handlers()[1].cmd_id, 1);

        let ledger = check_source(include_str!("../../../specs/ledger.wrela"), DEFAULTS).unwrap();
        assert_eq!(ledger.representative_n(), 4);
        assert_eq!(ledger.size_range(), (4, 4));
        assert_eq!(ledger.state_fields()[0].word_count, 4);
        assert_eq!(ledger.handlers().len(), 1);
        assert_eq!(ledger.handlers()[0].arg_count, 3);
        assert_eq!(ledger.handlers()[0].arg_names, vec!["src", "dst", "amt"]);
    }

    // -----------------------------------------------------------------------
    // Contextual `ok` identifier & lexer rules
    // -----------------------------------------------------------------------

    #[test]
    fn contextual_ok_usable_as_identifier_and_in_reply() {
        let src = r#"
            spec is_sorted {
              input xs : Array<U64>[1..1024]
              output ok : Bool
              ensure ok <-> (forall j in 0..len(xs) - 1: xs[j] <= xs[j + 1])
              budget steps <= 8 * len(xs) + 12
            }
        "#;
        let tokens = tokenize(src).unwrap();
        assert!(tokens.iter().any(|t| t.kind == TokenKind::Ident("ok".to_string())));

        let checked = check_source(src, DEFAULTS).expect("is_sorted with output named `ok` should check");
        let LoweredSpec::Pure(ref p) = checked.lowered else {
            panic!("expected Pure");
        };
        assert_eq!(p.output_name, "ok");
        assert_eq!(p.output_type, Type::Bool);
        assert_eq!(p.out_words, 1);
        assert!(!p.out_is_array);
        // Implicit `outWord 0 <= 1` + user ensure
        assert_eq!(p.ensures.len(), 2);
        assert_eq!(
            p.ensures[0],
            WPred::Cmp {
                op: CmpOp::Le,
                lhs: Box::new(WExpr::OutWord(0)),
                rhs: Box::new(WExpr::Lit(1)),
            }
        );

        // Also test `ok` as a machine parameter/handler name alongside `reply ok(...)`!
        let m_src = r#"
            machine ok_holder {
              state durable ok : U64 = 0
              on ok(val : U64) -> Result<U64, Reject> {
                require val > 0
                next ok = val
                reply ok(ok)
              }
              budget steps <= 64
            }
        "#;
        let m_checked = check_source(m_src, DEFAULTS).expect("machine using `ok` as state/handler should check");
        assert_eq!(m_checked.handlers()[0].name, "ok");
        assert_eq!(m_checked.state_fields()[0].name, "ok");
    }

    #[test]
    fn lexer_handles_utf8_comments_rejects_non_ascii_code_and_escapes() {
        let src = "// UTF-8 comment: ∀ x ∈ ℝ → π ≈ 3.14\n# Hash comment: 日本語 ✓\nspec c {\n  label \"line1\\n\\t\\\"ok\\\"\\\\\"\n  input xs : Array<U64>[1..0x10]\n  output out : U64\n  ensure out == xs[0]\n  budget steps <= 10\n}\n";
        let checked = check_source(src, DEFAULTS).expect("UTF-8 comments and escapes should succeed");
        assert_eq!(checked.representative_n(), 16);

        let bad_ident = "spec café { input x : U64 output y : U64 ensure y == x }";
        assert!(matches!(
            check_source(bad_ident, DEFAULTS),
            Err(SpecError::Lex { kind: LexErrorKind::NonAsciiByte, .. })
        ));

        let bad_str = "spec a { label \"π\" input x : U64 output y : U64 ensure y == x }";
        assert!(matches!(
            check_source(bad_str, DEFAULTS),
            Err(SpecError::Lex { kind: LexErrorKind::NonAsciiByte, .. })
        ));

        let overflow = "spec a { input x : U64 output y : U64 ensure y == 18446744073709551616 }";
        assert!(matches!(
            check_source(overflow, DEFAULTS),
            Err(SpecError::Lex { kind: LexErrorKind::IntOverflow, .. })
        ));
    }

    // -----------------------------------------------------------------------
    // New v2 surface specs: binary_search, dot_product, array output, rate_limiter, echo_ledger
    // -----------------------------------------------------------------------

    #[test]
    fn v2_binary_search_with_require_and_log2_budget() {
        let src = r#"
            spec binary_search {
              label "Binary search on a non-decreasing array"
              input xs : Array<U64>[1..1024]
              input target : U64
              output idx : U64
              require forall i in 0..len(xs) - 1: xs[i] <= xs[i + 1]
              ensure idx <= len(xs)
              ensure (idx < len(xs) && xs[idx] == target)
                  || (idx == len(xs) && forall j in 0..len(xs): xs[j] != target)
              budget steps <= 12 * log2(len(xs)) + 16
            }
        "#;
        let checked = check_source(src, DEFAULTS).expect("binary_search should check");
        let LoweredSpec::Pure(ref p) = checked.lowered else {
            panic!("expected Pure");
        };
        assert_eq!(p.array_bounds, vec![(1, 1024)]);
        assert_eq!(p.scalar_count, 1);
        assert_eq!(p.requires.len(), 1);
        assert_eq!(p.ensures.len(), 2);
        assert_eq!(
            p.budget,
            BudgetExpr {
                lin_num: 0,
                lin_den: 1,
                log_mul: 12,
                quad_mul: 0,
                const_val: 16,
            }
        );
        assert_eq!(p.budget.eval(1024), 136);
        let lean = checked.emit_wrela_spec_lean();
        assert!(lean.starts_with("(Wrela.Semantics.WrelaSpec.pure "));
        assert!(lean.contains("logMul := 12"));
        assert!(checked.english_audit.contains("Precondition:"));
    }

    #[test]
    fn v2_dot_product_multi_array_and_sum_range() {
        let src = r#"
            spec dot_product {
              input xs : Array<U64>[1..512]
              input ys : Array<U64>[1..512]
              output total : U64
              require len(xs) == len(ys)
              ensure total == sum(j in 0..len(xs): xs[j] * ys[j])
              budget steps <= 3/2 * len(xs) + 1/2 * len(ys) + 8
            }
        "#;
        let checked = check_source(src, DEFAULTS).expect("dot_product should check");
        let LoweredSpec::Pure(ref p) = checked.lowered else {
            panic!("expected Pure");
        };
        assert_eq!(p.array_bounds, vec![(1, 512), (1, 512)]);
        assert_eq!(p.scalar_count, 0);
        // 3/2 + 1/2 = 2/1
        assert_eq!(p.budget.lin_num, 2);
        assert_eq!(p.budget.lin_den, 1);
        assert_eq!(p.budget.const_val, 8);
        assert_eq!(
            p.ensures[0],
            WPred::Cmp {
                op: CmpOp::Eq,
                lhs: Box::new(WExpr::OutWord(0)),
                rhs: Box::new(WExpr::SumRange {
                    lo: Box::new(WExpr::Lit(0)),
                    hi: Box::new(WExpr::ArrLen(0)),
                    body: Box::new(WExpr::BinOp {
                        op: ArithOp::Mul,
                        lhs: Box::new(WExpr::ArrElem {
                            arr_idx: 0,
                            idx: Box::new(WExpr::BVar(0)),
                        }),
                        rhs: Box::new(WExpr::ArrElem {
                            arr_idx: 1,
                            idx: Box::new(WExpr::BVar(0)),
                        }),
                    }),
                }),
            }
        );
    }

    #[test]
    fn v2_array_output_dynamic_and_constant_indexing() {
        let src = r#"
            spec prefix_copy {
              input xs : Array<U64>[4..4]
              output ys : Array<U64>[4]
              ensure ys[0] == xs[0]
              ensure forall j in 0..4: ys[j] == (xs[j] ^ 0xff) >> 1
              budget steps <= 2 * len(xs) * len(xs) + 16
            }
        "#;
        let checked = check_source(src, DEFAULTS).expect("array output spec should check");
        let LoweredSpec::Pure(ref p) = checked.lowered else {
            panic!("expected Pure");
        };
        assert!(p.out_is_array);
        assert_eq!(p.out_words, 4);
        assert_eq!(p.budget.quad_mul, 2);
        // Constant index ys[0] lowers directly to OutWord(0)
        assert_eq!(
            p.ensures[0],
            WPred::Cmp {
                op: CmpOp::Eq,
                lhs: Box::new(WExpr::OutWord(0)),
                rhs: Box::new(WExpr::ArrElem {
                    arr_idx: 0,
                    idx: Box::new(WExpr::Lit(0)),
                }),
            }
        );
        let lean = checked.emit_wrela_spec_lean();
        assert!(lean.contains("outIsArray := true"));
        assert!(lean.contains("Wrela.Semantics.ArithOp.bitXor"));
        assert!(lean.contains("Wrela.Semantics.ArithOp.shr"));
    }

    #[test]
    fn v2_rate_limiter_ephemeral_min_ite_let_old() {
        let src = r#"
            machine rate_limiter {
              param cap : U64 = 10
              state durable tokens : U64 = 10
              state ephemeral last_tick : U64 = 0

              invariant tokens <= cap

              on allow(now : U64, cost : U64) -> Result<U64, Reject> {
                require now >= last_tick
                require let refilled = min(cap, tokens + (now - last_tick)) in cost <= refilled
                next last_tick = now
                next tokens = let refilled = min(cap, old(tokens) + (now - old(last_tick))) in
                  if cost <= refilled then refilled - cost else old(tokens)
                reply ok(tokens)
              }

              budget steps <= 128
            }
        "#;
        let checked = check_source(src, DEFAULTS).expect("rate_limiter should check");
        assert_eq!(checked.state_fields().len(), 2);
        assert_eq!(checked.state_fields()[0].durability, Durability::Durable);
        assert_eq!(checked.state_fields()[1].durability, Durability::Ephemeral);
        assert_eq!(checked.state_fields()[0].init_words, vec![10]);
        assert_eq!(checked.state_fields()[1].init_words, vec![0]);

        let lean = checked.emit_wrela_spec_lean();
        assert!(lean.contains("Wrela.Semantics.WExpr.oldState 0"));
        assert!(lean.contains("Wrela.Semantics.WExpr.oldState 1"));
        assert!(lean.contains("Wrela.Semantics.WExpr.letIn"));
        assert!(lean.contains("Wrela.Semantics.WExpr.ite"));
        assert!(lean.contains("Wrela.Semantics.ArithOp.min"));
        assert!(lean.contains("durable := false"));
    }

    #[test]
    fn v2_echo_ledger_with_effect_emit_and_budget_effects() {
        let src = r#"
            machine echo_ledger {
              param accounts : U64 = 4
              state durable bal : Array<U64>[4]
              effect audit(src : U64, dst : U64, amt : U64)
              invariant sum(bal) == sum(bal)

              on transfer(src : U64, dst : U64, amt : U64) -> Result<Unit, Reject> {
                require src < accounts
                require dst < accounts
                require src != dst
                require amt <= bal[src]
                require bal[dst] + amt >= bal[dst]
                next bal[src] = bal[src] - amt
                next bal[dst] = bal[dst] + amt
                emit audit(src, dst, amt)
                reply ok(())
              }

              budget steps <= 256
              budget effects <= 4
            }
        "#;
        let checked = check_source(src, DEFAULTS).expect("echo_ledger should check");
        assert_eq!(checked.max_effects(), 4);
        assert_eq!(checked.effect_decls().len(), 1);
        assert_eq!(checked.effect_decls()[0].name, "audit");
        assert_eq!(checked.effect_decls()[0].arity, 3);
        let lean = checked.emit_wrela_spec_lean();
        assert!(lean.contains("effects := [{ tag := 0, arity := 3 }]"));
        assert!(lean.contains("maxEffects := 4"));
        assert!(checked.english_audit.contains("Effect port \"audit\""));
        assert!(checked.english_audit.contains("Emits audit(src, dst, amt)"));
    }

    // -----------------------------------------------------------------------
    // Compose spec: payment_gateway, Bitset<W<64> implicit invariant, BehaviorId sensitivity
    // -----------------------------------------------------------------------

    #[test]
    fn v2_payment_gateway_compose_lowering_and_behavior_id_sensitivity() {
        let base_src = r#"
            machine gw_seats {
              label "Seat allocator child"
              param cap : U64 = 8
              state durable taken : Bitset<8> = 0
              effect booked(seat : U64, acct : U64, price : U64)
              invariant popcount(taken) <= cap

              on reserve(acct : U64, price : U64) -> Result<U64, Reject> {
                pick s in 0..cap where !bit(taken, s) tie smallest
                next taken = set_bit(taken, s)
                emit booked(s, acct, price)
                reply ok(s)
              }
              budget steps <= 128
            }

            machine gw_ledger {
              param accounts : U64 = 4
              state durable bal : Array<U64>[4]
              effect settled(acct : U64, amt : U64)
              invariant sum(bal) == sum(bal)

              on charge(acct : U64, amt : U64) -> Result<Unit, Reject> {
                require acct < accounts
                require acct != 0
                require amt <= bal[acct]
                require bal[0] + amt >= bal[0]
                next bal[acct] = bal[acct] - amt
                next bal[0] = bal[0] + amt
                emit settled(acct, amt)
                reply ok(())
              }
            }

            compose payment_gateway {
              label "Atomic seat booking + settlement gateway"
              use seats : gw_seats
              use ledger : gw_ledger
              route seats.booked(s, acct, price) -> ledger.charge(acct, price)
              expose on book(acct : U64, price : U64) -> seats.reserve(acct, price)
              expose effect ledger.settled as payment_settled
              invariant popcount(seats.taken) <= seats.cap
              invariant sum(ledger.bal) == sum(ledger.bal)
              max_hops 4
              budget steps <= 512
              budget effects <= 4
            }
        "#;

        let checked = check_source(base_src, DEFAULTS).expect("payment_gateway should check");
        assert_eq!(checked.name(), "payment_gateway");
        assert_eq!(checked.representative_n(), 5);
        assert_eq!(checked.size_range(), (5, 5));
        assert_eq!(checked.max_effects(), 4);
        assert_eq!(checked.state_fields().len(), 2);
        assert_eq!(checked.state_fields()[0].name, "seats.taken");
        assert_eq!(checked.state_fields()[0].offset, 0);
        assert_eq!(checked.state_fields()[1].name, "ledger.bal");
        assert_eq!(checked.state_fields()[1].offset, 1);
        assert_eq!(checked.effect_decls().len(), 1);
        assert_eq!(checked.effect_decls()[0].name, "payment_settled");
        assert_eq!(checked.handlers().len(), 1);
        assert_eq!(checked.handlers()[0].name, "book");

        let LoweredSpec::Compose(ref comp) = checked.lowered else {
            panic!("expected Compose");
        };
        assert_eq!(comp.child_behavior_ids.len(), 2);
        assert_eq!(comp.routes.len(), 1);
        assert_eq!(comp.routes[0].arg_map, vec![1, 2]);
        assert_eq!(comp.exposed_handlers[0].arg_map, vec![0, 1]);
        assert_eq!(comp.max_hops, 4);

        // Bitset<8> child must automatically include implicit upper-bit invariant `forall b in 8..64: bit(taken, b) == 0`
        assert_eq!(comp.children[0].invariants.len(), 2);
        assert_eq!(
            comp.children[0].invariants[0],
            WPred::ForallR {
                lo: Box::new(WExpr::Lit(8)),
                hi: Box::new(WExpr::Lit(64)),
                body: Box::new(WPred::Cmp {
                    op: CmpOp::Eq,
                    lhs: Box::new(WExpr::Bit {
                        word: Box::new(WExpr::State {
                            field_idx: 0,
                            idx: Box::new(WExpr::Lit(0)),
                        }),
                        bit_idx: Box::new(WExpr::BVar(0)),
                    }),
                    rhs: Box::new(WExpr::Lit(0)),
                }),
            }
        );

        let lean = checked.emit_wrela_spec_lean();
        assert!(lean.starts_with("(Wrela.Semantics.WrelaSpec.compose "));
        assert!(lean.contains("argMap := [1, 2]"));
        assert!(lean.contains("maxHops := 4"));

        // Changing labels, comments, and budgets on BOTH child and compose must NOT alter BehaviorId!
        let tweaked_prose_budget = base_src
            .replace("Seat allocator child", "Completely different prose")
            .replace("Atomic seat booking + settlement gateway", "Other prose")
            .replace("budget steps <= 128", "budget steps <= 256")
            .replace("budget steps <= 512", "budget steps <= 1024");
        let checked_tweaked = check_source(&tweaked_prose_budget, DEFAULTS).unwrap();
        assert_eq!(checked.behavior_id, checked_tweaked.behavior_id);
        assert_ne!(checked.deploy_id, checked_tweaked.deploy_id);

        // Changing a child's semantics MUST alter child BehaviorId and composite BehaviorId!
        let mutated_child = base_src.replace("param cap : U64 = 8", "param cap : U64 = 16")
            .replace("Bitset<8>", "Bitset<16>");
        let checked_mut = check_source(&mutated_child, DEFAULTS).unwrap();
        assert_ne!(checked.behavior_id, checked_mut.behavior_id);
    }

    // -----------------------------------------------------------------------
    // Exact de Bruijn indices under nested quantifiers, let, sum, count, pick
    // -----------------------------------------------------------------------

    #[test]
    fn exact_de_bruijn_indices_across_nested_binders() {
        // Pure nested: forall i (outer) -> let t = i + 1 -> exists j (inner): xs[i] + t == xs[j]
        // Inside exists body: j = BVar(0), t = BVar(1), i = BVar(2)!
        let src = r#"
            spec nested_binders {
              input xs : Array<U64>[2..16]
              output flag : U64
              ensure flag == (if forall i in 0..len(xs):
                let t = i + 1 in
                  exists j in 0..len(xs): xs[i] + t == xs[j]
                then 1 else 0)
              budget steps <= 4 * len(xs) * len(xs) + 16
            }
        "#;
        let checked = check_source(src, DEFAULTS).expect("nested binders should check");
        let LoweredSpec::Pure(ref p) = checked.lowered else {
            panic!("expected Pure");
        };
        let expected_exists_body = WPred::Cmp {
            op: CmpOp::Eq,
            lhs: Box::new(WExpr::BinOp {
                op: ArithOp::Add,
                lhs: Box::new(WExpr::ArrElem {
                    arr_idx: 0,
                    idx: Box::new(WExpr::BVar(2)), // i
                }),
                rhs: Box::new(WExpr::BVar(1)), // t
            }),
            rhs: Box::new(WExpr::ArrElem {
                arr_idx: 0,
                idx: Box::new(WExpr::BVar(0)), // j
            }),
        };
        let expected_forall = WPred::ForallR {
            lo: Box::new(WExpr::Lit(0)),
            hi: Box::new(WExpr::ArrLen(0)),
            body: Box::new(WPred::LetIn {
                val: Box::new(WExpr::BinOp {
                    op: ArithOp::Add,
                    lhs: Box::new(WExpr::BVar(0)), // i before pushing t
                    rhs: Box::new(WExpr::Lit(1)),
                }),
                body: Box::new(WPred::ExistsR {
                    lo: Box::new(WExpr::Lit(0)),
                    hi: Box::new(WExpr::ArrLen(0)),
                    body: Box::new(expected_exists_body),
                }),
            }),
        };
        assert_eq!(
            p.ensures[0],
            WPred::Cmp {
                op: CmpOp::Eq,
                lhs: Box::new(WExpr::OutWord(0)),
                rhs: Box::new(WExpr::Ite {
                    cond: Box::new(expected_forall),
                    then_expr: Box::new(WExpr::Lit(1)),
                    else_expr: Box::new(WExpr::Lit(0)),
                }),
            }
        );

        // Machine handler with pick s -> post-pick require with forall k in 0..s:
        // inside forall body, k = BVar(0), s = BVar(1)!
        let m_src = r#"
            machine pick_nested {
              param n : U64 = 8
              state durable mask : Bitset<8> = 0
              on alloc() -> Result<U64, Reject> {
                pick s in 0..n where !bit(mask, s) tie smallest
                require forall k in 0..s: bit(mask, k)
                next mask = set_bit(mask, s)
                reply ok(s)
              }
              budget steps <= 64
            }
        "#;
        let m_checked = check_source(m_src, DEFAULTS).expect("pick + post-require should check");
        let LoweredSpec::Machine(ref m) = m_checked.lowered else {
            panic!("expected Machine");
        };
        let h = &m.handlers[0];
        assert!(h.pick.is_some());
        assert_eq!(h.post_reqs.len(), 1);
        assert_eq!(
            h.post_reqs[0],
            WPred::ForallR {
                lo: Box::new(WExpr::Lit(0)),
                hi: Box::new(WExpr::BVar(0)), // s in pick env
                body: Box::new(WPred::Cmp {
                    op: CmpOp::Eq,
                    lhs: Box::new(WExpr::Bit {
                        word: Box::new(WExpr::State {
                            field_idx: 0,
                            idx: Box::new(WExpr::Lit(0)),
                        }),
                        bit_idx: Box::new(WExpr::BVar(0)), // k inside forall
                    }),
                    rhs: Box::new(WExpr::Lit(1)),
                }),
            }
        );
        assert_eq!(h.reply, WExpr::BVar(0)); // s
    }

    // -----------------------------------------------------------------------
    // Unified CostBound parsing (8-field, 20-field, named), eval, dominance
    // -----------------------------------------------------------------------

    #[test]
    fn cost_bound_all_three_formats_eval_and_dominance() {
        // 1. 8-field linear shorthand CSV
        let c8 = CostBound::parse("4, 8, 2, 4, 1, 2, 0, 0").unwrap();
        assert_eq!(c8, CostBound::from_linear(4, 8, 2, 4, 1, 2, 0, 0));
        assert_eq!(c8.eval(10), CostVec { alu: 48, mem: 24, branch: 12, mul_div: 0 });

        // 2. 20-field full CSV with rational, log2, quadratic
        let c20 = CostBound::parse("3,2,0,0,4, 1,1,0,0,0, 0,1,12,0,4, 0,1,0,1,0").unwrap();
        assert_eq!(c20.alu, AxisBound { lin_num: 3, lin_den: 2, log_mul: 0, quad_mul: 0, const_val: 4 });
        assert_eq!(c20.branch, AxisBound { lin_num: 0, lin_den: 1, log_mul: 12, quad_mul: 0, const_val: 4 });
        assert_eq!(c20.mul_div, AxisBound { lin_num: 0, lin_den: 1, log_mul: 0, quad_mul: 1, const_val: 0 });
        // Round-trip CSV
        assert_eq!(CostBound::parse(&c20.to_csv()).unwrap(), c20);

        // 3. Named syntax (including missing zero axes, rational, log2, n^2, n*n)
        let cn = CostBound::parse("alu=3/2*n+4, mem=1*n+0, branch=12*log2(n)+4, mul_div=1*n^2").unwrap();
        assert_eq!(cn, c20);
        // Round-trip named syntax
        assert_eq!(CostBound::parse(&cn.to_named_string()).unwrap(), cn);

        let cn_partial = CostBound::parse("alu=2*n*n+3/2*n+1/2*n+5, branch=log2(n)+2").unwrap();
        assert_eq!(cn_partial.alu, AxisBound { lin_num: 2, lin_den: 1, log_mul: 0, quad_mul: 2, const_val: 5 });
        assert_eq!(cn_partial.mem, AxisBound::zero());
        assert_eq!(cn_partial.branch, AxisBound { lin_num: 0, lin_den: 1, log_mul: 1, quad_mul: 0, const_val: 2 });
        assert_eq!(cn_partial.mul_div, AxisBound::zero());

        // Exact ceiling division & nat_log2 checks
        assert_eq!(c20.alu.eval(0), 4);
        assert_eq!(c20.alu.eval(1), 6); // ceil(3/2) + 4 = 2 + 4
        assert_eq!(c20.alu.eval(2), 7); // ceil(6/2) + 4 = 3 + 4
        assert_eq!(c20.alu.eval(3), 9); // ceil(9/2) + 4 = 5 + 4
        assert_eq!(c20.branch.eval(0), 4);
        assert_eq!(c20.branch.eval(1), 4);
        assert_eq!(c20.branch.eval(8), 40); // 12 * 3 + 4
        assert_eq!(c20.mul_div.eval(8), 64);

        // Lean literal format check
        let lit = c20.to_lean_literal();
        assert!(lit.contains("alu := { linNum := 3, linDen := 2, logMul := 0, quadMul := 0, constVal := 4 }"));
        assert!(lit.contains("mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 1, constVal := 0 }"));

        // Zero denominator rejections
        assert!(CostBound::parse("3,0,0,0,4, 1,1,0,0,0, 0,1,0,0,0, 0,1,0,0,0").is_err());
        assert!(CostBound::parse("alu=3/0*n+4").is_err());
        assert!(CostBound::parse("alu=1,alu=2").is_err());
        assert!(CostBound::parse("bogus=1").is_err());

        // Dominance checks
        let fast = CostBound::parse("alu=3/2*n+4,mem=1*n+2,branch=1*n+2,mul_div=0").unwrap();
        let slow = CostBound::parse("alu=2*n+4,mem=1*n+2,branch=1*n+2,mul_div=0").unwrap();
        assert!(fast.dominates_at(10, &slow));
        assert!(fast.dominates_range(1, 1024, &slow));
        assert!(!slow.dominates_range(1, 1024, &fast));
        assert!(!fast.dominates_range(1, 1024, &fast));
    }

    // -----------------------------------------------------------------------
    // Static rejection suite: dead guards, zero budgets, dual budgets, cycles, unrouted effects
    // -----------------------------------------------------------------------

    #[test]
    fn static_rejections_for_vacuous_dead_budget_and_compose_errors() {
        // 1. Vacuous ensure (tautology)
        let vacuous = "spec v { input xs : Array<U64>[1..8] output y : U64 ensure y == y budget steps <= 10 }";
        assert!(matches!(check_source(vacuous, DEFAULTS), Err(SpecError::VacuousSpec { .. })));

        // 2. Dead guard (literal false & contradictory constants)
        let dead_false = "spec d { input x : U64 output y : U64 require false ensure y == x budget steps <= 10 }";
        assert!(matches!(check_source(dead_false, DEFAULTS), Err(SpecError::DeadGuard { .. })));

        let dead_cmp = "spec d2 { input x : U64 output y : U64 require 5 < 3 ensure y == x budget steps <= 10 }";
        assert!(matches!(check_source(dead_cmp, DEFAULTS), Err(SpecError::DeadGuard { .. })));

        // 3. Empty constant range
        let empty_range = "spec er { input xs : Array<U64>[1..8] output y : U64 ensure forall i in 4..4: xs[i] == y budget steps <= 10 }";
        assert!(matches!(check_source(empty_range, DEFAULTS), Err(SpecError::DeadGuard { .. })));

        // 4. Zero step budget
        let zero_budget = "spec zb { input xs : Array<U64>[1..8] output y : U64 ensure y == xs[0] budget steps <= 0 }";
        assert!(matches!(check_source(zero_budget, DEFAULTS), Err(SpecError::InvalidDomain { .. })));

        // 5. Denominator 0 in budget
        let zero_den = "spec zd { input xs : Array<U64>[1..8] output y : U64 ensure y == xs[0] budget steps <= 3/0 * len(xs) + 1 }";
        assert!(matches!(check_source(zero_den, DEFAULTS), Err(SpecError::InvalidDomain { .. })));

        // 6. Dual inline + deploy budget steps
        let dual_steps = r#"
            spec ds {
              input xs : Array<U64>[1..8]
              output y : U64
              ensure y == xs[0]
              budget steps <= 20
            }
            deploy ds {
              budget steps <= 30
            }
        "#;
        assert!(matches!(check_source(dual_steps, DEFAULTS), Err(SpecError::InvalidDomain { .. })));

        // 7. Budget effects > 64 & emit count > budget effects
        let eff_over = r#"
            machine m {
              state durable x : U64 = 0
              effect ping(v : U64)
              on go(v : U64) -> Result<Unit, Reject> {
                emit ping(v)
                reply ok(())
              }
              budget steps <= 64
              budget effects <= 65
            }
        "#;
        assert!(matches!(check_source(eff_over, DEFAULTS), Err(SpecError::InvalidDomain { .. })));

        let eff_exceeded = r#"
            machine m {
              state durable x : U64 = 0
              effect ping(v : U64)
              on go(v : U64) -> Result<Unit, Reject> {
                emit ping(v)
                emit ping(v)
                reply ok(())
              }
              budget steps <= 64
              budget effects <= 1
            }
        "#;
        assert!(matches!(check_source(eff_exceeded, DEFAULTS), Err(SpecError::InvalidDomain { .. })));

        // 8. Unrouted & unexposed child effect in compose
        let unrouted = r#"
            machine a {
              state durable x : U64 = 0
              effect ping(v : U64)
              on go(v : U64) -> Result<Unit, Reject> {
                next x = v
                emit ping(v)
                reply ok(())
              }
            }
            compose c {
              use a1 : a
              expose on go(v : U64) -> a1.go(v)
              budget steps <= 128
            }
        "#;
        assert!(matches!(check_source(unrouted, DEFAULTS), Err(SpecError::InvalidComposition { .. })));

        // 9. Cyclic route graph WITHOUT explicit max_hops -> REJECTED; WITH max_hops 4 -> ACCEPTED!
        let cyclic_no_hops = r#"
            machine a {
              state durable x : U64 = 0
              effect out(v : U64)
              on step(v : U64) -> Result<Unit, Reject> {
                require v > 0
                next x = v
                emit out(v - 1)
                reply ok(())
              }
            }
            compose loop_c {
              use a1 : a
              route a1.out(v) -> a1.step(v)
              expose on go(v : U64) -> a1.step(v)
              budget steps <= 256
            }
        "#;
        assert!(matches!(check_source(cyclic_no_hops, DEFAULTS), Err(SpecError::InvalidComposition { .. })));

        let cyclic_bounded = cyclic_no_hops.replace(
            "budget steps <= 256",
            "max_hops 4\n              budget steps <= 256",
        );
        let bounded = check_source(&cyclic_bounded, DEFAULTS).expect("cyclic route with explicit max_hops 4 should succeed");
        assert_eq!(bounded.name(), "loop_c");

        // 10. max_hops == 0 and max_hops > 16 rejected
        let hops_zero = cyclic_no_hops.replace("budget steps <= 256", "max_hops 0\n budget steps <= 256");
        assert!(matches!(check_source(&hops_zero, DEFAULTS), Err(SpecError::InvalidDomain { .. })));
        let hops_17 = cyclic_no_hops.replace("budget steps <= 256", "max_hops 17\n budget steps <= 256");
        assert!(matches!(check_source(&hops_17, DEFAULTS), Err(SpecError::InvalidDomain { .. })));

        // 11. `old(...)` disallowed inside pure specs
        let old_in_pure = "spec bad { input x : U64 output y : U64 ensure y == old(x) budget steps <= 10 }";
        assert!(matches!(check_source(old_in_pure, DEFAULTS), Err(SpecError::Type { .. })));

        // 12. Excessive expression nesting hits recursion depth limit cleanly (no stack overflow)
        let deep = format!(
            "spec deep {{ input x : U64 output y : U64 ensure y == {}x{} budget steps <= 10 }}",
            "(".repeat(300),
            ")".repeat(300)
        );
        assert!(matches!(check_source(&deep, DEFAULTS), Err(SpecError::Parse { .. })));
    }

    #[test]
    fn behavior_id_and_deploy_id_invariance_rules() {
        let s1 = r#"
            # Comment A
            spec foo {
              label "Description A"
              input xs : Array<U64>[1..64]
              output y : U64
              ensure y == xs[0]
              budget steps <= 4/2 * len(xs) + 10
            }
        "#;
        let s2 = r#"
            // Comment B
            spec foo {
              label "Completely different label"
              input xs : Array<U64>[1..64]
              output y : U64
              ensure y == xs[0]
            }
            deploy foo {
              budget steps <= 2 * len(xs) + 10
            }
        "#;
        let s3 = r#"
            spec foo {
              input xs : Array<U64>[1..64]
              output y : U64
              ensure y == xs[0]
              budget steps <= 3 * len(xs) + 10
            }
        "#;

        let c1 = check_source(s1, DEFAULTS).unwrap();
        let c2 = check_source(s2, DEFAULTS).unwrap();
        let c3 = check_source(s3, DEFAULTS).unwrap();

        assert_eq!(c1.behavior_id, c2.behavior_id);
        assert_eq!(c1.behavior_id, c3.behavior_id);
        // 4/2*len(xs)+10 inline == 2*len(xs)+10 in deploy block -> identical DeployId!
        assert_eq!(c1.deploy_id, c2.deploy_id);
        // 3*len(xs)+10 -> different DeployId!
        assert_ne!(c1.deploy_id, c3.deploy_id);
    }

    #[test]
    fn operator_precedence_and_non_associative_comparisons() {
        // Verify full precedence ladder: | < ^ < & < << >> < + - < * / %
        let src = r#"
            spec prec {
              input a : U64
              input b : U64
              input c : U64
              output r : U64
              ensure r == (a | b ^ c & a << 1 + b * c / 2 % 3)
              budget steps <= 32
            }
        "#;
        let checked = check_source(src, DEFAULTS).expect("full operator precedence should check");
        let LoweredSpec::Pure(ref p) = checked.lowered else {
            panic!("expected Pure");
        };
        let WPred::Cmp { rhs, .. } = &p.ensures[0] else {
            panic!("expected Cmp");
        };
        // Top level inside parens must be BitOr(a, BitXor(b, BitAnd(c, Shl(a, Add(1, Mod(Div(Mul(b, c), 2), 3))))))
        assert!(matches!(
            rhs.as_ref(),
            WExpr::BinOp {
                op: ArithOp::BitOr,
                lhs,
                rhs: xor_rhs
            } if matches!(lhs.as_ref(), WExpr::Scalar(0))
                && matches!(xor_rhs.as_ref(), WExpr::BinOp { op: ArithOp::BitXor, .. })
        ));

        // Chained comparisons without parentheses must fail parsing (`a < b < c`).
        let chained = "spec bad { input a : U64 input b : U64 input c : U64 output r : Bool ensure r <-> a < b < c budget steps <= 10 }";
        assert!(matches!(check_source(chained, DEFAULTS), Err(SpecError::Parse { .. })));

        // Right-associative `->`: `a == 0 -> b == 0 -> r == 1` parses as `a == 0 -> (b == 0 -> r == 1)`.
        let imp = "spec imp_test { input a : U64 input b : U64 output r : U64 ensure a == 0 -> b == 0 -> r == 1 budget steps <= 10 }";
        let imp_c = check_source(imp, DEFAULTS).expect("right-assoc implication should check");
        let LoweredSpec::Pure(ref ip) = imp_c.lowered else {
            panic!("expected Pure");
        };
        assert!(matches!(
            ip.ensures[0],
            WPred::Imp(_, ref inner) if matches!(inner.as_ref(), WPred::Imp(_, _))
        ));
    }

    #[test]
    fn abi_limits_handler_ordering_deploy_and_wire_encoding() {
        // Pure spec with > 5 inputs rejected
        let too_many_inputs = r#"
            spec six {
              input a : U64 input b : U64 input c : U64 input d : U64 input e : U64 input f : U64
              output y : U64
              ensure y == a + b + c + d + e + f
              budget steps <= 20
            }
        "#;
        assert!(matches!(
            check_source(too_many_inputs, DEFAULTS),
            Err(SpecError::InvalidDomain { .. })
        ));

        // Sum of input array max_lens > 1024 rejected
        let too_big_arrays = r#"
            spec big {
              input a : Array<U64>[1..600]
              input b : Array<U64>[1..600]
              output y : U64
              ensure y == a[0] + b[0]
              budget steps <= 20
            }
        "#;
        assert!(matches!(
            check_source(too_big_arrays, DEFAULTS),
            Err(SpecError::InvalidDomain { .. })
        ));

        // Handler reply not last semantic statement rejected
        let reply_not_last = r#"
            machine m {
              state durable x : U64 = 0
              on go(v : U64) -> Result<U64, Reject> {
                reply ok(v)
                next x = v
              }
            }
        "#;
        assert!(matches!(
            check_source(reply_not_last, DEFAULTS),
            Err(SpecError::Parse { .. })
        ));

        // Handler unconditional `reply reject` rejected as dead handler
        let dead_handler = r#"
            machine m {
              state durable x : U64 = 0
              on nope() -> Result<Unit, Reject> {
                reply reject
              }
            }
        "#;
        assert!(matches!(
            check_source(dead_handler, DEFAULTS),
            Err(SpecError::DeadGuard { .. })
        ));

        // Inline `budget effects` + deploy `budget steps` is VALID (distinct axes),
        // while dual `budget effects` is REJECTED!
        let split_budgets = r#"
            machine m {
              state durable x : U64 = 0
              effect ping(v : U64)
              on go(v : U64) -> Result<Unit, Reject> {
                next x = v
                emit ping(v)
                reply ok(())
              }
              budget effects <= 2
            }
            deploy m {
              budget steps <= 64
            }
        "#;
        let sb = check_source(split_budgets, DEFAULTS).expect("distinct inline effects + deploy steps should succeed");
        assert_eq!(sb.max_effects(), 2);
        assert_eq!(sb.budget_expr().eval(1), 64);

        let dual_effects =
            split_budgets.replace("budget steps <= 64", "budget steps <= 64\n budget effects <= 2");
        assert!(matches!(
            check_source(&dual_effects, DEFAULTS),
            Err(SpecError::InvalidDomain { .. })
        ));

        // Wire encoding sanity checks (tags: 0=pure, 1=machine, 2=compose; cost bound = 20 words)
        let pure_c = check_source(include_str!("../../../specs/search_argmin.wrela"), DEFAULTS).unwrap();
        let pure_wire = encode_spec_wire(&pure_c.lowered);
        assert_eq!(pure_wire[0], 0); // pure tag
        assert_eq!(pure_wire[1], 1); // 1 array bound
        assert_eq!(pure_wire[2], 1); // min_len = 1
        assert_eq!(pure_wire[3], 1024); // max_len = 1024

        let mach_wire = encode_spec_wire(&sb.lowered);
        assert_eq!(mach_wire[0], 1); // machine tag

        let cost = CostBound::parse("alu=3/2*n+4,mem=1*n+2,branch=1*n+2,mul_div=0").unwrap();
        let cost_wire = encode_cost_bound_wire(&cost).unwrap();
        assert_eq!(cost_wire[0..5], [3, 2, 0, 0, 4]);
        assert!(cost.within_budget(&pure_c.lowered));
    }

    // -----------------------------------------------------------------------
    // Regression tests for all 12 audit findings (#1-#12)
    // -----------------------------------------------------------------------

    #[test]
    fn audit_finding_1_univariate_budget_steps_lowering() {
        // 1a. Pure spec referencing output array in `budget steps` must be rejected with InvalidDomain.
        let out_in_budget = r#"
            spec bad_out_budget {
              input xs : Array<U64>[1..16]
              output ys : Array<U64>[4]
              ensure ys[0] == xs[0]
              budget steps <= 4 * len(ys) + 8
            }
        "#;
        assert!(matches!(
            check_source(out_in_budget, DEFAULTS),
            Err(SpecError::InvalidDomain { .. })
        ));

        // 1b. Secondary variable-length input array without `require len(ys) == len(xs)` rejected.
        let unmatched_second = r#"
            spec bad_second {
              input xs : Array<U64>[1..64]
              input ys : Array<U64>[1..64]
              output r : U64
              ensure r == xs[0] + ys[0]
              budget steps <= 2 * len(ys) + 8
            }
        "#;
        assert!(matches!(
            check_source(unmatched_second, DEFAULTS),
            Err(SpecError::InvalidDomain { .. })
        ));

        // 1c. Symmetric `require len(ys) == len(xs)` allows `len(ys)` as `PrimaryN`.
        let symmetric_eq = r#"
            spec good_sym {
              input xs : Array<U64>[1..64]
              input ys : Array<U64>[1..64]
              output r : U64
              require len(ys) == len(xs)
              ensure r == xs[0] + ys[0]
              budget steps <= 3 * len(ys) + 8
            }
        "#;
        let sym = check_source(symmetric_eq, DEFAULTS).expect("symmetric len equality should succeed");
        assert_eq!(
            sym.budget_expr(),
            BudgetExpr {
                lin_num: 3,
                lin_den: 1,
                log_mul: 0,
                quad_mul: 0,
                const_val: 8,
            }
        );

        // 1d. Fixed-length secondary input array folds into `const_val` (and mixed quad folds to linear).
        let fixed_second = r#"
            spec fixed_sec {
              input xs : Array<U64>[1..64]
              input ys : Array<U64>[8..8]
              output r : U64
              ensure r == xs[0] + ys[0]
              budget steps <= 2 * len(xs) + 3/2 * len(ys) + 5 * len(ys) * len(ys) + 4 * log2(len(ys)) + 1
            }
        "#;
        let fs = check_source(fixed_second, DEFAULTS).expect("fixed secondary array should fold");
        // ceil(3*8/2)=12, 5*8*8=320, 4*log2(8)=12, +1 => 345
        assert_eq!(
            fs.budget_expr(),
            BudgetExpr {
                lin_num: 2,
                lin_den: 1,
                log_mul: 0,
                quad_mul: 0,
                const_val: 345,
            }
        );
        assert!(fs.english_audit.contains("2/1*n + 0*log2(n) + 0*n^2 + 345 steps"));

        let mixed_quad = r#"
            spec mixed_q {
              input xs : Array<U64>[1..64]
              input ys : Array<U64>[8..8]
              output r : U64
              ensure r == xs[0] + ys[0]
              budget steps <= 2 * len(xs) * len(ys) + 4
            }
        "#;
        let mq = check_source(mixed_quad, DEFAULTS).expect("mixed primary * fixed quad should fold to linear");
        assert_eq!(
            mq.budget_expr(),
            BudgetExpr {
                lin_num: 16,
                lin_den: 1,
                log_mul: 0,
                quad_mul: 0,
                const_val: 4,
            }
        );

        // 1e. Machine spec folds fixed-size state array `len(bal)` into `const_val` instead of
        // evaluating against `machineStateLen` (here `bal` has len 4 while total state len is 5).
        let mach_src = r#"
            machine folded_ledger {
              state durable bal : Array<U64>[4]
              state durable active : Bool = false
              on poke(v : U64) -> Result<U64, Reject> {
                next bal[0] = v
                reply ok(bal[0])
              }
              budget steps <= 5/2 * len(bal) + 2 * len(bal) * len(bal) + 3 * log2(len(bal)) + 10
            }
        "#;
        let mach = check_source(mach_src, DEFAULTS).expect("machine fixed state array budget should fold");
        assert_eq!(mach.representative_n(), 5);
        // ceil(5*4/2)=10, 2*4*4=32, 3*log2(4)=6, +10 => 58
        assert_eq!(
            mach.budget_expr(),
            BudgetExpr {
                lin_num: 0,
                lin_den: 1,
                log_mul: 0,
                quad_mul: 0,
                const_val: 58,
            }
        );
        assert_eq!(mach.budget_expr().eval_u128(5), 58);
        assert!(mach.english_audit.contains("0/1*n + 0*log2(n) + 0*n^2 + 58 steps"));

        // 1f. Compose spec rejecting `len(arr)` in `budget steps`.
        let comp_bad_budget = r#"
            machine c_child {
              state durable bal : Array<U64>[4]
              on noop() -> Result<Unit, Reject> {
                reply ok(())
              }
            }
            compose c_bad {
              use a : c_child
              expose on noop() -> a.noop()
              budget steps <= 4 * len(bal) + 10
            }
        "#;
        assert!(matches!(
            check_source(comp_bad_budget, DEFAULTS),
            Err(SpecError::InvalidDomain { .. })
        ));
    }

    #[test]
    fn audit_finding_2_strict_handler_phase_order() {
        // `emit` before `next` must be rejected!
        let emit_before_next = r#"
            machine bad_order {
              state durable x : U64 = 0
              effect log(v : U64)
              on set(v : U64) -> Result<U64, Reject> {
                emit log(x)
                next x = v
                reply ok(x)
              }
              budget steps <= 64
            }
        "#;
        assert!(matches!(
            check_source(emit_before_next, DEFAULTS),
            Err(SpecError::Parse { .. })
        ));

        // `next` before `emit` before `reply` is accepted.
        let next_before_emit = r#"
            machine good_order {
              state durable x : U64 = 0
              effect log(v : U64)
              on set(v : U64) -> Result<U64, Reject> {
                next x = v
                emit log(x)
                reply ok(x)
              }
              budget steps <= 64
            }
        "#;
        assert!(check_source(next_before_emit, DEFAULTS).is_ok());

        // `require` after `next` and `pick` after `emit` also rejected.
        let req_after_next = r#"
            machine bad_req {
              state durable x : U64 = 0
              on set(v : U64) -> Result<U64, Reject> {
                next x = v
                require v > 0
                reply ok(x)
              }
            }
        "#;
        assert!(matches!(
            check_source(req_after_next, DEFAULTS),
            Err(SpecError::Parse { .. })
        ));
    }

    #[test]
    fn audit_finding_3_compose_child_budgets_in_deploy_id() {
        let base = r#"
            machine child_a {
              state durable x : U64 = 0
              effect ping(v : U64)
              on go(v : U64) -> Result<Unit, Reject> {
                next x = v
                emit ping(v)
                reply ok(())
              }
              budget steps <= 128
              budget effects <= 2
            }
            compose parent {
              use a : child_a
              expose on go(v : U64) -> a.go(v)
              expose effect a.ping as ext_ping
              budget steps <= 512
              budget effects <= 4
            }
        "#;
        let changed_child_steps = base.replace("budget steps <= 128", "budget steps <= 256");
        let changed_child_effects = base.replace("budget effects <= 2", "budget effects <= 3");

        let c_base = check_source(base, DEFAULTS).unwrap();
        let c_steps = check_source(&changed_child_steps, DEFAULTS).unwrap();
        let c_eff = check_source(&changed_child_effects, DEFAULTS).unwrap();

        // BehaviorId ignores all budgets (child and composite).
        assert_eq!(c_base.behavior_id, c_steps.behavior_id);
        assert_eq!(c_base.behavior_id, c_eff.behavior_id);

        // DeployId MUST change whenever any child's step or effect budget changes!
        assert_ne!(c_base.deploy_id, c_steps.deploy_id);
        assert_ne!(c_base.deploy_id, c_eff.deploy_id);
        assert_ne!(encode_spec_wire(&c_base.lowered), encode_spec_wire(&c_steps.lowered));
        assert_ne!(encode_spec_wire(&c_base.lowered), encode_spec_wire(&c_eff.lowered));
        assert!(c_base.canonical_deploy.contains("child a budget steps <= "));
        assert!(c_base.canonical_deploy.contains("child a budget effects <= 2"));
    }

    fn count_wexpr_nodes(e: &WExpr) -> usize {
        match e {
            WExpr::Lit(_)
            | WExpr::Scalar(_)
            | WExpr::ArrLen(_)
            | WExpr::OutWord(_)
            | WExpr::BVar(_) => 1,
            WExpr::ArrElem { idx, .. }
            | WExpr::State { idx, .. }
            | WExpr::OldState { idx, .. }
            | WExpr::Popcount(idx) => 1 + count_wexpr_nodes(idx),
            WExpr::BinOp { lhs, rhs, .. }
            | WExpr::Bit {
                word: lhs,
                bit_idx: rhs,
            }
            | WExpr::SetBit {
                word: lhs,
                bit_idx: rhs,
            }
            | WExpr::ClearBit {
                word: lhs,
                bit_idx: rhs,
            }
            | WExpr::LetIn {
                val: lhs,
                body: rhs,
            } => 1 + count_wexpr_nodes(lhs) + count_wexpr_nodes(rhs),
            WExpr::Ite {
                cond,
                then_expr,
                else_expr,
            } => 1 + count_wpred_nodes(cond) + count_wexpr_nodes(then_expr) + count_wexpr_nodes(else_expr),
            WExpr::SumRange { lo, hi, body } => {
                1 + count_wexpr_nodes(lo) + count_wexpr_nodes(hi) + count_wexpr_nodes(body)
            }
            WExpr::CountRange { lo, hi, body } => {
                1 + count_wexpr_nodes(lo) + count_wexpr_nodes(hi) + count_wpred_nodes(body)
            }
        }
    }

    fn count_wpred_nodes(p: &WPred) -> usize {
        match p {
            WPred::Tt | WPred::Ff => 1,
            WPred::Cmp { lhs, rhs, .. } => 1 + count_wexpr_nodes(lhs) + count_wexpr_nodes(rhs),
            WPred::Not(inner) => 1 + count_wpred_nodes(inner),
            WPred::And(a, b) | WPred::Or(a, b) | WPred::Imp(a, b) | WPred::Iff(a, b) => {
                1 + count_wpred_nodes(a) + count_wpred_nodes(b)
            }
            WPred::ForallR { lo, hi, body } | WPred::ExistsR { lo, hi, body } => {
                1 + count_wexpr_nodes(lo) + count_wexpr_nodes(hi) + count_wpred_nodes(body)
            }
            WPred::LetIn { val, body } => 1 + count_wexpr_nodes(val) + count_wpred_nodes(body),
        }
    }

    #[test]
    fn audit_finding_4_linear_ite_pred_lowering_no_blowup() {
        // 24-deep condition-nested Bool `if-then-else`: exponential O(2^24) would exceed 16M nodes,
        // while `WPred::LetIn` lowering must stay strictly O(d) (~few hundred nodes).
        let mut expr = "x == 0".to_string();
        for i in 1..=24 {
            expr = format!("if {expr} then out else x == {i}");
        }
        let src = format!(
            "spec deep_ite {{\n  input x : U64\n  output out : Bool\n  ensure {expr}\n  budget steps <= 64\n}}\n"
        );
        let checked = check_source(&src, DEFAULTS).expect("24-deep Bool ite should check cleanly");
        let LoweredSpec::Pure(ref p) = checked.lowered else {
            panic!("expected Pure");
        };
        let nodes = count_wpred_nodes(&p.ensures[1]);
        assert!(
            nodes < 1_000,
            "expected linear AST size for 24-deep Bool ite, got {nodes} nodes"
        );

        // Verify exact de Bruijn shifting inside a quantifier: `i` is BVar(0) in cond,
        // and BVar(1) inside then/else because `WPred::LetIn` binds the cond flag at BVar(0).
        let q_src = r#"
            spec ite_bvar_shift {
              input xs : Array<U64>[1..16]
              output y : U64
              ensure forall i in 0..len(xs):
                if xs[i] == 0 then xs[i] == y else xs[i] != y
              budget steps <= 8 * len(xs) + 8
            }
        "#;
        let q_checked = check_source(q_src, DEFAULTS).expect("quantified Bool ite should check");
        let LoweredSpec::Pure(ref qp) = q_checked.lowered else {
            panic!("expected Pure");
        };
        let expected_body = WPred::LetIn {
            val: Box::new(WExpr::Ite {
                cond: Box::new(WPred::Cmp {
                    op: CmpOp::Eq,
                    lhs: Box::new(WExpr::ArrElem {
                        arr_idx: 0,
                        idx: Box::new(WExpr::BVar(0)),
                    }),
                    rhs: Box::new(WExpr::Lit(0)),
                }),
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
                    Box::new(WPred::Cmp {
                        op: CmpOp::Eq,
                        lhs: Box::new(WExpr::ArrElem {
                            arr_idx: 0,
                            idx: Box::new(WExpr::BVar(1)),
                        }),
                        rhs: Box::new(WExpr::OutWord(0)),
                    }),
                )),
                Box::new(WPred::And(
                    Box::new(WPred::Cmp {
                        op: CmpOp::Eq,
                        lhs: Box::new(WExpr::BVar(0)),
                        rhs: Box::new(WExpr::Lit(0)),
                    }),
                    Box::new(WPred::Cmp {
                        op: CmpOp::Ne,
                        lhs: Box::new(WExpr::ArrElem {
                            arr_idx: 0,
                            idx: Box::new(WExpr::BVar(1)),
                        }),
                        rhs: Box::new(WExpr::OutWord(0)),
                    }),
                )),
            )),
        };
        assert_eq!(
            qp.ensures[0],
            WPred::ForallR {
                lo: Box::new(WExpr::Lit(0)),
                hi: Box::new(WExpr::ArrLen(0)),
                body: Box::new(expected_body),
            }
        );
    }

    #[test]
    fn audit_finding_5_exact_u128_budget_and_dominance() {
        let huge_axis = AxisBound {
            lin_num: u64::MAX,
            lin_den: 1,
            log_mul: 0,
            quad_mul: 0,
            const_val: 5,
        };
        assert_eq!(huge_axis.eval_u128(2), (u64::MAX as u128) * 2 + 5);

        let huge_budget = BudgetExpr {
            lin_num: u64::MAX,
            lin_den: 1,
            log_mul: 0,
            quad_mul: 0,
            const_val: 10,
        };
        assert_eq!(huge_budget.eval_u128(2), (u64::MAX as u128) * 2 + 10);

        let src = format!(
            "spec near_max {{\n  input xs : Array<U64>[1..4]\n  output y : U64\n  ensure y == xs[0]\n  budget steps <= {} * len(xs) + 10\n}}\n",
            u64::MAX
        );
        let checked = check_source(&src, DEFAULTS).unwrap();

        let exact_fit = CostBound {
            alu: AxisBound {
                lin_num: u64::MAX,
                lin_den: 1,
                log_mul: 0,
                quad_mul: 0,
                const_val: 10,
            },
            ..CostBound::zero()
        };
        let exceeds_by_one = CostBound {
            alu: AxisBound {
                lin_num: u64::MAX,
                lin_den: 1,
                log_mul: 0,
                quad_mul: 0,
                const_val: 10,
            },
            mem: AxisBound::constant(1),
            ..CostBound::zero()
        };
        assert!(exact_fit.within_budget(&checked.lowered));
        assert!(
            !exceeds_by_one.within_budget(&checked.lowered),
            "total_steps exceeding budget above u64::MAX must NOT falsely pass within_budget"
        );

        // Dominance above u64::MAX must use exact u128 comparison, not saturated u64.
        let a = CostBound {
            alu: AxisBound {
                lin_num: u64::MAX,
                lin_den: 1,
                log_mul: 0,
                quad_mul: 0,
                const_val: 5,
            },
            mem: AxisBound::constant(10),
            ..CostBound::zero()
        };
        let b = CostBound {
            alu: AxisBound {
                lin_num: u64::MAX,
                lin_den: 1,
                log_mul: 0,
                quad_mul: 0,
                const_val: 10,
            },
            mem: AxisBound::constant(10),
            ..CostBound::zero()
        };
        let incomparable = CostBound {
            alu: AxisBound {
                lin_num: u64::MAX,
                lin_den: 1,
                log_mul: 0,
                quad_mul: 0,
                const_val: 10,
            },
            mem: AxisBound::constant(5),
            ..CostBound::zero()
        };

        assert!(a.dominates_at(2, &b));
        assert!(!b.dominates_at(2, &a));
        assert!(a.dominates_range(1, 4, &b));
        assert!(a.dominates_range_with_rep(1, 4, 2, &b));
        assert!(!incomparable.dominates_at(2, &a));
        assert!(!a.dominates_at(2, &incomparable));
        assert!(!incomparable.dominates_range(1, 4, &a));
        assert!(!incomparable.dominates_range_with_rep(1, 4, 2, &a));
    }

    #[test]
    fn audit_finding_6_implicit_bool_domain_in_machine_handlers() {
        let src = r#"
            machine bool_params {
              state durable val : U64 = 0
              on update(flag : Bool, count : U64, enabled : Bool) -> Result<Bool, Reject> {
                require count > 0
                next val = if flag && enabled then count else val
                reply ok(flag)
              }
              budget steps <= 64
            }
        "#;
        let checked = check_source(src, DEFAULTS).expect("Bool handler params should check");
        let LoweredSpec::Machine(ref m) = checked.lowered else {
            panic!("expected Machine");
        };
        let reqs = &m.handlers[0].requires;
        assert_eq!(reqs.len(), 3);
        assert_eq!(
            reqs[0],
            WPred::Cmp {
                op: CmpOp::Le,
                lhs: Box::new(WExpr::Scalar(0)),
                rhs: Box::new(WExpr::Lit(1)),
            }
        );
        assert_eq!(
            reqs[1],
            WPred::Cmp {
                op: CmpOp::Le,
                lhs: Box::new(WExpr::Scalar(2)),
                rhs: Box::new(WExpr::Lit(1)),
            }
        );
    }

    #[test]
    fn audit_finding_7_strict_cost_bound_token_boundaries() {
        // Reject internal whitespace splitting tokens
        for bad in [
            "alu=1 2 * n",
            "alu=l o g 2 ( n )",
            "alu=12 * l o g 2 ( n )",
            "alu=log 2(n)",
            "alu=1 2",
            "alu=3 / 2 0 * n",
            "alu=1 2 * n^2",
            "alu=1 2 * n * n",
            "alu=+5",
            "alu=3/+2*n",
            "+4, 8, 2, 4, 1, 2, 0, 0",
            "4, +8, 2, 4, 1, 2, 0, 0",
            "3,2,0,0,+4, 1,1,0,0,0, 0,1,0,0,0, 0,1,0,0,0",
            "4, 1 2, 2, 4, 1, 2, 0, 0",
        ] {
            assert!(
                CostBound::parse(bad).is_err(),
                "CostBound::parse should reject malformed input: {bad:?}"
            );
        }

        // Valid whitespace around operators (`+`, `*`, `/`, `(`, `)`) must still parse cleanly.
        let spaced = CostBound::parse("alu = 3 / 2 * n + 12 * log2 ( n ) + 2 * n * n + 4").unwrap();
        let tight = CostBound::parse("alu=3/2*n+12*log2(n)+2*n^2+4").unwrap();
        assert_eq!(spaced, tight);
    }

    #[test]
    fn audit_finding_8_reject_zero_step_budget_at_min_n() {
        // At min_n = 1, `12 * log2(1) == 0` -> must be rejected!
        let zero_at_1 = r#"
            spec log_only_min1 {
              input xs : Array<U64>[1..1024]
              output y : U64
              ensure y == xs[0]
              budget steps <= 12 * log2(len(xs))
            }
        "#;
        assert!(matches!(
            check_source(zero_at_1, DEFAULTS),
            Err(SpecError::InvalidDomain { .. })
        ));

        // At min_n = 2, `12 * log2(2) == 12 > 0` -> allowed!
        let pos_at_2 = zero_at_1.replace("[1..1024]", "[2..1024]");
        assert!(check_source(&pos_at_2, DEFAULTS).is_ok());

        // Machine state array of length 1 with `12 * log2(len(a))` folds to 0 -> rejected!
        let mach_log_zero = r#"
            machine m_log_zero {
              state durable a : Array<U64>[1]
              on noop() -> Result<Unit, Reject> {
                reply ok(())
              }
              budget steps <= 12 * log2(len(a))
            }
        "#;
        assert!(matches!(
            check_source(mach_log_zero, DEFAULTS),
            Err(SpecError::InvalidDomain { .. })
        ));
    }

    #[test]
    fn audit_finding_9_reject_unreferenced_machines_and_deploys_in_compose() {
        let dead_broken_machine = r#"
            machine used_m {
              state durable x : U64 = 0
              on go(v : U64) -> Result<Unit, Reject> {
                next x = v
                reply ok(())
              }
            }
            machine unused_broken {
              state durable y : U64 = 0
              on dead() -> Result<Unit, Reject> {
                require false
                reply ok(())
              }
            }
            compose c {
              use u : used_m
              expose on go(v : U64) -> u.go(v)
              budget steps <= 128
            }
        "#;
        assert!(matches!(
            check_source(dead_broken_machine, DEFAULTS),
            Err(SpecError::InvalidComposition { .. })
        ));

        let dead_machine_with_deploy = r#"
            machine used_m {
              state durable x : U64 = 0
              on go(v : U64) -> Result<Unit, Reject> {
                next x = v
                reply ok(())
              }
            }
            machine unused_m {
              state durable y : U64 = 0
              on noop() -> Result<Unit, Reject> {
                reply ok(())
              }
            }
            deploy unused_m {
              budget steps <= 64
            }
            compose c {
              use u : used_m
              expose on go(v : U64) -> u.go(v)
              budget steps <= 128
            }
        "#;
        assert!(matches!(
            check_source(dead_machine_with_deploy, DEFAULTS),
            Err(SpecError::InvalidComposition { .. })
        ));

        let stray_deploy = r#"
            machine used_m {
              state durable x : U64 = 0
              on go(v : U64) -> Result<Unit, Reject> {
                next x = v
                reply ok(())
              }
            }
            deploy nonexistent {
              budget steps <= 64
            }
            compose c {
              use u : used_m
              expose on go(v : U64) -> u.go(v)
              budget steps <= 128
            }
        "#;
        assert!(matches!(
            check_source(stray_deploy, DEFAULTS),
            Err(SpecError::UnboundIdent { .. })
        ));
    }

    #[test]
    fn audit_finding_10_single_canonical_deploy_id_normal_form() {
        let base_body = r#"
            spec multi_norm {
              input xs : Array<U64>[1..512]
              input ys : Array<U64>[1..512]
              output total : U64
              require len(xs) == len(ys)
              ensure total == sum(j in 0..len(xs): xs[j] + ys[j])
        "#;
        let split_sum = format!("{base_body}\n  budget steps <= 1 * len(xs) + 1 * len(xs) + 8\n}}");
        let combined = format!("{base_body}\n  budget steps <= 2 * len(xs) + 8\n}}");
        let rational_mix =
            format!("{base_body}\n  budget steps <= 3/2 * len(xs) + 1/2 * len(ys) + 8\n}}");

        let c_split = check_source(&split_sum, DEFAULTS).unwrap();
        let c_comb = check_source(&combined, DEFAULTS).unwrap();
        let c_mix = check_source(&rational_mix, DEFAULTS).unwrap();

        assert_eq!(c_split.deploy_id, c_comb.deploy_id);
        assert_eq!(c_comb.deploy_id, c_mix.deploy_id);
        assert_eq!(c_split.canonical_deploy, c_comb.canonical_deploy);

        // Omitted default budget vs explicit equivalent default budget on multi-array pure spec.
        let omitted_default = format!("{base_body}\n}}");
        let explicit_default = format!("{base_body}\n  budget steps <= 64 * len(xs) + 256\n}}");
        let c_omit = check_source(&omitted_default, DEFAULTS).unwrap();
        let c_expl = check_source(&explicit_default, DEFAULTS).unwrap();
        assert_eq!(c_omit.deploy_id, c_expl.deploy_id);
        assert_eq!(c_omit.canonical_deploy, c_expl.canonical_deploy);

        // Zero linear numerator normalizes to `0/1*n`.
        let zero_lin = format!("{base_body}\n  budget steps <= 0/7 * len(xs) + 16\n}}");
        let pure_const = format!("{base_body}\n  budget steps <= 16\n}}");
        let c_zlin = check_source(&zero_lin, DEFAULTS).unwrap();
        let c_const = check_source(&pure_const, DEFAULTS).unwrap();
        assert_eq!(c_zlin.deploy_id, c_const.deploy_id);
        assert!(c_zlin.canonical_deploy.contains("0/1*n+0*log2(n)+0*n^2+16"));
    }

    #[test]
    fn audit_finding_11_canonical_effective_tie_policy() {
        // Pure spec: omitted `tie` vs explicit `tie any` -> same BehaviorId.
        let pure_omit = r#"
            spec find_any {
              input xs : Array<U64>[1..64]
              output idx : U64
              ensure idx < len(xs)
              budget steps <= 8 * len(xs) + 8
            }
        "#;
        let pure_any = pure_omit.replace(
            "budget steps <= 8 * len(xs) + 8",
            "tie any\n  budget steps <= 8 * len(xs) + 8",
        );
        let pure_small = pure_omit.replace(
            "budget steps <= 8 * len(xs) + 8",
            "tie smallest_index\n  budget steps <= 8 * len(xs) + 8",
        );
        let cp_omit = check_source(pure_omit, DEFAULTS).unwrap();
        let cp_any = check_source(&pure_any, DEFAULTS).unwrap();
        let cp_small = check_source(&pure_small, DEFAULTS).unwrap();
        assert_eq!(cp_omit.behavior_id, cp_any.behavior_id);
        assert_eq!(cp_omit.canonical_behavior, cp_any.canonical_behavior);
        assert_ne!(cp_omit.behavior_id, cp_small.behavior_id);

        // Machine `pick`: omitted `tie` vs explicit `tie any` -> same BehaviorId + explicit audit.
        let mach_omit = r#"
            machine pick_any {
              param n : U64 = 8
              state durable mask : Bitset<8> = 0
              on alloc() -> Result<U64, Reject> {
                pick s in 0..n where !bit(mask, s)
                next mask = set_bit(mask, s)
                reply ok(s)
              }
              budget steps <= 64
            }
        "#;
        let mach_any = mach_omit.replace(
            "pick s in 0..n where !bit(mask, s)",
            "pick s in 0..n where !bit(mask, s) tie any",
        );
        let mach_small = mach_omit.replace(
            "pick s in 0..n where !bit(mask, s)",
            "pick s in 0..n where !bit(mask, s) tie smallest",
        );
        let cm_omit = check_source(mach_omit, DEFAULTS).unwrap();
        let cm_any = check_source(&mach_any, DEFAULTS).unwrap();
        let cm_small = check_source(&mach_small, DEFAULTS).unwrap();
        assert_eq!(cm_omit.behavior_id, cm_any.behavior_id);
        assert_eq!(cm_omit.canonical_behavior, cm_any.canonical_behavior);
        assert_ne!(cm_omit.behavior_id, cm_small.behavior_id);
        assert!(cm_omit.english_audit.contains("(tie-breaking: any)"));
        assert!(cm_any.english_audit.contains("(tie-breaking: any)"));
        assert!(cm_small.english_audit.contains("(tie-breaking: smallest)"));
    }

    #[test]
    fn audit_finding_12_non_truncating_compose_english_audit() {
        let src = r#"
            machine m_one {
              state durable x : U64 = 0
              effect fwd(v : U64)
              on enter(v : U64) -> Result<Unit, Reject> {
                next x = v
                emit fwd(v)
                reply ok(())
              }
            }
            machine m_two {
              state durable y : U64 = 0
              on recv(v : U64) -> Result<Unit, Reject> {
                next y = v
                reply ok(())
              }
            }
            compose two_child {
              use first : m_one
              use second : m_two
              route first.fwd(v) -> second.recv(v)
              expose on go(v : U64) -> first.enter(v)
              budget steps <= 256
            }
        "#;
        let ast = parse_source(src).unwrap();
        let direct = check_file(&ast).unwrap();
        // Calling `render_english_audit` directly on `check_file` output (where `child_behavior_ids`
        // is empty) must NOT silently drop child entries!
        let direct_audit = render_english_audit(
            &ast,
            &direct.lowered,
            direct.explicit_step_budget.as_ref(),
        );
        assert!(direct_audit.contains("Child \"first\" instantiating machine \"m_one\""));
        assert!(direct_audit.contains("Child \"second\" instantiating machine \"m_two\""));

        // Full `check_source` path includes computed BehaviorId hex digests for both children.
        let full = check_source(src, DEFAULTS).unwrap();
        let LoweredSpec::Compose(ref comp) = full.lowered else {
            panic!("expected Compose");
        };
        assert_eq!(comp.child_behavior_ids.len(), 2);
        assert!(full.english_audit.contains(&comp.child_behavior_ids[0].1.to_hex()));
        assert!(full.english_audit.contains(&comp.child_behavior_ids[1].1.to_hex()));
    }
}
