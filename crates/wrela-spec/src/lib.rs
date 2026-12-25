#![forbid(unsafe_code)]

pub mod ast;
pub mod canonical;
pub mod checker;
pub mod lean_emit;
pub mod parser;
pub mod sha256;
pub mod token;

pub use ast::{
    BinOp, BudgetClause, DeployBlock, DimExpr, Durability, Expr, HandlerStmt, LValue, LinearExpr,
    MachineSpec, OnHandler, ParamDecl, PickTiePolicy, PureSpec, PureTiePolicy, ReplyKind,
    SpecError, SpecFile, Spanned, StateDecl, TopItem, TypeExpr, VarDecl,
};
pub use canonical::{
    CheckedSpec, canonicalize_behavior, canonicalize_deploy, compute_behavior_id,
    compute_deploy_id, render_english_audit,
};
pub use checker::{
    BudgetSpec, CheckOutput, CmpOp, DEFAULT_MACHINE_BUDGET, DEFAULT_PURE_BUDGET, LoweredSpec,
    MAX_ARRAY_LEN, MAX_BITSET_WIDTH, MAX_LEDGER_ACCOUNTS, MAX_SEATS_CAP, MIN_LEDGER_ACCOUNTS,
    MachineTask, PureTask, TiePolicy, Type, check_file,
};
pub use lean_emit::{
    CHALLENGE_DEF_NAMES, CHALLENGE_THEOREM_NAMES, CostVec, LEAN_SPECIAL_CONSTS, LinearCostBound,
    MAX_PROGRAM_WORDS, PERMITTED_AXIOMS, emit_challenge_lean, emit_wrela_spec_lean,
};
pub use parser::{parse_bytes, parse_source, parse_tokens};
pub use sha256::{BehaviorId, DeployId, Digest, DigestParseError, Hasher, sha256};
pub use token::{LexError, LexErrorKind, Span, Token, TokenKind, tokenize, tokenize_bytes};

/// Lexes, parses, typechecks, runs automatic non-vacuity and dead-guard verification,
/// computes separated `BehaviorId` and `DeployId` digests, generates the deterministic
/// controlled-English audit projection, and structurally lowers recognized tasks.
pub fn check_source(source: &str, defaults_bytes: &[u8]) -> Result<CheckedSpec, SpecError> {
    let ast = parse_source(source)?;
    finish_check(ast, defaults_bytes)
}

/// Validates UTF-8 on raw source bytes and runs the full Wrela frontend check pipeline.
pub fn check_bytes(source_bytes: &[u8], defaults_bytes: &[u8]) -> Result<CheckedSpec, SpecError> {
    let ast = parse_bytes(source_bytes)?;
    finish_check(ast, defaults_bytes)
}

fn finish_check(ast: SpecFile, defaults_bytes: &[u8]) -> Result<CheckedSpec, SpecError> {
    let checked = check_file(&ast)?;
    let canonical_behavior = canonicalize_behavior(&ast);
    let canonical_deploy = canonicalize_deploy(&ast);
    let behavior_id = compute_behavior_id(defaults_bytes, &canonical_behavior);
    let deploy_id = compute_deploy_id(behavior_id, &canonical_deploy);
    let english_audit = render_english_audit(
        &ast,
        checked.lowered.as_ref(),
        &checked.effective_budgets,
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
    use std::collections::HashSet;

    use super::*;

    const DEFAULTS: &[u8] = include_bytes!("../../../wrela/defaults.wrela");

    // -----------------------------------------------------------------------
    // SHA-256 NIST FIPS 180-4 vectors & domain separation
    // -----------------------------------------------------------------------

    #[test]
    fn sha256_nist_vectors() {
        assert_eq!(
            sha256(b"").to_hex(),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256(b"abc").to_hex(),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        // 448-bit message (56 bytes -> requires extra padding block)
        assert_eq!(
            sha256(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq").to_hex(),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
        // 896-bit multi-block message
        assert_eq!(
            sha256(b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu").to_hex(),
            "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"
        );
        // 1,000,000 'a' bytes fed incrementally across odd chunk sizes
        let mut h = Hasher::new();
        let chunk = [b'a'; 1000];
        for _ in 0..1000 {
            h.update(&chunk);
        }
        assert_eq!(
            h.finalize().to_hex(),
            "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
        );
    }

    #[test]
    fn digest_hex_roundtrip_and_domain_separation() {
        let d = sha256(b"wrela-digest-test");
        let hex = d.to_hex();
        assert_eq!(format!("{d}"), hex);
        assert_eq!(Digest::from_hex(&hex).unwrap(), d);
        assert_eq!(Digest::from_hex(&hex.to_uppercase()).unwrap(), d);
        assert!(Digest::from_hex("abcd").is_err());
        assert!(Digest::from_hex(&"z".repeat(64)).is_err());

        // Length-prefixed framing prevents boundary collisions ("ab"+"c" != "a"+"bc")
        let mut h1 = Hasher::new();
        h1.update_domain("tag");
        h1.update_len_prefixed(b"ab");
        h1.update_len_prefixed(b"c");

        let mut h2 = Hasher::new();
        h2.update_domain("tag");
        h2.update_len_prefixed(b"a");
        h2.update_len_prefixed(b"bc");
        assert_ne!(h1.finalize(), h2.finalize());

        // Different domains never collide with same payload
        let mut d1 = Hasher::new();
        d1.update_domain("domain.a");
        d1.update_len_prefixed(b"payload");

        let mut d2 = Hasher::new();
        d2.update_domain("domain.b");
        d2.update_len_prefixed(b"payload");
        assert_ne!(d1.finalize(), d2.finalize());

        // Domain tag cannot collide with payload framing
        let mut k1 = Hasher::new();
        k1.update_domain("same");
        let mut k2 = Hasher::new();
        k2.update_len_prefixed(b"same");
        assert_ne!(k1.finalize(), k2.finalize());
    }

    // -----------------------------------------------------------------------
    // All 6 PureTask families & Both MachineTask families (renamed, structural)
    // -----------------------------------------------------------------------

    #[test]
    fn all_six_pure_task_families_lower_structurally() {
        // 1. argmin (renamed spec & vars, largest_index tie, hex max bound)
        let src_argmin = r#"
            spec procedurally_generated_alpha {
              label "Find index of minimum value"
              input prices: Array<U64>[1..0x400]
              output best: U64
              ensure best < len(prices)
              ensure forall k in 0..len(prices): prices[best] <= prices[k]
              tie largest_index
              budget steps <= 16 * len(prices) + 40
            }
        "#;
        let c = check_source(src_argmin, DEFAULTS).expect("argmin should check");
        assert_eq!(
            c.lowered,
            Some(LoweredSpec::Pure {
                name: "procedurally_generated_alpha".to_string(),
                min_len: 1,
                max_len: 1024,
                task: PureTask::Argmin(TiePolicy::Largest),
                budget: BudgetSpec {
                    max_steps_per_n: 16,
                    max_steps_const: 40,
                },
            })
        );
        assert!(c.english_audit.contains("argmin (largest-index tie-breaking)"));
        assert!(c.english_audit.contains("deterministic total execution"));

        // 2. argmax (flipped comparison `vals[j] <= vals[pick_idx]`, smallest_index)
        let src_argmax = r#"
            spec z_peak_finder_99 {
              input vals: Array<U64>[4..128]
              output peak: U64
              ensure peak < len(vals)
              ensure forall i in 0..len(vals): vals[i] <= vals[peak]
              tie smallest_index
              budget steps <= 20 * len(vals) + 64
            }
        "#;
        let c = check_source(src_argmax, DEFAULTS).expect("argmax should check");
        assert_eq!(
            c.lowered,
            Some(LoweredSpec::Pure {
                name: "z_peak_finder_99".to_string(),
                min_len: 4,
                max_len: 128,
                task: PureTask::Argmax(TiePolicy::Smallest),
                budget: BudgetSpec {
                    max_steps_per_n: 20,
                    max_steps_const: 64,
                },
            })
        );
        assert!(c.english_audit.contains("argmax (smallest-index tie-breaking)"));

        // 3. contains (with flipped operand `threshold < buf[j]` => `buf[j] > threshold` => Gt)
        let src_contains = r#"
            spec mystery_probe_42 {
              input threshold: U64
              input buf: Array<U64>[2..512]
              output ok_flag: Bool
              ensure ok_flag <-> exists j in 0..len(buf): threshold < buf[j]
              budget steps <= 12 * len(buf) + 32
            }
        "#;
        let c = check_source(src_contains, DEFAULTS).expect("contains should check");
        assert_eq!(
            c.lowered,
            Some(LoweredSpec::Pure {
                name: "mystery_probe_42".to_string(),
                min_len: 2,
                max_len: 512,
                task: PureTask::Contains(CmpOp::Gt),
                budget: BudgetSpec {
                    max_steps_per_n: 12,
                    max_steps_const: 32,
                },
            })
        );
        assert!(c.english_audit.contains("contains element strictly greater than target"));

        // 4a. firstIndex (disjunction form, `<=`)
        let src_first_disj = r#"
            spec opaque_scan_7 {
              input arr: Array<U64>[1..256]
              input limit: U64
              output pos: U64
              ensure (pos < len(arr) && arr[pos] <= limit && forall j in 0..pos: arr[j] > limit)
                  || (pos == len(arr) && forall j in 0..len(arr): arr[j] > limit)
              budget steps <= 14 * len(arr) + 24
            }
        "#;
        let c = check_source(src_first_disj, DEFAULTS).expect("firstIndex disj should check");
        assert_eq!(
            c.lowered,
            Some(LoweredSpec::Pure {
                name: "opaque_scan_7".to_string(),
                min_len: 1,
                max_len: 256,
                task: PureTask::FirstIndex(CmpOp::Le),
                budget: BudgetSpec {
                    max_steps_per_n: 14,
                    max_steps_const: 24,
                },
            })
        );

        // 4b. firstIndex (factored `<->` / `||` form, `!=`)
        let src_first_factored = r#"
            spec opaque_scan_8 {
              input arr: Array<U64>[3..64]
              input needle: U64
              output pos: U64
              ensure pos <= len(arr)
              ensure pos < len(arr) <-> exists j in 0..len(arr): arr[j] != needle
              ensure pos == len(arr) || arr[pos] != needle
              ensure forall j in 0..pos: arr[j] == needle
              budget steps <= 15 * len(arr) + 20
            }
        "#;
        let c = check_source(src_first_factored, DEFAULTS).expect("firstIndex factored should check");
        assert_eq!(
            c.lowered,
            Some(LoweredSpec::Pure {
                name: "opaque_scan_8".to_string(),
                min_len: 3,
                max_len: 64,
                task: PureTask::FirstIndex(CmpOp::Ne),
                budget: BudgetSpec {
                    max_steps_per_n: 15,
                    max_steps_const: 20,
                },
            })
        );
        assert!(c.english_audit.contains("first index not equal to target"));

        // 5. countPred (using contextual output name `count` and `>=`)
        let src_count = r#"
            spec tally_thing_3 {
              input xs: Array<U64>[1..100]
              input cut: U64
              output count: U64
              ensure count == count(i in 0..len(xs): xs[i] >= cut)
              budget steps <= 10 * len(xs) + 16
            }
        "#;
        let c = check_source(src_count, DEFAULTS).expect("countPred should check");
        assert_eq!(
            c.lowered,
            Some(LoweredSpec::Pure {
                name: "tally_thing_3".to_string(),
                min_len: 1,
                max_len: 100,
                task: PureTask::CountPred(CmpOp::Ge),
                budget: BudgetSpec {
                    max_steps_per_n: 10,
                    max_steps_const: 16,
                },
            })
        );
        assert!(c.english_audit.contains("count elements at least target"));

        // 6. sumMod64 (using contextual output name `sum`)
        let src_sum = r#"
            spec accumulator_mod64 {
              input xs: Array<U64>[1..1024]
              output sum: U64
              ensure sum == sum(xs)
              budget steps <= 8 * len(xs) + 12
            }
        "#;
        let c = check_source(src_sum, DEFAULTS).expect("sumMod64 should check");
        assert_eq!(
            c.lowered,
            Some(LoweredSpec::Pure {
                name: "accumulator_mod64".to_string(),
                min_len: 1,
                max_len: 1024,
                task: PureTask::SumMod64,
                budget: BudgetSpec {
                    max_steps_per_n: 8,
                    max_steps_const: 12,
                },
            })
        );
        assert!(c.english_audit.contains("wrapping 64-bit array sum"));
    }

    #[test]
    fn both_machine_task_families_lower_structurally() {
        // 1. Seats (completely renamed identifiers, deploy block)
        let src_seats = r#"
            machine cabin_slots_v2 {
              label "Seat allocator"
              param slots: U64 = 24
              state durable bitmap: Bitset<slots> = 0
              invariant popcount(bitmap) <= slots

              on acquire() -> Result<U64, Reject> {
                pick idx in 0..slots where !bit(bitmap, idx) tie smallest
                next bitmap = set_bit(bitmap, idx)
                reply ok(idx)
              }

              on vacate(slot: U64) -> Result<Unit, Reject> {
                require slot < slots
                require bit(bitmap, slot)
                next bitmap = clear_bit(bitmap, slot)
                reply ok(())
              }
            }

            deploy cabin_slots_v2 {
              budget steps <= 256
            }
        "#;
        let c = check_source(src_seats, DEFAULTS).expect("seats machine should check");
        assert_eq!(
            c.lowered,
            Some(LoweredSpec::Machine {
                name: "cabin_slots_v2".to_string(),
                task: MachineTask::Seats { cap: 24 },
                budget: BudgetSpec {
                    max_steps_per_n: 0,
                    max_steps_const: 256,
                },
            })
        );
        assert!(c.english_audit.contains("bitset seat allocator with capacity 24"));
        assert!(c.english_audit.contains("atomic rollback"));

        // 2. Ledger (completely renamed identifiers, deploy block)
        let src_ledger = r#"
            machine vault_book_9 {
              param n_vaults: U64 = 8
              state durable funds: Array<U64>[n_vaults]
              invariant sum(funds) == sum(funds)

              on move(src: U64, dst: U64, qty: U64) -> Result<Unit, Reject> {
                require src < n_vaults
                require dst < n_vaults
                require src != dst
                require qty <= funds[src]
                require funds[dst] + qty >= funds[dst]
                next funds[src] = funds[src] - qty
                next funds[dst] = funds[dst] + qty
                reply ok()
              }
            }

            deploy vault_book_9 {
              budget steps <= 128
            }
        "#;
        let c = check_source(src_ledger, DEFAULTS).expect("ledger machine should check");
        assert_eq!(
            c.lowered,
            Some(LoweredSpec::Machine {
                name: "vault_book_9".to_string(),
                task: MachineTask::Ledger { accounts: 8 },
                budget: BudgetSpec {
                    max_steps_per_n: 0,
                    max_steps_const: 128,
                },
            })
        );
        assert!(c.english_audit.contains("conservative balance ledger with 8 accounts"));
    }

    #[test]
    fn arbitrary_valid_unlowerable_spec_checks_but_rejects_lean_emission() {
        let src = r#"
            spec custom_scalar_double {
              input x: U64
              output y: U64
              ensure y == x + x
              budget steps <= 16
            }
        "#;
        let c = check_source(src, DEFAULTS).expect("custom valid spec should check");
        assert_eq!(c.lowered, None);
        assert!(c.english_audit.contains("custom_scalar_double"));

        let cost = LinearCostBound::default();
        let err = c
            .emit_challenge_lean(&[0x00008067], &cost)
            .expect_err("unlowerable spec must fail Lean challenge emission");
        assert!(matches!(err, SpecError::UnlowerableSpec { .. }));
    }

    // -----------------------------------------------------------------------
    // BehaviorId & DeployId invariance and sensitivity
    // -----------------------------------------------------------------------

    #[test]
    fn behavior_id_and_deploy_id_invariance_laws() {
        let base = r#"
            spec argmin_demo {
              input xs: Array<U64>[1..16]
              output idx: U64
              ensure idx < len(xs)
              ensure forall j in 0..len(xs): xs[idx] <= xs[j]
              tie smallest_index
              budget steps <= 20 * len(xs) + 100
            }
        "#;

        // Same semantics with comments (including UTF-8!), different whitespace, hex literal 0x10 == 16, and labels
        let reformatted = r#"
            # Leading UTF-8 comment: λ ∀ ∃ ✓
            spec argmin_demo {
              label "Human-readable description with \"quotes\" and\nnewlines"
              // Another comment: café
              input   xs : Array<U64>[1..0x10]
              output  idx : U64
              ensure  (idx < len(xs))
              ensure  forall j in 0..len(xs): (xs[idx] <= xs[j])
              tie     smallest_index
              label   "Extra prose ignored by BehaviorId and DeployId"
              budget  steps <= 20 * len(xs) + 100
            }
        "#;

        // Budget edited: BehaviorId MUST stay identical, DeployId MUST change
        let budget_changed = r#"
            spec argmin_demo {
              input xs: Array<U64>[1..16]
              output idx: U64
              ensure idx < len(xs)
              ensure forall j in 0..len(xs): xs[idx] <= xs[j]
              tie smallest_index
              budget steps <= 12 * len(xs) + 50
            }
        "#;

        // Deploy block added: BehaviorId MUST stay identical, DeployId MUST change
        let deploy_changed = r#"
            spec argmin_demo {
              input xs: Array<U64>[1..16]
              output idx: U64
              ensure idx < len(xs)
              ensure forall j in 0..len(xs): xs[idx] <= xs[j]
              tie smallest_index
            }
            deploy argmin_demo {
              budget steps <= 9 * len(xs) + 25
            }
        "#;

        // Postcondition changed (argmax instead of argmin): BOTH must change
        let postcond_changed = r#"
            spec argmin_demo {
              input xs: Array<U64>[1..16]
              output idx: U64
              ensure idx < len(xs)
              ensure forall j in 0..len(xs): xs[idx] >= xs[j]
              tie smallest_index
              budget steps <= 20 * len(xs) + 100
            }
        "#;

        // Domain bound changed (max_len 16 -> 32): BOTH must change
        let domain_changed = r#"
            spec argmin_demo {
              input xs: Array<U64>[1..32]
              output idx: U64
              ensure idx < len(xs)
              ensure forall j in 0..len(xs): xs[idx] <= xs[j]
              tie smallest_index
              budget steps <= 20 * len(xs) + 100
            }
        "#;

        let c_base = check_source(base, DEFAULTS).unwrap();
        let c_reformatted = check_source(reformatted, DEFAULTS).unwrap();
        let c_budget = check_source(budget_changed, DEFAULTS).unwrap();
        let c_deploy = check_source(deploy_changed, DEFAULTS).unwrap();
        let c_post = check_source(postcond_changed, DEFAULTS).unwrap();
        let c_dom = check_source(domain_changed, DEFAULTS).unwrap();
        let c_defaults = check_source(base, b"defaults wrela_v2 { core x = true }").unwrap();

        // Comments / whitespace / labels / hex-vs-dec leave BOTH IDs identical
        assert_eq!(c_base.behavior_id, c_reformatted.behavior_id);
        assert_eq!(c_base.deploy_id, c_reformatted.deploy_id);
        assert_eq!(c_base.english_audit, c_reformatted.english_audit);

        // Budget or deploy edits preserve BehaviorId and change DeployId
        assert_eq!(c_base.behavior_id, c_budget.behavior_id);
        assert_ne!(c_base.deploy_id, c_budget.deploy_id);
        assert_eq!(c_base.behavior_id, c_deploy.behavior_id);
        assert_ne!(c_base.deploy_id, c_deploy.deploy_id);

        // Postcondition, domain bound, or defaults.wrela changes change BOTH IDs
        assert_ne!(c_base.behavior_id, c_post.behavior_id);
        assert_ne!(c_base.deploy_id, c_post.deploy_id);
        assert_ne!(c_base.behavior_id, c_dom.behavior_id);
        assert_ne!(c_base.deploy_id, c_dom.deploy_id);
        assert_ne!(c_base.behavior_id, c_defaults.behavior_id);
        assert_ne!(c_base.deploy_id, c_defaults.deploy_id);
    }

    // -----------------------------------------------------------------------
    // Rejection tests (exact error variants & spans)
    // -----------------------------------------------------------------------

    #[test]
    fn rejects_non_ascii_and_invalid_utf8_with_exact_span() {
        let src = "spec ok_name {\n  input café: U64\n  output y: U64\n  ensure y == 1\n}\n";
        let err = check_source(src, DEFAULTS).expect_err("non-ASCII ident must fail");
        match err {
            SpecError::Lex {
                span,
                kind: LexErrorKind::NonAsciiByte,
                ..
            } => {
                assert_eq!(span.line, 2);
                assert_eq!(span.col, 12); // `  input caf` is 11 chars, `é` is col 12
            }
            other => panic!("expected NonAsciiByte lex error, got {other:?}"),
        }

        // Invalid UTF-8 byte sequence
        let bad_bytes = b"spec a {\n  input x: \xff\n}\n";
        let err = check_bytes(bad_bytes, DEFAULTS).expect_err("invalid UTF-8 must fail");
        assert!(matches!(
            err,
            SpecError::Lex {
                kind: LexErrorKind::InvalidUtf8,
                ..
            }
        ));
    }

    #[test]
    fn rejects_integer_overflow_literals() {
        let dec_overflow = r#"
            spec ov {
              input x: U64
              output y: U64
              ensure y == 18446744073709551616
            }
        "#;
        assert!(matches!(
            check_source(dec_overflow, DEFAULTS),
            Err(SpecError::Lex {
                kind: LexErrorKind::IntOverflow,
                ..
            })
        ));

        let hex_overflow = r#"
            spec ov {
              input x: U64
              output y: U64
              ensure y == 0x10000000000000000
            }
        "#;
        assert!(matches!(
            check_source(hex_overflow, DEFAULTS),
            Err(SpecError::Lex {
                kind: LexErrorKind::IntOverflow,
                ..
            })
        ));

        // u64::MAX in hex and decimal is valid
        let max_ok = r#"
            spec ok_max {
              input x: U64
              output y: U64
              ensure y == 0xffffffffffffffff || y == 18446744073709551615
            }
        "#;
        assert!(check_source(max_ok, DEFAULTS).is_ok());
    }

    #[test]
    fn rejects_type_mismatches_unbound_and_duplicate_idents() {
        let type_mismatch = r#"
            spec bad_ty {
              input xs: Array<U64>[1..10]
              output flag: Bool
              ensure flag < len(xs)
            }
        "#;
        assert!(matches!(
            check_source(type_mismatch, DEFAULTS),
            Err(SpecError::Type { .. })
        ));

        let non_bool_ensure = r#"
            spec bad_ensure {
              input xs: Array<U64>[1..10]
              output y: U64
              ensure xs[0]
            }
        "#;
        assert!(matches!(
            check_source(non_bool_ensure, DEFAULTS),
            Err(SpecError::Type { .. })
        ));

        let bad_index_ty = r#"
            spec bad_idx {
              input xs: Array<U64>[1..10]
              input flag: Bool
              output y: U64
              ensure y == xs[flag]
            }
        "#;
        assert!(matches!(
            check_source(bad_index_ty, DEFAULTS),
            Err(SpecError::Type { .. })
        ));

        let unbound = r#"
            spec bad_var {
              input xs: Array<U64>[1..10]
              output y: U64
              ensure y == ghost
            }
        "#;
        assert!(matches!(
            check_source(unbound, DEFAULTS),
            Err(SpecError::UnboundIdent { ref name, .. }) if name == "ghost"
        ));

        let dup = r#"
            spec bad_dup {
              input x: U64
              input x: U64
              output y: U64
              ensure y == x
            }
        "#;
        assert!(matches!(
            check_source(dup, DEFAULTS),
            Err(SpecError::DuplicateIdent { ref name, .. }) if name == "x"
        ));
    }

    #[test]
    fn rejects_invalid_domains_and_machine_params() {
        for bad_arr in ["[10..5]", "[0..10]", "[1..2000]", "[0]"] {
            let src = format!(
                "spec d {{ input xs: Array<U64>{bad_arr} output y: U64 ensure y == sum(xs) }}"
            );
            assert!(
                matches!(check_source(&src, DEFAULTS), Err(SpecError::InvalidDomain { .. })),
                "expected InvalidDomain for {bad_arr}"
            );
        }

        for bad_bits in [0, 65] {
            let src = format!(
                "machine b {{ state durable m: Bitset<{bad_bits}> = 0 on noop() -> Result<Unit, Reject> {{ reply ok(()) }} }}"
            );
            assert!(
                matches!(check_source(&src, DEFAULTS), Err(SpecError::InvalidDomain { .. })),
                "expected InvalidDomain for Bitset<{bad_bits}>"
            );
        }

        // Seats cap == 0 (caught as DeadGuard empty pick 0..0) and cap == 65 (InvalidDomain)
        let seats_cap_0 = r#"
            machine s0 {
              param cap: U64 = 0
              state durable taken: Bitset<64> = 0
              on reserve() -> Result<U64, Reject> {
                pick s in 0..cap where !bit(taken, s) tie smallest
                next taken = set_bit(taken, s)
                reply ok(s)
              }
              on release(seat: U64) -> Result<Unit, Reject> {
                require seat < cap
                require bit(taken, seat)
                next taken = clear_bit(taken, seat)
                reply ok(())
              }
            }
        "#;
        assert!(check_source(seats_cap_0, DEFAULTS).is_err());

        let seats_cap_65 = seats_cap_0.replace("param cap: U64 = 0", "param cap: U64 = 65");
        assert!(matches!(
            check_source(&seats_cap_65, DEFAULTS),
            Err(SpecError::InvalidDomain { .. })
        ));

        // Ledger accounts == 1 (caught as DeadGuard via from < 1 && to < 1 && from != to) and accounts == 65 (InvalidDomain)
        let ledger_template = |accounts: u64| {
            format!(
                r#"
                machine l_bad {{
                  param accounts: U64 = {accounts}
                  state durable bal: Array<U64>[{accounts}]
                  on transfer(from: U64, to: U64, amt: U64) -> Result<Unit, Reject> {{
                    require from < accounts
                    require to < accounts
                    require from != to
                    require amt <= bal[from]
                    require bal[to] + amt >= bal[to]
                    next bal[from] = bal[from] - amt
                    next bal[to] = bal[to] + amt
                    reply ok(())
                  }}
                }}
                "#
            )
        };
        assert!(check_source(&ledger_template(1), DEFAULTS).is_err());
        assert!(matches!(
            check_source(&ledger_template(65), DEFAULTS),
            Err(SpecError::InvalidDomain { .. })
        ));
    }

    #[test]
    fn rejects_dead_guards_vacuous_specs_and_missing_reply() {
        let dead_cases = [
            "spec d1 { input x: U64 output y: U64 ensure false }",
            "spec d2 { input x: U64 output idx: U64 ensure idx < 0 }",
            "spec d3 { input x: U64 output idx: U64 ensure 0 > idx }",
            "spec d4 { input x: U64 output y: U64 ensure 3 == 4 }",
            "spec d5 { input x: U64 output y: U64 ensure 9 < 2 }",
            "spec d6 { input x: U64 output y: U64 ensure y < y }",
            "spec d7 { input a: Bool output y: U64 ensure a && !a }",
            "spec d8 { input x: U64 output y: U64 ensure y == 1 ensure y == 2 }",
            "spec d9 { input xs: Array<U64>[1..10] output y: U64 ensure forall j in 5..5: xs[j] == y }",
            "spec d10 { input xs: Array<U64>[1..10] output y: U64 ensure exists j in 9..4: xs[j] == y }",
            "machine m1 { state durable x: U64 = 0 invariant false on op() -> Result<Unit, Reject> { reply ok(()) } }",
            "machine m2 { state durable x: U64 = 0 on op() -> Result<Unit, Reject> { require false reply ok(()) } }",
        ];
        for src in dead_cases {
            let res = check_source(src, DEFAULTS);
            assert!(
                matches!(res, Err(SpecError::DeadGuard { .. })),
                "expected DeadGuard for `{src}`, got {res:?}"
            );
        }

        // Vacuous pure spec (`ensure true`)
        let vacuous_pure = "spec v1 { input x: U64 output y: U64 ensure true }";
        assert!(matches!(
            check_source(vacuous_pure, DEFAULTS),
            Err(SpecError::VacuousSpec { .. })
        ));

        // Machine with 0 handlers
        let no_handlers = "machine m_empty { state durable x: U64 = 0 }";
        assert!(matches!(
            check_source(no_handlers, DEFAULTS),
            Err(SpecError::VacuousSpec { .. })
        ));

        // Handler missing reply
        let no_reply = r#"
            machine m_noreply {
              state durable x: U64 = 0
              on inc(v: U64) -> Result<Unit, Reject> {
                require v < 10
                next x = v
              }
            }
        "#;
        assert!(matches!(
            check_source(no_reply, DEFAULTS),
            Err(SpecError::MissingReply { ref handler, .. }) if handler == "inc"
        ));
    }

    // -----------------------------------------------------------------------
    // Lean emitter & single-source-of-truth constants
    // -----------------------------------------------------------------------

    #[test]
    fn lean_challenge_emitter_and_constants() {
        assert_eq!(LEAN_SPECIAL_CONSTS.len(), 29);
        let uniq: HashSet<&str> = LEAN_SPECIAL_CONSTS.iter().copied().collect();
        assert_eq!(uniq.len(), 29, "LEAN_SPECIAL_CONSTS must have 29 unique entries");
        assert_eq!(CHALLENGE_DEF_NAMES, &["candidateWords", "candidateCostBound"]);
        assert_eq!(
            CHALLENGE_THEOREM_NAMES,
            &[
                "candidate_words_exact",
                "candidate_cost_exact",
                "candidate_total_correct",
                "candidate_budget_ok",
                "spec_non_vacuous",
            ]
        );
        assert_eq!(
            PERMITTED_AXIOMS,
            &["propext", "Quot.sound", "Classical.choice"]
        );

        let cost = LinearCostBound::parse_csv("4, 8, 1, 2, 2, 1, 0, 0").unwrap();
        assert_eq!(cost.to_csv(), "4,8,1,2,2,1,0,0");
        assert_eq!(
            cost.eval(10),
            CostVec {
                alu: 48,
                mem: 12,
                branch: 21,
                mul_div: 0,
            }
        );
        assert_eq!(cost.eval(10).total(), 81);
        assert!(LinearCostBound::parse_csv("1,2,3").is_err());

        let src = r#"
            spec argmin_emit {
              input xs: Array<U64>[1..64]
              output idx: U64
              ensure idx < len(xs)
              ensure forall j in 0..len(xs): xs[idx] <= xs[j]
              tie smallest_index
              budget steps <= 20 * len(xs) + 50
            }
        "#;
        let checked = check_source(src, DEFAULTS).unwrap();
        let spec_term = checked.emit_wrela_spec_lean().unwrap();
        assert_eq!(
            spec_term,
            "(Wrela.Semantics.WrelaSpec.pureSpec 1 64 (Wrela.Semantics.PureTask.argmin Wrela.Semantics.TiePolicy.smallest) { maxStepsPerN := 20, maxStepsConst := 50 })"
        );

        let words = [0x00000513u32, 0x00008067u32];
        let challenge = checked.emit_challenge_lean(&words, &cost).unwrap();

        assert!(challenge.starts_with("import Wrela.Constitution.Bridge\n"));
        for def_name in CHALLENGE_DEF_NAMES {
            assert!(
                challenge.contains(&format!("def {def_name} :")),
                "missing def {def_name}"
            );
        }
        for thm_name in CHALLENGE_THEOREM_NAMES {
            assert!(
                challenge.contains(&format!("theorem {thm_name} :")),
                "missing theorem {thm_name}"
            );
        }
        assert!(challenge.contains("[0x00000513#32, 0x00008067#32]"));
        assert!(challenge.contains(
            "{ aluPerN := 4, aluConst := 8, memPerN := 1, memConst := 2, branchPerN := 2, branchConst := 1, mulDivPerN := 0, mulDivConst := 0 }"
        ));
        assert!(challenge.contains(&format!(
            "Wrela.Constitution.TotalCorrect {spec_term} candidateWords candidateCostBound"
        )));
        assert!(challenge.contains(&format!(
            "Wrela.Constitution.WithinBudget {spec_term} candidateCostBound"
        )));
        assert!(challenge.contains(&format!("Wrela.Constitution.NonVacuous {spec_term}")));

        // Reject empty and oversized programs
        assert!(matches!(
            checked.emit_challenge_lean(&[], &cost),
            Err(SpecError::InvalidProgram { .. })
        ));
        let too_big = vec![0x00000013u32; MAX_PROGRAM_WORDS + 1];
        assert!(matches!(
            checked.emit_challenge_lean(&too_big, &cost),
            Err(SpecError::InvalidProgram { .. })
        ));
    }

    #[test]
    fn lean_spec_emission_covers_all_pure_and_machine_variants() {
        let cases = [
            (
                LoweredSpec::Pure {
                    name: "p1".to_string(),
                    min_len: 1,
                    max_len: 1024,
                    task: PureTask::Argmin(TiePolicy::Any),
                    budget: BudgetSpec {
                        max_steps_per_n: 12,
                        max_steps_const: 20,
                    },
                },
                "(Wrela.Semantics.WrelaSpec.pureSpec 1 1024 (Wrela.Semantics.PureTask.argmin Wrela.Semantics.TiePolicy.any) { maxStepsPerN := 12, maxStepsConst := 20 })",
            ),
            (
                LoweredSpec::Pure {
                    name: "p2".to_string(),
                    min_len: 2,
                    max_len: 64,
                    task: PureTask::Argmax(TiePolicy::Largest),
                    budget: BudgetSpec {
                        max_steps_per_n: 10,
                        max_steps_const: 30,
                    },
                },
                "(Wrela.Semantics.WrelaSpec.pureSpec 2 64 (Wrela.Semantics.PureTask.argmax Wrela.Semantics.TiePolicy.largest) { maxStepsPerN := 10, maxStepsConst := 30 })",
            ),
            (
                LoweredSpec::Pure {
                    name: "p3".to_string(),
                    min_len: 1,
                    max_len: 128,
                    task: PureTask::Contains(CmpOp::Eq),
                    budget: BudgetSpec {
                        max_steps_per_n: 8,
                        max_steps_const: 16,
                    },
                },
                "(Wrela.Semantics.WrelaSpec.pureSpec 1 128 (Wrela.Semantics.PureTask.contains Wrela.Semantics.CmpOp.eq) { maxStepsPerN := 8, maxStepsConst := 16 })",
            ),
            (
                LoweredSpec::Pure {
                    name: "p4".to_string(),
                    min_len: 1,
                    max_len: 256,
                    task: PureTask::FirstIndex(CmpOp::Lt),
                    budget: BudgetSpec {
                        max_steps_per_n: 14,
                        max_steps_const: 24,
                    },
                },
                "(Wrela.Semantics.WrelaSpec.pureSpec 1 256 (Wrela.Semantics.PureTask.firstIndex Wrela.Semantics.CmpOp.lt) { maxStepsPerN := 14, maxStepsConst := 24 })",
            ),
            (
                LoweredSpec::Pure {
                    name: "p5".to_string(),
                    min_len: 4,
                    max_len: 512,
                    task: PureTask::CountPred(CmpOp::Ge),
                    budget: BudgetSpec {
                        max_steps_per_n: 11,
                        max_steps_const: 18,
                    },
                },
                "(Wrela.Semantics.WrelaSpec.pureSpec 4 512 (Wrela.Semantics.PureTask.countPred Wrela.Semantics.CmpOp.ge) { maxStepsPerN := 11, maxStepsConst := 18 })",
            ),
            (
                LoweredSpec::Pure {
                    name: "p6".to_string(),
                    min_len: 1,
                    max_len: 1024,
                    task: PureTask::SumMod64,
                    budget: BudgetSpec {
                        max_steps_per_n: 6,
                        max_steps_const: 12,
                    },
                },
                "(Wrela.Semantics.WrelaSpec.pureSpec 1 1024 Wrela.Semantics.PureTask.sumMod64 { maxStepsPerN := 6, maxStepsConst := 12 })",
            ),
            (
                LoweredSpec::Machine {
                    name: "m1".to_string(),
                    task: MachineTask::Seats { cap: 16 },
                    budget: BudgetSpec {
                        max_steps_per_n: 0,
                        max_steps_const: 256,
                    },
                },
                "(Wrela.Semantics.WrelaSpec.machineSpec (Wrela.Semantics.MachineTask.seats 16) { maxStepsPerN := 0, maxStepsConst := 256 })",
            ),
            (
                LoweredSpec::Machine {
                    name: "m2".to_string(),
                    task: MachineTask::Ledger { accounts: 8 },
                    budget: BudgetSpec {
                        max_steps_per_n: 0,
                        max_steps_const: 128,
                    },
                },
                "(Wrela.Semantics.WrelaSpec.machineSpec (Wrela.Semantics.MachineTask.ledger 8) { maxStepsPerN := 0, maxStepsConst := 128 })",
            ),
        ];

        for (spec, expected) in cases {
            assert_eq!(emit_wrela_spec_lean(&spec), expected);
        }
    }

    #[test]
    fn parser_precedence_escapes_and_additional_guards() {
        // Precedence: `*` binds tighter than `+`, `&&` tighter than `||`, `||` tighter than `<->`
        let src = r#"
            spec prec {
              input a: U64
              input b: U64
              input c: U64
              output flag: Bool
              ensure flag <-> a + b * c == 10 || a == 1 && b == 2
            }
        "#;
        let checked = check_source(src, DEFAULTS).expect("precedence spec should parse and check");
        assert!(
            checked
                .canonical_behavior
                .contains("(flag <-> (((a + (b * c)) == 10) || ((a == 1) && (b == 2))))"),
            "unexpected canonical expr: {}",
            checked.canonical_behavior
        );

        // Chained comparisons are rejected per GRAMMAR.md
        let chained = "spec bad { input a: U64 input b: U64 output y: U64 ensure a < b < y }";
        assert!(matches!(
            check_source(chained, DEFAULTS),
            Err(SpecError::Parse { .. })
        ));

        // Dead body inside guaranteed non-empty forall over array length is rejected
        let dead_forall = r#"
            spec dead_fa {
              input xs: Array<U64>[1..16]
              output y: U64
              ensure forall j in 0..len(xs): xs[j] < 0
            }
        "#;
        assert!(matches!(
            check_source(dead_forall, DEFAULTS),
            Err(SpecError::DeadGuard { .. })
        ));

        // Deploy target mismatch rejected
        let bad_deploy = r#"
            spec real_name {
              input xs: Array<U64>[1..16]
              output y: U64
              ensure y == sum(xs)
            }
            deploy wrong_name {
              budget steps <= 100
            }
        "#;
        assert!(matches!(
            check_source(bad_deploy, DEFAULTS),
            Err(SpecError::UnboundIdent { ref name, .. }) if name == "wrong_name"
        ));

        // Invalid string escape and unterminated string rejected
        let bad_esc = r#"spec s { label "\q" input x: U64 output y: U64 ensure y == x }"#;
        assert!(matches!(
            check_source(bad_esc, DEFAULTS),
            Err(SpecError::Lex { kind: LexErrorKind::InvalidEscape, .. })
        ));

        let unterm = "spec s { label \"unterminated\n input x: U64 output y: U64 ensure y == x }";
        assert!(matches!(
            check_source(unterm, DEFAULTS),
            Err(SpecError::Lex { kind: LexErrorKind::UnterminatedString, .. })
        ));

        // Machine deploy block edit preserves BehaviorId and changes DeployId
        let m1 = r#"
            machine seat_m {
              param cap: U64 = 16
              state durable taken: Bitset<16> = 0
              on reserve() -> Result<U64, Reject> {
                pick s in 0..cap where !bit(taken, s) tie smallest
                next taken = set_bit(taken, s)
                reply ok(s)
              }
              on release(seat: U64) -> Result<Unit, Reject> {
                require seat < cap
                require bit(taken, seat)
                next taken = clear_bit(taken, seat)
                reply ok(())
              }
            }
            deploy seat_m { budget steps <= 200 }
        "#;
        let m2 = m1.replace("budget steps <= 200", "budget steps <= 400");
        let m3 = m1.replace("param cap: U64 = 16", "param cap: U64 = 12");
        let c1 = check_source(m1, DEFAULTS).unwrap();
        let c2 = check_source(&m2, DEFAULTS).unwrap();
        let c3 = check_source(&m3, DEFAULTS).unwrap();
        assert_eq!(c1.behavior_id, c2.behavior_id);
        assert_ne!(c1.deploy_id, c2.deploy_id);
        assert_ne!(c1.behavior_id, c3.behavior_id);
        assert_ne!(c1.deploy_id, c3.deploy_id);
    }

    // -----------------------------------------------------------------------
    // Security & soundness regression tests (C3, C4, H4, H5, M4 + real specs)
    // -----------------------------------------------------------------------

    #[test]
    fn real_repo_specs_all_check_and_lower_cleanly() {
        let seats = check_source(include_str!("../../../specs/seats.wrela"), DEFAULTS)
            .expect("specs/seats.wrela must check");
        assert_eq!(
            seats.lowered,
            Some(LoweredSpec::Machine {
                name: "seats".to_string(),
                task: MachineTask::Seats { cap: 64 },
                budget: BudgetSpec {
                    max_steps_per_n: 0,
                    max_steps_const: 128,
                },
            })
        );

        let ledger = check_source(include_str!("../../../specs/ledger.wrela"), DEFAULTS)
            .expect("specs/ledger.wrela must check");
        assert_eq!(
            ledger.lowered,
            Some(LoweredSpec::Machine {
                name: "ledger".to_string(),
                task: MachineTask::Ledger { accounts: 4 },
                budget: BudgetSpec {
                    max_steps_per_n: 0,
                    max_steps_const: 128,
                },
            })
        );

        let argmin = check_source(include_str!("../../../specs/search_argmin.wrela"), DEFAULTS)
            .expect("specs/search_argmin.wrela must check");
        assert_eq!(
            argmin.lowered,
            Some(LoweredSpec::Pure {
                name: "search_argmin".to_string(),
                min_len: 1,
                max_len: 1024,
                task: PureTask::Argmin(TiePolicy::Smallest),
                budget: BudgetSpec {
                    max_steps_per_n: 10,
                    max_steps_const: 10,
                },
            })
        );

        let argmax = check_source(include_str!("../../../specs/search_argmax.wrela"), DEFAULTS)
            .expect("specs/search_argmax.wrela must check");
        assert_eq!(
            argmax.lowered,
            Some(LoweredSpec::Pure {
                name: "search_argmax".to_string(),
                min_len: 1,
                max_len: 1024,
                task: PureTask::Argmax(TiePolicy::Smallest),
                budget: BudgetSpec {
                    max_steps_per_n: 10,
                    max_steps_const: 10,
                },
            })
        );

        let contains = check_source(include_str!("../../../specs/array_contains.wrela"), DEFAULTS)
            .expect("specs/array_contains.wrela must check");
        assert_eq!(
            contains.lowered,
            Some(LoweredSpec::Pure {
                name: "array_contains".to_string(),
                min_len: 1,
                max_len: 1024,
                task: PureTask::Contains(CmpOp::Eq),
                budget: BudgetSpec {
                    max_steps_per_n: 10,
                    max_steps_const: 10,
                },
            })
        );
    }

    #[test]
    fn c3_ledger_rejects_missing_guards_swapped_abi_and_extra_clauses() {
        // Missing `src != dst`
        let no_distinct = r#"
            machine l1 {
              param accounts: U64 = 4
              state durable bal: Array<U64>[4]
              on transfer(src: U64, dst: U64, amt: U64) -> Result<Unit, Reject> {
                require src < accounts
                require dst < accounts
                require amt <= bal[src]
                require bal[dst] + amt >= bal[dst]
                next bal[src] = bal[src] - amt
                next bal[dst] = bal[dst] + amt
                reply ok(())
              }
            }
        "#;
        assert_eq!(check_source(no_distinct, DEFAULTS).unwrap().lowered, None);

        // Missing overflow guard
        let no_overflow = r#"
            machine l2 {
              param accounts: U64 = 4
              state durable bal: Array<U64>[4]
              on transfer(src: U64, dst: U64, amt: U64) -> Result<Unit, Reject> {
                require src < accounts
                require dst < accounts
                require src != dst
                require amt <= bal[src]
                next bal[src] = bal[src] - amt
                next bal[dst] = bal[dst] + amt
                reply ok(())
              }
            }
        "#;
        assert_eq!(check_source(no_overflow, DEFAULTS).unwrap().lowered, None);

        // Swapped ABI parameter order `(dst, src, amt)`
        let swapped_abi = r#"
            machine l3 {
              param accounts: U64 = 4
              state durable bal: Array<U64>[4]
              on transfer(dst: U64, src: U64, amt: U64) -> Result<Unit, Reject> {
                require src < accounts
                require dst < accounts
                require src != dst
                require amt <= bal[src]
                require bal[dst] + amt >= bal[dst]
                next bal[src] = bal[src] - amt
                next bal[dst] = bal[dst] + amt
                reply ok(())
              }
            }
        "#;
        assert_eq!(check_source(swapped_abi, DEFAULTS).unwrap().lowered, None);

        // Extra unrecognized `require` guard
        let extra_req = r#"
            machine l4 {
              param accounts: U64 = 4
              state durable bal: Array<U64>[4]
              on transfer(src: U64, dst: U64, amt: U64) -> Result<Unit, Reject> {
                require src < accounts
                require dst < accounts
                require src != dst
                require amt <= bal[src]
                require bal[dst] + amt >= bal[dst]
                require amt <= 100
                next bal[src] = bal[src] - amt
                next bal[dst] = bal[dst] + amt
                reply ok(())
              }
            }
        "#;
        assert_eq!(check_source(extra_req, DEFAULTS).unwrap().lowered, None);

        // Extra `next` update
        let extra_next = r#"
            machine l5 {
              param accounts: U64 = 4
              state durable bal: Array<U64>[4]
              on transfer(src: U64, dst: U64, amt: U64) -> Result<Unit, Reject> {
                require src < accounts
                require dst < accounts
                require src != dst
                require amt <= bal[src]
                require bal[dst] + amt >= bal[dst]
                next bal[src] = bal[src] - amt
                next bal[dst] = bal[dst] + amt
                next bal[0] = 0
                reply ok(())
              }
            }
        "#;
        assert_eq!(check_source(extra_next, DEFAULTS).unwrap().lowered, None);

        // Non-trivial extra invariant
        let extra_inv = r#"
            machine l6 {
              param accounts: U64 = 4
              state durable bal: Array<U64>[4]
              invariant bal[0] >= 10
              on transfer(src: U64, dst: U64, amt: U64) -> Result<Unit, Reject> {
                require src < accounts
                require dst < accounts
                require src != dst
                require amt <= bal[src]
                require bal[dst] + amt >= bal[dst]
                next bal[src] = bal[src] - amt
                next bal[dst] = bal[dst] + amt
                reply ok(())
              }
            }
        "#;
        assert_eq!(check_source(extra_inv, DEFAULTS).unwrap().lowered, None);

        // Ephemeral state must not lower
        let ephemeral = r#"
            machine l7 {
              param accounts: U64 = 4
              state ephemeral bal: Array<U64>[4]
              on transfer(src: U64, dst: U64, amt: U64) -> Result<Unit, Reject> {
                require src < accounts
                require dst < accounts
                require src != dst
                require amt <= bal[src]
                require bal[dst] + amt >= bal[dst]
                next bal[src] = bal[src] - amt
                next bal[dst] = bal[dst] + amt
                reply ok(())
              }
            }
        "#;
        assert_eq!(check_source(ephemeral, DEFAULTS).unwrap().lowered, None);

        // Alternate valid overflow guards (`bal[dst] <= bal[dst] + amt` and `amt + bal[dst] >= amt`)
        let alt_ov = r#"
            machine l_ok {
              param accounts: U64 = 4
              state durable bal: Array<U64>[4]
              on transfer(src: U64, dst: U64, amt: U64) -> Result<Unit, Reject> {
                require src < accounts
                require dst < accounts
                require dst != src
                require bal[src] >= amt
                require bal[dst] <= amt + bal[dst]
                next bal[src] = bal[src] - amt
                next bal[dst] = amt + bal[dst]
                reply ok(())
              }
            }
        "#;
        assert!(matches!(
            check_source(alt_ov, DEFAULTS).unwrap().lowered,
            Some(LoweredSpec::Machine {
                task: MachineTask::Ledger { accounts: 4 },
                ..
            })
        ));
    }

    #[test]
    fn c4_seats_rejects_wrong_tie_extra_require_extra_invariant_and_nonzero_init() {
        let base_seats = |tie: &str, extra_inv: &str, extra_res_req: &str, extra_rel_req: &str, init: &str, dur: &str| {
            format!(
                r#"
                machine s_test {{
                  param cap: U64 = 16
                  state {dur} taken: Bitset<16> {init}
                  {extra_inv}
                  on reserve() -> Result<U64, Reject> {{
                    {extra_res_req}
                    pick s in 0..cap where !bit(taken, s) {tie}
                    next taken = set_bit(taken, s)
                    reply ok(s)
                  }}
                  on release(seat: U64) -> Result<Unit, Reject> {{
                    require seat < cap
                    require bit(taken, seat)
                    {extra_rel_req}
                    next taken = clear_bit(taken, seat)
                    reply ok(())
                  }}
                }}
                "#
            )
        };

        // Tie largest, tie any, and omitted tie must NOT lower to MachineTask::Seats!
        for bad_tie in ["tie largest", "tie any", ""] {
            let src = base_seats(bad_tie, "", "", "", "= 0", "durable");
            assert_eq!(
                check_source(&src, DEFAULTS).unwrap().lowered,
                None,
                "tie `{bad_tie}` must not lower to Seats"
            );
        }

        // Extra unrecognized require on reserve or release
        let extra_res = base_seats("tie smallest", "", "require popcount(taken) < 4", "", "= 0", "durable");
        assert_eq!(check_source(&extra_res, DEFAULTS).unwrap().lowered, None);

        let extra_rel = base_seats("tie smallest", "", "", "require seat != 0", "= 0", "durable");
        assert_eq!(check_source(&extra_rel, DEFAULTS).unwrap().lowered, None);

        // Extra unrecognized invariant
        let extra_inv = base_seats("tie smallest", "invariant popcount(taken) <= 4", "", "", "= 0", "durable");
        assert_eq!(check_source(&extra_inv, DEFAULTS).unwrap().lowered, None);

        // Non-zero init and ephemeral state
        let nonzero_init = base_seats("tie smallest", "", "", "", "= 1", "durable");
        assert_eq!(check_source(&nonzero_init, DEFAULTS).unwrap().lowered, None);

        let eph = base_seats("tie smallest", "", "", "", "= 0", "ephemeral");
        assert_eq!(check_source(&eph, DEFAULTS).unwrap().lowered, None);

        // Exact optional `require exists s in 0..cap: !bit(taken, s)` IS still accepted
        let with_exists_req = base_seats(
            "tie smallest",
            "invariant popcount(taken) <= cap",
            "require exists x in 0..cap: !bit(taken, x)",
            "",
            "= 0",
            "durable",
        );
        assert!(matches!(
            check_source(&with_exists_req, DEFAULTS).unwrap().lowered,
            Some(LoweredSpec::Machine {
                task: MachineTask::Seats { cap: 16 },
                ..
            })
        ));
    }

    #[test]
    fn h4_and_h5_first_index_and_argmin_argmax_soundness_regressions() {
        // H5: argmin with `xs[idx] > xs[j]` on prefix must NOT lower
        let bad_argmin_gt = r#"
            spec bad_argmin {
              input xs: Array<U64>[1..16]
              output idx: U64
              ensure idx < len(xs)
              ensure forall j in 0..len(xs): xs[idx] <= xs[j]
              ensure forall j in 0..idx: xs[idx] > xs[j]
            }
        "#;
        assert_eq!(check_source(bad_argmin_gt, DEFAULTS).unwrap().lowered, None);

        // H5: argmax with `xs[idx] < xs[j]` on prefix must NOT lower
        let bad_argmax_lt = r#"
            spec bad_argmax {
              input xs: Array<U64>[1..16]
              output idx: U64
              ensure idx < len(xs)
              ensure forall j in 0..len(xs): xs[j] <= xs[idx]
              ensure forall j in 0..idx: xs[idx] < xs[j]
            }
        "#;
        assert_eq!(check_source(bad_argmax_lt, DEFAULTS).unwrap().lowered, None);

        // H5: conflicting inferred ties (both smallest AND largest) must NOT lower
        let conflicting_tie = r#"
            spec bad_tie {
              input xs: Array<U64>[1..16]
              output idx: U64
              ensure idx < len(xs)
              ensure forall j in 0..len(xs): xs[idx] <= xs[j]
              ensure forall j in 0..idx: xs[idx] < xs[j]
              ensure forall j in idx + 1..len(xs): xs[idx] < xs[j]
            }
        "#;
        assert_eq!(check_source(conflicting_tie, DEFAULTS).unwrap().lowered, None);

        // H4: Form B firstIndex WITHOUT `out <= len(arr)` and only one-sided `<->` must NOT lower
        let no_le_bound = r#"
            spec bad_first_unbound {
              input xs: Array<U64>[1..16]
              input target: U64
              output pos: U64
              ensure pos < len(xs) <-> exists j in 0..len(xs): xs[j] == target
              ensure pos < len(xs) -> xs[pos] == target
              ensure forall j in 0..pos: xs[j] != target
            }
        "#;
        assert_eq!(check_source(no_le_bound, DEFAULTS).unwrap().lowered, None);

        // H4: Form B firstIndex WITHOUT `out <= len(arr)` WITH BOTH `<->` links DOES lower
        let both_iff_bound = r#"
            spec ok_first_both_iff {
              input xs: Array<U64>[1..16]
              input target: U64
              output pos: U64
              ensure pos < len(xs) <-> exists j in 0..len(xs): xs[j] == target
              ensure pos == len(xs) <-> forall j in 0..len(xs): xs[j] != target
              ensure pos < len(xs) -> xs[pos] == target
              ensure forall j in 0..pos: xs[j] != target
            }
        "#;
        assert!(matches!(
            check_source(both_iff_bound, DEFAULTS).unwrap().lowered,
            Some(LoweredSpec::Pure {
                task: PureTask::FirstIndex(CmpOp::Eq),
                ..
            })
        ));

        // H4: conflicting prefix_op clauses in firstIndex must NOT lower
        let conflicting_prefix = r#"
            spec bad_first_prefix {
              input xs: Array<U64>[1..16]
              input target: U64
              output pos: U64
              ensure pos <= len(xs)
              ensure pos < len(xs) <-> exists j in 0..len(xs): xs[j] == target
              ensure pos < len(xs) -> xs[pos] == target
              ensure forall j in 0..pos: xs[j] < target
              ensure forall j in 0..pos: xs[j] != target
            }
        "#;
        assert_eq!(check_source(conflicting_prefix, DEFAULTS).unwrap().lowered, None);
    }

    #[test]
    fn m4_rejects_vacuous_exists_implication_and_duplicate_deploy() {
        let vacuous_exists = r#"
            spec vac_ex {
              input xs: Array<U64>[1..10]
              output y: U64
              ensure exists j in 0..len(xs): xs[j] >= 0
            }
        "#;
        assert!(matches!(
            check_source(vacuous_exists, DEFAULTS),
            Err(SpecError::VacuousSpec { .. })
        ));

        let vacuous_implies = r#"
            spec vac_imp {
              input x: U64
              output y: U64
              ensure y == 0 -> y == 0
            }
        "#;
        assert!(matches!(
            check_source(vacuous_implies, DEFAULTS),
            Err(SpecError::VacuousSpec { .. })
        ));

        let vacuous_iff = r#"
            spec vac_iff {
              input x: U64
              output y: U64
              ensure y == x <-> y == x
            }
        "#;
        assert!(matches!(
            check_source(vacuous_iff, DEFAULTS),
            Err(SpecError::VacuousSpec { .. })
        ));

        let dup_deploy = r#"
            spec s_dup_dep {
              input xs: Array<U64>[1..10]
              output y: U64
              ensure y == sum(xs)
            }
            deploy s_dup_dep {
              budget steps <= 10 * len(xs) + 10
            }
            deploy s_dup_dep {
              budget steps <= 20 * len(xs) + 20
            }
        "#;
        assert!(matches!(
            check_source(dup_deploy, DEFAULTS),
            Err(SpecError::Parse { .. })
        ));
    }

    #[test]
    fn m6_or_disjunction_tautology_and_u64_max_bounds() {
        // Non-tautological disjunctions MUST be accepted (no longer falsely rejected via cmp_contradicts).
        for ok_expr in [
            "y == x || y < x",
            "y == x || y > x",
            "y < x || y > x",
            "!(y < x || y > x)",
            "!(y == x || y < x)",
            "x == y || y > x",
        ] {
            let src = format!(
                "spec ok_disj {{ input x: U64 output y: U64 ensure {ok_expr} }}"
            );
            assert!(
                check_source(&src, DEFAULTS).is_ok(),
                "expected valid spec for `{ok_expr}`, got {:?}",
                check_source(&src, DEFAULTS)
            );
        }

        // Exhaustive comparison disjunctions and u64::MAX tautologies MUST be rejected as VacuousSpec.
        for vacuous_expr in [
            "y <= 18446744073709551615",
            "18446744073709551615 >= y",
            "y + 0 <= 18446744073709551615",
            "y <= x || y >= x",
            "y == x || y != x",
            "y < x || y >= x",
            "y <= x || y > x",
            "y <= x || y != x",
            "y >= x || y != x",
            "y <= x || x <= y",
            "!(y == x) || y == x",
        ] {
            let src = format!(
                "spec vac_disj {{ input x: U64 output y: U64 ensure {vacuous_expr} }}"
            );
            assert!(
                matches!(check_source(&src, DEFAULTS), Err(SpecError::VacuousSpec { .. })),
                "expected VacuousSpec for `{vacuous_expr}`, got {:?}",
                check_source(&src, DEFAULTS)
            );
        }

        // Impossible u64::MAX bounds (including non-Var LHS/RHS) MUST be rejected as DeadGuard.
        for dead_expr in [
            "y + 0 > 18446744073709551615",
            "18446744073709551615 < y + 0",
            "y > 18446744073709551615",
            "18446744073709551615 < y",
        ] {
            let src = format!(
                "spec dead_max {{ input x: U64 output y: U64 ensure {dead_expr} }}"
            );
            assert!(
                matches!(check_source(&src, DEFAULTS), Err(SpecError::DeadGuard { .. })),
                "expected DeadGuard for `{dead_expr}`, got {:?}",
                check_source(&src, DEFAULTS)
            );
        }
    }

    #[test]
    fn stage3_hardening_budgets_seats_ledger_ascii_strings_deploy_norm_and_audit() {
        // 1. Reject impossible zero budgets (`budget steps <= 0` and `0 * len(xs) + 0`).
        for bad_budget in ["budget steps <= 0", "budget steps <= 0 * len(xs) + 0"] {
            let src = format!(
                "spec zero_b {{\n  input xs: Array<U64>[1..16]\n  output y: U64\n  ensure y == sum(xs)\n  {bad_budget}\n}}\n"
            );
            assert!(
                matches!(check_source(&src, DEFAULTS), Err(SpecError::InvalidDomain { .. })),
                "expected InvalidDomain for `{bad_budget}`"
            );
        }

        // 2. Reject dual inline budget + deploy block targeting the same spec or machine.
        let dual_pure = r#"
            spec dual_p {
              input xs: Array<U64>[1..16]
              output y: U64
              ensure y == sum(xs)
              budget steps <= 10 * len(xs) + 10
            }
            deploy dual_p {
              budget steps <= 20 * len(xs) + 20
            }
        "#;
        assert!(matches!(
            check_source(dual_pure, DEFAULTS),
            Err(SpecError::Parse { ref message, .. }) if message.contains("both an inline 'budget'")
        ));

        let dual_machine = r#"
            machine dual_m {
              param cap: U64 = 8
              state durable taken: Bitset<8> = 0
              on reserve() -> Result<U64, Reject> {
                pick s in 0..cap where !bit(taken, s) tie smallest
                next taken = set_bit(taken, s)
                reply ok(s)
              }
              on release(s: U64) -> Result<Unit, Reject> {
                require s < cap
                require bit(taken, s)
                next taken = clear_bit(taken, s)
                reply ok(())
              }
              budget steps <= 64
            }
            deploy dual_m {
              budget steps <= 128
            }
        "#;
        assert!(matches!(
            check_source(dual_machine, DEFAULTS),
            Err(SpecError::Parse { ref message, .. }) if message.contains("both an inline 'budget'")
        ));

        // 3. Seats with `cap < Bitset<N>` must NOT lower (do not silently tighten machineDomain).
        let seats_narrow_cap = r#"
            machine seats_narrow {
              param cap: U64 = 12
              state durable taken: Bitset<16> = 0
              on reserve() -> Result<U64, Reject> {
                pick s in 0..cap where !bit(taken, s) tie smallest
                next taken = set_bit(taken, s)
                reply ok(s)
              }
              on release(s: U64) -> Result<Unit, Reject> {
                require s < cap
                require bit(taken, s)
                next taken = clear_bit(taken, s)
                reply ok(())
              }
            }
        "#;
        assert_eq!(
            check_source(seats_narrow_cap, DEFAULTS).unwrap().lowered,
            None,
            "seats with cap < bitset width must not lower to MachineTask::Seats"
        );

        // 4. Reversed seats handler order (release first, reserve second) must NOT lower.
        let seats_reversed = r#"
            machine seats_rev {
              param cap: U64 = 16
              state durable taken: Bitset<16> = 0
              on release(s: U64) -> Result<Unit, Reject> {
                require s < cap
                require bit(taken, s)
                next taken = clear_bit(taken, s)
                reply ok(())
              }
              on reserve() -> Result<U64, Reject> {
                pick s in 0..cap where !bit(taken, s) tie smallest
                next taken = set_bit(taken, s)
                reply ok(s)
              }
            }
        "#;
        assert_eq!(
            check_source(seats_reversed, DEFAULTS).unwrap().lowered,
            None,
            "reversed seats handler order must not lower"
        );

        // 5. `reply` before `next`/`require` in seats (reserve & release) and ledger must NOT lower.
        let seats_early_reply_res = r#"
            machine s_early_res {
              param cap: U64 = 16
              state durable taken: Bitset<16> = 0
              on reserve() -> Result<U64, Reject> {
                pick s in 0..cap where !bit(taken, s) tie smallest
                reply ok(s)
                next taken = set_bit(taken, s)
              }
              on release(s: U64) -> Result<Unit, Reject> {
                require s < cap
                require bit(taken, s)
                next taken = clear_bit(taken, s)
                reply ok(())
              }
            }
        "#;
        assert_eq!(
            check_source(seats_early_reply_res, DEFAULTS).unwrap().lowered,
            None
        );

        let seats_early_reply_rel = r#"
            machine s_early_rel {
              param cap: U64 = 16
              state durable taken: Bitset<16> = 0
              on reserve() -> Result<U64, Reject> {
                pick s in 0..cap where !bit(taken, s) tie smallest
                next taken = set_bit(taken, s)
                reply ok(s)
              }
              on release(s: U64) -> Result<Unit, Reject> {
                require s < cap
                next taken = clear_bit(taken, s)
                reply ok(())
                require bit(taken, s)
              }
            }
        "#;
        assert_eq!(
            check_source(seats_early_reply_rel, DEFAULTS).unwrap().lowered,
            None
        );

        let ledger_early_reply = r#"
            machine l_early {
              param accounts: U64 = 4
              state durable bal: Array<U64>[4]
              on transfer(src: U64, dst: U64, amt: U64) -> Result<Unit, Reject> {
                require src < accounts
                require dst < accounts
                require src != dst
                require amt <= bal[src]
                require bal[dst] + amt >= bal[dst]
                next bal[src] = bal[src] - amt
                reply ok(())
                next bal[dst] = bal[dst] + amt
              }
            }
        "#;
        assert_eq!(
            check_source(ledger_early_reply, DEFAULTS).unwrap().lowered,
            None
        );

        // 6. Non-ASCII UTF-8 inside string literals rejected with NonAsciiByte, while UTF-8 comments stay allowed.
        let non_ascii_str = "spec s {\n  label \"café\"\n  input x: U64\n  output y: U64\n  ensure y == x\n}\n";
        assert!(matches!(
            check_source(non_ascii_str, DEFAULTS),
            Err(SpecError::Lex {
                kind: LexErrorKind::NonAsciiByte,
                ..
            })
        ));
        let utf8_comment_ok = "# λ ∀ ∃ café\n// another UTF-8 comment: ✓\nspec s {\n  label \"pure ASCII\"\n  input x: U64\n  output y: U64\n  ensure y == x\n}\n";
        assert!(check_source(utf8_comment_ok, DEFAULTS).is_ok());

        // 7. `canonicalize_deploy` normalizes `0 * len(xs) + 100` == `100` and omitted == explicit default.
        let b_zero_slope = r#"
            spec norm_demo {
              input xs: Array<U64>[1..16]
              output y: U64
              ensure y == sum(xs)
              budget steps <= 0 * len(xs) + 100
            }
        "#;
        let b_const_only = r#"
            spec norm_demo {
              input xs: Array<U64>[1..16]
              output y: U64
              ensure y == sum(xs)
              budget steps <= 100
            }
        "#;
        let c_zs = check_source(b_zero_slope, DEFAULTS).unwrap();
        let c_co = check_source(b_const_only, DEFAULTS).unwrap();
        assert_eq!(c_zs.canonical_deploy, "budget steps <= 100\n");
        assert_eq!(c_co.canonical_deploy, "budget steps <= 100\n");
        assert_eq!(c_zs.deploy_id, c_co.deploy_id);
        assert_eq!(c_zs.behavior_id, c_co.behavior_id);

        let b_omitted = r#"
            spec norm_def {
              input xs: Array<U64>[1..16]
              output y: U64
              ensure y == sum(xs)
            }
        "#;
        let b_explicit_def = r#"
            spec norm_def {
              input xs: Array<U64>[1..16]
              output y: U64
              ensure y == sum(xs)
              budget steps <= 64 * len(xs) + 256
            }
        "#;
        let c_om = check_source(b_omitted, DEFAULTS).unwrap();
        let c_ex = check_source(b_explicit_def, DEFAULTS).unwrap();
        assert_eq!(c_om.deploy_id, c_ex.deploy_id);

        // 8. Accurate `english_audit` on unlowered specs, `SumMod64`, and ephemeral machines.
        let unlowered = check_source(
            "spec custom_add { input x: U64 output y: U64 ensure y == x + 1 }",
            DEFAULTS,
        )
        .unwrap();
        assert_eq!(unlowered.lowered, None);
        assert!(!unlowered.english_audit.contains("non-vacuity verified"));
        assert!(unlowered.english_audit.contains(
            "syntactic dead-guard checks passed (unlowered spec; formal Lean non-vacuity not generated)"
        ));

        let sum_spec = check_source(
            "spec s_wrap { input xs: Array<U64>[1..16] output y: U64 ensure y == sum(xs) }",
            DEFAULTS,
        )
        .unwrap();
        assert!(sum_spec.english_audit.contains("non-vacuity verified"));
        assert!(
            !sum_spec.english_audit.contains("no silent overflow"),
            "SumMod64 audit must not claim 'no silent overflow': {}",
            sum_spec.english_audit
        );

        let eph_machine = check_source(
            r#"
            machine eph_only {
              state ephemeral counter: U64 = 0
              on bump(v: U64) -> Result<Unit, Reject> {
                require v < 100
                next counter = v
                reply ok(())
              }
            }
            "#,
            DEFAULTS,
        )
        .unwrap();
        assert!(!eph_machine.english_audit.contains("durable state on acknowledgment"));
        assert!(!eph_machine.english_audit.contains("non-vacuity verified"));
        assert!(eph_machine.english_audit.contains(
            "syntactic dead-guard checks passed (unlowered spec; formal Lean non-vacuity not generated)"
        ));
    }

    #[test]
    fn canonicalize_deploy_preserves_array_ident_for_multi_array_specs() {
        let two_arr_a = r#"
            spec two_arr_sum {
              input a: Array<U64>[1..16]
              input b: Array<U64>[1..32]
              output y: U64
              ensure y == sum(a) + sum(b)
              budget steps <= 5 * len(a) + 10
            }
        "#;
        let two_arr_b = r#"
            spec two_arr_sum {
              input a: Array<U64>[1..16]
              input b: Array<U64>[1..32]
              output y: U64
              ensure y == sum(a) + sum(b)
              budget steps <= 5 * len(b) + 10
            }
        "#;
        let two_arr_zero_a = r#"
            spec two_arr_sum {
              input a: Array<U64>[1..16]
              input b: Array<U64>[1..32]
              output y: U64
              ensure y == sum(a) + sum(b)
              budget steps <= 0 * len(a) + 10
            }
        "#;
        let two_arr_const = r#"
            spec two_arr_sum {
              input a: Array<U64>[1..16]
              input b: Array<U64>[1..32]
              output y: U64
              ensure y == sum(a) + sum(b)
              budget steps <= 10
            }
        "#;
        let single_arr = r#"
            spec one_arr_sum {
              input a: Array<U64>[1..16]
              output y: U64
              ensure y == sum(a)
              budget steps <= 5 * len(a) + 10
            }
        "#;

        let ca = check_source(two_arr_a, DEFAULTS).unwrap();
        let cb = check_source(two_arr_b, DEFAULTS).unwrap();
        let cz = check_source(two_arr_zero_a, DEFAULTS).unwrap();
        let cc = check_source(two_arr_const, DEFAULTS).unwrap();
        let cs = check_source(single_arr, DEFAULTS).unwrap();

        assert_eq!(ca.behavior_id, cb.behavior_id);
        assert_eq!(ca.canonical_deploy, "budget steps <= 5*len(a)+10\n");
        assert_eq!(cb.canonical_deploy, "budget steps <= 5*len(b)+10\n");
        assert_ne!(
            ca.deploy_id, cb.deploy_id,
            "multi-array budgets 5*len(a)+10 and 5*len(b)+10 must have distinct DeployIds"
        );

        assert_eq!(cz.canonical_deploy, "budget steps <= 10\n");
        assert_eq!(cc.canonical_deploy, "budget steps <= 10\n");
        assert_eq!(cz.deploy_id, cc.deploy_id);

        assert_eq!(cs.canonical_deploy, "budget steps <= 5*n+10\n");
    }
}
