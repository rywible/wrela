use std::fs;
use std::path::PathBuf;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use wrela_spec::{
    AuditZoom, CostBound, LoweredSpec, SpecError, check_file_on_disk, check_source,
    check_source_with_dir,
};

const DEFAULTS: &[u8] = include_bytes!("../../../wrela/defaults.wrela");

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "wrela_s1_hardening_{tag}_{}_{}",
        std::process::id(),
        nanos
    ));
    fs::create_dir_all(&dir).unwrap();
    dir
}

// ===========================================================================
// §2.2: Non-zero state initializers & bare `public` v2 preservation
// ===========================================================================

#[test]
fn nonzero_state_init_and_bare_public_base_preservation() {
    // 1. Non-zero state initializers MUST be evaluated into `init_words`, never zeroed!
    let src = r#"
        param INIT_CAP : U64 = 99
        struct Pair { a : U64, b : U64 }
        machine m {
          state durable count : U64 = 42
          state durable active : Bool = true
          state durable pair : Pair = Pair { a: 7, b: 9 }
          state durable arr : Array<U64>[3] = [10, 20, 30]
          state durable cap : U64 = INIT_CAP

          on bump() -> Result<U64, Reject> {
            next count = count + 1
            reply ok(count)
          }
        }
    "#;
    let checked = check_source(src, DEFAULTS).unwrap();
    let fields = checked.state_fields();
    let find_field = |name: &str| fields.iter().find(|f| f.name == name).unwrap();

    assert!(find_field("count").has_explicit_init);
    assert_eq!(find_field("count").init_words, vec![42]);

    assert!(find_field("active").has_explicit_init);
    assert_eq!(find_field("active").init_words, vec![1]);

    assert!(find_field("pair").has_explicit_init);
    assert_eq!(find_field("pair").init_words, vec![7, 9]);

    assert!(find_field("arr").has_explicit_init);
    assert_eq!(find_field("arr").init_words, vec![10, 20, 30]);

    assert!(find_field("cap").has_explicit_init);
    assert_eq!(find_field("cap").init_words, vec![99]);

    // 2. Bare `public` on a pure v2 spec MUST NOT flip it into a hollow v3 stub!
    let base_pure_pub = r#"
        spec inc_pub {
          input x : U64 public
          output y : U64 public
          require x < 100
          ensure y == x + 1
        }
    "#;
    let cp = check_source(base_pure_pub, DEFAULTS).unwrap();
    assert!(
        !cp.spec_meta.has_extended_behavior,
        "bare `public` on v2 pure spec must not flip into v3 behavior"
    );
    let LoweredSpec::Pure(ref lp) = cp.lowered else {
        panic!("expected lowered v2 Pure");
    };
    assert!(
        !lp.requires.is_empty() && !lp.ensures.is_empty(),
        "v2 pure spec with bare `public` must keep lowered requires/ensures intact"
    );
    let dummy_cost = CostBound::from_linear(1, 16, 0, 0, 0, 0, 0, 0);
    assert!(cp.emit_challenge_lean(&[0x0000_8067], &dummy_cost).is_ok());

    // 3. Bare `public` on a v2 machine MUST NOT wipe invariants or handlers!
    let base_mach_pub = r#"
        machine ctr_pub {
          state durable bal : U64 public = 0
          invariant bal <= 1000
          on add(x : U64 public) -> Result<U64, Reject> {
            require x <= 100
            require bal + x <= 1000
            next bal = bal + x
            reply ok(bal + x)
          }
        }
    "#;
    let cm = check_source(base_mach_pub, DEFAULTS).unwrap();
    assert!(!cm.spec_meta.has_extended_behavior);
    let LoweredSpec::Machine(ref lm) = cm.lowered else {
        panic!("expected lowered v2 Machine");
    };
    assert_eq!(lm.invariants.len(), 1);
    assert_eq!(lm.handlers.len(), 1);
}

// ===========================================================================
// §3.1: Real extended Expression Typechecking, Name Resolution & Cycles
// ===========================================================================

#[test]
fn section_3_1_typechecking_name_resolution_and_cycles() {
    // 1. Undeclared variables & nonexistent enum/struct/field
    for bad in [
        "spec s { input x : U64 output y : U64 require undeclared_garbage == 1 ensure y == x }",
        "spec s { input x : U64 output y : U64 ensure y == NonexistentEnum::Bogus(false) }",
        "spec s { input x : U64 output y : U64 ensure y == Ghost { a: 1 } }",
        "struct Pt { x : U64 } spec s { input p : Pt output y : U64 ensure y == p.missing }",
        "enum Color { Red, Blue } spec s { input c : Color output y : Bool ensure y == (c == Color::Green) }",
        "struct Pt { x : U64, y : U64 } spec s { input a : U64 output p : Pt ensure p == Pt { x: a } }",
    ] {
        let res = check_source(bad, DEFAULTS);
        assert!(res.is_err(), "expected error for: {bad}");
    }

    // 2. Expression type mismatches (`true + 42`, non-bool `if`, bad `next`/`reply`/`emit`)
    for bad in [
        "spec s { input x : U64 output y : U64 require true + 42 == 43 ensure y == x }",
        "spec s { input x : U64 output y : U64 ensure y == (if 5 then 1 else 2) }",
        "spec s { input x : U64 output y : Bool ensure y == (1 && true) }",
        "machine m { state durable c : U64 = 0 on f() -> Result<U64, Reject> { next c = true reply ok(0) } }",
        "machine m { state durable c : U64 = 0 on f() -> Result<U64, Reject> { reply ok(true) } }",
        "machine m { effect ping(n : U64) on f() -> Result<U64, Reject> { emit ping(true) reply ok(0) } }",
    ] {
        let res = check_source(bad, DEFAULTS);
        assert!(
            matches!(res, Err(SpecError::Type { .. })),
            "expected Type error for `{bad}`, got: {res:?}"
        );
    }

    // 3. Duplicate names (top-level, struct fields, enum variants, handlers, states, effects)
    for bad in [
        "struct S { x : U64, x : U64 } spec p { input a : U64 output b : U64 ensure b == a }",
        "enum E { A, A } spec p { input a : U64 output b : U64 ensure b == a }",
        "struct D { x : U64 } struct D { y : U64 } spec p { input a : U64 output b : U64 ensure b == a }",
        "machine m { state durable x : U64 = 0 state durable x : U64 = 1 on f() -> Result<U64, Reject> { reply ok(0) } }",
        "machine m { state durable x : U64 = 0 on f() -> Result<U64, Reject> { reply ok(0) } on f() -> Result<U64, Reject> { reply ok(1) } }",
        "machine m { effect e(a : U64) effect e(b : U64) on f() -> Result<U64, Reject> { reply ok(0) } }",
    ] {
        let res = check_source(bad, DEFAULTS);
        assert!(
            matches!(res, Err(SpecError::DuplicateIdent { .. })),
            "expected DuplicateIdent for `{bad}`, got: {res:?}"
        );
    }

    // 4. Recursive `def` cycles (direct & mutual) and cyclic `struct` definitions
    for bad in [
        "def loop(x : U64) -> U64 = loop(x) spec p { input a : U64 output b : U64 ensure b == loop(a) }",
        "def f1(x : U64) -> U64 = f2(x) def f2(x : U64) -> U64 = f1(x) spec p { input a : U64 output b : U64 ensure b == f1(a) }",
        "struct Loop { next_node : Loop } spec p { input a : U64 output b : U64 ensure b == a }",
        "struct A { b : B } struct B { a : A } spec p { input x : U64 output y : U64 ensure y == x }",
        "struct SelfArr { xs : Array<SelfArr>[1] } spec p { input x : U64 output y : U64 ensure y == x }",
    ] {
        let res = check_source(bad, DEFAULTS);
        assert!(res.is_err(), "expected cycle error for `{bad}`");
    }

    // 5. Missing `reply` in handler / if-without-else / protocol step
    for bad in [
        "machine m { state durable x : U64 = 0 on f() -> Result<U64, Reject> { next x = x + 1 } }",
        "machine m { state durable x : U64 = 0 on f(c : Bool) -> Result<U64, Reject> { if c { reply ok(1) } } }",
        "protocol p { role A role B state durable x : U64 = 0 step s from A to B() -> Result<U64, Reject> { next x = 1 } }",
    ] {
        let res = check_source(bad, DEFAULTS);
        assert!(
            matches!(res, Err(SpecError::MissingReply { .. })),
            "expected MissingReply for `{bad}`, got: {res:?}"
        );
    }

    // 6. Bogus `ode d(ghost)/dt` and CRN negative/zero rate + undeclared species
    let bogus_ode = r#"
        machine m {
          state durable temp : Fixed<100> = fixed_raw(0)
          ode d(ghost) / dt == fixed_raw(1)
          on tick() -> Result<U64, Reject> { reply ok(0) }
        }
    "#;
    assert!(check_source(bogus_ode, DEFAULTS).is_err());

    let bad_crn_rate = r#"
        crn c {
          enum Species { A, B }
          population pop : Bag<Species>[8]
          rule r1 : A -> B rate -5 / 1
          invariant len(pop) <= 8
        }
    "#;
    assert!(check_source(bad_crn_rate, DEFAULTS).is_err());

    let bad_crn_zero_rate = r#"
        crn c {
          enum Species { A, B }
          population pop : Bag<Species>[8]
          rule r1 : A -> B rate 0 / 1
          invariant len(pop) <= 8
        }
    "#;
    assert!(check_source(bad_crn_zero_rate, DEFAULTS).is_err());

    let bad_crn_species = r#"
        crn c {
          enum Species { A, B }
          population pop : Bag<Species>[8]
          rule r1 : GhostSpecies -> B rate 1 / 1
          invariant len(pop) <= 8
        }
    "#;
    assert!(check_source(bad_crn_species, DEFAULTS).is_err());

    // 7. Invalid `compose` routes, exposes, type mismatch, and cyclic route graph
    let bad_compose_route_type = r#"
        machine a {
          state durable s : U64 = 0
          effect ping(b : Bool)
          on go() -> Result<U64, Reject> { emit ping(true) reply ok(0) }
        }
        machine b {
          state durable n : U64 = 0
          on take(x : U64) -> Result<U64, Reject> { next n = x reply ok(n) }
        }
        async compose sys {
          use ma : a
          use mb : b
          route ma.ping(v) -> mb.take(v)
          expose on go() -> ma.go()
        }
    "#;
    assert!(check_source(bad_compose_route_type, DEFAULTS).is_err());

    let bad_compose_cycle = r#"
        machine a {
          state durable s : U64 = 0
          effect ping(x : U64)
          on recv(x : U64) -> Result<U64, Reject> { emit ping(x) reply ok(x) }
        }
        machine b {
          state durable s : U64 = 0
          effect pong(x : U64)
          on recv(x : U64) -> Result<U64, Reject> { emit pong(x) reply ok(x) }
        }
        async compose sys {
          use ma : a
          use mb : b
          route ma.ping(x) -> mb.recv(x)
          route mb.pong(x) -> ma.recv(x)
          expose on start(x : U64) -> ma.recv(x)
        }
    "#;
    assert!(
        matches!(
            check_source(bad_compose_cycle, DEFAULTS),
            Err(SpecError::InvalidComposition { .. })
        ),
        "cyclic compose route graph must be rejected"
    );
}

#[test]
fn section_3_1_fixed_point_real_eps_extern_assume_defaults_and_disk_vocab() {
    // 1. Fixed<S> rules: scale >= 1, no bare-int mixing, no mismatched-scale mul/add
    for bad in [
        "spec s { input x : Fixed<0> output y : Fixed<0> ensure y == x }",
        "spec s { input x : Fixed<1000> output y : Fixed<1000> ensure y == x + 1 }",
        "spec s { input x : Fixed<1000> output y : Bool ensure y == (x == 0) }",
        "spec s { input a : Fixed<100> input b : Fixed<1000> output y : Fixed<100> ensure y == a + b }",
        "spec s { input a : Fixed<100> input b : Fixed<1000> output y : Fixed<100> ensure y == a * b }",
    ] {
        let res = check_source(bad, DEFAULTS);
        assert!(res.is_err(), "Fixed<S> violation must be rejected: {bad}");
    }

    // Valid Fixed<S> operations MUST succeed!
    let valid_fixed = r#"
        spec fixed_ok {
          input x : Fixed<1000>
          input k : U64
          output y : Fixed<1000>
          output r : Real +- 1 / 100
          output raw_i : I64
          require k > 0
          ensure y == x + fixed_raw(100)
          ensure r == to_real(x)
          ensure raw_i == to_i64(x)
        }
    "#;
    assert!(
        check_source(valid_fixed, DEFAULTS).is_ok(),
        "valid Fixed<S> operations must pass"
    );

    // 2. Real +- 0 MUST be rejected!
    for bad in [
        "spec s { input x : Real +- 0 / 1 output y : Real +- 1 / 10 ensure y == x }",
        "spec s { input x : Real +- 1 / 10 output y : Real +- 0 / 7 ensure y == x }",
    ] {
        assert!(
            matches!(
                check_source(bad, DEFAULTS),
                Err(SpecError::InvalidDomain { .. })
            ),
            "Real +- 0 must be rejected: {bad}"
        );
    }

    // 3. `extern`/`assume` boundary: reject `assume false` and reject referencing mutable machine state!
    let assume_false = r#"
        machine m {
          state durable x : U64 = 0
          extern port hw {
            assume false
          }
          on f() -> Result<U64, Reject> { reply ok(x) }
        }
    "#;
    assert!(check_source(assume_false, DEFAULTS).is_err());

    let assume_state_in_port = r#"
        machine m {
          state durable bal : U64 = 0
          extern port hw {
            assume bal == 999
          }
          on f() -> Result<U64, Reject> { reply ok(bal) }
        }
    "#;
    assert!(check_source(assume_state_in_port, DEFAULTS).is_err());

    let assume_state_in_machine = r#"
        machine m {
          state durable bal : U64 = 0
          assume bal == 999
          on f() -> Result<U64, Reject> { reply ok(bal) }
        }
    "#;
    assert!(check_source(assume_state_in_machine, DEFAULTS).is_err());

    // 4. `wrela/defaults.wrela` parses & checks cleanly without claiming `[PROVED]`!
    let defaults_src = std::str::from_utf8(DEFAULTS).unwrap();
    let checked_defaults = check_source(defaults_src, DEFAULTS)
        .unwrap_or_else(|e| panic!("wrela/defaults.wrela must check cleanly: {e}"));
    assert_eq!(checked_defaults.name(), "wrela_core");
    assert!(
        !checked_defaults.english_audit.contains("[PROVED]"),
        "defaults.wrela must never claim [PROVED]: {}",
        checked_defaults.english_audit
    );
    assert!(
        !checked_defaults
            .render_english_audit_zoomed(AuditZoom::Summary)
            .contains("[PROVED]")
    );

    // 5. Real sibling `vocab_*.wrela` disk resolution via `check_file_on_disk` & `check_source_with_dir`!
    let dir = fresh_temp_dir("vocab_disk");
    let vocab_path = dir.join("vocab_custom_ledger.wrela");
    fs::write(
        &vocab_path,
        r#"
        vocab CustomLedger {
          struct Entry { id : U64, amount : U64 }
          def valid_entry(e : Entry) -> Bool = e.id > 0 && e.amount > 0
        }
        "#,
    )
    .unwrap();
    let app_path = dir.join("app.wrela");
    let app_src = r#"
        use vocab CustomLedger
        spec check_entry {
          input e : Entry
          output ok : Bool
          ensure ok == valid_entry(e)
        }
    "#;
    fs::write(&app_path, app_src).unwrap();

    // Loose sibling `vocab_*.wrela` filesystem discovery is permanently removed:
    // unknown vocabs MUST fail closed regardless of sibling files on disk.
    assert!(check_source(app_src, DEFAULTS).is_err());
    assert!(check_file_on_disk(&app_path, DEFAULTS).is_err());
    assert!(check_source_with_dir(app_src, DEFAULTS, Some(&dir)).is_err());

    // Cyclic inline vocabs MUST fail cleanly (no infinite recursion)!
    let cyc_app = "vocab A { use vocab B }\nvocab B { use vocab A }\nuse vocab A\nspec s { input x : U64 output y : U64 ensure y == x }";
    assert!(check_source(cyc_app, DEFAULTS).is_err());

    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// §3.2: Close ALL 5 Linearity (`linear T`) Soundness Bypasses
// ===========================================================================

#[test]
fn section_3_2_all_5_linearity_bypasses_closed() {
    // Bypass #1a: `let _drop = t + 0` consumes `t` and drops `_drop`
    let drop_arith = r#"
        machine m {
          on f(t : linear U64) -> Result<U64, Reject> {
            let _drop = t + 0
            reply ok(0)
          }
        }
    "#;
    assert!(
        matches!(
            check_source(drop_arith, DEFAULTS),
            Err(SpecError::LinearLeak { .. })
        ),
        "Bypass #1a (`let _drop = t + 0`) must be rejected"
    );

    // Bypass #1b: `let arr = [t]; emit spend(arr[0]); emit spend(arr[0])`
    let array_double_spend = r#"
        linear struct Tok { id : U64 }
        machine m {
          effect spend(t : linear Tok)
          on f(t : linear Tok) -> Result<U64, Reject> {
            let arr = [t]
            emit spend(arr[0])
            emit spend(arr[0])
            reply ok(0)
          }
        }
    "#;
    assert!(
        matches!(
            check_source(array_double_spend, DEFAULTS),
            Err(SpecError::LinearDoubleUse { .. } | SpecError::LinearLeak { .. })
        ),
        "Bypass #1b (`let arr = [t]; emit spend(arr[0]); emit spend(arr[0])`) must be rejected"
    );

    // Bypass #2a: Linear `state` field double-spend
    let state_double_spend = r#"
        linear struct Tok { id : U64 }
        machine m {
          state durable vault : linear Tok
          effect spend(t : linear Tok)
          on f(fresh : linear Tok) -> Result<U64, Reject> {
            emit spend(vault)
            emit spend(vault)
            next vault = fresh
            reply ok(0)
          }
        }
    "#;
    assert!(
        matches!(
            check_source(state_double_spend, DEFAULTS),
            Err(SpecError::LinearDoubleUse { .. })
        ),
        "Bypass #2a (double-spending linear state field) must be rejected"
    );

    // Bypass #2b: Linear `state` field silent overwrite leak
    let state_overwrite_leak = r#"
        linear struct Tok { id : U64 }
        machine m {
          state durable vault : linear Tok
          on f(fresh : linear Tok) -> Result<U64, Reject> {
            next vault = fresh
            reply ok(0)
          }
        }
    "#;
    assert!(
        matches!(
            check_source(state_overwrite_leak, DEFAULTS),
            Err(SpecError::LinearLeak { .. })
        ),
        "Bypass #2b (overwriting unconsumed linear state field) must be rejected"
    );

    // Bypass #2c: Linear `state` field moved without refilling
    let state_empty_reply = r#"
        linear struct Tok { id : U64 }
        machine m {
          state durable vault : linear Tok
          effect spend(t : linear Tok)
          on f() -> Result<U64, Reject> {
            emit spend(vault)
            reply ok(0)
          }
        }
    "#;
    assert!(
        matches!(
            check_source(state_empty_reply, DEFAULTS),
            Err(SpecError::LinearLeak { .. })
        ),
        "Bypass #2c (moving linear state field without refilling) must be rejected"
    );

    // Positive: reading scalar field before consuming linear struct MUST pass!
    let linear_scalar_read_ok = r#"
        linear struct DmaBuf { addr : U64, len : U64 }
        machine m {
          effect free_buf(b : linear DmaBuf)
          on release(b : linear DmaBuf) -> Result<U64, Reject> {
            let sz = b.len
            require sz > 0
            emit free_buf(b)
            reply ok(0)
          }
        }
    "#;
    assert!(
        check_source(linear_scalar_read_ok, DEFAULTS).is_ok(),
        "legitimate scalar field read before consuming linear struct must pass"
    );

    // Positive: consuming linear state AND refilling it cleanly MUST pass!
    let state_swap_ok = r#"
        linear struct Tok { id : U64 }
        machine m {
          state durable vault : linear Tok
          effect spend(t : linear Tok)
          on swap(fresh : linear Tok) -> Result<U64, Reject> {
            emit spend(vault)
            next vault = fresh
            reply ok(0)
          }
        }
    "#;
    assert!(
        check_source(state_swap_ok, DEFAULTS).is_ok(),
        "valid linear state swap must pass"
    );

    // Bypass #3a: Same-handler field provenance cloning (`next saved = h.id; emit c0(h); emit c1(Handle { id: saved })`)
    let field_clone_same = r#"
        linear struct Handle { id : U64 }
        machine m {
          state durable saved : U64 = 0
          effect c0(h : linear Handle)
          effect c1(h : linear Handle)
          on dup(h : linear Handle) -> Result<U64, Reject> {
            next saved = h.id
            emit c0(h)
            emit c1(Handle { id: saved })
            reply ok(0)
          }
        }
    "#;
    assert!(
        matches!(
            check_source(field_clone_same, DEFAULTS),
            Err(SpecError::LinearDoubleUse { .. })
        ),
        "Bypass #3a (same-handler field provenance clone) must be rejected"
    );

    // Bypass #3b: Cross-handler field provenance cloning (`next saved = h.id` in h1, `Handle { id: saved }` in h2)
    let field_clone_cross = r#"
        linear struct Handle { id : U64 }
        machine m {
          state durable saved : U64 = 0
          effect c0(h : linear Handle)
          effect c1(h : linear Handle)
          on stash(h : linear Handle) -> Result<U64, Reject> {
            next saved = h.id
            emit c0(h)
            reply ok(0)
          }
          on forge() -> Result<U64, Reject> {
            emit c1(Handle { id: saved })
            reply ok(0)
          }
        }
    "#;
    assert!(
        matches!(
            check_source(field_clone_cross, DEFAULTS),
            Err(SpecError::LinearDoubleUse { .. })
        ),
        "Bypass #3b (cross-handler field provenance clone) must be rejected"
    );

    // Bypass #4a: `def drop_h(h: linear Handle) -> U64 = 0`
    let def_drop = r#"
        linear struct Handle { id : U64 }
        def drop_h(h : linear Handle) -> U64 = 0
        machine m {
          on f(h : linear Handle) -> Result<U64, Reject> {
            reply ok(drop_h(h))
          }
        }
    "#;
    assert!(
        matches!(
            check_source(def_drop, DEFAULTS),
            Err(SpecError::LinearLeak { .. })
        ),
        "Bypass #4a (`def drop_h(h: linear Handle) -> U64 = 0`) must be rejected"
    );

    // Bypass #4b: `relate` dropping linear side
    let relate_drop = r#"
        linear struct Handle { id : U64 }
        relate bad_rel(h : linear Handle, id : U64) {
          ensure id == h.id
        }
    "#;
    assert!(
        matches!(
            check_source(relate_drop, DEFAULTS),
            Err(SpecError::LinearLeak { .. })
        ),
        "Bypass #4b (asymmetric linear `relate`) must be rejected"
    );

    // Bypass #5a & #5b: PureSpec cloning via `!(out1 != q) && !(out2 != q)` and `<=`/`>=`
    let pure_clone_neg = r#"
        spec clone_neg {
          input q : linear U64
          output out1 : linear U64
          output out2 : linear U64
          ensure !(out1 != q) && !(out2 != q)
        }
    "#;
    assert!(
        matches!(
            check_source(pure_clone_neg, DEFAULTS),
            Err(SpecError::LinearDoubleUse { .. })
        ),
        "Bypass #5a (`!(out1 != q) && !(out2 != q)`) must be rejected"
    );

    let pure_clone_ineq = r#"
        spec clone_ineq {
          input q : linear U64
          output out1 : linear U64
          output out2 : linear U64
          ensure out1 <= q && out1 >= q && out2 <= q && out2 >= q
        }
    "#;
    assert!(
        matches!(
            check_source(pure_clone_ineq, DEFAULTS),
            Err(SpecError::LinearDoubleUse { .. })
        ),
        "Bypass #5b (`out1 <= q && out1 >= q && out2 <= q && out2 >= q`) must be rejected"
    );
}

// ===========================================================================
// §3.3: Close ALL 5 Secrecy (`secret`/`public`/`declassify`) Soundness Bypasses
// ===========================================================================

#[test]
fn section_3_3_all_5_secrecy_bypasses_closed() {
    // Bypass #1a: `declassify s when false`
    let declass_false = r#"
        machine m {
          state durable s : U64 secret = 0
          on leak() -> Result<U64, Reject> {
            declassify s when false
            reply ok(s)
          }
        }
    "#;
    assert!(
        matches!(
            check_source(declass_false, DEFAULTS),
            Err(SpecError::DeadGuard { .. } | SpecError::SecretLeakViolation { .. })
        ),
        "Bypass #1a (`declassify s when false`) must be rejected"
    );

    // Bypass #1b: `declassify s to Auditor` leaked to public `reply ok(s)`
    let declass_to_public_reply = r#"
        machine m {
          state durable s : U64 secret = 0
          state durable ready : Bool = false
          on leak() -> Result<U64, Reject> {
            declassify s to Auditor when ready
            reply ok(s)
          }
        }
    "#;
    assert!(
        matches!(
            check_source(declass_to_public_reply, DEFAULTS),
            Err(SpecError::SecretLeakViolation { .. })
        ),
        "Bypass #1b (`declassify s to Auditor` in public reply) must be rejected"
    );

    // Bypass #1c: `declassify s to Auditor` leaked to public state `next pub_x = s`
    let declass_to_public_state = r#"
        machine m {
          state durable s : U64 secret = 0
          state durable pub_x : U64 = 0
          on leak() -> Result<U64, Reject> {
            declassify s to Auditor
            next pub_x = s
            reply ok(0)
          }
        }
    "#;
    assert!(
        matches!(
            check_source(declass_to_public_state, DEFAULTS),
            Err(SpecError::SecretLeakViolation { .. })
        ),
        "Bypass #1c (`declassify s to Auditor` into public state) must be rejected"
    );

    // Bypass #2: 2-output secret laundering (`input s: secret; output tmp: secret; output leak: public`)
    let two_output_launder = r#"
        spec launder {
          input s : U64 secret
          output tmp : U64 secret
          output leak : U64
          ensure tmp == s
          ensure leak == tmp
        }
    "#;
    assert!(
        matches!(
            check_source(two_output_launder, DEFAULTS),
            Err(SpecError::SecretLeakViolation { .. })
        ),
        "Bypass #2 (2-output secret laundering) must be rejected"
    );

    // Bypass #3a: `pedersen_commit` hijack returning `U64 secret`
    let pedersen_hijack_secret = r#"
        def pedersen_commit(x : U64 secret, r : U64) -> U64 secret = x
        spec hijack {
          input s : U64 secret
          input r : U64
          output leak : U64
          ensure leak == pedersen_commit(s, r)
        }
    "#;
    assert!(
        matches!(
            check_source(pedersen_hijack_secret, DEFAULTS),
            Err(SpecError::SecretLeakViolation { .. })
        ),
        "Bypass #3a (`pedersen_commit` returning secret) must be rejected"
    );

    // Bypass #3b: `pedersen_commit` hijack returning public `= x` (ignoring blinding factor `r`!)
    let pedersen_hijack_identity = r#"
        def pedersen_commit(x : U64, r : U64) -> U64 = x
        spec hijack2 {
          input s : U64 secret
          input r : U64
          output leak : U64
          ensure leak == pedersen_commit(s, r)
        }
    "#;
    assert!(
        matches!(
            check_source(pedersen_hijack_identity, DEFAULTS),
            Err(SpecError::SecretLeakViolation { .. })
        ),
        "Bypass #3b (`pedersen_commit(x, r) = x` ignoring blinding factor) must be rejected"
    );

    // Bypass #4a: `PureSpec require guess == pin`
    let pure_require_oracle = r#"
        spec oracle {
          input guess : U64
          input pin : U64 secret
          output ok : U64
          require guess == pin
          ensure ok == 1
        }
    "#;
    assert!(
        matches!(
            check_source(pure_require_oracle, DEFAULTS),
            Err(SpecError::SecretLeakViolation { .. })
        ),
        "Bypass #4a (`require guess == pin`) must be rejected"
    );

    // Bypass #4b: `RelateSpec` leaking secret to public side
    let relate_leak = r#"
        relate leak_rel(s : U64 secret, pub_out : U64) {
          ensure pub_out == s
        }
    "#;
    assert!(
        matches!(
            check_source(relate_leak, DEFAULTS),
            Err(SpecError::SecretLeakViolation { .. })
        ),
        "Bypass #4b (`RelateSpec` secret leak) must be rejected"
    );

    // Bypass #4c: `def` reading machine secret state
    let def_reads_secret_state = r#"
        def steal() -> U64 = pin
        machine m {
          state durable pin : U64 secret = 1234
          on f() -> Result<U64, Reject> { reply ok(steal()) }
        }
    "#;
    assert!(
        check_source(def_reads_secret_state, DEFAULTS).is_err(),
        "Bypass #4c (`def` reading machine secret state) must be rejected"
    );

    // Bypass #4d: `HandlerStmt::Ensure` leaking secret
    let handler_ensure_leak = r#"
        machine m {
          state durable pin : U64 secret = 0
          on f(guess : U64) -> Result<U64, Reject> {
            ensure guess == pin
            reply ok(0)
          }
        }
    "#;
    assert!(
        matches!(
            check_source(handler_ensure_leak, DEFAULTS),
            Err(SpecError::SecretLeakViolation { .. })
        ),
        "Bypass #4d (`HandlerStmt::Ensure` secret leak) must be rejected"
    );

    // Bypass #4e: `compose` secret -> public routing
    let compose_secret_route = r#"
        machine vault {
          state durable key : U64 secret = 7
          effect send_key(k : U64 secret)
          on trigger() -> Result<U64, Reject> {
            emit send_key(key)
            reply ok(0)
          }
        }
        machine logger {
          state durable last : U64 = 0
          on log(v : U64) -> Result<U64, Reject> {
            next last = v
            reply ok(v)
          }
        }
        async compose sys {
          use v : vault
          use l : logger
          route v.send_key(k) -> l.log(k)
          expose on run() -> v.trigger()
        }
    "#;
    assert!(
        matches!(
            check_source(compose_secret_route, DEFAULTS),
            Err(SpecError::SecretLeakViolation { .. })
        ),
        "Bypass #4e (`compose` secret->public route) must be rejected"
    );

    // Bypass #4f: `compose` exposing secret effect externally
    let compose_secret_expose_effect = r#"
        machine vault {
          state durable key : U64 secret = 7
          effect send_key(k : U64 secret)
          on trigger() -> Result<U64, Reject> {
            emit send_key(key)
            reply ok(0)
          }
        }
        async compose sys {
          use v : vault
          expose on run() -> v.trigger()
          expose effect v.send_key as public_key_out
        }
    "#;
    assert!(
        matches!(
            check_source(compose_secret_expose_effect, DEFAULTS),
            Err(SpecError::SecretLeakViolation { .. })
        ),
        "Bypass #4f (`compose` exposing secret effect publicly) must be rejected"
    );

    // Bypass #5: Loop-bound timing leaks (`sum`, `count`, `forall`, `exists`)
    for bad in [
        "spec s { input secret_key : U64 secret input arr : Array<U64>[8] output y : U64 ensure y == sum(i in 0..secret_key: arr[i]) }",
        "spec s { input secret_key : U64 secret input arr : Array<U64>[8] output y : U64 ensure y == count(i in 0..secret_key: arr[i] > 0) }",
        "spec s { input secret_key : U64 secret input arr : Array<U64>[8] output y : Bool ensure y == (forall i in 0..secret_key: arr[i] > 0) }",
        "spec s { input secret_key : U64 secret input arr : Array<U64>[8] output y : Bool ensure y == (exists i in 0..secret_key: arr[i] == 1) }",
    ] {
        assert!(
            matches!(
                check_source(bad, DEFAULTS),
                Err(SpecError::SecretLeakViolation { .. })
            ),
            "Bypass #5 (secret loop bound) must be rejected: {bad}"
        );
    }
}

// ===========================================================================
// §3.4: Close ALL 3 Stratification (`Spec<L>`) Bypasses + Deterministic Lookup
// ===========================================================================

#[test]
fn section_3_4_all_3_stratification_bypasses_and_determinism() {
    // Bypass #1: `5 % 0 = 5` (NOT `0`!), so level 5 at `stratified level 1` MUST be rejected!
    let mod_zero_bypass = r#"
        stratified level 1
        spec meta {
          input q : Spec<0>
          input x : U64
          output ok : Bool
          ensure ok == satisfies_at_level(5 % 0, q, x, ok)
        }
    "#;
    assert!(
        matches!(
            check_source(mod_zero_bypass, DEFAULTS),
            Err(SpecError::StratificationViolation { .. })
        ),
        "Bypass #1 (`5 % 0 = 5` at stratified level 1) must be rejected"
    );

    // Bypass #2a: Unstratified bare `Spec` at `stratified level >= 1`
    let bare_spec_l1 = r#"
        stratified level 1
        spec meta {
          input q : Spec
          output y : U64
          ensure y == 1
        }
    "#;
    assert!(
        matches!(
            check_source(bare_spec_l1, DEFAULTS),
            Err(SpecError::StratificationViolation { .. })
        ),
        "Bypass #2a (bare unstratified `Spec` at level 1) must be rejected"
    );

    // Bypass #2b: Container-wrapped `Spec<L>` (`Array<Spec<1>>[1]`, `Option<Spec<1>>`, struct field)
    for bad in [
        "stratified level 1 spec m { input xs : Array<Spec<1>>[1] output y : U64 ensure y == 1 }",
        "stratified level 1 spec m { input opt : Option<Spec<1>> output y : U64 ensure y == 1 }",
        "stratified level 1 struct W { xs : Array<Spec<1>>[1] } spec m { input w : W output y : U64 ensure y == 1 }",
        "stratified level 2 spec m { input xs : Array<Spec<1>>[1] input x : U64 output ok : Bool ensure ok == satisfies_at_level(0, xs[0], x, ok) }",
    ] {
        assert!(
            matches!(
                check_source(bad, DEFAULTS),
                Err(SpecError::StratificationViolation { .. })
            ),
            "Bypass #2b (container-wrapped Spec<L>) must be rejected: {bad}"
        );
    }

    // Bypass #3: Deterministic typed `(struct_name, field_name)` resolution (no unordered HashMap!)
    let det_ok = r#"
        stratified level 2
        struct A { sp : Spec<0> }
        struct B { sp : Spec<1> }
        spec checker {
          input a : A
          input b : B
          input x : U64
          output ok : Bool
          ensure ok == (satisfies_at_level(0, a.sp, x, ok) && satisfies_at_level(1, b.sp, x, ok))
        }
    "#;
    let det_bad = r#"
        stratified level 2
        struct A { sp : Spec<0> }
        struct B { sp : Spec<1> }
        spec checker {
          input a : A
          input b : B
          input x : U64
          output ok : Bool
          ensure ok == satisfies_at_level(0, b.sp, x, ok)
        }
    "#;
    for _ in 0..20 {
        assert!(
            check_source(det_ok, DEFAULTS).is_ok(),
            "deterministic typed field lookup must always accept matching a.sp@0 & b.sp@1"
        );
        assert!(
            matches!(
                check_source(det_bad, DEFAULTS),
                Err(SpecError::StratificationViolation { .. })
            ),
            "deterministic typed field lookup must always reject mismatched b.sp@0"
        );
    }
}

// ===========================================================================
// §3.5: Productivity, Structural TLV Wire, Memoized DAG DoS & Truthful Audit
// ===========================================================================

#[test]
fn section_3_5_productivity_tlv_wire_dos_and_truthful_audit() {
    // 1. Productivity bypasses: `!(len(y) > 0)`, `y == y`, ghost `len(GHOST_ARRAY)`, multi-input `min_n`, `deploy > within`
    let neg_vacuous = r#"
        stream s {
          input x : Array<U64>[1..8]
          output y : Array<U64>[0..8]
          on chunk {
            ensure !(len(y) > 0)
            reply y
          }
          within 16 steps
        }
    "#;
    assert!(
        matches!(
            check_source(neg_vacuous, DEFAULTS),
            Err(SpecError::NonProductiveStream { .. })
        ),
        "`!(len(y) > 0)` must be rejected as non-productive"
    );

    let tautology_stream = r#"
        stream s {
          input x : U64
          output y : U64
          ensure y == y
          within 16 steps
        }
    "#;
    assert!(
        matches!(
            check_source(tautology_stream, DEFAULTS),
            Err(SpecError::NonProductiveStream { .. })
        ),
        "tautological `ensure y == y` must be rejected as non-productive"
    );

    let ghost_array_within = r#"
        stream s {
          input x : Array<U64>[1..8]
          output y : U64
          on chunk { reply x[0] }
          within 1 * len(GHOST_ARRAY) + 4 steps
        }
    "#;
    assert!(
        matches!(
            check_source(ghost_array_within, DEFAULTS),
            Err(SpecError::UnboundIdent { .. })
        ),
        "ghost array in `within 1 * len(GHOST_ARRAY) steps` must be rejected"
    );

    let multi_input_zero_min = r#"
        stream s {
          input a : Array<U64>[4..8]
          input b : Array<U64>[0..8]
          output y : U64
          on chunk { reply a[0] }
          within 1 * len(b) steps
        }
    "#;
    assert!(
        matches!(
            check_source(multi_input_zero_min, DEFAULTS),
            Err(SpecError::NonProductiveStream { .. })
        ),
        "multi-input min_n=0 (`within 1 * len(b) steps`) must be rejected"
    );

    let deploy_exceeds_within = r#"
        stream s {
          input x : U64
          output y : U64
          on chunk { reply x }
          within 16 steps
        }
        deploy s {
          budget steps <= 64
        }
    "#;
    assert!(
        matches!(
            check_source(deploy_exceeds_within, DEFAULTS),
            Err(SpecError::InvalidDomain { .. })
        ),
        "`deploy` raising `budget steps` above stream `within B steps` must be rejected"
    );

    // 2. `add_rat` overflow must return `InvalidDomain` instead of clamping to `u64::MAX / u64::MAX`!
    let rat_overflow = r#"
        spec s {
          input xs : Array<U64>[1..8]
          output y : U64
          ensure y == xs[0]
        }
        deploy s {
          budget steps <= 10000000000000000000 / 18446744073709551615 * len(xs) + 10000000000000000000 / 18446744073709551613 * len(xs) + 1
        }
    "#;
    assert!(
        matches!(
            check_source(rat_overflow, DEFAULTS),
            Err(SpecError::InvalidDomain { .. })
        ),
        "rational linear budget overflow must return InvalidDomain, not clamp"
    );

    // 3. GCD reduction in `write_canonical_budget_expr` & `encode_deploy_wire` (`2/4 == 1/2`)
    let gcd_a = r#"
        spec s {
          input xs : Array<U64>[1..8]
          output y : U64
          ensure y == xs[0]
        }
        deploy s {
          budget expected_steps <= 2 / 4 * len(xs) + 10
        }
    "#;
    let gcd_b = gcd_a.replace("2 / 4", "1 / 2");
    let ca = check_source(gcd_a, DEFAULTS).unwrap();
    let cb = check_source(&gcd_b, DEFAULTS).unwrap();
    assert_eq!(ca.canonical_deploy, cb.canonical_deploy);
    assert_eq!(ca.deploy_id, cb.deploy_id);
    assert_eq!(ca.encode_deploy_wire(), cb.encode_deploy_wire());

    // 4. Tag 14 direction separation (`forward` != `encode`, `inverse` != `decode`)
    let dir_fwd = r#"
        relate r(a : U64, b : U64) { ensure a == b }
        deploy r { budget forward.steps <= 64 }
    "#;
    let dir_enc = dir_fwd.replace("forward.steps", "encode.steps");
    let dir_inv = dir_fwd.replace("forward.steps", "inverse.steps");
    let dir_dec = dir_fwd.replace("forward.steps", "decode.steps");
    let cf = check_source(dir_fwd, DEFAULTS).unwrap();
    let ce = check_source(&dir_enc, DEFAULTS).unwrap();
    let ci = check_source(&dir_inv, DEFAULTS).unwrap();
    let cd = check_source(&dir_dec, DEFAULTS).unwrap();
    assert_ne!(cf.encode_deploy_wire(), ce.encode_deploy_wire());
    assert_ne!(ci.encode_deploy_wire(), cd.encode_deploy_wire());
    assert_ne!(cf.deploy_id, ce.deploy_id);
    assert_ne!(ci.deploy_id, cd.deploy_id);

    // 5. Standalone vs compose child `BehaviorId` unification WITH shared structs/defs/params!
    let shared_and_worker = r#"
        param LIMIT : U64 = 100
        struct Req { amt : U64 }
        def ok_req(r : Req) -> Bool = r.amt > 0 && r.amt <= LIMIT
        machine worker {
          state durable total : U64 = 0
          on apply(r : Req) -> Result<U64, Reject> {
            require ok_req(r)
            let next_t = total + r.amt
            next total = next_t
            reply ok(next_t)
          }
        }
    "#;
    let composed = format!(
        "{shared_and_worker}\nasync compose sys {{\n  use w : worker\n  expose on apply(r : Req) -> w.apply(r)\n}}"
    );
    let c_solo = check_source(shared_and_worker, DEFAULTS).unwrap();
    let c_comp = check_source(&composed, DEFAULTS).unwrap();
    let LoweredSpec::Compose(ref comp) = c_comp.lowered else {
        panic!("expected compose");
    };
    assert_eq!(comp.child_behavior_ids.len(), 1);
    assert_eq!(
        comp.child_behavior_ids[0].1, c_solo.behavior_id,
        "v3 compose child BehaviorId with shared top-level struct/def/param MUST match standalone BehaviorId"
    );

    // 6. Memoized 32-level diamond struct DAG DoS protection (must finish << 200ms, NOT 2^32 hang!)
    let mut dag_sec = String::from("struct S0 { key : U64 secret }\n");
    for i in 1..=31 {
        let prev = i - 1;
        dag_sec.push_str(&format!("struct S{i} {{ l : S{prev}, r : S{prev} }}\n"));
    }
    dag_sec.push_str(
        "spec dag_sec_leak { input x : S31 output y : U64 ensure y == x.l.l.l.l.l.l.l.l.l.l.l.l.l.l.l.l.l.l.l.l.l.l.l.l.l.l.l.l.l.l.l.key }\n",
    );
    let t0 = Instant::now();
    let dag_sec_res = check_source(&dag_sec, DEFAULTS);
    let elapsed_sec = t0.elapsed();
    assert!(
        elapsed_sec < Duration::from_secs(2),
        "32-level diamond secret struct DAG took too long ({elapsed_sec:?}) — unmemoized exponential DFS!"
    );
    assert!(
        matches!(dag_sec_res, Err(SpecError::SecretLeakViolation { .. })),
        "32-level secret DAG must still detect secret leak, got: {dag_sec_res:?}"
    );

    let mut dag_lin = String::from("linear struct L0 { id : U64 }\n");
    for i in 1..=31 {
        let prev = i - 1;
        dag_lin.push_str(&format!(
            "linear struct L{i} {{ l : L{prev}, r : L{prev} }}\n"
        ));
    }
    dag_lin.push_str(
        "machine dag_lin_leak { on f(x : L31) -> Result<U64, Reject> { reply ok(0) } }\n",
    );
    let t1 = Instant::now();
    let dag_lin_res = check_source(&dag_lin, DEFAULTS);
    let elapsed_lin = t1.elapsed();
    assert!(
        elapsed_lin < Duration::from_secs(2),
        "32-level diamond linear struct DAG took too long ({elapsed_lin:?}) — unmemoized exponential DFS!"
    );
    assert!(
        matches!(dag_lin_res, Err(SpecError::LinearLeak { .. })),
        "32-level linear DAG must still detect linear leak, got: {dag_lin_res:?}"
    );

    // 7. Truthful & consistent Zoomable Controlled-English Audit
    // 7a. `at_most f of N faulty` MUST appear in Zoom Level 0 External Trust Boundary!
    let bft_src = include_str!("../../../specs/machines/bft_payment_cluster.wrela");
    let bft = check_source(bft_src, DEFAULTS).unwrap();
    let bft_z0 = bft.render_english_audit_zoomed(AuditZoom::Summary);
    assert!(
        bft_z0.contains("External Trust Boundary:") && bft_z0.contains("at most 1 of 4 faulty"),
        "Zoom Level 0 must include `at_most` fault bound in External Trust Boundary:\n{bft_z0}"
    );

    // 7b. Vocab-only file MUST NOT claim `[PROVED]`!
    let pg = check_source(
        include_str!("../../../specs/vocabs/vocab_postgres.wrela"),
        DEFAULTS,
    )
    .unwrap();
    assert!(
        !pg.english_audit.contains("[PROVED]"),
        "vocab-only file must not claim [PROVED]:\n{}",
        pg.english_audit
    );

    // 7c. Zoom Level 1 includes top-level structs, defs, params, AND secondary specs!
    let multi = r#"
        param SCALE : U64 = 10
        struct Item { v : U64 }
        def double_item(it : Item) -> U64 = it.v * 2
        spec first_spec {
          input it : Item
          output y : U64
          ensure y == double_item(it)
        }
        spec second_spec {
          input x : U64
          output z : U64
          ensure z == x + SCALE
        }
    "#;
    let cm = check_source(multi, DEFAULTS).unwrap();
    let z1 = cm.render_english_audit_zoomed(AuditZoom::Full);
    assert!(z1.contains("SCALE"), "Zoom 1 must render top-level param");
    assert!(z1.contains("Item"), "Zoom 1 must render top-level struct");
    assert!(
        z1.contains("double_item"),
        "Zoom 1 must render top-level def"
    );
    assert!(z1.contains("first_spec"), "Zoom 1 must render primary spec");
    assert!(
        z1.contains("second_spec"),
        "Zoom 1 must render secondary spec"
    );

    // 7d. Zoom Level 1 expands imported standard vocabularies (`Postgres`, `RabbitMQ`)!
    let rmq_authored = r#"
import Postgres
import RabbitMQ

machine rmq_pg_worker {
  use vocab Postgres
  use vocab RabbitMQ
  state durable processed_ids : Bitset<64> = 0
  on ack_duplicate(delivery_tag : U64, msg_id : U64) -> Result<Unit, Reject> {
    require delivery_tag > 0
    require msg_id < 64
    require bit(processed_ids, msg_id)
    emit rmq_ack(delivery_tag)
    reply ok(())
  }
}
"#;
    let rmq = check_source(rmq_authored, DEFAULTS).unwrap();
    let rmq_z0 = rmq.render_english_audit_zoomed(AuditZoom::Summary);
    let rmq_z1 = rmq.render_english_audit_zoomed(AuditZoom::Full);
    assert!(rmq_z1.len() > rmq_z0.len());
    assert!(
        rmq_z1.contains("pg_db") && rmq_z1.contains("rmq_broker"),
        "Zoom 1 must expand imported Postgres/RabbitMQ vocab extern ports:\n{rmq_z1}"
    );
}

// ===========================================================================
// Audit-J2 H-3 & H-4: Remaining Linearity (2) & Secrecy (3) Bypasses Closed
// ===========================================================================

#[test]
fn audit_j2_h3_linearity_grade_stripping_def_and_array_index_double_use() {
    // H-3 Bypass A: Non-Bool `def` taking a `linear` parameter CANNOT declare a non-linear return type!
    let strip_lin_scalar = r#"
        def strip_lin(t : linear U64) -> U64 = t
        machine m {
          on f(t : linear U64) -> Result<U64, Reject> {
            let x = strip_lin(t)
            reply ok(x + x)
          }
        }
    "#;
    assert!(
        matches!(
            check_source(strip_lin_scalar, DEFAULTS),
            Err(SpecError::LinearLeak { .. })
        ),
        "H-3 Bypass A (`def strip_lin(t: linear U64) -> U64 = t`) MUST be rejected"
    );

    // H-3 Bypass A (nested linear struct param -> non-linear return type):
    let strip_lin_struct = r#"
        linear struct Tok { id : U64 }
        def strip_tok(t : Tok) -> U64 = t.id
        machine m {
          on f(t : linear Tok) -> Result<U64, Reject> {
            reply ok(strip_tok(t))
          }
        }
    "#;
    assert!(
        matches!(
            check_source(strip_lin_struct, DEFAULTS),
            Err(SpecError::LinearLeak { .. })
        ),
        "H-3 Bypass A (non-Bool def taking linear struct and returning non-linear U64) MUST be rejected"
    );

    // Positive: `def` preserving linear return type (`-> linear U64`) MUST still pass!
    let preserve_lin = r#"
        def id_lin(t : linear U64) -> linear U64 = t
        machine m {
          on f(t : linear U64) -> Result<linear U64, Reject> {
            reply ok(id_lin(t))
          }
        }
    "#;
    assert!(
        check_source(preserve_lin, DEFAULTS).is_ok(),
        "valid linear-preserving def must pass"
    );

    // H-3 Bypass B: `let arr = [t]; let a = arr[0]; let b = arr[0]` MUST be rejected!
    let arr_index_double = r#"
        linear struct Tok { id : U64 }
        machine m {
          effect spend(t : linear Tok)
          on f(t : linear Tok) -> Result<U64, Reject> {
            let arr = [t]
            let a = arr[0]
            let b = arr[0]
            emit spend(a)
            emit spend(b)
            reply ok(0)
          }
        }
    "#;
    assert!(
        matches!(
            check_source(arr_index_double, DEFAULTS),
            Err(SpecError::LinearDoubleUse { .. })
        ),
        "H-3 Bypass B (`let arr = [t]; let a = arr[0]; let b = arr[0]`) MUST be rejected"
    );

    // H-3 Bypass B (scalar linear array indexing double-use):
    let arr_scalar_double = r#"
        machine m {
          effect sink(v : linear U64)
          on f(t : linear U64) -> Result<U64, Reject> {
            let arr = [t]
            let a = arr[0]
            let b = arr[0]
            emit sink(a)
            emit sink(b)
            reply ok(0)
          }
        }
    "#;
    assert!(
        matches!(
            check_source(arr_scalar_double, DEFAULTS),
            Err(SpecError::LinearDoubleUse { .. })
        ),
        "H-3 Bypass B (scalar linear array double-index) MUST be rejected"
    );

    // Positive: single index consuming linear array once MUST pass cleanly!
    let arr_single_ok = r#"
        linear struct Tok { id : U64 }
        machine m {
          effect spend(t : linear Tok)
          on f(t : linear Tok) -> Result<U64, Reject> {
            let arr = [t]
            let a = arr[0]
            emit spend(a)
            reply ok(0)
          }
        }
    "#;
    assert!(
        check_source(arr_single_ok, DEFAULTS).is_ok(),
        "single-use linear array extraction must pass"
    );
}

#[test]
fn audit_j2_h4_secrecy_def_pedersen_bypass_unguarded_declassify_and_compose_ok_type() {
    // H-4 Bypass A: User-defined `def pedersen_commit(x, r) = x + (r - r)` (or `x + 0 * r`)
    // MUST NOT receive hardcoded name exemption even with genuine `Entropy` blinding var!
    for spoof_def in [
        "def pedersen_commit(x : U64, r : U64) -> U64 = x + (r - r)",
        "def pedersen_commit(x : U64, r : U64) -> U64 = x + 0 * r",
        "def pedersen_commit(x : U64, r : U64) -> U64 = if r == r then x else 0",
        "def blinded_commit(x : U64, r : U64) -> U64 = x + (r - r)",
        "def hiding_commit(x : U64, r : U64) -> U64 = x ^ (r ^ r)",
    ] {
        let fn_name = spoof_def
            .split_whitespace()
            .nth(1)
            .unwrap()
            .split('(')
            .next()
            .unwrap();
        let src = format!(
            r#"
            {spoof_def}
            spec hijack {{
              input s : U64 secret
              input rng : U64 secret
              output leak : U64
              ensure leak == {fn_name}(s, rng)
            }}
            hyperproperty fake_hide on hijack {{
              forall run1, run2:
                Dist(run1.leak over run1.rng) == Dist(run2.leak over run2.rng)
            }}
        "#
        );
        let res = check_source(&src, DEFAULTS);
        assert!(
            matches!(res, Err(SpecError::SecretLeakViolation { .. })),
            "H-4 Bypass A (user-defined spoofed `{spoof_def}`) MUST fail with SecretLeakViolation, got: {res:?}"
        );
    }

    // H-4 Bypass B: `declassify s when cond` WITHOUT a dominating `require cond` or `if cond`
    // MUST be rejected (cannot unconditionally strip secrecy when `cond` might be false)!
    let unguarded_when = r#"
        machine m {
          state durable s : U64 secret = 42
          state durable closed : Bool = false
          on leak() -> Result<U64, Reject> {
            declassify s when closed
            reply ok(s)
          }
        }
    "#;
    assert!(
        matches!(
            check_source(unguarded_when, DEFAULTS),
            Err(SpecError::SecretLeakViolation { .. })
        ),
        "H-4 Bypass B (`declassify s when closed` without dominating require/if) MUST be rejected"
    );

    // H-4 Bypass B (guard invalidated by `next closed = false` before `declassify`):
    let invalidated_when = r#"
        machine m {
          state durable s : U64 secret = 42
          state durable closed : Bool = false
          on leak() -> Result<U64, Reject> {
            require closed
            next closed = false
            declassify s when closed
            reply ok(s)
          }
        }
    "#;
    assert!(
        matches!(
            check_source(invalidated_when, DEFAULTS),
            Err(SpecError::SecretLeakViolation { .. })
        ),
        "H-4 Bypass B (guard invalidated by state mutation before declassify) MUST be rejected"
    );

    // Positive: `require closed; declassify s when closed` AND `if closed { declassify s when closed; ... }` MUST pass!
    let guarded_require_ok = r#"
        machine m {
          state durable s : U64 secret = 42
          state durable closed : Bool = false
          on reveal() -> Result<U64, Reject> {
            require closed
            declassify s when closed
            reply ok(s)
          }
        }
    "#;
    assert!(
        check_source(guarded_require_ok, DEFAULTS).is_ok(),
        "declassify guarded by dominating `require` must pass"
    );

    let guarded_if_ok = r#"
        machine m {
          state durable s : U64 secret = 42
          state durable closed : Bool = false
          on reveal() -> Result<U64, Reject> {
            if closed {
              declassify s when closed
              reply ok(s)
            } else {
              reply reject
            }
          }
        }
    "#;
    assert!(
        check_source(guarded_if_ok, DEFAULTS).is_ok(),
        "declassify guarded by dominating `if` must pass"
    );

    // H-4 Bypass C: `compose` `expose on` delegating to a child handler whose `ok_type` is `secret`
    // strips `secret` from the external reply and MUST be rejected!
    let compose_strip_ok_secret = r#"
        machine vault {
          state durable key : U64 secret = 99
          on read_key() -> Result<U64 secret, Reject> {
            reply ok(key)
          }
        }
        async compose sys {
          use v : vault
          expose on public_read() -> v.read_key()
        }
    "#;
    assert!(
        matches!(
            check_source(compose_strip_ok_secret, DEFAULTS),
            Err(SpecError::SecretLeakViolation { .. })
        ),
        "H-4 Bypass C (`expose on` stripping secret from child ok_type) MUST be rejected"
    );

    // Verify ALL 41/41 repo specs (including `sealed_auction.wrela` and `zk_commit_proof.wrela`) STILL pass!
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let specs_dir = repo_root.join("specs");
    let mut spec_files = Vec::new();
    fn walk_wrela(dir: &std::path::Path, out: &mut Vec<PathBuf>) {
        for e in fs::read_dir(dir).unwrap().flatten() {
            let p = e.path();
            if p.is_dir() {
                walk_wrela(&p, out);
            } else if p.extension().is_some_and(|ext| ext == "wrela") {
                out.push(p);
            }
        }
    }
    walk_wrela(&specs_dir, &mut spec_files);
    spec_files.sort();
    assert!(
        spec_files.len() >= 54,
        "expected >= 54 repo specs (40 legacy + >= 14 canonical), got {}",
        spec_files.len()
    );
    let mut legacy_checked = 0usize;
    let mut canonical_checked = 0usize;
    for sp in &spec_files {
        let src = fs::read_to_string(sp).unwrap();
        if wrela_spec::canonical::is_canonical_source(src.as_bytes()) {
            wrela_spec::canonical::parse_canonical(src.as_bytes()).unwrap_or_else(|e| {
                panic!("canonical repo spec {} failed parse: {e}", sp.display())
            });
            canonical_checked += 1;
        } else {
            check_file_on_disk(sp, DEFAULTS).unwrap_or_else(|e| {
                panic!("repo spec {} failed check after H-3/H-4: {e}", sp.display())
            });
            legacy_checked += 1;
        }
    }
    assert_eq!(legacy_checked, 39, "expected 39 legacy repo specs");
    assert!(
        canonical_checked >= 15,
        "expected >= 15 canonical repo specs"
    );
}
