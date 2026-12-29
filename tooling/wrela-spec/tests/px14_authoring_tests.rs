//! Comprehensive unit and integration tests for Wave 1 `PX-14`:
//! Tier 2A Hygienic Authoring Frontend & Deterministic Expander (`authoring_v4`).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use wrela_spec::authoring_v4::{
    AuthoringError, ELAB_WITNESS_SCHEMA_VERSION, EMBEDDED_DEFAULTS_WRELA, ExpandOptions,
    InMemoryPackage, MAX_INSTANTIATIONS, MAX_TEMPLATE_DEPTH, expand_authoring_v4,
    expand_authoring_v4_all,
};
use wrela_spec::canonical_v4::{CANONICAL_ONLY_AUTHORITY, parse_canonical_v4};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn stdlib_opts(stdlib: &Path) -> ExpandOptions<'_> {
    ExpandOptions {
        stdlib_dir: Some(stdlib),
        defaults_bytes: Some(EMBEDDED_DEFAULTS_WRELA),
        explicit_packages: BTreeMap::new(),
    }
}

const EXAMPLE_QUEUE_16: &str = r#"
import std.std

template Queue<T, const CAP : U64> {
  state durable items : Seq<T>[0..CAP] = empty_seq()
  state durable count : U64 = 0

  invariant count <= CAP
  invariant len(items) == count

  on enqueue(item : T) -> Result<U64, QueueFull> {
    dom true
    accept iff count < CAP
    changes only items, count
    ensure count' == old(count) + 1
    ensure len(items') == count'
    ensure result == count'
  }

  on dequeue() -> Result<T, QueueEmpty> {
    dom true
    accept iff count > 0
    changes only items, count
    ensure count' == old(count) - 1
    ensure result == old(items)[0]
  }
}

instantiate Queue<U64, 16> as Queue16 {
  deploy {
    target rv64im;
    budget steps <= 8/1*n + 0*log2(n) + 0*n^2 + 128;
    max_effects <= 0;
    max_mem_bytes <= 8192;
    memory_mode private_v1;
  }
}
"#;

const EXAMPLE_QUEUE_64: &str = r#"
import std.std

template <T, const CAP : U64> machine Queue {
  state durable items : Seq<T>[0..CAP] = empty_seq()
  state durable count : U64 = 0

  invariant count <= CAP
  invariant len(items) == count

  on enqueue(item : T) -> Result<U64, QueueFull> {
    dom true
    accept iff count < CAP
    changes only items, count
    ensure count' == old(count) + 1
    ensure len(items') == count'
    ensure result == count'
  }

  on dequeue() -> Result<T, QueueEmpty> {
    dom true
    accept iff count > 0
    changes only items, count
    ensure count' == old(count) - 1
    ensure result == old(items)[0]
  }
}

instantiate Queue<U64, 64> as Queue64 {
  deploy {
    target rv64im;
    budget steps <= 8/1*n + 0*log2(n) + 0*n^2 + 128;
    max_effects <= 0;
    max_mem_bytes <= 8192;
    memory_mode private_v1;
  }
}
"#;

const EXAMPLE_BYTE_FILTER: &str = r#"
import std.std

spec bytes_filter(data : Seq<U8>[0..1024], threshold : U8) -> Seq<U8>[0..1024] {
  dom true
  accept iff true
  ensure result == [b for b in data where b >= threshold]
  tie unique
}

deploy {
  target rv64im;
  budget steps <= 8/1*n + 0*log2(n) + 0*n^2 + 64;
  max_effects <= 0;
  max_mem_bytes <= 16384;
  memory_mode private_v1;
}
"#;

const EXAMPLE_SHORTEST_PATH: &str = r#"
import std.std

type Node = U64 where self < 64
type Path = U64 where self < 256

spec shortest_path(src : Node, dst : Node) -> Option<Path> {
  dom true
  accept iff true
  ensure result == best {
    p : Path
    where connects(p, src, dst)
    minimize (cost(p), hops(p))
    tie lexicographic
    empty None
  }
}

deploy {
  target rv64im;
  budget steps <= 16/1*n + 4*log2(n) + 1*n^2 + 128;
  max_effects <= 0;
  max_mem_bytes <= 16384;
  memory_mode private_v1;
}
"#;

const EXAMPLE_TYPED_TRANSFER: &str = r#"
import std.std

machine typed_transfer {
  state durable accounts : U64 = 16
  state durable balance : Seq<U64>[16..16] = zero_seq(16)

  type Account = U64 where self < accounts

  conserve sum(balance[i] for i in 0..accounts)
  nondecreasing(accounts)
  assume accounts == 16

  on transfer(src : Account, dst : Account, amount : U64) -> Result<U64, TransferErr> {
    dom amount > 0
    accept iff src != dst && balance[src] >= amount && balance[dst] + amount >= balance[dst]
    changes only balance
    ensure balance'[src] == old(balance)[src] - amount
    ensure balance'[dst] == old(balance)[dst] + amount
    ensure forall k in 0..accounts: (k != src && k != dst) -> balance'[k] == old(balance)[k]
    ensure result == balance'[dst]
  }
}

deploy {
  target rv64im;
  budget steps <= 8/1*n + 0*log2(n) + 0*n^2 + 128;
  max_effects <= 0;
  max_mem_bytes <= 8192;
  memory_mode private_v1;
}
"#;

const EXAMPLE_ORDER_BOOK: &str = r#"
import std.std

machine order_book {
  state durable orders : Seq<Order>[0..64] = empty_seq()
  state durable next_arrival : U64 = 0

  view book() = [o for o in orders where o.active] order by (price, arrival) tie order_id_asc

  nondecreasing(next_arrival)

  on snapshot() -> Result<Seq<Order>[0..64], BookErr> {
    dom true
    accept iff true
    changes only
    ensure result == book()
  }

  on place(order_id : U64, price : U64, qty : U64) -> Result<U64, BookErr> {
    dom qty > 0
    accept iff len(orders) < 64
    changes only orders, next_arrival
    ensure next_arrival' == old(next_arrival) + 1
    ensure len(orders') == len(old(orders)) + 1
    ensure result == old(next_arrival)
  }
}

deploy {
  target rv64im;
  budget steps <= 8/1*n + 4*log2(n) + 1*n^2 + 128;
  max_effects <= 0;
  max_mem_bytes <= 16384;
  memory_mode private_v1;
}
"#;

#[test]
fn five_required_examples_expand_deterministically_and_idempotently() {
    let stdlib = repo_root().join("stdlib");
    let opts = stdlib_opts(&stdlib);

    let q16 = expand_authoring_v4(EXAMPLE_QUEUE_16.as_bytes(), &opts).unwrap();
    let q64 = expand_authoring_v4(EXAMPLE_QUEUE_64.as_bytes(), &opts).unwrap();
    let bf = expand_authoring_v4(EXAMPLE_BYTE_FILTER.as_bytes(), &opts).unwrap();
    let sp = expand_authoring_v4(EXAMPLE_SHORTEST_PATH.as_bytes(), &opts).unwrap();
    let tr = expand_authoring_v4(EXAMPLE_TYPED_TRANSFER.as_bytes(), &opts).unwrap();
    let ob = expand_authoring_v4(EXAMPLE_ORDER_BOOK.as_bytes(), &opts).unwrap();

    // Queue<U64, 16> vs Queue<U64, 64> MUST produce distinct BehaviorIds and capacities!
    assert_ne!(
        q16.behavior_id, q64.behavior_id,
        "Queue<U64, 16> and Queue<U64, 64> must have distinct BehaviorIds"
    );
    assert!(q16.canonical_source.contains("Seq<U64>[0..16]"));
    assert!(q64.canonical_source.contains("Seq<U64>[0..64]"));
    assert!(q16.canonical_source.contains("transition Queue16"));
    assert!(q64.canonical_source.contains("transition Queue64"));

    // Stable byte filter preserves duplicates & order via count + prefix-rank bijection!
    assert!(bf.canonical_source.contains("count ("));
    assert!(bf.canonical_source.contains("forall ("));
    assert!(bf.canonical_source.contains("exists ("));
    assert!(
        bf.obligations
            .required_proofs
            .iter()
            .any(|p| p == "StableOrderComprehension")
    );

    // Shortest-path lowers `best` + refinements + tie lexicographic + explicit empty None!
    assert!(sp.canonical_source.contains("tie lexicographic;"));
    assert!(sp.canonical_source.contains("(src < 64)"));
    assert!(sp.canonical_source.contains("(dst < 64)"));
    assert!(sp.canonical_source.contains("match (result)"));
    assert!(
        sp.obligations
            .required_proofs
            .iter()
            .any(|p| p == "OptimalityAndTiePolicy")
    );

    // Typed transfer lowers Account refinement, closed frame, relational conservation, nondecreasing, assume!
    assert!(tr.canonical_source.contains("(src < accounts)"));
    assert!(tr.canonical_source.contains("(dst < accounts)"));
    assert!(tr.canonical_source.contains("changes only balance;"));
    assert!(tr.canonical_source.contains("conserve (sum ("));
    assert!(tr.canonical_source.contains("next(balance)"));
    assert!(tr.canonical_source.contains("old(balance)"));
    assert!(
        tr.obligations
            .env_assumptions
            .iter()
            .any(|a| a.contains("[ASSUMED]") && a.contains("accounts == 16"))
    );

    // Order-book view lowers price -> arrival -> order_id_asc tie-breaker!
    assert!(ob.canonical_source.contains(".price"));
    assert!(ob.canonical_source.contains(".arrival"));
    assert!(ob.canonical_source.contains(".order_id"));
    assert!(
        ob.obligations
            .exposed_choices
            .iter()
            .any(|c| c.contains("order_id_asc"))
    );

    // Every expanded bundle must parse cleanly as Canonical v4, carry honest canonical_only
    // authority, pass linear witness verification, and be strictly idempotent!
    for (label, exp) in [
        ("Queue16", &q16),
        ("Queue64", &q64),
        ("bytes_filter", &bf),
        ("shortest_path", &sp),
        ("typed_transfer", &tr),
        ("order_book", &ob),
    ] {
        assert_eq!(exp.source_authority, CANONICAL_ONLY_AUTHORITY);
        assert!(!exp.authored_certified);
        assert_eq!(exp.derivation.schema_version, ELAB_WITNESS_SCHEMA_VERSION);
        assert!(!exp.import_lock.is_empty(), "{label} must lock std import");
        assert!(!exp.source_map.is_empty(), "{label} must emit source_map");
        assert!(
            !exp.derivation.steps.is_empty(),
            "{label} must emit derivation steps"
        );
        exp.verify_witness_consistency()
            .unwrap_or_else(|e| panic!("{label} witness check failed: {e}"));
        parse_canonical_v4(exp.canonical_source.as_bytes())
            .unwrap_or_else(|e| panic!("{label} canonical_v4 reparse failed: {e}"));

        // Idempotence: expand(expand(x).canonical_source) == expand(x) on canonical output & TLVs!
        let re = expand_authoring_v4(exp.canonical_source.as_bytes(), &opts)
            .unwrap_or_else(|e| panic!("{label} idempotent re-expand failed: {e}"));
        assert_eq!(
            re.canonical_source, exp.canonical_source,
            "{label} canonical_source not idempotent"
        );
        assert_eq!(
            re.behavior_tlv, exp.behavior_tlv,
            "{label} behavior_tlv not idempotent"
        );
        assert_eq!(
            re.deploy_tlv, exp.deploy_tlv,
            "{label} deploy_tlv not idempotent"
        );
        assert_eq!(re.source_authority, CANONICAL_ONLY_AUTHORITY);
        assert!(!re.authored_certified);

        // Second re-expand of canonical output also has identical BehaviorId & DeployId!
        let re2 = expand_authoring_v4(re.canonical_source.as_bytes(), &opts).unwrap();
        assert_eq!(re2.canonical_source, re.canonical_source);
        assert_eq!(re2.behavior_id, re.behavior_id);
        assert_eq!(re2.deploy_id, re.deploy_id);
    }
}

#[test]
fn determinism_and_surface_features_matrix_views_grouping_approx_release() {
    let stdlib = repo_root().join("stdlib");
    let opts = stdlib_opts(&stdlib);

    // 1. Matrix<T, const R : U64, const C : U64>, derived view with sum, grouping, distinct, approximation!
    let src = r#"
import std.time

type Matrix<T, const R : U64, const C : U64> = Seq<Seq<T>[C]>[R]
type Key = U64 where self < 32

view total(k : Key) = sum(e.diff for e in entries where e.key == k)

spec approx_route(m : Matrix<U64, 4, 8>, entries : Seq<Entry>[0..64], k : Key) -> U64 {
  dom true
  accept iff true
  ensure feasible(result) && cost(result) <= 11/10 * optimum
  ensure total(k) == sum(e.diff for e in entries group by e.key)[k]
  tie any
}
"#;
    let e1 = expand_authoring_v4(src.as_bytes(), &opts).unwrap();
    let e2 = expand_authoring_v4(src.as_bytes(), &opts).unwrap();
    assert_eq!(e1, e2, "expansion must be 100% deterministic");
    assert!(e1.canonical_source.contains("Seq<Seq<U64>[8..8]>[4..4]"));
    assert!(e1.canonical_source.contains("rat(11 / 10)"));
    // Transitive import lock: `std.time` depends on `std`!
    assert_eq!(e1.import_lock.len(), 2);
    assert!(
        e1.obligations
            .required_proofs
            .iter()
            .any(|p| p == "ApproximationBound")
    );
    assert!(
        e1.obligations
            .exposed_choices
            .iter()
            .any(|c| c.contains("any"))
    );

    // 2. Release projection, unique, preserves, nonincreasing, distinct!
    let src2 = r#"
machine auction {
  state secret bids : Seq<U64>[0..16] = empty_seq()
  state durable remaining : U64 = 100
  state durable closed : Bool = false

  unique(bids)
  preserves(remaining <= 100)
  nonincreasing(remaining)
  release winner_only on close when closed reveal max_bid(bids)

  on close() -> Result<U64, AuctionErr> {
    dom true
    accept iff !closed
    changes only closed
    ensure closed' == true
    ensure result == max_bid(bids)
  }
}
"#;
    let a = expand_authoring_v4(src2.as_bytes(), &opts).unwrap();
    assert!(a.canonical_source.contains("release winner_only on close"));
    assert!(
        a.obligations
            .required_proofs
            .iter()
            .any(|p| p == "ReleaseDeclassifyingNonInterference")
    );
    assert!(
        a.obligations
            .required_proofs
            .iter()
            .any(|p| p == "MonotonicityPreservation")
    );
}

#[test]
fn reject_circular_templates_direct_and_mutual() {
    let opts = ExpandOptions::default();

    // Direct self-cycle: A -> A
    let direct = r#"
template LoopA<const N : U64> {
  instantiate LoopA<N> as sub
}
instantiate LoopA<4> as Top {}
"#;
    let err = expand_authoring_v4(direct.as_bytes(), &opts).unwrap_err();
    match err {
        AuthoringError::CircularTemplate { cycle, .. } => {
            assert_eq!(cycle, vec!["LoopA", "LoopA"]);
        }
        other => panic!("expected CircularTemplate, got {other:?}"),
    }

    // Mutual cycle: A -> B -> A
    let mutual = r#"
template Alpha<T, const N : U64> {
  instantiate Beta<T, N> as b_sub
}
template Beta<T, const N : U64> {
  instantiate Alpha<T, N> as a_sub
}
instantiate Alpha<U64, 8> as Root {}
"#;
    let err = expand_authoring_v4(mutual.as_bytes(), &opts).unwrap_err();
    match err {
        AuthoringError::CircularTemplate { cycle, .. } => {
            assert_eq!(cycle, vec!["Alpha", "Beta", "Alpha"]);
        }
        other => panic!("expected CircularTemplate for A->B->A, got {other:?}"),
    }
}

#[test]
fn hygienic_alpha_renaming_prevents_capture_and_rejects_capture_leak() {
    let opts = ExpandOptions::default();

    // 1. Safe caller variable with SAME name as view-internal `let tmp` and `forall i` binders
    //    -> MUST be hygienically alpha-renamed (`__hyg_`), NEVER captured!
    let safe_src = r#"
view compute(k : U64) = let tmp = 42 in (forall i in 0..4: (k + tmp + i) >= 0)

spec caller(tmp : U64, i : U64) -> Bool {
  dom tmp < 100 && i < 100
  accept iff true
  ensure result == compute(tmp + i)
}
"#;
    let exp = expand_authoring_v4(safe_src.as_bytes(), &opts).unwrap();
    assert!(
        exp.canonical_source.contains("tmp__hyg_"),
        "expected internal `let tmp` binder to be hygienically alpha-renamed:\n{}",
        exp.canonical_source
    );
    assert!(
        exp.canonical_source.contains("i__hyg_"),
        "expected internal `forall i` binder to be hygienically alpha-renamed:\n{}",
        exp.canonical_source
    );
    // Caller's `(tmp + i)` MUST remain intact inside the body (NOT replaced by `tmp__hyg_` / `i__hyg_`)!
    assert!(
        exp.canonical_source.contains("(tmp + i)"),
        "caller expression `(tmp + i)` must not be captured:\n{}",
        exp.canonical_source
    );
    assert!(
        exp.derivation
            .steps
            .iter()
            .any(|s| s.rule == "hygienic_alpha_rename"),
        "hygienic alpha-renaming must be recorded in ElaborationWitness"
    );

    // 2. Hostile variable capture attempt: caller tries to reference template-internal `let secret_tmp`
    //    that is NOT in caller scope -> MUST be explicitly rejected with CaptureViolation!
    let hostile_src = r#"
template Boxed<T, const CAP : U64> {
  state durable count : U64 = 0
  on inc(x : T) -> Result<U64, Err> {
    dom true
    accept iff count < CAP
    changes only count
    ensure let secret_tmp = 1 in (count' == old(count) + secret_tmp)
  }
}

instantiate Boxed<U64, 16> as BadBox {
  invariant secret_tmp == 1
}
"#;
    let err = expand_authoring_v4(hostile_src.as_bytes(), &opts).unwrap_err();
    assert!(
        matches!(err, AuthoringError::CaptureViolation { ref name, .. } if name == "secret_tmp"),
        "expected CaptureViolation for 'secret_tmp', got {err:?}"
    );
}

#[test]
fn reject_uninstantiated_bounds_non_const_args_and_forward_scope() {
    let opts = ExpandOptions::default();

    // 1. Uninstantiated template (no instantiate decl)
    let uninst_tmpl = r#"
template Queue<T, const CAP : U64> {
  state durable count : U64 = 0
}
"#;
    assert!(matches!(
        expand_authoring_v4(uninst_tmpl.as_bytes(), &opts),
        Err(AuthoringError::UninstantiatedBound { .. })
    ));

    // 2. Uninstantiated const bound inside Seq<U64>[0..UNBOUND_N]
    let unbound_const = r#"
spec bad_seq(xs : Seq<U64>[0..UNBOUND_N]) -> U64 {
  dom true
  accept iff true
  ensure result == len(xs)
}
"#;
    assert!(matches!(
        expand_authoring_v4(unbound_const.as_bytes(), &opts),
        Err(AuthoringError::UninstantiatedBound { .. })
    ));

    // 3. Executable code in template const argument -> rejected!
    let exec_arg = r#"
template Queue<T, const CAP : U64> {
  state durable count : U64 = 0
}
instantiate Queue<U64, compute_cap(16)> as BadQueue {}
"#;
    assert!(matches!(
        expand_authoring_v4(exec_arg.as_bytes(), &opts),
        Err(AuthoringError::NonConstTemplateArg { .. })
    ));

    // 4. Forward-referenced dependent refinement -> ScopeError!
    let fwd_ref = r#"
type BoundedIdx = U64 where self < limit
spec bad_order(idx : BoundedIdx, limit : U64) -> U64 {
  dom true
  accept iff true
  ensure result == idx
}
"#;
    assert!(matches!(
        expand_authoring_v4(fwd_ref.as_bytes(), &opts),
        Err(AuthoringError::ScopeError { .. })
    ));
}

#[test]
fn reject_runaway_expansion_depth_count_and_size() {
    let opts = ExpandOptions::default();

    // 1. Nesting depth > MAX_TEMPLATE_DEPTH (32)
    let mut deep_src = String::new();
    for d in 0..=(MAX_TEMPLATE_DEPTH + 1) {
        deep_src.push_str(&format!("template T{d}<const N : U64> {{\n"));
        if d <= MAX_TEMPLATE_DEPTH {
            deep_src.push_str(&format!("  instantiate T{}<N> as sub\n", d + 1));
        } else {
            deep_src.push_str("  state durable x : U64 = 0\n");
        }
        deep_src.push_str("}\n");
    }
    deep_src.push_str("instantiate T0<1> as Root {}\n");
    let err_depth = expand_authoring_v4(deep_src.as_bytes(), &opts).unwrap_err();
    assert!(
        matches!(
            err_depth,
            AuthoringError::RunawayExpansion {
                kind: "template_nesting_depth",
                ..
            }
        ),
        "expected template_nesting_depth RunawayExpansion, got {err_depth:?}"
    );

    // 2. Instantiation count > MAX_INSTANTIATIONS (64)
    let mut wide_src = String::from("template Leaf<const K : U64> { state durable v : U64 = K }\n");
    for i in 0..=(MAX_INSTANTIATIONS) {
        wide_src.push_str(&format!("instantiate Leaf<{i}> as L{i} {{}}\n"));
    }
    let err_count = expand_authoring_v4_all(wide_src.as_bytes(), &opts).unwrap_err();
    assert!(
        matches!(
            err_count,
            AuthoringError::RunawayExpansion {
                kind: "instantiation_count",
                ..
            }
        ),
        "expected instantiation_count RunawayExpansion, got {err_count:?}"
    );

    // 3. Expanded size > 256 KiB cap (exponentially amplified via chained views!)
    let mut big_src = String::from("view v0(x : U64) = (x + 1)\n");
    for k in 1..=14 {
        big_src.push_str(&format!(
            "view v{k}(x : U64) = (v{}(x) + v{}(x))\n",
            k - 1,
            k - 1
        ));
    }
    big_src.push_str(
        "spec blowup(x : U64) -> U64 { dom true accept iff true ensure result == v14(x) }\n",
    );
    let err_size = expand_authoring_v4(big_src.as_bytes(), &opts).unwrap_err();
    assert!(
        matches!(
            err_size,
            AuthoringError::RunawayExpansion {
                kind: "expanded_size_bytes" | "tlv_size_bytes",
                ..
            }
        ),
        "expected size RunawayExpansion, got {err_size:?}"
    );
}

#[test]
fn reject_ambiguous_empty_objective_and_missing_order_tie() {
    let opts = ExpandOptions::default();

    // Missing `empty` clause in `best { ... }` -> strictly rejected!
    let ambig_best = r#"
type Path = U64 where self < 64
spec bad_best(src : U64, dst : U64) -> Option<Path> {
  dom true
  accept iff true
  ensure result == best {
    p : Path
    where connects(p, src, dst)
    minimize (cost(p), hops(p))
    tie lexicographic
  }
}
"#;
    assert!(matches!(
        expand_authoring_v4(ambig_best.as_bytes(), &opts),
        Err(AuthoringError::AmbiguousEmptyObjective { .. })
    ));

    // Missing `tie` policy in `order by (...)` -> strictly rejected!
    let ambig_order = r#"
machine bad_book {
  state durable orders : Seq<Order>[0..32] = empty_seq()
  view book() = orders order by (price, arrival)
  on snap() -> Result<Seq<Order>[0..32], Err> {
    dom true
    accept iff true
    changes only
    ensure result == book()
  }
}
"#;
    assert!(matches!(
        expand_authoring_v4(ambig_order.as_bytes(), &opts),
        Err(AuthoringError::AmbiguousTiePolicy { .. })
    ));
}

#[test]
fn ten_generic_instantiations_and_in_memory_import_pinning() {
    let mut explicit = BTreeMap::new();
    explicit.insert(
        "acme.math".into(),
        InMemoryPackage {
            package_name: "acme.math".into(),
            version: "1.2.0".into(),
            source_bytes: b"vocab AcmeMath { def id(x : U64) -> U64 = x }\n".to_vec(),
            deps: Vec::new(),
        },
    );
    let opts = ExpandOptions {
        stdlib_dir: None,
        defaults_bytes: Some(EMBEDDED_DEFAULTS_WRELA),
        explicit_packages: explicit,
    };

    let mut src = String::from(
        r#"
import acme.math

template Queue<T, const CAP : U64> {
  state durable items : Seq<T>[0..CAP] = empty_seq()
  state durable count : U64 = 0
  invariant count <= CAP
  on push(v : T) -> Result<U64, Full> {
    dom true
    accept iff count < CAP
    changes only items, count
    ensure count' == old(count) + 1
    ensure result == count'
  }
}
"#,
    );
    for i in 1..=10 {
        let cap = i * 8;
        src.push_str(&format!(
            "instantiate Queue<U64, {cap}> as Queue{cap} {{}}\n"
        ));
    }
    let all = expand_authoring_v4_all(src.as_bytes(), &opts).unwrap();
    assert_eq!(all.len(), 10);
    let unique_bids: std::collections::BTreeSet<_> = all.iter().map(|e| e.behavior_id).collect();
    assert_eq!(
        unique_bids.len(),
        10,
        "all 10 distinct Queue capacities must yield 10 distinct BehaviorIds"
    );
    for exp in &all {
        assert_eq!(exp.import_lock.len(), 1);
        assert_eq!(exp.import_lock[0].package_name, "acme.math");
        assert_eq!(exp.source_authority, CANONICAL_ONLY_AUTHORITY);
        assert!(!exp.authored_certified);
        exp.verify_witness_consistency().unwrap();
    }
}

#[test]
fn best_maximize_reject_birel_compose_and_import_errors() {
    let opts = ExpandOptions::default();

    // 1. `best` with `maximize` and `empty Reject(NoBid)` + `birel` + `compose`
    let max_src = r#"
type Bid = U64 where self < 128
spec best_bid(min_price : U64) -> Bid {
  dom true
  accept iff true
  ensure result == best {
    b : Bid
    where b >= min_price
    maximize b
    tie largest
    empty Reject(NoBid)
  }
}
"#;
    let mb = expand_authoring_v4(max_src.as_bytes(), &opts).unwrap();
    assert!(mb.canonical_source.contains("tie largest;"));
    assert!(
        mb.obligations
            .rejected_domain
            .iter()
            .any(|r| r.contains("Reject(NoBid)"))
    );
    parse_canonical_v4(mb.canonical_source.as_bytes()).unwrap();

    let birel_src = r#"
birel add1(a : U64 <-> b : U64) {
  dom_fwd a < 100
  dom_inv b > 0 && b <= 100
  canon_a a < 100
  canon_b b > 0 && b <= 100
  rel b == a + 1
}
"#;
    let br = expand_authoring_v4(birel_src.as_bytes(), &opts).unwrap();
    assert_eq!(br.kind, "birel");
    parse_canonical_v4(br.canonical_source.as_bytes()).unwrap();

    // 2. Missing import fails closed
    let missing_imp = "import nonexistent.pkg\nspec f(x : U64) -> U64 { dom true accept iff true ensure result == x }\n";
    assert!(matches!(
        expand_authoring_v4(missing_imp.as_bytes(), &opts),
        Err(AuthoringError::ImportError { .. })
    ));

    // 3. Cyclic explicit package import fails closed
    let mut cyc = BTreeMap::new();
    cyc.insert(
        "p.a".into(),
        InMemoryPackage {
            package_name: "p.a".into(),
            version: "1.0.0".into(),
            source_bytes: b"vocab A { def f(x : U64) -> U64 = x }\n".to_vec(),
            deps: vec!["p.b".into()],
        },
    );
    cyc.insert(
        "p.b".into(),
        InMemoryPackage {
            package_name: "p.b".into(),
            version: "1.0.0".into(),
            source_bytes: b"vocab B { def g(x : U64) -> U64 = x }\n".to_vec(),
            deps: vec!["p.a".into()],
        },
    );
    let cyc_opts = ExpandOptions {
        stdlib_dir: None,
        defaults_bytes: Some(EMBEDDED_DEFAULTS_WRELA),
        explicit_packages: cyc,
    };
    let cyc_src =
        "import p.a\nspec f(x : U64) -> U64 { dom true accept iff true ensure result == x }\n";
    assert!(matches!(
        expand_authoring_v4(cyc_src.as_bytes(), &cyc_opts),
        Err(AuthoringError::ImportError { .. })
    ));
}
