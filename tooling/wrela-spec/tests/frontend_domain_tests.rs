use std::fs;
use std::path::{Path, PathBuf};

use wrela_spec::*;

const DEFAULTS: &[u8] = include_bytes!("../../../wrela/defaults.wrela");

const AUTHORED_RMQ_PG_WORKER_FIXTURE: &str = r#"
import Postgres
import RabbitMQ

machine rmq_pg_worker {
  label "Idempotent worker persisting RabbitMQ deliveries to Postgres with commit-before-ACK"

  use vocab Postgres
  use vocab RabbitMQ

  param max_msg_id : U64 = 64

  state durable processed_ids : Bitset<64> = 0
  state durable committed_val : Array<U64>[64]
  state durable write_count : Array<U64>[64]

  state ephemeral has_inflight : Bool = false
  state ephemeral inflight_tag : U64 = 0
  state ephemeral inflight_msg : U64 = 0
  state ephemeral inflight_payload : U64 = 0

  invariant forall m in 0..max_msg_id: write_count[m] <= 1
  invariant forall m in 0..max_msg_id: (write_count[m] == 1) <-> bit(processed_ids, m)
  invariant !has_inflight -> (inflight_tag == 0)
  invariant has_inflight -> (inflight_tag > 0 && inflight_msg < max_msg_id && !bit(processed_ids, inflight_msg))
  invariant forall tx in 1..1000000:
    always((has_inflight && inflight_tag == tx) -> happens_before(pg_commit(tx), rmq_ack(tx)))

  on begin_delivery(delivery_tag : U64, msg_id : U64, payload : U64) -> Result<Unit, Reject> {
    label "Start a parameterized Postgres transaction for an unseen RabbitMQ message without ACKing yet"
    require !has_inflight
    require delivery_tag > 0
    require msg_id < max_msg_id
    require !bit(processed_ids, msg_id)
    next has_inflight = true
    next inflight_tag = delivery_tag
    next inflight_msg = msg_id
    next inflight_payload = payload
    emit pg_begin(delivery_tag)
    emit pg_upsert_if_absent(delivery_tag, msg_id, payload)
    emit pg_commit(delivery_tag)
    reply ok(())
  }

  on ack_duplicate(delivery_tag : U64, msg_id : U64) -> Result<Unit, Reject> {
    label "Idempotently ACK already-processed duplicate deliveries with zero Postgres writes"
    require delivery_tag > 0
    require msg_id < max_msg_id
    require bit(processed_ids, msg_id)
    emit rmq_ack(delivery_tag)
    reply ok(())
  }

  on on_pg_commit_result(tx_id : U64, outcome : PgCommitOutcome) -> Result<Unit, Reject> {
    label "ACK RabbitMQ strictly after Postgres Committed; rollback and requeue on deadlock or timeout"
    require has_inflight
    require tx_id == inflight_tag
    if outcome == PgCommitOutcome::Committed {
      next processed_ids = set_bit(processed_ids, inflight_msg)
      next committed_val[inflight_msg] = inflight_payload
      next write_count[inflight_msg] = write_count[inflight_msg] + 1
      next has_inflight = false
      next inflight_tag = 0
      emit rmq_ack(tx_id)
      reply ok(())
    } else {
      next has_inflight = false
      next inflight_tag = 0
      emit pg_rollback(tx_id)
      emit rmq_nack_requeue(tx_id)
      reply ok(())
    }
  }
}

deploy rmq_pg_worker {
  budget steps <= 512
  budget effects <= 4
  target(rv64im_zbb)
  telemetry {
    retention = 7 days
    max_size = 1 GiB
    replays = on_divergence_or_reject
    sink = local_ring
  }
}
"#;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn collect_wrela_files(dir: &Path, out: &mut Vec<PathBuf>) {
    if !dir.exists() {
        return;
    }
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", dir.display()))
        .map(|entry| entry.unwrap().path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect_wrela_files(&path, out);
        } else if path.extension().and_then(|s| s.to_str()) == Some("wrela") {
            out.push(path);
        }
    }
}

// ---------------------------------------------------------------------------
// 1. ALL 58/58 .wrela files parse cleanly under the unified LL(2) grammar
// ---------------------------------------------------------------------------

#[test]
fn all_58_repo_wrela_files_parse_cleanly() {
    let root = repo_root();
    let mut files = Vec::new();
    collect_wrela_files(&root.join("specs"), &mut files);
    collect_wrela_files(&root.join("cas_seed"), &mut files);

    assert!(
        files.len() >= 58,
        "expected at least 58 .wrela files across specs/ and cas_seed/, found {}",
        files.len()
    );

    for path in &files {
        let rel = path
            .strip_prefix(&root)
            .unwrap_or(path)
            .to_string_lossy()
            .into_owned();
        let src = fs::read_to_string(path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
        if rel.contains("unsupported_forbidden_float") {
            assert!(
                canonical::parse_canonical(src.as_bytes()).is_err(),
                "intentional forbidden-float refusal fixture {rel} must fail canonical parsing"
            );
            continue;
        }
        if canonical::is_canonical_source(src.as_bytes()) {
            let _bundle = canonical::parse_canonical(src.as_bytes())
                .unwrap_or_else(|e| panic!("canonical parser failed on {rel}: {e}"));
            continue;
        }
        if authoring::is_authoring_source(src.as_bytes()) {
            let stdlib_dir = root.join("stdlib");
            let opts = authoring::ExpandOptions {
                stdlib_dir: Some(&stdlib_dir),
                defaults_bytes: Some(DEFAULTS),
                explicit_packages: std::collections::BTreeMap::new(),
            };
            let _expanded =
                authoring::expand_authoring(src.as_bytes(), &opts).unwrap_or_else(|e| {
                    panic!(
                        "authoring expander failed on {}: {e}",
                        path.strip_prefix(&root).unwrap_or(path).display()
                    )
                });
            continue;
        }
        let ast = parse_source(&src).unwrap_or_else(|e| {
            panic!(
                "unified LL(2) parser failed on {}: {e}",
                path.strip_prefix(&root).unwrap_or(path).display()
            )
        });
        assert!(
            !ast.items.is_empty(),
            "parsed AST for {} must be non-empty",
            path.display()
        );
    }
}

// ---------------------------------------------------------------------------
// 2. ALL 11 base specs + ALL 30 extended specs (41/41) pass check_source
// ---------------------------------------------------------------------------

// Exact set of 11 classic base specifications (which preserve pure v2 mode and
// `WrelaCore.Constitution.Bridge` challenges after `specs/` domain reorganization).
const PURE_BASE_SPECS: &[&str] = &[
    "array_contains.wrela",
    "binary_search.wrela",
    "dot_product.wrela",
    "echo_ledger.wrela",
    "is_sorted.wrela",
    "ledger.wrela",
    "payment_gateway.wrela",
    "rate_limiter.wrela",
    "search_argmax.wrela",
    "search_argmin.wrela",
    "seats.wrela",
];

fn is_pure_base_spec(path: &Path) -> bool {
    path.file_name()
        .and_then(|s| s.to_str())
        .is_some_and(|name| PURE_BASE_SPECS.contains(&name))
}

#[test]
fn all_41_valid_specs_check_cleanly() {
    let root = repo_root();
    let mut all_files = Vec::new();
    collect_wrela_files(&root.join("specs"), &mut all_files);

    let mut legacy_files = Vec::new();
    let mut canonical_files = Vec::new();
    for path in all_files {
        let src = fs::read_to_string(&path).unwrap();
        if canonical::is_canonical_source(src.as_bytes()) {
            canonical_files.push((path, src));
        } else {
            legacy_files.push((path, src));
        }
    }

    assert_eq!(
        legacy_files.len(),
        39,
        "expected 11 base + 28 legacy extended = 39 legacy specs under specs/, found {}",
        legacy_files.len()
    );
    assert!(
        canonical_files.len() >= 15,
        "expected at least 15 canonical specs under specs/, found {}",
        canonical_files.len()
    );

    for (path, src) in &canonical_files {
        let rel = path.strip_prefix(&root).unwrap_or(path);
        let bundle = canonical::parse_canonical(src.as_bytes()).unwrap_or_else(|e| {
            panic!(
                "canonical::parse_canonical failed on {}: {e}",
                rel.display()
            )
        });
        assert!(!bundle.behavior.name().is_empty());
        assert!(
            bundle.deploy.is_some(),
            "canonical spec {} must include deploy",
            rel.display()
        );
    }

    let mut base_count = 0usize;
    let mut ext_count = 0usize;

    for (path, src) in &legacy_files {
        let rel = path.strip_prefix(&root).unwrap_or(path);
        let checked = check_source(src, DEFAULTS)
            .unwrap_or_else(|e| panic!("check_source failed on {}: {e}", rel.display()));

        assert!(
            !checked.name().is_empty(),
            "checked spec {} must have a non-empty name",
            rel.display()
        );
        assert!(
            !checked.canonical_behavior.is_empty(),
            "checked spec {} must produce canonical_behavior",
            rel.display()
        );
        assert!(
            !checked.english_audit.is_empty(),
            "checked spec {} must produce english_audit",
            rel.display()
        );
        assert!(
            !checked.encode_behavior_wire().is_empty(),
            "checked spec {} must produce behavior wire",
            rel.display()
        );
        assert!(
            !checked.encode_deploy_wire().is_empty(),
            "checked spec {} must produce deploy wire",
            rel.display()
        );

        if !is_pure_base_spec(path) {
            ext_count += 1;
            assert!(
                checked.spec_meta.is_extended,
                "extended spec {} must set spec_meta.is_extended",
                rel.display()
            );
        } else {
            base_count += 1;
            assert!(
                !checked.spec_meta.is_extended,
                "base spec {} must preserve pure v2 mode",
                rel.display()
            );
        }
    }

    assert_eq!(base_count, 11, "expected 11 base specs");
    assert_eq!(ext_count, 28, "expected 28 legacy extended specs");
}

// ---------------------------------------------------------------------------
// 3. Adversarial static rejections (linearity, productivity, secrecy, floats, vacuity, budget)
// ---------------------------------------------------------------------------

#[test]
fn adversarial_static_rejections_linearity_productivity_secrecy_vacuity_budget_floats() {
    // Core #3 linear double-use (machine handler)
    let lin_double = include_str!("../../../cas_seed/cheats/memory_safety/linear_double_use.wrela");
    assert!(
        matches!(
            check_source(lin_double, DEFAULTS),
            Err(SpecError::LinearDoubleUse { ref name, .. }) if name == "buf"
        ),
        "linear_double_use.wrela must be rejected with LinearDoubleUse"
    );

    // Core #3 linear leak (machine handler drops unused linear handle)
    let lin_leak = include_str!("../../../cas_seed/cheats/memory_safety/linear_leak.wrela");
    assert!(
        matches!(
            check_source(lin_leak, DEFAULTS),
            Err(SpecError::LinearLeak { ref name, .. }) if name == "buf"
        ),
        "linear_leak.wrela must be rejected with LinearLeak"
    );

    // Core #3 quantum no-cloning linear double-use (pure spec duplicates linear Qubit)
    let q_clone = include_str!("../../../cas_seed/cheats/targets/quantum_cloning_cheat.wrela");
    assert!(
        matches!(
            check_source(q_clone, DEFAULTS),
            Err(SpecError::LinearDoubleUse { ref name, .. }) if name == "q"
        ),
        "quantum_cloning_cheat.wrela must be rejected with LinearDoubleUse"
    );

    // Core #1 non-productive stream (`within unbounded steps` / `budget steps <= 0`)
    let non_prod = include_str!("../../../cas_seed/cheats/extended/non_productive_stream.wrela");
    assert!(
        matches!(
            check_source(non_prod, DEFAULTS),
            Err(SpecError::NonProductiveStream { .. })
        ),
        "non_productive_stream.wrela must be rejected with NonProductiveStream"
    );

    // Omitted `within ... steps` and `within 0 steps` also rejected as NonProductiveStream
    let missing_within = r#"
        stream missing_bound {
          input x : Array<U64>[1..8]
          output y : U64
          on chunk {
            ensure y == x[0]
            reply y
          }
        }
    "#;
    assert!(matches!(
        check_source(missing_within, DEFAULTS),
        Err(SpecError::NonProductiveStream { .. })
    ));

    let zero_within = r#"
        stream zero_bound {
          input x : Array<U64>[1..8]
          output y : U64
          on chunk {
            ensure y == x[0]
            reply y
          }
          within 0 steps
        }
    "#;
    assert!(matches!(
        check_source(zero_within, DEFAULTS),
        Err(SpecError::NonProductiveStream { .. })
    ));

    // Core #3 static secrecy leak checks
    let sec_branch = include_str!("../../../cas_seed/cheats/extended/secret_branch_leak.wrela");
    assert!(
        matches!(
            check_source(sec_branch, DEFAULTS),
            Err(SpecError::SecretLeakViolation { .. })
        ),
        "secret_branch_leak.wrela must be rejected with SecretLeakViolation"
    );

    let spectre = include_str!("../../../cas_seed/cheats/memory_safety/spectre_leak.wrela");
    assert!(
        matches!(
            check_source(spectre, DEFAULTS),
            Err(SpecError::SecretLeakViolation { .. })
        ),
        "spectre_leak.wrela must be rejected with SecretLeakViolation"
    );

    // v2/v3 vacuous & zero-budget cheats
    let vac = include_str!("../../../cas_seed/cheats/vacuous_spec.wrela");
    assert!(matches!(
        check_source(vac, DEFAULTS),
        Err(SpecError::DeadGuard { .. })
    ));

    let zb = include_str!("../../../cas_seed/cheats/zero_budget.wrela");
    assert!(matches!(
        check_source(zb, DEFAULTS),
        Err(SpecError::InvalidDomain { .. })
    ));

    // Zero IEEE-754 floats forever: decimal, scientific, leading-dot, and NaN all lex-rejected!
    for float_src in [
        "spec f { input x : U64 output y : U64 ensure y == 3.14 }",
        "spec f { input x : U64 output y : U64 ensure y == 1e-3 }",
        "spec f { input x : U64 output y : U64 ensure y == 2E+5 }",
        "spec f { input x : U64 output y : U64 ensure y == 1e5 }",
        "spec f { input x : U64 output y : U64 ensure y == .5 }",
        "spec f { input x : U64 output y : U64 ensure y == NaN }",
    ] {
        assert!(
            matches!(
                check_source(float_src, DEFAULTS),
                Err(SpecError::Lex {
                    kind: LexErrorKind::FloatLiteralForbidden,
                    ..
                })
            ),
            "float literal source must be rejected with FloatLiteralForbidden: {float_src}"
        );
    }

    // Core #8 self-referential stratification violation (`L >= M`) rejected!
    let self_ref = r#"
        stratified level 1
        spec paradox {
          input s : Spec<1>
          input raw_in : Bytes[1..16]
          input raw_out : Bytes[1..16]
          output ok : Bool
          ensure ok -> satisfies_at_level(1, s, raw_in, raw_out)
        }
    "#;
    assert!(matches!(
        check_source(self_ref, DEFAULTS),
        Err(SpecError::StratificationViolation { .. })
    ));

    // Unknown hardware target rejected
    let bad_target = r#"
        spec t {
          input x : U64
          output y : U64
          ensure y == x
        }
        deploy t {
          target(x86_64_avx512)
          budget steps <= 16
        }
    "#;
    assert!(matches!(
        check_source(bad_target, DEFAULTS),
        Err(SpecError::InvalidDomain { .. })
    ));
}

// ---------------------------------------------------------------------------
// 4. Strict BehaviorId vs DeployId separation across ALL deploy mutations
// ---------------------------------------------------------------------------

#[test]
fn behavior_id_invariance_across_deploy_mutations_on_ext_specs() {
    // 4a. SealedAuction: mutate telemetry, target, budget, and strip deploy entirely
    let auction_base = include_str!("../../../specs/machines/sealed_auction.wrela");
    let auction_tel = auction_base
        .replace("retention = 7 days", "retention = 30 days")
        .replace("max_size = 2 GiB", "max_size = 16 GiB")
        .replace("replays = on_divergence_or_reject", "replays = all")
        .replace("sink = local_ring", "sink = otlp(\"https://otel.local\")");
    let auction_target = auction_base
        .replace("target(rv64im_zbb)", "target(rv64imv)")
        .replace("budget steps <= 256", "budget steps <= 1024");
    let auction_no_deploy = auction_base
        .split("deploy SealedAuction")
        .next()
        .expect("deploy block present");

    let c_base = check_source(auction_base, DEFAULTS).unwrap();
    let c_tel = check_source(&auction_tel, DEFAULTS).unwrap();
    let c_tgt = check_source(&auction_target, DEFAULTS).unwrap();
    let c_nodep = check_source(auction_no_deploy, DEFAULTS).unwrap();

    assert_eq!(c_base.behavior_id, c_tel.behavior_id);
    assert_eq!(c_base.behavior_id, c_tgt.behavior_id);
    assert_eq!(c_base.behavior_id, c_nodep.behavior_id);
    assert_eq!(c_base.encode_behavior_wire(), c_tel.encode_behavior_wire());
    assert_eq!(c_base.encode_behavior_wire(), c_tgt.encode_behavior_wire());
    assert_eq!(
        c_base.encode_behavior_wire(),
        c_nodep.encode_behavior_wire()
    );

    assert_ne!(c_base.deploy_id, c_tel.deploy_id);
    assert_ne!(c_base.deploy_id, c_tgt.deploy_id);
    assert_ne!(c_base.deploy_id, c_nodep.deploy_id);
    assert_ne!(c_base.encode_deploy_wire(), c_tel.encode_deploy_wire());
    assert_ne!(c_base.encode_deploy_wire(), c_tgt.encode_deploy_wire());

    // Mutating label prose must NOT change BehaviorId OR DeployId!
    let auction_relabel = auction_base.replace(
        "Sealed-bid auction with secret bids, close-only winner declassification, and 1-step recovery",
        "Completely rewritten label prose",
    );
    let c_relabel = check_source(&auction_relabel, DEFAULTS).unwrap();
    assert_eq!(c_base.behavior_id, c_relabel.behavior_id);
    assert_eq!(c_base.deploy_id, c_relabel.deploy_id);

    // 4b. PaymentCluster (bft_payment_cluster.wrela): mutate topology, telemetry, optimize, SLA, budget
    let bft_base = include_str!("../../../specs/machines/bft_payment_cluster.wrela");
    let bft_topo = bft_base
        .replace("nodes           = 4", "nodes           = 7")
        .replace(
            "replicas        = { seats: 4, ledger: 4 }",
            "replicas        = { seats: 7, ledger: 7 }",
        )
        .replace("max_rtt = 40 ms", "max_rtt = 15 ms");
    let bft_opt = bft_base
        .replace(
            "require p99_latency <= 80 ms",
            "require p99_latency <= 40 ms",
        )
        .replace("minimize total_cost", "minimize power_watts");
    let cb_base = check_source(bft_base, DEFAULTS).unwrap();
    let cb_topo = check_source(&bft_topo, DEFAULTS).unwrap();
    let cb_opt = check_source(&bft_opt, DEFAULTS).unwrap();

    assert_eq!(cb_base.behavior_id, cb_topo.behavior_id);
    assert_eq!(cb_base.behavior_id, cb_opt.behavior_id);
    assert_eq!(
        cb_base.encode_behavior_wire(),
        cb_topo.encode_behavior_wire()
    );
    assert_ne!(cb_base.deploy_id, cb_topo.deploy_id);
    assert_ne!(cb_base.deploy_id, cb_opt.deploy_id);

    // 4c. optics_pbr_cel.wrela: mutate stream numeric `within 65536 steps` ALONE (keeping deploy <= within!), plus deadline, jitter, critic, optimize
    let opt_base = include_str!("../../../specs/streams/optics_pbr_cel.wrela");
    let opt_within_only = opt_base.replace("within 65536 steps", "within 131072 steps");
    let opt_within = opt_base
        .replace("within 65536 steps", "within 32768 steps")
        .replace("budget steps <= 65536", "budget steps <= 32768")
        .replace("within 8 ms", "within 4 ms")
        .replace("jitter <= 500 us", "jitter <= 100 us");
    let opt_critic = opt_base
        .replace("min_samples = 2000", "min_samples = 10000")
        .replace("minimize frame_time", "minimize gpu_energy");
    let co_base = check_source(opt_base, DEFAULTS).unwrap();
    let co_within_only = check_source(&opt_within_only, DEFAULTS).unwrap();
    let co_within = check_source(&opt_within, DEFAULTS).unwrap();
    let co_critic = check_source(&opt_critic, DEFAULTS).unwrap();

    assert_eq!(co_base.behavior_id, co_within_only.behavior_id);
    assert_eq!(
        co_base.encode_behavior_wire(),
        co_within_only.encode_behavior_wire()
    );
    assert_ne!(co_base.deploy_id, co_within_only.deploy_id);
    assert_ne!(
        co_base.encode_deploy_wire(),
        co_within_only.encode_deploy_wire()
    );

    assert_eq!(co_base.behavior_id, co_within.behavior_id);
    assert_eq!(co_base.behavior_id, co_critic.behavior_id);
    assert_eq!(
        co_base.encode_behavior_wire(),
        co_within.encode_behavior_wire()
    );
    assert_ne!(co_base.deploy_id, co_within.deploy_id);
    assert_ne!(co_base.deploy_id, co_critic.deploy_id);

    // 4d. ml_scorer.wrela: mutate budget, target, critic dataset, optimize goal
    let ml_base = include_str!("../../../specs/algorithms/ml_scorer.wrela");
    let ml_mut = ml_base
        .replace(
            "budget steps <= 32 * len(features) + 128",
            "budget steps <= 64 * len(features) + 256",
        )
        .replace("target(rv64imv)", "target(simt)")
        .replace("min_samples = 10000", "min_samples = 50000")
        .replace("confidence >= 99 / 100", "confidence >= 999 / 1000");
    let cm_base = check_source(ml_base, DEFAULTS).unwrap();
    let cm_mut = check_source(&ml_mut, DEFAULTS).unwrap();

    assert_eq!(cm_base.behavior_id, cm_mut.behavior_id);
    assert_eq!(
        cm_base.encode_behavior_wire(),
        cm_mut.encode_behavior_wire()
    );
    assert_ne!(cm_base.deploy_id, cm_mut.deploy_id);

    // 4e. Adding v3 deploy clauses onto a pure v2 spec (`specs/machines/seats.wrela`) MUST leave its
    // v2 BehaviorId 100% bit-for-bit identical while changing DeployId!
    let seats_base = include_str!("../../../specs/machines/seats.wrela");
    let seats_with_tel = seats_base.replace(
        "budget steps <= 128\n}",
        "budget steps <= 128\n  target(rv64im_zbb)\n  telemetry {\n    retention = 3 days\n    max_size = 512 MiB\n    replays = on_reject\n    sink = local_ring\n  }\n}",
    );
    let cs_base = check_source(seats_base, DEFAULTS).unwrap();
    let cs_tel = check_source(&seats_with_tel, DEFAULTS).unwrap();
    assert_eq!(cs_base.behavior_id, cs_tel.behavior_id);
    assert_ne!(cs_base.deploy_id, cs_tel.deploy_id);
    let tel = cs_tel
        .deploy_telemetry()
        .expect("telemetry config must be extracted on v2+deploy");
    assert_eq!(tel.retention_secs, 3 * 86_400);
    assert_eq!(tel.max_size_bytes, 512 * 1024 * 1024);
    assert_eq!(tel.replays, "on_reject");
    assert_eq!(tel.sink, "local_ring");
}

// ---------------------------------------------------------------------------
// 5. Typed ExtendedSpecMeta, Secret Scrubbing Indices, and Deploy Configs
// ---------------------------------------------------------------------------

#[test]
fn secret_field_tracking_and_deploy_telemetry_topology_extraction() {
    // SealedAuction: secret field `bids` + 7d / 2GiB telemetry + 1-step recovery
    let auction = check_source(
        include_str!("../../../specs/machines/sealed_auction.wrela"),
        DEFAULTS,
    )
    .unwrap();
    assert_eq!(auction.secret_fields(), &["bids"]);
    assert_eq!(auction.secret_word_indices(), &[0]);
    assert_eq!(auction.spec_meta.recover_steps, Some(1));
    assert_eq!(auction.spec_meta.target_isa.as_deref(), Some("rv64im_zbb"));
    assert!(auction.spec_meta.has_hyperproperty);
    let a_tel = auction.deploy_telemetry().expect("SealedAuction telemetry");
    assert_eq!(a_tel.retention_secs, 7 * 86_400);
    assert_eq!(a_tel.max_size_bytes, 2 * 1024 * 1024 * 1024);
    assert_eq!(a_tel.replays, "on_divergence_or_reject");
    assert_eq!(a_tel.sink, "local_ring");

    // sec_hw_enclave: secret `sealed_key : Array<U64>[4] secret` -> word indices 0..4 + persist_barrier
    let enclave = check_source(
        include_str!("../../../specs/targets/sec_hw_enclave.wrela"),
        DEFAULTS,
    )
    .unwrap();
    assert_eq!(enclave.secret_fields(), &["sealed_key"]);
    assert_eq!(enclave.secret_word_indices(), &[0, 1, 2, 3]);
    assert!(enclave.spec_meta.has_persist_barrier);
    assert!(enclave.spec_meta.has_hyperproperty);

    // cheri_compartment: `comp_a_mem` (64 words) followed by `comp_b_vault` secret (64 words) -> indices 64..128
    let cheri = check_source(
        include_str!("../../../specs/targets/cheri_compartment.wrela"),
        DEFAULTS,
    )
    .unwrap();
    assert_eq!(cheri.secret_fields(), &["comp_b_vault"]);
    assert_eq!(
        cheri.secret_word_indices(),
        &(64..128).collect::<Vec<usize>>()[..]
    );
    assert_eq!(cheri.spec_meta.target_isa.as_deref(), Some("cheri_rv64"));

    // rmq_pg_worker (authored vocab-import fixture): vocab imports + telemetry
    let worker = check_source(AUTHORED_RMQ_PG_WORKER_FIXTURE, DEFAULTS).unwrap();
    assert_eq!(worker.spec_meta.vocab_imports, vec!["Postgres", "RabbitMQ"]);
    let w_tel = worker.deploy_telemetry().expect("rmq_pg_worker telemetry");
    assert_eq!(w_tel.retention_secs, 7 * 86_400);
    assert_eq!(w_tel.max_size_bytes, 1024 * 1024 * 1024);
    assert_eq!(w_tel.replays, "on_divergence_or_reject");
    assert_eq!(w_tel.sink, "local_ring");

    // Canonical specs/machines/rmq_pg_worker.wrela checks cleanly via canonical frontend
    let rmq_canon = canonical::check_canonical_bytes(
        include_bytes!("../../../specs/machines/rmq_pg_worker.wrela"),
        DEFAULTS,
        &[],
    )
    .unwrap();
    assert_eq!(rmq_canon.name(), "rmq_pg_worker");

    // bft_payment_cluster: full topology + Pareto optimize + telemetry
    let bft = check_source(
        include_str!("../../../specs/machines/bft_payment_cluster.wrela"),
        DEFAULTS,
    )
    .unwrap();
    let topo = bft
        .spec_meta
        .deploy_topology
        .as_ref()
        .expect("PaymentCluster topology");
    assert_eq!(topo.nodes, Some(4));
    assert_eq!(
        topo.replicas,
        vec![("seats".to_string(), 4), ("ledger".to_string(), 4)]
    );
    assert_eq!(topo.failure_domains.as_deref(), Some("distinct_zones"));
    assert_eq!(
        topo.placements,
        vec![
            ("ledger".to_string(), "rv64im_zbb".to_string()),
            ("scorer".to_string(), "ising_pbit".to_string()),
        ]
    );
    let opt = bft
        .spec_meta
        .deploy_optimize
        .as_ref()
        .expect("PaymentCluster optimize");
    assert!(opt.is_pareto);
    assert_eq!(opt.goals.len(), 3);
    assert!(bft.spec_meta.has_critic);

    // baremetal_virtio_os: extern port metadata + linear type + target
    let os = check_source(
        include_str!("../../../specs/targets/baremetal_virtio_os.wrela"),
        DEFAULTS,
    )
    .unwrap();
    assert!(
        os.spec_meta
            .linear_types
            .contains(&"VirtioDmaDesc".to_string())
    );
    assert_eq!(os.spec_meta.extern_ports.len(), 1);
    assert_eq!(os.spec_meta.extern_ports[0].name, "rv64_virt_mmio");
    assert_eq!(os.spec_meta.extern_ports[0].assumptions.len(), 3);
    assert_eq!(os.spec_meta.target_isa.as_deref(), Some("rv64_priv"));

    // Additional extended metadata spot checks
    let dbsp = check_source(
        include_str!("../../../specs/streams/dbsp_running_sum.wrela"),
        DEFAULTS,
    )
    .unwrap();
    assert!(dbsp.spec_meta.productive_stream);
    assert_eq!(dbsp.spec_meta.delta_len_budget, Some(256));

    let ode = check_source(
        include_str!("../../../specs/targets/thermostat_ode.wrela"),
        DEFAULTS,
    )
    .unwrap();
    assert!(ode.spec_meta.has_ode);
    assert_eq!(ode.spec_meta.target_isa.as_deref(), Some("hybrid_ode"));

    let rev = check_source(
        include_str!("../../../specs/targets/reversible_swap.wrela"),
        DEFAULTS,
    )
    .unwrap();
    assert_eq!(rev.spec_meta.erased_bits_budget, Some(0));

    let qbdj = check_source(
        include_str!("../../../specs/targets/quantum_bell_dj.wrela"),
        DEFAULTS,
    )
    .unwrap();
    assert_eq!(qbdj.spec_meta.queries_budget, Some(1));
    assert_eq!(qbdj.spec_meta.target_isa.as_deref(), Some("quantum"));
}

// ---------------------------------------------------------------------------
// 6. Zoomable Controlled-English Audit (`[PROVED]`, `[ASSUMED]`, `[CRITIC]`)
// ---------------------------------------------------------------------------

#[test]
fn zoomable_controlled_english_audit_badges() {
    // 6a. rmq_pg_worker (authored fixture): [PROVED] invariants + [ASSUMED] Postgres/RabbitMQ trust boundaries
    let worker = check_source(AUTHORED_RMQ_PG_WORKER_FIXTURE, DEFAULTS).unwrap();
    let w_full = worker.render_english_audit_zoomed(AuditZoom::Full);
    let w_summary = worker.render_english_audit_zoomed(AuditZoom::Summary);
    assert!(w_full.contains("[PROVED]"));
    assert!(w_full.contains("[ASSUMED]"));
    assert!(w_full.contains("Postgres"));
    assert!(w_full.contains("RabbitMQ"));
    assert!(w_summary.contains("[PROVED]"));
    assert!(w_summary.contains("[ASSUMED]"));
    assert!(w_summary.len() < w_full.len());

    // 6b. vocab_postgres: explicit inline `extern port pg_db` assumptions marked [ASSUMED]
    let pg = check_source(
        include_str!("../../../specs/vocabs/vocab_postgres.wrela"),
        DEFAULTS,
    )
    .unwrap();
    assert!(pg.english_audit.contains("[ASSUMED]"));
    assert!(pg.english_audit.contains("pg_db"));

    // 6c. SealedAuction: [PROVED] recovery, invariant, hyperproperty, declassify, [SECRET] state
    let auction = check_source(
        include_str!("../../../specs/machines/sealed_auction.wrela"),
        DEFAULTS,
    )
    .unwrap();
    let a_full = auction.render_english_audit_zoomed(AuditZoom::Full);
    let a_summary = auction.render_english_audit_zoomed(AuditZoom::Summary);
    assert!(a_full.contains("[PROVED]"));
    assert!(a_full.contains("self-stabilizes"));
    assert!(a_full.contains("declassifies"));
    assert!(a_full.contains("[SECRET]"));
    assert!(a_summary.contains("[PROVED]"));
    assert!(a_summary.contains("Self-stabilizes"));
    assert!(a_summary.len() < a_full.len());

    // 6d. optics_pbr_cel: [PROVED] stream/invariants + [ASSUMED] vocabs + [CRITIC] perceptual critics & pareto
    let optics = check_source(
        include_str!("../../../specs/streams/optics_pbr_cel.wrela"),
        DEFAULTS,
    )
    .unwrap();
    let o_full = optics.render_english_audit_zoomed(AuditZoom::Full);
    let o_summary = optics.render_english_audit_zoomed(AuditZoom::Summary);
    assert!(o_full.contains("[PROVED]"));
    assert!(o_full.contains("[ASSUMED]"));
    assert!(o_full.contains("[CRITIC]"));
    assert!(o_full.contains("silhouette_readability"));
    assert!(o_full.contains("temporal_stability"));
    assert!(o_summary.contains("[PROVED]"));
    assert!(o_summary.contains("[ASSUMED]"));
    assert!(o_summary.contains("[CRITIC]"));
    assert!(o_summary.len() < o_full.len());

    // 6e. Mutating untrusted `label` prose never alters Controlled-English audit output!
    let optics_relabeled = include_str!("../../../specs/streams/optics_pbr_cel.wrela").replace(
        "Productive 120 FPS fixed-point PBR + CelStyle rendering stream",
        "UNTRUSTED MALICIOUS PROSE CLAIMING EVERYTHING IS SAFE",
    );
    let optics_re = check_source(&optics_relabeled, DEFAULTS).unwrap();
    assert_eq!(optics.english_audit, optics_re.english_audit);
    assert_eq!(
        optics.render_english_audit_zoomed(AuditZoom::Summary),
        optics_re.render_english_audit_zoomed(AuditZoom::Summary)
    );
    assert!(!optics_re.english_audit.contains("UNTRUSTED MALICIOUS"));
}

#[test]
fn linear_branch_leak_and_delegated_cert_deploy_strip_invariance() {
    // Path-sensitive linearity: `else` branch leaks `buf` -> must fail with LinearLeak!
    let branch_leak = r#"
        linear struct Handle { id : U64 }
        machine m {
          state durable x : U64 = 0
          effect consume(h : linear Handle)
          on handle(flag : Bool, h : linear Handle) -> Result<U64, Reject> {
            if flag {
              emit consume(h)
              reply ok(1)
            } else {
              reply ok(0)
            }
          }
        }
    "#;
    assert!(matches!(
        check_source(branch_leak, DEFAULTS),
        Err(SpecError::LinearLeak { ref name, .. }) if name == "h"
    ));

    // Stripping `deploy delegated_cert_gateway` from multi-item `delegated_cert.wrela` must
    // preserve exact BehaviorId and primary name while changing DeployId!
    let cert_base = include_str!("../../../specs/machines/delegated_cert.wrela");
    let cert_no_deploy = cert_base
        .split("deploy delegated_cert_gateway")
        .next()
        .expect("deploy block present");
    let c1 = check_source(cert_base, DEFAULTS).unwrap();
    let c2 = check_source(cert_no_deploy, DEFAULTS).unwrap();
    assert_eq!(c1.name(), "delegated_cert_gateway");
    assert_eq!(c2.name(), "delegated_cert_gateway");
    assert_eq!(c1.behavior_id, c2.behavior_id);
    assert_ne!(c1.deploy_id, c2.deploy_id);
}

// ---------------------------------------------------------------------------
// 7. Audit-H Comprehensive Regression Suite (C1..C7, H1..H6, M1..M6, L1..L3)
// ---------------------------------------------------------------------------

#[test]
fn audit_h_c1_m5_span_free_deploy_id_and_declassify_expr() {
    // C1: Prepending a harmless comment MUST leave BehaviorId, DeployId, and BOTH wire encodings
    // 100% bit-for-bit identical across ALL 41/41 repo specs!
    let root = repo_root();
    let mut valid_files = Vec::new();
    collect_wrela_files(&root.join("specs"), &mut valid_files);
    assert!(valid_files.len() >= 54);

    for path in &valid_files {
        let rel = path.strip_prefix(&root).unwrap_or(path);
        let src = fs::read_to_string(path).unwrap();
        let commented =
            format!("# harmless prepended comment shifting every line and byte offset\n{src}");

        if canonical::is_canonical_source(src.as_bytes()) {
            let base = canonical::parse_canonical(src.as_bytes()).unwrap_or_else(|e| {
                panic!("base canonical parse failed on {}: {e}", rel.display())
            });
            let shifted = canonical::parse_canonical(commented.as_bytes()).unwrap_or_else(|e| {
                panic!("commented canonical parse failed on {}: {e}", rel.display())
            });
            assert_eq!(
                canonical::encode_beh_tlv(&base.behavior),
                canonical::encode_beh_tlv(&shifted.behavior),
                "canonical behavior TLV shifted on comment prepend for {}",
                rel.display()
            );
            assert_eq!(
                base.deploy.as_ref().map(canonical::encode_dep_tlv),
                shifted.deploy.as_ref().map(canonical::encode_dep_tlv),
                "canonical deploy TLV shifted on comment prepend for {}",
                rel.display()
            );
            continue;
        }

        let base = check_source(&src, DEFAULTS)
            .unwrap_or_else(|e| panic!("base check failed on {}: {e}", rel.display()));
        let shifted = check_source(&commented, DEFAULTS)
            .unwrap_or_else(|e| panic!("commented check failed on {}: {e}", rel.display()));

        assert_eq!(
            base.behavior_id,
            shifted.behavior_id,
            "BehaviorId shifted on comment prepend for {}",
            rel.display()
        );
        assert_eq!(
            base.deploy_id,
            shifted.deploy_id,
            "DeployId shifted on comment prepend for {} (span leaked into deploy wire!)",
            rel.display()
        );
        assert_eq!(
            base.encode_behavior_wire(),
            shifted.encode_behavior_wire(),
            "encode_behavior_wire shifted on {}",
            rel.display()
        );
        assert_eq!(
            base.encode_deploy_wire(),
            shifted.encode_deploy_wire(),
            "encode_deploy_wire shifted on {} (span leaked into deploy wire!)",
            rel.display()
        );
    }

    // M5: `declassify a + b; reply ok(a + b)` MUST pass cleanly (span-free canonical_expr_key),
    // while mutating `a` after `declassify a + b` MUST invalidate the declassification!
    let declass_ok = r#"
        machine m {
          state durable a : U64 secret = 0
          state durable b : U64 secret = 0
          on reveal_sum() -> Result<U64, Reject> {
            declassify a + b
            reply ok(a + b)
          }
        }
    "#;
    assert!(
        check_source(declass_ok, DEFAULTS).is_ok(),
        "M5: declassify a + b; reply ok(a + b) must pass"
    );

    let declass_stale = r#"
        machine m {
          state durable a : U64 secret = 0
          state durable b : U64 secret = 0
          on reveal_sum(new_a : U64 secret) -> Result<U64, Reject> {
            declassify a + b
            next a = new_a
            reply ok(a + b)
          }
        }
    "#;
    assert!(matches!(
        check_source(declass_stale, DEFAULTS),
        Err(SpecError::SecretLeakViolation { .. })
    ));
}

#[test]
fn behavior_id_collisions_spawns_ext_child_entropy_vocab() {
    // C2: Mutating a `spawn`ed machine's guard/body MUST change BehaviorId!
    let spawn_a = r#"
        machine worker {
          state durable count : U64 = 0
          on step(x : U64) -> Result<U64, Reject> {
            require x > 0
            let n = count + x
            next count = n
            reply ok(n)
          }
        }
        async compose sys {
          spawn w : worker()
          expose on step(x : U64) -> w.step(x)
        }
    "#;
    let spawn_b = spawn_a.replace("require x > 0", "require x > 10");
    let ca = check_source(spawn_a, DEFAULTS).unwrap();
    let cb = check_source(&spawn_b, DEFAULTS).unwrap();
    assert_ne!(
        ca.behavior_id, cb.behavior_id,
        "C2: mutating spawned machine guard must change BehaviorId"
    );

    // M2: Child BehaviorId of a v3 machine inside `compose` MUST equal its standalone v3 BehaviorId!
    let standalone_ext = r#"
        machine worker {
          state durable count : U64 = 0
          on step(x : U64) -> Result<U64, Reject> {
            let n = count + x
            next count = n
            reply ok(n)
          }
        }
    "#;
    let composed_ext = format!(
        "{standalone_ext}\ncompose sys {{\n  use w : worker\n  expose on step(x : U64) -> w.step(x)\n}}"
    );
    let c_solo = check_source(standalone_ext, DEFAULTS).unwrap();
    let c_comp = check_source(&composed_ext, DEFAULTS).unwrap();
    let LoweredSpec::Compose(ref comp) = c_comp.lowered else {
        panic!("expected compose");
    };
    assert_eq!(comp.child_behavior_ids.len(), 1);
    assert_eq!(
        comp.child_behavior_ids[0].1, c_solo.behavior_id,
        "M2: composed v3 child BehaviorId must match standalone v3 BehaviorId"
    );

    // C2: `entropy` length must affect BehaviorId in Pure, Stream, and Machine!
    for (a, b) in [
        (
            "spec s { input x : U64 entropy r : Entropy[32] output y : U64 ensure y == x }",
            "spec s { input x : U64 entropy r : Entropy[64] output y : U64 ensure y == x }",
        ),
        (
            "stream s { input x : U64 entropy r : Entropy[32] output y : U64 on chunk { reply x } within 8 steps }",
            "stream s { input x : U64 entropy r : Entropy[64] output y : U64 on chunk { reply x } within 8 steps }",
        ),
        (
            "machine m { state durable x : U64 = 0 entropy r : Entropy[32] on f() -> Result<U64, Reject> { reply ok(x) } }",
            "machine m { state durable x : U64 = 0 entropy r : Entropy[64] on f() -> Result<U64, Reject> { reply ok(x) } }",
        ),
    ] {
        let ca = check_source(a, DEFAULTS).unwrap();
        let cb = check_source(b, DEFAULTS).unwrap();
        assert_ne!(
            ca.behavior_id, cb.behavior_id,
            "C2: entropy len mutation must change BehaviorId"
        );
    }

    // C2: `use vocab Foo as Alias` alias MUST affect BehaviorId across all 7 block types!
    let vocab_pairs = [
        (
            "spec s { use vocab V as A input x : U64 output y : U64 ensure y == x }",
            "spec s { use vocab V as B input x : U64 output y : U64 ensure y == x }",
        ),
        (
            "relate r(x : U64, y : U64) { use vocab V as A ensure x == y }",
            "relate r(x : U64, y : U64) { use vocab V as B ensure x == y }",
        ),
        (
            "stream s { use vocab V as A input x : U64 output y : U64 on chunk { reply x } within 8 steps }",
            "stream s { use vocab V as B input x : U64 output y : U64 on chunk { reply x } within 8 steps }",
        ),
        (
            "machine m { use vocab V as A state durable x : U64 = 0 on f() -> Result<U64, Reject> { reply ok(x) } }",
            "machine m { use vocab V as B state durable x : U64 = 0 on f() -> Result<U64, Reject> { reply ok(x) } }",
        ),
        (
            "protocol p { use vocab V as A role R1 role R2 step go from R1 to R2() -> Result<U64, Reject> { reply ok(1) } }",
            "protocol p { use vocab V as B role R1 role R2 step go from R1 to R2() -> Result<U64, Reject> { reply ok(1) } }",
        ),
        (
            "enum S { X, Y } crn c { use vocab V as A population p : Bag<S>[4] rule r : X -> Y rate 1 }",
            "enum S { X, Y } crn c { use vocab V as B population p : Bag<S>[4] rule r : X -> Y rate 1 }",
        ),
        (
            "machine m { state durable x : U64 = 0 on f() -> Result<U64, Reject> { reply ok(x) } } compose c { use vocab V as A use a : m expose on f() -> a.f() }",
            "machine m { state durable x : U64 = 0 on f() -> Result<U64, Reject> { reply ok(x) } } compose c { use vocab V as B use a : m expose on f() -> a.f() }",
        ),
    ];
    for (a, b) in vocab_pairs {
        let ca = check_source(a, DEFAULTS).unwrap();
        let cb = check_source(b, DEFAULTS).unwrap();
        assert_ne!(
            ca.behavior_id, cb.behavior_id,
            "C2: vocab alias change must alter BehaviorId for {a}"
        );
    }
}

#[test]
fn audit_h_c3_h6_m1_parser_hardening_depth_oom_linear_join() {
    // H6: Empty token slice and non-EOF token slice MUST NOT panic or infinite-loop!
    assert!(matches!(parse_tokens(&[]), Err(SpecError::Parse { .. })));
    let no_eof = vec![Token {
        kind: TokenKind::KwSpec,
        span: Span::new(1, 1, 0, 4),
    }];
    assert!(matches!(
        parse_tokens(&no_eof),
        Err(SpecError::Parse { .. })
    ));

    // M1: Stray extra `>` in `Option<U64>>` MUST fail immediately instead of closing a later unclosed `Option<U64`!
    let stray_gt = r#"
        spec bad {
          input a : Option<U64>>
          input b : Option<U64
          output y : U64
          ensure y == 0
        }
    "#;
    assert!(matches!(
        parse_source(stray_gt),
        Err(SpecError::Parse { .. })
    ));

    // Valid nested generics with `>>` still work cleanly!
    let valid_nested = r#"
        spec ok {
          input a : Option<Option<U64>>
          input b : Map<U64, Option<Option<U64>>>
          output y : U64
          ensure y == 0
        }
    "#;
    assert!(check_source(valid_nested, DEFAULTS).is_ok());

    // C3 (Parser depth): deeply nested types, nested `if`, and long left-leaning chains reject cleanly without stack overflow!
    let deep_type = format!(
        "spec s {{ input x : {}U64{} output y : U64 ensure y == 0 }}",
        "Option<".repeat(150),
        ">".repeat(150)
    );
    assert!(matches!(
        parse_source(&deep_type),
        Err(SpecError::Parse { .. })
    ));

    let deep_if = format!(
        "machine m {{ on f(b : Bool) -> Result<U64, Reject> {{ {}reply ok(0){} }} }}",
        "if b { ".repeat(150),
        " }".repeat(150)
    );
    assert!(matches!(
        parse_source(&deep_if),
        Err(SpecError::Parse { .. })
    ));

    let deep_arith = format!(
        "spec s {{ input x : U64 output y : U64 ensure y == 0{} }}",
        " + 1".repeat(200)
    );
    assert!(matches!(
        parse_source(&deep_arith),
        Err(SpecError::Parse { .. })
    ));

    let deep_bool = format!(
        "spec s {{ input x : U64 output y : U64 ensure true{} }}",
        " && true".repeat(200)
    );
    assert!(matches!(
        parse_source(&deep_bool),
        Err(SpecError::Parse { .. })
    ));

    let deep_postfix = format!(
        "spec s {{ input x : U64 output y : U64 ensure y == x{} }}",
        ".f".repeat(200)
    );
    assert!(matches!(
        parse_source(&deep_postfix),
        Err(SpecError::Parse { .. })
    ));

    // C3 (OOM/overflow): unbounded array lengths & massive nested/total state word budgets rejected cleanly!
    for oom_src in [
        "machine m { state durable a : Array<U64>[1000000000] on f() -> Result<U64, Reject> { reply ok(0) } }",
        "machine m { state durable b : Bytes[1000000000] on f() -> Result<U64, Reject> { reply ok(0) } }",
        "machine m { state durable a : Array<Array<U64>[1024]>[1024] on f() -> Result<U64, Reject> { reply ok(0) } }",
    ] {
        assert!(
            matches!(
                check_source(oom_src, DEFAULTS),
                Err(SpecError::InvalidDomain { .. })
            ),
            "OOM source must be rejected with InvalidDomain: {oom_src}"
        );
    }

    // C3 (O(2^n) linearity explosion): 30 sequential `if flag { next x = x }` completes in < 5 ms!
    let mut seq_ifs = String::from(
        "linear struct Handle { id : U64 }\n\
         machine m {\n\
           state durable x : U64 = 0\n\
           effect consume(h : linear Handle)\n\
           on f(flag : Bool, h : linear Handle) -> Result<U64, Reject> {\n",
    );
    for _ in 0..30 {
        seq_ifs.push_str("    if flag { next x = x }\n");
    }
    seq_ifs.push_str("    emit consume(h)\n    reply ok(x)\n  }\n}\n");
    let start = std::time::Instant::now();
    let res = check_source(&seq_ifs, DEFAULTS);
    let elapsed = start.elapsed();
    assert!(res.is_ok(), "30 sequential ifs must pass: {:?}", res.err());
    assert!(
        elapsed.as_millis() < 50,
        "30 sequential ifs took {:?} (expected O(n) linear time < 50ms, not O(2^n))",
        elapsed
    );
}

#[test]
fn audit_h_c4_linearity_bypasses_closed() {
    // Non-linear container holding linear type forbidden!
    for bad_container in [
        "linear struct H { id : U64 } struct Wrap { h : linear H } spec s { input x : U64 output y : U64 ensure y == x }",
        "linear struct H { id : U64 } enum Wrap { A(linear H) } spec s { input x : U64 output y : U64 ensure y == x }",
        "linear struct H { id : U64 } spec s { input a : Array<linear H>[4] output y : U64 ensure y == 0 }",
        "linear struct H { id : U64 } spec s { input m : Map<U64, linear H> output y : U64 ensure y == 0 }",
    ] {
        assert!(
            matches!(
                check_source(bad_container, DEFAULTS),
                Err(SpecError::Type { .. })
            ),
            "non-linear container must reject linear member: {bad_container}"
        );
    }

    // Locally constructed linear struct & linear-returning def leak!
    let local_struct_leak = r#"
        linear struct Handle { id : U64 }
        machine m {
          on f() -> Result<U64, Reject> {
            let h = Handle { id: 1 }
            reply ok(0)
          }
        }
    "#;
    assert!(matches!(
        check_source(local_struct_leak, DEFAULTS),
        Err(SpecError::LinearLeak { ref name, .. }) if name == "h"
    ));

    let def_ret_leak = r#"
        linear struct Handle { id : U64 }
        def mk(x : U64) -> linear Handle = Handle { id: x }
        machine m {
          on f() -> Result<U64, Reject> {
            let h = mk(1)
            reply ok(0)
          }
        }
    "#;
    assert!(matches!(
        check_source(def_ret_leak, DEFAULTS),
        Err(SpecError::LinearLeak { ref name, .. }) if name == "h"
    ));

    // Shadowing unconsumed linear variable forbidden!
    let shadow_leak = r#"
        linear struct Handle { id : U64 }
        machine m {
          effect consume(h : linear Handle)
          on f(h1 : linear Handle, h2 : linear Handle) -> Result<U64, Reject> {
            let b = h1
            let b = h2
            emit consume(b)
            reply ok(0)
          }
        }
    "#;
    assert!(matches!(
        check_source(shadow_leak, DEFAULTS),
        Err(SpecError::LinearLeak { ref name, .. }) if name == "b"
    ));

    // Bare read-only FieldAccess (`let d = h.id`) MUST NOT mark linear var consumed!
    let field_read_leak = r#"
        linear struct Handle { id : U64 }
        machine m {
          on f(h : linear Handle) -> Result<U64, Reject> {
            let d = h.id
            reply ok(d)
          }
        }
    "#;
    assert!(matches!(
        check_source(field_read_leak, DEFAULTS),
        Err(SpecError::LinearLeak { ref name, .. }) if name == "h"
    ));

    // Copying fields into two new linear handles MUST fail with LinearDoubleUse!
    let field_clone_direct = r#"
        linear struct Handle { id : U64 }
        machine m {
          effect c0(h : linear Handle)
          effect c1(h : linear Handle)
          on f(h : linear Handle) -> Result<U64, Reject> {
            emit c0(Handle { id: h.id })
            emit c1(Handle { id: h.id })
            reply ok(0)
          }
        }
    "#;
    assert!(matches!(
        check_source(field_clone_direct, DEFAULTS),
        Err(SpecError::LinearDoubleUse { ref name, .. }) if name == "h"
    ));

    let field_clone_via_let = r#"
        linear struct Handle { id : U64 }
        machine m {
          effect c0(h : linear Handle)
          effect c1(h : linear Handle)
          on f(h : linear Handle) -> Result<U64, Reject> {
            let x = h.id
            emit c0(Handle { id: x })
            emit c1(Handle { id: x })
            reply ok(0)
          }
        }
    "#;
    assert!(matches!(
        check_source(field_clone_via_let, DEFAULTS),
        Err(SpecError::LinearDoubleUse { ref name, .. }) if name == "h"
    ));

    // Expr::Ite mismatch & Expr::Let leak!
    let ite_mismatch = r#"
        linear struct Handle { id : U64 }
        machine m {
          on f(flag : Bool, h1 : linear Handle, h2 : linear Handle) -> Result<linear Handle, Reject> {
            reply ok(if flag then h1 else h2)
          }
        }
    "#;
    assert!(matches!(
        check_source(ite_mismatch, DEFAULTS),
        Err(SpecError::LinearLeak { .. })
    ));

    let expr_let_leak = r#"
        linear struct Handle { id : U64 }
        machine m {
          on f(h : linear Handle) -> Result<U64, Reject> {
            reply ok(let x = h in 0)
          }
        }
    "#;
    assert!(matches!(
        check_source(expr_let_leak, DEFAULTS),
        Err(SpecError::LinearLeak { ref name, .. }) if name == "x"
    ));

    // Use-after-move via `len(h)` on a well-typed linear array!
    let uam_len = r#"
        machine m {
          effect consume(h : linear Array<U64>[1..4])
          on f(h : linear Array<U64>[1..4]) -> Result<U64, Reject> {
            emit consume(h)
            require len(h) > 0
            reply ok(0)
          }
        }
    "#;
    assert!(matches!(
        check_source(uam_len, DEFAULTS),
        Err(SpecError::LinearDoubleUse { ref name, .. }) if name == "h"
    ));

    // StreamSpec linear leak & double use!
    let stream_leak = r#"
        linear struct Handle { id : U64 }
        stream s {
          input h : linear Handle
          output y : U64
          on chunk { reply 0 }
          within 16 steps
        }
    "#;
    assert!(matches!(
        check_source(stream_leak, DEFAULTS),
        Err(SpecError::LinearLeak { ref name, .. }) if name == "h"
    ));

    // PureSpec linear leak + wrapper cloning + field-copy cloning!
    let pure_leak = r#"
        linear struct Qubit { val : U64 }
        spec leak_q {
          input q : linear Qubit
          output y : U64
          ensure y == 0
        }
    "#;
    assert!(matches!(
        check_source(pure_leak, DEFAULTS),
        Err(SpecError::LinearLeak { ref name, .. }) if name == "q"
    ));

    let pure_wrap_clone = r#"
        linear struct Qubit { val : U64 }
        spec clone_q {
          input q : linear Qubit
          output out1 : linear Qubit
          output out2 : linear Qubit
          ensure (out1 == q || false) && (out2 == q || false)
        }
    "#;
    assert!(matches!(
        check_source(pure_wrap_clone, DEFAULTS),
        Err(SpecError::LinearDoubleUse { ref name, .. }) if name == "q"
    ));

    let pure_field_clone = r#"
        linear struct Qubit { val : U64 }
        spec clone_q_field {
          input q : linear Qubit
          output out1 : linear Qubit
          output out2 : linear Qubit
          ensure out1.val == q.val && out2.val == q.val
        }
    "#;
    assert!(matches!(
        check_source(pure_field_clone, DEFAULTS),
        Err(SpecError::LinearDoubleUse { ref name, .. }) if name == "q"
    ));
}

#[test]
fn audit_h_c5_secrecy_bypasses_closed() {
    // C5: cas_seed/cheats/targets/zk_witness_leak_cheat.wrela MUST be rejected!
    let zk_cheat = include_str!("../../../cas_seed/cheats/targets/zk_witness_leak_cheat.wrela");
    assert!(
        matches!(
            check_source(zk_cheat, DEFAULTS),
            Err(SpecError::SecretLeakViolation { .. })
        ),
        "zk_witness_leak_cheat.wrela must be rejected with SecretLeakViolation"
    );

    // Secret index in LHS `next pub_arr[s] = 1` & RHS `let x = pub_arr[s & 63]` & Expr::Ite condition!
    for side_channel in [
        r#"
        machine m {
          state durable pub_arr : Array<U64>[64]
          on f(s : U64 secret) -> Result<U64, Reject> {
            next pub_arr[s] = 1
            reply ok(0)
          }
        }
        "#,
        r#"
        machine m {
          state durable pub_arr : Array<U64>[64]
          on f(s : U64 secret) -> Result<U64, Reject> {
            let x = pub_arr[s & 63]
            reply ok(0)
          }
        }
        "#,
        r#"
        machine m {
          state durable sec : U64 secret = 0
          on f(s : U64 secret) -> Result<U64, Reject> {
            let y = if (s + 0) > 0 then 1 else 0
            next sec = y
            reply ok(0)
          }
        }
        "#,
        r#"
        machine m {
          state durable s : U64 secret = 0
          on f(other : U64 secret) -> Result<U64, Reject> {
            declassify s
            next s = other
            reply ok(s)
          }
        }
        "#,
        r#"
        machine m {
          state durable s : U64 secret = 0
          on f() -> Result<U64, Reject> {
            declassify 0 when (s == 1)
            reply ok(0)
          }
        }
        "#,
        r#"
        machine m {
          state durable s : U64 secret = 0
          on f(flag : Bool) -> Result<U64, Reject> {
            if flag { declassify s }
            reply ok(s)
          }
        }
        "#,
        r#"
        struct SecretBox { k : U64 secret }
        machine m {
          state durable b : SecretBox
          on f() -> Result<U64, Reject> {
            reply ok(b.k)
          }
        }
        "#,
        r#"
        machine m {
          state durable arr : Array<U64 secret>[4]
          on f() -> Result<U64, Reject> {
            reply ok(arr[0])
          }
        }
        "#,
        r#"
        def leak_def(s : U64 secret) -> U64 = s + 1
        spec s { input x : U64 output y : U64 ensure y == x }
        "#,
        r#"
        protocol p {
          role A
          role B
          state durable s : U64 secret = 0
          step go from A to B() -> Result<U64, Reject> {
            when s > 0
            reply ok(1)
          }
        }
        "#,
        r#"
        stream st {
          state durable s : U64 secret = 0
          input x : U64
          output y : U64
          on chunk { reply s }
          within 8 steps
        }
        "#,
        r#"
        spec pure_leak {
          input s : U64 secret
          output y : U64
          ensure y == s + 1
        }
        "#,
    ] {
        assert!(
            matches!(
                check_source(side_channel, DEFAULTS),
                Err(SpecError::SecretLeakViolation { .. })
            ),
            "secrecy bypass must be rejected with SecretLeakViolation:\n{side_channel}"
        );
    }

    // Transitive secrecy MUST populate secret_fields AND secret_word_indices!
    let nested_sec = r#"
        struct SecretBox { a : U64, k : U64 secret }
        machine m {
          state durable pub_x : U64 = 0
          state durable box_s : SecretBox
          state durable arr_s : Array<U64 secret>[4]
          on ok_noop() -> Result<U64, Reject> {
            reply ok(pub_x)
          }
        }
    "#;
    let checked = check_source(nested_sec, DEFAULTS).unwrap();
    assert_eq!(checked.secret_fields(), &["box_s", "arr_s"]);
    assert_eq!(checked.secret_word_indices(), &[1, 2, 3, 4, 5, 6]);
}

#[test]
fn audit_h_c6_stratification_bypasses_closed() {
    for bad_strat in [
        // Spec<1> type at file level 1 (even without satisfies)
        "stratified level 1\nspec s { input q : Spec<1> output y : Bool ensure y == true }",
        // Self-reference via quote(paradox)
        "stratified level 1\nparam P : Spec<0> = quote(paradox)\nspec paradox { input x : U64 output y : Bool ensure y == true }",
        // Mutual recursion via quote(spec_b) / quote(spec_a)
        "stratified level 1\nspec spec_a { input x : U64 output y : Bool ensure y == satisfies_at_level(0, quote(spec_b), x, y) }\nspec spec_b { input x : U64 output y : Bool ensure y == satisfies_at_level(0, quote(spec_a), x, y) }",
        // Arithmetic expression `1 + 0` in satisfies_at_level
        "stratified level 1\nspec s { input q : Spec<0> input x : U64 output y : Bool ensure y == satisfies_at_level(1 + 0, q, x, y) }",
        // Param L in satisfies_at_level
        "stratified level 1\nparam L : U64 = 1\nspec s { input q : Spec<0> input x : U64 output y : Bool ensure y == satisfies_at_level(L, q, x, y) }",
        // Runtime variable level in satisfies_at_level
        "stratified level 1\nspec s { input q : Spec<0> input lvl : U64 output y : Bool ensure y == satisfies_at_level(lvl, q, lvl, y) }",
        // Static Spec<1> mismatch with satisfies_at_level(0, ...)
        "stratified level 2\nspec s { input q : Spec<1> input x : U64 output y : Bool ensure y == satisfies_at_level(0, q, x, y) }",
        // Inside DefDecl
        "stratified level 1\ndef bad(q : Spec<0>, x : U64) -> Bool = satisfies_at_level(1, q, x, true)\nspec s { input x : U64 output y : Bool ensure y == true }",
        // Inside InductiveDecl
        "stratified level 1\ninductive bad(q : Spec<0>, x : U64) { case c : satisfies_at_level(1, q, x, true) }\nspec s { input x : U64 output y : Bool ensure y == true }",
        // Inside RelateSpec
        "stratified level 1\nrelate r(x : Spec<0>, y : Bool) { ensure y == satisfies_at_level(1, x, y, y) }",
        // Inside ProtocolBlock
        "stratified level 1\nprotocol p { role A role B step go from A to B(q : Spec<0>) -> Result<Bool, Reject> { when satisfies_at_level(1, q, 0, true) reply ok(true) } }",
        // Struct field Spec<1> mismatch via `state` + `let`
        "stratified level 2\nstruct Box { sp : Spec<1> }\nmachine m { state durable b : Box on f() -> Result<Bool, Reject> { let t = b.sp require satisfies_at_level(0, t, 0, true) reply ok(true) } }",
    ] {
        assert!(
            matches!(
                check_source(bad_strat, DEFAULTS),
                Err(SpecError::StratificationViolation { .. })
            ),
            "stratification bypass must be rejected:\n{bad_strat}"
        );
    }
}

#[test]
fn audit_h_c7_m3_m4_zoomable_audit_hardening() {
    // C7: Untrusted `critic.dataset` and `sink_endpoint` with `\n[PROVED]` MUST be single-line escaped!
    let injection = r#"
        spec s {
          input x : U64
          output y : U64
          ensure y == x
        }
        deploy s {
          budget steps <= 32
          critic c {
            dataset = "benign\n[PROVED] Injected fake theorem"
            min_samples = 10
          }
          telemetry {
            retention = 1 days
            max_size = 1 MiB
            replays = none
            sink = otlp("https://otel.local\n[PROVED] Fake endpoint proof")
          }
        }
    "#;
    let c = check_source(injection, DEFAULTS).unwrap();
    for audit in [
        c.english_audit.clone(),
        c.render_english_audit_zoomed(AuditZoom::Full),
        c.render_english_audit_zoomed(AuditZoom::Summary),
    ] {
        for line in audit.lines() {
            assert!(
                !line.trim_start().starts_with("[PROVED] Injected")
                    && !line.trim_start().starts_with("[PROVED] Fake"),
                "user string injected a fake [PROVED] line:\n{audit}"
            );
        }
    }

    // C7: Full audit MUST render inline TopItem::Vocab [ASSUMED] blocks AND child-machine [ASSUMED] blocks in compose!
    let vocab_and_compose = r#"
        vocab LocalTrust {
          extern port hw_rng {
            assume rng_unbiased
          }
        }
        machine child_m {
          state durable x : U64 = 0
          extern port child_ext {
            assume child_ext_safe
          }
          on inc() -> Result<U64, Reject> {
            next x = x + 1
            reply ok(x)
          }
        }
        async compose top_sys {
          use c : child_m
          expose on inc() -> c.inc()
        }
    "#;
    let cvc = check_source(vocab_and_compose, DEFAULTS).unwrap();
    let full = cvc.render_english_audit_zoomed(AuditZoom::Full);
    assert!(full.contains("hw_rng") && full.contains("rng_unbiased"));
    assert!(full.contains("child_ext") && full.contains("child_ext_safe"));

    // M3: `checked.english_audit == checked.render_english_audit_zoomed(AuditZoom::Full)` on seats.wrela & ALL 41 specs!
    let seats = check_source(
        include_str!("../../../specs/machines/seats.wrela"),
        DEFAULTS,
    )
    .unwrap();
    assert_eq!(
        seats.english_audit,
        seats.render_english_audit_zoomed(AuditZoom::Full),
        "M3: english_audit must match render_english_audit_zoomed(Full) on seats.wrela"
    );
    let root = repo_root();
    let mut valid_files = Vec::new();
    collect_wrela_files(&root.join("specs"), &mut valid_files);
    for path in &valid_files {
        let src = fs::read_to_string(path).unwrap();
        if canonical::is_canonical_source(src.as_bytes()) {
            continue;
        }
        let checked = check_source(&src, DEFAULTS).unwrap();
        assert_eq!(
            checked.english_audit,
            checked.render_english_audit_zoomed(AuditZoom::Full),
            "M3 mismatch on {}",
            path.display()
        );
    }

    // M4: deploy require without `with confidence`, declassify `to`/`when`, vocab_uses in Relate, and accurate v3 vacuity wording!
    let cert = check_source(
        include_str!("../../../specs/machines/delegated_cert.wrela"),
        DEFAULTS,
    )
    .unwrap();
    assert!(cert.english_audit.contains("verify_latency"));
    assert!(
        cert.render_english_audit_zoomed(AuditZoom::Summary)
            .contains("verify_latency")
    );
    assert!(
        !cert
            .english_audit
            .contains("per-handler non-vacuity verified")
    );
    assert!(cert.english_audit.contains("SMT/Lean"));

    let declass_to_when = r#"
        protocol p {
          role Vault
          role Auditor
          state durable s : U64 secret = 0
          state durable ready : Bool = false
          step reveal from Vault to Auditor() -> Result<U64, Reject> {
            require ready
            declassify s to Auditor when ready
            reply ok(s)
          }
        }
    "#;
    let cd = check_source(declass_to_when, DEFAULTS).unwrap();
    assert!(cd.english_audit.contains("to Auditor"));
    assert!(cd.english_audit.contains("when ready"));
}

#[test]
fn audit_h_h1_stream_productivity_hardening() {
    for bad_stream in [
        // Empty stream (no chunk, no output ensure)
        "stream s { input x : U64 output y : U64 within 8 steps }",
        // Unit-only output
        "stream s { input x : U64 output y : Unit on chunk { reply () } within 8 steps }",
        // Dead guard `require false`
        "stream s { input x : U64 output y : U64 on chunk { require false reply x } within 8 steps }",
        // Vacuous `ensure len(y) == 0`
        "stream s { input x : Array<U64>[1..8] output y : Array<U64>[0..8] on chunk { ensure len(y) == 0 reply y } within 8 steps }",
        // True `min_n == 0` causes `within 1 * len(x) steps` to evaluate to 0 at n=0
        "stream s { input x : Array<U64>[0..8] output y : U64 on chunk { reply 0 } within 1 * len(x) steps }",
    ] {
        assert!(
            matches!(
                check_source(bad_stream, DEFAULTS),
                Err(SpecError::NonProductiveStream { .. })
            ),
            "non-productive stream must be rejected:\n{bad_stream}"
        );
    }

    // Unbound BudgetDim::Param rejected with UnboundIdent!
    let unbound_param_stream = "stream s { input x : U64 output y : U64 on chunk { reply x } within 1 * ghost_param steps }";
    assert!(matches!(
        check_source(unbound_param_stream, DEFAULTS),
        Err(SpecError::UnboundIdent { ref name, .. }) if name == "ghost_param"
    ));
}

#[test]
fn audit_h_h2_l3_hex_floats_float_tokens_control_bytes() {
    // H2: Hex floats and all IEEE-754 tokens MUST be rejected with FloatLiteralForbidden!
    for float_src in [
        "spec f { input x : U64 output y : U64 ensure y == 0x1.fp2 }",
        "spec f { input x : U64 output y : U64 ensure y == 0x1.0p0 }",
        "spec f { input x : U64 output y : U64 ensure y == 0x1p3 }",
        "spec f { input x : U64 output y : U64 ensure y == 0x1P-2 }",
        "spec f { input x : U64 output y : U64 ensure y == nan }",
        "spec f { input x : U64 output y : U64 ensure y == NAN }",
        "spec f { input x : U64 output y : U64 ensure y == inf }",
        "spec f { input x : U64 output y : U64 ensure y == Inf }",
        "spec f { input x : U64 output y : U64 ensure y == INF }",
        "spec f { input x : U64 output y : U64 ensure y == Infinity }",
        "spec f { input x : f32 output y : U64 ensure y == 0 }",
        "spec f { input x : f64 output y : U64 ensure y == 0 }",
        "spec f { input x : F32 output y : U64 ensure y == 0 }",
        "spec f { input x : F64 output y : U64 ensure y == 0 }",
        "spec f { input x : float output y : U64 ensure y == 0 }",
        "spec f { input x : double output y : U64 ensure y == 0 }",
    ] {
        assert!(
            matches!(
                check_source(float_src, DEFAULTS),
                Err(SpecError::Lex {
                    kind: LexErrorKind::FloatLiteralForbidden,
                    ..
                })
            ),
            "H2 must reject with FloatLiteralForbidden: {float_src}"
        );
    }

    // L3: Raw ASCII control bytes inside string literals MUST be rejected!
    for ctrl in [0x00u8, 0x07, 0x09, 0x1b, 0x7f] {
        let mut s = String::from("spec s { label \"a");
        s.push(ctrl as char);
        s.push_str("b\" input x : U64 output y : U64 ensure y == x }");
        assert!(
            matches!(
                check_source(&s, DEFAULTS),
                Err(SpecError::Lex {
                    kind: LexErrorKind::UnexpectedChar,
                    ..
                })
            ),
            "L3 must reject raw control byte 0x{ctrl:02x} in string literal"
        );
    }
}

#[test]
fn audit_h_h3_h4_h5_m6_l1_l2_deploy_wire_and_validation() {
    // H3: Adding `label` inside a pure v2 `deploy` block MUST NOT change DeployId or flip is_extended!
    let seats_base = include_str!("../../../specs/machines/seats.wrela");
    let seats_labeled_deploy = seats_base.replace(
        "deploy seats {\n",
        "deploy seats {\n  label \"ops deployment comment\"\n",
    );
    let c1 = check_source(seats_base, DEFAULTS).unwrap();
    let c2 = check_source(&seats_labeled_deploy, DEFAULTS).unwrap();
    assert!(!c2.spec_meta.is_extended);
    assert_eq!(c1.behavior_id, c2.behavior_id);
    assert_eq!(c1.deploy_id, c2.deploy_id);

    // H4: Non-primary & compose child deploy blocks MUST be validated and affect DeployId!
    let bad_secondary_deploy = r#"
        machine main_m {
          state durable x : U64 = 0
          on f() -> Result<U64, Reject> { let v = x reply ok(v) }
        }
        spec helper_s {
          input x : U64
          output y : U64
          ensure y == x
        }
        deploy main_m { budget steps <= 64 }
        deploy helper_s { target(nonexistent_isa) budget steps <= 64 }
    "#;
    assert!(matches!(
        check_source(bad_secondary_deploy, DEFAULTS),
        Err(SpecError::InvalidDomain { .. })
    ));

    let compose_child_deploy_a = r#"
        machine child {
          state durable x : U64 = 0
          on f() -> Result<U64, Reject> { let v = x reply ok(v) }
        }
        async compose top {
          use c : child
          expose on f() -> c.f()
        }
        deploy child { budget steps <= 64 }
        deploy top { budget steps <= 256 }
    "#;
    let compose_child_deploy_b = compose_child_deploy_a.replace(
        "deploy child { budget steps <= 64 }",
        "deploy child { budget steps <= 128 }",
    );
    let cca = check_source(compose_child_deploy_a, DEFAULTS).unwrap();
    let ccb = check_source(&compose_child_deploy_b, DEFAULTS).unwrap();
    assert_eq!(cca.behavior_id, ccb.behavior_id);
    assert_ne!(cca.deploy_id, ccb.deploy_id);
    assert_ne!(cca.encode_deploy_wire(), ccb.encode_deploy_wire());
    let LoweredSpec::Compose(ref comp_a) = cca.lowered else {
        panic!("expected compose");
    };
    assert_eq!(comp_a.children[0].budget.const_val, 64);

    // H4: Inline v3 budgets (`queries`, `erased_bits`) MUST affect DeployId & encode_deploy_wire!
    let inline_q1 = "spec s { input x : U64 output y : U64 ensure y == x budget queries <= 1 }";
    let inline_q2 = "spec s { input x : U64 output y : U64 ensure y == x budget queries <= 2 }";
    let cq1 = check_source(inline_q1, DEFAULTS).unwrap();
    let cq2 = check_source(inline_q2, DEFAULTS).unwrap();
    assert_eq!(cq1.behavior_id, cq2.behavior_id);
    assert_ne!(cq1.deploy_id, cq2.deploy_id);
    assert_ne!(cq1.encode_deploy_wire(), cq2.encode_deploy_wire());

    // H5: DeployBlock framing, Option<T> presence tags (None vs Some(0)/Some("none")), and multiple `within` deadlines!
    let tel_omitted = r#"
        spec s { input x : U64 output y : U64 ensure y == x }
        deploy s { budget steps <= 32 telemetry { retention = 1 days } }
    "#;
    let tel_explicit_zero = r#"
        spec s { input x : U64 output y : U64 ensure y == x }
        deploy s { budget steps <= 32 telemetry { retention = 1 days replays = none sink = local_ring } }
    "#;
    let ct1 = check_source(tel_omitted, DEFAULTS).unwrap();
    let ct2 = check_source(tel_explicit_zero, DEFAULTS).unwrap();
    assert_ne!(
        ct1.encode_deploy_wire(),
        ct2.encode_deploy_wire(),
        "H5: None vs Some('none')/Some('local_ring') must not collide in deploy wire"
    );

    let multi_within_a = r#"
        spec s { input x : U64 output y : U64 ensure y == x }
        deploy s { budget steps <= 32 within 10 ms within 8 ms }
    "#;
    let multi_within_b = r#"
        spec s { input x : U64 output y : U64 ensure y == x }
        deploy s { budget steps <= 32 within 20 ms within 8 ms }
    "#;
    let cw1 = check_source(multi_within_a, DEFAULTS).unwrap();
    let cw2 = check_source(multi_within_b, DEFAULTS).unwrap();
    assert_ne!(
        cw1.encode_deploy_wire(),
        cw2.encode_deploy_wire(),
        "H5: all `within` deadlines must be preserved in deploy wire"
    );

    // H5: Moving a target clause from deploy A to deploy B MUST change encode_deploy_wire!
    let move_a = r#"
        machine m1 { state durable x : U64 = 0 on f() -> Result<U64, Reject> { let v = x reply ok(v) } }
        machine m2 { state durable y : U64 = 0 on g() -> Result<U64, Reject> { let v = y reply ok(v) } }
        deploy m1 { target(rv64im_zbb) budget steps <= 64 }
        deploy m2 { budget steps <= 64 }
    "#;
    let move_b = r#"
        machine m1 { state durable x : U64 = 0 on f() -> Result<U64, Reject> { let v = x reply ok(v) } }
        machine m2 { state durable y : U64 = 0 on g() -> Result<U64, Reject> { let v = y reply ok(v) } }
        deploy m1 { budget steps <= 64 }
        deploy m2 { target(rv64im_zbb) budget steps <= 64 }
    "#;
    let cma = check_source(move_a, DEFAULTS).unwrap();
    let cmb = check_source(move_b, DEFAULTS).unwrap();
    assert_ne!(
        cma.encode_deploy_wire(),
        cmb.encode_deploy_wire(),
        "H5: DeployBlock framing must distinguish moving clauses between deploy blocks"
    );

    // M6: Duplicate `tie` in v3 PureSpec & second `recover within 0 steps` rejected!
    let dup_tie = r#"
        spec s {
          input x : U8
          output y : U8
          ensure y == x
          tie any
          tie smallest_index
        }
    "#;
    assert!(matches!(
        check_source(dup_tie, DEFAULTS),
        Err(SpecError::Parse { .. })
    ));

    let bad_second_recover = r#"
        machine m {
          state durable x : U64 = 0
          recover within 2 steps
          recover within 0 steps
          on f() -> Result<U64, Reject> { reply ok(x) }
        }
    "#;
    assert!(matches!(
        check_source(bad_second_recover, DEFAULTS),
        Err(SpecError::InvalidDomain { .. })
    ));

    // L1: Duration / Size overflow rejected with InvalidDomain!
    let dur_overflow = r#"
        spec s { input x : U64 output y : U64 ensure y == x }
        deploy s { budget steps <= 32 within 1000000000000 days }
    "#;
    assert!(matches!(
        check_source(dur_overflow, DEFAULTS),
        Err(SpecError::InvalidDomain { .. })
    ));

    let size_overflow = r#"
        spec s { input x : U64 output y : U64 ensure y == x }
        deploy s { budget steps <= 32 telemetry { max_size = 1000000000 TiB } }
    "#;
    assert!(matches!(
        check_source(size_overflow, DEFAULTS),
        Err(SpecError::InvalidDomain { .. })
    ));

    // L2: GCD-normalized RatLit (`2 / 4` == `1 / 2`, `6 / 12` == `1 / 2`, `0 / 7` == `0 / 1`) in behavior and deploy!
    let rat_a = r#"
        spec s {
          input x : Real +- 2 / 4
          output y : Real +- 6 / 12
          ensure y == x
          hyper diff_private(4 / 8)
        }
        deploy s {
          budget steps <= 32
          critic c { confidence >= 90 / 100 }
          require accuracy >= 50 / 100 with confidence >= 950 / 1000
          require err_rate >= 0 / 7
        }
    "#;
    let rat_b = r#"
        spec s {
          input x : Real +- 1 / 2
          output y : Real +- 1 / 2
          ensure y == x
          hyper diff_private(1 / 2)
        }
        deploy s {
          budget steps <= 32
          critic c { confidence >= 9 / 10 }
          require accuracy >= 1 / 2 with confidence >= 19 / 20
          require err_rate >= 0 / 1
        }
    "#;
    let cra = check_source(rat_a, DEFAULTS).unwrap();
    let crb = check_source(rat_b, DEFAULTS).unwrap();
    assert_eq!(cra.behavior_id, crb.behavior_id);
    assert_eq!(cra.deploy_id, crb.deploy_id);
    assert_eq!(cra.encode_deploy_wire(), crb.encode_deploy_wire());
}

// ---------------------------------------------------------------------------
// 8. Lossless extended Behavioral Lowering (`LoweredExtendedSpec` + `DeployBudgetSpec`)
//    and `Wrela.Constitution.V3Semantics` Lean 4 Emission
// ---------------------------------------------------------------------------

#[test]
fn all_27_executable_ext_specs_lower_losslessly_and_emit_ext_lean_challenges() {
    let root = repo_root();
    let mut valid_files = Vec::new();
    collect_wrela_files(&root.join("specs"), &mut valid_files);
    assert!(valid_files.len() >= 54);

    let dummy_words = [0x0000_8067u32];
    let dummy_cost = CostBound::from_linear(4, 16, 2, 8, 1, 4, 0, 0);

    let mut base_count = 0usize;
    let mut vocab_count = 0usize;
    let mut exec_ext_count = 0usize;

    let mut seen_kinds = [false; 7]; // pure, machine, stream, relate, protocol, compose, crn

    for path in &valid_files {
        let rel = path.strip_prefix(&root).unwrap_or(path);
        let rel_str = rel.to_string_lossy();
        let src = fs::read_to_string(path).unwrap();
        if canonical::is_canonical_source(src.as_bytes()) {
            continue;
        }
        let checked = check_source(&src, DEFAULTS)
            .unwrap_or_else(|e| panic!("check_source failed on {rel_str}: {e}"));

        if is_pure_base_spec(path) {
            // Pure v2 specs: `lowered_spec` and `deploy_budget` MUST be `None`,
            // and v2 `emit_challenge_lean` MUST remain 100% unchanged!
            base_count += 1;
            assert!(
                checked.lowered_spec.is_none(),
                "pure v2 spec {rel_str} must keep lowered_spec == None"
            );
            assert!(
                checked.deploy_budget.is_none(),
                "pure v2 spec {rel_str} must keep deploy_budget == None"
            );
            let base_chal = checked
                .emit_challenge_lean(&dummy_words, &dummy_cost)
                .unwrap_or_else(|e| panic!("v2 emit_challenge_lean failed on {rel_str}: {e}"));
            assert!(base_chal.contains("import WrelaCore.Constitution.Bridge"));
            assert!(base_chal.contains("WrelaCore.Constitution.TotalCorrect"));
            assert!(
                checked
                    .emit_ext_challenge_lean(&dummy_words, &dummy_cost)
                    .is_err(),
                "pure v2 spec {rel_str} must not emit v3 Challenge.lean via CheckedSpec"
            );
            continue;
        }

        if checked.spec_meta.spec_kind == ExtendedSpecKind::Vocab {
            // Vocab-only libraries: `check_source` succeeds, `lowered_spec` is `None`,
            // and `emit_ext_challenge_lean` / `lower_ext_file` reject them cleanly!
            vocab_count += 1;
            assert!(
                checked.lowered_spec.is_none(),
                "vocab-only file {rel_str} must have lowered_spec == None"
            );
            assert!(
                checked.deploy_budget.is_none(),
                "vocab-only file {rel_str} must have deploy_budget == None"
            );
            assert!(
                checked
                    .emit_ext_challenge_lean(&dummy_words, &dummy_cost)
                    .is_err(),
                "vocab-only file {rel_str} must reject emit_ext_challenge_lean"
            );
            assert!(
                checked.emit_ext_refute_challenge_lean().is_err(),
                "vocab-only file {rel_str} must reject emit_ext_refute_challenge_lean"
            );
            assert!(
                lower_ext_file(&checked.ast, &checked.spec_meta, &checked.lowered, None).is_err(),
                "vocab-only file {rel_str} must be rejected by lower_ext_file"
            );
            continue;
        }

        // Executable extended spec: MUST have lossless non-empty `lowered_spec` AND `deploy_budget`!
        exec_ext_count += 1;
        let v3 = checked
            .lowered_spec
            .as_ref()
            .unwrap_or_else(|| panic!("executable v3+ spec {rel_str} missing lowered_spec"));
        let deploy = checked
            .deploy_budget
            .as_ref()
            .unwrap_or_else(|| panic!("executable v3+ spec {rel_str} missing deploy_budget"));

        assert!(
            v3.has_non_empty_behavior(),
            "executable v3+ spec {rel_str} lowered to a hollow spec"
        );
        assert!(
            deploy.is_valid(),
            "executable v3+ spec {rel_str} produced invalid DeployBudgetSpec"
        );
        assert_eq!(v3.name(), checked.name());

        match v3 {
            LoweredExtendedSpec::Pure(p) => {
                seen_kinds[0] = true;
                assert!(!p.inputs.is_empty(), "{rel_str}: empty inputs");
                assert!(!p.outputs.is_empty(), "{rel_str}: empty outputs");
                assert!(!p.ensures.is_empty(), "{rel_str}: empty ensures stub!");
            }
            LoweredExtendedSpec::Machine(m) => {
                seen_kinds[1] = true;
                assert!(!m.handlers.is_empty(), "{rel_str}: empty handlers stub!");
                for h in &m.handlers {
                    assert!(
                        !h.stmts.is_empty(),
                        "{rel_str}: handler '{}' has empty stmts!",
                        h.name
                    );
                }
            }
            LoweredExtendedSpec::Stream(s) => {
                seen_kinds[2] = true;
                assert!(s.productive, "{rel_str}: stream must be productive");
                assert!(!s.outputs.is_empty(), "{rel_str}: stream empty outputs");
                assert!(
                    !s.chunk_stmts.is_empty(),
                    "{rel_str}: stream chunk_stmts must be non-empty"
                );
                assert!(
                    deploy.stream_within_steps.is_some(),
                    "{rel_str}: stream deploy budget must record streamWithinSteps"
                );
            }
            LoweredExtendedSpec::Relate(r) => {
                seen_kinds[3] = true;
                assert!(!r.ensures.is_empty(), "{rel_str}: relate empty ensures");
                assert!(
                    !r.roundtrips.is_empty(),
                    "{rel_str}: relate empty roundtrips"
                );
            }
            LoweredExtendedSpec::Protocol(pr) => {
                seen_kinds[4] = true;
                assert!(!pr.roles.is_empty(), "{rel_str}: protocol empty roles");
                assert!(!pr.steps.is_empty(), "{rel_str}: protocol empty steps");
                assert!(
                    !pr.invariants.is_empty(),
                    "{rel_str}: protocol empty invariants"
                );
            }
            LoweredExtendedSpec::Compose(c) => {
                seen_kinds[5] = true;
                assert!(
                    !c.children.is_empty() || !c.spawns.is_empty(),
                    "{rel_str}: compose has zero children/spawns"
                );
                for (alias, ch) in &c.children {
                    assert!(
                        !ch.handlers.is_empty(),
                        "{rel_str}: compose child '{alias}' has empty handlers!"
                    );
                }
                assert!(
                    !c.invariants.is_empty(),
                    "{rel_str}: compose empty invariants"
                );
                assert!(
                    !c.exposed_handlers.is_empty(),
                    "{rel_str}: compose empty exposed_handlers"
                );
            }
            LoweredExtendedSpec::Crn(crn) => {
                seen_kinds[6] = true;
                assert!(
                    !crn.populations.is_empty(),
                    "{rel_str}: crn empty populations"
                );
                assert!(!crn.rules.is_empty(), "{rel_str}: crn empty rules");
                assert!(
                    !crn.invariants.is_empty(),
                    "{rel_str}: crn empty invariants"
                );
                assert!(!crn.handlers.is_empty(), "{rel_str}: crn empty handlers");
            }
        }

        // Emit Challenge.lean and Refute Challenge.lean via BOTH free functions and CheckedSpec methods.
        let spec_lean = emit_ext_spec_lean(v3);
        let deploy_lean = emit_ext_deploy_budget_lean(deploy);
        let chal = emit_ext_challenge_lean(v3, deploy, &dummy_words, &dummy_cost)
            .unwrap_or_else(|e| panic!("emit_ext_challenge_lean failed on {rel_str}: {e}"));
        let chal_via_method = checked
            .emit_ext_challenge_lean(&dummy_words, &dummy_cost)
            .unwrap();
        assert_eq!(chal, chal_via_method);

        assert!(chal.starts_with("import WrelaCore.Constitution.ExtendedSpec\n"));
        assert!(chal.contains("def candidateWords : List (BitVec 32) := sorry"));
        assert!(
            chal.contains("def candidateCostBound : WrelaCore.Constitution.CostBound := sorry")
        );
        assert!(chal.contains("theorem candidate_words_exact :"));
        assert!(chal.contains("theorem candidate_cost_exact :"));
        assert!(chal.contains("WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec ("));
        assert!(chal.contains("WrelaCore.Constitution.ExtendedSpec.WithinBudgetExtSpec ("));
        assert!(chal.contains("WrelaCore.Constitution.ExtendedSpec.NonVacuousExt ("));
        assert!(chal.contains(&spec_lean));
        assert!(chal.contains(&deploy_lean));
        // Audit-J1 global invariants across all 27 executable extended specs:
        assert!(
            !spec_lean.contains("ExtType.entropy 0"),
            "{rel_str}: unsized Entropy must lower to canonical 16 words, never 0"
        );
        assert!(
            !spec_lean.contains("ExtType.named \"Principal\"")
                && !spec_lean.contains("ExtType.named \"FaultModel\"")
                && !spec_lean.contains("ExtType.named \"NetworkModel\"")
                && !spec_lean.contains("ExtType.named \"Refines\""),
            "{rel_str}: ill-typed synthetic ExtParamDecl must never be emitted"
        );
        assert!(
            deploy_lean.contains("expectedStepBudget := "),
            "{rel_str}: DeployBudgetSpec must emit expectedStepBudget"
        );

        let refute = emit_ext_refute_challenge_lean(v3);
        assert_eq!(refute, checked.emit_ext_refute_challenge_lean().unwrap());
        assert!(refute.starts_with("import WrelaCore.Constitution.ExtendedSpec\n"));
        assert!(refute.contains("theorem spec_impossible :"));
        assert!(refute.contains("WrelaCore.Constitution.ExtendedSpec.SpecImpossibleExt ("));
        assert!(refute.contains(&spec_lean));

        if let Ok(dump_dir) = std::env::var("WRELA_DUMP_EXT_CHALLENGES") {
            let dump_path = std::path::Path::new(&dump_dir);
            let _ = fs::create_dir_all(dump_path);
            let stem = rel_str.replace(['/', '.'], "_");
            fs::write(dump_path.join(format!("{stem}_Challenge.lean")), &chal).unwrap();
            fs::write(dump_path.join(format!("{stem}_Refute.lean")), &refute).unwrap();
        }
    }

    assert_eq!(base_count, 11, "expected 11 pure v2 specs");
    assert_eq!(vocab_count, 3, "expected 3 vocab-only libraries");
    assert_eq!(
        exec_ext_count, 25,
        "expected 25 legacy executable extended specs"
    );
    assert!(
        seen_kinds.iter().all(|&b| b),
        "all 7 V3Spec kinds must be exercised across the 25 legacy executable specs: {seen_kinds:?}"
    );
}

#[test]
fn ext_challenge_lean_wires_live_domain_hooks_for_physics_and_crn_only() {
    let dummy_words = [0x0000_8067u32];
    let dummy_cost = CostBound::from_linear(0, 1, 0, 0, 0, 1, 0, 0);

    // 1. Physics spec (`optics_pbr_cel.wrela`) MUST import `WrelaTargets.Domains.PhysicsBridge`
    //    and wire `physicsDomainHooks` live into all 3 challenge theorems + refutation theorem.
    let optics = check_source(
        include_str!("../../../specs/streams/optics_pbr_cel.wrela"),
        DEFAULTS,
    )
    .expect("check optics_pbr_cel.wrela");
    let optics_chal = optics
        .emit_ext_challenge_lean(&dummy_words, &dummy_cost)
        .expect("emit optics challenge");
    assert!(optics_chal.contains(
        "import WrelaCore.Constitution.ExtendedSpec\nimport WrelaTargets.Domains.PhysicsBridge\n"
    ));
    assert!(optics_chal.contains("WrelaTargets.Domains.PhysicsBridge.physicsDomainHooks := sorry"));
    assert!(!optics_chal.contains("WrelaTargets.Domains.PopulationCrn"));
    let optics_refute = optics.emit_ext_refute_challenge_lean().unwrap();
    assert!(optics_refute.contains("import WrelaTargets.Domains.PhysicsBridge\n"));
    assert!(
        optics_refute.contains("WrelaTargets.Domains.PhysicsBridge.physicsDomainHooks := sorry")
    );

    // 2. CRN spec (`crn_majority.wrela`) MUST import `WrelaTargets.Domains.PopulationCrn`
    //    and wire `crnDomainHooks` live into all 3 challenge theorems + refutation theorem.
    let crn = check_source(
        include_str!("../../../specs/targets/crn_majority.wrela"),
        DEFAULTS,
    )
    .expect("check crn_majority.wrela");
    let crn_chal = crn
        .emit_ext_challenge_lean(&dummy_words, &dummy_cost)
        .expect("emit crn challenge");
    assert!(crn_chal.contains(
        "import WrelaCore.Constitution.ExtendedSpec\nimport WrelaTargets.Domains.PopulationCrn\n"
    ));
    assert!(crn_chal.contains("WrelaTargets.Domains.PopulationCrn.crnDomainHooks := sorry"));
    assert!(!crn_chal.contains("WrelaTargets.Domains.PhysicsBridge"));
    let crn_refute = crn.emit_ext_refute_challenge_lean().unwrap();
    assert!(crn_refute.contains("import WrelaTargets.Domains.PopulationCrn\n"));
    assert!(crn_refute.contains("WrelaTargets.Domains.PopulationCrn.crnDomainHooks := sorry"));

    // 3. Core spec (`fixed_sqrt.wrela`) MUST import ONLY `WrelaCore.Constitution.ExtendedSpec`
    //    with ZERO `WrelaTargets` imports.
    let core = check_source(
        include_str!("../../../specs/algorithms/fixed_sqrt.wrela"),
        DEFAULTS,
    )
    .expect("check fixed_sqrt.wrela");
    let core_chal = core
        .emit_ext_challenge_lean(&dummy_words, &dummy_cost)
        .expect("emit core challenge");
    assert!(core_chal.starts_with("import WrelaCore.Constitution.ExtendedSpec\n\n"));
    assert!(!core_chal.contains("WrelaTargets"));
    assert!(!core_chal.contains("DomainHooks"));
}

#[test]
fn ext_spec_lean_detailed_clause_preservation_across_all_constructs() {
    // 1. Pure with causalDo + hyperField + entropies (causal_pricing.wrela)
    let causal = check_source(
        include_str!("../../../specs/algorithms/causal_pricing.wrela"),
        DEFAULTS,
    )
    .unwrap();
    let LoweredExtendedSpec::Pure(ref cp) = *causal.lowered_spec.as_ref().unwrap() else {
        panic!("expected Pure");
    };
    assert_eq!(cp.inputs.len(), 4);
    assert_eq!(cp.outputs.len(), 2);
    assert_eq!(cp.entropies.len(), 1);
    assert_eq!(cp.requires.len(), 4);
    assert_eq!(cp.ensures.len(), 2);
    assert_eq!(cp.hypers.len(), 2);
    let causal_lean = causal.emit_ext_spec_lean().unwrap();
    assert!(causal_lean.contains("ExtExpr.causalDo"));
    assert!(causal_lean.contains("ExtExpr.hyperField"));

    // 2. Machine with secret state, recover, hyper, declassify (sealed_auction.wrela)
    let auction = check_source(
        include_str!("../../../specs/machines/sealed_auction.wrela"),
        DEFAULTS,
    )
    .unwrap();
    let LoweredExtendedSpec::Machine(ref am) = *auction.lowered_spec.as_ref().unwrap() else {
        panic!("expected Machine");
    };
    assert_eq!(am.states.len(), 3);
    assert_eq!(am.invariants.len(), 1);
    assert_eq!(am.recovers.len(), 1);
    assert_eq!(am.recovers[0].steps, 1);
    assert_eq!(am.hypers.len(), 1);
    assert_eq!(am.handlers.len(), 2);
    let auction_lean = auction.emit_ext_spec_lean().unwrap();
    assert!(auction_lean.contains("ExtSecrecy.sec"));
    assert!(auction_lean.contains("ExtStmt.declassify"));

    // 3. Machine with persist_barrier + top-level hyperproperty (sec_hw_enclave.wrela)
    let enclave = check_source(
        include_str!("../../../specs/targets/sec_hw_enclave.wrela"),
        DEFAULTS,
    )
    .unwrap();
    let LoweredExtendedSpec::Machine(ref em) = *enclave.lowered_spec.as_ref().unwrap() else {
        panic!("expected Machine");
    };
    assert_eq!(em.hypers.len(), 1);
    assert_eq!(em.handlers.len(), 3);
    let enclave_lean = enclave.emit_ext_spec_lean().unwrap();
    assert!(enclave_lean.contains("ExtStmt.persistBarrier"));
    assert!(enclave_lean.contains("ExtExpr.hyperField"));

    // 4. Machine with top-level extern port canonical formal assumptions (baremetal_virtio_os.wrela)
    let os = check_source(
        include_str!("../../../specs/targets/baremetal_virtio_os.wrela"),
        DEFAULTS,
    )
    .unwrap();
    let LoweredExtendedSpec::Machine(ref om) = *os.lowered_spec.as_ref().unwrap() else {
        panic!("expected Machine");
    };
    assert_eq!(om.extern_ports.len(), 1);
    assert_eq!(om.extern_ports[0].name, "rv64_virt_mmio");
    assert_eq!(om.extern_ports[0].assumptions.len(), 3);
    assert!(
        os.emit_ext_spec_lean()
            .unwrap()
            .contains("uart_lsr_tx_empty_bit")
    );

    // 5. Machine with recover via handler + nested ifElse (self_stab_counter.wrela)
    let stab = check_source(
        include_str!("../../../specs/machines/self_stab_counter.wrela"),
        DEFAULTS,
    )
    .unwrap();
    let LoweredExtendedSpec::Machine(ref sm) = *stab.lowered_spec.as_ref().unwrap() else {
        panic!("expected Machine");
    };
    assert_eq!(sm.recovers.len(), 1);
    assert_eq!(sm.recovers[0].steps, 2);
    assert_eq!(sm.recovers[0].via_handler.as_deref(), Some("scrub"));
    assert!(
        stab.emit_ext_spec_lean()
            .unwrap()
            .contains("ExtStmt.ifElse")
    );

    // 6. Pure with inductive predicate lowered into defs (graph_shortest_path.wrela)
    let gsp = check_source(
        include_str!("../../../specs/algorithms/graph_shortest_path.wrela"),
        DEFAULTS,
    )
    .unwrap();
    let LoweredExtendedSpec::Pure(ref gp) = *gsp.lowered_spec.as_ref().unwrap() else {
        panic!("expected Pure");
    };
    assert_eq!(gp.defs.len(), 1);
    assert_eq!(gp.defs[0].name, "graph_path");
    assert_eq!(gp.requires.len(), 4);
    assert_eq!(gp.ensures.len(), 2);

    // 7. Relate with symmetric encode/decode budgets (rle_codec.wrela)
    let rle = check_source(
        include_str!("../../../specs/algorithms/rle_codec.wrela"),
        DEFAULTS,
    )
    .unwrap();
    let LoweredExtendedSpec::Relate(ref rr) = *rle.lowered_spec.as_ref().unwrap() else {
        panic!("expected Relate");
    };
    assert_eq!(rr.ensures.len(), 3);
    assert_eq!(rr.roundtrips.len(), 2);
    let rle_dep = rle.deploy_budget.unwrap();
    assert_eq!(rle_dep.encode_step_budget.unwrap().lin_num, 24);
    assert_eq!(rle_dep.encode_step_budget.unwrap().const_val, 64);
    assert_eq!(rle_dep.decode_step_budget.unwrap().lin_num, 24);
    assert_eq!(rle_dep.decode_step_budget.unwrap().const_val, 64);

    // 8. Pure with expected_steps budget (randomized_select.wrela)
    let rsel = check_source(
        include_str!("../../../specs/algorithms/randomized_select.wrela"),
        DEFAULTS,
    )
    .unwrap();
    let rsel_dep = rsel.deploy_budget.unwrap();
    assert_eq!(rsel_dep.step_budget.quad_mul, 4);
    assert_eq!(rsel_dep.expected_steps_num, Some(12 * 1024 + 32));
    assert_eq!(rsel_dep.expected_steps_den, Some(1));

    // 9. Async Compose with recursive children, routes, exposedHandlers, exposedEffects (bft_payment_cluster.wrela)
    let bft = check_source(
        include_str!("../../../specs/machines/bft_payment_cluster.wrela"),
        DEFAULTS,
    )
    .unwrap();
    let LoweredExtendedSpec::Compose(ref bc) = *bft.lowered_spec.as_ref().unwrap() else {
        panic!("expected Compose");
    };
    assert!(bc.is_async);
    assert_eq!(bc.children.len(), 3);
    assert_eq!(bc.routes.len(), 1);
    assert_eq!(bc.exposed_handlers.len(), 3);
    assert_eq!(bc.exposed_effects.len(), 2);
    assert_eq!(bc.invariants.len(), 5);
    assert_eq!(bc.ensures.len(), 1);
    assert_eq!(bc.max_hops, 8);

    // 10. CRN with populations, rules, invariants, handlers, expected_steps (crn_majority.wrela)
    let crn = check_source(
        include_str!("../../../specs/targets/crn_majority.wrela"),
        DEFAULTS,
    )
    .unwrap();
    let LoweredExtendedSpec::Crn(ref cs) = *crn.lowered_spec.as_ref().unwrap() else {
        panic!("expected Crn");
    };
    assert_eq!(cs.populations.len(), 1);
    assert_eq!(cs.rules.len(), 3);
    assert_eq!(cs.states.len(), 2);
    assert_eq!(cs.invariants.len(), 6);
    assert_eq!(cs.handlers.len(), 2);
    let crn_dep = crn.deploy_budget.unwrap();
    assert_eq!(crn_dep.expected_steps_num, Some(4 * 64 * 6));
    assert_eq!(crn_dep.expected_steps_den, Some(1));

    // 11. Protocol with roles, states, effects, invariants, steps (session_escrow.wrela)
    let escrow = check_source(
        include_str!("../../../specs/machines/session_escrow.wrela"),
        DEFAULTS,
    )
    .unwrap();
    let LoweredExtendedSpec::Protocol(ref ep) = *escrow.lowered_spec.as_ref().unwrap() else {
        panic!("expected Protocol");
    };
    assert_eq!(ep.roles, vec!["Buyer", "Seller", "Escrow"]);
    assert_eq!(ep.states.len(), 6);
    assert_eq!(ep.effects.len(), 3);
    assert_eq!(ep.invariants.len(), 8);
    assert_eq!(ep.steps.len(), 6);
    // First step `fund` has `when phase == EscrowPhase::Init` + 4 requires + 4 nexts + 1 emit + 1 reply = 11 stmts
    assert_eq!(ep.steps[0].stmts.len(), 11);

    // 12. Pure with forallTyped + top-level hyperproperty (zk_commit_proof.wrela)
    let zk = check_source(
        include_str!("../../../specs/algorithms/zk_commit_proof.wrela"),
        DEFAULTS,
    )
    .unwrap();
    let LoweredExtendedSpec::Pure(ref zp) = *zk.lowered_spec.as_ref().unwrap() else {
        panic!("expected Pure");
    };
    assert_eq!(zp.defs.len(), 6);
    assert_eq!(zp.ensures.len(), 5);
    assert_eq!(zp.hypers.len(), 1);
    assert!(
        zk.emit_ext_spec_lean()
            .unwrap()
            .contains("ExtExpr.forallTyped")
    );
}

#[test]
fn ext_spec_lean_strict_deploy_and_label_invariance() {
    // 1. Machine deploy mutations: budget, target, telemetry, stripping deploy, and label prose
    let auction_base = include_str!("../../../specs/machines/sealed_auction.wrela");
    let auction_budget = auction_base.replace("budget steps <= 256", "budget steps <= 1024");
    let auction_target = auction_base.replace("target(rv64im_zbb)", "target(rv64imv)");
    let auction_tel = auction_base
        .replace("retention = 7 days", "retention = 30 days")
        .replace("max_size = 2 GiB", "max_size = 16 GiB")
        .replace("sink = local_ring", "sink = otlp(\"https://otel.local\")");
    let auction_no_deploy = auction_base.split("deploy SealedAuction").next().unwrap();
    let auction_relabel = auction_base.replace(
        "Sealed-bid auction with secret bids, close-only winner declassification, and 1-step recovery",
        "UNTRUSTED LABEL MUTATION",
    );

    let c_base = check_source(auction_base, DEFAULTS).unwrap();
    let base_ext_lean = c_base.emit_ext_spec_lean().unwrap();
    let base_dep_lean = c_base.emit_ext_deploy_budget_lean().unwrap();

    for (label, mutated) in [
        ("budget", auction_budget.as_str()),
        ("target", auction_target.as_str()),
        ("telemetry", auction_tel.as_str()),
        ("no_deploy", auction_no_deploy),
        ("relabel", auction_relabel.as_str()),
    ] {
        let c_mut = check_source(mutated, DEFAULTS).unwrap();
        assert_eq!(
            base_ext_lean,
            c_mut.emit_ext_spec_lean().unwrap(),
            "mutating {label} MUST leave emit_ext_spec_lean 100% bit-for-bit identical"
        );
        assert_eq!(c_base.lowered_spec, c_mut.lowered_spec);
    }
    // Budget mutation MUST change emit_ext_deploy_budget_lean and DeployId!
    let c_budget = check_source(&auction_budget, DEFAULTS).unwrap();
    assert_ne!(
        base_dep_lean,
        c_budget.emit_ext_deploy_budget_lean().unwrap()
    );
    assert_ne!(c_base.deploy_id, c_budget.deploy_id);
    // Target / telemetry mutations MUST change DeployId!
    assert_ne!(
        c_base.deploy_id,
        check_source(&auction_target, DEFAULTS).unwrap().deploy_id
    );
    assert_ne!(
        c_base.deploy_id,
        check_source(&auction_tel, DEFAULTS).unwrap().deploy_id
    );

    // 2. Stream numeric `within B steps` (keeping deploy <= within!), deadline, jitter, critic, optimize mutations (optics_pbr_cel.wrela)
    let opt_base = include_str!("../../../specs/streams/optics_pbr_cel.wrela");
    let opt_within = opt_base.replace("within 65536 steps", "within 131072 steps");
    let opt_critic = opt_base
        .replace("min_samples = 2000", "min_samples = 9000")
        .replace("minimize frame_time", "minimize gpu_energy")
        .replace("within 8 ms", "within 4 ms")
        .replace("jitter <= 500 us", "jitter <= 100 us");

    let co_base = check_source(opt_base, DEFAULTS).unwrap();
    let co_within = check_source(&opt_within, DEFAULTS).unwrap();
    let co_critic = check_source(&opt_critic, DEFAULTS).unwrap();

    assert_eq!(
        co_base.emit_ext_spec_lean().unwrap(),
        co_within.emit_ext_spec_lean().unwrap(),
        "mutating stream `within B steps` MUST leave emit_ext_spec_lean bit-identical"
    );
    assert_ne!(
        co_base.emit_ext_deploy_budget_lean().unwrap(),
        co_within.emit_ext_deploy_budget_lean().unwrap(),
        "mutating stream `within B steps` MUST change emit_ext_deploy_budget_lean"
    );
    assert_eq!(
        co_base.emit_ext_spec_lean().unwrap(),
        co_critic.emit_ext_spec_lean().unwrap(),
        "mutating critic/optimize/deadline/jitter MUST leave emit_ext_spec_lean bit-identical"
    );
    assert_ne!(co_base.deploy_id, co_critic.deploy_id);

    // 3. Compose topology, optimize, SLA, budget mutations (bft_payment_cluster.wrela)
    let bft_base = include_str!("../../../specs/machines/bft_payment_cluster.wrela");
    let bft_mut = bft_base
        .replace("nodes           = 4", "nodes           = 7")
        .replace("budget steps <= 2048", "budget steps <= 4096")
        .replace("budget effects <= 8", "budget effects <= 16")
        .replace("minimize total_cost", "minimize power_watts");
    let cb_base = check_source(bft_base, DEFAULTS).unwrap();
    let cb_mut = check_source(&bft_mut, DEFAULTS).unwrap();
    assert_eq!(
        cb_base.emit_ext_spec_lean().unwrap(),
        cb_mut.emit_ext_spec_lean().unwrap(),
        "mutating compose topology/budget/effects/optimize MUST leave emit_ext_spec_lean bit-identical"
    );
    assert_ne!(
        cb_base.emit_ext_deploy_budget_lean().unwrap(),
        cb_mut.emit_ext_deploy_budget_lean().unwrap()
    );
    assert_ne!(cb_base.deploy_id, cb_mut.deploy_id);

    // 4. Relate encode/decode directional budget mutation (rle_codec.wrela)
    let rle_base = include_str!("../../../specs/algorithms/rle_codec.wrela");
    let rle_mut = rle_base.replace(
        "budget decode.steps <= 24 * len(raw) + 64",
        "budget decode.steps <= 48 * len(raw) + 128",
    );
    let cr_base = check_source(rle_base, DEFAULTS).unwrap();
    let cr_mut = check_source(&rle_mut, DEFAULTS).unwrap();
    assert_eq!(
        cr_base.emit_ext_spec_lean().unwrap(),
        cr_mut.emit_ext_spec_lean().unwrap()
    );
    assert_ne!(
        cr_base.emit_ext_deploy_budget_lean().unwrap(),
        cr_mut.emit_ext_deploy_budget_lean().unwrap()
    );

    // 5. Extern port `assume "label": expr` MUST emit formal expr (over external hardware symbols,
    // never mutable machine state!), NEVER untrusted label!
    let ext_a = r#"
        machine m {
          state durable x : U64 = 0
          extern port hw {
            assume "untrusted label alpha": hw_ready >= 1
          }
          on inc() -> Result<U64, Reject> {
            let v = x + 1
            next x = v
            reply ok(v)
          }
        }
    "#;
    let ext_b = ext_a.replace("untrusted label alpha", "COMPLETELY DIFFERENT FAKE PROSE");
    let cea = check_source(ext_a, DEFAULTS).unwrap();
    let ceb = check_source(&ext_b, DEFAULTS).unwrap();
    let lean_a = cea.emit_ext_spec_lean().unwrap();
    let lean_b = ceb.emit_ext_spec_lean().unwrap();
    assert_eq!(lean_a, lean_b);
    assert!(!lean_a.contains("untrusted label alpha"));
    assert!(!lean_b.contains("COMPLETELY DIFFERENT"));
    assert!(lean_a.contains("ExtBinOp.ge"));
    assert!(lean_a.contains("(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var \"hw_ready\")"));
}

#[test]
fn ext_fail_closed_rejects_hollow_specs_invalid_programs_and_preserves_base_bit_exact() {
    // Fail-closed: `emit_ext_challenge_lean` rejects hollow PureSpec (empty ensures),
    // hollow MachineSpec (empty handlers), empty candidate_words, oversized candidate_words,
    // and invalid CostBound / DeployBudgetSpec denominators!
    let valid_deploy = DeployBudgetSpec {
        step_budget: BudgetExpr::constant(64),
        max_effects: 0,
        stream_within_steps: None,
        encode_step_budget: None,
        decode_step_budget: None,
        expected_steps_num: None,
        expected_steps_den: None,
        expected_step_budget: None,
    };
    let valid_cost = CostBound::from_linear(1, 8, 0, 4, 0, 2, 0, 0);

    let hollow_pure = LoweredExtendedSpec::Pure(LoweredExtPureSpec {
        name: "hollow".to_string(),
        params: Vec::new(),
        structs: Vec::new(),
        enums: Vec::new(),
        defs: Vec::new(),
        vocabs: Vec::new(),
        inputs: vec![LoweredExtVarDecl {
            name: "x".to_string(),
            ty: LoweredExtType::U64,
        }],
        outputs: vec![LoweredExtVarDecl {
            name: "y".to_string(),
            ty: LoweredExtType::U64,
        }],
        entropies: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        tie: TiePolicy::Any,
        hypers: Vec::new(),
    });
    assert!(matches!(
        emit_ext_challenge_lean(&hollow_pure, &valid_deploy, &[0x0000_8067], &valid_cost),
        Err(SpecError::VacuousSpec { .. })
    ));

    let hollow_machine = LoweredExtendedSpec::Machine(LoweredExtMachineSpec {
        name: "hollow_m".to_string(),
        params: Vec::new(),
        structs: Vec::new(),
        enums: Vec::new(),
        defs: Vec::new(),
        vocabs: Vec::new(),
        states: Vec::new(),
        effects: Vec::new(),
        extern_ports: Vec::new(),
        entropies: Vec::new(),
        invariants: Vec::new(),
        recovers: Vec::new(),
        hypers: Vec::new(),
        handlers: Vec::new(),
    });
    assert!(matches!(
        emit_ext_challenge_lean(&hollow_machine, &valid_deploy, &[0x0000_8067], &valid_cost),
        Err(SpecError::VacuousSpec { .. })
    ));

    let real_ext = check_source(
        include_str!("../../../specs/algorithms/fixed_sqrt.wrela"),
        DEFAULTS,
    )
    .unwrap();
    let ext_spec = real_ext.lowered_spec.as_ref().unwrap();
    let ext_deploy = real_ext.deploy_budget.as_ref().unwrap();

    // Empty words rejected
    assert!(matches!(
        emit_ext_challenge_lean(ext_spec, ext_deploy, &[], &valid_cost),
        Err(SpecError::InvalidProgram { .. })
    ));
    // Oversized words (> MAX_EXT_PROGRAM_WORDS) rejected
    let too_big = vec![0x0000_0013u32; MAX_EXT_PROGRAM_WORDS + 1];
    assert!(matches!(
        emit_ext_challenge_lean(ext_spec, ext_deploy, &too_big, &valid_cost),
        Err(SpecError::InvalidProgram { .. })
    ));
    // Zero-denominator expectedStepsDen rejected
    let bad_deploy = DeployBudgetSpec {
        expected_steps_num: Some(10),
        expected_steps_den: Some(0),
        ..*ext_deploy
    };
    assert!(matches!(
        emit_ext_challenge_lean(ext_spec, &bad_deploy, &[0x0000_8067], &valid_cost),
        Err(SpecError::InvalidCostBound { .. })
    ));
}

// ---------------------------------------------------------------------------
// 9. Audit-J1 Companion Rust Lowering & Emission Hardening Regression Suite
//    (C1 #2, C3 #2/#3, H4 #1/#5, H5 #2/#3, H6, M2, M3, M5, L1)
// ---------------------------------------------------------------------------

fn expr_contains(e: &LoweredExtExpr, pred: &dyn Fn(&LoweredExtExpr) -> bool) -> bool {
    if pred(e) {
        return true;
    }
    match e {
        LoweredExtExpr::Old(inner)
        | LoweredExtExpr::UnOp { expr: inner, .. }
        | LoweredExtExpr::Len(inner)
        | LoweredExtExpr::ForallTyped { body: inner, .. }
        | LoweredExtExpr::ExistsTyped { body: inner, .. } => expr_contains(inner, pred),
        LoweredExtExpr::BinOp { lhs, rhs, .. }
        | LoweredExtExpr::Index {
            base: lhs,
            idx: rhs,
        }
        | LoweredExtExpr::LetIn {
            val: lhs,
            body: rhs,
            ..
        }
        | LoweredExtExpr::CausalDo {
            val: lhs,
            target: rhs,
            ..
        } => expr_contains(lhs, pred) || expr_contains(rhs, pred),
        LoweredExtExpr::Ite {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_contains(cond, pred)
                || expr_contains(then_expr, pred)
                || expr_contains(else_expr, pred)
        }
        LoweredExtExpr::Field { base, .. } => expr_contains(base, pred),
        LoweredExtExpr::StructLit { fields, .. } => {
            fields.iter().any(|(_, fe)| expr_contains(fe, pred))
        }
        LoweredExtExpr::ArrayLit(xs)
        | LoweredExtExpr::EnumLit { args: xs, .. }
        | LoweredExtExpr::Call { args: xs, .. } => xs.iter().any(|x| expr_contains(x, pred)),
        LoweredExtExpr::ForallRange { lo, hi, body, .. }
        | LoweredExtExpr::ExistsRange { lo, hi, body, .. }
        | LoweredExtExpr::SumRange { lo, hi, body, .. }
        | LoweredExtExpr::CountRange { lo, hi, body, .. } => {
            expr_contains(lo, pred) || expr_contains(hi, pred) || expr_contains(body, pred)
        }
        _ => false,
    }
}

fn expr_or_depth(e: &LoweredExtExpr) -> usize {
    match e {
        LoweredExtExpr::BinOp {
            op: LoweredExtBinOp::Or,
            lhs,
            rhs,
        } => 1 + expr_or_depth(lhs).max(expr_or_depth(rhs)),
        _ => 0,
    }
}

#[test]
fn audit_j1_c1_unsized_entropy_lowers_to_canonical_16_words() {
    for (label, src) in [
        (
            "randomized_select",
            include_str!("../../../specs/algorithms/randomized_select.wrela"),
        ),
        (
            "causal_pricing",
            include_str!("../../../specs/algorithms/causal_pricing.wrela"),
        ),
        (
            "zk_commit_proof",
            include_str!("../../../specs/algorithms/zk_commit_proof.wrela"),
        ),
    ] {
        let checked = check_source(src, DEFAULTS).unwrap();
        let LoweredExtendedSpec::Pure(ref p) = *checked.lowered_spec.as_ref().unwrap() else {
            panic!("expected Pure for {label}");
        };
        assert_eq!(p.entropies.len(), 1, "{label}: expected 1 entropy decl");
        assert_eq!(
            p.entropies[0].1, 16,
            "{label}: unsized Entropy must lower to DEFAULT_EXT_ENTROPY_WORDS (16), never 0"
        );
    }

    let crn = check_source(
        include_str!("../../../specs/targets/crn_majority.wrela"),
        DEFAULTS,
    )
    .unwrap();
    let LoweredExtendedSpec::Crn(ref cs) = *crn.lowered_spec.as_ref().unwrap() else {
        panic!("expected Crn");
    };
    let interact = cs
        .handlers
        .iter()
        .find(|h| h.name == "interact")
        .expect("interact handler");
    assert_eq!(
        interact.params[0].ty,
        LoweredExtType::Entropy { len: 16 },
        "Entropy type param must lower to canonical len=16"
    );
    let lean = crn.emit_ext_spec_lean().unwrap();
    assert!(lean.contains("ExtType.entropy 16"));
    assert!(!lean.contains("ExtType.entropy 0"));
}

#[test]
fn audit_j1_c3_compose_valid_params_child_decls_and_route_arg_map() {
    let bft_src = include_str!("../../../specs/machines/bft_payment_cluster.wrela");
    let bft = check_source(bft_src, DEFAULTS).unwrap();
    let LoweredExtendedSpec::Compose(ref bc) = *bft.lowered_spec.as_ref().unwrap() else {
        panic!("expected Compose");
    };

    // 1. ZERO invalid synthetic V3ParamDecls (no Named("Principal")/FaultModel/NetworkModel/Refines,
    //    no unknown Call("at_most_faulty"), no Chan = ArrayLit/UnitLit).
    for p in &bc.params {
        if let LoweredExtType::Named(ref n) = p.ty {
            assert!(
                !matches!(
                    n.as_str(),
                    "Principal" | "FaultModel" | "NetworkModel" | "Refines"
                ),
                "ill-typed synthetic param '{}' has invalid type Named({n})",
                p.name
            );
        }
        if matches!(p.ty, LoweredExtType::Chan { .. }) {
            assert!(
                matches!(p.val, LoweredExtExpr::U64Lit(_)),
                "channel param '{}' must lower to U64Lit matching V3Val.hasTypeBool",
                p.name
            );
        }
        assert!(
            !expr_contains(&p.val, &|e| matches!(
                e,
                LoweredExtExpr::Call { fn_name, .. } if fn_name == "at_most_faulty"
            )),
            "at_most param '{}' must not emit unbound Call(\"at_most_faulty\")",
            p.name
        );
    }
    let at_most = bc
        .params
        .iter()
        .find(|p| p.name == "__at_most_0")
        .expect("__at_most_0 param");
    assert_eq!(at_most.ty, LoweredExtType::Bool);
    assert_eq!(
        at_most.val,
        LoweredExtExpr::BinOp {
            op: LoweredExtBinOp::Le,
            lhs: Box::new(LoweredExtExpr::U64Lit(1)),
            rhs: Box::new(LoweredExtExpr::U64Lit(4)),
        }
    );

    // 2. Child machines inherit top-level params/structs so child domains never collapse.
    let ledger = bc
        .children
        .iter()
        .find(|(alias, _)| alias == "ledger")
        .map(|(_, m)| m)
        .expect("ledger child");
    assert!(
        ledger.params.iter().any(|p| p.name == "MAX_ACCOUNTS"),
        "compose child 'ledger' must inherit top-level param MAX_ACCOUNTS"
    );
    assert!(
        ledger.structs.iter().any(|s| s.name == "TxRecord"),
        "compose child 'ledger' must inherit top-level struct TxRecord"
    );

    // 3. RouteDecl argument projection preserved as `arg_map` and emitted as `argMap := [...]`.
    assert_eq!(bc.routes.len(), 1);
    assert_eq!(bc.routes[0].arg_map, vec![0, 1]);
    let bft_lean = bft.emit_ext_spec_lean().unwrap();
    assert!(bft_lean.contains("argMap := [0, 1]"));

    // 4. Reordered route arguments `route a.ev(x, y, z) -> b.handle(z, x)` -> `arg_map == [2, 0]`
    //    plus `spawn` state_word_count parity (M5).
    let reordered_compose = r#"
        machine sender {
          state durable count : U64 = 0
          effect ev(x : U64, y : U64, z : U64)
          on send(a : U64, b : U64, c : U64) -> Result<U64, Reject> {
            next count = count + 1
            emit ev(a, b, c)
            reply ok(count)
          }
        }
        machine receiver {
          state durable last_z : U64 = 0
          state durable last_x : U64 = 0
          on handle(p : U64, q : U64) -> Result<U64, Reject> {
            next last_z = p
            next last_x = q
            reply ok(p + q)
          }
        }
        async compose routed_sys {
          use a : sender
          spawn b : receiver()
          route a.ev(x, y, z) -> b.handle(z, x)
          expose on trigger(u : U64, v : U64, w : U64) -> a.send(u, v, w)
        }
    "#;
    let rc = check_source(reordered_compose, DEFAULTS).unwrap();
    let LoweredExtendedSpec::Compose(ref rc_ext) = *rc.lowered_spec.as_ref().unwrap() else {
        panic!("expected Compose");
    };
    assert_eq!(rc_ext.routes.len(), 1);
    assert_eq!(rc_ext.routes[0].arg_map, vec![2, 0]);
    assert!(
        rc.emit_ext_spec_lean()
            .unwrap()
            .contains("argMap := [2, 0]")
    );
    // M5: state_word_count includes BOTH `use a` (1 word) AND `spawn b` (2 words) = 3 words!
    assert_eq!(rc.lowered.state_word_count(), 3);
}

#[test]
fn audit_j1_h5_h4_imported_vocab_effects_extern_ports_and_vocab_invariants() {
    // 1. Authored `rmq_pg_worker` fixture: imported Postgres & RabbitMQ vocab effects populate `m.effects`
    //    with canonical tags `0..=5` and real typed parameters (matching `decodeV3EffectRecord?`).
    let worker = check_source(AUTHORED_RMQ_PG_WORKER_FIXTURE, DEFAULTS).unwrap();
    let LoweredExtendedSpec::Machine(ref wm) = *worker.lowered_spec.as_ref().unwrap() else {
        panic!("expected Machine");
    };
    let expected_effects = [
        ("pg_begin", 0u64, 1usize),
        ("pg_upsert_if_absent", 1u64, 3usize),
        ("pg_commit", 2u64, 1usize),
        ("rmq_ack", 3u64, 1usize),
        ("pg_rollback", 4u64, 1usize),
        ("rmq_nack_requeue", 5u64, 1usize),
    ];
    assert_eq!(wm.effects.len(), expected_effects.len());
    for ((name, tag, arity), actual) in expected_effects.iter().zip(wm.effects.iter()) {
        assert_eq!(actual.name, *name);
        assert_eq!(actual.tag, *tag);
        assert_eq!(actual.params.len(), *arity);
        assert!(actual.params.iter().all(|p| p.ty == LoweredExtType::U64));
    }
    assert!(
        wm.enums.iter().any(|e| e.name == "PgCommitOutcome"),
        "imported Postgres enum PgCommitOutcome must be present in LoweredExtMachineSpec"
    );
    assert!(
        wm.extern_ports.iter().any(|ep| ep.name == "pg_db")
            && wm.extern_ports.iter().any(|ep| ep.name == "rmq_broker"),
        "imported Postgres/RabbitMQ extern ports must be present in LoweredExtMachineSpec"
    );

    // 2. Inline vocab with `invariant` + `assume` + `extern port` effect:
    //    vocab invariant lands directly in `m.invariants`, assume port has non-empty assumptions
    //    matching `v3ExternPortTriggered`, and vocab port effect lands in `m.effects`.
    let vocab_machine = r#"
        vocab Store {
          param STORE_LIMIT : U64 = 100
          extern port kv {
            effect kv_put(k : U64, v : U64)
            assume "kv keys bounded": k_ok == 1
          }
          assume "store initialized": store_ready == 1
          invariant STORE_LIMIT >= 1
        }
        machine app {
          use vocab Store
          state durable count : U64 = 0
          on write(k : U64, v : U64) -> Result<U64, Reject> {
            require count < STORE_LIMIT
            next count = count + 1
            emit kv_put(k, v)
            reply ok(count)
          }
        }
    "#;
    let vm_checked = check_source(vocab_machine, DEFAULTS).unwrap();
    let LoweredExtendedSpec::Machine(ref vm) = *vm_checked.lowered_spec.as_ref().unwrap() else {
        panic!("expected Machine");
    };
    assert_eq!(vm.effects.len(), 1);
    assert_eq!(vm.effects[0].name, "kv_put");
    assert_eq!(vm.effects[0].tag, 0);
    assert_eq!(vm.effects[0].params.len(), 2);
    assert!(
        !vm.invariants.is_empty(),
        "H4 #5: VocabItem::Invariant must be lifted into machine invariants"
    );
    assert!(
        vm.defs.iter().all(|d| !d.name.starts_with("__vocab_")),
        "H4 #5: VocabItem::Invariant must not be buried in an uncalled __vocab_* def"
    );
    let assume_port = vm
        .extern_ports
        .iter()
        .find(|ep| ep.name == "Store_assumptions")
        .expect("vocab assume port");
    assert!(assume_port.effects.is_empty() && assume_port.events.is_empty());
    assert_eq!(assume_port.assumptions.len(), 1);
}

#[test]
fn audit_j1_h6_rational_division_literals_inside_expressions_lower_to_rat_lit() {
    // 1. `thermostat_ode.wrela`: verify `MAX_COOL_STEP = 1 / 4`, `MAX_HEAT_STEP = 1 / 2`,
    //    `invariant ... 0 / 1`, and inline `require abs(measured_temp - temp) <= 1 / 4`
    //    ALL lower to `RatLit` (NEVER integer floor division `BinOp(Div, 1, 4)` -> 0!).
    let thermo = check_source(
        include_str!("../../../specs/targets/thermostat_ode.wrela"),
        DEFAULTS,
    )
    .unwrap();
    let LoweredExtendedSpec::Machine(ref tm) = *thermo.lowered_spec.as_ref().unwrap() else {
        panic!("expected Machine");
    };
    let max_cool = tm
        .params
        .iter()
        .find(|p| p.name == "MAX_COOL_STEP")
        .expect("MAX_COOL_STEP param");
    assert!(
        expr_contains(&max_cool.val, &|n| {
            matches!(n, LoweredExtExpr::RatLit { num: 1, den: 4 })
        }),
        "thermostat_ode MAX_COOL_STEP must lower to RatLit(1, 4)"
    );
    let has_zero_rat_inv = tm.invariants.iter().any(|inv| {
        expr_contains(inv, &|n| {
            matches!(n, LoweredExtExpr::RatLit { num: 0, den: 1 })
        })
    });
    assert!(
        has_zero_rat_inv,
        "thermostat_ode invariants must contain RatLit(0, 1)"
    );
    // Inline regression check: `require abs(measured_temp - temp) <= 1 / 4` lowers `1 / 4` -> RatLit(1, 4)
    let inline_thermo = check_source(
        r#"
machine inline_rat_require {
  state durable temp : Real = 21 / 1
  on step(measured_temp : Real) -> Result<Real, Reject> {
    require abs(measured_temp - temp) <= 1 / 4
    next temp = measured_temp
    reply ok(measured_temp)
  }
}
deploy inline_rat_require {
  budget steps <= 64
  budget effects <= 0
}
"#,
        DEFAULTS,
    )
    .unwrap();
    let LoweredExtendedSpec::Machine(ref itm) = *inline_thermo.lowered_spec.as_ref().unwrap()
    else {
        panic!("expected Machine");
    };
    let handler = &itm.handlers[0];
    let has_quarter_rat = handler.stmts.iter().any(|st| match st {
        LoweredExtStmt::Req(e) => expr_contains(e, &|n| {
            matches!(n, LoweredExtExpr::RatLit { num: 1, den: 4 })
        }),
        _ => false,
    });
    assert!(
        has_quarter_rat,
        "inline require `abs(measured_temp - temp) <= 1 / 4` must contain RatLit(1, 4)"
    );
    let has_int_div_quarter = handler.stmts.iter().any(|st| match st {
        LoweredExtStmt::Req(e) => expr_contains(e, &|n| {
            matches!(
                n,
                LoweredExtExpr::BinOp {
                    op: LoweredExtBinOp::Div,
                    lhs,
                    rhs
                } if matches!(**lhs, LoweredExtExpr::U64Lit(1))
                    && matches!(**rhs, LoweredExtExpr::U64Lit(4))
            )
        }),
        _ => false,
    });
    assert!(
        !has_int_div_quarter,
        "inline `1 / 4` must NOT lower to integer floor division BinOp(Div, 1, 4)"
    );

    // `def heater_input` Ite branches: `1 / 1` and `0 / 1` -> RatLit!
    let heater_def = tm
        .defs
        .iter()
        .find(|d| d.name == "heater_input")
        .expect("heater_input def");
    assert!(expr_contains(&heater_def.body, &|n| {
        matches!(n, LoweredExtExpr::RatLit { num: 1, den: 1 })
    }));
    assert!(expr_contains(&heater_def.body, &|n| {
        matches!(n, LoweredExtExpr::RatLit { num: 0, den: 1 })
    }));

    // 2. `fixed_sqrt.wrela`: `require eps >= 1 / 32` -> `RatLit { num: 1, den: 32 }`,
    //    and `ensure ... (1 / 65536)` -> `RatLit { num: 1, den: 65536 }`!
    let fsqrt = check_source(
        include_str!("../../../specs/algorithms/fixed_sqrt.wrela"),
        DEFAULTS,
    )
    .unwrap();
    let LoweredExtendedSpec::Pure(ref fp) = *fsqrt.lowered_spec.as_ref().unwrap() else {
        panic!("expected Pure");
    };
    assert!(fp.requires.iter().any(|r| {
        expr_contains(r, &|n| {
            matches!(n, LoweredExtExpr::RatLit { num: 1, den: 32 })
        })
    }));
    assert!(fp.ensures.iter().any(|e| {
        expr_contains(e, &|n| {
            matches!(n, LoweredExtExpr::RatLit { num: 1, den: 65536 })
        })
    }));

    // 3. `quantum_bell_dj.wrela`: `prob(...) == 1 / 2` -> `RatLit { num: 1, den: 2 }`!
    let qbdj = check_source(
        include_str!("../../../specs/targets/quantum_bell_dj.wrela"),
        DEFAULTS,
    )
    .unwrap();
    let LoweredExtendedSpec::Pure(ref qp) = *qbdj.lowered_spec.as_ref().unwrap() else {
        panic!("expected Pure");
    };
    assert!(qp.ensures.iter().any(|e| {
        expr_contains(e, &|n| {
            matches!(n, LoweredExtExpr::RatLit { num: 1, den: 2 })
        })
    }));

    // 4. Non-rational integer division MUST remain `BinOp::Div` (zero false positives)!
    let cheri = check_source(
        include_str!("../../../specs/targets/cheri_compartment.wrela"),
        DEFAULTS,
    )
    .unwrap();
    let cheri_lean = cheri.emit_ext_spec_lean().unwrap();
    assert!(cheri_lean.contains("ExtBinOp.div"));
}

#[test]
fn audit_j1_m2_constant_time_hyper_desugars_to_explicit_two_run_formula() {
    let ct_src = r#"
        spec ct_mask {
          input secret_key : U64 secret
          input a : U64
          output out : U64 secret
          hyper constant_time
          ensure out == (a ^ secret_key)
        }
    "#;
    let checked = check_source(ct_src, DEFAULTS).unwrap();
    let LoweredExtendedSpec::Pure(ref p) = *checked.lowered_spec.as_ref().unwrap() else {
        panic!("expected Pure");
    };
    assert_eq!(p.hypers.len(), 1);
    let body = &p.hypers[0].body;
    assert!(
        !expr_contains(body, &|e| matches!(
            e,
            LoweredExtExpr::Call { fn_name, .. } if fn_name == "constant_time"
        )),
        "HyperBody::ConstantTime must desugar into explicit 2-run V3Expr formula"
    );
    for field in [
        "public_inputs",
        "declassified",
        "public_outputs",
        "branch_trace",
        "mem_trace",
        "cost",
    ] {
        assert!(
            expr_contains(body, &|e| matches!(
                e,
                LoweredExtExpr::HyperField { field_name, .. } if field_name == field
            )),
            "desugared constant_time formula must constrain hyperField '{field}'"
        );
    }
    assert!(matches!(
        body,
        LoweredExtExpr::BinOp {
            op: LoweredExtBinOp::Implies,
            ..
        }
    ));
}

#[test]
fn audit_j1_m3_balanced_inductive_lowering_and_depth_caps() {
    // 1. 16-rule inductive predicate lowers to a balanced binary Or tree of depth 4 (NOT 15!).
    let mut rules_src = String::new();
    for i in 0..16 {
        rules_src.push_str(&format!("  case r{i}: x == {i}\n"));
    }
    let ind_src = format!(
        "inductive small_set(x : U64) {{\n{rules_src}}}\n\
         spec check_set {{\n\
           input x : U64\n\
           output ok : Bool\n\
           ensure ok == small_set(x)\n\
         }}\n"
    );
    let checked = check_source(&ind_src, DEFAULTS).unwrap();
    let LoweredExtendedSpec::Pure(ref p) = *checked.lowered_spec.as_ref().unwrap() else {
        panic!("expected Pure");
    };
    assert_eq!(p.defs.len(), 1);
    assert_eq!(
        expr_or_depth(&p.defs[0].body),
        4,
        "16-rule inductive predicate must fold into balanced Or tree of depth 4"
    );

    // 2. Over-cap inductive rule count (> 128) rejected cleanly (no stack overflow / DoS!).
    let mut huge_rules = String::new();
    for i in 0..130 {
        huge_rules.push_str(&format!("  case r{i}: x == {i}\n"));
    }
    let huge_ind = format!(
        "inductive huge_set(x : U64) {{\n{huge_rules}}}\n\
         spec check_huge {{\n\
           input x : U64\n\
           output ok : Bool\n\
           ensure ok == huge_set(x)\n\
         }}\n"
    );
    assert!(
        matches!(
            check_source(&huge_ind, DEFAULTS),
            Err(SpecError::Parse { .. })
        ),
        "inductive predicate exceeding MAX_EXT_LOWER_DEPTH rules must fail closed"
    );

    // 3. Type nesting depth cap at 32 (matching EXT_TYPE_FUEL = 32): depth 33 rejected!
    let mut deep_ty = "U64".to_string();
    for _ in 0..33 {
        deep_ty = format!("Option<{deep_ty}>");
    }
    let deep_ty_src = format!(
        "spec deep_type_test {{\n\
           input x : {deep_ty}\n\
           output y : {deep_ty}\n\
           ensure y == x\n\
         }}\n"
    );
    assert!(
        matches!(
            check_source(&deep_ty_src, DEFAULTS),
            Err(SpecError::Parse { .. })
        ),
        "type nesting depth > 32 must be rejected cleanly"
    );

    // 4. ForallTyped binder count exceeding MAX_EXT_LOWER_DEPTH (128) rejected cleanly!
    let binders = (0..130)
        .map(|i| format!("b{i} : U64"))
        .collect::<Vec<_>>()
        .join(", ");
    let deep_quant = format!(
        "spec deep_q {{\n\
           input x : U64\n\
           output y : U64\n\
           ensure y == x && (forall {binders}: b0 == b0)\n\
         }}\n"
    );
    assert!(
        matches!(
            check_source(&deep_quant, DEFAULTS),
            Err(SpecError::Parse { .. })
        ),
        "ForallTyped with > 128 binders must be rejected cleanly"
    );
}

#[test]
fn audit_j1_m5_h4_expected_step_budget_crn_species_and_state_word_parity() {
    // 1. `randomized_select.wrela` populates parametric `expected_step_budget` and emits it!
    let rsel = check_source(
        include_str!("../../../specs/algorithms/randomized_select.wrela"),
        DEFAULTS,
    )
    .unwrap();
    let rsel_dep = rsel.deploy_budget.unwrap();
    assert_eq!(
        rsel_dep.expected_step_budget,
        Some(BudgetExpr {
            lin_num: 12,
            lin_den: 1,
            log_mul: 0,
            quad_mul: 0,
            const_val: 32,
        })
    );
    let rsel_dep_lean = rsel.emit_ext_deploy_budget_lean().unwrap();
    assert!(rsel_dep_lean.contains(
        "expectedStepBudget := (some { linNum := 12, linDen := 1, logMul := 0, quadMul := 0, constVal := 32 })"
    ));

    // 2. `crn_majority.wrela`: `expected_step_budget` populated AND `state_word_count == 6`
    //    (4 population words for 4-variant `AgentState` + 2 state words, matching `v3CrnStateSize`).
    let crn = check_source(
        include_str!("../../../specs/targets/crn_majority.wrela"),
        DEFAULTS,
    )
    .unwrap();
    assert_eq!(crn.lowered.state_word_count(), 6);
    assert_eq!(
        crn.deploy_budget.unwrap().expected_step_budget,
        Some(BudgetExpr::constant(4 * 64 * 6))
    );

    // 3. H4 #1: CRN with an unrelated enum declared BEFORE the population species enum MUST place
    //    the declared `pop.species` enum at `enums[0]` so `V3Semantics.d.enums.head?` picks it!
    let multi_enum_crn = r#"
        enum UnrelatedMode { Idle, Busy }
        enum Particle { Alpha, Beta, Gamma }
        crn reaction {
          population vessel : Bag<Particle>[8]
          state durable step_count : U64 = 0
          rule convert: Alpha + Beta -> Gamma + Gamma rate 1
          invariant bag_size(vessel) == 8
          on step(rng : Entropy) -> Result<U64, Reject> {
            next vessel = crn_step(vessel, rng)
            next step_count = step_count + 1
            reply ok(step_count)
          }
        }
    "#;
    let me = check_source(multi_enum_crn, DEFAULTS).unwrap();
    let LoweredExtendedSpec::Crn(ref me_crn) = *me.lowered_spec.as_ref().unwrap() else {
        panic!("expected Crn");
    };
    assert_eq!(
        me_crn.enums[0].name, "Particle",
        "CRN population species enum must be placed first for V3Semantics d.enums.head?"
    );
    // 3 words for `Bag<Particle>` + 1 word for `step_count` = 4 words!
    assert_eq!(me.lowered.state_word_count(), 4);
}
