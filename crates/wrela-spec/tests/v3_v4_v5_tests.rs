use std::fs;
use std::path::{Path, PathBuf};

use wrela_spec::*;

const DEFAULTS: &[u8] = include_bytes!("../../../wrela/defaults.wrela");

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

    assert_eq!(
        files.len(),
        58,
        "expected exactly 58 .wrela files across specs/ and cas_seed/, found {}",
        files.len()
    );

    for path in &files {
        let src = fs::read_to_string(path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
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
// 2. ALL 11 v1/v2 specs + ALL 30 v3/v4/v5 specs (41/41) pass check_source
// ---------------------------------------------------------------------------

#[test]
fn all_41_valid_v1_v2_v3_v4_v5_specs_check_cleanly() {
    let root = repo_root();
    let mut valid_files = Vec::new();
    collect_wrela_files(&root.join("specs"), &mut valid_files);

    assert_eq!(
        valid_files.len(),
        41,
        "expected 11 v1/v2 + 30 v3/v4/v5 = 41 valid specs under specs/, found {}",
        valid_files.len()
    );

    let mut v2_count = 0usize;
    let mut v3_plus_count = 0usize;

    for path in &valid_files {
        let rel = path.strip_prefix(&root).unwrap_or(path);
        let src = fs::read_to_string(path).unwrap();
        let checked = check_source(&src, DEFAULTS)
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

        let rel_str = rel.to_string_lossy();
        if rel_str.starts_with("specs/v3/")
            || rel_str.starts_with("specs/v4/")
            || rel_str.starts_with("specs/v5/")
        {
            v3_plus_count += 1;
            assert!(
                checked.v3_meta.is_v3_plus,
                "v3/v4/v5 spec {} must set v3_meta.is_v3_plus",
                rel.display()
            );
        } else {
            v2_count += 1;
            assert!(
                !checked.v3_meta.is_v3_plus,
                "v1/v2 spec {} must preserve pure v2 mode",
                rel.display()
            );
        }
    }

    assert_eq!(v2_count, 11, "expected 11 v1/v2 specs");
    assert_eq!(v3_plus_count, 30, "expected 30 v3/v4/v5 specs");
}

// ---------------------------------------------------------------------------
// 3. Adversarial static rejections (linearity, productivity, secrecy, floats, vacuity, budget)
// ---------------------------------------------------------------------------

#[test]
fn adversarial_static_rejections_linearity_productivity_secrecy_vacuity_budget_floats() {
    // Core #3 linear double-use (machine handler)
    let lin_double = include_str!("../../../cas_seed/cheats/v4/linear_double_use.wrela");
    assert!(
        matches!(
            check_source(lin_double, DEFAULTS),
            Err(SpecError::LinearDoubleUse { ref name, .. }) if name == "buf"
        ),
        "linear_double_use.wrela must be rejected with LinearDoubleUse"
    );

    // Core #3 linear leak (machine handler drops unused linear handle)
    let lin_leak = include_str!("../../../cas_seed/cheats/v4/linear_leak.wrela");
    assert!(
        matches!(
            check_source(lin_leak, DEFAULTS),
            Err(SpecError::LinearLeak { ref name, .. }) if name == "buf"
        ),
        "linear_leak.wrela must be rejected with LinearLeak"
    );

    // Core #3 quantum no-cloning linear double-use (pure spec duplicates linear Qubit)
    let q_clone = include_str!("../../../cas_seed/cheats/v5/quantum_cloning_cheat.wrela");
    assert!(
        matches!(
            check_source(q_clone, DEFAULTS),
            Err(SpecError::LinearDoubleUse { ref name, .. }) if name == "q"
        ),
        "quantum_cloning_cheat.wrela must be rejected with LinearDoubleUse"
    );

    // Core #1 non-productive stream (`within unbounded steps` / `budget steps <= 0`)
    let non_prod = include_str!("../../../cas_seed/cheats/v3/non_productive_stream.wrela");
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
    let sec_branch = include_str!("../../../cas_seed/cheats/v3/secret_branch_leak.wrela");
    assert!(
        matches!(
            check_source(sec_branch, DEFAULTS),
            Err(SpecError::SecretLeakViolation { .. })
        ),
        "secret_branch_leak.wrela must be rejected with SecretLeakViolation"
    );

    let spectre = include_str!("../../../cas_seed/cheats/v4/spectre_leak.wrela");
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
fn behavior_id_invariance_across_deploy_mutations_on_v3_v4_v5_specs() {
    // 4a. SealedAuction: mutate telemetry, target, budget, and strip deploy entirely
    let auction_base = include_str!("../../../specs/v3/sealed_auction.wrela");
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
    assert_eq!(c_base.encode_behavior_wire(), c_nodep.encode_behavior_wire());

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
    let bft_base = include_str!("../../../specs/v4/bft_payment_cluster.wrela");
    let bft_topo = bft_base
        .replace("nodes           = 4", "nodes           = 7")
        .replace("replicas        = { seats: 4, ledger: 4 }", "replicas        = { seats: 7, ledger: 7 }")
        .replace("max_rtt = 40 ms", "max_rtt = 15 ms");
    let bft_opt = bft_base
        .replace("require p99_latency <= 80 ms", "require p99_latency <= 40 ms")
        .replace("minimize total_cost", "minimize power_watts");
    let cb_base = check_source(bft_base, DEFAULTS).unwrap();
    let cb_topo = check_source(&bft_topo, DEFAULTS).unwrap();
    let cb_opt = check_source(&bft_opt, DEFAULTS).unwrap();

    assert_eq!(cb_base.behavior_id, cb_topo.behavior_id);
    assert_eq!(cb_base.behavior_id, cb_opt.behavior_id);
    assert_eq!(cb_base.encode_behavior_wire(), cb_topo.encode_behavior_wire());
    assert_ne!(cb_base.deploy_id, cb_topo.deploy_id);
    assert_ne!(cb_base.deploy_id, cb_opt.deploy_id);

    // 4c. optics_pbr_cel.wrela: mutate stream numeric `within 65536 steps` ALONE, plus deadline, jitter, critic, optimize
    let opt_base = include_str!("../../../specs/v4/optics_pbr_cel.wrela");
    let opt_within_only = opt_base.replace("within 65536 steps", "within 32768 steps");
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
    assert_eq!(co_base.encode_behavior_wire(), co_within_only.encode_behavior_wire());
    assert_ne!(co_base.deploy_id, co_within_only.deploy_id);
    assert_ne!(co_base.encode_deploy_wire(), co_within_only.encode_deploy_wire());

    assert_eq!(co_base.behavior_id, co_within.behavior_id);
    assert_eq!(co_base.behavior_id, co_critic.behavior_id);
    assert_eq!(co_base.encode_behavior_wire(), co_within.encode_behavior_wire());
    assert_ne!(co_base.deploy_id, co_within.deploy_id);
    assert_ne!(co_base.deploy_id, co_critic.deploy_id);

    // 4d. ml_scorer.wrela: mutate budget, target, critic dataset, optimize goal
    let ml_base = include_str!("../../../specs/v3/ml_scorer.wrela");
    let ml_mut = ml_base
        .replace("budget steps <= 32 * len(features) + 128", "budget steps <= 64 * len(features) + 256")
        .replace("target(rv64imv)", "target(simt)")
        .replace("min_samples = 10000", "min_samples = 50000")
        .replace("confidence >= 99 / 100", "confidence >= 999 / 1000");
    let cm_base = check_source(ml_base, DEFAULTS).unwrap();
    let cm_mut = check_source(&ml_mut, DEFAULTS).unwrap();

    assert_eq!(cm_base.behavior_id, cm_mut.behavior_id);
    assert_eq!(cm_base.encode_behavior_wire(), cm_mut.encode_behavior_wire());
    assert_ne!(cm_base.deploy_id, cm_mut.deploy_id);

    // 4e. Adding v3 deploy clauses onto a pure v2 spec (`specs/seats.wrela`) MUST leave its
    // v2 BehaviorId 100% bit-for-bit identical while changing DeployId!
    let seats_v2 = include_str!("../../../specs/seats.wrela");
    let seats_with_tel = seats_v2.replace(
        "budget steps <= 128\n}",
        "budget steps <= 128\n  target(rv64im_zbb)\n  telemetry {\n    retention = 3 days\n    max_size = 512 MiB\n    replays = on_reject\n    sink = local_ring\n  }\n}",
    );
    let cs_v2 = check_source(seats_v2, DEFAULTS).unwrap();
    let cs_tel = check_source(&seats_with_tel, DEFAULTS).unwrap();
    assert_eq!(cs_v2.behavior_id, cs_tel.behavior_id);
    assert_ne!(cs_v2.deploy_id, cs_tel.deploy_id);
    let tel = cs_tel
        .deploy_telemetry()
        .expect("telemetry config must be extracted on v2+deploy");
    assert_eq!(tel.retention_secs, 3 * 86_400);
    assert_eq!(tel.max_size_bytes, 512 * 1024 * 1024);
    assert_eq!(tel.replays, "on_reject");
    assert_eq!(tel.sink, "local_ring");
}

// ---------------------------------------------------------------------------
// 5. Typed SpecV3Metadata, Secret Scrubbing Indices, and Deploy Configs
// ---------------------------------------------------------------------------

#[test]
fn secret_field_tracking_and_deploy_telemetry_topology_extraction() {
    // SealedAuction: secret field `bids` + 7d / 2GiB telemetry + 1-step recovery
    let auction = check_source(
        include_str!("../../../specs/v3/sealed_auction.wrela"),
        DEFAULTS,
    )
    .unwrap();
    assert_eq!(auction.secret_fields(), &["bids"]);
    assert_eq!(auction.secret_word_indices(), &[0]);
    assert_eq!(auction.v3_meta.recover_steps, Some(1));
    assert_eq!(auction.v3_meta.target_isa.as_deref(), Some("rv64im_zbb"));
    assert!(auction.v3_meta.has_hyperproperty);
    let a_tel = auction.deploy_telemetry().expect("SealedAuction telemetry");
    assert_eq!(a_tel.retention_secs, 7 * 86_400);
    assert_eq!(a_tel.max_size_bytes, 2 * 1024 * 1024 * 1024);
    assert_eq!(a_tel.replays, "on_divergence_or_reject");
    assert_eq!(a_tel.sink, "local_ring");

    // sec_hw_enclave: secret `sealed_key : Array<U64>[4] secret` -> word indices 0..4 + persist_barrier
    let enclave = check_source(
        include_str!("../../../specs/v4/sec_hw_enclave.wrela"),
        DEFAULTS,
    )
    .unwrap();
    assert_eq!(enclave.secret_fields(), &["sealed_key"]);
    assert_eq!(enclave.secret_word_indices(), &[0, 1, 2, 3]);
    assert!(enclave.v3_meta.has_persist_barrier);
    assert!(enclave.v3_meta.has_hyperproperty);

    // cheri_compartment: `comp_a_mem` (64 words) followed by `comp_b_vault` secret (64 words) -> indices 64..128
    let cheri = check_source(
        include_str!("../../../specs/v5/cheri_compartment.wrela"),
        DEFAULTS,
    )
    .unwrap();
    assert_eq!(cheri.secret_fields(), &["comp_b_vault"]);
    assert_eq!(
        cheri.secret_word_indices(),
        &(64..128).collect::<Vec<usize>>()[..]
    );
    assert_eq!(cheri.v3_meta.target_isa.as_deref(), Some("cheri_rv64"));

    // rmq_pg_worker: vocab imports + telemetry
    let worker = check_source(
        include_str!("../../../specs/v3/rmq_pg_worker.wrela"),
        DEFAULTS,
    )
    .unwrap();
    assert_eq!(worker.v3_meta.vocab_imports, vec!["Postgres", "RabbitMQ"]);
    let w_tel = worker.deploy_telemetry().expect("rmq_pg_worker telemetry");
    assert_eq!(w_tel.retention_secs, 7 * 86_400);
    assert_eq!(w_tel.max_size_bytes, 1024 * 1024 * 1024);
    assert_eq!(w_tel.replays, "on_divergence_or_reject");
    assert_eq!(w_tel.sink, "local_ring");

    // bft_payment_cluster: full topology + Pareto optimize + telemetry
    let bft = check_source(
        include_str!("../../../specs/v4/bft_payment_cluster.wrela"),
        DEFAULTS,
    )
    .unwrap();
    let topo = bft
        .v3_meta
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
        .v3_meta
        .deploy_optimize
        .as_ref()
        .expect("PaymentCluster optimize");
    assert!(opt.is_pareto);
    assert_eq!(opt.goals.len(), 3);
    assert!(bft.v3_meta.has_critic);

    // baremetal_virtio_os: extern port metadata + linear type + target
    let os = check_source(
        include_str!("../../../specs/v5/baremetal_virtio_os.wrela"),
        DEFAULTS,
    )
    .unwrap();
    assert!(os.v3_meta.linear_types.contains(&"VirtioDmaDesc".to_string()));
    assert_eq!(os.v3_meta.extern_ports.len(), 1);
    assert_eq!(os.v3_meta.extern_ports[0].name, "rv64_virt_mmio");
    assert_eq!(os.v3_meta.extern_ports[0].assumptions.len(), 3);
    assert_eq!(os.v3_meta.target_isa.as_deref(), Some("rv64_priv"));

    // Additional v3/v4/v5 metadata spot checks
    let dbsp = check_source(
        include_str!("../../../specs/v3/dbsp_running_sum.wrela"),
        DEFAULTS,
    )
    .unwrap();
    assert!(dbsp.v3_meta.productive_stream);
    assert_eq!(dbsp.v3_meta.delta_len_budget, Some(256));

    let ode = check_source(
        include_str!("../../../specs/v5/thermostat_ode.wrela"),
        DEFAULTS,
    )
    .unwrap();
    assert!(ode.v3_meta.has_ode);
    assert_eq!(ode.v3_meta.target_isa.as_deref(), Some("hybrid_ode"));

    let rev = check_source(
        include_str!("../../../specs/v5/reversible_swap.wrela"),
        DEFAULTS,
    )
    .unwrap();
    assert_eq!(rev.v3_meta.erased_bits_budget, Some(0));

    let qbdj = check_source(
        include_str!("../../../specs/v5/quantum_bell_dj.wrela"),
        DEFAULTS,
    )
    .unwrap();
    assert_eq!(qbdj.v3_meta.queries_budget, Some(1));
    assert_eq!(qbdj.v3_meta.target_isa.as_deref(), Some("quantum"));
}

// ---------------------------------------------------------------------------
// 6. Zoomable Controlled-English Audit (`[PROVED]`, `[ASSUMED]`, `[CRITIC]`)
// ---------------------------------------------------------------------------

#[test]
fn zoomable_controlled_english_audit_badges() {
    // 6a. rmq_pg_worker: [PROVED] invariants + [ASSUMED] Postgres/RabbitMQ trust boundaries
    let worker = check_source(
        include_str!("../../../specs/v3/rmq_pg_worker.wrela"),
        DEFAULTS,
    )
    .unwrap();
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
        include_str!("../../../specs/v3/vocab_postgres.wrela"),
        DEFAULTS,
    )
    .unwrap();
    assert!(pg.english_audit.contains("[ASSUMED]"));
    assert!(pg.english_audit.contains("pg_db"));

    // 6c. SealedAuction: [PROVED] recovery, invariant, hyperproperty, declassify, [SECRET] state
    let auction = check_source(
        include_str!("../../../specs/v3/sealed_auction.wrela"),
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
        include_str!("../../../specs/v4/optics_pbr_cel.wrela"),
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
    let optics_relabeled = include_str!("../../../specs/v4/optics_pbr_cel.wrela").replace(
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
    let cert_base = include_str!("../../../specs/v4/delegated_cert.wrela");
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
