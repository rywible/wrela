use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use wrela_admit::canon_v4_roundtrip::*;
use wrela_admit::json::parse_json;
use wrela_admit::sha256::sha256;

const DEFAULTS: &[u8] = include_bytes!("../../../wrela/defaults.wrela");
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("wrela_v4_rt_{tag}_{}_{}", std::process::id(), seq));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

struct V4Fixture {
    name: &'static str,
    src: String,
    beh: CanonV4Behavior,
    dep: Option<CanonV4Deploy>,
}

fn std_deploy(
    target: &str,
    max_effects: u64,
    max_mem_bytes: u64,
    mode: CanonV4MemoryMode,
) -> CanonV4Deploy {
    CanonV4Deploy {
        checker_version: CANON_V4_CHECKER_VERSION,
        target: target.into(),
        step_budget: CanonV4StepBudget {
            lin_num: 4,
            lin_den: 1,
            log_mul: 0,
            quad_mul: 0,
            const_val: 64,
        },
        max_effects,
        max_mem_bytes,
        memory_mode: mode,
        extra_constraints: vec![],
    }
}

fn fixture_v4_min_u64() -> V4Fixture {
    let a = || Box::new(CanonV4Expr::Var("a".into()));
    let b = || Box::new(CanonV4Expr::Var("b".into()));
    let res = || Box::new(CanonV4Expr::Var("result".into()));
    let ensure = CanonV4Expr::BinOp {
        op: CanonV4BinOp::And,
        lhs: Box::new(CanonV4Expr::BinOp {
            op: CanonV4BinOp::Le,
            lhs: res(),
            rhs: a(),
        }),
        rhs: Box::new(CanonV4Expr::BinOp {
            op: CanonV4BinOp::And,
            lhs: Box::new(CanonV4Expr::BinOp {
                op: CanonV4BinOp::Le,
                lhs: res(),
                rhs: b(),
            }),
            rhs: Box::new(CanonV4Expr::BinOp {
                op: CanonV4BinOp::Or,
                lhs: Box::new(CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Eq,
                    lhs: res(),
                    rhs: a(),
                }),
                rhs: Box::new(CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Eq,
                    lhs: res(),
                    rhs: b(),
                }),
            }),
        }),
    };
    let beh = CanonV4Behavior::Pure(CanonV4Pure {
        name: "v4_min_u64".into(),
        params: vec![
            CanonV4Param {
                name: "a".into(),
                ty: CanonV4Type::U64,
            },
            CanonV4Param {
                name: "b".into(),
                ty: CanonV4Type::U64,
            },
        ],
        ret_ty: CanonV4Type::U64,
        dom: CanonV4Expr::BoolLit(true),
        accept: CanonV4Expr::BoolLit(true),
        ensure,
        tie: CanonV4TiePolicy::Smallest,
    });
    let dep = std_deploy("rv64im", 0, 4096, CanonV4MemoryMode::PrivateV1);
    let src = concat!(
        "canonical_v4\n",
        "pure v4_min_u64(a : U64, b : U64) -> U64 {\n",
        "  dom true;\n",
        "  accept iff true;\n",
        "  ensure ((result <= a) && ((result <= b) && ((result == a) || (result == b))));\n",
        "  tie smallest;\n",
        "}\n",
        "deploy {\n",
        "  checker_version 1;\n",
        "  target rv64im;\n",
        "  budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64;\n",
        "  max_effects <= 0;\n",
        "  max_mem_bytes <= 4096;\n",
        "  memory_mode private_v1;\n",
        "}\n",
    )
    .to_string();
    V4Fixture {
        name: "v4_min_u64",
        src,
        beh,
        dep: Some(dep),
    }
}

fn fixture_v4_seats() -> V4Fixture {
    let beh = CanonV4Behavior::Transition(CanonV4Transition {
        name: "v4_seats".into(),
        states: vec![
            CanonV4StateField {
                durability: CanonV4Durability::Durable,
                name: "taken".into(),
                ty: CanonV4Type::U64,
                init: CanonV4Expr::U64Lit(0),
            },
            CanonV4StateField {
                durability: CanonV4Durability::Durable,
                name: "capacity".into(),
                ty: CanonV4Type::U64,
                init: CanonV4Expr::U64Lit(64),
            },
        ],
        handlers: vec![CanonV4Handler {
            name: "reserve".into(),
            params: vec![CanonV4Param {
                name: "seat".into(),
                ty: CanonV4Type::U64,
            }],
            ok_ty: CanonV4Type::U64,
            err_ty: CanonV4Type::U64,
            dom: CanonV4Expr::BinOp {
                op: CanonV4BinOp::Lt,
                lhs: Box::new(CanonV4Expr::Var("seat".into())),
                rhs: Box::new(CanonV4Expr::Var("capacity".into())),
            },
            accept: CanonV4Expr::BinOp {
                op: CanonV4BinOp::Lt,
                lhs: Box::new(CanonV4Expr::Var("taken".into())),
                rhs: Box::new(CanonV4Expr::Var("capacity".into())),
            },
            changes: vec!["taken".into()],
            emits: vec![CanonV4EffectCall {
                name: "seat_reserved".into(),
                args: vec![CanonV4Expr::Var("seat".into())],
            }],
            ensure: CanonV4Expr::BinOp {
                op: CanonV4BinOp::And,
                lhs: Box::new(CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Eq,
                    lhs: Box::new(CanonV4Expr::Var("result".into())),
                    rhs: Box::new(CanonV4Expr::Var("seat".into())),
                }),
                rhs: Box::new(CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Eq,
                    lhs: Box::new(CanonV4Expr::Next("taken".into())),
                    rhs: Box::new(CanonV4Expr::BinOp {
                        op: CanonV4BinOp::Add,
                        lhs: Box::new(CanonV4Expr::Old("taken".into())),
                        rhs: Box::new(CanonV4Expr::U64Lit(1)),
                    }),
                }),
            },
        }],
        invariants: vec![CanonV4Expr::BinOp {
            op: CanonV4BinOp::Le,
            lhs: Box::new(CanonV4Expr::Var("taken".into())),
            rhs: Box::new(CanonV4Expr::Var("capacity".into())),
        }],
        conserves: vec![CanonV4Expr::Var("capacity".into())],
        releases: vec![CanonV4Release {
            name: "audit_count".into(),
            handler: "reserve".into(),
            when_e: CanonV4Expr::BinOp {
                op: CanonV4BinOp::Eq,
                lhs: Box::new(CanonV4Expr::Var("taken".into())),
                rhs: Box::new(CanonV4Expr::Var("capacity".into())),
            },
            reveal_e: CanonV4Expr::Var("taken".into()),
        }],
    });
    let mut dep = std_deploy("rv64im", 1, 8192, CanonV4MemoryMode::PrivateV1);
    dep.extra_constraints
        .push(("audit_tier".into(), "v4".into()));
    let src = concat!(
        "canonical_v4\n",
        "transition v4_seats {\n",
        "  state durable taken : U64 = 0;\n",
        "  state durable capacity : U64 = 64;\n",
        "  on reserve(seat : U64) -> Result<U64, U64> {\n",
        "    dom (seat < capacity);\n",
        "    accept iff (taken < capacity);\n",
        "    changes only taken;\n",
        "    emit seat_reserved(seat);\n",
        "    ensure ((result == seat) && (next(taken) == (old(taken) + 1)));\n",
        "  }\n",
        "  invariant (taken <= capacity);\n",
        "  conserve capacity;\n",
        "  release audit_count on reserve when (taken == capacity) reveal taken;\n",
        "}\n",
        "deploy {\n",
        "  checker_version 1;\n",
        "  target rv64im;\n",
        "  budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64;\n",
        "  max_effects <= 1;\n",
        "  max_mem_bytes <= 8192;\n",
        "  memory_mode private_v1;\n",
        "  constraint audit_tier = \"v4\";\n",
        "}\n",
    )
    .to_string();
    V4Fixture {
        name: "v4_seats",
        src,
        beh,
        dep: Some(dep),
    }
}

fn fixture_v4_pair_codec() -> V4Fixture {
    let plain_ok = || CanonV4Expr::BinOp {
        op: CanonV4BinOp::Lt,
        lhs: Box::new(CanonV4Expr::Var("plain".into())),
        rhs: Box::new(CanonV4Expr::U64Lit(65536)),
    };
    let wire_ok = || CanonV4Expr::BinOp {
        op: CanonV4BinOp::And,
        lhs: Box::new(CanonV4Expr::BinOp {
            op: CanonV4BinOp::Ge,
            lhs: Box::new(CanonV4Expr::Var("wire".into())),
            rhs: Box::new(CanonV4Expr::U64Lit(1)),
        }),
        rhs: Box::new(CanonV4Expr::BinOp {
            op: CanonV4BinOp::Le,
            lhs: Box::new(CanonV4Expr::Var("wire".into())),
            rhs: Box::new(CanonV4Expr::U64Lit(65536)),
        }),
    };
    let beh = CanonV4Behavior::BiRel(CanonV4BiRel {
        name: "v4_pair_codec".into(),
        a_name: "plain".into(),
        a_ty: CanonV4Type::U64,
        b_name: "wire".into(),
        b_ty: CanonV4Type::U64,
        dom_fwd: plain_ok(),
        dom_inv: wire_ok(),
        canon_a: plain_ok(),
        canon_b: wire_ok(),
        rel: CanonV4Expr::BinOp {
            op: CanonV4BinOp::Eq,
            lhs: Box::new(CanonV4Expr::Var("wire".into())),
            rhs: Box::new(CanonV4Expr::BinOp {
                op: CanonV4BinOp::Add,
                lhs: Box::new(CanonV4Expr::Var("plain".into())),
                rhs: Box::new(CanonV4Expr::U64Lit(1)),
            }),
        },
    });
    let dep = std_deploy("wasm_int_v1", 0, 16384, CanonV4MemoryMode::PrivateV1);
    let src = concat!(
        "canonical_v4\n",
        "birel v4_pair_codec(plain : U64 <-> wire : U64) {\n",
        "  dom_fwd (plain < 65536);\n",
        "  dom_inv ((wire >= 1) && (wire <= 65536));\n",
        "  canon_a (plain < 65536);\n",
        "  canon_b ((wire >= 1) && (wire <= 65536));\n",
        "  rel (wire == (plain + 1));\n",
        "}\n",
        "deploy {\n",
        "  checker_version 1;\n",
        "  target wasm_int_v1;\n",
        "  budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64;\n",
        "  max_effects <= 0;\n",
        "  max_mem_bytes <= 16384;\n",
        "  memory_mode private_v1;\n",
        "}\n",
    )
    .to_string();
    V4Fixture {
        name: "v4_pair_codec",
        src,
        beh,
        dep: Some(dep),
    }
}

fn fixture_v4_compose_pair() -> V4Fixture {
    let id_a = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    let id_b = "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210";
    let beh = CanonV4Behavior::Compose(CanonV4Compose {
        name: "v4_compose_pair".into(),
        children: vec![
            CanonV4Child {
                alias: "seats".into(),
                behavior_id_hex: id_a.into(),
            },
            CanonV4Child {
                alias: "ledger".into(),
                behavior_id_hex: id_b.into(),
            },
        ],
        routes: vec![CanonV4Route {
            src_alias: "seats".into(),
            src_eff: "seat_reserved".into(),
            dst_alias: "ledger".into(),
            dst_cmd: "charge".into(),
        }],
        invariants: vec![CanonV4Expr::BoolLit(true)],
    });
    let dep = std_deploy("rv64im_zbb", 4, 32768, CanonV4MemoryMode::SharedRegionsV1);
    let src = format!(
        concat!(
            "canonical_v4\n",
            "compose v4_compose_pair {{\n",
            "  child seats : \"{id_a}\";\n",
            "  child ledger : \"{id_b}\";\n",
            "  route seats.seat_reserved -> ledger.charge;\n",
            "  invariant true;\n",
            "}}\n",
            "deploy {{\n",
            "  checker_version 1;\n",
            "  target rv64im_zbb;\n",
            "  budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64;\n",
            "  max_effects <= 4;\n",
            "  max_mem_bytes <= 32768;\n",
            "  memory_mode shared_regions_v1;\n",
            "}}\n",
        ),
        id_a = id_a,
        id_b = id_b
    );
    V4Fixture {
        name: "v4_compose_pair",
        src,
        beh,
        dep: Some(dep),
    }
}

fn fixture_v4_expr_showcase() -> V4Fixture {
    let beh = CanonV4Behavior::Pure(CanonV4Pure {
        name: "v4_expr_showcase".into(),
        params: vec![
            CanonV4Param {
                name: "xs".into(),
                ty: CanonV4Type::Seq {
                    elem: Box::new(CanonV4Type::U8),
                    min_len: 0,
                    max_len: 64,
                },
            },
            CanonV4Param {
                name: "m".into(),
                ty: CanonV4Type::Map {
                    key: Box::new(CanonV4Type::U64),
                    val: Box::new(CanonV4Type::BitVec(64)),
                    max_cap: 256,
                },
            },
            CanonV4Param {
                name: "k".into(),
                ty: CanonV4Type::Secret(Box::new(CanonV4Type::I64)),
            },
        ],
        ret_ty: CanonV4Type::Option(Box::new(CanonV4Type::Rat)),
        dom: CanonV4Expr::Quant {
            kind: CanonV4QuantKind::Forall,
            var: "i".into(),
            lo: Box::new(CanonV4Expr::U64Lit(0)),
            hi: Box::new(CanonV4Expr::Call {
                func: "len".into(),
                args: vec![CanonV4Expr::Var("xs".into())],
            }),
            body: Box::new(CanonV4Expr::BinOp {
                op: CanonV4BinOp::Ge,
                lhs: Box::new(CanonV4Expr::Index {
                    base: Box::new(CanonV4Expr::Var("xs".into())),
                    idx: Box::new(CanonV4Expr::Var("i".into())),
                }),
                rhs: Box::new(CanonV4Expr::U64Lit(0)),
            }),
        },
        accept: CanonV4Expr::Let {
            name: "neg".into(),
            val: Box::new(CanonV4Expr::I64Lit(-42)),
            body: Box::new(CanonV4Expr::If {
                cond: Box::new(CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Ne,
                    lhs: Box::new(CanonV4Expr::Var("k".into())),
                    rhs: Box::new(CanonV4Expr::Var("neg".into())),
                }),
                then_e: Box::new(CanonV4Expr::BoolLit(true)),
                else_e: Box::new(CanonV4Expr::BoolLit(false)),
            }),
        },
        ensure: CanonV4Expr::Match {
            scrut: Box::new(CanonV4Expr::Var("result".into())),
            arms: vec![
                (
                    "Some".into(),
                    vec!["r".into()],
                    CanonV4Expr::BinOp {
                        op: CanonV4BinOp::Eq,
                        lhs: Box::new(CanonV4Expr::Var("r".into())),
                        rhs: Box::new(CanonV4Expr::RatLit { num: -3, den: 4 }),
                    },
                ),
                ("None".into(), vec![], CanonV4Expr::BoolLit(false)),
            ],
        },
        tie: CanonV4TiePolicy::Unique,
    });
    let src = concat!(
        "canonical_v4\n",
        "pure v4_expr_showcase(xs : Seq<U8>[0..64], m : Map<U64, BitVec<64> >[256], k : secret I64) -> Option<Rat> {\n",
        "  dom forall(i in 0..len(xs) : (xs[i] >= 0));\n",
        "  accept iff let (neg = i64(-42)) in (if ((k != neg)) then (true) else (false));\n",
        "  ensure match (result) { Some(r) -> (r == rat(-3 / 4)); None() -> false; };\n",
        "  tie unique;\n",
        "}\n",
    )
    .to_string();
    V4Fixture {
        name: "v4_expr_showcase",
        src,
        beh,
        dep: None,
    }
}

fn all_fixtures() -> Vec<V4Fixture> {
    vec![
        fixture_v4_min_u64(),
        fixture_v4_seats(),
        fixture_v4_pair_codec(),
        fixture_v4_compose_pair(),
        fixture_v4_expr_showcase(),
    ]
}

#[test]
fn positive_v4_bundles_and_optional_differential_export() {
    let export_dir = std::env::var_os("WRELA_V4_ROUNDTRIP_FIXTURES").map(PathBuf::from);
    if let Some(ref root) = export_dir {
        fs::create_dir_all(root).unwrap();
    }
    for fx in all_fixtures() {
        let beh_tlv = encode_beh_v4_tlv(&fx.beh);
        let dep_tlv = fx.dep.as_ref().map(encode_dep_v4_tlv).unwrap_or_default();
        let verified =
            verify_canonical_v4_bundle(fx.src.as_bytes(), &beh_tlv, &dep_tlv, DEFAULTS, &[])
                .unwrap_or_else(|e| panic!("fixture {} failed: {e}", fx.name));
        assert_eq!(verified.source_authority, CANONICAL_ONLY_AUTHORITY);
        assert_eq!(verified.behavior, fx.beh);
        assert_eq!(verified.deploy, fx.dep);
        assert_eq!(
            verified.behavior_id,
            compute_behavior_id_v4(DEFAULTS, &beh_tlv, &[])
        );
        assert_eq!(
            verified.deploy_id,
            compute_deploy_id_v4(verified.behavior_id, &dep_tlv)
        );

        if let Some(ref root) = export_dir {
            let sub = root.join(fx.name);
            fs::create_dir_all(&sub).unwrap();
            fs::write(sub.join("spec.wrela"), fx.src.as_bytes()).unwrap();
            fs::write(sub.join("behavior.tlv"), &beh_tlv).unwrap();
            fs::write(sub.join("deploy.tlv"), &dep_tlv).unwrap();
        }
    }
}

#[test]
fn formatting_and_comment_invariance_and_behavior_vs_deploy_sensitivity() {
    let fx = fixture_v4_seats();
    let beh_tlv = encode_beh_v4_tlv(&fx.beh);
    let dep_tlv = encode_dep_v4_tlv(fx.dep.as_ref().unwrap());
    let base =
        verify_canonical_v4_bundle(fx.src.as_bytes(), &beh_tlv, &dep_tlv, DEFAULTS, &[]).unwrap();

    // 1. # and // comments + whitespace reformats leave BehaviorId AND DeployId IDENTICAL.
    let commented = format!(
        "# Leading hash comment with symbols !@$% 3.14\n// Second slash comment\n\t\n{}  # trailing comment\n// eof",
        fx.src
            .replace("  ", "\t   ")
            .replace('\n', "\r\n  # mid-line comment\n")
    );
    let v_comm =
        verify_canonical_v4_bundle(commented.as_bytes(), &beh_tlv, &dep_tlv, DEFAULTS, &[])
            .unwrap();
    assert_eq!(base.behavior_id, v_comm.behavior_id);
    assert_eq!(base.deploy_id, v_comm.deploy_id);
    assert_ne!(base.spec_sha256, v_comm.spec_sha256);

    // 2. Deployment-only change -> BehaviorId UNCHANGED, DeployId CHANGED.
    let mut dep2 = fx.dep.clone().unwrap();
    dep2.max_mem_bytes = 16384;
    let dep2_tlv = encode_dep_v4_tlv(&dep2);
    let src_dep2 = fx
        .src
        .replace("max_mem_bytes <= 8192;", "max_mem_bytes <= 16384;");
    let v_dep2 =
        verify_canonical_v4_bundle(src_dep2.as_bytes(), &beh_tlv, &dep2_tlv, DEFAULTS, &[])
            .unwrap();
    assert_eq!(
        base.behavior_id, v_dep2.behavior_id,
        "deploy edit must NOT change BehaviorId"
    );
    assert_ne!(
        base.deploy_id, v_dep2.deploy_id,
        "deploy edit MUST change DeployId"
    );

    // 3. Logical behavior change (`taken < capacity` -> `taken <= capacity`) -> BOTH change.
    let mut beh2 = fx.beh.clone();
    if let CanonV4Behavior::Transition(ref mut t) = beh2
        && let CanonV4Expr::BinOp { ref mut op, .. } = t.handlers[0].accept
    {
        *op = CanonV4BinOp::Le;
    }
    let beh2_tlv = encode_beh_v4_tlv(&beh2);
    let src_beh2 = fx.src.replace(
        "accept iff (taken < capacity);",
        "accept iff (taken <= capacity);",
    );
    let v_beh2 =
        verify_canonical_v4_bundle(src_beh2.as_bytes(), &beh2_tlv, &dep_tlv, DEFAULTS, &[])
            .unwrap();
    assert_ne!(
        base.behavior_id, v_beh2.behavior_id,
        "logical edit MUST change BehaviorId"
    );
    assert_ne!(
        base.deploy_id, v_beh2.deploy_id,
        "logical edit MUST change DeployId"
    );

    // 4. Imported semantic digests are order-independent, deduplicated, and pin BehaviorId.
    let d1 = sha256(b"stdlib.std.v1");
    let d2 = sha256(b"stdlib.time.v1");
    let b_12 = compute_behavior_id_v4(DEFAULTS, &beh_tlv, &[d1, d2]);
    let b_21 = compute_behavior_id_v4(DEFAULTS, &beh_tlv, &[d2, d1]);
    assert_eq!(b_12, b_21);
    assert_ne!(b_12, base.behavior_id);
    assert_eq!(
        compute_behavior_id_v4(DEFAULTS, &beh_tlv, &[d1, d1]),
        compute_behavior_id_v4(DEFAULTS, &beh_tlv, &[d1]),
        "duplicate imported_semantic_digests must deduplicate to identical BehaviorId"
    );
    assert_eq!(
        compute_behavior_id_v4(DEFAULTS, &beh_tlv, &[d1, d2, d1, d2]),
        b_12,
        "repeated imported_semantic_digests must deduplicate deterministically"
    );
}

#[test]
fn negative_rejections_tamper_versions_trailing_depth_and_lex() {
    let fx = fixture_v4_seats();
    let beh_tlv = encode_beh_v4_tlv(&fx.beh);
    let dep_tlv = encode_dep_v4_tlv(fx.dep.as_ref().unwrap());

    // 1. Mismatched source
    let bad_src = fx.src.replace("taken < capacity", "taken <= capacity");
    assert!(matches!(
        verify_canonical_v4_bundle(bad_src.as_bytes(), &beh_tlv, &dep_tlv, DEFAULTS, &[]),
        Err(CanonV4Error::Mismatch { .. })
    ));

    // 2. Single-bit flipped behavior TLV (header + payload)
    for byte_idx in [0, 7, 8, 16, 24, beh_tlv.len() - 1] {
        let mut flipped = beh_tlv.clone();
        flipped[byte_idx] ^= 0x01;
        assert!(
            verify_canonical_v4_bundle(fx.src.as_bytes(), &flipped, &dep_tlv, DEFAULTS, &[])
                .is_err(),
            "single-bit flip at behavior TLV offset {byte_idx} MUST be rejected"
        );
    }

    // 3. Dropped deploy constraint (removing `audit_tier` while keeping source)
    let mut dep_dropped = fx.dep.clone().unwrap();
    dep_dropped.extra_constraints.clear();
    let dep_dropped_tlv = encode_dep_v4_tlv(&dep_dropped);
    assert!(matches!(
        verify_canonical_v4_bundle(fx.src.as_bytes(), &beh_tlv, &dep_dropped_tlv, DEFAULTS, &[]),
        Err(CanonV4Error::Mismatch { .. })
    ));

    // 4. Wrong checker_version (0 and 2) on behavior and deploy TLVs
    for bad_chk in [0u64, 2u64] {
        let mut b = beh_tlv.clone();
        b[16..24].copy_from_slice(&bad_chk.to_le_bytes());
        assert!(
            verify_canonical_v4_bundle(fx.src.as_bytes(), &b, &dep_tlv, DEFAULTS, &[]).is_err()
        );

        let mut d = dep_tlv.clone();
        d[16..24].copy_from_slice(&bad_chk.to_le_bytes());
        assert!(
            verify_canonical_v4_bundle(fx.src.as_bytes(), &beh_tlv, &d, DEFAULTS, &[]).is_err()
        );
    }

    // 5. Wrong TLV version (3 and 5) and wrong magic (v3/legacy)
    for bad_ver in [3u64, 5u64] {
        let mut b = beh_tlv.clone();
        b[8..16].copy_from_slice(&bad_ver.to_le_bytes());
        assert!(decode_beh_v4_tlv(&b).is_err());

        let mut d = dep_tlv.clone();
        d[8..16].copy_from_slice(&bad_ver.to_le_bytes());
        assert!(decode_dep_v4_tlv(&d).is_err());
    }
    let mut bad_magic = beh_tlv.clone();
    bad_magic[3] = b'3'; // WRL3BEH\0
    assert!(decode_beh_v4_tlv(&bad_magic).is_err());

    // 6. Trailing byte on behavior or deploy TLV
    let mut beh_trail = beh_tlv.clone();
    beh_trail.push(0x00);
    assert!(
        verify_canonical_v4_bundle(fx.src.as_bytes(), &beh_trail, &dep_tlv, DEFAULTS, &[]).is_err()
    );
    let mut dep_trail = dep_tlv.clone();
    dep_trail.push(0x00);
    assert!(
        verify_canonical_v4_bundle(fx.src.as_bytes(), &beh_tlv, &dep_trail, DEFAULTS, &[]).is_err()
    );

    // 7. Lex rejections: invalid UTF-8 / non-ASCII, floats, unterminated string
    for bad_lex in [
        b"canonical_v4 pure a\xC3\xA9()".as_slice(),
        b"canonical_v4 pure f() { dom 3.14; }",
        b"canonical_v4 pure f() { dom .5; }",
        b"canonical_v4 pure f() { dom 1e5; }",
        b"canonical_v4 pure f() { dom NaN; }",
        b"canonical_v4 pure f() { dom \"unterminated; }",
    ] {
        assert!(
            lex_canon_v4(bad_lex).is_err(),
            "expected lex failure on {:?}",
            bad_lex
        );
    }

    // 8. Max AST depth exceeded (65 nested unary negations)
    let mut deep = CanonV4Expr::BoolLit(true);
    for _ in 0..=CANON_V4_MAX_DEPTH {
        deep = CanonV4Expr::UnOp {
            op: CanonV4UnOp::Not,
            arg: Box::new(deep),
        };
    }
    let deep_beh = CanonV4Behavior::Pure(CanonV4Pure {
        name: "deep".into(),
        params: vec![],
        ret_ty: CanonV4Type::Bool,
        dom: deep,
        accept: CanonV4Expr::BoolLit(true),
        ensure: CanonV4Expr::BoolLit(true),
        tie: CanonV4TiePolicy::Any,
    });
    assert!(decode_beh_v4_tlv(&encode_beh_v4_tlv(&deep_beh)).is_err());

    // 9. Oversize > 256 KiB rejected
    let huge = vec![b' '; CANON_V4_MAX_BYTES + 1];
    assert!(matches!(
        lex_canon_v4(&huge),
        Err(CanonV4Error::Oversize { .. })
    ));

    // 10. Non-canonical rationals & unsorted extra deploy constraints rejected
    for (num, den) in [(1, 0), (2, 4), (0, 2)] {
        let bad_rat = CanonV4Behavior::Pure(CanonV4Pure {
            name: "r".into(),
            params: vec![],
            ret_ty: CanonV4Type::Rat,
            dom: CanonV4Expr::RatLit { num, den },
            accept: CanonV4Expr::BoolLit(true),
            ensure: CanonV4Expr::BoolLit(true),
            tie: CanonV4TiePolicy::Any,
        });
        assert!(decode_beh_v4_tlv(&encode_beh_v4_tlv(&bad_rat)).is_err());
    }
    let mut bad_dep = fx.dep.clone().unwrap();
    bad_dep.extra_constraints = vec![("z".into(), "1".into()), ("a".into(), "2".into())];
    assert!(decode_dep_v4_tlv(&encode_dep_v4_tlv(&bad_dep)).is_err());

    // 11. Duplicate param / state / handler / birel endpoint / child alias names rejected
    let dup_pure = CanonV4Behavior::Pure(CanonV4Pure {
        name: "dup_p".into(),
        params: vec![
            CanonV4Param {
                name: "x".into(),
                ty: CanonV4Type::U64,
            },
            CanonV4Param {
                name: "x".into(),
                ty: CanonV4Type::U64,
            },
        ],
        ret_ty: CanonV4Type::U64,
        dom: CanonV4Expr::BoolLit(true),
        accept: CanonV4Expr::BoolLit(true),
        ensure: CanonV4Expr::BoolLit(true),
        tie: CanonV4TiePolicy::Any,
    });
    assert!(decode_beh_v4_tlv(&encode_beh_v4_tlv(&dup_pure)).is_err());

    let mut dup_state_fx = fixture_v4_seats();
    if let CanonV4Behavior::Transition(ref mut t) = dup_state_fx.beh {
        t.states[1].name = "taken".into();
    }
    assert!(decode_beh_v4_tlv(&encode_beh_v4_tlv(&dup_state_fx.beh)).is_err());

    let mut dup_handler_fx = fixture_v4_seats();
    if let CanonV4Behavior::Transition(ref mut t) = dup_handler_fx.beh {
        let h0 = t.handlers[0].clone();
        t.handlers.push(h0);
    }
    assert!(decode_beh_v4_tlv(&encode_beh_v4_tlv(&dup_handler_fx.beh)).is_err());

    let mut dup_hparam_fx = fixture_v4_seats();
    if let CanonV4Behavior::Transition(ref mut t) = dup_hparam_fx.beh {
        t.handlers[0].params.push(CanonV4Param {
            name: "seat".into(),
            ty: CanonV4Type::U64,
        });
    }
    assert!(decode_beh_v4_tlv(&encode_beh_v4_tlv(&dup_hparam_fx.beh)).is_err());

    let mut dup_birel_fx = fixture_v4_pair_codec();
    if let CanonV4Behavior::BiRel(ref mut b) = dup_birel_fx.beh {
        b.b_name = b.a_name.clone();
    }
    assert!(decode_beh_v4_tlv(&encode_beh_v4_tlv(&dup_birel_fx.beh)).is_err());

    let mut dup_child_fx = fixture_v4_compose_pair();
    if let CanonV4Behavior::Compose(ref mut c) = dup_child_fx.beh {
        c.children[1].alias = c.children[0].alias.clone();
    }
    assert!(decode_beh_v4_tlv(&encode_beh_v4_tlv(&dup_child_fx.beh)).is_err());
}

#[test]
fn cli_verify_canonical_v4_subcommand_accepts_rejects_and_measures_latency() {
    let dir = temp_dir("cli");
    let fx = fixture_v4_seats();
    let beh_tlv = encode_beh_v4_tlv(&fx.beh);
    let dep_tlv = encode_dep_v4_tlv(fx.dep.as_ref().unwrap());
    let spec_p = dir.join("spec.wrela");
    let beh_p = dir.join("behavior.tlv");
    let dep_p = dir.join("deploy.tlv");
    let def_p = dir.join("defaults.wrela");
    fs::write(&spec_p, fx.src.as_bytes()).unwrap();
    fs::write(&beh_p, &beh_tlv).unwrap();
    fs::write(&dep_p, &dep_tlv).unwrap();
    fs::write(&def_p, DEFAULTS).unwrap();

    let bin = env!("CARGO_BIN_EXE_wrela-admit");
    let out = Command::new(bin)
        .args([
            "verify-canonical-v4",
            "--spec",
            spec_p.to_str().unwrap(),
            "--behavior-tlv",
            beh_p.to_str().unwrap(),
            "--deploy-tlv",
            dep_p.to_str().unwrap(),
            "--defaults",
            def_p.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("spawn wrela-admit");
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let j = parse_json(&String::from_utf8_lossy(&out.stdout)).expect("valid json");
    assert_eq!(
        j.get("source_authority").and_then(|v| v.as_str()),
        Some("canonical_only")
    );
    assert_eq!(j.get("checker_version").and_then(|v| v.as_u64()), Some(1));
    assert_eq!(j.get("tlv_version").and_then(|v| v.as_u64()), Some(4));

    // Negative CLI check: tampered deploy TLV fails non-zero
    let mut bad_dep = dep_tlv.clone();
    bad_dep.push(0xFF);
    let bad_dep_p = dir.join("bad_deploy.tlv");
    fs::write(&bad_dep_p, &bad_dep).unwrap();
    let bad_out = Command::new(bin)
        .args([
            "verify-canonical-v4",
            "--spec",
            spec_p.to_str().unwrap(),
            "--behavior-tlv",
            beh_p.to_str().unwrap(),
            "--deploy-tlv",
            bad_dep_p.to_str().unwrap(),
            "--defaults",
            def_p.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!bad_out.status.success());

    // Warm 10-run certification latency sanity check (in-process + CLI)
    let mut times_us = Vec::with_capacity(10);
    for _ in 0..10 {
        let t0 = Instant::now();
        let _ = verify_canonical_v4_bundle(fx.src.as_bytes(), &beh_tlv, &dep_tlv, DEFAULTS, &[])
            .unwrap();
        times_us.push(t0.elapsed().as_micros());
    }
    times_us.sort_unstable();
    assert!(
        times_us[5] < 50_000,
        "warm median latency {}us exceeded 50ms",
        times_us[5]
    );

    let _ = fs::remove_dir_all(&dir);
}
