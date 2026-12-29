use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use wrela_admit::canon_roundtrip::*;
use wrela_admit::json::parse_json;
use wrela_admit::sha256::sha256;

const DEFAULTS: &[u8] = include_bytes!("../../../wrela/defaults.wrela");
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "wrela_canon_rt_{tag}_{}_{}",
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

struct CanonFixture {
    name: &'static str,
    src: String,
    beh: CanonBehavior,
    dep: Option<CanonDeploy>,
}

fn std_deploy(
    target: &str,
    max_effects: u64,
    max_mem_bytes: u64,
    mode: CanonMemoryMode,
) -> CanonDeploy {
    CanonDeploy {
        checker_version: CANON_CHECKER_VERSION,
        target: target.into(),
        step_budget: CanonStepBudget {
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

fn fixture_min_u64() -> CanonFixture {
    let a = || Box::new(CanonExpr::Var("a".into()));
    let b = || Box::new(CanonExpr::Var("b".into()));
    let res = || Box::new(CanonExpr::Var("result".into()));
    let ensure = CanonExpr::BinOp {
        op: CanonBinOp::And,
        lhs: Box::new(CanonExpr::BinOp {
            op: CanonBinOp::Le,
            lhs: res(),
            rhs: a(),
        }),
        rhs: Box::new(CanonExpr::BinOp {
            op: CanonBinOp::And,
            lhs: Box::new(CanonExpr::BinOp {
                op: CanonBinOp::Le,
                lhs: res(),
                rhs: b(),
            }),
            rhs: Box::new(CanonExpr::BinOp {
                op: CanonBinOp::Or,
                lhs: Box::new(CanonExpr::BinOp {
                    op: CanonBinOp::Eq,
                    lhs: res(),
                    rhs: a(),
                }),
                rhs: Box::new(CanonExpr::BinOp {
                    op: CanonBinOp::Eq,
                    lhs: res(),
                    rhs: b(),
                }),
            }),
        }),
    };
    let beh = CanonBehavior::Pure(CanonPure {
        name: "min_u64".into(),
        params: vec![
            CanonParam {
                name: "a".into(),
                ty: CanonType::U64,
            },
            CanonParam {
                name: "b".into(),
                ty: CanonType::U64,
            },
        ],
        ret_ty: CanonType::U64,
        dom: CanonExpr::BoolLit(true),
        accept: CanonExpr::BoolLit(true),
        ensure,
        tie: CanonTiePolicy::Smallest,
    });
    let dep = std_deploy("rv64im", 0, 4096, CanonMemoryMode::Private);
    let src = concat!(
        "canonical\n",
        "pure min_u64(a : U64, b : U64) -> U64 {\n",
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
        "  memory_mode private;\n",
        "}\n",
    )
    .to_string();
    CanonFixture {
        name: "min_u64",
        src,
        beh,
        dep: Some(dep),
    }
}

fn fixture_seats() -> CanonFixture {
    let beh = CanonBehavior::Transition(CanonTransition {
        name: "seats".into(),
        states: vec![
            CanonStateField {
                durability: CanonDurability::Durable,
                name: "taken".into(),
                ty: CanonType::U64,
                init: CanonExpr::U64Lit(0),
            },
            CanonStateField {
                durability: CanonDurability::Durable,
                name: "capacity".into(),
                ty: CanonType::U64,
                init: CanonExpr::U64Lit(64),
            },
        ],
        handlers: vec![CanonHandler {
            name: "reserve".into(),
            params: vec![CanonParam {
                name: "seat".into(),
                ty: CanonType::U64,
            }],
            ok_ty: CanonType::U64,
            err_ty: CanonType::U64,
            dom: CanonExpr::BinOp {
                op: CanonBinOp::Lt,
                lhs: Box::new(CanonExpr::Var("seat".into())),
                rhs: Box::new(CanonExpr::Var("capacity".into())),
            },
            accept: CanonExpr::BinOp {
                op: CanonBinOp::Lt,
                lhs: Box::new(CanonExpr::Var("taken".into())),
                rhs: Box::new(CanonExpr::Var("capacity".into())),
            },
            changes: vec!["taken".into()],
            emits: vec![CanonEffectCall {
                name: "seat_reserved".into(),
                args: vec![CanonExpr::Var("seat".into())],
            }],
            ensure: CanonExpr::BinOp {
                op: CanonBinOp::And,
                lhs: Box::new(CanonExpr::BinOp {
                    op: CanonBinOp::Eq,
                    lhs: Box::new(CanonExpr::Var("result".into())),
                    rhs: Box::new(CanonExpr::Var("seat".into())),
                }),
                rhs: Box::new(CanonExpr::BinOp {
                    op: CanonBinOp::Eq,
                    lhs: Box::new(CanonExpr::Next("taken".into())),
                    rhs: Box::new(CanonExpr::BinOp {
                        op: CanonBinOp::Add,
                        lhs: Box::new(CanonExpr::Old("taken".into())),
                        rhs: Box::new(CanonExpr::U64Lit(1)),
                    }),
                }),
            },
        }],
        invariants: vec![CanonExpr::BinOp {
            op: CanonBinOp::Le,
            lhs: Box::new(CanonExpr::Var("taken".into())),
            rhs: Box::new(CanonExpr::Var("capacity".into())),
        }],
        conserves: vec![CanonExpr::Var("capacity".into())],
        releases: vec![CanonRelease {
            name: "audit_count".into(),
            handler: "reserve".into(),
            when_e: CanonExpr::BinOp {
                op: CanonBinOp::Eq,
                lhs: Box::new(CanonExpr::Var("taken".into())),
                rhs: Box::new(CanonExpr::Var("capacity".into())),
            },
            reveal_e: CanonExpr::Var("taken".into()),
        }],
    });
    let mut dep = std_deploy("rv64im", 1, 8192, CanonMemoryMode::Private);
    dep.extra_constraints
        .push(("audit_tier".into(), "canonical".into()));
    let src = concat!(
        "canonical\n",
        "transition seats {\n",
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
        "  memory_mode private;\n",
        "  constraint audit_tier = \"canonical\";\n",
        "}\n",
    )
    .to_string();
    CanonFixture {
        name: "seats",
        src,
        beh,
        dep: Some(dep),
    }
}

fn fixture_pair_codec() -> CanonFixture {
    let plain_ok = || CanonExpr::BinOp {
        op: CanonBinOp::Lt,
        lhs: Box::new(CanonExpr::Var("plain".into())),
        rhs: Box::new(CanonExpr::U64Lit(65536)),
    };
    let wire_ok = || CanonExpr::BinOp {
        op: CanonBinOp::And,
        lhs: Box::new(CanonExpr::BinOp {
            op: CanonBinOp::Ge,
            lhs: Box::new(CanonExpr::Var("wire".into())),
            rhs: Box::new(CanonExpr::U64Lit(1)),
        }),
        rhs: Box::new(CanonExpr::BinOp {
            op: CanonBinOp::Le,
            lhs: Box::new(CanonExpr::Var("wire".into())),
            rhs: Box::new(CanonExpr::U64Lit(65536)),
        }),
    };
    let beh = CanonBehavior::BiRel(CanonBiRel {
        name: "pair_codec".into(),
        a_name: "plain".into(),
        a_ty: CanonType::U64,
        b_name: "wire".into(),
        b_ty: CanonType::U64,
        dom_fwd: plain_ok(),
        dom_inv: wire_ok(),
        canon_a: plain_ok(),
        canon_b: wire_ok(),
        rel: CanonExpr::BinOp {
            op: CanonBinOp::Eq,
            lhs: Box::new(CanonExpr::Var("wire".into())),
            rhs: Box::new(CanonExpr::BinOp {
                op: CanonBinOp::Add,
                lhs: Box::new(CanonExpr::Var("plain".into())),
                rhs: Box::new(CanonExpr::U64Lit(1)),
            }),
        },
    });
    let dep = std_deploy("wasm_int", 0, 16384, CanonMemoryMode::Private);
    let src = concat!(
        "canonical\n",
        "birel pair_codec(plain : U64 <-> wire : U64) {\n",
        "  dom_fwd (plain < 65536);\n",
        "  dom_inv ((wire >= 1) && (wire <= 65536));\n",
        "  canon_a (plain < 65536);\n",
        "  canon_b ((wire >= 1) && (wire <= 65536));\n",
        "  rel (wire == (plain + 1));\n",
        "}\n",
        "deploy {\n",
        "  checker_version 1;\n",
        "  target wasm_int;\n",
        "  budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64;\n",
        "  max_effects <= 0;\n",
        "  max_mem_bytes <= 16384;\n",
        "  memory_mode private;\n",
        "}\n",
    )
    .to_string();
    CanonFixture {
        name: "pair_codec",
        src,
        beh,
        dep: Some(dep),
    }
}

fn fixture_compose_pair() -> CanonFixture {
    let id_a = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    let id_b = "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210";
    let beh = CanonBehavior::Compose(CanonCompose {
        name: "compose_pair".into(),
        children: vec![
            CanonChild {
                alias: "seats".into(),
                behavior_id_hex: id_a.into(),
            },
            CanonChild {
                alias: "ledger".into(),
                behavior_id_hex: id_b.into(),
            },
        ],
        routes: vec![CanonRoute {
            src_alias: "seats".into(),
            src_eff: "seat_reserved".into(),
            dst_alias: "ledger".into(),
            dst_cmd: "charge".into(),
        }],
        invariants: vec![CanonExpr::BoolLit(true)],
    });
    let dep = std_deploy("rv64im_zbb", 4, 32768, CanonMemoryMode::SharedRegions);
    let src = format!(
        concat!(
            "canonical\n",
            "compose compose_pair {{\n",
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
            "  memory_mode shared_regions;\n",
            "}}\n",
        ),
        id_a = id_a,
        id_b = id_b
    );
    CanonFixture {
        name: "compose_pair",
        src,
        beh,
        dep: Some(dep),
    }
}

fn fixture_expr_showcase() -> CanonFixture {
    let beh = CanonBehavior::Pure(CanonPure {
        name: "expr_showcase".into(),
        params: vec![
            CanonParam {
                name: "xs".into(),
                ty: CanonType::Seq {
                    elem: Box::new(CanonType::U8),
                    min_len: 0,
                    max_len: 64,
                },
            },
            CanonParam {
                name: "m".into(),
                ty: CanonType::Map {
                    key: Box::new(CanonType::U64),
                    val: Box::new(CanonType::BitVec(64)),
                    max_cap: 256,
                },
            },
            CanonParam {
                name: "k".into(),
                ty: CanonType::Secret(Box::new(CanonType::I64)),
            },
        ],
        ret_ty: CanonType::Option(Box::new(CanonType::Rat)),
        dom: CanonExpr::Quant {
            kind: CanonQuantKind::Forall,
            var: "i".into(),
            lo: Box::new(CanonExpr::U64Lit(0)),
            hi: Box::new(CanonExpr::Call {
                func: "len".into(),
                args: vec![CanonExpr::Var("xs".into())],
            }),
            body: Box::new(CanonExpr::BinOp {
                op: CanonBinOp::Ge,
                lhs: Box::new(CanonExpr::Index {
                    base: Box::new(CanonExpr::Var("xs".into())),
                    idx: Box::new(CanonExpr::Var("i".into())),
                }),
                rhs: Box::new(CanonExpr::U64Lit(0)),
            }),
        },
        accept: CanonExpr::Let {
            name: "neg".into(),
            val: Box::new(CanonExpr::I64Lit(-42)),
            body: Box::new(CanonExpr::If {
                cond: Box::new(CanonExpr::BinOp {
                    op: CanonBinOp::Ne,
                    lhs: Box::new(CanonExpr::Var("k".into())),
                    rhs: Box::new(CanonExpr::Var("neg".into())),
                }),
                then_e: Box::new(CanonExpr::BoolLit(true)),
                else_e: Box::new(CanonExpr::BoolLit(false)),
            }),
        },
        ensure: CanonExpr::Match {
            scrut: Box::new(CanonExpr::Var("result".into())),
            arms: vec![
                (
                    "Some".into(),
                    vec!["r".into()],
                    CanonExpr::BinOp {
                        op: CanonBinOp::Eq,
                        lhs: Box::new(CanonExpr::Var("r".into())),
                        rhs: Box::new(CanonExpr::RatLit { num: -3, den: 4 }),
                    },
                ),
                ("None".into(), vec![], CanonExpr::BoolLit(false)),
            ],
        },
        tie: CanonTiePolicy::Unique,
    });
    let src = concat!(
        "canonical\n",
        "pure expr_showcase(xs : Seq<U8>[0..64], m : Map<U64, BitVec<64> >[256], k : secret I64) -> Option<Rat> {\n",
        "  dom forall(i in 0..len(xs) : (xs[i] >= 0));\n",
        "  accept iff let (neg = i64(-42)) in (if ((k != neg)) then (true) else (false));\n",
        "  ensure match (result) { Some(r) -> (r == rat(-3 / 4)); None() -> false; };\n",
        "  tie unique;\n",
        "}\n",
    )
    .to_string();
    CanonFixture {
        name: "expr_showcase",
        src,
        beh,
        dep: None,
    }
}

fn all_fixtures() -> Vec<CanonFixture> {
    vec![
        fixture_min_u64(),
        fixture_seats(),
        fixture_pair_codec(),
        fixture_compose_pair(),
        fixture_expr_showcase(),
    ]
}

#[test]
fn positive_canonical_bundles_and_optional_differential_export() {
    let export_dir = std::env::var_os("WRELA_ROUNDTRIP_FIXTURES").map(PathBuf::from);
    if let Some(ref root) = export_dir {
        fs::create_dir_all(root).unwrap();
    }
    for fx in all_fixtures() {
        let beh_tlv = encode_beh_tlv(&fx.beh);
        let dep_tlv = fx.dep.as_ref().map(encode_dep_tlv).unwrap_or_default();
        let verified =
            verify_canonical_bundle(fx.src.as_bytes(), &beh_tlv, &dep_tlv, DEFAULTS, &[])
                .unwrap_or_else(|e| panic!("fixture {} failed: {e}", fx.name));
        assert_eq!(verified.source_authority, CANONICAL_ONLY_AUTHORITY);
        assert_eq!(verified.behavior, fx.beh);
        assert_eq!(verified.deploy, fx.dep);
        assert_eq!(
            verified.behavior_id,
            compute_behavior_id(DEFAULTS, &beh_tlv, &[])
        );
        assert_eq!(
            verified.deploy_id,
            compute_deploy_id(verified.behavior_id, &dep_tlv)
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
    let fx = fixture_seats();
    let beh_tlv = encode_beh_tlv(&fx.beh);
    let dep_tlv = encode_dep_tlv(fx.dep.as_ref().unwrap());
    let base =
        verify_canonical_bundle(fx.src.as_bytes(), &beh_tlv, &dep_tlv, DEFAULTS, &[]).unwrap();

    // 1. # and // comments + whitespace reformats leave BehaviorId AND DeployId IDENTICAL.
    let commented = format!(
        "# Leading hash comment with symbols !@$% 3.14\n// Second slash comment\n\t\n{}  # trailing comment\n// eof",
        fx.src
            .replace("  ", "\t   ")
            .replace('\n', "\r\n  # mid-line comment\n")
    );
    let v_comm =
        verify_canonical_bundle(commented.as_bytes(), &beh_tlv, &dep_tlv, DEFAULTS, &[]).unwrap();
    assert_eq!(base.behavior_id, v_comm.behavior_id);
    assert_eq!(base.deploy_id, v_comm.deploy_id);
    assert_ne!(base.spec_sha256, v_comm.spec_sha256);

    // 2. Deployment-only change -> BehaviorId UNCHANGED, DeployId CHANGED.
    let mut dep2 = fx.dep.clone().unwrap();
    dep2.max_mem_bytes = 16384;
    let dep2_tlv = encode_dep_tlv(&dep2);
    let src_dep2 = fx
        .src
        .replace("max_mem_bytes <= 8192;", "max_mem_bytes <= 16384;");
    let v_dep2 =
        verify_canonical_bundle(src_dep2.as_bytes(), &beh_tlv, &dep2_tlv, DEFAULTS, &[]).unwrap();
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
    if let CanonBehavior::Transition(ref mut t) = beh2
        && let CanonExpr::BinOp { ref mut op, .. } = t.handlers[0].accept
    {
        *op = CanonBinOp::Le;
    }
    let beh2_tlv = encode_beh_tlv(&beh2);
    let src_beh2 = fx.src.replace(
        "accept iff (taken < capacity);",
        "accept iff (taken <= capacity);",
    );
    let v_beh2 =
        verify_canonical_bundle(src_beh2.as_bytes(), &beh2_tlv, &dep_tlv, DEFAULTS, &[]).unwrap();
    assert_ne!(
        base.behavior_id, v_beh2.behavior_id,
        "logical edit MUST change BehaviorId"
    );
    assert_ne!(
        base.deploy_id, v_beh2.deploy_id,
        "logical edit MUST change DeployId"
    );

    // 4. Imported semantic digests are order-independent, deduplicated, and pin BehaviorId.
    let d1 = sha256(b"stdlib.std");
    let d2 = sha256(b"stdlib.time");
    let b_12 = compute_behavior_id(DEFAULTS, &beh_tlv, &[d1, d2]);
    let b_21 = compute_behavior_id(DEFAULTS, &beh_tlv, &[d2, d1]);
    assert_eq!(b_12, b_21);
    assert_ne!(b_12, base.behavior_id);
    assert_eq!(
        compute_behavior_id(DEFAULTS, &beh_tlv, &[d1, d1]),
        compute_behavior_id(DEFAULTS, &beh_tlv, &[d1]),
        "duplicate imported_semantic_digests must deduplicate to identical BehaviorId"
    );
    assert_eq!(
        compute_behavior_id(DEFAULTS, &beh_tlv, &[d1, d2, d1, d2]),
        b_12,
        "repeated imported_semantic_digests must deduplicate deterministically"
    );
}

#[test]
fn negative_rejections_tamper_versions_trailing_depth_and_lex() {
    let fx = fixture_seats();
    let beh_tlv = encode_beh_tlv(&fx.beh);
    let dep_tlv = encode_dep_tlv(fx.dep.as_ref().unwrap());

    // 1. Mismatched source
    let bad_src = fx.src.replace("taken < capacity", "taken <= capacity");
    assert!(matches!(
        verify_canonical_bundle(bad_src.as_bytes(), &beh_tlv, &dep_tlv, DEFAULTS, &[]),
        Err(CanonError::Mismatch { .. })
    ));

    // 2. Single-bit flipped behavior TLV (header + payload)
    for byte_idx in [0, 7, 8, 16, 24, beh_tlv.len() - 1] {
        let mut flipped = beh_tlv.clone();
        flipped[byte_idx] ^= 0x01;
        assert!(
            verify_canonical_bundle(fx.src.as_bytes(), &flipped, &dep_tlv, DEFAULTS, &[]).is_err(),
            "single-bit flip at behavior TLV offset {byte_idx} MUST be rejected"
        );
    }

    // 3. Dropped deploy constraint (removing `audit_tier` while keeping source)
    let mut dep_dropped = fx.dep.clone().unwrap();
    dep_dropped.extra_constraints.clear();
    let dep_dropped_tlv = encode_dep_tlv(&dep_dropped);
    assert!(matches!(
        verify_canonical_bundle(fx.src.as_bytes(), &beh_tlv, &dep_dropped_tlv, DEFAULTS, &[]),
        Err(CanonError::Mismatch { .. })
    ));

    // 4. Wrong checker_version (0 and 2) on behavior and deploy TLVs
    for bad_chk in [0u64, 2u64] {
        let mut b = beh_tlv.clone();
        b[16..24].copy_from_slice(&bad_chk.to_le_bytes());
        assert!(verify_canonical_bundle(fx.src.as_bytes(), &b, &dep_tlv, DEFAULTS, &[]).is_err());

        let mut d = dep_tlv.clone();
        d[16..24].copy_from_slice(&bad_chk.to_le_bytes());
        assert!(verify_canonical_bundle(fx.src.as_bytes(), &beh_tlv, &d, DEFAULTS, &[]).is_err());
    }

    // 5. Wrong TLV version (0 and 2) and wrong magic
    for bad_ver in [0u64, 2u64] {
        let mut b = beh_tlv.clone();
        b[8..16].copy_from_slice(&bad_ver.to_le_bytes());
        assert!(decode_beh_tlv(&b).is_err());

        let mut d = dep_tlv.clone();
        d[8..16].copy_from_slice(&bad_ver.to_le_bytes());
        assert!(decode_dep_tlv(&d).is_err());
    }
    let mut bad_magic = beh_tlv.clone();
    bad_magic[3] = b'X';
    assert!(decode_beh_tlv(&bad_magic).is_err());

    // 6. Trailing byte on behavior or deploy TLV
    let mut beh_trail = beh_tlv.clone();
    beh_trail.push(0x00);
    assert!(
        verify_canonical_bundle(fx.src.as_bytes(), &beh_trail, &dep_tlv, DEFAULTS, &[]).is_err()
    );
    let mut dep_trail = dep_tlv.clone();
    dep_trail.push(0x00);
    assert!(
        verify_canonical_bundle(fx.src.as_bytes(), &beh_tlv, &dep_trail, DEFAULTS, &[]).is_err()
    );

    // 7. Lex rejections: invalid UTF-8 / non-ASCII, floats, unterminated string
    for bad_lex in [
        b"canonical pure a\xC3\xA9()".as_slice(),
        b"canonical pure f() { dom 3.14; }",
        b"canonical pure f() { dom .5; }",
        b"canonical pure f() { dom 1e5; }",
        b"canonical pure f() { dom NaN; }",
        b"canonical pure f() { dom \"unterminated; }",
    ] {
        assert!(
            lex_canon(bad_lex).is_err(),
            "expected lex failure on {:?}",
            bad_lex
        );
    }

    // 8. Max AST depth exceeded (65 nested unary negations)
    let mut deep = CanonExpr::BoolLit(true);
    for _ in 0..=CANON_MAX_DEPTH {
        deep = CanonExpr::UnOp {
            op: CanonUnOp::Not,
            arg: Box::new(deep),
        };
    }
    let deep_beh = CanonBehavior::Pure(CanonPure {
        name: "deep".into(),
        params: vec![],
        ret_ty: CanonType::Bool,
        dom: deep,
        accept: CanonExpr::BoolLit(true),
        ensure: CanonExpr::BoolLit(true),
        tie: CanonTiePolicy::Any,
    });
    assert!(decode_beh_tlv(&encode_beh_tlv(&deep_beh)).is_err());

    // 9. Oversize > 256 KiB rejected
    let huge = vec![b' '; CANON_MAX_BYTES + 1];
    assert!(matches!(lex_canon(&huge), Err(CanonError::Oversize { .. })));

    // 10. Non-canonical rationals & unsorted extra deploy constraints rejected
    for (num, den) in [(1, 0), (2, 4), (0, 2)] {
        let bad_rat = CanonBehavior::Pure(CanonPure {
            name: "r".into(),
            params: vec![],
            ret_ty: CanonType::Rat,
            dom: CanonExpr::RatLit { num, den },
            accept: CanonExpr::BoolLit(true),
            ensure: CanonExpr::BoolLit(true),
            tie: CanonTiePolicy::Any,
        });
        assert!(decode_beh_tlv(&encode_beh_tlv(&bad_rat)).is_err());
    }
    let mut bad_dep = fx.dep.clone().unwrap();
    bad_dep.extra_constraints = vec![("z".into(), "1".into()), ("a".into(), "2".into())];
    assert!(decode_dep_tlv(&encode_dep_tlv(&bad_dep)).is_err());

    // 11. Duplicate param / state / handler / birel endpoint / child alias names rejected
    let dup_pure = CanonBehavior::Pure(CanonPure {
        name: "dup_p".into(),
        params: vec![
            CanonParam {
                name: "x".into(),
                ty: CanonType::U64,
            },
            CanonParam {
                name: "x".into(),
                ty: CanonType::U64,
            },
        ],
        ret_ty: CanonType::U64,
        dom: CanonExpr::BoolLit(true),
        accept: CanonExpr::BoolLit(true),
        ensure: CanonExpr::BoolLit(true),
        tie: CanonTiePolicy::Any,
    });
    assert!(decode_beh_tlv(&encode_beh_tlv(&dup_pure)).is_err());

    let mut dup_state_fx = fixture_seats();
    if let CanonBehavior::Transition(ref mut t) = dup_state_fx.beh {
        t.states[1].name = "taken".into();
    }
    assert!(decode_beh_tlv(&encode_beh_tlv(&dup_state_fx.beh)).is_err());

    let mut dup_handler_fx = fixture_seats();
    if let CanonBehavior::Transition(ref mut t) = dup_handler_fx.beh {
        let h0 = t.handlers[0].clone();
        t.handlers.push(h0);
    }
    assert!(decode_beh_tlv(&encode_beh_tlv(&dup_handler_fx.beh)).is_err());

    let mut dup_hparam_fx = fixture_seats();
    if let CanonBehavior::Transition(ref mut t) = dup_hparam_fx.beh {
        t.handlers[0].params.push(CanonParam {
            name: "seat".into(),
            ty: CanonType::U64,
        });
    }
    assert!(decode_beh_tlv(&encode_beh_tlv(&dup_hparam_fx.beh)).is_err());

    let mut dup_birel_fx = fixture_pair_codec();
    if let CanonBehavior::BiRel(ref mut b) = dup_birel_fx.beh {
        b.b_name = b.a_name.clone();
    }
    assert!(decode_beh_tlv(&encode_beh_tlv(&dup_birel_fx.beh)).is_err());

    let mut dup_child_fx = fixture_compose_pair();
    if let CanonBehavior::Compose(ref mut c) = dup_child_fx.beh {
        c.children[1].alias = c.children[0].alias.clone();
    }
    assert!(decode_beh_tlv(&encode_beh_tlv(&dup_child_fx.beh)).is_err());
}

#[test]
fn cli_verify_canonical_subcommand_accepts_rejects_and_measures_latency() {
    let dir = temp_dir("cli");
    let fx = fixture_seats();
    let beh_tlv = encode_beh_tlv(&fx.beh);
    let dep_tlv = encode_dep_tlv(fx.dep.as_ref().unwrap());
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
            "verify-canonical",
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
    assert_eq!(j.get("tlv_version").and_then(|v| v.as_u64()), Some(1));

    // Negative CLI check: tampered deploy TLV fails non-zero
    let mut bad_dep = dep_tlv.clone();
    bad_dep.push(0xFF);
    let bad_dep_p = dir.join("bad_deploy.tlv");
    fs::write(&bad_dep_p, &bad_dep).unwrap();
    let bad_out = Command::new(bin)
        .args([
            "verify-canonical",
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
        let _ =
            verify_canonical_bundle(fx.src.as_bytes(), &beh_tlv, &dep_tlv, DEFAULTS, &[]).unwrap();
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
