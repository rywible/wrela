//! End-to-end CLI and Tier 0A round-trip parity tests for Wave 1 `PX-14`:
//! `wrela expand` -> real Tier 0A `wrela-admit verify-canonical-v4` on all 5 required
//! examples, idempotence, negative rejections, outside-repo portability, and intent-solver compat.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::json::parse_json;

static PX14_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let seq = PX14_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("wrela_px14_{tag}_{}_{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn wrela_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_wrela"))
}

fn wrela_admit_bin() -> PathBuf {
    let admit = wrela_bin().parent().unwrap().join("wrela-admit");
    assert!(
        admit.is_file(),
        "expected wrela-admit adjacent to wrela at {}",
        admit.display()
    );
    admit
}

const EXAMPLES: &[(&str, &str)] = &[
    (
        "queue16",
        r#"import std.std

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
"#,
    ),
    (
        "queue64",
        r#"import std.std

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

instantiate Queue<U64, 64> as Queue64 {
  deploy {
    target rv64im;
    budget steps <= 8/1*n + 0*log2(n) + 0*n^2 + 128;
    max_effects <= 0;
    max_mem_bytes <= 8192;
    memory_mode private_v1;
  }
}
"#,
    ),
    (
        "bytes_filter",
        r#"import std.std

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
"#,
    ),
    (
        "shortest_path",
        r#"import std.std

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
"#,
    ),
    (
        "typed_transfer",
        r#"import std.std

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
"#,
    ),
    (
        "order_book",
        r#"import std.std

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
"#,
    ),
];

#[test]
fn cli_expand_and_tier0a_verify_canonical_v4_on_all_five_required_examples() {
    let root = repo_root();
    let stdlib = root.join("stdlib");
    let defaults = root.join("wrela/defaults.wrela");
    let tmp = fresh_temp_dir("five_live");

    let mut bids = std::collections::BTreeMap::new();

    for (name, src) in EXAMPLES {
        let spec_file = tmp.join(format!("{name}.wrela"));
        let out_dir = tmp.join(format!("out_{name}"));
        fs::write(&spec_file, src).unwrap();

        // 1. Run `wrela expand <spec> --out-dir <dir> --stdlib-dir <stdlib> --json`
        //    from an unrelated working directory (`/tmp`) to prove zero repo-path assumptions!
        let expand_out = Command::new(wrela_bin())
            .current_dir(&tmp)
            .args([
                "expand",
                spec_file.to_str().unwrap(),
                "--out-dir",
                out_dir.to_str().unwrap(),
                "--stdlib-dir",
                stdlib.to_str().unwrap(),
                "--json",
            ])
            .output()
            .unwrap();
        assert!(
            expand_out.status.success(),
            "wrela expand failed for {name}:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&expand_out.stdout),
            String::from_utf8_lossy(&expand_out.stderr)
        );
        let exp_json = parse_json(&String::from_utf8(expand_out.stdout).unwrap()).unwrap();
        assert_eq!(
            exp_json.get("source_authority").and_then(|v| v.as_str()),
            Some("canonical_only"),
            "{name} must report source_authority=canonical_only"
        );
        assert_eq!(
            exp_json.get("authored_certified").and_then(|v| v.as_bool()),
            Some(false),
            "{name} must report authored_certified=false until PX-15"
        );
        assert_eq!(
            exp_json
                .get("witness_schema_version")
                .and_then(|v| v.as_str()),
            Some("wrela.elab_witness.v1")
        );

        // 2. Verify all 7 bundle artifacts exist and parse cleanly
        for fname in [
            "canonical.wrela",
            "behavior.tlv",
            "deploy.tlv",
            "source_map.json",
            "import_lock.json",
            "derivation.json",
            "obligations.json",
        ] {
            let p = out_dir.join(fname);
            assert!(p.is_file(), "{name}: missing output file {}", p.display());
            if fname.ends_with(".json") {
                let txt = fs::read_to_string(&p).unwrap();
                parse_json(&txt).unwrap_or_else(|e| panic!("{name}/{fname} invalid JSON: {e}"));
            }
        }

        let bid = exp_json
            .get("behavior_id")
            .and_then(|v| v.as_str())
            .unwrap()
            .to_string();
        let did = exp_json
            .get("deploy_id")
            .and_then(|v| v.as_str())
            .unwrap()
            .to_string();
        bids.insert(*name, bid.clone());

        // Extract pinned semantic_digest(s) from import_lock.json to pass to Tier 0A!
        let lock_json =
            parse_json(&fs::read_to_string(out_dir.join("import_lock.json")).unwrap()).unwrap();
        let lock_arr = lock_json.as_array().unwrap();
        assert!(!lock_arr.is_empty(), "{name}: expected locked imports");
        let import_digests: Vec<String> = lock_arr
            .iter()
            .map(|e| {
                e.get("semantic_digest")
                    .and_then(|v| v.as_str())
                    .unwrap()
                    .to_string()
            })
            .collect();

        // 3. Verify emitted canonical.wrela + behavior.tlv + deploy.tlv against REAL Tier 0A
        //    `wrela-admit verify-canonical-v4`!
        let mut admit_cmd = Command::new(wrela_admit_bin());
        admit_cmd.args([
            "verify-canonical-v4",
            "--spec",
            out_dir.join("canonical.wrela").to_str().unwrap(),
            "--behavior-tlv",
            out_dir.join("behavior.tlv").to_str().unwrap(),
            "--deploy-tlv",
            out_dir.join("deploy.tlv").to_str().unwrap(),
            "--defaults",
            defaults.to_str().unwrap(),
            "--behavior-id",
            &bid,
            "--deploy-id",
            &did,
            "--json",
        ]);
        for d in &import_digests {
            admit_cmd.args(["--import-digest", d]);
        }
        let admit_out = admit_cmd.output().unwrap();
        assert!(
            admit_out.status.success(),
            "Tier 0A wrela-admit verify-canonical-v4 REJECTED {name}:\nstdout={}\nstderr={}\ncanonical.wrela:\n{}",
            String::from_utf8_lossy(&admit_out.stdout),
            String::from_utf8_lossy(&admit_out.stderr),
            fs::read_to_string(out_dir.join("canonical.wrela")).unwrap()
        );
        let admit_json = parse_json(&String::from_utf8(admit_out.stdout).unwrap()).unwrap();
        assert_eq!(
            admit_json.get("behavior_id").and_then(|v| v.as_str()),
            Some(bid.as_str())
        );
        assert_eq!(
            admit_json.get("deploy_id").and_then(|v| v.as_str()),
            Some(did.as_str())
        );
        assert_eq!(
            admit_json.get("source_authority").and_then(|v| v.as_str()),
            Some("canonical_only")
        );

        // 4. Verify CLI idempotence: `wrela expand canonical.wrela` produces identical canonical.wrela!
        let re_dir = tmp.join(format!("re_{name}"));
        let re_out = Command::new(wrela_bin())
            .current_dir(&tmp)
            .args([
                "expand",
                out_dir.join("canonical.wrela").to_str().unwrap(),
                "--out-dir",
                re_dir.to_str().unwrap(),
                "--json",
            ])
            .output()
            .unwrap();
        assert!(
            re_out.status.success(),
            "idempotent re-expand failed for {name}: {}",
            String::from_utf8_lossy(&re_out.stderr)
        );
        assert_eq!(
            fs::read_to_string(out_dir.join("canonical.wrela")).unwrap(),
            fs::read_to_string(re_dir.join("canonical.wrela")).unwrap(),
            "{name}: canonical.wrela not idempotent through CLI"
        );
        assert_eq!(
            fs::read(out_dir.join("behavior.tlv")).unwrap(),
            fs::read(re_dir.join("behavior.tlv")).unwrap()
        );
        assert_eq!(
            fs::read(out_dir.join("deploy.tlv")).unwrap(),
            fs::read(re_dir.join("deploy.tlv")).unwrap()
        );
    }

    // Verify Queue16 and Queue64 produced distinct BehaviorIds!
    assert_ne!(bids["queue16"], bids["queue64"]);

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn cli_expand_negative_rejections_and_cas_overlap_guard() {
    let tmp = fresh_temp_dir("neg_cli");
    let bad_best = tmp.join("bad_best.wrela");
    fs::write(
        &bad_best,
        r#"
type Path = U64 where self < 16
spec s(a : U64) -> Option<Path> {
  dom true
  accept iff true
  ensure result == best { p : Path where connects(p, a, a) minimize cost(p) tie smallest }
}
"#,
    )
    .unwrap();

    let out = Command::new(wrela_bin())
        .current_dir(&tmp)
        .args(["expand", bad_best.to_str().unwrap(), "--json"])
        .output()
        .unwrap();
    assert!(!out.status.success(), "ambiguous empty best must fail CLI");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("ambiguous empty objective"),
        "expected crisp diagnostic, got: {stderr}"
    );

    // Reject `--out-dir` overlapping `.cas`!
    let good = tmp.join("good.wrela");
    fs::write(
        &good,
        "spec ok(x : U64) -> U64 { dom true accept iff true ensure result == x }\n",
    )
    .unwrap();
    let cas_overlap = tmp.join(".cas").join("sneaky");
    let out_cas = Command::new(wrela_bin())
        .current_dir(&tmp)
        .args([
            "expand",
            good.to_str().unwrap(),
            "--out-dir",
            cas_overlap.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        !out_cas.status.success(),
        "--out-dir overlapping .cas must be rejected"
    );

    // Human-readable output clearly prints canonical_only and authored_certified=false!
    let out_txt = Command::new(wrela_bin())
        .current_dir(&tmp)
        .args(["expand", good.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(out_txt.status.success());
    let txt = String::from_utf8(out_txt.stdout).unwrap();
    assert!(txt.contains("canonical_only"));
    assert!(txt.contains("authored_certified=false"));

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn intent_solver_recognizes_canonical_v4_and_authoring_v4_cleanly() {
    let root = repo_root();
    let solver = root.join("tooling/wrela-intent/wrela_intent_solver.py");
    let stdlib = root.join("stdlib");
    let tmp = fresh_temp_dir("intent_v4");

    for (name, src) in EXAMPLES {
        let auth_path = tmp.join(format!("{name}_auth.wrela"));
        fs::write(&auth_path, src).unwrap();
        let out_dir = tmp.join(format!("expanded_{name}"));
        let exp_out = Command::new(wrela_bin())
            .args([
                "expand",
                auth_path.to_str().unwrap(),
                "--out-dir",
                out_dir.to_str().unwrap(),
                "--stdlib-dir",
                stdlib.to_str().unwrap(),
                "--json",
            ])
            .output()
            .unwrap();
        assert!(
            exp_out.status.success(),
            "wrela expand failed for {name}: {}",
            String::from_utf8_lossy(&exp_out.stderr)
        );

        for (label, path, expected_ver) in [
            (
                format!("{name}_authored_v4"),
                auth_path.as_path(),
                "authoring_v4",
            ),
            (
                format!("{name}_canonical_v4"),
                out_dir.join("canonical.wrela").as_path(),
                "canonical_v4",
            ),
        ] {
            let out = Command::new("python3")
                .args([
                    solver.to_str().unwrap(),
                    "--mode",
                    "lint",
                    "--json",
                    path.to_str().unwrap(),
                ])
                .output()
                .unwrap();
            assert!(
                out.status.success(),
                "intent solver failed on {label}:\nstdout={}\nstderr={}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            let j = parse_json(&String::from_utf8(out.stdout).unwrap()).unwrap();
            assert_eq!(j.get("ok").and_then(|v| v.as_bool()), Some(true), "{label}");
            assert_eq!(
                j.get("spec_version").and_then(|v| v.as_str()),
                Some(expected_ver),
                "{label}"
            );
            assert_eq!(
                j.get("source_authority").and_then(|v| v.as_str()),
                Some("canonical_only"),
                "{label}"
            );
            assert_eq!(
                j.get("authored_certified").and_then(|v| v.as_bool()),
                Some(false),
                "{label}"
            );
        }
    }

    let _ = fs::remove_dir_all(&tmp);
}
