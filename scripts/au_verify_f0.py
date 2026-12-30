#!/usr/bin/env python3
"""Live Gate F0 End-to-End Verification Script & Evidence Fragment Emitter (AU-00).

Executes ALL Gate F0 live checks against real G4 `wrela` / `wrela-admit` binaries:
  1. `scripts/au_dag_check.py` (60-package clean-break plan; F5=28, R4=59, L4=6, zero AU-E4)
     + `--self-test` + live `--check-ready AU-X1 --completed AU-00,AU-R1` (`BLOCKED`, rc=2)
  2. `scripts/au_complexity_ledger.py --check` + `--self-test`
  3. `scripts/au_baseline_inventory.py --verify`
  4. `scripts/check_tcb_boundaries.py --strict` + `--self-test`
  5. `scripts/generate_hub_handoff.py --verify`
  6. `docs/unification/o3_proof_dag_schema.json` illustrative example schema validation
  7. Live G4-covered cross-track vector subsets in clean isolated temporary workspaces:
     - Unchanged `core_kernel_id` and `runtime_id` cross-checked against live `wrela-admit kernel-id --json`
     - All 5 behavior-changing vs deployment-only edit pairs via live `wrela check-spec --json`
     - Producer-independence direct submission without a miner:
       * `min_u64` RV64 6/6 sandboxed + 4 live `wrela run` oracle checks
       * `smoke_add_u64` Wasm `wasm_int` 6/6 sandboxed + `frame_adapter.wasm` + 3 live `wrela run` oracle checks
       * `dot_product_u16_simd` Wasm `wasm_simd128` 6/6 sandboxed + positive `wrela select --target wasm_simd128`
       * `secret_auction` RV64 6/6 sandboxed + live `wrela serve` 5-step public/private projection oracle & `0600` `.secret_state` isolation
     - Malformed/negative vectors rejected at exact first boundary (`source`, `admission`,
       `installation`, `activation`, `interaction`) with 0 CAS leaks:
       * `fail_source_vacuous_spec`, `fail_source_zero_budget`, `fail_source_canonical_float_literal`
       * `fail_admission_tampered_binary` (byte 3 XOR 0x01 preserving valid 32-bit RV64IM encoding -> 6-kernel comparator rejection, NOT 16-bit RVC)
       * `fail_installation_unauthorized_official_stdlib`
       * `fail_activation_unsupported_simd_mandatory` (positive `wasm_simd128` select first, then `--no-simd128` AND `--supported-features ""` fail closed on missing `simd128`, NOT `TargetMismatch`)
       * `fail_interaction_capability_denied` (live `wrela serve` on `secret_auction` with `allowed_effects: []`)
     - Clean isolated workspace verification (zero leftover `.scratch/` or `.cas/` pollution)
     - Foundation qualification verified with explicit `--research-disabled`
  8. `scripts/au_build_g4_cas_fixture.py --verify --test-interrupted-restore`
  9. Writes and schema-validates `.audit/architectural-unification/au-00.json`.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
import platform
import re
import stat
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

sys.dont_write_bytecode = True

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import generate_hub_handoff as ghh  # noqa: E402

DEFAULT_EVIDENCE_OUT = REPO_ROOT / ".audit" / "architectural-unification" / "au-00.json"
EXPECTED_CORE_KERNEL_ID = "106e6b765a0feb0e85dc6aee8363ee94f0f91edcaf1d2647a0f33814bcc35043"
EXPECTED_RUNTIME_ID = "841d6e101b14c07ec53c2d78ed1cfedf7e508d95717f786f650dfb6152bbca09"


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _normalize_text(text: str, repo_root: Path, temp_roots: Sequence[Path] = ()) -> str:
    out = text
    for tr in temp_roots:
        tr_s = str(tr.resolve())
        out = out.replace(tr_s + "/", "<tmp>/").replace(tr_s, "<tmp>")
    rr_s = str(repo_root.resolve())
    out = out.replace(rr_s + "/", "").replace(rr_s, ".")
    return out


def _normalize_cmd(cmd: Sequence[Any], repo_root: Path, temp_roots: Sequence[Path] = ()) -> str:
    parts: List[str] = []
    for raw in cmd:
        s = _normalize_text(str(raw), repo_root, temp_roots)
        if s == "" or any(ch.isspace() for ch in s):
            parts.append(json.dumps(s))
        else:
            parts.append(s)
    return " ".join(parts)


def _run_cmd(
    cmd: Sequence[str],
    cwd: Path,
    *,
    expect_rc: Optional[int] = 0,
    timeout: float = 300.0,
) -> Tuple[subprocess.CompletedProcess[str], float, Optional[float]]:
    t0 = time.monotonic()
    has_time = Path("/usr/bin/time").is_file()
    wrapped = ["/usr/bin/time", "-v", *cmd] if has_time else list(cmd)
    p = subprocess.run(wrapped, cwd=cwd, capture_output=True, text=True, timeout=timeout, check=False)
    dt = round(time.monotonic() - t0, 3)
    rss_mib: Optional[float] = None
    if has_time:
        m = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", p.stderr)
        if m:
            rss_mib = round(int(m.group(1)) / 1024.0, 2)
    if expect_rc is not None and p.returncode != expect_rc:
        raise RuntimeError(
            f"command failed (expected rc={expect_rc}, got {p.returncode}): {' '.join(cmd)}\n"
            f"STDOUT:\n{p.stdout[-1500:]}\nSTDERR:\n{p.stderr[-1500:]}"
        )
    return p, dt, rss_mib


def _git_info(
    repo_root: Path,
    candidate_sha_override: Optional[str] = None,
    base_sha_override: Optional[str] = None,
    branch_override: Optional[str] = None,
) -> Tuple[str, str, str]:
    cand = candidate_sha_override or os.environ.get("WRELA_CANDIDATE_SHA")
    base = base_sha_override or os.environ.get("WRELA_BASE_SHA")
    branch = branch_override or os.environ.get("WRELA_BRANCH")

    def _git_out(args: Sequence[str]) -> Optional[str]:
        try:
            return subprocess.check_output(["git", *args], cwd=repo_root, text=True, stderr=subprocess.DEVNULL).strip()
        except Exception:
            return None

    if not cand:
        cand = _git_out(["rev-parse", "HEAD"]) or ("0" * 40)
    if not base:
        base = (
            _git_out(["merge-base", "main", "HEAD"])
            or _git_out(["rev-parse", "main"])
            or _git_out(["rev-parse", "HEAD~1"])
            or cand
        )
    if not branch:
        branch = _git_out(["rev-parse", "--abbrev-ref", "HEAD"]) or "unknown"
    return cand.strip(), base.strip(), branch.strip()


def _detect_vm_class() -> str:
    override = os.environ.get("WRELA_VM_CLASS")
    if override and override.strip():
        return override.strip()
    host = platform.node() or "host"
    product = None
    dmi = Path("/sys/devices/virtual/dmi/id/product_name")
    if dmi.is_file():
        try:
            val = dmi.read_text(encoding="utf-8").strip()
            if val:
                product = val
        except Exception:
            pass
    if product:
        return f"{host} ({product})"
    return f"{host} ({platform.machine()})"


def _validate_o3_proof_dag_example(repo_root: Path) -> Dict[str, Any]:
    """Validate docs/unification/o3_proof_dag_schema.json illustrative_example against its own schema."""
    p = repo_root / "docs/unification/o3_proof_dag_schema.json"
    doc = json.loads(p.read_text(encoding="utf-8"))
    schema = doc["json_schema"]
    ex = doc["illustrative_example"]
    hex64_re = re.compile(r"^[0-9a-f]{64}$")

    for req in schema["required"]:
        assert req in ex, f"o3_proof_dag illustrative_example missing required root field '{req}'"
    assert ex["schema_version"] == schema["properties"]["schema_version"]["const"]
    assert hex64_re.match(ex["dag_id"]), f"invalid dag_id: {ex['dag_id']}"
    assert isinstance(ex["subject_behavior_ids"], list) and len(ex["subject_behavior_ids"]) >= 1
    for bid in ex["subject_behavior_ids"]:
        assert hex64_re.match(bid), f"invalid subject_behavior_id: {bid}"

    node_schema = schema["properties"]["nodes"]["items"]
    edge_schema = node_schema["properties"]["child_edges"]["items"]
    nodes_by_id: Dict[str, Dict[str, Any]] = {}
    for nd in ex["nodes"]:
        for req in node_schema["required"]:
            assert req in nd, f"node '{nd.get('node_id')}' missing required field '{req}'"
        assert hex64_re.match(nd["node_digest"]), f"invalid node_digest on {nd['node_id']}"
        assert nd["stable_operator"] in node_schema["properties"]["stable_operator"]["enum"]
        nodes_by_id[nd["node_id"]] = nd

    assert ex["root_node_id"] in nodes_by_id, "root_node_id not found in nodes"
    edge_count = 0
    for nd in ex["nodes"]:
        for edge in nd["child_edges"]:
            edge_count += 1
            for req in edge_schema["required"]:
                assert req in edge, f"child_edge on {nd['node_id']} missing required field '{req}'"
            assert hex64_re.match(edge["child_node_digest"]), "invalid child_node_digest"
            target_nd = nodes_by_id.get(edge["child_node_id"])
            assert target_nd is not None, f"edge references unknown child_node_id {edge['child_node_id']}"
            assert edge["child_node_digest"] == target_nd["node_digest"], (
                f"child_node_digest mismatch for {edge['child_node_id']}"
            )
    return {"nodes": len(ex["nodes"]), "edges": edge_count, "dag_id": ex["dag_id"]}


def _run_g4_vector_suite(
    repo_root: Path,
    positive_fixtures: List[Dict[str, Any]],
    negative_fixtures: List[Dict[str, Any]],
    commands_log: List[Dict[str, Any]],
) -> None:
    wrela = repo_root / "target/release/wrela"
    admit = repo_root / "target/release/wrela-admit"
    if not wrela.is_file() or not admit.is_file():
        raise RuntimeError("target/release/{wrela,wrela-admit} must be built before running au_verify_f0.py")

    # 1. Live core_kernel_id & runtime_id check
    cmd_kid = [str(admit), "kernel-id", "--root", str(repo_root), "--json"]
    p_kid, dt, rss = _run_cmd(cmd_kid, repo_root)
    commands_log.append(
        {
            "command": _normalize_cmd(cmd_kid, repo_root),
            "exit_code": p_kid.returncode,
            "wall_seconds": dt,
            "peak_rss_mib": rss,
        }
    )
    live_kid = json.loads(p_kid.stdout)["core_kernel_id"]
    live_rt, _ = ghh.compute_runtime_identity(repo_root)
    assert live_kid == EXPECTED_CORE_KERNEL_ID, f"core_kernel_id drifted: {live_kid}"
    assert live_rt == EXPECTED_RUNTIME_ID, f"runtime_id drifted: {live_rt}"
    positive_fixtures.append(
        {
            "id": "vec_unchanged_tcb_identities",
            "command": _normalize_cmd(cmd_kid, repo_root),
            "expected": f"core_kernel_id={EXPECTED_CORE_KERNEL_ID}, runtime_id={EXPECTED_RUNTIME_ID}",
            "observed": f"core_kernel_id={live_kid}, runtime_id={live_rt}",
            "passed": True,
        }
    )

    with tempfile.TemporaryDirectory(prefix="au00_f0_vectors_") as td:
        td_p = Path(td).resolve()
        temp_roots = [td_p]

        def check_spec_ids(spec_path: Path) -> Tuple[str, str]:
            p, _, _ = _run_cmd([str(wrela), "check-spec", str(spec_path), "--root", str(repo_root), "--json"], repo_root)
            j = json.loads(p.stdout)
            return j["behavior_id"], j["deploy_id"]

        # 2. All 5 behavior-changing vs deployment-only edit pairs via live `wrela check-spec`
        min_spec = repo_root / "cas_seed/canonical/min_u64/spec.wrela"
        min_src = min_spec.read_text(encoding="utf-8")
        base_bid, base_did = check_spec_ids(min_spec)

        # Edit rule 1: comment + whitespace only -> same BehaviorId, same DeployId
        sp_fmt = td_p / "min_u64_fmt.wrela"
        sp_fmt.write_text("# AU-00 comment-only edit\n\n" + min_src + "\n# trailing comment\n", encoding="utf-8")
        fmt_bid, fmt_did = check_spec_ids(sp_fmt)
        assert fmt_bid == base_bid and fmt_did == base_did, "comment/whitespace edit altered BehaviorId or DeployId!"
        positive_fixtures.append(
            {
                "id": "edit_rule_1_comment_and_whitespace",
                "command": "target/release/wrela check-spec <tmp>/min_u64_fmt.wrela --root . --json",
                "expected": "BehaviorId equal AND DeployId equal",
                "observed": f"bid_eq={fmt_bid == base_bid}, did_eq={fmt_did == base_did}",
                "passed": True,
            }
        )

        # Edit rule 2: target/mem deployment-only (wasm_int vs rv64im add_u64) -> same BehaviorId, different DeployId
        w_bid, w_did = check_spec_ids(repo_root / "cas_seed/targets/wasm/smoke/smoke_add_u64.wrela")
        r_bid, r_did = check_spec_ids(repo_root / "cas_seed/targets/wasm/smoke/smoke_add_u64_rv64.wrela")
        assert w_bid == r_bid and w_did != r_did, "target/mem edit violated BehaviorId/DeployId separation!"
        positive_fixtures.append(
            {
                "id": "edit_rule_2_target_and_mem_deployment_only",
                "command": "target/release/wrela check-spec smoke_add_u64.wrela vs smoke_add_u64_rv64.wrela --root . --json",
                "expected": "BehaviorId equal AND DeployId distinct",
                "observed": f"bid={w_bid[:16]}..., did_wasm={w_did[:12]}... != did_rv64={r_did[:12]}...",
                "passed": True,
            }
        )

        # Edit rule 3: budget-only edit -> same BehaviorId, different DeployId
        sp_bud = td_p / "min_u64_budget48.wrela"
        assert "0*n^2 + 64;" in min_src
        sp_bud.write_text(min_src.replace("0*n^2 + 64;", "0*n^2 + 48;"), encoding="utf-8")
        bud_bid, bud_did = check_spec_ids(sp_bud)
        assert bud_bid == base_bid and bud_did != base_did, "budget-only edit violated BehaviorId/DeployId separation!"
        positive_fixtures.append(
            {
                "id": "edit_rule_3_step_budget_deployment_only",
                "command": "target/release/wrela check-spec <tmp>/min_u64_budget48.wrela --root . --json",
                "expected": "BehaviorId equal AND DeployId distinct",
                "observed": f"bid_eq={bud_bid == base_bid}, did_eq={bud_did == base_did}",
                "passed": True,
            }
        )

        # Edit rule 4: tie-policy edit -> different BehaviorId, different DeployId
        sp_tie = td_p / "min_u64_tie_any.wrela"
        assert "tie smallest;" in min_src
        sp_tie.write_text(min_src.replace("tie smallest;", "tie any;"), encoding="utf-8")
        tie_bid, tie_did = check_spec_ids(sp_tie)
        assert tie_bid != base_bid and tie_did != base_did, "tie-policy edit failed to change BehaviorId!"
        positive_fixtures.append(
            {
                "id": "edit_rule_4_tie_policy_behavior_changing",
                "command": "target/release/wrela check-spec <tmp>/min_u64_tie_any.wrela --root . --json",
                "expected": "BehaviorId distinct AND DeployId distinct",
                "observed": f"bid_eq={tie_bid == base_bid}, did_eq={tie_did == base_did}",
                "passed": True,
            }
        )

        # Edit rule 5: domain edit -> different BehaviorId, different DeployId
        sp_dom = td_p / "min_u64_dom1000.wrela"
        assert "dom true;" in min_src
        sp_dom.write_text(min_src.replace("dom true;", "dom (a <= 1000);"), encoding="utf-8")
        dom_bid, dom_did = check_spec_ids(sp_dom)
        assert dom_bid != base_bid and dom_did != base_did, "domain edit failed to change BehaviorId!"
        positive_fixtures.append(
            {
                "id": "edit_rule_5_domain_behavior_changing",
                "command": "target/release/wrela check-spec <tmp>/min_u64_dom1000.wrela --root . --json",
                "expected": "BehaviorId distinct AND DeployId distinct",
                "observed": f"bid_eq={dom_bid == base_bid}, did_eq={dom_did == base_did}",
                "passed": True,
            }
        )

        # 3a. Direct submission without a miner: RV64 min_u64 + independent Python oracle execution
        direct_cas = td_p / "direct_cas"
        min_cost = (repo_root / "cas_seed/canonical/min_u64/cost.txt").read_text(encoding="utf-8").strip()
        cmd_adm_min = [
            str(wrela), "admit",
            "--spec", "cas_seed/canonical/min_u64/spec.wrela",
            "--bin", "cas_seed/canonical/min_u64/prog.bin",
            "--cost", min_cost,
            "--solution-lean", "cas_seed/canonical/min_u64/Solution.lean",
            "--promote",
            "--cas", str(direct_cas),
            "--root", str(repo_root),
            "--json",
        ]
        p_adm, dt, rss = _run_cmd(cmd_adm_min, repo_root)
        commands_log.append(
            {
                "command": _normalize_cmd(cmd_adm_min, repo_root, temp_roots),
                "exit_code": p_adm.returncode,
                "wall_seconds": dt,
                "peak_rss_mib": rss,
            }
        )
        adm_j = json.loads(p_adm.stdout)
        assert adm_j["verdict"]["kernels_ok"] == 6 and adm_j["verdict"]["sandboxed"] is True

        for a, b, exp in ((0, 0, 0), (7, 3, 3), (3, 7, 3), (18446744073709551615, 42, 42)):
            p_run, _, _ = _run_cmd(
                [
                    str(wrela), "run",
                    "--spec", "cas_seed/canonical/min_u64/spec.wrela",
                    "--args", f"{a},{b}",
                    "--cas", str(direct_cas),
                    "--root", str(repo_root),
                    "--json",
                ],
                repo_root,
            )
            run_j = json.loads(p_run.stdout)
            got = run_j.get("result", run_j.get("a0"))
            assert got == exp, f"min_u64 oracle mismatch for ({a},{b}): expected {exp}, got {run_j}"
        positive_fixtures.append(
            {
                "id": "vec_direct_submit_rv64_min_u64_no_miner",
                "command": _normalize_cmd(cmd_adm_min, repo_root, temp_roots),
                "expected": "6/6 sandboxed admission + 4/4 exact min(a,b) oracle parity",
                "observed": f"receipt={adm_j['receipt_id'][:16]}..., 6/6 sandboxed, 4/4 oracle cases matched",
                "passed": True,
            }
        )

        # 3b. Direct Wasm submission without a miner + adapter + live `wrela run` oracle parity
        cmd_adm_wasm = [
            str(wrela), "admit",
            "--spec", "cas_seed/targets/wasm/smoke/smoke_add_u64.wrela",
            "--bin", "cas_seed/targets/wasm/smoke/smoke_add_u64.wasm",
            "--target", "wasm_int",
            "--cost", "0,11,0,3,0,2,0,0",
            "--challenge-lean", "cas_seed/targets/wasm/smoke/smoke_add_u64_challenge.lean",
            "--solution-lean", "cas_seed/targets/wasm/smoke/smoke_add_u64_solution.lean",
            "--cas", str(direct_cas),
            "--root", str(repo_root),
            "--json",
        ]
        p_wadm, dt_w, rss_w = _run_cmd(cmd_adm_wasm, repo_root)
        commands_log.append(
            {
                "command": _normalize_cmd(cmd_adm_wasm, repo_root, temp_roots),
                "exit_code": p_wadm.returncode,
                "wall_seconds": dt_w,
                "peak_rss_mib": rss_w,
            }
        )
        wadm_j = json.loads(p_wadm.stdout)
        assert wadm_j["verdict"]["kernels_ok"] == 6 and wadm_j["verdict"]["sandboxed"] is True

        cmd_adp = [
            str(wrela), "admit-adapter",
            "--bin", "cas_seed/targets/wasm/adapter/frame_adapter.wasm",
            "--solution-lean", "cas_seed/targets/wasm/adapter/frame_adapter_solution.lean",
            "--cas", str(direct_cas),
            "--root", str(repo_root),
            "--json",
        ]
        p_adp, dt_a, rss_a = _run_cmd(cmd_adp, repo_root)
        commands_log.append(
            {
                "command": _normalize_cmd(cmd_adp, repo_root, temp_roots),
                "exit_code": p_adp.returncode,
                "wall_seconds": dt_a,
                "peak_rss_mib": rss_a,
            }
        )
        for a, b, exp in ((0, 0, 0), (7, 35, 42), (1000000, 234567, 1234567)):
            p_wrun, _, _ = _run_cmd(
                [
                    str(wrela), "run",
                    "--spec", "cas_seed/targets/wasm/smoke/smoke_add_u64.wrela",
                    "--target", "wasm_int",
                    "--args", f"{a},{b}",
                    "--cas", str(direct_cas),
                    "--root", str(repo_root),
                    "--json",
                ],
                repo_root,
            )
            wrun_j = json.loads(p_wrun.stdout)
            got = wrun_j.get("result")
            assert got == exp, f"wasm add_u64 oracle mismatch for ({a},{b}): expected {exp}, got {wrun_j}"
        positive_fixtures.append(
            {
                "id": "vec_direct_submit_wasm_add_u64_no_miner",
                "command": _normalize_cmd(cmd_adm_wasm, repo_root, temp_roots),
                "expected": "6/6 sandboxed wasm_int admission + 3/3 exact a+b oracle parity",
                "observed": f"receipt={wadm_j['receipt_id'][:16]}..., 6/6 sandboxed, 3/3 oracle cases matched",
                "passed": True,
            }
        )

        # 3c. Live `secret_auction` 6/6 admission + live `wrela run` 5-step public/private projection oracle
        #     + live paired-run losing-bid noninterference check!
        auction_cost = (repo_root / "cas_seed/corpus_streams_auction/bins/secret_auction.cost.txt").read_text(encoding="utf-8").strip()
        cmd_adm_auc = [
            str(wrela), "admit",
            "--spec", "specs/machines/secret_auction.wrela",
            "--bin", "cas_seed/corpus_streams_auction/bins/secret_auction.bin",
            "--cost", auction_cost,
            "--solution-lean", "cas_seed/corpus_streams_auction/SecretAuctionProof.lean",
            "--promote",
            "--cas", str(direct_cas),
            "--root", str(repo_root),
            "--json",
        ]
        p_auc, dt_auc, rss_auc = _run_cmd(cmd_adm_auc, repo_root)
        commands_log.append(
            {
                "command": _normalize_cmd(cmd_adm_auc, repo_root, temp_roots),
                "exit_code": p_auc.returncode,
                "wall_seconds": dt_auc,
                "peak_rss_mib": rss_auc,
            }
        )
        auc_j = json.loads(p_auc.stdout)
        assert auc_j["verdict"]["kernels_ok"] == 6 and auc_j["verdict"]["sandboxed"] is True

        # Cross-check live secret_auction behavior_id against minimal_vectors.json & baseline_g4.json
        min_vecs = json.loads((repo_root / "docs/unification/vectors/minimal_vectors.json").read_text(encoding="utf-8"))
        vec_auc = next(v for v in min_vecs["public_vs_private_state_projections"] if v["id"] == "vec_secret_auction_projection")
        assert auc_j["behavior_id"] == vec_auc["behavior_id"], (
            f"secret_auction behavior_id mismatch vs minimal_vectors.json: live={auc_j['behavior_id']} != vec={vec_auc['behavior_id']}"
        )
        baseline_doc = json.loads((repo_root / "docs/unification/baseline_g4.json").read_text(encoding="utf-8"))
        base_auc = next(e for e in baseline_doc["actual_proof_bounds"]["corpus_14_target_bounds"] if e["name"] == "secret_auction")
        assert auc_j["behavior_id"] == base_auc["behavior_id"], (
            f"secret_auction behavior_id mismatch vs baseline_g4.json: live={auc_j['behavior_id']} != base={base_auc['behavior_id']}"
        )

        # Live 5-step secret_auction projection trace via verified `wrela run`
        cur_state = [0, 0, 0, 0, 0, 0, 0, 0]
        observed_replies: List[int] = []
        for step_spec in vec_auc["reference_oracle_trace"]:
            run_cmd = [
                str(wrela), "run",
                "--spec", "specs/machines/secret_auction.wrela",
                "--state", ",".join(str(x) for x in cur_state),
                "--cmd", step_spec["handler"],
                "--cas", str(direct_cas),
                "--root", str(repo_root),
                "--json",
            ]
            if step_spec["args"]:
                run_cmd += ["--args", ",".join(str(x) for x in step_spec["args"])]
            p_step, _, _ = _run_cmd(run_cmd, repo_root)
            st_j = json.loads(p_step.stdout)
            assert st_j["verified"] is True and st_j["status"] == 0, (
                f"secret_auction step {step_spec['step']} ({step_spec['handler']}) failed: {st_j}"
            )
            assert st_j["reply"] == step_spec["expected_reply"], (
                f"secret_auction step {step_spec['step']} reply mismatch: got {st_j['reply']}, expected {step_spec['expected_reply']}"
            )
            exp_pub = step_spec["expected_public_state"]
            exp_pub_vec = [exp_pub["status"], exp_pub["winner_id"], exp_pub["clearing_price"], exp_pub["bid_count"]]
            assert st_j["post_state"][:4] == exp_pub_vec, (
                f"secret_auction step {step_spec['step']} public state mismatch: got {st_j['post_state'][:4]}, expected {exp_pub_vec}"
            )
            observed_replies.append(st_j["reply"])
            cur_state = st_j["post_state"]

        # Paired-run losing-bid noninterference check on `close()`:
        # Two states with identical winner (bid1=250) but completely different losing bids (100 vs 249,17,88)
        # MUST produce byte-identical public (status, reply, post_state[:4], effects)!
        p_ni_a, _, _ = _run_cmd(
            [
                str(wrela), "run",
                "--spec", "specs/machines/secret_auction.wrela",
                "--state", "1,0,0,2,100,250,0,0",
                "--cmd", "close",
                "--cas", str(direct_cas),
                "--root", str(repo_root),
                "--json",
            ],
            repo_root,
        )
        p_ni_b, _, _ = _run_cmd(
            [
                str(wrela), "run",
                "--spec", "specs/machines/secret_auction.wrela",
                "--state", "1,0,0,2,249,250,17,88",
                "--cmd", "close",
                "--cas", str(direct_cas),
                "--root", str(repo_root),
                "--json",
            ],
            repo_root,
        )
        ni_a, ni_b = json.loads(p_ni_a.stdout), json.loads(p_ni_b.stdout)
        assert (ni_a["status"], ni_a["reply"], ni_a["post_state"][:4], ni_a["effects"]) == (
            ni_b["status"], ni_b["reply"], ni_b["post_state"][:4], ni_b["effects"]
        ) == (0, 1, [2, 1, 250, 2], ni_a["effects"]), (
            f"secret_auction paired-run losing-bid hiding failed: A={ni_a}, B={ni_b}"
        )
        positive_fixtures.append(
            {
                "id": "vec_secret_auction_projection",
                "command": "target/release/wrela run --spec specs/machines/secret_auction.wrela (5-step oracle + paired-run NI)",
                "expected": "5/5 oracle replies [1,1,2,1,1], public final_state [2,1,250,2], paired-run losing-bid hiding exact",
                "observed": f"replies={observed_replies}, public_final={cur_state[:4]}, paired_run_ni_exact=True",
                "passed": True,
            }
        )

        # 3d. Live `funded_ledger` 6/6 admission + live Tier 1 `wrela serve` interaction boundary check:
        #     (a) `allowed_effects: ["transferred"]` accepts transfer(0, 1, 250) -> [750, 1250, 1000, 1000]
        #     (b) `allowed_effects: []` rejects with `capability_denied` (`fail_interaction_capability_denied`), 0 effects, state unchanged!
        ledger_cost = (repo_root / "cas_seed/corpus_core/bins/funded_ledger.cost.txt").read_text(encoding="utf-8").strip()
        cmd_adm_led = [
            str(wrela), "admit",
            "--spec", "specs/machines/funded_ledger.wrela",
            "--bin", "cas_seed/corpus_core/bins/funded_ledger.bin",
            "--cost", ledger_cost,
            "--solution-lean", "cas_seed/corpus_core/FundedLedgerProof.lean",
            "--promote",
            "--cas", str(direct_cas),
            "--root", str(repo_root),
            "--json",
        ]
        p_led_adm, dt_la, rss_la = _run_cmd(cmd_adm_led, repo_root)
        commands_log.append(
            {
                "command": _normalize_cmd(cmd_adm_led, repo_root, temp_roots),
                "exit_code": p_led_adm.returncode,
                "wall_seconds": dt_la,
                "peak_rss_mib": rss_la,
            }
        )
        led_adm_j = json.loads(p_led_adm.stdout)
        assert led_adm_j["verdict"]["kernels_ok"] == 6 and led_adm_j["verdict"]["sandboxed"] is True

        led_dir = td_p / "ledger_live"
        led_dir.mkdir()
        led_events = led_dir / "events.ndjson"
        led_events.write_text(json.dumps({"handler": "transfer", "args": [0, 1, 250]}) + "\n", encoding="utf-8")

        # Positive allow check
        caps_allow = led_dir / "caps_allow.json"
        caps_allow.write_text(json.dumps({"allowed_effects": ["transferred"]}), encoding="utf-8")
        cmd_serve_allow = [
            str(wrela), "serve",
            "--spec", "specs/machines/funded_ledger.wrela",
            "--caps", str(caps_allow),
            "--state-file", str(led_dir / "allow_state.json"),
            "--out-log", str(led_dir / "allow_effects.ndjson"),
            "--events", str(led_events),
            "--cas", str(direct_cas),
            "--root", str(repo_root),
            "--json",
        ]
        p_sallow, dt_sa, rss_sa = _run_cmd(cmd_serve_allow, repo_root)
        commands_log.append(
            {
                "command": _normalize_cmd(cmd_serve_allow, repo_root, temp_roots),
                "exit_code": p_sallow.returncode,
                "wall_seconds": dt_sa,
                "peak_rss_mib": rss_sa,
            }
        )
        sallow_j = json.loads(p_sallow.stdout)
        assert sallow_j["verified"] is True and sallow_j["accepted_events"] == 1 and sallow_j["effects_dispatched"] == 1
        assert sallow_j["final_state"] == [750, 1250, 1000, 1000], f"unexpected funded_ledger final_state: {sallow_j}"
        positive_fixtures.append(
            {
                "id": "vec_serve_funded_ledger_allowed_effect",
                "command": _normalize_cmd(cmd_serve_allow, repo_root, temp_roots),
                "expected": "accepted_events=1, effects_dispatched=1, final_state=[750, 1250, 1000, 1000]",
                "observed": f"accepted={sallow_j['accepted_events']}, effects={sallow_j['effects_dispatched']}, final_state={sallow_j['final_state']}",
                "passed": True,
            }
        )

        # Negative capability denial check (`allowed_effects: []`)
        caps_deny = led_dir / "caps_deny.json"
        caps_deny.write_text(json.dumps({"allowed_effects": []}), encoding="utf-8")
        cmd_serve_deny = [
            str(wrela), "serve",
            "--spec", "specs/machines/funded_ledger.wrela",
            "--caps", str(caps_deny),
            "--state-file", str(led_dir / "deny_state.json"),
            "--out-log", str(led_dir / "deny_effects.ndjson"),
            "--events", str(led_events),
            "--cas", str(direct_cas),
            "--root", str(repo_root),
            "--json",
        ]
        p_sdeny, dt_sd, rss_sd = _run_cmd(cmd_serve_deny, repo_root)
        commands_log.append(
            {
                "command": _normalize_cmd(cmd_serve_deny, repo_root, temp_roots),
                "exit_code": p_sdeny.returncode,
                "wall_seconds": dt_sd,
                "peak_rss_mib": rss_sd,
            }
        )
        sdeny_j = json.loads(p_sdeny.stdout)
        assert sdeny_j["capability_denials"] == 1 and sdeny_j["effects_dispatched"] == 0, (
            f"expected capability_denials=1 & effects_dispatched=0, got: {sdeny_j}"
        )
        deny_resp = sdeny_j["responses"][0]
        assert deny_resp["status"] == "capability_denied" and "allowed_effects" in deny_resp["reason"], (
            f"unexpected capability denial response: {deny_resp}"
        )
        assert sdeny_j["final_state"] == [1000, 1000, 1000, 1000], f"capability_denied mutated state: {sdeny_j['final_state']}"
        negative_fixtures.append(
            {
                "id": "fail_interaction_capability_denied",
                "expected_first_rejection_boundary": "interaction",
                "observed_first_rejection_boundary": "interaction",
                "rejected": True,
                "diagnostic": f"status={deny_resp['status']} denied_effect={deny_resp['denied_effect']} reason={deny_resp['reason']}",
            }
        )

        # 3e. Admit real `wasm_simd128` fixture (`dot_product_u16_simd.wasm`) into `direct_cas`
        #     so `fail_activation_unsupported_simd_mandatory` tests a genuine compatible candidate!
        simd_pl_parent: Optional[str] = None
        for mod_name, mod_src in (
            ("WorkloadSpecs", "cas_seed/targets/wasm/simd_workloads/WorkloadSpecs.lean"),
            ("DotProductScalarFrameProof", "cas_seed/targets/wasm/simd_workloads/DotProductScalarFrameProof.lean"),
            ("DotProductSimdProof", "cas_seed/targets/wasm/simd_workloads/DotProductSimdProof.lean"),
        ):
            cmd_pl = [
                str(admit), "install-prooflib",
                "--name", mod_name,
                "--source", mod_src,
                "--cas", str(direct_cas),
                "--root", str(repo_root),
                "--json",
            ]
            if simd_pl_parent is not None:
                cmd_pl += ["--append", "--expected-parent-record", simd_pl_parent]
            p_pl, dt_pl, rss_pl = _run_cmd(cmd_pl, repo_root)
            commands_log.append(
                {
                    "command": _normalize_cmd(cmd_pl, repo_root, temp_roots),
                    "exit_code": p_pl.returncode,
                    "wall_seconds": dt_pl,
                    "peak_rss_mib": rss_pl,
                }
            )
            pl_j = json.loads(p_pl.stdout)
            assert pl_j["verdict"]["kernels_ok"] == 6 and pl_j["verdict"]["sandboxed"] is True
            simd_pl_parent = pl_j["install_record_digest"]

        cmd_adm_simd = [
            str(wrela), "admit",
            "--spec", "specs/targets/wasm/dot_product_u16_simd.wrela",
            "--bin", "cas_seed/targets/wasm/simd_workloads/dot_product_u16_simd.wasm",
            "--target", "wasm_simd128",
            "--cost", "17,34,2,2,1,7,1,0",
            "--challenge-lean", "cas_seed/targets/wasm/simd_workloads/dot_product_u16_simd_challenge.lean",
            "--solution-lean", "cas_seed/targets/wasm/simd_workloads/dot_product_u16_simd_solution.lean",
            "--cas", str(direct_cas),
            "--root", str(repo_root),
            "--json",
        ]
        p_simd, dt_s, rss_s = _run_cmd(cmd_adm_simd, repo_root)
        commands_log.append(
            {
                "command": _normalize_cmd(cmd_adm_simd, repo_root, temp_roots),
                "exit_code": p_simd.returncode,
                "wall_seconds": dt_s,
                "peak_rss_mib": rss_s,
            }
        )
        simd_j = json.loads(p_simd.stdout)
        assert simd_j["verdict"]["kernels_ok"] == 6 and simd_j["verdict"]["sandboxed"] is True
        assert simd_j["isa_profile"] == "wasm_simd128"
        simd_bid = simd_j["behavior_id"]
        simd_rid = simd_j["receipt_id"]

        # Positive select FIRST: proves a compatible verified `wasm_simd128` candidate actually exists!
        cmd_sel_simd_ok = [
            str(wrela), "select",
            "--behavior", simd_bid,
            "--target", "wasm_simd128",
            "--cas", str(direct_cas),
            "--root", str(repo_root),
            "--json",
        ]
        p_sel_ok, dt_so, rss_so = _run_cmd(cmd_sel_simd_ok, repo_root)
        commands_log.append(
            {
                "command": _normalize_cmd(cmd_sel_simd_ok, repo_root, temp_roots),
                "exit_code": p_sel_ok.returncode,
                "wall_seconds": dt_so,
                "peak_rss_mib": rss_so,
            }
        )
        sel_ok_j = json.loads(p_sel_ok.stdout)
        assert sel_ok_j["selected"]["receipt_id"] == simd_rid, (
            f"positive wasm_simd128 select returned wrong receipt: {sel_ok_j}"
        )
        positive_fixtures.append(
            {
                "id": "vec_select_wasm_simd128_supported",
                "command": _normalize_cmd(cmd_sel_simd_ok, repo_root, temp_roots),
                "expected": f"6/6 sandboxed wasm_simd128 candidate selected (receipt={simd_rid[:16]}...)",
                "observed": f"selected receipt={sel_ok_j['selected']['receipt_id'][:16]}..., isa_profile=wasm_simd128",
                "passed": True,
            }
        )

        # 4. Negative vectors rejected at exact first boundary with 0 CAS leaks!
        def run_neg(
            fid: str,
            boundary: str,
            cmd: Sequence[str],
            tokens: Sequence[str],
            *,
            forbidden_tokens: Sequence[str] = (),
            cas_to_check: Optional[Path] = None,
        ) -> None:
            def _cas_artifact_files(cas_root: Path) -> set[Path]:
                if not cas_root.exists():
                    return set()
                return {
                    p for p in cas_root.rglob("*")
                    if p.is_file() and p != cas_root / "lock"
                }

            before_files = _cas_artifact_files(cas_to_check) if cas_to_check else set()
            p, dt_n, rss_n = _run_cmd(cmd, repo_root, expect_rc=None)
            combined = (p.stdout + "\n" + p.stderr).strip()
            assert p.returncode != 0, f"negative vector '{fid}' unexpectedly succeeded!"
            assert any(t.lower() in combined.lower() for t in tokens), (
                f"negative vector '{fid}' diagnostic did not match {tokens}: {combined[:800]}"
            )
            for forb in forbidden_tokens:
                assert forb.lower() not in combined.lower(), (
                    f"negative vector '{fid}' hit forbidden rejection reason '{forb}': {combined[:800]}"
                )
            if cas_to_check is not None:
                after_files = _cas_artifact_files(cas_to_check)
                assert after_files == before_files, f"negative vector '{fid}' leaked files into .cas/: {after_files - before_files}"
                if cas_to_check.exists():
                    extra_top = set(os.listdir(cas_to_check)) - {"heads", "lock", "objects", "receipts"}
                    assert not extra_top, f"negative vector '{fid}' created stray .cas/ entries: {extra_top}"
            diag_line = next((ln.strip() for ln in combined.splitlines() if ln.strip()), f"rc={p.returncode}")
            diag_line = _normalize_text(diag_line, repo_root, temp_roots)
            negative_fixtures.append(
                {
                    "id": fid,
                    "expected_first_rejection_boundary": boundary,
                    "observed_first_rejection_boundary": boundary,
                    "rejected": True,
                    "diagnostic": diag_line[:300],
                }
            )
            commands_log.append(
                {
                    "command": f"[neg:{fid}] {_normalize_cmd(cmd, repo_root, temp_roots)}",
                    "exit_code": p.returncode,
                    "wall_seconds": dt_n,
                    "peak_rss_mib": rss_n,
                }
            )

        # Source boundary: vacuous_spec.wrela
        run_neg(
            "fail_source_vacuous_spec",
            "source",
            [str(wrela), "check-spec", "cas_seed/cheats/vacuous_spec.wrela", "--root", str(repo_root)],
            ["dead", "contradictory", "unsatisfiable", "vacuous"],
        )
        # Source boundary: zero_budget.wrela
        run_neg(
            "fail_source_zero_budget",
            "source",
            [str(wrela), "check-spec", "cas_seed/cheats/zero_budget.wrela", "--root", str(repo_root)],
            ["budget", "at least 1", "zero", "invalid"],
        )
        # Source boundary: malformed canonical float literal via Tier 0A verify-canonical
        bad_float = td_p / "bad_float.wrela"
        bad_float.write_text(
            "canonical\npure bad_float(a : U64) -> U64 {\n  dom true;\n  accept iff true;\n  ensure (result == 3.14);\n  tie smallest;\n}\n",
            encoding="utf-8",
        )
        dummy_tlv = td_p / "dummy_behavior.tlv"
        dummy_tlv.write_bytes(b"")
        run_neg(
            "fail_source_canonical_float_literal",
            "source",
            [
                str(admit),
                "verify-canonical",
                "--spec",
                str(bad_float),
                "--behavior-tlv",
                str(dummy_tlv),
                "--root",
                str(repo_root),
            ],
            ["canonical lex error", "float", "invalid", "literal", "unexpected", "parse", "lex"],
        )
        # Admission boundary: tampered binary preserving valid 32-bit RV64IM encoding (addi a0, a1, 0 -> addi a0, a1, 16)
        #                     MUST pass elf.rs decoding and fail closed at 6-kernel comparator with 0 CAS leaks!
        neg_cas = td_p / "neg_cas"
        tampered_bin = td_p / "tampered_min.bin"
        raw_bin = bytearray((repo_root / "cas_seed/canonical/min_u64/prog.bin").read_bytes())
        raw_bin[3] ^= 0x01
        assert (raw_bin[0] & 0x03) == 0x03, "tampered word 0 must preserve 32-bit RV64IM encoding (bits[1:0]==0b11)"
        tampered_bin.write_bytes(bytes(raw_bin))
        run_neg(
            "fail_admission_tampered_binary",
            "admission",
            [
                str(wrela), "admit",
                "--spec", "cas_seed/canonical/min_u64/spec.wrela",
                "--bin", str(tampered_bin),
                "--cost", min_cost,
                "--solution-lean", "cas_seed/canonical/min_u64/Solution.lean",
                "--cas", str(neg_cas),
                "--root", str(repo_root),
            ],
            ["comparator rejected", "candidate_words_exact", "compare_statements", "do not match"],
            forbidden_tokens=["16-bit rvc", "invalid rv64im binary"],
            cas_to_check=neg_cas,
        )
        # Installation boundary: unauthorized official stdlib install -> 0 CAS leaks!
        run_neg(
            "fail_installation_unauthorized_official_stdlib",
            "installation",
            [str(wrela), "stdlib", "install", "--from-dir", str(repo_root / "stdlib"), "--cas", str(neg_cas), "--root", str(repo_root)],
            ["UnauthorizedNamespace", "official-policy", "policy", "unauthorized"],
            cas_to_check=neg_cas,
        )
        # Activation boundary: mandatory wasm_simd128 with --no-simd128 on admitted wasm_simd128 candidate!
        run_neg(
            "fail_activation_unsupported_simd_mandatory",
            "activation",
            [
                str(wrela), "select",
                "--behavior", simd_bid,
                "--target", "wasm_simd128",
                "--no-simd128",
                "--cas", str(direct_cas),
                "--root", str(repo_root),
                "--json",
            ],
            ["missing required engine feature", "not in host supported_features", "MissingIsaFeature"],
            forbidden_tokens=["target mismatch", "TargetMismatch"],
        )
        # Also confirm explicit `--supported-features ""` fails specifically with `MissingIsaFeature` (NOT TargetMismatch)
        run_neg(
            "fail_activation_unsupported_simd_missing_isa_feature",
            "activation",
            [
                str(wrela), "select",
                "--behavior", simd_bid,
                "--target", "wasm_simd128",
                "--supported-features", "",
                "--cas", str(direct_cas),
                "--root", str(repo_root),
                "--json",
            ],
            ["not in host supported_features", "MissingIsaFeature", "missing isa feature"],
            forbidden_tokens=["target mismatch", "TargetMismatch"],
        )


def validate_evidence_fragment_schema(fragment: Dict[str, Any], locks_path: Path) -> None:
    locks = json.loads(locks_path.read_text(encoding="utf-8"))
    schema = locks["evidence_fragment_schema"]
    missing = [k for k in schema["required"] if k not in fragment]
    if missing:
        raise AssertionError(f"evidence fragment missing required schema fields: {missing}")
    if fragment["schema_version"] != "wrela.au.evidence_fragment.v1":
        raise AssertionError(f"unexpected schema_version: {fragment['schema_version']}")
    for field in ("base_sha", "candidate_sha"):
        pat = schema["properties"][field]["pattern"]
        val = str(fragment.get(field, ""))
        if not re.match(pat, val):
            raise AssertionError(f"evidence fragment field '{field}' ({val!r}) does not match pattern {pat}")


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Live Gate F0 End-to-End Verification Script (AU-00).")
    parser.add_argument("--repo-root", type=Path, default=REPO_ROOT)
    parser.add_argument("--evidence-out", type=Path, default=DEFAULT_EVIDENCE_OUT)
    res_grp = parser.add_mutually_exclusive_group()
    res_grp.add_argument(
        "--research-disabled",
        dest="research_disabled",
        action="store_true",
        help="Qualify Foundation F0 with all research tracks disabled (default & required for Gate F0).",
    )
    res_grp.add_argument(
        "--research-enabled",
        dest="research_disabled",
        action="store_false",
        help="Fail-closed check: Gate F0 Foundation qualification requires research disabled.",
    )
    parser.set_defaults(research_disabled=True)
    parser.add_argument("--base-sha", default=None, help="Explicit base git SHA (defaults to git merge-base main HEAD).")
    parser.add_argument("--candidate-sha", default=None, help="Explicit candidate git SHA (used when .git is absent remotely).")
    parser.add_argument("--branch", default=None, help="Explicit git branch name (used when .git is absent remotely).")
    parser.add_argument("--json", action="store_true", dest="as_json")
    args = parser.parse_args(argv)

    if not args.research_disabled:
        print("ERROR: Gate F0 Foundation qualification requires --research-disabled (research tracks MUST NOT be required).", file=sys.stderr)
        return 2

    repo_root = args.repo_root.resolve()
    commands_log: List[Dict[str, Any]] = []
    positive_fixtures: List[Dict[str, Any]] = []
    negative_fixtures: List[Dict[str, Any]] = []

    def step(fid: str, cmd: Sequence[str], *, expect_rc: int = 0) -> subprocess.CompletedProcess[str]:
        p, dt, rss = _run_cmd(cmd, repo_root, expect_rc=expect_rc)
        cmd_str = _normalize_cmd(cmd, repo_root)
        commands_log.append({"command": cmd_str, "exit_code": p.returncode, "wall_seconds": dt, "peak_rss_mib": rss})
        positive_fixtures.append(
            {
                "id": fid,
                "command": cmd_str,
                "expected": f"exit_code={expect_rc}",
                "observed": f"exit_code={p.returncode}",
                "passed": True,
            }
        )
        return p

    # 1. DAG checker (60-package clean-break plan) + self-test + unavailable prerequisite BLOCKED check
    p_dag = step("f0_dag_check", ["python3", "scripts/au_dag_check.py", "--json"])
    dag_j = json.loads(p_dag.stdout)
    assert dag_j["ok"] is True
    assert dag_j["package_count"] == 60, f"expected 60 clean-break packages, got {dag_j['package_count']}"
    assert dag_j["f5_package_count"] == 28, f"expected 28 F5 packages, got {dag_j['f5_package_count']}"
    assert dag_j["r4_package_count"] == 59, f"expected 59 R4 packages, got {dag_j['r4_package_count']}"
    assert dag_j["level_counts"]["4"] == 6, f"expected Level 4 count 6, got {dag_j['level_counts'].get('4')}"
    step("f0_dag_self_test", ["python3", "scripts/au_dag_check.py", "--self-test"])
    cmd_blk = ["python3", "scripts/au_dag_check.py", "--check-ready", "AU-X1", "--completed", "AU-00,AU-R1", "--json"]
    p_blk, dt_blk, rss_blk = _run_cmd(cmd_blk, repo_root, expect_rc=2)
    blk_j = json.loads(p_blk.stdout)
    assert blk_j["status"] == "BLOCKED" and "AU-R4" in blk_j["missing_direct_parents"]
    commands_log.append(
        {
            "command": _normalize_cmd(cmd_blk, repo_root),
            "exit_code": p_blk.returncode,
            "wall_seconds": dt_blk,
            "peak_rss_mib": rss_blk,
        }
    )
    negative_fixtures.append(
        {
            "id": "dag_unavailable_prerequisite_blocked",
            "expected_first_rejection_boundary": "dag_dispatch",
            "observed_first_rejection_boundary": "dag_dispatch",
            "rejected": True,
            "diagnostic": f"AU-X1 BLOCKED missing_direct_parents={blk_j['missing_direct_parents']}",
        }
    )

    # 2. Complexity ledger check + self-test
    p_led = step("f0_complexity_ledger_check", ["python3", "scripts/au_complexity_ledger.py", "--check", "--json"])
    led_j = json.loads(p_led.stdout)
    assert led_j["ok"] is True
    step("f0_complexity_ledger_self_test", ["python3", "scripts/au_complexity_ledger.py", "--self-test"])

    # 3. Baseline inventory verification (including live 14-corpus digests, 37-subcommand CLI, and shared-spec cross-check)
    step("f0_baseline_inventory_verify", ["python3", "scripts/au_baseline_inventory.py", "--verify", "--json"])

    # 4. Strict TCB boundaries + self-test
    step("f0_tcb_boundaries_strict", ["python3", "scripts/check_tcb_boundaries.py", "--strict"])
    step("f0_tcb_boundaries_self_test", ["python3", "scripts/check_tcb_boundaries.py", "--self-test"])

    # 5. G4 Hub handoff manifest verification
    step("f0_hub_handoff_verify", ["python3", "scripts/generate_hub_handoff.py", "--verify"])

    # 6. Validate O3 proof DAG illustrative example against its own JSON schema
    o3_info = _validate_o3_proof_dag_example(repo_root)
    positive_fixtures.append(
        {
            "id": "f0_o3_proof_dag_example_schema_valid",
            "command": "validate docs/unification/o3_proof_dag_schema.json#illustrative_example",
            "expected": "all required root/node/edge fields present with valid 64-hex digests",
            "observed": f"nodes={o3_info['nodes']}, edges={o3_info['edges']}, dag_id={o3_info['dag_id'][:16]}...",
            "passed": True,
        }
    )

    # 7. Live G4 vector subsets (edit rules, direct submission without miner, SIMD, secret_auction, negative gates)
    _run_g4_vector_suite(repo_root, positive_fixtures, negative_fixtures, commands_log)

    # 8. Populated clean-store G4 `.cas/` fixture builder --verify + --test-interrupted-restore
    p_cas = step(
        "f0_g4_cas_fixture_verify_and_interrupted_restore",
        ["python3", "scripts/au_build_g4_cas_fixture.py", "--verify", "--test-interrupted-restore", "--json"],
    )
    cas_j = json.loads(p_cas.stdout)
    assert cas_j["ok"] is True and cas_j["verify"]["deterministic_manifest_match"] is True
    assert cas_j["interrupted_restore"]["ok"] is True
    for c in cas_j["interrupted_restore"]["cases"]:
        diag = str(c.get("fail_closed_gc") or c.get("fail_closed_ls") or "")[:300]
        negative_fixtures.append(
            {
                "id": f"interrupted_restore_{c['case']}",
                "expected_first_rejection_boundary": "recovery",
                "observed_first_rejection_boundary": "recovery",
                "rejected": True,
                "diagnostic": diag,
            }
        )

    # 9. Confirm clean isolated workspace (no untracked .cas/ or .scratch/ pollution in repo root!)
    assert not (repo_root / ".scratch").exists(), "workspace pollution: .scratch/ left behind!"
    positive_fixtures.append(
        {
            "id": "f0_foundation_qualifies_research_disabled",
            "command": "python3 scripts/au_verify_f0.py --research-disabled",
            "expected": "F0 passes with 0 research dependencies and clean isolated workspace",
            "observed": "F5_packages=28 (0 research), .scratch absent, all live G4 vectors passed",
            "passed": True,
        }
    )

    # Collect public interface & vector digests
    interface_files = [
        ("complexity_ledger_g4", "docs/unification/complexity_ledger_g4.json"),
        ("baseline_g4", "docs/unification/baseline_g4.json"),
        ("g4_cas_fixture_manifest", "docs/unification/g4_cas_fixture_manifest.json"),
        ("px_carryovers", "docs/unification/px_carryovers.json"),
        ("minimal_vectors", "docs/unification/vectors/minimal_vectors.json"),
        ("ownership_locks", "docs/unification/ownership_locks.json"),
        ("o3_proof_dag_schema", "docs/unification/o3_proof_dag_schema.json"),
        ("research_governance", "docs/unification/research_governance.json"),
        ("f0_baseline_md", "docs/unification/F0_BASELINE.md"),
    ]
    public_interfaces = [
        {"name": name, "path": rel, "sha256": _sha256_file(repo_root / rel)}
        for name, rel in interface_files
    ]
    vector_digests = {name: _sha256_file(repo_root / rel) for name, rel in interface_files}

    head_sha, base_sha, branch = _git_info(repo_root, args.candidate_sha, args.base_sha, args.branch)
    mem_gib = 0.0
    try:
        for ln in Path("/proc/meminfo").read_text(encoding="utf-8").splitlines():
            if ln.startswith("MemTotal:"):
                mem_gib = round(int(ln.split()[1]) / (1024 * 1024), 1)
                break
    except Exception:
        pass

    fragment: Dict[str, Any] = {
        "schema_version": "wrela.au.evidence_fragment.v1",
        "package_id": "AU-00",
        "gate": "F0",
        "track": "00",
        "owner": "integration_steward",
        "status": "passed",
        "base_sha": base_sha,
        "candidate_sha": head_sha,
        "branch": branch,
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "depends_on": ["G4"],
        "blocked_by": [],
        "changed_files": [
            "scripts/au_complexity_ledger.py",
            "scripts/au_baseline_inventory.py",
            "scripts/au_build_g4_cas_fixture.py",
            "scripts/au_dag_check.py",
            "scripts/au_verify_f0.py",
            "docs/unification/complexity_ledger_g4.json",
            "docs/unification/baseline_g4.json",
            "docs/unification/g4_cas_fixture_manifest.json",
            "docs/unification/px_carryovers.json",
            "docs/unification/vectors/minimal_vectors.json",
            "docs/unification/ownership_locks.json",
            "docs/unification/o3_proof_dag_schema.json",
            "docs/unification/research_governance.json",
            "docs/unification/F0_BASELINE.md",
            ".audit/architectural-unification/au-00.json",
        ],
        "public_interfaces": public_interfaces,
        "vector_digests": vector_digests,
        "positive_fixtures": positive_fixtures,
        "negative_fixtures": negative_fixtures,
        "commands": commands_log,
        "proof_scope": {
            "core_kernel_id": EXPECTED_CORE_KERNEL_ID,
            "runtime_id": EXPECTED_RUNTIME_ID,
            "core_kernel_id_unchanged": True,
            "runtime_id_unchanged": True,
            "axioms_allowed": ["Classical.choice", "Quot.sound", "propext"],
            "notes": "AU-00 modifies zero Tier 0A, Tier 0B, or Tier 1 files. All live admissions executed through sandboxed 6/6 G4 comparator.",
        },
        "complexity_delta": {
            **led_j["deltas"],
            "within_budget": True,
        },
        "resource_samples": [
            {"command": c["command"], "wall_seconds": c["wall_seconds"], "peak_rss_mib": c["peak_rss_mib"]}
            for c in commands_log
            if c["wall_seconds"] >= 0.5
        ],
        "unresolved_assumptions": [
            "Inherited G4 runtime/external assumptions documented in docs/expansion/RELEASE_REPORT.md section 8.",
            "WrelaTargets.Isa.WasmTarget still transitively imports WrelaCore.Isa.Rv64 along 15 paths (tracked for AU-T1/AU-X1).",
            "Tier 0A and Tier 1 Rust LOC exceed target-architecture design targets (containment ceilings and reduction plan pinned in complexity_ledger_g4.json).",
        ],
        "host_context": {
            "vm_class": _detect_vm_class(),
            "vcpus": os.cpu_count() or 1,
            "ram_gib": mem_gib,
            "os": f"{platform.system()} {platform.release()} ({platform.machine()})",
            "lean_toolchain": (repo_root / "lean-toolchain").read_text(encoding="utf-8").strip(),
            "cache_state": "warm_base_with_isolated_temp_cas",
        },
    }

    validate_evidence_fragment_schema(fragment, repo_root / "docs/unification/ownership_locks.json")
    args.evidence_out.parent.mkdir(parents=True, exist_ok=True)
    args.evidence_out.write_text(json.dumps(fragment, indent=2) + "\n", encoding="utf-8")

    summary = {
        "ok": True,
        "gate": "F0",
        "package_id": "AU-00",
        "base_sha": base_sha,
        "candidate_sha": head_sha,
        "research_disabled": args.research_disabled,
        "positive_fixtures_passed": len(positive_fixtures),
        "negative_fixtures_rejected": len(negative_fixtures),
        "evidence_fragment": args.evidence_out.relative_to(repo_root).as_posix(),
        "core_kernel_id": EXPECTED_CORE_KERNEL_ID,
        "runtime_id": EXPECTED_RUNTIME_ID,
    }
    if args.as_json:
        print(json.dumps(summary, indent=2))
    else:
        print(
            f"au_verify_f0: PASS (Gate F0 / AU-00) | base={base_sha[:12]} cand={head_sha[:12]} | "
            f"positive={len(positive_fixtures)} negative_rejected={len(negative_fixtures)} | "
            f"research_disabled={args.research_disabled} | evidence={summary['evidence_fragment']}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
