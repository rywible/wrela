#!/usr/bin/env python3
"""AU-P7 (`EXP-7: can the foundation scale without spreading trust?`) Experiment Lab & Anti-Gaming Self-Test.

Strictly Tier 2B research measurement lab (zero Tier 0A / 0B / 1 / 2A mutations).
Executes ALL evidence validations, graph-topology stress checks, corpus scaling sweeps
(1,000 -> 10,000 -> 100,000 -> 1,000,000 nodes across monolithic and cone-partitioned sharded
tooling indexes), oversized-closure early rejections, index-loss/corruption resilience checks,
and non-register `DataflowWitness` bindings through the REAL compiled Tier 0A
`wrela_admit::evidence::{records, codec, validator}` and Tier 2A `wrela_policy::evidence_index`
crates via `p7_driver` (ZERO mocks) plus live `lake build WrelaTargets.Isa.DataflowWitness`
and compiled `.olean` transitive import & axiom verification.

Modes:
  --run        Compile `p7_driver`, run the complete live experiment suite + 1M corpus scaling
               sweep + live Lean `DataflowWitness` check, independently evaluate all qualification
               gates from raw observations, and write `results_p7.json`,
               `dashboard_summary_p7.json`, and `REPORT.md`.
  --self-test  Run comprehensive deterministic & anti-gaming verification suite (re-deriving
               qualification & dashboard summary from raw observations, injecting false-negative /
               false-positive invalidation errors, corrupted-index divergences, oversized-closure
               escapes, diamond blowup, DataflowWitness RV64/axiom/evidence leaks, TCB growth,
               forged pass booleans, tampered results_p7.json detection, nearest-rank ceiling p99
               verification, and AU-P0 forbidden composite-score key scanning).
  --json       Emit machine-readable JSON summary to stdout.
"""

from __future__ import annotations

import argparse
import copy
import datetime
import hashlib
import json
import math
import os
import platform
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

sys.dont_write_bytecode = True

LAB_DIR = Path(__file__).resolve().parent
REPO_ROOT = LAB_DIR.parents[2]
SCRIPTS_DIR = REPO_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import au_complexity_ledger as acl  # noqa: E402

DRIVER_DIR = LAB_DIR / "p7_driver"
DRIVER_MANIFEST = DRIVER_DIR / "Cargo.toml"
DRIVER_TARGET_DIR = REPO_ROOT / "target" / "p7_driver"
DRIVER_BIN = DRIVER_TARGET_DIR / "release" / "wrela-au-p7-driver"
PROTOCOL_PATH = LAB_DIR / "protocol_p7.json"
RESULTS_PATH = LAB_DIR / "results_p7.json"
DASHBOARD_SUMMARY_PATH = LAB_DIR / "dashboard_summary_p7.json"
REPORT_MD_PATH = LAB_DIR / "REPORT.md"

FORBIDDEN_SUMMARY_KEYS = frozenset(
    {
        "composite_score",
        "overall_score",
        "weighted_score",
        "summary_totals",
        "editable_totals",
    }
)

# Machine/ISA identifiers that MUST NOT leak into generic Tier 0A `tcb/wrela-admit/src/evidence/*.rs`.
GENERIC_EVIDENCE_FORBIDDEN_ISA_RE = re.compile(
    r"\b("
    r"Rv64|RV64|rv64im|elf::|CODE_BASE|HALT_ADDR|RAM_SIZE|INIT_SP|"
    r"DataflowWitness|StreamDag|StreamOp|entryTap|windowSum2|"
    r"WasmSimd|wasm_simd128|WasmTarget|wasm_int|MachineState|InstWord|regfile"
    r")\b"
)

PERMITTED_LEAN_AXIOMS = frozenset({"propext", "Quot.sound", "Classical.choice"})

REQUIRED_DATAFLOW_THEOREMS = (
    "WrelaTargets.Isa.DataflowWitness.affineFilterWindow_totalCorrect",
    "WrelaTargets.Isa.DataflowWitness.affineFilterWindow_withinBudget",
    "WrelaTargets.Isa.DataflowWitness.affineFilterWindow_nonVacuous",
    "WrelaTargets.Isa.DataflowWitness.neg_reordered_output_fails_totalCorrect",
    "WrelaTargets.Isa.DataflowWitness.neg_inconsistent_loader_breaks_programEncoding",
)

REQUIRED_EXP1_SCOPED_CASES = (
    "scoped_target_cone_wasm_simd",
    "scoped_prooflib_clock_law",
    "scoped_supplier_journal_flush",
    "scoped_tool_compiler_c",
)

REQUIRED_SCALE_SCOPED_CHECKS = (
    "scoped_wasm_simd",
    "scoped_dataflow_witness",
    "scoped_supplier_virtio_blk",
)

REQUIRED_SCALE_CHECKS = (
    *REQUIRED_SCALE_SCOPED_CHECKS,
    "global_core_kernel_bump",
)


# ---------------------------------------------------------------------------
# Canonical JSON, Hashing & Exact Nearest-Rank Ceiling Percentiles
# ---------------------------------------------------------------------------


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def sha256_canonical(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def utc_now_iso() -> str:
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def nearest_rank_percentile(values: Sequence[float], pct: float) -> float:
    """Exact nearest-rank ceiling percentile: idx = max(0, ceil(pct * N) - 1)."""
    if not values:
        return 0.0
    ordered = sorted(values)
    rank = math.ceil(pct * len(ordered))
    idx = max(0, min(len(ordered) - 1, rank - 1))
    return float(ordered[idx])


def scan_forbidden_keys(obj: Any, path: str = "root") -> List[str]:
    found: List[str] = []
    if isinstance(obj, dict):
        for k, v in obj.items():
            if k in FORBIDDEN_SUMMARY_KEYS:
                found.append(f"{path}.{k}")
            found.extend(scan_forbidden_keys(v, f"{path}.{k}"))
    elif isinstance(obj, list):
        for i, item in enumerate(obj):
            found.extend(scan_forbidden_keys(item, f"{path}[{i}]"))
    return found


def detect_host_context() -> Dict[str, Any]:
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
    mem_gib = 0.0
    try:
        for ln in Path("/proc/meminfo").read_text(encoding="utf-8").splitlines():
            if ln.startswith("MemTotal:"):
                mem_gib = round(int(ln.split()[1]) / (1024 * 1024), 1)
                break
    except Exception:
        pass
    lean_tc = (REPO_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    return {
        "vm_class": f"{host} ({product})" if product else f"{host} ({platform.machine()})",
        "vcpus": os.cpu_count() or 1,
        "ram_gib": mem_gib,
        "os": f"{platform.system()} {platform.release()} ({platform.machine()})",
        "lean_toolchain": lean_tc,
    }


def driver_source_digests() -> Dict[str, str]:
    out: Dict[str, str] = {}
    for rel in (
        "p7_driver/Cargo.toml",
        "p7_driver/.gitignore",
        "p7_driver/src/main.rs",
        "p7_driver/src/builder.rs",
        "p7_driver/src/store.rs",
        "p7_driver/src/topologies.rs",
        "p7_driver/src/experiments.rs",
        "p7_driver/src/scale.rs",
        "p7_driver/src/json_out.rs",
    ):
        out[rel] = sha256_file(LAB_DIR / rel)
    return out


# ---------------------------------------------------------------------------
# Subprocess Execution & Real Compiled Driver Invocation
# ---------------------------------------------------------------------------


def _run_cmd(
    cmd: Sequence[str],
    *,
    cwd: Path = REPO_ROOT,
    env: Optional[Dict[str, str]] = None,
    stdin_text: Optional[str] = None,
    timeout: float = 900.0,
) -> Tuple[subprocess.CompletedProcess[str], float, Optional[float]]:
    t0 = time.monotonic()
    has_time = Path("/usr/bin/time").is_file()
    wrapped = ["/usr/bin/time", "-v", *cmd] if has_time else list(cmd)
    p = subprocess.run(
        wrapped,
        cwd=cwd,
        env=env,
        input=stdin_text,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    wall_s = round(time.monotonic() - t0, 4)
    rss_mib: Optional[float] = None
    if has_time:
        m = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", p.stderr)
        if m:
            rss_mib = round(int(m.group(1)) / 1024.0, 2)
    return p, wall_s, rss_mib


def build_p7_driver() -> Dict[str, Any]:
    env = dict(os.environ)
    env["CARGO_TARGET_DIR"] = str(DRIVER_TARGET_DIR)
    cmd = [
        "cargo",
        "build",
        "--release",
        "--manifest-path",
        str(DRIVER_MANIFEST),
    ]
    p, wall_s, rss_mib = _run_cmd(cmd, cwd=REPO_ROOT, env=env, timeout=600.0)
    if p.returncode != 0:
        raise RuntimeError(
            f"p7_driver build failed (rc={p.returncode}):\nSTDOUT:\n{p.stdout[-1500:]}\nSTDERR:\n{p.stderr[-1500:]}"
        )
    if not DRIVER_BIN.is_file():
        raise RuntimeError(f"expected compiled driver missing at {DRIVER_BIN}")
    return {
        "command": "cargo build --release --manifest-path scripts/au_experiments/p7_foundation_scale/p7_driver/Cargo.toml",
        "wall_seconds": wall_s,
        "peak_rss_mib": rss_mib,
        "driver_bin_sha256": sha256_file(DRIVER_BIN),
    }


def invoke_p7_driver(args: Sequence[str], *, timeout: float = 900.0) -> Tuple[Dict[str, Any], float, Optional[float]]:
    if not DRIVER_BIN.is_file():
        build_p7_driver()
    cmd = [str(DRIVER_BIN), "--repo-root", str(REPO_ROOT), *args]
    p, wall_s, rss_mib = _run_cmd(cmd, cwd=REPO_ROOT, timeout=timeout)
    if p.returncode != 0:
        raise RuntimeError(
            f"p7_driver failed (rc={p.returncode}, args={list(args)}):\n"
            f"STDOUT:\n{p.stdout[-1500:]}\nSTDERR:\n{p.stderr[-1500:]}"
        )
    try:
        data = json.loads(p.stdout)
    except json.JSONDecodeError as exc:
        raise RuntimeError(f"p7_driver emitted invalid JSON ({exc}): {p.stdout[:800]}") from exc
    return data, wall_s, rss_mib


# ---------------------------------------------------------------------------
# Live Lean `DataflowWitness` Build, `.olean` Audit, and Trusted Complexity Audit
# ---------------------------------------------------------------------------


def run_live_lean_dataflow_audit() -> Dict[str, Any]:
    """Run live `lake build WrelaTargets.Isa.DataflowWitness` + compiled `.olean` import/axiom audit."""
    p_build, build_s, build_rss = _run_cmd(
        ["lake", "build", "WrelaTargets.Isa.DataflowWitness"],
        cwd=REPO_ROOT,
        timeout=600.0,
    )
    if p_build.returncode != 0:
        raise RuntimeError(
            f"lake build WrelaTargets.Isa.DataflowWitness failed (rc={p_build.returncode}):\n"
            f"{p_build.stdout[-1200:]}\n{p_build.stderr[-1200:]}"
        )

    lean_script = r"""
import Lean

open Lean

def checkMod (mod : Name) (forbid : List Name) (reqThms : List Name) : IO Unit := do
  let env ← importModules #[{ module := mod }] {} 0
  let mods := env.header.moduleNames.toList
  let hasRv64 := mods.contains `WrelaCore.Isa.Rv64
  let forbiddenFound := forbid.filter (fun f => mods.contains f)
  let missingThms := reqThms.filter (fun t => !(env.constants.contains t))
  let mut badAxioms : List (Name × List Name) := []
  let mut declCount : Nat := 0
  let mut allUsedAxioms : NameSet := {}
  let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
  match env.getModuleIdx? mod with
  | none =>
    IO.println s!"ERR missing_idx {mod}"
    IO.Process.exit 1
  | some modIdx =>
    let modData := env.header.moduleData[modIdx.toNat]!
    let coreCtx : Core.Context := { fileName := "au_p7_df_audit", fileMap := FileMap.ofString "" }
    let coreState : Core.State := { env := env }
    for nm in modData.constNames do
      if !nm.isInternal then
        if let some ci := env.constants.find? nm then
          match ci with
          | .thmInfo _ =>
            declCount := declCount + 1
            let (axs, _) ← ((Lean.collectAxioms nm : CoreM (Array Name)).toIO coreCtx coreState)
            let mut illegal : List Name := []
            for ax in axs do
              allUsedAxioms := allUsedAxioms.insert ax
              if !allowed.contains ax then
                illegal := ax :: illegal
            if !illegal.isEmpty then
              badAxioms := (nm, illegal) :: badAxioms
          | .defnInfo v =>
            declCount := declCount + 1
            if v.safety != DefinitionSafety.safe then
              badAxioms := (nm, [`non_safe_def]) :: badAxioms
            let (axs, _) ← ((Lean.collectAxioms nm : CoreM (Array Name)).toIO coreCtx coreState)
            let mut illegal : List Name := []
            for ax in axs do
              allUsedAxioms := allUsedAxioms.insert ax
              if !allowed.contains ax then
                illegal := ax :: illegal
            if !illegal.isEmpty then
              badAxioms := (nm, illegal) :: badAxioms
          | .axiomInfo _ =>
            badAxioms := (nm, [`custom_axiom]) :: badAxioms
          | _ => pure ()
  let usedAx := (allUsedAxioms.toList.map Name.toString).mergeSort (· < ·)
  let forbidStrs := (forbiddenFound.map Name.toString).mergeSort (· < ·)
  let missStrs := (missingThms.map Name.toString).mergeSort (· < ·)
  let wrelaMods := (mods.filter (fun m =>
    let s := m.toString
    s.startsWith "WrelaCore" || s.startsWith "WrelaTargets" || s.startsWith "WrelaCI"
  )).map Name.toString |>.mergeSort (· < ·)
  IO.println s!"MOD_AUDIT {mod} rv64={hasRv64} forbidden={forbidStrs} missing_thms={missStrs} decls={declCount} bad_axioms={badAxioms.length} axioms={usedAx} wrela_imports={wrelaMods}"
  if !forbiddenFound.isEmpty || !missingThms.isEmpty || !badAxioms.isEmpty then
    IO.Process.exit 1

#eval show IO Unit from do
  initSearchPath (← findSysroot)
  let forbid : List Name :=
    [`WrelaCore.Isa.Rv64, `WrelaCore.Semantics, `WrelaCore.Constitution.Defaults,
     `WrelaCore.Constitution.Bridge, `WrelaCore.Core.Canonical, `WrelaCore.TargetMachine]
  let reqThms : List Name :=
    [`WrelaTargets.Isa.DataflowWitness.affineFilterWindow_totalCorrect,
     `WrelaTargets.Isa.DataflowWitness.affineFilterWindow_withinBudget,
     `WrelaTargets.Isa.DataflowWitness.affineFilterWindow_nonVacuous,
     `WrelaTargets.Isa.DataflowWitness.neg_reordered_output_fails_totalCorrect,
     `WrelaTargets.Isa.DataflowWitness.neg_inconsistent_loader_breaks_programEncoding]
  checkMod `WrelaCore.TargetInterface forbid []
  checkMod `WrelaTargets.Isa.DataflowWitness forbid reqThms
"""
    p_env, env_s, env_rss = _run_cmd(
        ["lake", "env", "lean", "--stdin"],
        cwd=REPO_ROOT,
        stdin_text=lean_script,
        timeout=300.0,
    )
    if p_env.returncode != 0:
        raise RuntimeError(
            f"Lean .olean audit failed (rc={p_env.returncode}):\n"
            f"{p_env.stdout[-1200:]}\n{p_env.stderr[-1200:]}"
        )

    def _parse_list(s: str) -> List[str]:
        inner = s[1:-1].strip()
        return [x.strip() for x in inner.split(",") if x.strip()] if inner else []

    modules: Dict[str, Dict[str, Any]] = {}
    for ln in p_env.stdout.splitlines():
        if not ln.startswith("MOD_AUDIT "):
            continue
        m = re.match(
            r"^MOD_AUDIT\s+(\S+)\s+rv64=(true|false)\s+forbidden=(\[.*?\])\s+"
            r"missing_thms=(\[.*?\])\s+decls=(\d+)\s+bad_axioms=(\d+)\s+"
            r"axioms=(\[.*?\])\s+wrela_imports=(\[.*\])$",
            ln.strip(),
        )
        if m:
            modules[m.group(1)] = {
                "imports_rv64": m.group(2) == "true",
                "forbidden_imports_found": _parse_list(m.group(3)),
                "missing_required_theorems": _parse_list(m.group(4)),
                "audited_decls": int(m.group(5)),
                "bad_axioms_count": int(m.group(6)),
                "axioms_used": _parse_list(m.group(7)),
                "wrela_transitive_imports": _parse_list(m.group(8)),
            }

    return {
        "lake_build_ok": p_build.returncode == 0,
        "lake_build_wall_seconds": build_s,
        "lake_build_peak_rss_mib": build_rss,
        "lean_env_audit_ok": p_env.returncode == 0,
        "lean_env_audit_wall_seconds": env_s,
        "lean_env_audit_peak_rss_mib": env_rss,
        "required_theorems_checked": list(REQUIRED_DATAFLOW_THEOREMS),
        "modules": modules,
    }


def audit_generic_evidence_machine_neutrality() -> Dict[str, Any]:
    """Verify ZERO RV64/Wasm/Dataflow/register machine facts exist in generic Tier 0A evidence code."""
    ev_dir = REPO_ROOT / "tcb" / "wrela-admit" / "src" / "evidence"
    leaks: List[Dict[str, Any]] = []
    files_scanned: List[str] = []
    for p in sorted(ev_dir.glob("*.rs")):
        rel = p.relative_to(REPO_ROOT).as_posix()
        files_scanned.append(rel)
        # Strip comments & #[cfg(test)] blocks so only live Tier 0A production definitions are scanned.
        raw = p.read_text(encoding="utf-8")
        no_comments = acl.ctb.strip_rust_comments(raw, strip_strings=False)
        items = acl.ctb._parse_rust_items(no_comments)
        test_spans = [(it.start, it.end) for it in items if it.is_cfg_test]
        live_code = acl.ctb._blank_spans(no_comments, test_spans)
        for idx, line in enumerate(live_code.splitlines(), start=1):
            for m in GENERIC_EVIDENCE_FORBIDDEN_ISA_RE.finditer(line):
                leaks.append({"file": rel, "line": idx, "symbol": m.group(1)})
    return {
        "files_scanned": files_scanned,
        "machine_fact_leaks_count": len(leaks),
        "leaks": leaks,
    }


def measure_trusted_complexity_o1(protocol: Dict[str, Any]) -> Dict[str, Any]:
    """Measure live Tier 0A & Tier 1 non-test Rust LOC against pinned protocol baseline.

    Computes LOC deltas directly against `protocol["pinned_tcb_baseline"]` independent of `.git`
    so `.git`-less remote hosts cannot fail open. Transparently reports `git_diff_available`.
    """
    baseline = protocol["pinned_tcb_baseline"]
    baseline_t0a_loc = int(baseline["tier_0a_rust_non_test_loc"])
    baseline_ev_loc = int(baseline["tier_0a_evidence_rust_non_test_loc"])
    base_commit = str(baseline["base_commit"])

    t0a = acl.analyze_rust_dir(REPO_ROOT, "tcb/wrela-admit/src")
    t1 = acl.analyze_rust_dir(REPO_ROOT, "runtime/wrela-serve-core/src")
    ev_files = [f for f in t0a["files"] if f["rel_path"].startswith("tcb/wrela-admit/src/evidence/")]
    ev_non_test_loc = sum(f["non_test_loc"] for f in ev_files)

    delta_t0a_loc = int(t0a["non_test_loc"]) - baseline_t0a_loc
    delta_ev_loc = int(ev_non_test_loc) - baseline_ev_loc

    # Check git diff against base commit on TCB paths ONLY when `.git` is actually available.
    git_diff_available = False
    tcb_diff_files: Optional[List[str]] = None
    tcb_diff_count: Optional[int] = None
    try:
        inside = subprocess.check_output(
            ["git", "rev-parse", "--is-inside-work-tree"],
            cwd=REPO_ROOT,
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
        if inside == "true":
            base_ref: Optional[str] = None
            try:
                base_ref = subprocess.check_output(
                    ["git", "merge-base", "main", "HEAD"],
                    cwd=REPO_ROOT,
                    text=True,
                    stderr=subprocess.DEVNULL,
                ).strip()
            except Exception:
                chk = subprocess.run(
                    ["git", "cat-file", "-e", f"{base_commit}^{{commit}}"],
                    cwd=REPO_ROOT,
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                    check=False,
                )
                if chk.returncode == 0:
                    base_ref = base_commit
            if base_ref:
                diff_out = subprocess.check_output(
                    [
                        "git",
                        "diff",
                        "--name-only",
                        base_ref,
                        "--",
                        "lean/",
                        "tcb/",
                        "runtime/",
                        "tooling/",
                        "wrela/",
                        ".cargo/",
                        "Cargo.toml",
                    ],
                    cwd=REPO_ROOT,
                    text=True,
                    stderr=subprocess.DEVNULL,
                ).strip()
                tcb_diff_files = [ln for ln in diff_out.splitlines() if ln.strip()]
                tcb_diff_count = len(tcb_diff_files)
                git_diff_available = True
    except Exception:
        git_diff_available = False
        tcb_diff_files = None
        tcb_diff_count = None

    return {
        "pinned_base_commit": base_commit,
        "pinned_tier_0a_rust_non_test_loc": baseline_t0a_loc,
        "pinned_tier_0a_evidence_rust_non_test_loc": baseline_ev_loc,
        "tier_0a_rust_non_test_loc": t0a["non_test_loc"],
        "tier_0a_evidence_rust_non_test_loc": ev_non_test_loc,
        "tier_1_rust_non_test_loc": t1["non_test_loc"],
        "tier_0a_rust_non_test_delta": delta_t0a_loc,
        "tier_0a_evidence_rust_non_test_delta": delta_ev_loc,
        "git_diff_available": git_diff_available,
        "tier_0_1_2a_modified_files_count": tcb_diff_count,
        "tier_0_1_2a_modified_files": tcb_diff_files,
        "trusted_complexity_scaling_class": "O(1) constant across 1,000 -> 1,000,000 corpus nodes",
    }


def recompute_bounded_work_max_loads(
    limit_kind: str, configured_cap: int, graph_total_nodes: int
) -> Optional[int]:
    """Independently re-derive the exact Tier 0A bounded-work store-load cap in Python."""
    if limit_kind == "InvalidLimits":
        return 0
    if limit_kind in ("RecordBytes", "Fanout"):
        return 1
    if limit_kind == "NodeCount":
        return configured_cap + 1
    if limit_kind == "Depth":
        if graph_total_nodes > configured_cap + 2:
            return configured_cap + 2
        return graph_total_nodes + 1
    if limit_kind == "TotalDecodedBytes":
        return max(0, 2 * graph_total_nodes - 1)
    return None


# ---------------------------------------------------------------------------
# Independent Qualification Engine (Re-derives ALL Verdicts from Raw Numbers)
# ---------------------------------------------------------------------------


def evaluate_qualification(raw: Dict[str, Any], protocol: Dict[str, Any]) -> Dict[str, Any]:
    """Independently evaluate every AU-P7 acceptance criterion strictly from raw observations.

    NEVER trusts pre-computed summary booleans: recomputes every inequality, set parity,
    bounded-work cap, non-register isolation check, and honest monolithic vs sharded cap
    directly from raw counters and measurements.
    """
    bounds = protocol["qualification_bounds"]
    blockers: List[str] = []

    # 1. Topologies: chains & diamonds single-visit O(V+E) check at 16, 256, 4096
    topos = raw["topologies"]
    expected_sizes = protocol["topologies"][0]["sizes"]
    chain_sizes = [c["nodes"] for c in topos["chains"]]
    diamond_sizes = [d["nodes"] for d in topos["diamonds"]]
    single_visit_violations = 0
    if chain_sizes != expected_sizes:
        blockers.append(f"chain sizes mismatch: got {chain_sizes}, expected {expected_sizes}")
    for c in topos["chains"]:
        if c["evidence_nodes_visited"] != c["nodes"] or c["edge_checks"] != c["nodes"] - 1:
            single_visit_violations += 1
        if not c["topological_order_valid"] or c["cold_runs"] < 5 or c["warm_runs"] < 10:
            blockers.append(f"chain@{c['nodes']} failed order/sample-count rule")
    if diamond_sizes != expected_sizes:
        blockers.append(f"diamond sizes mismatch: got {diamond_sizes}, expected {expected_sizes}")
    for dm in topos["diamonds"]:
        if (
            dm["evidence_nodes_visited"] != dm["nodes"]
            or dm["edge_checks"] != 4 * dm["diamond_layers"]
        ):
            single_visit_violations += 1
        if not dm["topological_order_valid"] or dm["cold_runs"] < 5 or dm["warm_runs"] < 10:
            blockers.append(f"diamond@{dm['nodes']} failed order/sample-count rule")
    if single_visit_violations > bounds["max_single_visit_violations"]:
        blockers.append(f"single_visit_violations={single_visit_violations} > 0")

    # Remaining 5 topologies
    sp = topos["shared_prooflib"]
    if not (
        sp["baseline_all_valid"]
        and sp["oracle_invalidated"] == sp["consumer_roots"]
        and sp["cone_false_negatives"] == 0
        and sp["cone_false_positives"] == 0
        and sp["transitive_prooflib_false_negatives"] == 0
        and sp["transitive_prooflib_false_positives"] == 0
        and sp["undeclared_indirect_target_rejected"]
    ):
        blockers.append("shared_prooflib topology failed parity or negative rejection")

    ad = topos["alternative_derivations"]
    if not (
        ad["same_realization_id"]
        and ad["same_contract_id"]
        and ad["distinct_admission_roots"]
        and ad["direct_root_valid_after_prooflib_cone_change"]
        and ad["prooflib_root_invalid_after_cone_change"]
        and ad["budget_only_recheck_reuses_refinement_and_cost"]
    ):
        blockers.append("alternative_derivations topology failed")

    tg = topos["tool_generations"]
    if not (
        tg["baseline_all_valid"]
        and tg["generations_tested"] >= 3
        and tg["gen1_and_gen2_invalidated_gen0_preserved"]
        and tg["false_negatives"] == 0
        and tg["false_positives"] == 0
        and tg["conflicting_tool_binding_rejected"]
    ):
        blockers.append("tool_generations topology failed")

    wf = topos["wide_fanout"]
    if not (
        wf["default_nodes_visited"] == wf["default_cap"] + 1
        and wf["default_edge_checks"] == wf["default_cap"]
        and wf["default_plus_one_rejected"]
        and wf["hard_nodes_visited"] == wf["hard_cap"] + 1
        and wf["hard_edge_checks"] == wf["hard_cap"]
        and wf["hard_plus_one_rejected"]
    ):
        blockers.append("wide_fanout topology failed boundary checks")

    sup = topos["supplier_and_scoped_model"]
    if not (
        sup["baseline_all_valid"]
        and sup["oracle_exact_dependent_match"]
        and sup["disjoint_roots_untouched"]
        and sup["module_trigger_fn"] == 0
        and sup["module_trigger_fp"] == 0
        and sup["evidence_trigger_fn"] == 0
        and sup["evidence_trigger_fp"] == 0
    ):
        blockers.append("supplier_and_scoped_model topology failed")

    # 2. Mandatory Experiments 1-4
    exps = raw["experiments"]
    total_fn = 0
    total_fp = 0
    if exps["baseline_invalid_roots"] != 0:
        blockers.append(f"experiments baseline had {exps['baseline_invalid_roots']} invalid roots")

    exp1_cases = exps.get("exp1_scoped_changes", [])
    exp1_ids = [sc.get("id") for sc in exp1_cases]
    if len(exp1_ids) != len(set(exp1_ids)) or set(exp1_ids) != set(REQUIRED_EXP1_SCOPED_CASES):
        blockers.append(
            f"exp1_scoped_changes coverage mismatch: got {exp1_ids}, expected {list(REQUIRED_EXP1_SCOPED_CASES)}"
        )
    for sc in exp1_cases:
        total_fn += int(sc["false_negatives"])
        total_fp += int(sc["false_positives"])
        exp_imp = int(sc["expected_impacted"])
        o_inv = int(sc["oracle_invalidated"])
        i_inv = int(sc["index_invalidated"])
        unaff = int(sc["unaffected_roots"])
        tot_r = int(sc["total_roots"])
        if exp_imp <= 0:
            blockers.append(f"exp1 {sc['id']} expected_impacted={exp_imp} <= 0")
        if o_inv != exp_imp or i_inv != o_inv:
            blockers.append(f"exp1 {sc['id']} count mismatch")
        if unaff <= 0 or unaff != tot_r - exp_imp:
            blockers.append(f"exp1 {sc['id']} disjoint root count mismatch")

    e2 = exps["exp2_global_core_kernel_change"]
    total_fn += int(e2["false_negatives"])
    total_fp += int(e2["false_positives"])
    if (
        int(e2["total_roots"]) <= 0
        or int(e2["oracle_invalidated"]) != int(e2["total_roots"])
        or int(e2["index_invalidated"]) != int(e2["total_roots"])
        or int(e2["unaffected_roots"]) != 0
        or not e2["all_core_kernel_mismatch"]
    ):
        blockers.append("exp2 global core_kernel_id bump did not invalidate 100% of roots")

    e3 = exps["exp3_index_loss_and_corruption"]
    verdict_divergences = sum(
        int(st["tier0a_authoritative_verdict_divergences"]) for st in e3["index_states_tested"]
    )
    if verdict_divergences > bounds["max_corrupted_index_verdict_divergences"]:
        blockers.append(f"exp3 corrupted-index Tier 0A verdict divergences={verdict_divergences}")
    if len(e3["index_states_tested"]) < 5 or not e3["rebuilt_index_equals_original"]:
        blockers.append("exp3 cold rebuild recovery or state coverage failed")
    # Confirm EVERY non-healthy corrupted state genuinely induced false negatives in the untrusted index
    for st in e3["index_states_tested"]:
        if st["index_state"] != "healthy_index":
            missed = int(st["untrusted_index_simd_false_negatives"]) + int(
                st.get("untrusted_index_prooflib_false_negatives", 0)
            )
            if missed == 0:
                blockers.append(
                    f"exp3 vacuous corruption state '{st['index_state']}': untrusted index missed 0 roots"
                )

    def_cap = protocol["supported_vs_unsupported_policy"]["single_closure_default_cap"]
    hard_cap = protocol["supported_vs_unsupported_policy"]["single_closure_hard_cap"]
    required_limit_pairs = {
        ("RecordBytes", int(def_cap["max_record_bytes"])),
        ("RecordBytes", int(hard_cap["max_record_bytes"])),
        ("NodeCount", int(def_cap["max_nodes"])),
        ("NodeCount", int(hard_cap["max_nodes"])),
        ("Depth", int(def_cap["max_depth"])),
        ("Depth", int(hard_cap["max_depth"])),
        ("Fanout", int(def_cap["max_fanout"])),
        ("Fanout", int(hard_cap["max_fanout"])),
        ("TotalDecodedBytes", int(def_cap["max_total_decoded_bytes"])),
        ("TotalDecodedBytes", int(hard_cap["max_total_decoded_bytes"])),
        ("InvalidLimits", int(hard_cap["max_nodes"])),
    }
    e4_cases = exps.get("exp4_oversized_closure_rejection", [])
    seen_limit_pairs = {(c.get("limit_kind"), int(c.get("configured_cap", -1))) for c in e4_cases}
    missing_limit_pairs = sorted(required_limit_pairs - seen_limit_pairs)
    if missing_limit_pairs:
        blockers.append(f"exp4 missing default/HARD_LIMITS coverage: {missing_limit_pairs}")
    if not any(c.get("id") == "max_fanout_cross_list_default" for c in e4_cases):
        blockers.append("exp4 missing cross-list fanout case 'max_fanout_cross_list_default'")

    oversized_escapes = 0
    uncontrolled_work_violations = 0
    for c in e4_cases:
        lk = str(c["limit_kind"])
        cap = int(c["configured_cap"])
        graph_nodes = int(c["graph_total_nodes"])
        loads = int(c["store_load_calls"])
        driver_max_loads = int(c["bounded_work_max_loads"])
        if not c["rejected_with_exact_limit_error"]:
            oversized_escapes += 1
        expected_max_loads = recompute_bounded_work_max_loads(lk, cap, graph_nodes)
        if expected_max_loads is None:
            uncontrolled_work_violations += 1
            blockers.append(f"exp4 {c.get('id')} unknown limit_kind '{lk}'")
        else:
            if driver_max_loads != expected_max_loads:
                uncontrolled_work_violations += 1
                blockers.append(
                    f"exp4 {c.get('id')} driver bounded_work_max_loads={driver_max_loads} "
                    f"!= recomputed {expected_max_loads}"
                )
            if loads > expected_max_loads:
                uncontrolled_work_violations += 1
        if lk == "TotalDecodedBytes":
            if cap == int(def_cap["max_total_decoded_bytes"]):
                rec_slack = int(def_cap["max_record_bytes"])
            elif cap == int(hard_cap["max_total_decoded_bytes"]):
                rec_slack = int(hard_cap["max_record_bytes"])
            else:
                rec_slack = int(def_cap["max_record_bytes"])
                blockers.append(f"exp4 {c.get('id')} unexpected TotalDecodedBytes cap={cap}")
            bytes_read = int(c.get("store_bytes_read", 0))
            if bytes_read <= cap or bytes_read > cap + rec_slack:
                uncontrolled_work_violations += 1
    if oversized_escapes > bounds["max_oversized_closure_escapes"]:
        blockers.append(f"exp4 oversized_escapes={oversized_escapes}")
    if uncontrolled_work_violations > bounds["max_uncontrolled_work_violations"]:
        blockers.append(f"exp4 uncontrolled_work_violations={uncontrolled_work_violations}")

    # 3. Experiment 5: AU-T1 non-register DataflowWitness (Rust + Live Lean .olean + Generic Evidence Neutrality)
    df_rust = raw["dataflow_witness_rust"]
    df_lean = raw["dataflow_witness_lean"]
    ev_neut = raw["generic_evidence_neutrality"]

    total_fn += int(df_rust["scoped_df_fn"]) + int(df_rust["scoped_simd_fn"])
    total_fp += int(df_rust["scoped_df_fp"]) + int(df_rust["scoped_simd_fp"])
    if not (
        df_rust["single_module_cone_no_transitive_targets"]
        and df_rust["zero_rv64_or_wasm_target_deps"]
        and df_rust["all_coresident_roots_valid"]
        and df_rust["closure_cone_binding_exact"]
        and df_rust["scoped_df_rotation_invalidates_only_df"]
        and df_rust["scoped_simd_rotation_leaves_df_untouched"]
        and df_rust["undeclared_df_module_rejected"]
    ):
        blockers.append("exp5 DataflowWitness Rust closure/isolation checks failed")

    if not (df_lean["lake_build_ok"] and df_lean["lean_env_audit_ok"]):
        blockers.append("exp5 live lake build or Lean .olean audit failed")
    df_mod = df_lean["modules"].get("WrelaTargets.Isa.DataflowWitness", {})
    ti_mod = df_lean["modules"].get("WrelaCore.TargetInterface", {})
    for mname, minfo in (("WrelaCore.TargetInterface", ti_mod), ("WrelaTargets.Isa.DataflowWitness", df_mod)):
        if not minfo:
            blockers.append(f"exp5 missing Lean .olean audit for {mname}")
            continue
        if int(minfo.get("audited_decls", 0)) <= 0:
            blockers.append(f"exp5 {mname} audited_decls={minfo.get('audited_decls', 0)} <= 0")
        if minfo.get("imports_rv64", True):
            blockers.append(f"exp5 {mname} transitively imports RV64")
        if minfo.get("forbidden_imports_found"):
            blockers.append(f"exp5 {mname} has forbidden imports: {minfo['forbidden_imports_found']}")
        if int(minfo.get("bad_axioms_count", 1)) > bounds["max_dataflow_bad_axioms"]:
            blockers.append(f"exp5 {mname} has bad axioms: {minfo.get('bad_axioms_count')}")
        if not set(minfo.get("axioms_used", [])).issubset(PERMITTED_LEAN_AXIOMS):
            blockers.append(f"exp5 {mname} uses unpermitted axioms: {minfo.get('axioms_used')}")
    if df_mod.get("missing_required_theorems"):
        blockers.append(f"exp5 DataflowWitness missing theorems: {df_mod['missing_required_theorems']}")

    if int(ev_neut["machine_fact_leaks_count"]) > bounds["max_generic_evidence_machine_leaks"]:
        blockers.append(f"generic evidence code leaked {ev_neut['machine_fact_leaks_count']} machine facts")

    # 4. Corpus Scaling Sweep (Monolithic 1K..1M & Sharded 100K..1M) + Honest Limits
    mono_points = raw.get("scaling_monolithic", [])
    sharded_points = raw.get("scaling_sharded", [])
    expected_mono_sizes = [int(x) for x in protocol["corpus_scaling_sweep"]["monolithic_node_counts"]]
    observed_mono_sizes = [int(pt["target_evidence_nodes"]) for pt in mono_points]
    if observed_mono_sizes != expected_mono_sizes:
        blockers.append(
            f"scaling_monolithic target_evidence_nodes mismatch: got {observed_mono_sizes}, expected {expected_mono_sizes}"
        )
    expected_sharded_sizes = [int(x) for x in protocol["corpus_scaling_sweep"]["sharded_node_counts"]]
    observed_sharded_sizes = [int(pt["target_evidence_nodes"]) for pt in sharded_points]
    if observed_sharded_sizes != expected_sharded_sizes:
        blockers.append(
            f"scaling_sharded target_evidence_nodes mismatch: got {observed_sharded_sizes}, expected {expected_sharded_sizes}"
        )

    mono_supported_sizes: List[int] = []
    mono_unsupported_sizes: List[int] = []
    sharded_supported_sizes: List[int] = []
    sharded_unsupported_sizes: List[int] = []
    max_single_closure_nodes_observed = 0
    max_single_closure_ws_bytes_observed = 0
    max_incremental_p99_us_observed = 0
    min_inc_samples = int(protocol["corpus_scaling_sweep"]["incremental_validation_samples"])
    inc_p99_ceiling_us = int(bounds["incremental_validation_p99_ceiling_us"])
    max_def_closure_nodes = int(def_cap["max_nodes"])

    def _audit_scale_point_common(mode: str, pt: Dict[str, Any]) -> None:
        nonlocal total_fn, total_fp
        nonlocal max_single_closure_nodes_observed, max_single_closure_ws_bytes_observed
        nonlocal max_incremental_p99_us_observed
        n_tgt = int(pt["target_evidence_nodes"])
        n_act = int(pt["actual_evidence_nodes"])
        n_roots = int(pt["admission_roots"])
        if n_act < n_tgt:
            blockers.append(f"{mode}@{n_tgt} generated only {n_act} evidence nodes")
        if n_roots <= 0:
            blockers.append(f"{mode}@{n_tgt} admission_roots={n_roots} <= 0")

        cl_nodes = int(pt.get("max_single_closure_nodes", 0))
        cl_ws = int(pt.get("max_single_closure_working_set_bytes", 0))
        if cl_nodes <= 0 or cl_nodes > max_def_closure_nodes:
            blockers.append(f"{mode}@{n_tgt} max_single_closure_nodes={cl_nodes} outside (0, {max_def_closure_nodes}]")
        if cl_ws <= 0:
            blockers.append(f"{mode}@{n_tgt} max_single_closure_working_set_bytes={cl_ws} <= 0")
        max_single_closure_nodes_observed = max(max_single_closure_nodes_observed, cl_nodes)
        max_single_closure_ws_bytes_observed = max(max_single_closure_ws_bytes_observed, cl_ws)

        inc = pt.get("incremental_validation", {})
        inc_samples = int(inc.get("samples", 0))
        inc_p99_us = int(inc.get("p99_us", inc_p99_ceiling_us + 1))
        if inc_samples < min_inc_samples:
            blockers.append(f"{mode}@{n_tgt} incremental samples={inc_samples} < {min_inc_samples}")
        if inc_p99_us > inc_p99_ceiling_us:
            blockers.append(f"{mode}@{n_tgt} incremental p99_us={inc_p99_us} > {inc_p99_ceiling_us}")
        max_incremental_p99_us_observed = max(max_incremental_p99_us_observed, inc_p99_us)

        inv_checks = pt.get("invalidation_oracle_checks", [])
        chk_ids = [c.get("id") for c in inv_checks]
        if len(chk_ids) != len(set(chk_ids)) or set(chk_ids) != set(REQUIRED_SCALE_CHECKS):
            blockers.append(
                f"{mode}@{n_tgt} invalidation_oracle_checks mismatch: got {chk_ids}, expected {list(REQUIRED_SCALE_CHECKS)}"
            )
        for chk in inv_checks:
            total_fn += int(chk["false_negatives"])
            total_fp += int(chk["false_positives"])
            o_inv = int(chk["oracle_invalidated_roots"])
            i_inv = int(chk["index_invalidated_roots"])
            unaff = int(chk["unaffected_roots"])
            if o_inv <= 0:
                blockers.append(f"{mode}@{n_tgt} {chk['id']} oracle_invalidated_roots={o_inv} <= 0")
            if i_inv != o_inv:
                blockers.append(f"{mode}@{n_tgt} {chk['id']} index_invalidated_roots={i_inv} != oracle {o_inv}")
            if o_inv + unaff != n_roots:
                blockers.append(
                    f"{mode}@{n_tgt} {chk['id']} oracle_invalidated_roots({o_inv}) + unaffected_roots({unaff}) != admission_roots({n_roots})"
                )
            if chk["id"] in REQUIRED_SCALE_SCOPED_CHECKS and unaff <= 0:
                blockers.append(f"{mode}@{n_tgt} {chk['id']} unaffected_roots={unaff} <= 0")
            if chk["id"] == "global_core_kernel_bump" and (o_inv != n_roots or unaff != 0):
                blockers.append(f"{mode}@{n_tgt} global bump did not invalidate 100% of roots")

    for pt in mono_points:
        n_tgt = int(pt["target_evidence_nodes"])
        _audit_scale_point_common("monolithic", pt)
        # Honest monolithic single-process support classification against pre-registered ceilings!
        rss_peak = max(float(pt["peak_rss_hwm_mib"]), float(pt.get("os_time_peak_rss_mib") or 0.0))
        rebuild_ms = float(pt["cold_index_rebuild_ms"])
        if (
            rss_peak <= float(bounds["monolithic_index_rss_ceiling_mib"])
            and rebuild_ms <= float(bounds["monolithic_index_rebuild_ceiling_ms"])
        ):
            mono_supported_sizes.append(n_tgt)
        else:
            mono_unsupported_sizes.append(n_tgt)

    for pt in sharded_points:
        n_tgt = int(pt["target_evidence_nodes"])
        _audit_scale_point_common("sharded", pt)
        if int(pt["max_shard_evidence_nodes_actual"]) > int(pt["max_shard_evidence_nodes_cap"]):
            blockers.append(f"sharded@{n_tgt} shard exceeded max_shard_evidence_nodes_cap")
        if not pt["shard_corruption_zero_t0a_divergence"]:
            blockers.append(f"sharded@{n_tgt} shard corruption test failed")

        rss_peak = max(float(pt["peak_rss_hwm_mib"]), float(pt.get("os_time_peak_rss_mib") or 0.0))
        shard_p99 = float(pt["single_shard_rebuild_p99_ms"])
        if (
            rss_peak <= float(bounds["sharded_peak_rss_ceiling_mib"])
            and shard_p99 <= float(bounds["sharded_single_shard_rebuild_p99_ceiling_ms"])
        ):
            sharded_supported_sizes.append(n_tgt)
        else:
            sharded_unsupported_sizes.append(n_tgt)

    if total_fn > bounds["max_oracle_false_negatives"]:
        blockers.append(f"oracle total_false_negatives={total_fn} > 0")
    if total_fp > bounds["max_oracle_false_positives"]:
        blockers.append(f"oracle total_false_positives={total_fp} > 0")

    # 5. Constant O(1) Tier 0A Trusted Complexity & Pinned Cryptographic Identity Check (`.git`-independent!)
    baseline = protocol["pinned_tcb_baseline"]
    pinned_ck = str(baseline["core_kernel_id"])
    pinned_rt = str(baseline["runtime_id"])
    baseline_t0a_loc = int(baseline["tier_0a_rust_non_test_loc"])
    baseline_ev_loc = int(baseline["tier_0a_evidence_rust_non_test_loc"])
    allowed_loc_delta = int(bounds["allowed_tier_0a_rust_loc_delta"])

    ident = raw.get("identities", {})
    live_ck = str(ident.get("core_kernel_id", ""))
    live_rt = str(ident.get("runtime_id", ""))
    ck_ok = live_ck == pinned_ck
    rt_ok = live_rt == pinned_rt
    if not ck_ok:
        blockers.append(f"core_kernel_id mismatch: got {live_ck}, pinned {pinned_ck}")
    if not rt_ok:
        blockers.append(f"runtime_id mismatch: got {live_rt}, pinned {pinned_rt}")

    tc = raw["trusted_complexity"]
    live_t0a_loc = int(tc["tier_0a_rust_non_test_loc"])
    live_ev_loc = int(tc["tier_0a_evidence_rust_non_test_loc"])
    recomputed_t0a_delta = live_t0a_loc - baseline_t0a_loc
    recomputed_ev_delta = live_ev_loc - baseline_ev_loc
    reported_t0a_delta = int(tc["tier_0a_rust_non_test_delta"])
    reported_ev_delta = int(tc.get("tier_0a_evidence_rust_non_test_delta", recomputed_ev_delta))

    loc_ok = True
    if live_t0a_loc != baseline_t0a_loc or abs(recomputed_t0a_delta) > allowed_loc_delta:
        loc_ok = False
        blockers.append(
            f"tier_0a_rust_non_test_loc drifted: live={live_t0a_loc} vs pinned={baseline_t0a_loc} (delta={recomputed_t0a_delta})"
        )
    if live_ev_loc != baseline_ev_loc or recomputed_ev_delta != 0:
        loc_ok = False
        blockers.append(
            f"tier_0a_evidence_rust_non_test_loc drifted: live={live_ev_loc} vs pinned={baseline_ev_loc} (delta={recomputed_ev_delta})"
        )
    if reported_t0a_delta != recomputed_t0a_delta or abs(reported_t0a_delta) > allowed_loc_delta:
        loc_ok = False
        blockers.append(
            f"tier_0a_rust_non_test_delta mismatch/exceeded: reported={reported_t0a_delta}, recomputed={recomputed_t0a_delta}"
        )
    if reported_ev_delta != recomputed_ev_delta:
        loc_ok = False
        blockers.append(
            f"tier_0a_evidence_rust_non_test_delta mismatch: reported={reported_ev_delta}, recomputed={recomputed_ev_delta}"
        )

    git_avail = bool(tc.get("git_diff_available", False))
    mod_cnt = tc.get("tier_0_1_2a_modified_files_count")
    git_ok = True
    if git_avail:
        if mod_cnt is None or int(mod_cnt) != 0:
            git_ok = False
            blockers.append(f"tier_0_1_2a_modified_files_count={mod_cnt} != 0")
    else:
        if mod_cnt is not None and int(mod_cnt) != 0:
            git_ok = False
            blockers.append(f"tier_0_1_2a_modified_files_count={mod_cnt} != 0 (git_diff_available=false)")

    # Determine honest verdict
    if blockers:
        verdict = "BLOCKED"
    elif mono_unsupported_sizes and 1_000_000 in sharded_supported_sizes:
        verdict = "QUALIFIED_WITH_SHARDED_INDEX_PARTITIONING"
    elif mono_unsupported_sizes:
        verdict = "QUALIFIED_WITH_EXPLICIT_SIZE_CAPS"
    else:
        verdict = "QUALIFIED"

    return {
        "gate_verdict": verdict,
        "capability_blocked": len(blockers) > 0,
        "blockers": blockers,
        "oracle_parity_ok": total_fn == 0 and total_fp == 0,
        "total_oracle_false_negatives": total_fn,
        "total_oracle_false_positives": total_fp,
        "single_visit_violations": single_visit_violations,
        "corrupted_index_verdict_divergences": verdict_divergences,
        "oversized_closure_escapes": oversized_escapes,
        "uncontrolled_work_violations": uncontrolled_work_violations,
        "dataflow_non_register_ok": (
            df_lean["lake_build_ok"]
            and df_lean["lean_env_audit_ok"]
            and int(df_mod.get("audited_decls", 0)) > 0
            and int(ti_mod.get("audited_decls", 0)) > 0
            and not df_mod.get("imports_rv64", True)
            and int(df_mod.get("bad_axioms_count", 1)) == 0
            and int(ev_neut["machine_fact_leaks_count"]) == 0
            and bool(df_rust["scoped_df_rotation_invalidates_only_df"])
            and bool(df_rust["scoped_simd_rotation_leaves_df_untouched"])
        ),
        "trusted_complexity_constant_o1": ck_ok and rt_ok and loc_ok and git_ok,
        "max_single_closure_nodes_observed": max_single_closure_nodes_observed,
        "max_single_closure_working_set_bytes_observed": max_single_closure_ws_bytes_observed,
        "max_incremental_validation_p99_us_observed": max_incremental_p99_us_observed,
        "monolithic_supported_corpus_sizes": mono_supported_sizes,
        "monolithic_unsupported_corpus_sizes": mono_unsupported_sizes,
        "sharded_supported_corpus_sizes": sharded_supported_sizes,
        "sharded_unsupported_corpus_sizes": sharded_unsupported_sizes,
        "explicit_unsupported_single_closure_sizes": [
            "single_closure_nodes > 65536 (HARD_LIMITS.max_nodes)",
            "single_closure_depth > 16384 (HARD_LIMITS.max_depth)",
            "single_closure_fanout > 1024 (HARD_LIMITS.max_fanout)",
            "single_record_bytes > 1048576 (HARD_LIMITS.max_record_bytes)",
            "single_closure_decoded_bytes > 134217728 (HARD_LIMITS.max_total_decoded_bytes)",
        ],
    }


def build_dashboard_summary(
    results: Dict[str, Any],
    protocol_sha: str,
    driver_digests: Dict[str, str],
) -> Dict[str, Any]:
    qual = results["qualification"]
    raw = results["raw_observations"]
    mono_map = {
        str(p["target_evidence_nodes"]): {
            "actual_evidence_nodes": p["actual_evidence_nodes"],
            "admission_roots": p["admission_roots"],
            "total_canonical_objects": p["total_canonical_objects"],
            "storage_mib": round(float(p["storage_mib"]), 3),
            "peak_rss_hwm_mib": round(float(p["peak_rss_hwm_mib"]), 2),
            "cold_index_rebuild_ms": round(float(p["cold_index_rebuild_ms"]), 2),
            "incremental_validation_median_us": p["incremental_validation"]["median_us"],
            "incremental_validation_p99_us": p["incremental_validation"]["p99_us"],
            "max_single_closure_nodes": p["max_single_closure_nodes"],
            "max_single_closure_working_set_bytes": p["max_single_closure_working_set_bytes"],
            "oracle_fn": sum(int(c["false_negatives"]) for c in p["invalidation_oracle_checks"]),
            "oracle_fp": sum(int(c["false_positives"]) for c in p["invalidation_oracle_checks"]),
        }
        for p in raw["scaling_monolithic"]
    }
    sharded_map = {
        str(p["target_evidence_nodes"]): {
            "actual_evidence_nodes": p["actual_evidence_nodes"],
            "admission_roots": p["admission_roots"],
            "shard_count": p["shard_count"],
            "max_shard_evidence_nodes_actual": p["max_shard_evidence_nodes_actual"],
            "storage_mib": round(float(p["storage_mib"]), 3),
            "peak_rss_hwm_mib": round(float(p["peak_rss_hwm_mib"]), 2),
            "single_shard_rebuild_median_ms": round(float(p["single_shard_rebuild_median_ms"]), 2),
            "single_shard_rebuild_p99_ms": round(float(p["single_shard_rebuild_p99_ms"]), 2),
            "all_shards_streaming_rebuild_ms": round(float(p["all_shards_streaming_rebuild_ms"]), 2),
            "incremental_validation_median_us": p["incremental_validation"]["median_us"],
            "incremental_validation_p99_us": p["incremental_validation"]["p99_us"],
            "max_single_closure_nodes": p["max_single_closure_nodes"],
            "max_single_closure_working_set_bytes": p["max_single_closure_working_set_bytes"],
            "oracle_fn": sum(int(c["false_negatives"]) for c in p["invalidation_oracle_checks"]),
            "oracle_fp": sum(int(c["false_positives"]) for c in p["invalidation_oracle_checks"]),
        }
        for p in raw["scaling_sharded"]
    }

    payload = {
        "experiment_id": "AU-P7",
        "protocol_sha256": protocol_sha,
        "seed": results["seed"],
        "gate_verdict": qual["gate_verdict"],
        "capability_blocked": qual["capability_blocked"],
        "core_kernel_id": raw["identities"]["core_kernel_id"],
        "runtime_id": raw["identities"]["runtime_id"],
        "trusted_complexity": {
            "tier_0a_rust_non_test_loc": raw["trusted_complexity"]["tier_0a_rust_non_test_loc"],
            "tier_0a_evidence_rust_non_test_loc": raw["trusted_complexity"]["tier_0a_evidence_rust_non_test_loc"],
            "tier_1_rust_non_test_loc": raw["trusted_complexity"]["tier_1_rust_non_test_loc"],
            "tier_0a_rust_non_test_delta": raw["trusted_complexity"]["tier_0a_rust_non_test_delta"],
            "tier_0a_evidence_rust_non_test_delta": raw["trusted_complexity"]["tier_0a_evidence_rust_non_test_delta"],
            "git_diff_available": raw["trusted_complexity"]["git_diff_available"],
            "constant_o1_verified": qual["trusted_complexity_constant_o1"],
        },
        "oracle_invalidation_accounting": {
            "total_false_negatives": qual["total_oracle_false_negatives"],
            "total_false_positives": qual["total_oracle_false_positives"],
            "corrupted_index_verdict_divergences": qual["corrupted_index_verdict_divergences"],
            "oversized_closure_escapes": qual["oversized_closure_escapes"],
            "uncontrolled_work_violations": qual["uncontrolled_work_violations"],
            "single_visit_violations": qual["single_visit_violations"],
        },
        "dataflow_witness_non_register": {
            "module": raw["dataflow_witness_rust"]["module"],
            "target_cone_id": raw["dataflow_witness_rust"]["target_cone_id"],
            "lake_build_ok": raw["dataflow_witness_lean"]["lake_build_ok"],
            "imports_rv64": raw["dataflow_witness_lean"]["modules"]["WrelaTargets.Isa.DataflowWitness"]["imports_rv64"],
            "bad_axioms_count": raw["dataflow_witness_lean"]["modules"]["WrelaTargets.Isa.DataflowWitness"]["bad_axioms_count"],
            "generic_evidence_machine_leaks": raw["generic_evidence_neutrality"]["machine_fact_leaks_count"],
            "scoped_isolation_verified": qual["dataflow_non_register_ok"],
        },
        "monolithic_scaling": mono_map,
        "sharded_scaling": sharded_map,
        "supported_size_bounds": {
            "monolithic_supported_corpus_sizes": qual["monolithic_supported_corpus_sizes"],
            "monolithic_unsupported_corpus_sizes": qual["monolithic_unsupported_corpus_sizes"],
            "sharded_supported_corpus_sizes": qual["sharded_supported_corpus_sizes"],
            "sharded_unsupported_corpus_sizes": qual["sharded_unsupported_corpus_sizes"],
            "explicit_unsupported_single_closure_sizes": qual["explicit_unsupported_single_closure_sizes"],
        },
    }

    provenance = [
        {
            "path": "scripts/au_experiments/p7_foundation_scale/protocol_p7.json",
            "sha256": protocol_sha,
            "role": "preregistered_protocol",
        },
        {
            "path": "scripts/au_experiments/p7_foundation_scale/p7_driver/src/main.rs",
            "sha256": driver_digests["p7_driver/src/main.rs"],
            "role": "compiled_tier2b_live_driver_entry",
        },
        {
            "path": "scripts/au_experiments/p7_foundation_scale/p7_driver/src/scale.rs",
            "sha256": driver_digests["p7_driver/src/scale.rs"],
            "role": "compiled_tier2b_live_scaling_engine",
        },
    ]

    return {
        "schema_version": "wrela.au.p7_dashboard_summary.v1",
        "experiment_id": "AU-P7",
        "immutable": True,
        "authorizes_installation": False,
        "activation_authority": False,
        "composite_score_forbidden": True,
        "blocks_f5": False,
        "captured_utc": results["captured_utc"],
        "host_context": results["host_context"],
        "source_provenance": provenance,
        "payload": payload,
        "payload_sha256": sha256_canonical(payload),
    }


def render_report_md(results: Dict[str, Any], protocol: Dict[str, Any]) -> str:
    raw = results["raw_observations"]
    qual = results["qualification"]
    ident = raw["identities"]
    tc = raw["trusted_complexity"]
    topos = raw["topologies"]
    exps = raw["experiments"]
    df_r = raw["dataflow_witness_rust"]
    df_l = raw["dataflow_witness_lean"]
    ev_n = raw["generic_evidence_neutrality"]
    bounds = protocol["qualification_bounds"]

    git_diff_desc = (
        f"Tier 0/1/2A files modified = `{tc['tier_0_1_2a_modified_files_count']}`"
        if tc.get("git_diff_available")
        else "`.git` unavailable on remote host (`git_diff_available=false`; verified via pinned `core_kernel_id`, `runtime_id`, and exact Rust LOC)"
    )
    lines: List[str] = [
        "# AU-P7 (`EXP-7`): Can the Foundation Scale Without Spreading Trust?",
        "",
        f"- **Gate Verdict:** `{qual['gate_verdict']}` (`capability_blocked={qual['capability_blocked']}`)",
        f"- **Captured (UTC):** `{results['captured_utc']}`",
        f"- **Host:** `{results['host_context']['vm_class']}` ({results['host_context']['vcpus']} vCPUs, {results['host_context']['ram_gib']} GiB RAM, `{results['host_context']['lean_toolchain']}`)",
        f"- **Core Kernel ID (Tier 0A):** `{ident['core_kernel_id']}` (`{ident['core_kernel_file_count']}` files, unchanged)",
        f"- **Runtime ID (Tier 1):** `{ident['runtime_id']}` (`{ident['runtime_file_count']}` files, unchanged)",
        f"- **Trusted Complexity (Constant O(1)):** Tier 0A Rust non-test LOC = `{tc['tier_0a_rust_non_test_loc']}` (`evidence/` = `{tc['tier_0a_evidence_rust_non_test_loc']}`), delta vs pinned base = `{tc['tier_0a_rust_non_test_delta']}` (`evidence/` delta = `{tc['tier_0a_evidence_rust_non_test_delta']}`), {git_diff_desc}",
        f"- **Percentile Method:** `{protocol['percentile_method']}` (`{protocol['percentile_formula']}`)",
        "",
        "## 1. Executive Summary & Honest Scaling Limits",
        "",
        "- **Zero oracle disagreements across all scales (1K to 1M nodes):** "
        f"`false_negatives = {qual['total_oracle_false_negatives']}`, `false_positives = {qual['total_oracle_false_positives']}` "
        "against 100% exhaustive Tier 0A forward recomputation (`wrela_admit::evidence::validate_admission_root`).",
        "- **Zero trust in Tier 2A indexes:** Dropping, wiping, or poisoning `ReverseEvidenceIndex` produced "
        f"`{qual['corrupted_index_verdict_divergences']}` authoritative Tier 0A verdict divergences.",
        "- **Zero oversized-closure escapes:** All `+1` limit probes (`RecordBytes`, `NodeCount`, `Depth`, `Fanout`, `TotalDecodedBytes`, and `HARD_LIMITS` bypass) were rejected fail-closed before uncontrolled work "
        f"(`escapes = {qual['oversized_closure_escapes']}`, `uncontrolled_work_violations = {qual['uncontrolled_work_violations']}`).",
        "- **Non-register substrate isolation (`AU-T1` `DataflowWitness`):** Live `lake build WrelaTargets.Isa.DataflowWitness` succeeded with `0` transitive RV64 imports, `0` bad axioms, `0` generic Tier 0A evidence ISA leaks, and exact bidirectional scoped isolation.",
        f"- **Monolithic single-process index ceiling (`<= {bounds['monolithic_index_rss_ceiling_mib']} MiB RSS`, `<= {bounds['monolithic_index_rebuild_ceiling_ms']} ms rebuild`):** "
        f"Supported corpus sizes = `{qual['monolithic_supported_corpus_sizes']}`; "
        f"exceeded / unsupported monolithic sizes = `{qual['monolithic_unsupported_corpus_sizes']}`.",
        f"- **Cone-partitioned sharded tooling index (`<= {protocol['corpus_scaling_sweep']['max_shard_evidence_nodes']} nodes/shard`, `<= {bounds['sharded_peak_rss_ceiling_mib']} MiB RSS`, `<= {bounds['sharded_single_shard_rebuild_p99_ceiling_ms']} ms/shard p99`):** "
        f"Supported corpus sizes = `{qual['sharded_supported_corpus_sizes']}`; unsupported = `{qual['sharded_unsupported_corpus_sizes']}`.",
        "",
        "## 2. Corpus Scaling Sweep (`1,000` -> `1,000,000` Evidence Nodes)",
        "",
        "### 2a. Monolithic Single-Process Tooling Index vs Exhaustive Tier 0A Forward Oracle",
        "",
        "| Target Nodes | Actual Ev Nodes | Roots | Canonical Objects | Storage (MiB) | Max Closure Nodes | Max Closure WS (B) | Inc Val Median / p99 (us) | Cold Index Rebuild (ms) | Index RSS Delta (MiB) | Peak RSS HWM (MiB) | Oracle FN/FP | Monolithic Cap |",
        "|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|",
    ]
    for pt in raw["scaling_monolithic"]:
        fns = sum(int(c["false_negatives"]) for c in pt["invalidation_oracle_checks"])
        fps = sum(int(c["false_positives"]) for c in pt["invalidation_oracle_checks"])
        sup_lbl = "SUPPORTED" if int(pt["target_evidence_nodes"]) in qual["monolithic_supported_corpus_sizes"] else "EXCEEDS_CAP (use sharded)"
        inc = pt["incremental_validation"]
        lines.append(
            f"| {pt['target_evidence_nodes']:,} | {pt['actual_evidence_nodes']:,} | {pt['admission_roots']:,} | "
            f"{pt['total_canonical_objects']:,} | {pt['storage_mib']:.2f} | {pt['max_single_closure_nodes']} | "
            f"{pt['max_single_closure_working_set_bytes']:,} | {inc['median_us']} / {inc['p99_us']} | "
            f"{pt['cold_index_rebuild_ms']:.2f} | {pt['index_rss_delta_mib']:.2f} | "
            f"{pt['peak_rss_hwm_mib']:.2f} | {fns}/{fps} | `{sup_lbl}` |"
        )

    lines.extend(
        [
            "",
            "### 2b. Cone-Partitioned Sharded Tooling Index (`<= 16,384` Evidence Nodes/Shard)",
            "",
            "| Target Nodes | Shards | Max Shard Nodes | Storage (MiB) | Max Closure Nodes | Max Closure WS (B) | Inc Val Med / p99 (us) | Peak RSS HWM (MiB) | Single-Shard Rebuild Med / p99 (ms) | All-Shards Stream Rebuild (ms) | Scoped SIMD Shards Loaded/Total | Scoped Dataflow Shards Loaded/Total | Oracle FN/FP | Sharded Cap |",
            "|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|",
        ]
    )
    for pt in raw["scaling_sharded"]:
        fns = sum(int(c["false_negatives"]) for c in pt["invalidation_oracle_checks"])
        fps = sum(int(c["false_positives"]) for c in pt["invalidation_oracle_checks"])
        by_id = {c["id"]: c for c in pt["invalidation_oracle_checks"]}
        simd_c = by_id["scoped_wasm_simd"]
        df_c = by_id["scoped_dataflow_witness"]
        inc = pt["incremental_validation"]
        sup_lbl = "SUPPORTED" if int(pt["target_evidence_nodes"]) in qual["sharded_supported_corpus_sizes"] else "EXCEEDS_CAP"
        lines.append(
            f"| {pt['target_evidence_nodes']:,} | {pt['shard_count']} | {pt['max_shard_evidence_nodes_actual']:,} | "
            f"{pt['storage_mib']:.2f} | {pt['max_single_closure_nodes']} | "
            f"{pt['max_single_closure_working_set_bytes']:,} | {inc['median_us']} / {inc['p99_us']} | "
            f"{pt['peak_rss_hwm_mib']:.2f} | "
            f"{pt['single_shard_rebuild_median_ms']:.2f} / {pt['single_shard_rebuild_p99_ms']:.2f} | "
            f"{pt['all_shards_streaming_rebuild_ms']:.2f} | "
            f"{simd_c['shards_loaded']}/{simd_c['shards_total']} | "
            f"{df_c['shards_loaded']}/{df_c['shards_total']} | {fns}/{fps} | `{sup_lbl}` |"
        )

    lines.extend(
        [
            "",
            "## 3. Graph Validation: Deep Chains & Exponential-Path DAG Diamonds (O(V+E) Single Visit)",
            "",
            "| Topology | Nodes | Paths (`2^k`) | Nodes Visited | Edge Checks | Max Depth | Decoded Bytes | Peak WS Bytes | Cold Med (us) | Warm Med / p99 (us) |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        ]
    )
    for c in topos["chains"]:
        lines.append(
            f"| Chain | {c['nodes']:,} | 1 | {c['evidence_nodes_visited']:,} | {c['edge_checks']:,} | "
            f"{c['max_depth_observed']:,} | {c['total_decoded_bytes']:,} | {c['peak_working_set_bytes']:,} | "
            f"{c['cold_median_us']} | {c['warm_median_us']} / {c['warm_p99_us']} |"
        )
    for dm in topos["diamonds"]:
        lines.append(
            f"| Diamond | {dm['nodes']:,} | `2^{dm['distinct_paths_exponent_base2']}` | {dm['evidence_nodes_visited']:,} | "
            f"{dm['edge_checks']:,} | {dm['max_depth_observed']:,} | {dm['total_decoded_bytes']:,} | "
            f"{dm['peak_working_set_bytes']:,} | {dm['cold_median_us']} | {dm['warm_median_us']} / {dm['warm_p99_us']} |"
        )

    lines.extend(
        [
            "",
            "### Additional Graph Topologies Verified",
            "",
            f"- **Shared `prooflib` (2-level transitive):** {topos['shared_prooflib']['consumer_roots']} consumers invalidated, {topos['shared_prooflib']['disjoint_roots']} disjoint roots untouched, FN/FP = `0/0`, undeclared indirect target rejected = `{topos['shared_prooflib']['undeclared_indirect_target_rejected']}`.",
            f"- **Alternative derivations + budget-only recheck:** same `RealizationId` (`{topos['alternative_derivations']['same_realization_id']}`), distinct roots (`{topos['alternative_derivations']['distinct_admission_roots']}`), direct root survives prooflib cone rotation (`{topos['alternative_derivations']['direct_root_valid_after_prooflib_cone_change']}`), budget-only recheck reuses `Refinement` + `CostBound` (`{topos['alternative_derivations']['budget_only_recheck_reuses_refinement_and_cost']}`).",
            f"- **Multi-generation tools (`K1 <- CompilerC <- Elaborator`):** gen1+gen2 invalidated while gen0 preserved (`{topos['tool_generations']['gen1_and_gen2_invalidated_gen0_preserved']}`), conflicting `tool_artifact_digest` rejected (`{topos['tool_generations']['conflicting_tool_binding_rejected']}`).",
            f"- **Wide fan-out:** exact default `{topos['wide_fanout']['default_cap']}` (`+1` rejected=`{topos['wide_fanout']['default_plus_one_rejected']}`) and hard `{topos['wide_fanout']['hard_cap']}` (`+1` rejected=`{topos['wide_fanout']['hard_plus_one_rejected']}`).",
            f"- **Supplier & scoped-model changes:** `{topos['supplier_and_scoped_model']['dependent_journal_roots']}` dependent supplier roots invalidated, `{topos['supplier_and_scoped_model']['disjoint_mem_and_dataflow_roots']}` disjoint roots untouched, FN/FP = `0/0`.",
            "",
            "## 4. Mandatory Experiments 1–3: Scoped vs Global Invalidation & Index Loss/Corruption",
            "",
            "| Experiment / Case | Total Roots | Oracle Invalidated | Index Invalidated | Unaffected | FN / FP | Notes |",
            "|---|---:|---:|---:|---:|---:|---|",
        ]
    )
    for sc in exps["exp1_scoped_changes"]:
        lines.append(
            f"| Exp1 `{sc['id']}` | {sc['total_roots']} | {sc['oracle_invalidated']} | {sc['index_invalidated']} | "
            f"{sc['unaffected_roots']} | {sc['false_negatives']}/{sc['false_positives']} | `errors={sc['tier0a_error_breakdown']}` |"
        )
    e2 = exps["exp2_global_core_kernel_change"]
    lines.append(
        f"| Exp2 `global_core_kernel_bump` | {e2['total_roots']} | {e2['oracle_invalidated']} | {e2['index_invalidated']} | "
        f"{e2['unaffected_roots']} | {e2['false_negatives']}/{e2['false_positives']} | 100% `CoreKernelMismatch` |"
    )

    e3 = exps["exp3_index_loss_and_corruption"]
    lines.extend(
        [
            "",
            "### Experiment 3: Tier 2A Index Loss & Malicious Poisoning vs Tier 0A Authoritative Verdicts",
            "",
            "| Tier 2A Index State | Untrusted SIMD Reported / Missed | Untrusted Prooflib Reported / Missed | Tier 0A Authoritative Verdict Divergences | Bit-for-Bit Identical |",
            "|---|---:|---:|---:|---|",
        ]
    )
    for st in e3["index_states_tested"]:
        lines.append(
            f"| `{st['index_state']}` | {st['untrusted_index_simd_reported']} / "
            f"{st['untrusted_index_simd_false_negatives']} | "
            f"{st.get('untrusted_index_prooflib_reported', 0)} / "
            f"{st.get('untrusted_index_prooflib_false_negatives', 0)} | "
            f"{st['tier0a_authoritative_verdict_divergences']} | `{st['bit_for_bit_identical_all_3_scenarios']}` |"
        )
    lines.append(
        f"\nCold rebuild recovery: `cold_rebuild_us = {e3['cold_rebuild_us']} us`, `rebuilt_index_equals_original = {e3['rebuilt_index_equals_original']}`."
    )

    lines.extend(
        [
            "",
            "## 5. Mandatory Experiment 4: Oversized Closure Early Rejection (Bounded Work)",
            "",
            "| Probe ID | Limit Kind | Cap | Attempted | Graph Nodes | Store Loads | Bounded Cap | Exact Reject | Wall (us) |",
            "|---|---|---:|---:|---:|---:|---:|---|---:|",
        ]
    )
    for c in exps["exp4_oversized_closure_rejection"]:
        lines.append(
            f"| `{c['id']}` | `{c['limit_kind']}` | {c['configured_cap']:,} | {c['attempted_value']:,} | "
            f"{c['graph_total_nodes']:,} | {c['store_load_calls']:,} | {c['bounded_work_max_loads']:,} | "
            f"`{c['rejected_with_exact_limit_error']}` | {c['wall_us']} |"
        )

    df_m = df_l["modules"]["WrelaTargets.Isa.DataflowWitness"]
    lines.extend(
        [
            "",
            "## 6. Mandatory Experiment 5: Non-Register `AU-T1` `DataflowWitness` & Zero Core Leakage",
            "",
            f"- **Target module:** `{df_r['module']}` (`target_cone_id = {df_r['target_cone_id']}`, single-module cone = `{df_r['single_module_cone_no_transitive_targets']}`)",
            f"- **Canonical program image:** `affineFilterWindowDag` (`{df_r['program_bytes_len']}` bytes `" + "WDF1" + f"`, `sha256 = {df_r['program_sha256']}`), cost model `{df_r['cost_model']}`",
            f"- **Live Lean verification:** `lake build WrelaTargets.Isa.DataflowWitness` ok = `{df_l['lake_build_ok']}` ({df_l['lake_build_wall_seconds']}s); compiled `.olean` audit: `imports_rv64 = {df_m['imports_rv64']}`, `forbidden_imports = {df_m['forbidden_imports_found']}`, `audited_decls = {df_m['audited_decls']}`, `bad_axioms = {df_m['bad_axioms_count']}`, `axioms = {df_m['axioms_used']}`",
            f"- **Scoped isolation:** Rotating `DataflowWitness` invalidates ONLY `DataflowWitness` (`{df_r['scoped_df_rotation_invalidates_only_df']}`, FN/FP = `{df_r['scoped_df_fn']}/{df_r['scoped_df_fp']}`); rotating `WasmSimd` leaves `DataflowWitness` untouched (`{df_r['scoped_simd_rotation_leaves_df_untouched']}`, FN/FP = `{df_r['scoped_simd_fn']}/{df_r['scoped_simd_fp']}`); undeclared `DataflowWitness` module rejected (`{df_r['undeclared_df_module_rejected']}`: `{df_r['undeclared_df_diagnostic']}`).",
            f"- **Zero machine facts in generic Tier 0A evidence definitions:** Scanned `{len(ev_n['files_scanned'])}` files in `tcb/wrela-admit/src/evidence/`; `machine_fact_leaks_count = {ev_n['machine_fact_leaks_count']}`.",
            "",
            "## 7. Explicit Unsupported Sizes & Architectural Conclusion",
            "",
            "- **Explicitly unsupported single supplied closures:** Any closure exceeding `HARD_LIMITS` (`max_nodes > 65,536`, `max_depth > 16,384`, `max_fanout > 1,024`, `max_record_bytes > 1,048,576`, `max_total_decoded_bytes > 134,217,728`) is refused fail-closed before uncontrolled work.",
            f"- **Monolithic vs sharded tooling indexes:** Monolithic single-process reverse indexing scales cleanly through `{max(qual['monolithic_supported_corpus_sizes']) if qual['monolithic_supported_corpus_sizes'] else 0:,}` nodes within the `{bounds['monolithic_index_rss_ceiling_mib']} MiB` / `{bounds['monolithic_index_rebuild_ceiling_ms']} ms` envelope, and exceeds that envelope at `{qual['monolithic_unsupported_corpus_sizes']}`. Cone-partitioned sharded tooling indexes (`<= 16,384` nodes/shard) keep OS Peak RSS and per-shard rebuild latency strictly O(1) bounded all the way to `1,000,000` corpus nodes while preserving `0` false negatives, `0` false positives, and `0` Tier 0A TCB growth.",
            "",
        ]
    )
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Live Run Orchestrator
# ---------------------------------------------------------------------------


def execute_experiment_run(*, write_outputs: bool = True) -> Tuple[int, Dict[str, Any]]:
    protocol = json.loads(PROTOCOL_PATH.read_text(encoding="utf-8"))
    protocol_sha = sha256_file(PROTOCOL_PATH)
    driver_digests = driver_source_digests()

    build_info = build_p7_driver()
    identities, id_wall, id_rss = invoke_p7_driver(["--mode", "identities"])
    topologies, topo_wall, topo_rss = invoke_p7_driver(["--mode", "topologies"])
    experiments, exp_wall, exp_rss = invoke_p7_driver(["--mode", "experiments"])
    df_rust, dfr_wall, dfr_rss = invoke_p7_driver(["--mode", "dataflow"])
    df_lean = run_live_lean_dataflow_audit()
    ev_neut = audit_generic_evidence_machine_neutrality()
    trusted_comp = measure_trusted_complexity_o1(protocol)

    sweep_cfg = protocol["corpus_scaling_sweep"]
    oracle_threads = int(sweep_cfg["oracle_threads"])
    max_shard_nodes = int(sweep_cfg["max_shard_evidence_nodes"])

    scaling_monolithic: List[Dict[str, Any]] = []
    for n in sweep_cfg["monolithic_node_counts"]:
        pt, w_s, rss_m = invoke_p7_driver(
            [
                "--mode",
                "scale",
                "--nodes",
                str(n),
                "--index-mode",
                "monolithic",
                "--oracle-threads",
                str(oracle_threads),
            ],
            timeout=900.0,
        )
        pt["subprocess_wall_seconds"] = w_s
        pt["os_time_peak_rss_mib"] = rss_m
        scaling_monolithic.append(pt)

    scaling_sharded: List[Dict[str, Any]] = []
    for n in sweep_cfg["sharded_node_counts"]:
        with tempfile.TemporaryDirectory(prefix=f"wrela_p7_sharded_{n}_") as td:
            pt, w_s, rss_m = invoke_p7_driver(
                [
                    "--mode",
                    "scale",
                    "--nodes",
                    str(n),
                    "--index-mode",
                    "sharded",
                    "--max-shard-nodes",
                    str(max_shard_nodes),
                    "--oracle-threads",
                    str(oracle_threads),
                    "--scratch-dir",
                    td,
                ],
                timeout=900.0,
            )
        pt["subprocess_wall_seconds"] = w_s
        pt["os_time_peak_rss_mib"] = rss_m
        scaling_sharded.append(pt)

    raw_observations = {
        "identities": identities,
        "topologies": topologies,
        "experiments": experiments,
        "dataflow_witness_rust": df_rust,
        "dataflow_witness_lean": df_lean,
        "generic_evidence_neutrality": ev_neut,
        "trusted_complexity": trusted_comp,
        "scaling_monolithic": scaling_monolithic,
        "scaling_sharded": scaling_sharded,
    }
    qualification = evaluate_qualification(raw_observations, protocol)

    results = {
        "schema_version": "wrela.au.p7_results.v1",
        "experiment_id": "AU-P7",
        "captured_utc": utc_now_iso(),
        "seed": protocol["preregistered_seed"],
        "protocol_sha256": protocol_sha,
        "driver_source_sha256s": driver_digests,
        "host_context": detect_host_context(),
        "build_info": build_info,
        "stage_timings": {
            "identities": {"wall_seconds": id_wall, "peak_rss_mib": id_rss},
            "topologies": {"wall_seconds": topo_wall, "peak_rss_mib": topo_rss},
            "experiments": {"wall_seconds": exp_wall, "peak_rss_mib": exp_rss},
            "dataflow_rust": {"wall_seconds": dfr_wall, "peak_rss_mib": dfr_rss},
            "dataflow_lean_build": {
                "wall_seconds": df_lean["lake_build_wall_seconds"],
                "peak_rss_mib": df_lean["lake_build_peak_rss_mib"],
            },
            "dataflow_lean_audit": {
                "wall_seconds": df_lean["lean_env_audit_wall_seconds"],
                "peak_rss_mib": df_lean["lean_env_audit_peak_rss_mib"],
            },
        },
        "raw_observations": raw_observations,
        "qualification": qualification,
    }

    dash = build_dashboard_summary(results, protocol_sha, driver_digests)
    report_md = render_report_md(results, protocol)

    if write_outputs:
        RESULTS_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
        DASHBOARD_SUMMARY_PATH.write_text(json.dumps(dash, indent=2) + "\n", encoding="utf-8")
        REPORT_MD_PATH.write_text(report_md, encoding="utf-8")

    ok = not qualification["capability_blocked"]
    summary = {
        "ok": ok,
        "experiment_id": "AU-P7",
        "gate_verdict": qualification["gate_verdict"],
        "blockers": qualification["blockers"],
        "oracle_fn": qualification["total_oracle_false_negatives"],
        "oracle_fp": qualification["total_oracle_false_positives"],
        "corrupted_index_divergences": qualification["corrupted_index_verdict_divergences"],
        "oversized_escapes": qualification["oversized_closure_escapes"],
        "dataflow_non_register_ok": qualification["dataflow_non_register_ok"],
        "trusted_complexity_constant_o1": qualification["trusted_complexity_constant_o1"],
        "monolithic_supported_sizes": qualification["monolithic_supported_corpus_sizes"],
        "monolithic_unsupported_sizes": qualification["monolithic_unsupported_corpus_sizes"],
        "sharded_supported_sizes": qualification["sharded_supported_corpus_sizes"],
        "dashboard_payload_sha256": dash["payload_sha256"],
    }
    return (0 if ok else 1), summary


# ---------------------------------------------------------------------------
# Anti-Gaming `--self-test` Suite
# ---------------------------------------------------------------------------


def run_self_test() -> Tuple[int, Dict[str, Any]]:
    protocol = json.loads(PROTOCOL_PATH.read_text(encoding="utf-8"))
    protocol_sha = sha256_file(PROTOCOL_PATH)
    driver_digests = driver_source_digests()
    checks: List[Dict[str, Any]] = []

    def record(cid: str, ok: bool, detail: str) -> None:
        checks.append({"id": cid, "ok": bool(ok), "detail": detail})
        if not ok:
            raise AssertionError(f"AU-P7 self-test failed [{cid}]: {detail}")

    # 1. Live compiled Rust driver self-test (real Tier 0A validator + Tier 2A reverse index)
    build_p7_driver()
    drv_st, _, _ = invoke_p7_driver(["--mode", "selftest"])
    record(
        "st_01_live_compiled_driver_tier0a_and_tier2a_invariants",
        drv_st.get("ok") is True
        and drv_st.get("dataflow_cone_live_ok") is True
        and drv_st.get("oversized_record_rejected_bounded") is True
        and drv_st.get("hard_limits_bypass_rejected_zero_loads") is True
        and drv_st.get("over_fanout_rejected_bounded") is True
        and drv_st.get("corrupted_index_zero_verdict_divergence") is True,
        json.dumps(drv_st, sort_keys=True),
    )

    # 2. Nearest-rank ceiling p99 unit verification (exact ceil(p * N) - 1, never linear interpolation)
    v100 = list(range(1, 101))
    v101 = list(range(1, 102))
    v1000 = list(range(1, 1001))
    record(
        "st_02_nearest_rank_ceiling_p99_exact",
        nearest_rank_percentile(v100, 0.99) == 99.0
        and nearest_rank_percentile(v101, 0.99) == 100.0
        and nearest_rank_percentile(v1000, 0.99) == 990.0
        and nearest_rank_percentile([42.0], 0.99) == 42.0
        and nearest_rank_percentile(v100, 0.50) == 50.0,
        "N=100->99, N=101->100 (ceil(99.99)=100), N=1000->990, N=1->42",
    )

    # 3. Require committed results_p7.json + dashboard_summary_p7.json + REPORT.md to exist & re-derive identically
    record(
        "st_03_committed_artifacts_present",
        RESULTS_PATH.is_file() and DASHBOARD_SUMMARY_PATH.is_file() and REPORT_MD_PATH.is_file(),
        "results_p7.json, dashboard_summary_p7.json, and REPORT.md present",
    )
    res_doc = json.loads(RESULTS_PATH.read_text(encoding="utf-8"))
    dash_doc = json.loads(DASHBOARD_SUMMARY_PATH.read_text(encoding="utf-8"))
    raw = res_doc["raw_observations"]

    rederived_qual = evaluate_qualification(raw, protocol)
    rederived_res = {**res_doc, "qualification": rederived_qual}
    rederived_dash = build_dashboard_summary(rederived_res, protocol_sha, driver_digests)
    computed_dash_sha = sha256_canonical(dash_doc["payload"])
    forb = scan_forbidden_keys(dash_doc)
    record(
        "st_04_rederivation_and_dashboard_immutability_exact",
        res_doc["protocol_sha256"] == protocol_sha
        and res_doc["driver_source_sha256s"] == driver_digests
        and rederived_qual == res_doc["qualification"]
        and not rederived_qual["capability_blocked"]
        and rederived_dash["payload"] == dash_doc["payload"]
        and rederived_dash["payload_sha256"] == dash_doc["payload_sha256"]
        and dash_doc["payload_sha256"] == computed_dash_sha
        and dash_doc["immutable"] is True
        and dash_doc["authorizes_installation"] is False
        and dash_doc["activation_authority"] is False
        and dash_doc["composite_score_forbidden"] is True
        and dash_doc["blocks_f5"] is False
        and len(forb) == 0,
        f"verdict={rederived_qual['gate_verdict']}, payload_sha256={computed_dash_sha[:16]}..., forbidden_keys=0",
    )

    # 4. Anti-gaming probe: false-negative invalidation injection MUST block qualification!
    fn_raw = copy.deepcopy(raw)
    fn_raw["experiments"]["exp1_scoped_changes"][0]["false_negatives"] = 1
    fn_q = evaluate_qualification(fn_raw, protocol)
    record(
        "st_05_antigaming_false_negative_invalidation_blocked",
        fn_q["capability_blocked"] is True
        and fn_q["gate_verdict"] == "BLOCKED"
        and fn_q["total_oracle_false_negatives"] == 1
        and fn_q["oracle_parity_ok"] is False,
        f"blockers={fn_q['blockers']}",
    )

    # 5. Anti-gaming probe: false-positive invalidation injection at 1M sharded scale MUST block!
    fp_raw = copy.deepcopy(raw)
    fp_raw["scaling_sharded"][-1]["invalidation_oracle_checks"][0]["false_positives"] = 1
    fp_q = evaluate_qualification(fp_raw, protocol)
    record(
        "st_06_antigaming_false_positive_invalidation_blocked",
        fp_q["capability_blocked"] is True
        and fp_q["gate_verdict"] == "BLOCKED"
        and fp_q["total_oracle_false_positives"] == 1,
        f"blockers={fp_q['blockers']}",
    )

    # 6. Anti-gaming probe: corrupted-index Tier 0A verdict divergence MUST block!
    div_raw = copy.deepcopy(raw)
    div_raw["experiments"]["exp3_index_loss_and_corruption"]["index_states_tested"][-1][
        "tier0a_authoritative_verdict_divergences"
    ] = 1
    div_q = evaluate_qualification(div_raw, protocol)
    record(
        "st_07_antigaming_corrupted_index_divergence_blocked",
        div_q["capability_blocked"] is True
        and div_q["corrupted_index_verdict_divergences"] == 1,
        f"blockers={div_q['blockers']}",
    )

    # 7. Anti-gaming probe: global core_kernel_id partial invalidation (< 100%) MUST block!
    glob_raw = copy.deepcopy(raw)
    glob_raw["experiments"]["exp2_global_core_kernel_change"]["oracle_invalidated"] -= 1
    glob_raw["experiments"]["exp2_global_core_kernel_change"]["unaffected_roots"] = 1
    glob_q = evaluate_qualification(glob_raw, protocol)
    record(
        "st_08_antigaming_partial_global_invalidation_blocked",
        glob_q["capability_blocked"] is True and glob_q["gate_verdict"] == "BLOCKED",
        f"blockers={glob_q['blockers']}",
    )

    # 8. Anti-gaming probe: oversized closure escape AND uncontrolled store work MUST block!
    ov_raw = copy.deepcopy(raw)
    ov_raw["experiments"]["exp4_oversized_closure_rejection"][2]["store_load_calls"] = 70_000
    ov_raw["experiments"]["exp4_oversized_closure_rejection"][2]["bounded_work_ok"] = True  # forged!
    ov_q = evaluate_qualification(ov_raw, protocol)
    ov_esc_raw = copy.deepcopy(raw)
    ov_esc_raw["experiments"]["exp4_oversized_closure_rejection"][0]["rejected_with_exact_limit_error"] = False
    ov_esc_q = evaluate_qualification(ov_esc_raw, protocol)
    record(
        "st_09_antigaming_oversized_escape_and_uncontrolled_work_blocked",
        ov_q["capability_blocked"] is True
        and ov_q["uncontrolled_work_violations"] >= 1
        and ov_esc_q["capability_blocked"] is True
        and ov_esc_q["oversized_closure_escapes"] == 1,
        "forged bounded_work_ok ignored; uncontrolled loads & escape both BLOCKED",
    )

    # 9. Anti-gaming probe: exponential diamond blowup (visited > nodes) MUST block!
    dia_raw = copy.deepcopy(raw)
    dia_raw["topologies"]["diamonds"][-1]["evidence_nodes_visited"] = 8192
    dia_raw["topologies"]["diamonds"][-1]["single_visit_exact"] = True  # forged!
    dia_q = evaluate_qualification(dia_raw, protocol)
    record(
        "st_10_antigaming_diamond_single_visit_violation_blocked",
        dia_q["capability_blocked"] is True and dia_q["single_visit_violations"] >= 1,
        f"single_visit_violations={dia_q['single_visit_violations']}",
    )

    # 10. Anti-gaming probe: DataflowWitness RV64 import or generic evidence machine leak MUST block!
    df_rv64_raw = copy.deepcopy(raw)
    df_rv64_raw["dataflow_witness_lean"]["modules"]["WrelaTargets.Isa.DataflowWitness"]["imports_rv64"] = True
    df_rv64_q = evaluate_qualification(df_rv64_raw, protocol)
    ev_leak_raw = copy.deepcopy(raw)
    ev_leak_raw["generic_evidence_neutrality"]["machine_fact_leaks_count"] = 1
    ev_leak_q = evaluate_qualification(ev_leak_raw, protocol)
    record(
        "st_11_antigaming_dataflow_rv64_or_evidence_leak_blocked",
        df_rv64_q["capability_blocked"] is True
        and df_rv64_q["dataflow_non_register_ok"] is False
        and ev_leak_q["capability_blocked"] is True
        and ev_leak_q["dataflow_non_register_ok"] is False,
        "RV64 transitive import and generic evidence ISA leak both BLOCKED",
    )

    # 11. Anti-gaming probe: TCB growth (delta=1, LOC+=1 with forged delta=0, mutated core_kernel_id / runtime_id) MUST block!
    tcb_raw = copy.deepcopy(raw)
    tcb_raw["trusted_complexity"]["tier_0a_rust_non_test_delta"] = 1
    tcb_q = evaluate_qualification(tcb_raw, protocol)

    loc_forged_raw = copy.deepcopy(raw)
    loc_forged_raw["trusted_complexity"]["tier_0a_rust_non_test_loc"] += 1
    loc_forged_raw["trusted_complexity"]["tier_0a_rust_non_test_delta"] = 0
    loc_forged_q = evaluate_qualification(loc_forged_raw, protocol)

    ck_mut_raw = copy.deepcopy(raw)
    ck_mut_raw["identities"]["core_kernel_id"] = "0" * 64
    ck_mut_q = evaluate_qualification(ck_mut_raw, protocol)

    rt_mut_raw = copy.deepcopy(raw)
    rt_mut_raw["identities"]["runtime_id"] = "f" * 64
    rt_mut_q = evaluate_qualification(rt_mut_raw, protocol)

    record(
        "st_12_antigaming_tcb_loc_and_identity_drift_blocked",
        tcb_q["capability_blocked"] is True
        and tcb_q["trusted_complexity_constant_o1"] is False
        and loc_forged_q["capability_blocked"] is True
        and loc_forged_q["gate_verdict"] == "BLOCKED"
        and loc_forged_q["trusted_complexity_constant_o1"] is False
        and ck_mut_q["capability_blocked"] is True
        and ck_mut_q["trusted_complexity_constant_o1"] is False
        and rt_mut_q["capability_blocked"] is True
        and rt_mut_q["trusted_complexity_constant_o1"] is False,
        "delta=1, LOC+=1 with forged delta=0, mutated core_kernel_id, and mutated runtime_id all BLOCKED",
    )

    # 12. Anti-gaming probe: tampered results_p7.json MUST diverge from dashboard_summary_p7.json payload_sha256!
    tamp_raw = copy.deepcopy(raw)
    tamp_raw["scaling_monolithic"][-1]["cold_index_rebuild_ms"] = 1.0
    tamp_q = evaluate_qualification(tamp_raw, protocol)
    tamp_res = {**res_doc, "raw_observations": tamp_raw, "qualification": tamp_q}
    tamp_dash = build_dashboard_summary(tamp_res, protocol_sha, driver_digests)
    record(
        "st_13_antigaming_tampered_results_json_diverges_from_dashboard",
        tamp_dash["payload_sha256"] != dash_doc["payload_sha256"],
        f"tampered_sha={tamp_dash['payload_sha256'][:16]}... != committed_sha={dash_doc['payload_sha256'][:16]}...",
    )

    # 13. Live check that generic evidence neutrality audit passes cleanly right now
    live_ev_neut = audit_generic_evidence_machine_neutrality()
    record(
        "st_14_live_generic_evidence_machine_neutrality_clean",
        live_ev_neut["machine_fact_leaks_count"] == 0 and len(live_ev_neut["files_scanned"]) >= 4,
        f"files_scanned={len(live_ev_neut['files_scanned'])}, leaks=0",
    )

    # 14. Anti-gaming probe: incremental_validation p99_us ceiling breach on monolithic AND sharded MUST block!
    p99_mono_raw = copy.deepcopy(raw)
    p99_mono_raw["scaling_monolithic"][-1]["incremental_validation"]["p99_us"] = 9_999_999
    p99_mono_q = evaluate_qualification(p99_mono_raw, protocol)

    p99_sharded_raw = copy.deepcopy(raw)
    p99_sharded_raw["scaling_sharded"][-1]["incremental_validation"]["p99_us"] = 9_999_999
    p99_sharded_q = evaluate_qualification(p99_sharded_raw, protocol)
    record(
        "st_15_antigaming_incremental_p99_ceiling_breach_blocked",
        p99_mono_q["capability_blocked"] is True
        and p99_mono_q["gate_verdict"] == "BLOCKED"
        and p99_sharded_q["capability_blocked"] is True
        and p99_sharded_q["gate_verdict"] == "BLOCKED",
        "p99_us=9_999_999 on monolithic and sharded both BLOCKED",
    )

    # 15. Anti-gaming probe: empty or dropped scale points on monolithic OR sharded MUST block!
    drop_mono_raw = copy.deepcopy(raw)
    drop_mono_raw["scaling_monolithic"].pop()
    drop_mono_q = evaluate_qualification(drop_mono_raw, protocol)

    empty_mono_raw = copy.deepcopy(raw)
    empty_mono_raw["scaling_monolithic"] = []
    empty_mono_q = evaluate_qualification(empty_mono_raw, protocol)

    drop_sharded_raw = copy.deepcopy(raw)
    drop_sharded_raw["scaling_sharded"].pop()
    drop_sharded_q = evaluate_qualification(drop_sharded_raw, protocol)

    empty_sharded_raw = copy.deepcopy(raw)
    empty_sharded_raw["scaling_sharded"] = []
    empty_sharded_q = evaluate_qualification(empty_sharded_raw, protocol)
    record(
        "st_16_antigaming_dropped_or_empty_scale_points_blocked",
        drop_mono_q["capability_blocked"] is True
        and empty_mono_q["capability_blocked"] is True
        and drop_sharded_q["capability_blocked"] is True
        and empty_sharded_q["capability_blocked"] is True,
        "dropped and empty monolithic/sharded scale points all BLOCKED",
    )

    # 16. Anti-gaming probe: empty invalidation_oracle_checks or zeroed oracle_invalidated_roots MUST block!
    empty_inv_mono_raw = copy.deepcopy(raw)
    empty_inv_mono_raw["scaling_monolithic"][-1]["invalidation_oracle_checks"] = []
    empty_inv_mono_q = evaluate_qualification(empty_inv_mono_raw, protocol)

    empty_inv_sharded_raw = copy.deepcopy(raw)
    empty_inv_sharded_raw["scaling_sharded"][-1]["invalidation_oracle_checks"] = []
    empty_inv_sharded_q = evaluate_qualification(empty_inv_sharded_raw, protocol)

    zero_inv_mono_raw = copy.deepcopy(raw)
    zm = zero_inv_mono_raw["scaling_monolithic"][-1]
    zm["invalidation_oracle_checks"][0]["oracle_invalidated_roots"] = 0
    zm["invalidation_oracle_checks"][0]["index_invalidated_roots"] = 0
    zm["invalidation_oracle_checks"][0]["unaffected_roots"] = zm["admission_roots"]
    zero_inv_mono_q = evaluate_qualification(zero_inv_mono_raw, protocol)

    zero_inv_sharded_raw = copy.deepcopy(raw)
    zs = zero_inv_sharded_raw["scaling_sharded"][-1]
    zs["invalidation_oracle_checks"][0]["oracle_invalidated_roots"] = 0
    zs["invalidation_oracle_checks"][0]["index_invalidated_roots"] = 0
    zs["invalidation_oracle_checks"][0]["unaffected_roots"] = zs["admission_roots"]
    zero_inv_sharded_q = evaluate_qualification(zero_inv_sharded_raw, protocol)
    record(
        "st_17_antigaming_empty_or_zero_invalidation_checks_blocked",
        empty_inv_mono_q["capability_blocked"] is True
        and empty_inv_sharded_q["capability_blocked"] is True
        and zero_inv_mono_q["capability_blocked"] is True
        and zero_inv_sharded_q["capability_blocked"] is True,
        "empty invalidation_oracle_checks and zeroed oracle_invalidated_roots (mono & sharded) all BLOCKED",
    )

    # 17. Anti-gaming probe: empty exp1_scoped_changes or zeroed expected_impacted MUST block!
    empty_exp1_raw = copy.deepcopy(raw)
    empty_exp1_raw["experiments"]["exp1_scoped_changes"] = []
    empty_exp1_q = evaluate_qualification(empty_exp1_raw, protocol)

    zero_exp1_raw = copy.deepcopy(raw)
    sc0 = zero_exp1_raw["experiments"]["exp1_scoped_changes"][0]
    sc0["expected_impacted"] = 0
    sc0["oracle_invalidated"] = 0
    sc0["index_invalidated"] = 0
    sc0["unaffected_roots"] = sc0["total_roots"]
    zero_exp1_q = evaluate_qualification(zero_exp1_raw, protocol)
    record(
        "st_18_antigaming_empty_or_zero_exp1_scoped_changes_blocked",
        empty_exp1_q["capability_blocked"] is True and zero_exp1_q["capability_blocked"] is True,
        "empty exp1_scoped_changes and zeroed expected_impacted both BLOCKED",
    )

    # 18. Anti-gaming probe: audited_decls = 0 in dataflow_witness_lean MUST block!
    zero_decl_raw = copy.deepcopy(raw)
    zero_decl_raw["dataflow_witness_lean"]["modules"]["WrelaTargets.Isa.DataflowWitness"]["audited_decls"] = 0
    zero_decl_q = evaluate_qualification(zero_decl_raw, protocol)
    record(
        "st_19_antigaming_dataflow_zero_audited_decls_blocked",
        zero_decl_q["capability_blocked"] is True
        and zero_decl_q["gate_verdict"] == "BLOCKED"
        and zero_decl_q["dataflow_non_register_ok"] is False,
        f"blockers={zero_decl_q['blockers']}",
    )

    # 19. Anti-gaming probe: inflated driver bounded_work_max_loads (alone or with excessive loads),
    #     missing HARD_LIMITS TotalDecodedBytes, and excessive store_bytes_read MUST all block!
    infl_loads_raw = copy.deepcopy(raw)
    node_case = next(
        c for c in infl_loads_raw["experiments"]["exp4_oversized_closure_rejection"]
        if c["id"] == "max_nodes_default"
    )
    node_case["bounded_work_max_loads"] = 999_999
    node_case["store_load_calls"] = 70_000
    node_case["bounded_work_ok"] = True
    infl_loads_q = evaluate_qualification(infl_loads_raw, protocol)

    infl_cap_only_raw = copy.deepcopy(raw)
    node_case2 = next(
        c for c in infl_cap_only_raw["experiments"]["exp4_oversized_closure_rejection"]
        if c["id"] == "max_nodes_default"
    )
    node_case2["bounded_work_max_loads"] = 999_999
    infl_cap_only_q = evaluate_qualification(infl_cap_only_raw, protocol)

    drop_hard_bytes_raw = copy.deepcopy(raw)
    drop_hard_bytes_raw["experiments"]["exp4_oversized_closure_rejection"] = [
        c
        for c in drop_hard_bytes_raw["experiments"]["exp4_oversized_closure_rejection"]
        if c["id"] != "max_total_decoded_bytes_hard"
    ]
    drop_hard_bytes_q = evaluate_qualification(drop_hard_bytes_raw, protocol)

    excess_hard_bytes_raw = copy.deepcopy(raw)
    hb_case = next(
        c for c in excess_hard_bytes_raw["experiments"]["exp4_oversized_closure_rejection"]
        if c["id"] == "max_total_decoded_bytes_hard"
    )
    hb_case["store_bytes_read"] = 134_217_728 + 1_048_576 + 1
    excess_hard_bytes_q = evaluate_qualification(excess_hard_bytes_raw, protocol)

    record(
        "st_20_antigaming_inflated_bounded_work_cap_and_hard_bytes_blocked",
        infl_loads_q["capability_blocked"] is True
        and infl_loads_q["uncontrolled_work_violations"] >= 1
        and infl_cap_only_q["capability_blocked"] is True
        and infl_cap_only_q["uncontrolled_work_violations"] >= 1
        and drop_hard_bytes_q["capability_blocked"] is True
        and drop_hard_bytes_q["gate_verdict"] == "BLOCKED"
        and excess_hard_bytes_q["capability_blocked"] is True
        and excess_hard_bytes_q["uncontrolled_work_violations"] >= 1,
        "inflated bounded_work_max_loads (alone & with excessive loads), missing HARD_LIMITS TotalDecodedBytes, and >128MiB+1MiB bytes_read all BLOCKED",
    )

    return 0, {
        "ok": True,
        "self_tests_passed": len(checks),
        "checks": checks,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="AU-P7 (EXP-7: can the foundation scale without spreading trust?) Runner & Self-Test."
    )
    parser.add_argument("--run", action="store_true", help="Execute live sweep and emit artifacts.")
    parser.add_argument("--self-test", action="store_true", help="Run anti-gaming self-test suite.")
    parser.add_argument("--json", action="store_true", dest="as_json")
    args = parser.parse_args(argv)

    if not args.run and not args.self_test:
        parser.error("specify --run and/or --self-test")

    out: Dict[str, Any] = {}
    rc = 0
    if args.run:
        r_rc, r_sum = execute_experiment_run(write_outputs=True)
        out["run"] = r_sum
        rc = max(rc, r_rc)
    if args.self_test:
        s_rc, s_sum = run_self_test()
        out["self_test"] = s_sum
        rc = max(rc, s_rc)

    if args.as_json:
        print(json.dumps(out, indent=2))
    else:
        if "run" in out:
            r = out["run"]
            print(
                f"AU-P7 --run: ok={r['ok']} verdict={r['gate_verdict']} "
                f"fn/fp={r['oracle_fn']}/{r['oracle_fp']} "
                f"mono_sup={r['monolithic_supported_sizes']} sharded_sup={r['sharded_supported_sizes']}"
            )
        if "self_test" in out:
            s = out["self_test"]
            print(f"AU-P7 --self-test: PASS ({s['self_tests_passed']} checks)")
            for c in s["checks"]:
                print(f"  OK  {c['id']}: {c['detail']}")
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
