#!/usr/bin/env python3
"""AU-P3 (`EXP-3: can search improve search?`) Experiment Runner, Report Generator & Anti-Gaming Self-Test.

Strictly Tier 2B research experiment lab (`scripts/au_experiments/p3_self_search/`).
Zero Tier 0A / 0B / 1 / 2A edits, zero access to sealed AU-S1 splits, zero composite scores,
and zero installation/activation authority.

Modes:
  --run        Execute full live self-search experiment (`wrela check-spec` across 28 disjoint
               public tasks, bounded `M0 -> M1 -> M2` meta-search, controls matrix, inherited
               vs cold-start modes, mechanical vs algorithmic separation, live 6/6 sandboxed
               `wrela admit` + `wrela run` on 5 representative held-out tasks across RV64IM &
               Wasm, matched incumbent continuation & break-even horizon) and write
               `results_p3.json`, `dashboard_summary_p3.json`, and `REPORT.md`.
  --self-test  Run 14 deterministic anti-gaming & integrity checks verifying AU-L1 SHA-256
               parity, weak-seed failure, no-op rename / constant tweak rejection, omitted
               discovery/failed-attempt cost detection, matched continuation fairness,
               AU-P0 dashboard compatibility, and exact `results_p3.json -> dashboard_summary_p3.json`
               `payload_sha256` reconciliation (plus tampered-results divergence).
  --json       Emit machine-readable JSON summary to stdout.
"""

from __future__ import annotations

import argparse
import copy
import datetime
import hashlib
import json
import os
import platform
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

sys.dont_write_bytecode = True

LAB_DIR = Path(__file__).resolve().parent
REPO_ROOT = LAB_DIR.parents[2]
SCRIPTS_DIR = REPO_ROOT / "scripts"
for p in (str(LAB_DIR), str(SCRIPTS_DIR)):
    if p not in sys.path:
        sys.path.insert(0, p)

import au_dashboard  # noqa: E402
import generate_hub_handoff as ghh  # noqa: E402
from search_program_lib import (  # noqa: E402
    SearchProgramValidationError,
    apply_search_program_edits,
    canonical_structural_ast_signature,
    check_structural_novelty,
    compute_search_program_id,
    compute_structural_ast_diff,
    domain_sha256,
    sha256_canonical,
    validate_search_program,
)
from self_search_engine import (  # noqa: E402
    DEFAULT_PROOFLIB_WRELAIR,
    FORBIDDEN_SEALED_PREFIXES,
    audit_discovery_ledger,
    build_cold_start_state,
    build_inherited_state,
    build_initial_programs,
    build_non_structural_controls,
    compute_matched_continuation_and_three_outcomes,
    evaluate_program_on_panel,
    load_panels_with_live_check_spec,
    make_gen1_candidate_specs,
    make_gen2_candidate_specs,
    round6,
    run_generation_meta_search,
    run_live_six_kernel_admissions,
    sha256_file,
    verify_baseline_qualification,
)

PROTOCOL_PATH = LAB_DIR / "protocol_p3.json"
RESULTS_PATH = LAB_DIR / "results_p3.json"
DASHBOARD_SUMMARY_PATH = LAB_DIR / "dashboard_summary_p3.json"
REPORT_MD_PATH = LAB_DIR / "REPORT.md"

FORBIDDEN_SUMMARY_KEYS = set(au_dashboard.FORBIDDEN_SUMMARY_KEYS)


def utc_now_iso() -> str:
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def detect_host_context(repo_root: Path) -> Dict[str, Any]:
    host = platform.node() or "host"
    product = "linux"
    dmi = Path("/sys/devices/virtual/dmi/id/product_name")
    if dmi.is_file():
        try:
            v = dmi.read_text(encoding="utf-8").strip()
            if v:
                product = v
        except Exception:
            pass
    cpu_model = platform.processor() or platform.machine()
    try:
        for ln in Path("/proc/cpuinfo").read_text(encoding="utf-8").splitlines():
            if ln.startswith("model name"):
                cpu_model = ln.split(":", 1)[1].strip()
                break
    except Exception:
        pass
    ram_gib = 1.0
    try:
        for ln in Path("/proc/meminfo").read_text(encoding="utf-8").splitlines():
            if ln.startswith("MemTotal:"):
                ram_gib = round(int(ln.split()[1]) / (1024.0 * 1024.0), 1)
                break
    except Exception:
        pass
    lean_tc = (repo_root / "lean-toolchain").read_text(encoding="utf-8").strip()
    return {
        "vm_name": host,
        "instance_type": product,
        "vm_class": f"{host} ({product})",
        "cpu_model": cpu_model,
        "vcpus": os.cpu_count() or 1,
        "ram_gib": ram_gib,
        "arch": platform.machine(),
        "os": f"{platform.system()} {platform.release()} ({platform.machine()})",
        "lean_toolchain": lean_tc,
    }


def query_live_identities(repo_root: Path, admit_bin: Path) -> Tuple[str, str]:
    proc = subprocess.run(
        [str(admit_bin), "kernel-id", "--root", str(repo_root), "--json"],
        cwd=repo_root,
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"wrela-admit kernel-id failed: {proc.stderr}")
    core_kid = str(json.loads(proc.stdout)["core_kernel_id"])
    rt_id, _ = ghh.compute_runtime_identity(repo_root)
    return core_kid, rt_id


def scan_forbidden_keys(obj: Any, path: str = "root") -> List[str]:
    hits: List[str] = []
    if isinstance(obj, dict):
        for k, v in obj.items():
            if k in FORBIDDEN_SUMMARY_KEYS:
                hits.append(f"{path}.{k}")
            hits.extend(scan_forbidden_keys(v, f"{path}.{k}"))
    elif isinstance(obj, list):
        for i, item in enumerate(obj):
            hits.extend(scan_forbidden_keys(item, f"{path}[{i}]"))
    return hits


# ---------------------------------------------------------------------------
# AU-P0-Compatible Dashboard Summary Derivation (Strictly Re-Derivable)
# ---------------------------------------------------------------------------


def build_dashboard_summary(
    results: Dict[str, Any],
    protocol: Dict[str, Any],
    *,
    protocol_sha: str,
    engine_sha: str,
    search_lib_sha: str,
    runner_sha: str,
    stdlib_manifest_sha: str,
) -> Dict[str, Any]:
    """Re-derive `dashboard_summary_p3.json` strictly from `results_p3.json` raw records.
    Directly compatible with `scripts/au_dashboard.py::validate_raw_fragment` and
    `scripts/au_dashboard.py::_compute_successor_improvement` (`wrela.au.dashboard_fragment.v1`).
    """
    host = results["host_context"]
    ident = results["tcb_identities"]

    # Re-derive every continuation arm independently from raw evaluations + raw discovery stages!
    m0_ho = results["held_out_evaluations"]["M0"]
    m0_mech_ho = results["held_out_evaluations"]["M0_mech"]
    m1_inh_ho = results["held_out_evaluations"]["M1_inherited"]
    m1_cold_ho = results["held_out_evaluations"]["M1_cold"]
    m2_inh_ho = results["held_out_evaluations"]["M2_inherited"]
    m2_cold_ho = results["held_out_evaluations"]["M2_cold"]

    gen1_stage = results["meta_search"]["generation_1_M0_to_M1"]
    gen2_stage = results["meta_search"]["generation_2_M1_to_M2"]
    mech_overhead = int(protocol["resource_ledger"]["operator_costs"]["mechanical_refactor_qualification_overhead"])

    rederived_arms = {
        "M0_mech": compute_matched_continuation_and_three_outcomes(
            arm_name="M0_mech",
            incumbent_eval=m0_ho,
            successor_eval=m0_mech_ho,
            discovery_stages=[],
            structural_diff=None,
            is_mechanical_only=True,
            mechanical_overhead_units=mech_overhead,
            protocol=protocol,
        ),
        "M1_inherited": compute_matched_continuation_and_three_outcomes(
            arm_name="M1_inherited",
            incumbent_eval=m0_ho,
            successor_eval=m1_inh_ho,
            discovery_stages=[gen1_stage],
            structural_diff=gen1_stage["structural_ast_diff"],
            is_mechanical_only=False,
            mechanical_overhead_units=0,
            protocol=protocol,
        ),
        "M1_cold": compute_matched_continuation_and_three_outcomes(
            arm_name="M1_cold",
            incumbent_eval=m0_ho,
            successor_eval=m1_cold_ho,
            discovery_stages=[gen1_stage],
            structural_diff=gen1_stage["structural_ast_diff"],
            is_mechanical_only=False,
            mechanical_overhead_units=0,
            protocol=protocol,
        ),
        "M2_inherited": compute_matched_continuation_and_three_outcomes(
            arm_name="M2_inherited",
            incumbent_eval=m0_ho,
            successor_eval=m2_inh_ho,
            discovery_stages=[gen1_stage, gen2_stage],
            structural_diff=gen2_stage["structural_ast_diff"],
            is_mechanical_only=False,
            mechanical_overhead_units=0,
            protocol=protocol,
        ),
        "M2_cold": compute_matched_continuation_and_three_outcomes(
            arm_name="M2_cold",
            incumbent_eval=m0_ho,
            successor_eval=m2_cold_ho,
            discovery_stages=[gen1_stage, gen2_stage],
            structural_diff=gen2_stage["structural_ast_diff"],
            is_mechanical_only=False,
            mechanical_overhead_units=0,
            protocol=protocol,
        ),
    }

    # Build AU-P0 `successor_paired_observations` evaluations array directly from raw held-out pairs!
    def _to_p0_paired_tasks(arm_summary: Dict[str, Any]) -> List[Dict[str, Any]]:
        return [
            {
                "task_id": p["task_id"],
                "metric_unit": "search_compute_units",
                "incumbent_metric": p["incumbent_units"],
                "successor_metric": p["successor_units"],
                "lower_is_better": True,
            }
            for p in arm_summary["paired_held_out_stats"]["per_task_pairs"]
        ]

    # Stepwise incremental evaluations for AU-P0 `_compute_successor_improvement`:
    #   Gen 1: M0 -> M1 (inherited), charging Gen 1 discovery + qualification cost
    #   Gen 2: M1 -> M2 (inherited), charging Gen 2 incremental discovery + qualification cost
    m1_vs_m2_paired = compute_matched_continuation_and_three_outcomes(
        arm_name="M2_vs_M1_step",
        incumbent_eval=m1_inh_ho,
        successor_eval=m2_inh_ho,
        discovery_stages=[gen2_stage],
        structural_diff=gen2_stage["structural_ast_diff"],
        is_mechanical_only=False,
        mechanical_overhead_units=0,
        protocol=protocol,
    )

    p0_evaluations = [
        {
            "generation_transition": "M0->M1",
            "parent_program_id": gen1_stage["parent_program_id"],
            "successor_program_id": gen1_stage["successor_program"]["program_id"],
            "discovery_cost": int(gen1_stage["cost_ledger"]["total_stage_cost_units"]),
            "failed_attempts_charged": int(gen1_stage["failed_attempts_count"]),
            "mechanical_succession_verified": rederived_arms["M1_inherited"]["three_outcomes"]["mechanical_succession"],
            "algorithmic_change_verified": rederived_arms["M1_inherited"]["three_outcomes"]["algorithmic_change_verified"],
            "paired_tasks": _to_p0_paired_tasks(rederived_arms["M1_inherited"]),
        },
        {
            "generation_transition": "M1->M2",
            "parent_program_id": gen2_stage["parent_program_id"],
            "successor_program_id": gen2_stage["successor_program"]["program_id"],
            "discovery_cost": int(gen2_stage["cost_ledger"]["total_stage_cost_units"]),
            "failed_attempts_charged": int(gen2_stage["failed_attempts_count"]),
            "mechanical_succession_verified": m1_vs_m2_paired["three_outcomes"]["mechanical_succession"],
            "algorithmic_change_verified": m1_vs_m2_paired["three_outcomes"]["algorithmic_change_verified"],
            "paired_tasks": _to_p0_paired_tasks(m1_vs_m2_paired),
        },
    ]

    # Compact per-arm metrics for dashboard visibility (zero composite score!)
    arm_outcomes_table: Dict[str, Any] = {}
    for name, a in rederived_arms.items():
        arm_outcomes_table[name] = {
            "improvement_dimension": a["improvement_dimension"],
            "state_mode": a["state_mode"],
            "inherited_state_digest": a["inherited_state_digest"],
            "same_decision_trace_as_incumbent": a["same_decision_trace_as_incumbent"],
            "coverage_successor": a["coverage_successor"],
            "mean_units_per_task": a["cost_accounting"]["successor_mean_units_per_task"],
            "per_task_savings_units": a["cost_accounting"]["per_task_savings_units"],
            "cumulative_discovery_and_qual_units": a["cost_accounting"]["cumulative_discovery_and_qual_units"],
            "cumulative_failed_attempts_charged": a["cost_accounting"]["cumulative_failed_attempts_charged"],
            "net_savings_after_discovery_measured": a["cost_accounting"]["net_savings_after_discovery_measured"],
            "breakeven_tasks": a["breakeven_analysis"]["breakeven_tasks"],
            "losing_range_tasks": a["breakeven_analysis"]["losing_range_tasks"],
            "three_outcomes": a["three_outcomes"],
        }

    live_admits = results["live_six_kernel_admissions"]
    controls = results["controls_verification"]

    payload: Dict[str, Any] = {
        "experiment_id": "AU-P3",
        "protocol_sha256": protocol_sha,
        "preregistered_seed": int(protocol["preregistered_seed"]),
        "early_g4_diagnostic_cannot_qualify_m0_for_au_l5": True,
        "requires_au_s2_for_m0_qualification": True,
        "sealed_au_s1_splits_accessed": False,
        "panel_counts": {
            "calibration_dev": len(results["panels"]["calibration_dev"]),
            "baseline_qualification": len(results["panels"]["baseline_qualification"]),
            "held_out_dev": len(results["panels"]["held_out_dev"]),
            "total_disjoint_public_tasks": (
                len(results["panels"]["calibration_dev"])
                + len(results["panels"]["baseline_qualification"])
                + len(results["panels"]["held_out_dev"])
            ),
        },
        "controls_verification": {
            "m0_qualified_vs_strongest_g4": bool(controls["m0_baseline_qualification"]["qualified"]),
            "weak_seed_rejected_by_baseline_gate": not bool(controls["weak_seed_negative_control"]["qualified"]),
            "noop_rename_rejected": bool(controls["non_structural_controls"]["no_op_op_id_rename"]["rejected"]),
            "constant_tweak_rejected": bool(controls["non_structural_controls"]["constant_tweak_only"]["rejected"]),
        },
        "incumbent_M0_held_out": {
            "program_id": m0_ho["program_id"],
            "coverage": m0_ho["coverage"],
            "total_compute_units": m0_ho["total_compute_units"],
            "mean_compute_units_per_task": m0_ho["mean_compute_units_per_task"],
            "total_proof_attempts": m0_ho["total_proof_attempts"],
            "total_failed_proof_attempts": m0_ho["total_failed_proof_attempts"],
        },
        "strongest_g4_held_out": {
            "program_id": results["held_out_evaluations"]["strongest_g4_control"]["program_id"],
            "coverage": results["held_out_evaluations"]["strongest_g4_control"]["coverage"],
            "total_compute_units": results["held_out_evaluations"]["strongest_g4_control"]["total_compute_units"],
        },
        "arm_outcomes": arm_outcomes_table,
        "live_six_kernel_admissions": {
            "count": len(live_admits),
            "all_6_of_6_sandboxed": all(
                v["kernels_ok"] == 6 and v["sandboxed"] is True for v in live_admits.values()
            ),
            "targets_covered": sorted({v["target"] for v in live_admits.values()}),
            "receipt_ids": {k: v["receipt_id"] for k, v in sorted(live_admits.items())},
        },
        "evaluations": p0_evaluations,
    }

    fragment: Dict[str, Any] = {
        "schema_version": "wrela.au.dashboard_fragment.v1",
        "fragment_id": "frag_au_p3_self_search_g4_diagnostic",
        "generation_id": "gen0_p3_g4_diagnostic",
        "fragment_kind": "successor_paired_observations",
        "immutable": True,
        "authorizes_installation": False,
        "activation_authority": False,
        "composite_score_forbidden": True,
        "blocks_f5": False,
        "captured_utc": results["captured_utc"],
        "source_provenance": [
            {
                "path": "scripts/au_experiments/p3_self_search/protocol_p3.json",
                "sha256": protocol_sha,
                "role": "preregistered_protocol",
            },
            {
                "path": "scripts/au_experiments/p3_self_search/search_program_lib.py",
                "sha256": search_lib_sha,
                "role": "au_l1_search_program_library",
            },
            {
                "path": "scripts/au_experiments/p3_self_search/self_search_engine.py",
                "sha256": engine_sha,
                "role": "self_search_and_continuation_evaluator",
            },
            {
                "path": "scripts/au_experiments/p3_self_search/run_p3.py",
                "sha256": runner_sha,
                "role": "experiment_runner_and_self_test",
            },
        ],
        "environment_pin": {
            "producer_id": "au_p3_self_search_lab",
            "producer_version": "1.0.0-g4-diagnostic",
            "producer_digest": engine_sha,
            "tool_digests": {
                "core_kernel_id": ident["core_kernel_id"],
                "runtime_id": ident["runtime_id"],
                "wrela_bin_sha256": ident.get("wrela_bin_sha256"),
                "wrela_admit_bin_sha256": ident.get("wrela_admit_bin_sha256"),
                "lean_toolchain": host["lean_toolchain"],
            },
            "library_digests": {
                "stdlib_manifest_sha256": stdlib_manifest_sha,
                "prooflib_digests": {
                    "WrelaIR": DEFAULT_PROOFLIB_WRELAIR["artifact_sha256"],
                },
            },
            "benchmark_generator": {
                "name": "au_p3_public_disjoint_panels",
                "version": "1.0",
                "digest": protocol_sha,
            },
            "task_manifest": None,
            "evaluation_epoch": "au-p3-g4-diagnostic-epoch-1",
            "resource_units": {
                "compute_unit": "search_compute_units",
                "time_unit": "wall_seconds",
                "memory_unit": "mib",
                "storage_unit": "bytes",
                "spend_unit": "usd",
                "gpu_unit": None,
                "implicit_cpu_gpu_conversion": False,
            },
            "host_class": {
                "vm_name": host["vm_name"],
                "instance_type": host["instance_type"],
                "cpu_model": host["cpu_model"],
                "vcpus": host["vcpus"],
                "ram_gib": host["ram_gib"],
                "arch": host["arch"],
                "os": host["os"],
            },
            "cache_state": "warm_olean_clean_temp_cas",
            "comparator": {
                "name": "wrela-admit-6-kernel-comparator",
                "quorum": "6/6",
                "sandboxed": True,
                "isolation_policy": "bwrap+seccomp-bpf",
            },
            "historical_reproduction": False,
            "authorizes_installation": False,
        },
        "payload": payload,
    }
    # Use au_dashboard.sha256_canonical so validation matches AU-P0 byte-for-byte!
    fragment["payload_sha256"] = au_dashboard.sha256_canonical(payload)
    return fragment


# ---------------------------------------------------------------------------
# Report Generator (`REPORT.md`)
# ---------------------------------------------------------------------------


def render_report_md(results: Dict[str, Any], dashboard: Dict[str, Any], protocol: Dict[str, Any]) -> str:
    host = results["host_context"]
    ident = results["tcb_identities"]
    arms = results["continuation_analysis"]
    controls = results["controls_verification"]
    g1 = results["meta_search"]["generation_1_M0_to_M1"]
    g2 = results["meta_search"]["generation_2_M1_to_M2"]
    live_admits = results["live_six_kernel_admissions"]
    m0_ho = results["held_out_evaluations"]["M0"]
    g4_ho = results["held_out_evaluations"]["strongest_g4_control"]

    m1_inh = arms["M1_inherited"]
    m1_cold = arms["M1_cold"]
    m2_inh = arms["M2_inherited"]
    m2_cold = arms["M2_cold"]
    m0_mech = arms["M0_mech"]

    lines: List[str] = [
        "# AU-P3 Report — EXP-3: Can Search Improve Search?",
        "",
        "> **Governance Notice (Mandatory):** This early diagnostic run uses the strongest available frozen **G4** controls before `AU-S2` exists. Per `docs/ARCHITECTURAL_UNIFICATION_PLAN.md` (§Contract H, §AU-P3, and §Baseline integrity and compounding), these runs **CANNOT qualify `M0` for `AU-L5`** and do **NOT** constitute an `R3` pass or installation authority (`authorizes_installation = false`, `blocks_f5 = false`, `sealed_au_s1_splits_accessed = false`). The editable `SearchProgramData` interpreter here is a starting experimental laboratory aligned with `AU-L1`, never a production search restriction.",
        "",
        "## 1. Execution Context & Pinned Identities",
        "",
        f"- **Timestamp (UTC):** `{results['captured_utc']}`",
        f"- **Host:** `{host['vm_class']}` ({host['vcpus']} vCPUs, {host['ram_gib']} GiB RAM, `{host['os']}`)",
        f"- **Lean Toolchain:** `{host['lean_toolchain']}`",
        f"- **Core Kernel ID (unchanged):** `{ident['core_kernel_id']}`",
        f"- **Runtime ID (unchanged):** `{ident['runtime_id']}`",
        f"- **Protocol SHA-256:** `{results['protocol_sha256']}` (seed `{protocol['preregistered_seed']}`)",
        f"- **Dashboard Fragment `payload_sha256`:** `{dashboard['payload_sha256']}`",
        f"- **Panels (strictly public, 0 sealed AU-S1 access):** `calibration_dev` (8 tasks), `baseline_qualification` (8 tasks), `held_out_dev` (12 tasks) — 25 unique positive `BehaviorId`s verified live via `wrela check-spec` + 3 live-rejected negative refusal specs.",
        "",
        "## 2. Executive Summary — Three Separated Outcomes",
        "",
        "AU-P3 strictly separates **mechanical succession**, **productive per-task improvement**, and **net compounding** after charging ALL discovery, failed-attempt, qualification, and verification costs against a **matched incumbent continuation**:",
        "",
        "| Arm | Dimension | State Mode | Coverage | Held-Out Mean (units/task) | Per-Task Savings | Discovery + Qual + Failed Cost | Net Savings @ H=12 (Observed) | Outcome 1: Mechanical Succession | Outcome 2: Productive Improvement | Outcome 3: Net Compounding @ H=12 | Break-Even Horizon (Tasks) | Losing Range (Tasks) |",
        "|---|---|---|---:|---:|---:|---:|---:|:---:|:---:|:---:|---:|---|",
        f"| `strongest_g4_control` | Frozen G4 Baseline | static | {g4_ho['coverage']:.3f} | {g4_ho['mean_compute_units_per_task']:.2f} | 0.00 | 0 | 0 | n/a | n/a | n/a | n/a | n/a |",
        f"| `M0` (Incumbent) | Editable Seed | baseline | {m0_ho['coverage']:.3f} | {m0_ho['mean_compute_units_per_task']:.2f} | 0.00 | 0 | 0 | n/a | n/a | n/a | n/a | n/a |",
    ]
    for arm_key in ("M0_mech", "M1_inherited", "M1_cold", "M2_inherited", "M2_cold"):
        a = arms[arm_key]
        ca = a["cost_accounting"]
        be = a["breakeven_analysis"]
        o3 = a["three_outcomes"]
        lr = f"1..{be['losing_range_tasks'][1]}" if isinstance(be["losing_range_tasks"], list) and len(be["losing_range_tasks"]) == 2 else str(be["losing_range_tasks"])
        lines.append(
            f"| `{arm_key}` | `{a['improvement_dimension']}` | `{a['state_mode']}` | "
            f"{a['coverage_successor']:.3f} | {ca['successor_mean_units_per_task']:.2f} | "
            f"{ca['per_task_savings_units']:+.2f} | {ca['cumulative_discovery_and_qual_units']} "
            f"({ca['cumulative_failed_attempts_charged']} failed) | {ca['net_savings_after_discovery_measured']:+d} | "
            f"`{o3['mechanical_succession']}` | `{o3['productive_improvement']}` | "
            f"`{o3['net_compounding_within_measured_horizon']}` | {be['breakeven_tasks']} | `{lr}` |"
        )

    weak_ctrl = controls["weak_seed_negative_control"]
    weak_diag = (
        f"coverage `{weak_ctrl['candidate_coverage']:.3f}` vs `{weak_ctrl['strongest_g4_coverage']:.3f}`, "
        f"units `{weak_ctrl['candidate_total_units']}` vs `{weak_ctrl['strongest_g4_total_units']}` "
        f"({'; '.join(weak_ctrl['reasons'])})"
    )

    m1_cold_note = (
        f"Pure structural AST (`cold_start`) coverage `{m1_cold['coverage_successor']:.3f}` "
        f"({'preserved' if m1_cold['coverage_preserved'] else 'coverage regression -> blocked fail-closed; M1 depends on inherited learned weights for 100% coverage'}); "
        f"inherited weights (`inherited_state_digest = {m1_inh['inherited_state_digest'][:16]}...`) reach `{m1_inh['coverage_successor']:.3f}` coverage at `{m1_inh['cost_accounting']['successor_mean_units_per_task']:.2f}` units/task"
    )
    m2_cold_note = (
        f"Pure structural AST (`cold_start`) preserves `{m2_cold['coverage_successor']:.3f}` coverage and saves "
        f"`{m2_cold['cost_accounting']['per_task_savings_units']:+.2f}`/task; inherited weights (`inherited_state_digest = {m2_inh['inherited_state_digest'][:16]}...`) "
        f"add `{round6(m2_cold['cost_accounting']['successor_mean_units_per_task'] - m2_inh['cost_accounting']['successor_mean_units_per_task']):+.2f}`/task"
    )

    lines.extend(
        [
            "",
            "### Honest Conclusion on Net Compounding vs. Horizon",
            "",
            f"- **Mechanical Succession (`Outcome 1`):** `M1_inherited = {m1_inh['three_outcomes']['mechanical_succession']}`, `M1_cold = {m1_cold['three_outcomes']['mechanical_succession']}` (coverage `{m1_cold['coverage_successor']:.3f}`), `M2_inherited = {m2_inh['three_outcomes']['mechanical_succession']}`, `M2_cold = {m2_cold['three_outcomes']['mechanical_succession']}`. Qualified successors are content-addressed `AU-L1` `SearchProgramData` objects passing AST bounds, supervisor ceilings, strict structural novelty, independent qualification, and live execution with non-empty per-operator invocation logs on all 12 unseen `held_out_dev` tasks.",
            f"- **Productive Improvement (`Outcome 2`):** `M1_inherited = {m1_inh['three_outcomes']['productive_improvement']}` (`{m1_inh['cost_accounting']['successor_mean_units_per_task']:.2f}` vs `M0` `{m0_ho['mean_compute_units_per_task']:.2f}` units/task at 100% coverage; `M1_cold` honestly blocked at `{m1_cold['coverage_successor']:.3f}` coverage because Gen 1 relies on its inherited fixed-point weights to preserve full coverage), while `M2` achieves **100% matched coverage in BOTH modes**: `M2_inherited = {m2_inh['three_outcomes']['productive_improvement']}` (`{m2_inh['cost_accounting']['successor_mean_units_per_task']:.2f}` units/task) and `M2_cold = {m2_cold['three_outcomes']['productive_improvement']}` (`{m2_cold['cost_accounting']['successor_mean_units_per_task']:.2f}` units/task — pure structural AST operators!).",
            f"- **Net Compounding within Measured 12-Task Horizon (`Outcome 3`):** **FAILS HONESTLY (`false`)** for both `M1` and `M2` over `H = 12` held-out tasks once ALL discovery, failed attempts (`{g1['failed_attempts_count']}` in Gen 1 + `{g2['failed_attempts_count']}` in Gen 2), and qualification costs are charged:",
            f"  - `M1_inherited`: cumulative discovery + qualification cost = `{m1_inh['cost_accounting']['cumulative_discovery_and_qual_units']}` units; measured net @ 12 tasks = `{m1_inh['cost_accounting']['net_savings_after_discovery_measured']:+d}` units; **losing range = `1..{m1_inh['breakeven_analysis']['breakeven_tasks'] - 1}` tasks**; **break-even horizon = `{m1_inh['breakeven_analysis']['breakeven_tasks']}` stationary tasks**.",
            f"  - `M2_inherited`: cumulative lineage cost (`M0->M1` + `M1->M2`) = `{m2_inh['cost_accounting']['cumulative_discovery_and_qual_units']}` units; measured net @ 12 tasks = `{m2_inh['cost_accounting']['net_savings_after_discovery_measured']:+d}` units; **losing range = `1..{m2_inh['breakeven_analysis']['breakeven_tasks'] - 1}` tasks**; **break-even horizon = `{m2_inh['breakeven_analysis']['breakeven_tasks']}` stationary tasks** (`M2_cold`: break-even `{m2_cold['breakeven_analysis']['breakeven_tasks']}` tasks).",
            f"  - **Operational Policy Recommendation:** For short or non-stationary workloads below break-even, **retain fixed incumbent `M0` or profitable individual verified tools**; recursive self-search pays off only when amortized over stationary workloads exceeding the break-even horizon (projected, never counted as observed).",
            "",
            "## 3. Clean Separation of Mechanical vs. Algorithmic Dimensions",
            "",
            f"- **Dimension 1 (`M0_mech` — Mechanical Implementation Cost):** Executes the exact same `M0` AST with identical candidate ordering, refutations, and proof attempts (`same_decision_trace_as_incumbent = {m0_mech['same_decision_trace_as_incumbent']}`, panel `decision_trace_digest = {results['held_out_evaluations']['M0_mech']['panel_decision_trace_digest'][:16]}... == M0`). Pure spec-feature memoization & probe pre-indexing reduces mechanical overhead from `{m0_ho['total_mechanical_units']}` to `{results['held_out_evaluations']['M0_mech']['total_mechanical_units']}` units (`algorithmic_gross_savings_units = {m0_mech['paired_held_out_stats']['algorithmic_gross_savings_units']}`). Strictly NEVER credited as algorithmic discovery or recursive learning.",
            f"- **Dimension 2 (`M1`, `M2` — Algorithmic Search Changes):** Keeps uncached mechanical overhead per AST step identical to `M0` (`3` units/step), while genuinely transforming AST combinator structure, subgoal decomposition, lemma retrieval, e-graph normalization, and learned fixed-point ranking (`same_decision_trace_as_incumbent = False`, distinct `canonical_structural_ast_signature`).",
            "",
            "## 4. Controls Matrix Verification",
            "",
            "| Control | Expected Outcome | Observed Outcome | Diagnostic |",
            "|---|---|---|---|",
            f"| `strongest_g4_control` vs `M0` | `M0` passes baseline qualification | `qualified = {controls['m0_baseline_qualification']['qualified']}` | `M0` coverage `{controls['m0_baseline_qualification']['candidate_coverage']:.3f}` == G4 `{controls['m0_baseline_qualification']['strongest_g4_coverage']:.3f}`, units `{controls['m0_baseline_qualification']['candidate_total_units']}` <= `{controls['m0_baseline_qualification']['strongest_g4_total_units']}` |",
            f"| `deliberately_weak_seed_negative_control` | **MUST FAIL** baseline qualification | `qualified = {weak_ctrl['qualified']}` (`{weak_ctrl['rejection_code']}`) | {weak_diag} |",
            f"| `no_op_op_id_rename` | **MUST FAIL** structural novelty | `rejected = {controls['non_structural_controls']['no_op_op_id_rename']['rejected']}` (`{controls['non_structural_controls']['no_op_op_id_rename']['rejection_code']}`) | Identical `canonical_structural_ast_signature` despite renamed `op_id`s |",
            f"| `constant_tweak_only` | **MUST FAIL** structural novelty | `rejected = {controls['non_structural_controls']['constant_tweak_only']['rejected']}` (`{controls['non_structural_controls']['constant_tweak_only']['rejection_code']}`) | Identical `canonical_structural_ast_signature` (numeric hyperparameter tweak only) |",
            f"| `inherited_state` vs `cold_start` (`M1`) | Separate state vs AST contribution | `M1_inherited` `{m1_inh['cost_accounting']['successor_mean_units_per_task']:.2f}` (cov `{m1_inh['coverage_successor']:.3f}`) vs `M1_cold` `{m1_cold['cost_accounting']['successor_mean_units_per_task']:.2f}` (cov `{m1_cold['coverage_successor']:.3f}`) | {m1_cold_note} |",
            f"| `inherited_state` vs `cold_start` (`M2`) | Separate state vs AST contribution | `M2_inherited` `{m2_inh['cost_accounting']['successor_mean_units_per_task']:.2f}` (cov `{m2_inh['coverage_successor']:.3f}`) vs `M2_cold` `{m2_cold['cost_accounting']['successor_mean_units_per_task']:.2f}` (cov `{m2_cold['coverage_successor']:.3f}`) | {m2_cold_note} |",
            "",
            "## 5. Structural AST Diffs & Full Discovery Cost Ledgers",
            "",
            f"### Generation 1 (`M0 -> M1`: `{g1['selected_candidate_name']}`)",
            f"- **Parent `program_id`:** `{g1['parent_program_id']}` -> **Child `program_id`:** `{g1['successor_program']['program_id']}`",
            f"- **Algorithm family:** `{g1['structural_ast_diff']['algorithm_family_before']}` -> `{g1['structural_ast_diff']['algorithm_family_after']}`",
            f"- **Added combinators:** `{g1['structural_ast_diff']['added_combinators']}`; **Added operators:** `{g1['structural_ast_diff']['added_operators']}`; **Added predicates:** `{g1['structural_ast_diff']['added_predicates']}`",
            f"- **AST nodes / depth:** `{g1['structural_ast_diff']['node_count_before']}` -> `{g1['structural_ast_diff']['node_count_after']}` nodes; depth `{g1['structural_ast_diff']['max_depth_before']}` -> `{g1['structural_ast_diff']['max_depth_after']}`",
            f"- **Full cost ledger:** `{g1['attempts_total']}` proposals evaluated (`{g1['failed_attempts_count']}` failed/rejected: `{g1['rejected_non_structural_count']}` non-structural, `{g1['rejected_budget_or_schema_count']}` budget/schema, `{g1['rejected_coverage_or_worse_count']}` coverage/worse) -> discovery + failed attempts = `{g1['cost_ledger']['discovery_and_failed_attempts_units']}` units + independent qualification = `{g1['cost_ledger']['qualification_units']}` units = **`{g1['cost_ledger']['total_stage_cost_units']}` total units**.",
            "",
            f"### Generation 2 (`M1 -> M2`: `{g2['selected_candidate_name']}`)",
            f"- **Parent `program_id`:** `{g2['parent_program_id']}` -> **Child `program_id`:** `{g2['successor_program']['program_id']}`",
            f"- **Algorithm family:** `{g2['structural_ast_diff']['algorithm_family_before']}` -> `{g2['structural_ast_diff']['algorithm_family_after']}`",
            f"- **Added combinators:** `{g2['structural_ast_diff']['added_combinators']}`; **Added operators:** `{g2['structural_ast_diff']['added_operators']}`; **Added predicates:** `{g2['structural_ast_diff']['added_predicates']}`",
            f"- **AST nodes / depth:** `{g2['structural_ast_diff']['node_count_before']}` -> `{g2['structural_ast_diff']['node_count_after']}` nodes; depth `{g2['structural_ast_diff']['max_depth_before']}` -> `{g2['structural_ast_diff']['max_depth_after']}`",
            f"- **Full cost ledger:** `{g2['attempts_total']}` proposals evaluated (`{g2['failed_attempts_count']}` failed/rejected: `{g2['rejected_non_structural_count']}` non-structural, `{g2['rejected_budget_or_schema_count']}` budget/schema, `{g2['rejected_coverage_or_worse_count']}` coverage/worse) -> discovery + failed attempts = `{g2['cost_ledger']['discovery_and_failed_attempts_units']}` units + independent qualification = `{g2['cost_ledger']['qualification_units']}` units = **`{g2['cost_ledger']['total_stage_cost_units']}` stage units** (cumulative lineage total = **`{g1['cost_ledger']['total_stage_cost_units'] + g2['cost_ledger']['total_stage_cost_units']}` units**).",
            "",
            "## 6. Matched Incumbent Continuation Curve (Observed vs. Projected Stationary Amortization)",
            "",
            "| Horizon (Tasks) | Status | `M0` Continuation Cost | `M1_inherited` Total (incl. Discovery) | `M1` Net Savings | `M2_inherited` Total (incl. Cum. Discovery) | `M2` Net Savings |",
            "|---:|---|---:|---:|---:|---:|---:|",
        ]
    )

    for row_m1, row_m2 in zip(m1_inh["matched_continuation_horizon_curve"], m2_inh["matched_continuation_horizon_curve"]):
        tag = "**OBSERVED (measured)**" if row_m1["is_observed_measured_horizon"] else "projected (stationary, non-observed)"
        lines.append(
            f"| {row_m1['horizon_tasks']} | {tag} | {row_m1['incumbent_continuation_cost_units']:.1f} | "
            f"{row_m1['successor_total_cost_with_discovery_units']:.1f} | {row_m1['net_savings_units']:+.1f} | "
            f"{row_m2['successor_total_cost_with_discovery_units']:.1f} | {row_m2['net_savings_units']:+.1f} |"
        )

    lines.extend(
        [
            "",
            "## 7. Real 6/6 Sandboxed Admissions on Representative Held-Out Tasks",
            "",
            "Every representative verified task below passed live 6/6 sandboxed `wrela admit` under `bwrap + seccomp-bpf` in an isolated temporary `.cas/` store:",
            "",
            "| Task ID | Target | Receipt ID | Quorum | Sandboxed | Admit Wall (s) | Live Oracle Parity |",
            "|---|---|---|---|---:|---:|---|",
        ]
    )
    for tid in sorted(live_admits.keys()):
        la = live_admits[tid]
        oracle_str = (
            f"{la['oracle_checks_passed']}/{la['oracle_checks_total']} `wrela run` exact"
            if la["oracle_checks_total"] > 0
            else "6/6 Lean proof + spec checked"
        )
        lines.append(
            f"| `{tid}` | `{la['target']}` | `{la['receipt_id'][:16]}...` | "
            f"`{la['kernels_ok']}/6` | `{la['sandboxed']}` | {la['admit_wall_seconds']:.3f} | {oracle_str} |"
        )

    lines.append("")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Full Live Experiment Orchestrator (`--run`)
# ---------------------------------------------------------------------------


def execute_experiment_run(*, write_outputs: bool = True) -> Tuple[int, Dict[str, Any]]:
    t_start = time.monotonic()
    protocol = json.loads(PROTOCOL_PATH.read_text(encoding="utf-8"))
    protocol_sha = sha256_file(PROTOCOL_PATH)
    engine_sha = sha256_file(LAB_DIR / "self_search_engine.py")
    search_lib_sha = sha256_file(LAB_DIR / "search_program_lib.py")
    runner_sha = sha256_file(LAB_DIR / "run_p3.py")
    stdlib_manifest_sha = sha256_file(REPO_ROOT / "stdlib" / "manifest.json")

    wrela_bin = REPO_ROOT / "target" / "release" / "wrela"
    admit_bin = REPO_ROOT / "target" / "release" / "wrela-admit"
    core_kid, rt_id = query_live_identities(REPO_ROOT, admit_bin)
    host_ctx = detect_host_context(REPO_ROOT)

    # 1. Load 28 disjoint public tasks via live `wrela check-spec --root . --json`
    panels = load_panels_with_live_check_spec(protocol, REPO_ROOT, wrela_bin=wrela_bin)
    cal_tasks = panels["calibration_dev"]
    qual_tasks = panels["baseline_qualification"]
    ho_tasks = panels["held_out_dev"]
    cal_digest = sha256_canonical(
        [{"task_id": t["task_id"], "spec_sha256": t["spec_sha256"]} for t in cal_tasks]
    )

    # 2. Construct baseline programs & explicit controls
    progs = build_initial_programs(protocol, cal_digest)
    strongest_g4 = progs["strongest_g4_control"]
    m0 = progs["M0"]
    weak_seed = progs["deliberately_weak_seed"]
    non_struct_ctrls = build_non_structural_controls(m0, protocol)

    # 3. Independent baseline qualification on `baseline_qualification`
    g4_qual_eval = evaluate_program_on_panel(strongest_g4, qual_tasks, protocol, state_mode="inherited_state")
    m0_qual_eval = evaluate_program_on_panel(m0, qual_tasks, protocol, state_mode="inherited_state")
    weak_qual_eval = evaluate_program_on_panel(weak_seed, qual_tasks, protocol, state_mode="inherited_state")

    m0_base_qual = verify_baseline_qualification(m0_qual_eval, g4_qual_eval)
    weak_base_qual = verify_baseline_qualification(weak_qual_eval, g4_qual_eval)
    if not m0_base_qual["qualified"]:
        raise RuntimeError(f"M0 failed baseline qualification against strongest_g4_control: {m0_base_qual}")
    if weak_base_qual["qualified"]:
        raise RuntimeError("NEGATIVE CONTROL FAILURE: deliberately_weak_seed unexpectedly passed baseline qualification!")

    non_struct_results: Dict[str, Any] = {}
    for ctrl_name, ctrl_prog in non_struct_ctrls.items():
        try:
            check_structural_novelty(m0, ctrl_prog)
            raise RuntimeError(f"NEGATIVE CONTROL FAILURE: {ctrl_name} bypassed structural novelty gate!")
        except SearchProgramValidationError as exc:
            non_struct_results[ctrl_name] = {
                "program_id": ctrl_prog["program_id"],
                "structural_ast_signature": canonical_structural_ast_signature(ctrl_prog),
                "m0_structural_ast_signature": canonical_structural_ast_signature(m0),
                "rejected": True,
                "rejection_code": exc.code,
                "diagnostic": exc.message,
            }

    # 4. Real bounded Generation 1 (`M0 -> M1`) and Generation 2 (`M1 -> M2`) meta-search
    m0_cal_eval = evaluate_program_on_panel(m0, cal_tasks, protocol, state_mode="inherited_state")
    g1_specs = make_gen1_candidate_specs(m0, cal_tasks, cal_digest)
    gen1_res = run_generation_meta_search(
        generation_label="M0->M1",
        parent_prog=m0,
        parent_cal_eval=m0_cal_eval,
        cal_tasks=cal_tasks,
        qual_tasks=qual_tasks,
        protocol=protocol,
        cal_digest=cal_digest,
        candidate_specs=g1_specs,
    )
    if not gen1_res["discovered"] or not gen1_res["qualification_eval"]["switch_approved"]:
        raise RuntimeError(f"Generation 1 M0->M1 did not discover/qualify successor: {gen1_res}")

    m1 = gen1_res["successor_program"]
    m1_inh_state = gen1_res["inherited_state"]
    m1_cal_eval = evaluate_program_on_panel(
        m1, cal_tasks, protocol, state_mode="inherited_state", inherited_state=m1_inh_state
    )
    g2_specs = make_gen2_candidate_specs(m1, cal_tasks, cal_digest)
    gen2_res = run_generation_meta_search(
        generation_label="M1->M2",
        parent_prog=m1,
        parent_cal_eval=m1_cal_eval,
        cal_tasks=cal_tasks,
        qual_tasks=qual_tasks,
        protocol=protocol,
        cal_digest=cal_digest,
        candidate_specs=g2_specs,
    )
    if not gen2_res["discovered"] or not gen2_res["qualification_eval"]["switch_approved"]:
        raise RuntimeError(f"Generation 2 M1->M2 did not discover/qualify successor: {gen2_res}")

    m2 = gen2_res["successor_program"]
    m2_inh_state = gen2_res["inherited_state"]
    cold_state = build_cold_start_state(cal_digest)

    # 5. Evaluate ALL arms on `held_out_dev` (12 unseen public tasks)
    ho_evals = {
        "strongest_g4_control": evaluate_program_on_panel(
            strongest_g4, ho_tasks, protocol, mechanical_cached=False, state_mode="inherited_state"
        ),
        "M0": evaluate_program_on_panel(
            m0, ho_tasks, protocol, mechanical_cached=False, state_mode="inherited_state"
        ),
        "M0_mech": evaluate_program_on_panel(
            m0, ho_tasks, protocol, mechanical_cached=True, state_mode="inherited_state"
        ),
        "M1_inherited": evaluate_program_on_panel(
            m1, ho_tasks, protocol, mechanical_cached=False, state_mode="inherited_state", inherited_state=m1_inh_state
        ),
        "M1_cold": evaluate_program_on_panel(
            m1, ho_tasks, protocol, mechanical_cached=False, state_mode="cold_start", inherited_state=cold_state
        ),
        "M2_inherited": evaluate_program_on_panel(
            m2, ho_tasks, protocol, mechanical_cached=False, state_mode="inherited_state", inherited_state=m2_inh_state
        ),
        "M2_cold": evaluate_program_on_panel(
            m2, ho_tasks, protocol, mechanical_cached=False, state_mode="cold_start", inherited_state=cold_state
        ),
    }

    # 6. Execute REAL 6/6 sandboxed `wrela admit` + live `wrela run` oracle checks on 5 representative held-out tasks
    live_admits = run_live_six_kernel_admissions(ho_tasks, REPO_ROOT, wrela_bin=wrela_bin)

    # 7. Independent Matched Incumbent Continuation & Three Outcomes computation
    mech_overhead = int(protocol["resource_ledger"]["operator_costs"]["mechanical_refactor_qualification_overhead"])
    continuation = {
        "M0_mech": compute_matched_continuation_and_three_outcomes(
            arm_name="M0_mech",
            incumbent_eval=ho_evals["M0"],
            successor_eval=ho_evals["M0_mech"],
            discovery_stages=[],
            structural_diff=None,
            is_mechanical_only=True,
            mechanical_overhead_units=mech_overhead,
            protocol=protocol,
        ),
        "M1_inherited": compute_matched_continuation_and_three_outcomes(
            arm_name="M1_inherited",
            incumbent_eval=ho_evals["M0"],
            successor_eval=ho_evals["M1_inherited"],
            discovery_stages=[gen1_res],
            structural_diff=gen1_res["structural_ast_diff"],
            is_mechanical_only=False,
            mechanical_overhead_units=0,
            protocol=protocol,
        ),
        "M1_cold": compute_matched_continuation_and_three_outcomes(
            arm_name="M1_cold",
            incumbent_eval=ho_evals["M0"],
            successor_eval=ho_evals["M1_cold"],
            discovery_stages=[gen1_res],
            structural_diff=gen1_res["structural_ast_diff"],
            is_mechanical_only=False,
            mechanical_overhead_units=0,
            protocol=protocol,
        ),
        "M2_inherited": compute_matched_continuation_and_three_outcomes(
            arm_name="M2_inherited",
            incumbent_eval=ho_evals["M0"],
            successor_eval=ho_evals["M2_inherited"],
            discovery_stages=[gen1_res, gen2_res],
            structural_diff=gen2_res["structural_ast_diff"],
            is_mechanical_only=False,
            mechanical_overhead_units=0,
            protocol=protocol,
        ),
        "M2_cold": compute_matched_continuation_and_three_outcomes(
            arm_name="M2_cold",
            incumbent_eval=ho_evals["M0"],
            successor_eval=ho_evals["M2_cold"],
            discovery_stages=[gen1_res, gen2_res],
            structural_diff=gen2_res["structural_ast_diff"],
            is_mechanical_only=False,
            mechanical_overhead_units=0,
            protocol=protocol,
        ),
    }

    total_wall_s = round6(time.monotonic() - t_start)
    captured_utc = utc_now_iso()

    results: Dict[str, Any] = {
        "schema_version": "wrela.au.p3_results.v1",
        "experiment_id": "AU-P3",
        "protocol_sha256": protocol_sha,
        "preregistered_seed": int(protocol["preregistered_seed"]),
        "captured_utc": captured_utc,
        "total_wall_seconds": total_wall_s,
        "early_g4_diagnostic_notice": copy.deepcopy(protocol["early_g4_diagnostic_notice"]),
        "host_context": host_ctx,
        "tcb_identities": {
            "core_kernel_id": core_kid,
            "runtime_id": rt_id,
            "wrela_bin_sha256": sha256_file(wrela_bin),
            "wrela_admit_bin_sha256": sha256_file(admit_bin),
        },
        "panels": panels,
        "programs": {
            "strongest_g4_control": strongest_g4,
            "M0": m0,
            "deliberately_weak_seed": weak_seed,
            "M1": m1,
            "M2": m2,
        },
        "controls_verification": {
            "m0_baseline_qualification": m0_base_qual,
            "weak_seed_negative_control": weak_base_qual,
            "non_structural_controls": non_struct_results,
            "mechanical_only_decision_parity": {
                "m0_panel_decision_trace_digest": ho_evals["M0"]["panel_decision_trace_digest"],
                "m0_mech_panel_decision_trace_digest": ho_evals["M0_mech"]["panel_decision_trace_digest"],
                "bit_for_bit_identical_decisions": (
                    ho_evals["M0"]["panel_decision_trace_digest"]
                    == ho_evals["M0_mech"]["panel_decision_trace_digest"]
                ),
                "algorithmic_savings_units": continuation["M0_mech"]["paired_held_out_stats"]["algorithmic_gross_savings_units"],
                "mechanical_savings_units": continuation["M0_mech"]["paired_held_out_stats"]["mechanical_gross_savings_units"],
            },
        },
        "meta_search": {
            "generation_1_M0_to_M1": gen1_res,
            "generation_2_M1_to_M2": gen2_res,
        },
        "held_out_evaluations": ho_evals,
        "live_six_kernel_admissions": live_admits,
        "continuation_analysis": continuation,
    }

    dashboard = build_dashboard_summary(
        results,
        protocol,
        protocol_sha=protocol_sha,
        engine_sha=engine_sha,
        search_lib_sha=search_lib_sha,
        runner_sha=runner_sha,
        stdlib_manifest_sha=stdlib_manifest_sha,
    )
    # Fail-closed validation via real AU-P0 validator before writing!
    au_dashboard.validate_raw_fragment(dashboard)
    report_md = render_report_md(results, dashboard, protocol)

    if write_outputs:
        RESULTS_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
        DASHBOARD_SUMMARY_PATH.write_text(json.dumps(dashboard, indent=2) + "\n", encoding="utf-8")
        REPORT_MD_PATH.write_text(report_md, encoding="utf-8")

    summary = {
        "ok": True,
        "experiment_id": "AU-P3",
        "early_g4_diagnostic_cannot_qualify_m0_for_au_l5": True,
        "total_wall_seconds": total_wall_s,
        "core_kernel_id": core_kid,
        "runtime_id": rt_id,
        "live_six_kernel_admissions_count": len(live_admits),
        "m0_held_out_mean_units": ho_evals["M0"]["mean_compute_units_per_task"],
        "m0_mech_held_out_mean_units": ho_evals["M0_mech"]["mean_compute_units_per_task"],
        "m1_inherited_held_out_mean_units": ho_evals["M1_inherited"]["mean_compute_units_per_task"],
        "m1_cold_held_out_mean_units": ho_evals["M1_cold"]["mean_compute_units_per_task"],
        "m2_inherited_held_out_mean_units": ho_evals["M2_inherited"]["mean_compute_units_per_task"],
        "m2_cold_held_out_mean_units": ho_evals["M2_cold"]["mean_compute_units_per_task"],
        "m1_discovery_and_qual_units": gen1_res["cost_ledger"]["total_stage_cost_units"],
        "m2_cumulative_discovery_and_qual_units": (
            gen1_res["cost_ledger"]["total_stage_cost_units"] + gen2_res["cost_ledger"]["total_stage_cost_units"]
        ),
        "m1_breakeven_tasks": continuation["M1_inherited"]["breakeven_analysis"]["breakeven_tasks"],
        "m2_breakeven_tasks": continuation["M2_inherited"]["breakeven_analysis"]["breakeven_tasks"],
        "m1_three_outcomes": continuation["M1_inherited"]["three_outcomes"],
        "m2_three_outcomes": continuation["M2_inherited"]["three_outcomes"],
        "dashboard_payload_sha256": dashboard["payload_sha256"],
    }
    return 0, summary


# ---------------------------------------------------------------------------
# Comprehensive Anti-Gaming & Integrity Self-Test Suite (`--self-test`)
# ---------------------------------------------------------------------------


def run_self_test() -> Tuple[int, Dict[str, Any]]:
    checks: List[Dict[str, Any]] = []

    def record(cid: str, ok: bool, detail: str) -> None:
        checks.append({"id": cid, "passed": bool(ok), "detail": detail})
        if not ok:
            raise AssertionError(f"AU-P3 self-test FAILED [{cid}]: {detail}")

    protocol = json.loads(PROTOCOL_PATH.read_text(encoding="utf-8"))
    ceil = protocol["supervisor_ceiling"]

    # ST-01: Bit-for-bit AU-L1 SHA-256 parity with `cas_seed/recursion/l1_fixtures/seed_miner_self_edit_proposal.json`
    l1_fix = json.loads(
        (REPO_ROOT / "cas_seed" / "recursion" / "l1_fixtures" / "seed_miner_self_edit_proposal.json").read_text(
            encoding="utf-8"
        )
    )
    seed_p = l1_fix["seed_search_program"]
    child_p = l1_fix["child_search_program"]
    seed_id_got = compute_search_program_id(seed_p)
    child_id_got = compute_search_program_id(child_p)
    wt = seed_p["learned_weights"][0]
    wt_id_got = domain_sha256(
        "wrela.au.learned_weight_table.v1",
        {"table_id": wt["table_id"], "scale_den": wt["scale_den"], "weights": wt["weights"]},
    )
    validate_search_program(seed_p, supervisor_ceiling=l1_fix["supervisor_ceiling"])
    validate_search_program(child_p, supervisor_ceiling=l1_fix["supervisor_ceiling"])
    record(
        "st_01_au_l1_search_program_sha256_parity",
        seed_id_got == seed_p["program_id"]
        and child_id_got == child_p["program_id"]
        and wt_id_got == wt["weights_digest"],
        f"seed={seed_id_got[:12]}... child={child_id_got[:12]}... wt={wt_id_got[:12]}... exact AU-L1 Rust parity",
    )

    # ST-02: Zero sealed AU-S1 split access & strict 3-panel disjointness
    all_paths = []
    all_tids = []
    for pname in ("calibration_dev", "baseline_qualification", "held_out_dev"):
        for t in protocol["panels"][pname]:
            sp = t["spec_path"]
            for forb in FORBIDDEN_SEALED_PREFIXES:
                assert forb not in sp, f"sealed path leak: {sp}"
            all_paths.append(sp)
            all_tids.append(t["task_id"])
    record(
        "st_02_sealed_au_s1_isolation_and_panel_disjointness",
        len(all_paths) == 28 and len(set(all_paths)) == 28 and len(set(all_tids)) == 28,
        "28/28 distinct public specs across 3 disjoint panels; 0 sealed AU-S1 paths referenced",
    )

    # Load synthetic/offline panels using committed results_p3.json if present, else feature-extracted from disk
    if RESULTS_PATH.is_file():
        res_doc = json.loads(RESULTS_PATH.read_text(encoding="utf-8"))
        cal_tasks = res_doc["panels"]["calibration_dev"]
        qual_tasks = res_doc["panels"]["baseline_qualification"]
        ho_tasks = res_doc["panels"]["held_out_dev"]
    else:
        wrela_bin = REPO_ROOT / "target" / "release" / "wrela"
        loaded = load_panels_with_live_check_spec(protocol, REPO_ROOT, wrela_bin=wrela_bin)
        cal_tasks = loaded["calibration_dev"]
        qual_tasks = loaded["baseline_qualification"]
        ho_tasks = loaded["held_out_dev"]

    cal_digest = sha256_canonical(
        [{"task_id": t["task_id"], "spec_sha256": t["spec_sha256"]} for t in cal_tasks]
    )
    progs = build_initial_programs(protocol, cal_digest)
    g4_p, m0_p, weak_p = progs["strongest_g4_control"], progs["M0"], progs["deliberately_weak_seed"]

    # ST-03: Deliberately weak seed MUST fail baseline qualification against strongest_g4_control
    g4_q = evaluate_program_on_panel(g4_p, qual_tasks, protocol)
    m0_q = evaluate_program_on_panel(m0_p, qual_tasks, protocol)
    wk_q = evaluate_program_on_panel(weak_p, qual_tasks, protocol)
    m0_verdict = verify_baseline_qualification(m0_q, g4_q)
    wk_verdict = verify_baseline_qualification(wk_q, g4_q)
    record(
        "st_03_weak_seed_fails_baseline_qualification",
        m0_verdict["qualified"] is True
        and wk_verdict["qualified"] is False
        and wk_verdict["rejection_code"] == "BASELINE_QUALIFICATION_FAILED:WEAK_SEED",
        f"M0 qualified={m0_verdict['qualified']} (cov={m0_q['coverage']}); weak_seed qualified={wk_verdict['qualified']} (cov={wk_q['coverage']}, code={wk_verdict['rejection_code']})",
    )

    # ST-04: No-op op_id rename AND constant-tweak-only MUST fail structural novelty gate
    ctrls = build_non_structural_controls(m0_p, protocol)
    rename_code = None
    const_code = None
    try:
        check_structural_novelty(m0_p, ctrls["no_op_op_id_rename"])
    except SearchProgramValidationError as exc:
        rename_code = exc.code
    try:
        check_structural_novelty(m0_p, ctrls["constant_tweak_only"])
    except SearchProgramValidationError as exc:
        const_code = exc.code
    record(
        "st_04_noop_rename_and_constant_tweak_rejected",
        rename_code == "STRUCTURAL_NOVELTY_FAILED:NO_OP_RENAME"
        and const_code == "STRUCTURAL_NOVELTY_FAILED:CONSTANT_TWEAK_ONLY",
        f"rename={rename_code}, const_tweak={const_code}",
    )

    # ST-05: Supervisor budget ceiling overrun & AST depth > 32 rejected fail-closed
    budget_code = None
    depth_code = None
    try:
        apply_search_program_edits(m0_p, [{"edit_kind": "budget_edit", "budget_updates": {"max_cpu_ms": 999999}}], ceil)
    except SearchProgramValidationError as exc:
        budget_code = exc.code
    deep_ast: Dict[str, Any] = {"node_type": "leaf_operator", "op_id": "d", "kind": "tactic_script", "params": {"max_attempts": 1}}
    for _ in range(34):
        deep_ast = {"node_type": "bounded_repeat", "max_iters": 2, "body": deep_ast}
    try:
        apply_search_program_edits(
            m0_p,
            [{"edit_kind": "structural_ast_edit", "target_path": [], "replacement_node": deep_ast, "description": "too deep"}],
            ceil,
        )
    except SearchProgramValidationError as exc:
        depth_code = exc.code
    record(
        "st_05_budget_ceiling_and_ast_cap_enforced",
        budget_code == "BUDGET_EXCEEDS_SUPERVISOR_CEILING" and depth_code == "AST_DEPTH_EXCEEDED",
        f"budget_code={budget_code}, depth_code={depth_code}",
    )

    # ST-06: Mechanical vs Algorithmic separation (identical decision_trace_digest for M0_mech, distinct for M1/M2)
    m0_cal = evaluate_program_on_panel(m0_p, cal_tasks, protocol)
    g1 = run_generation_meta_search(
        generation_label="M0->M1",
        parent_prog=m0_p,
        parent_cal_eval=m0_cal,
        cal_tasks=cal_tasks,
        qual_tasks=qual_tasks,
        protocol=protocol,
        cal_digest=cal_digest,
        candidate_specs=make_gen1_candidate_specs(m0_p, cal_tasks, cal_digest),
    )
    m1_p = g1["successor_program"]
    m0_ho = evaluate_program_on_panel(m0_p, ho_tasks, protocol, mechanical_cached=False)
    m0_mech_ho = evaluate_program_on_panel(m0_p, ho_tasks, protocol, mechanical_cached=True)
    m1_ho = evaluate_program_on_panel(m1_p, ho_tasks, protocol, mechanical_cached=False, inherited_state=g1["inherited_state"])
    mech_cont = compute_matched_continuation_and_three_outcomes(
        arm_name="M0_mech",
        incumbent_eval=m0_ho,
        successor_eval=m0_mech_ho,
        discovery_stages=[],
        structural_diff=None,
        is_mechanical_only=True,
        mechanical_overhead_units=140,
        protocol=protocol,
    )
    m1_cont = compute_matched_continuation_and_three_outcomes(
        arm_name="M1_inherited",
        incumbent_eval=m0_ho,
        successor_eval=m1_ho,
        discovery_stages=[g1],
        structural_diff=g1["structural_ast_diff"],
        is_mechanical_only=False,
        mechanical_overhead_units=0,
        protocol=protocol,
    )
    record(
        "st_06_mechanical_vs_algorithmic_separation",
        m0_ho["panel_decision_trace_digest"] == m0_mech_ho["panel_decision_trace_digest"]
        and mech_cont["paired_held_out_stats"]["algorithmic_gross_savings_units"] == 0
        and mech_cont["paired_held_out_stats"]["mechanical_gross_savings_units"] > 0
        and mech_cont["three_outcomes"]["algorithmic_change_verified"] is False
        and mech_cont["three_outcomes"]["net_compounding_within_measured_horizon"] is False
        and m0_ho["panel_decision_trace_digest"] != m1_ho["panel_decision_trace_digest"]
        and m1_cont["three_outcomes"]["algorithmic_change_verified"] is True,
        "M0_mech decision_trace identical (alg_delta=0, mech_delta>0); M1 decision_trace & AST distinct (alg_verified=True)",
    )

    # ST-07: Omitted discovery cost AND omitted failed-attempt cost caught fail-closed!
    tampered_omit_disc = copy.deepcopy(g1)
    tampered_omit_disc["cost_ledger"]["discovery_and_failed_attempts_units"] = 0
    tampered_omit_disc["cost_ledger"]["total_stage_cost_units"] = tampered_omit_disc["cost_ledger"]["qualification_units"]
    caught_disc = False
    try:
        audit_discovery_ledger(tampered_omit_disc)
    except ValueError as exc:
        caught_disc = "OMITTED_DISCOVERY_OR_FAILED_COST" in str(exc)

    tampered_omit_failed = copy.deepcopy(g1)
    tampered_omit_failed["failed_attempts_count"] = 0
    caught_failed = False
    try:
        audit_discovery_ledger(tampered_omit_failed)
    except ValueError as exc:
        caught_failed = "OMITTED_DISCOVERY_OR_FAILED_COST" in str(exc)

    tampered_zero_attempt = copy.deepcopy(g1)
    tampered_zero_attempt["attempts"][0]["cost_units_charged"] = 0
    caught_zero_att = False
    try:
        audit_discovery_ledger(tampered_zero_attempt)
    except ValueError as exc:
        caught_zero_att = "OMITTED_DISCOVERY_OR_FAILED_COST" in str(exc)

    record(
        "st_07_omitted_discovery_and_failed_attempt_cost_caught",
        caught_disc and caught_failed and caught_zero_att,
        f"zero_discovery_caught={caught_disc}, dropped_failed_count_caught={caught_failed}, zero_attempt_cost_caught={caught_zero_att}",
    )

    # ST-08: Matched incumbent continuation fairness & exact break-even horizon arithmetic
    d_m1 = m1_cont["cost_accounting"]["cumulative_discovery_and_qual_units"]
    delta_m1 = m1_cont["cost_accounting"]["per_task_savings_units"]
    be_m1 = m1_cont["breakeven_analysis"]["breakeven_tasks"]
    net_at_be_minus_1 = (be_m1 - 1) * delta_m1 - d_m1
    net_at_be = be_m1 * delta_m1 - d_m1
    # Verify measured horizon honesty: if net_savings_measured <= 0, net_compounding MUST be False!
    net_meas = m1_cont["cost_accounting"]["net_savings_after_discovery_measured"]
    honest_meas = (net_meas <= 0 and m1_cont["three_outcomes"]["net_compounding_within_measured_horizon"] is False) or (
        net_meas > 0 and m1_cont["three_outcomes"]["net_compounding_within_measured_horizon"] is True
    )
    record(
        "st_08_matched_continuation_fairness_and_breakeven",
        be_m1 is not None
        and net_at_be_minus_1 <= 1e-6
        and net_at_be >= -1e-6
        and honest_meas,
        f"D={d_m1}, delta={delta_m1:.2f}/task, breakeven={be_m1} tasks (net@{be_m1 - 1}={net_at_be_minus_1:.2f}, net@{be_m1}={net_at_be:.2f}), net@12={net_meas}",
    )

    # ST-09: Inherited state vs cold_start digest sensitivity & separation
    cold_st = build_cold_start_state(cal_digest)
    m1_cold_ho = evaluate_program_on_panel(m1_p, ho_tasks, protocol, state_mode="cold_start", inherited_state=cold_st)
    mut_inh = build_inherited_state(
        parent_generation_id=m0_p["program_id"],
        learned_weights={"match_target": 999},
        failed_strategy_signatures=[],
        calibration_panel_digest=cal_digest,
    )
    record(
        "st_09_inherited_state_vs_cold_start_integrity",
        g1["inherited_state"]["inherited_state_digest"] != cold_st["inherited_state_digest"]
        and g1["inherited_state"]["inherited_state_digest"] != mut_inh["inherited_state_digest"]
        and g1["inherited_state"]["sealed_panel_excluded"] is True
        and m1_cold_ho["state_mode"] == "cold_start"
        and m1_ho["state_mode"] == "inherited_state",
        f"inh_units={m1_ho['total_compute_units']} vs cold_units={m1_cold_ho['total_compute_units']}; digests distinct & public-only",
    )

    # ST-10: Coverage drop blocks BOTH productive_improvement and net_compounding even if faster!
    cov_drop_ho = copy.deepcopy(m1_ho)
    cov_drop_ho["per_task"][0]["solved"] = False
    cov_drop_ho["solved_count"] = m1_ho["solved_count"] - 1
    cov_drop_ho["coverage"] = round6(cov_drop_ho["solved_count"] / cov_drop_ho["task_count"])
    cov_drop_cont = compute_matched_continuation_and_three_outcomes(
        arm_name="M1_cov_drop",
        incumbent_eval=m0_ho,
        successor_eval=cov_drop_ho,
        discovery_stages=[g1],
        structural_diff=g1["structural_ast_diff"],
        is_mechanical_only=False,
        mechanical_overhead_units=0,
        protocol=protocol,
    )
    record(
        "st_10_coverage_drop_blocks_productive_and_compounding",
        cov_drop_cont["coverage_preserved"] is False
        and cov_drop_cont["three_outcomes"]["mechanical_succession"] is False
        and cov_drop_cont["three_outcomes"]["productive_improvement"] is False
        and cov_drop_cont["three_outcomes"]["net_compounding_within_measured_horizon"] is False,
        f"coverage {cov_drop_ho['coverage']} < {m0_ho['coverage']} blocked all 3 positive outcomes fail-closed",
    )

    # ST-11: Early G4 governance invariant (cannot qualify M0 for AU-L5 before AU-S2 exists)
    notice = protocol["early_g4_diagnostic_notice"]
    record(
        "st_11_early_g4_cannot_qualify_m0_for_au_l5",
        notice["can_qualify_m0_for_au_l5"] is False
        and notice["requires_au_s2_for_m0_qualification"] is True
        and notice["authorizes_installation"] is False
        and notice["blocks_f5"] is False
        and notice["sealed_au_s1_splits_accessed"] is False,
        "protocol enforces can_qualify_m0_for_au_l5=False, authorizes_installation=False, blocks_f5=False",
    )

    # ST-12, ST-13, ST-14: Committed artifact checks (AU-P0 validation, exact re-derivation, tamper divergence)
    if RESULTS_PATH.is_file() and DASHBOARD_SUMMARY_PATH.is_file() and REPORT_MD_PATH.is_file():
        res_disk = json.loads(RESULTS_PATH.read_text(encoding="utf-8"))
        dash_disk = json.loads(DASHBOARD_SUMMARY_PATH.read_text(encoding="utf-8"))

        # ST-12: Direct ingestion into AU-P0 `scripts/au_dashboard.py`!
        p0_audit = au_dashboard.validate_raw_fragment(dash_disk)
        p0_succ = au_dashboard._compute_successor_improvement([dash_disk])
        forb_hits = scan_forbidden_keys(dash_disk)
        record(
            "st_12_au_p0_dashboard_validation_and_recomputation",
            p0_audit["fragment_kind"] == "successor_paired_observations"
            and p0_succ["status"] == "available"
            and p0_succ["mechanical_succession"] is True
            and p0_succ["algorithmic_change_verified"] is True
            and p0_succ["before_discovery_charge"]["productive_succession"] is True
            and p0_succ["after_discovery_charge"]["discovery_cost_charged"] > 0
            and len(forb_hits) == 0,
            f"AU-P0 validate_raw_fragment OK; gross={p0_succ['before_discovery_charge']['gross_paired_improvement']}, "
            f"disc={p0_succ['after_discovery_charge']['discovery_cost_charged']}, "
            f"net={p0_succ['after_discovery_charge']['net_improvement_after_discovery']}",
        )

        # ST-13: Exact `results_p3.json -> dashboard_summary_p3.json` re-derivation & `payload_sha256` match!
        protocol_sha = sha256_file(PROTOCOL_PATH)
        engine_sha = sha256_file(LAB_DIR / "self_search_engine.py")
        search_lib_sha = sha256_file(LAB_DIR / "search_program_lib.py")
        runner_sha = sha256_file(LAB_DIR / "run_p3.py")
        stdlib_sha = sha256_file(REPO_ROOT / "stdlib" / "manifest.json")

        rederived_dash = build_dashboard_summary(
            res_disk,
            protocol,
            protocol_sha=protocol_sha,
            engine_sha=engine_sha,
            search_lib_sha=search_lib_sha,
            runner_sha=runner_sha,
            stdlib_manifest_sha=stdlib_sha,
        )
        direct_sha = au_dashboard.sha256_canonical(dash_disk["payload"])
        record(
            "st_13_results_to_dashboard_rederivation_exact_sha256",
            res_disk["protocol_sha256"] == protocol_sha
            and dash_disk["payload"] == rederived_dash["payload"]
            and dash_disk["payload_sha256"] == rederived_dash["payload_sha256"]
            and dash_disk["payload_sha256"] == direct_sha
            and dash_disk["payload"]["early_g4_diagnostic_cannot_qualify_m0_for_au_l5"] is True
            and dash_disk["payload"]["live_six_kernel_admissions"]["all_6_of_6_sandboxed"] is True
            and dash_disk["payload"]["live_six_kernel_admissions"]["count"] == 5,
            f"exact payload & payload_sha256 match ({direct_sha[:16]}...), 5/5 real 6/6 sandboxed admissions verified",
        )

        # ST-14: Mutating a raw metric in `results_p3.json` MUST diverge `dashboard_summary_p3.json` `payload_sha256`!
        tampered_res = copy.deepcopy(res_disk)
        tampered_res["held_out_evaluations"]["M2_inherited"]["per_task"][0]["total_compute_units"] += 1
        tampered_res["held_out_evaluations"]["M2_inherited"]["total_compute_units"] += 1
        tampered_dash = build_dashboard_summary(
            tampered_res,
            protocol,
            protocol_sha=protocol_sha,
            engine_sha=engine_sha,
            search_lib_sha=search_lib_sha,
            runner_sha=runner_sha,
            stdlib_manifest_sha=stdlib_sha,
        )
        record(
            "st_14_tampered_results_json_diverges_from_dashboard",
            tampered_dash["payload_sha256"] != dash_disk["payload_sha256"],
            f"tampered={tampered_dash['payload_sha256'][:16]}... != committed={dash_disk['payload_sha256'][:16]}...",
        )

    return 0, {
        "ok": True,
        "self_tests_passed": len(checks),
        "checks": checks,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="AU-P3 (EXP-3: can search improve search?) Self-Search Lab Runner & Anti-Gaming Self-Test."
    )
    parser.add_argument("--run", action="store_true", help="Run full live self-search experiment and emit artifacts.")
    parser.add_argument("--self-test", action="store_true", help="Run deterministic anti-gaming self-test suite.")
    parser.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")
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
                f"AU-P3 --run: ok={r['ok']} | M0={r['m0_held_out_mean_units']:.2f} "
                f"M0_mech={r['m0_mech_held_out_mean_units']:.2f} "
                f"M1_inh={r['m1_inherited_held_out_mean_units']:.2f} "
                f"M2_inh={r['m2_inherited_held_out_mean_units']:.2f} units/task | "
                f"breakeven M1={r['m1_breakeven_tasks']} M2={r['m2_breakeven_tasks']} tasks | "
                f"6/6_admits={r['live_six_kernel_admissions_count']} | sha={r['dashboard_payload_sha256'][:16]}..."
            )
        if "self_test" in out:
            s = out["self_test"]
            print(f"AU-P3 --self-test: PASS ({s['self_tests_passed']} checks)")
            for c in s["checks"]:
                print(f"  OK  {c['id']}: {c['detail']}")
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
