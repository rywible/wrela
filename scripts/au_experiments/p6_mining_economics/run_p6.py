#!/usr/bin/env python3
"""AU-P6 (`EXP-6: when does production mining pay?`) Workload Economics Lab, Qualification Engine & Self-Test.

Strictly Tier 2B research measurement lab (zero Tier 0A / 0B / 1 / 2A mutations).
Executes ALL payback scheduling, signed spending limits, diminishing-return backoff,
non-double-crediting attribution, foreground health control, privacy-scoped profiling,
and live sandboxed RV64IM/Wasm cost measurements through the REAL compiled crates via
`p6_driver` (`wrela_policy::mining`, `wrela_sidecars::mining`, `wrela_serve_core`, `wrela_admit`).

Modes:
  --run        Build `p6_driver`, run the live RV64IM/Wasm + ProfileObserver anchor and
               full 4-portfolio × 3-regime × 2-profile-source × 5-seed matrix, evaluate
               fail-closed qualification & anti-gaming gates, and write:
                 - results_p6.json
                 - dashboard_summary_p6.json (valid `au_dashboard.py` `mining_observations` fragment)
                 - y2_soak_controls_p6.json  (clean control parameters ready for AU-Y2 24h soak)
                 - REPORT.md
  --self-test  Run comprehensive deterministic anti-gaming & reconciliation self-tests:
                 - compiled Rust primitive fail-closed checks
                 - forecast-as-realized injection (MUST FAIL)
                 - hidden failed-job cost injection (MUST FAIL)
                 - hidden verification/transition/contention cost injection (MUST FAIL)
                 - net-negative switch acceptance injection (MUST FAIL)
                 - equal-aggregate-spend violation injection (MUST FAIL)
                 - missing stop-investing decision injection (MUST FAIL)
                 - double-crediting attribution violation (MUST FAIL)
                 - exploration reserve starvation injection (MUST FAIL)
                 - regime reversal drift / proof-invalidation tampering (MUST FAIL)
                 - isolation/payback failure offline-mining fallback verification
                 - live `scripts/au_dashboard.py` fragment validation & reconciliation
                 - exact `results_p6.json` -> `dashboard_summary_p6.json` `payload_sha256`
                   reconciliation AND tampered `results_p6.json` divergence check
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
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

DRIVER_DIR = LAB_DIR / "p6_driver"
DRIVER_MANIFEST = DRIVER_DIR / "Cargo.toml"
DRIVER_TARGET_DIR = REPO_ROOT / "target" / "p6_driver"
DRIVER_BIN = DRIVER_TARGET_DIR / "release" / "wrela-au-p6-driver"
PROTOCOL_PATH = LAB_DIR / "protocol_p6.json"
RESULTS_PATH = LAB_DIR / "results_p6.json"
DASHBOARD_SUMMARY_PATH = LAB_DIR / "dashboard_summary_p6.json"
Y2_CONTROLS_PATH = LAB_DIR / "y2_soak_controls_p6.json"
REPORT_MD_PATH = LAB_DIR / "REPORT.md"

CPU_MICROS_PER_VCPU_HOUR = 3_600_000_000
CANARIES_U64 = (0xDEAD_BEEF_CAFE_BABE, 0x5EED_C0DE_1337_BEEF)
FORBIDDEN_SUMMARY_KEYS = {
    "composite_score",
    "overall_score",
    "weighted_score",
    "summary_totals",
    "editable_totals",
    "precomputed_summary",
    "override_total",
}


# ---------------------------------------------------------------------------
# Canonical JSON, Hashing, Canary & Forbidden-Key Utilities
# ---------------------------------------------------------------------------


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def sha256_canonical(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def utc_now_iso() -> str:
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def round6(val: float) -> float:
    return round(float(val), 6)


def detect_host_context() -> Dict[str, Any]:
    host = platform.node() or "host"
    product = None
    dmi = Path("/sys/devices/virtual/dmi/id/product_name")
    if dmi.is_file():
        try:
            v = dmi.read_text(encoding="utf-8").strip()
            if v:
                product = v
        except OSError:
            pass
    mem_gib = 0.0
    try:
        for ln in Path("/proc/meminfo").read_text(encoding="utf-8").splitlines():
            if ln.startswith("MemTotal:"):
                mem_gib = round(int(ln.split()[1]) / (1024 * 1024), 1)
                break
    except OSError:
        pass
    vm_class = f"{host} ({product})" if product else f"{host} ({platform.machine()})"
    lean_tc = (REPO_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    return {
        "vm_class": vm_class,
        "vcpus": os.cpu_count() or 1,
        "ram_gib": mem_gib,
        "os": f"{platform.system()} {platform.release()} ({platform.machine()})",
        "lean_toolchain": lean_tc,
    }


def scan_for_secret_canaries(text: str, canaries: Sequence[int]) -> List[str]:
    hits: List[str] = []
    lower = text.lower()
    for c in canaries:
        hx = f"{c:016x}"
        dec = str(c)
        if hx in lower:
            hits.append(f"hex:{hx}")
        if dec in text:
            hits.append(f"dec:{dec}")
    for key in ("secret_payload", "secret_words", "raw_secret", "private_state", "secret_bytes"):
        if f'"{key}"' in lower:
            hits.append(f"key:{key}")
    return hits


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


def assert_protocol_zero_float_units(protocol: Dict[str, Any]) -> None:
    """Verify frozen protocol price units, uncertainty bounds, horizon, calibration, and budget envelope use exact ints."""
    for section_name in (
        "price_units",
        "uncertainty_bounds",
        "payback_horizon",
        "foreground_limits",
        "budget_envelope",
        "calibration_constants",
    ):
        sec = protocol[section_name]

        def _walk(node: Any, p: str) -> None:
            if isinstance(node, float):
                raise AssertionError(f"protocol float bias detected at {p}={node!r}; exact integers required")
            if isinstance(node, dict):
                for kk, vv in node.items():
                    _walk(vv, f"{p}.{kk}")
            elif isinstance(node, list):
                for ii, vv in enumerate(node):
                    _walk(vv, f"{p}[{ii}]")

        _walk(sec, section_name)


# ---------------------------------------------------------------------------
# Driver Compilation & Execution (Real Compiled Rust Crates)
# ---------------------------------------------------------------------------


def ensure_driver_built(*, rebuild: bool = False) -> Path:
    watch_paths = [
        DRIVER_DIR / "src" / "main.rs",
        DRIVER_MANIFEST,
        REPO_ROOT / "tooling" / "wrela-policy" / "src" / "mining" / "allocator.rs",
        REPO_ROOT / "tooling" / "wrela-policy" / "src" / "mining" / "health_controller.rs",
        REPO_ROOT / "tooling" / "wrela-policy" / "src" / "mining" / "policy.rs",
        REPO_ROOT / "tooling" / "wrela-sidecars" / "src" / "mining" / "profile_observer.rs",
    ]
    need_build = rebuild or not DRIVER_BIN.is_file()
    if not need_build:
        bin_mtime = DRIVER_BIN.stat().st_mtime
        for p in watch_paths:
            if p.is_file() and p.stat().st_mtime > bin_mtime:
                need_build = True
                break
    if need_build:
        cmd = [
            "cargo",
            "build",
            "--release",
            "--manifest-path",
            str(DRIVER_MANIFEST),
            "--target-dir",
            str(DRIVER_TARGET_DIR),
        ]
        proc = subprocess.run(cmd, cwd=REPO_ROOT, capture_output=True, text=True, check=False)
        lock_file = DRIVER_DIR / "Cargo.lock"
        if lock_file.exists():
            try:
                lock_file.unlink()
            except OSError:
                pass
        if proc.returncode != 0:
            raise RuntimeError(
                f"failed to build p6_driver (rc={proc.returncode}):\n"
                f"STDOUT:\n{proc.stdout[-2000:]}\nSTDERR:\n{proc.stderr[-2000:]}"
            )
    return DRIVER_BIN


def run_driver_json(args: Sequence[str], *, timeout: float = 600.0) -> Tuple[Any, float]:
    bin_path = ensure_driver_built()
    t0 = time.monotonic()
    proc = subprocess.run(
        [str(bin_path), *args],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    dt = round(time.monotonic() - t0, 4)
    if proc.returncode != 0:
        raise RuntimeError(
            f"p6_driver {' '.join(args)} failed (rc={proc.returncode}):\n"
            f"STDOUT:\n{proc.stdout[-1500:]}\nSTDERR:\n{proc.stderr[-1500:]}"
        )
    return json.loads(proc.stdout), dt


# ---------------------------------------------------------------------------
# Independent Fail-Closed Qualification & Anti-Gaming Verifier
# ---------------------------------------------------------------------------


def _int(val: Any) -> int:
    if isinstance(val, bool):
        raise ValueError(f"expected integer, got bool {val!r}")
    if isinstance(val, int):
        return val
    if isinstance(val, str):
        return int(val)
    raise ValueError(f"expected exact integer, got {type(val).__name__}: {val!r}")


def _trunc_div(num: int, den: int) -> int:
    """Exact truncating-toward-zero integer division matching Rust `i128 / i128`."""
    if den <= 0:
        raise ValueError(f"denominator must be > 0, got {den}")
    return num // den if num >= 0 else -((-num) // den)


def _percentile_int(samples: Sequence[int], num: int, den: int) -> int:
    """Exact nearest-rank integer percentile matching Rust `percentile_i128`."""
    if not samples or den <= 0:
        return 0
    s = sorted(samples)
    rank = (len(s) * num + den - 1) // den
    idx = min(max(rank - 1, 0), len(s) - 1)
    return s[idx]


def evaluate_qualification(raw_sweep: Dict[str, Any], protocol: Dict[str, Any]) -> Dict[str, Any]:
    """Fail-closed qualification engine enforcing every AU-P6 economic & anti-gaming invariant
    strictly from raw integer counters (NEVER trusting caller summary booleans or pre-aggregated means).
    """
    violations: List[Dict[str, Any]] = []
    warnings: List[str] = []

    def fail(code: str, detail: str, context: Optional[Dict[str, Any]] = None) -> None:
        violations.append({"code": code, "detail": detail, "context": context or {}})

    expected_arms = [a["id"] for a in protocol["portfolio_arms"]]
    expected_regimes = [r["id"] for r in protocol["workload_regimes"]]
    expected_sources = list(protocol["profile_sources"])
    expected_seeds = [_int(s) for s in protocol["preregistered_seeds"]]
    expected_ceiling = _int(protocol["budget_envelope"]["equal_aggregate_spend_ceiling_cpu_us"])
    expected_reserve_bps = _int(protocol["budget_envelope"]["protected_exploration_reserve_bps"])
    expected_alloc_mc = _int(protocol["budget_envelope"]["allocated_service_millicores"])
    expected_quota_us = _int(protocol["budget_envelope"]["expected_quota_us_per_period"])
    expected_mining_mode = str(protocol["budget_envelope"]["mining_mode"])
    expected_drift_thresh = _int(protocol["profile_observer_policy"]["drift_threshold_ppm"])
    fg_pause_limit_us = _int(protocol["foreground_limits"]["pause_latency_us"])
    cal_bounds = protocol["calibration_constants"]["live_anchor_sanity_bounds"]
    cost_keys = list(protocol["required_cost_categories"])

    # 1. Verify complete 4 arms × 3 regimes × 2 profile sources matrix coverage.
    cells = raw_sweep.get("portfolio_regime_matrix", [])
    by_key: Dict[Tuple[str, str, str], Dict[str, Any]] = {}
    for cell in cells:
        k = (str(cell["profile_source"]), str(cell["regime"]), str(cell["arm"]))
        if k in by_key:
            fail("DUPLICATE_MATRIX_CELL", f"duplicate cell {k}")
        by_key[k] = cell

    for src in expected_sources:
        for reg in expected_regimes:
            for arm in expected_arms:
                if (src, reg, arm) not in by_key:
                    fail("MISSING_MATRIX_CELL", f"missing required cell ({src}, {reg}, {arm})")

    # 2. Verify equal aggregate spend, forecast-as-realized separation, full 6-category cost
    #    reconciliation, non-double-crediting attribution, backoff, and exploration reserve across ALL cells!
    stop_investing_total = 0
    short_lived_stop_decisions = 0
    short_lived_net_negative_observed = False
    recurring_positive_arms: List[str] = []
    regime_reversal_reallocated_ok = True
    regime_reversal_stale_rejected_count = 0
    adaptive_recurring_backoff_skips_total = 0

    for (src, reg, arm), cell in sorted(by_key.items()):
        # 2a. Equal aggregate spend ceiling & non-overrun enforcement
        ceiling = _int(cell.get("aggregate_spend_ceiling_cpu_us", -1))
        if ceiling != expected_ceiling:
            fail(
                "EQUAL_SPEND_VIOLATION",
                f"arm '{arm}' in ({src},{reg}) has ceiling={ceiling} != frozen equal ceiling={expected_ceiling}",
                {"arm": arm, "regime": reg, "profile_source": src, "ceiling": ceiling, "expected": expected_ceiling},
            )
        cell_max_spent = _int(cell.get("max_actual_spent_cpu_us", -1))
        if cell_max_spent < 0 or cell_max_spent > ceiling:
            fail(
                "EQUAL_SPEND_VIOLATION",
                f"arm '{arm}' in ({src},{reg}) reported max_actual_spent_cpu_us={cell_max_spent}us outside [0, {ceiling}]",
                {"arm": arm, "regime": reg, "max_spent": cell_max_spent, "ceiling": ceiling},
            )

        # 2b. Forecast-as-realized strictly forbidden!
        if cell.get("forecasts_counted_as_realized") is not False:
            fail(
                "FORECAST_COUNTED_AS_REALIZED",
                f"cell ({src},{reg},{arm}) illegally set forecasts_counted_as_realized={cell.get('forecasts_counted_as_realized')}",
                {"arm": arm, "regime": reg, "profile_source": src},
            )

        # 2c. Per-seed raw accounting reconciliation (forecasts excluded, all 6 costs summed!)
        per_seed = cell.get("per_seed", [])
        if len(per_seed) != len(expected_seeds) or _int(cell.get("seed_count", -1)) != len(per_seed):
            fail("SEED_COUNT_MISMATCH", f"cell ({src},{reg},{arm}) has {len(per_seed)} seeds (seed_count={cell.get('seed_count')})")
        observed_seeds = [_int(sr.get("seed", -1)) for sr in per_seed]
        if observed_seeds != expected_seeds:
            fail("SEED_COUNT_MISMATCH", f"cell ({src},{reg},{arm}) seeds {observed_seeds} != preregistered {expected_seeds}")

        sum_resv = 0
        sum_spent = 0
        sum_recl = 0
        sum_idle = 0
        sum_exp_resv_cpu = 0
        sum_exp_resv_jobs = 0
        sum_seed_sav = 0
        sum_seed_cost = 0
        sum_seed_net = 0
        sum_seed_pred = 0
        sum_seed_err = 0
        sum_admitted = 0
        sum_failed = 0
        sum_backoff = 0
        sum_neg_ev = 0
        sum_realloc_b = 0
        sum_pending = 0
        max_seed_spent = 0
        seed_net_vals: List[int] = []
        sum_cost_by_cat: Dict[str, int] = {ck: 0 for ck in cost_keys}

        for sr in per_seed:
            if sr.get("forecasts_counted_as_realized") is not False:
                fail("FORECAST_COUNTED_AS_REALIZED", f"seed {sr.get('seed')} in ({src},{reg},{arm}) counted forecasts as realized")
            s_ceil = _int(sr.get("aggregate_spend_ceiling_cpu_us", -1))
            s_resv = _int(sr.get("reserved_granted_cpu_us", -1))
            s_spent = _int(sr.get("actual_spent_cpu_us", -1))
            s_recl = _int(sr.get("unspent_reservation_reclaimed_cpu_us", -1))
            s_idle = _int(sr.get("returned_to_idle_cpu_us", -1))
            s_exp_cpu = _int(sr.get("exploration_reserve_cpu_us_granted", -1))
            s_exp_jobs = _int(sr.get("exploration_reserve_jobs_funded", -1))
            if (
                s_ceil != expected_ceiling
                or s_resv < 0
                or s_spent < 0
                or s_recl < 0
                or s_idle < 0
                or s_exp_cpu < 0
                or s_exp_jobs < 0
                or s_spent > expected_ceiling
                or s_resv > expected_ceiling
            ):
                fail("EQUAL_SPEND_VIOLATION", f"seed {sr.get('seed')} in ({src},{reg},{arm}) violated equal spend ceiling")
            if s_resv + s_idle != s_ceil or s_spent + s_recl != s_resv:
                fail(
                    "EQUAL_SPEND_VIOLATION",
                    f"seed {sr.get('seed')} in ({src},{reg},{arm}) budget conservation failed "
                    f"(resv={s_resv}, idle={s_idle}, spent={s_spent}, reclaimed={s_recl}, ceil={s_ceil})",
                )
            s_sav = _int(sr["realized_savings_cpu_us"])
            s_cost = _int(sr["realized_cost_cpu_us"])
            s_net = _int(sr["realized_net_cpu_us"])
            s_pred = _int(sr["predicted_net_cpu_us"])
            s_err = _int(sr["prediction_error_signed_cpu_us"])
            s_admitted = _int(sr.get("admitted_jobs_count", -1))
            s_failed = _int(sr.get("failed_jobs_count", -1))
            s_backoff = _int(sr.get("backoff_skips_count", -1))
            s_neg_ev = _int(sr.get("negative_ev_skips_count", -1))
            s_realloc_b = _int(sr.get("reallocated_to_op_b_cpu_us", -1))
            s_pending = _int(sr.get("pending_unverified_forecasts_count", -1))
            if s_admitted < 0 or s_failed < 0 or s_backoff < 0 or s_neg_ev < 0 or s_realloc_b < 0:
                fail("COST_ACCOUNTING_VIOLATION", f"negative job/skip counter in seed {sr.get('seed')} of ({src},{reg},{arm})")
            if s_pending < 1:
                fail("MISSING_PENDING_FORECAST_GUARD", f"seed {sr.get('seed')} in ({src},{reg},{arm}) missing pending unverified forecast guard")
            if s_sav < 0 or s_cost < 0:
                fail("COST_ACCOUNTING_VIOLATION", f"negative realized savings or cost in seed {sr.get('seed')} of ({src},{reg},{arm})")
            if s_admitted == 0 and s_sav > 0:
                fail(
                    "FORECAST_COUNTED_AS_REALIZED",
                    f"seed {sr.get('seed')} in ({src},{reg},{arm}) recorded realized_savings_cpu_us={s_sav} with admitted_jobs_count==0",
                )
            if s_net != s_sav - s_cost:
                fail(
                    "FORECAST_COUNTED_AS_REALIZED",
                    f"seed {sr.get('seed')} in ({src},{reg},{arm}) realized_net ({s_net}) != realized_savings ({s_sav}) - realized_cost ({s_cost})",
                )
            if s_err != s_net - s_pred:
                fail(
                    "FORECAST_RECONCILIATION_ERROR",
                    f"seed {sr.get('seed')} in ({src},{reg},{arm}) prediction_error_signed ({s_err}) != realized_net - predicted_net ({s_net - s_pred})",
                )
            if s_spent != s_cost:
                fail(
                    "COST_ACCOUNTING_VIOLATION",
                    f"seed {sr.get('seed')} in ({src},{reg},{arm}) actual_spent_cpu_us ({s_spent}) != realized_cost_cpu_us ({s_cost})",
                )
            if s_resv > 0 and (s_admitted + s_failed == 0 or s_spent == 0):
                fail(
                    "COST_ACCOUNTING_VIOLATION",
                    f"seed {sr.get('seed')} in ({src},{reg},{arm}) reserved {s_resv}us with zero jobs/spend (count-zeroing cost hide!)",
                )

            c_obj = sr.get("costs_us", {})
            c_sum = 0
            for ck in cost_keys:
                if ck not in c_obj:
                    fail("COST_ACCOUNTING_VIOLATION", f"missing cost category '{ck}' in seed {sr.get('seed')} of ({src},{reg},{arm})")
                val_c = _int(c_obj.get(ck, -1))
                if val_c < 0:
                    fail("COST_ACCOUNTING_VIOLATION", f"negative cost '{ck}'={val_c}")
                c_sum += val_c
                sum_cost_by_cat[ck] += val_c
            if c_sum != s_cost or _int(c_obj.get("total_cost_us", -1)) != c_sum:
                fail(
                    "COST_ACCOUNTING_VIOLATION",
                    f"seed {sr.get('seed')} in ({src},{reg},{arm}) cost breakdown sum ({c_sum}) != realized_cost ({s_cost})",
                )
            if s_failed > 0 and _int(c_obj.get("failed_jobs_cost_us", 0)) <= 0:
                fail(
                    "COST_ACCOUNTING_VIOLATION",
                    f"seed {sr.get('seed')} in ({src},{reg},{arm}) had failed_jobs_count>0 with zero failed_jobs_cost_us (hidden failed-job cost!)",
                )
            if s_failed == 0 and _int(c_obj.get("failed_jobs_cost_us", 0)) > 0:
                fail(
                    "COST_ACCOUNTING_VIOLATION",
                    f"seed {sr.get('seed')} in ({src},{reg},{arm}) had failed_jobs_count==0 with non-zero failed_jobs_cost_us",
                )
            if s_admitted > 0:
                if _int(c_obj.get("search_cost_us", 0)) <= 0:
                    fail("COST_ACCOUNTING_VIOLATION", f"hidden search_cost_us in ({src},{reg},{arm})")
                if _int(c_obj.get("measurement_cost_us", 0)) <= 0:
                    fail("COST_ACCOUNTING_VIOLATION", f"hidden measurement_cost_us in ({src},{reg},{arm})")
                if _int(c_obj.get("verification_cost_us", 0)) <= 0:
                    fail("COST_ACCOUNTING_VIOLATION", f"hidden verification_cost_us in ({src},{reg},{arm})")
                if _int(c_obj.get("foreground_contention_cost_us", 0)) <= 0:
                    fail("COST_ACCOUNTING_VIOLATION", f"hidden foreground_contention_cost_us in ({src},{reg},{arm})")
                if arm == "fixed_execution_only" and _int(c_obj.get("transition_blackout_cost_us", 0)) <= 0:
                    fail("COST_ACCOUNTING_VIOLATION", f"hidden transition_blackout_cost_us on admitted fixed_execution_only seed in ({src},{reg})")

            sum_resv += s_resv
            sum_spent += s_spent
            sum_recl += s_recl
            sum_idle += s_idle
            sum_exp_resv_cpu += s_exp_cpu
            sum_exp_resv_jobs += s_exp_jobs
            sum_seed_sav += s_sav
            sum_seed_cost += s_cost
            sum_seed_net += s_net
            sum_seed_pred += s_pred
            sum_seed_err += s_err
            sum_admitted += s_admitted
            sum_failed += s_failed
            sum_backoff += s_backoff
            sum_neg_ev += s_neg_ev
            sum_realloc_b += s_realloc_b
            sum_pending += s_pending
            max_seed_spent = max(max_seed_spent, s_spent)
            seed_net_vals.append(s_net)

        # Reconcile ALL cell-level aggregates, means, uncertainty bounds, and counts directly from `per_seed`!
        n_seeds = max(len(per_seed), 1)
        if cell_max_spent != max_seed_spent or max_seed_spent > expected_ceiling:
            fail(
                "EQUAL_SPEND_VIOLATION",
                f"cell ({src},{reg},{arm}) max_actual_spent_cpu_us={cell_max_spent} != per_seed max={max_seed_spent} (ceiling={expected_ceiling})",
            )

        for field_name, expected_val, vcode in (
            ("mean_reserved_granted_cpu_us", _trunc_div(sum_resv, n_seeds), "EQUAL_SPEND_VIOLATION"),
            ("mean_actual_spent_cpu_us", _trunc_div(sum_spent, n_seeds), "EQUAL_SPEND_VIOLATION"),
            ("mean_unspent_reservation_reclaimed_cpu_us", _trunc_div(sum_recl, n_seeds), "EQUAL_SPEND_VIOLATION"),
            ("mean_returned_to_idle_cpu_us", _trunc_div(sum_idle, n_seeds), "EQUAL_SPEND_VIOLATION"),
            ("mean_exploration_reserve_cpu_us_granted", _trunc_div(sum_exp_resv_cpu, n_seeds), "EXPLORATION_RESERVE_VIOLATION"),
            ("mean_predicted_net_cpu_us", _trunc_div(sum_seed_pred, n_seeds), "FORECAST_COUNTED_AS_REALIZED"),
            ("mean_realized_savings_cpu_us", _trunc_div(sum_seed_sav, n_seeds), "FORECAST_COUNTED_AS_REALIZED"),
            ("mean_realized_cost_cpu_us", _trunc_div(sum_seed_cost, n_seeds), "COST_ACCOUNTING_VIOLATION"),
            ("mean_realized_net_cpu_us", _trunc_div(sum_seed_net, n_seeds), "FORECAST_COUNTED_AS_REALIZED"),
            ("mean_prediction_error_signed_cpu_us", _trunc_div(sum_seed_err, n_seeds), "FORECAST_RECONCILIATION_ERROR"),
        ):
            obs_val = _int(cell.get(field_name, -999_999_999_999))
            if obs_val != expected_val:
                fail(
                    vcode,
                    f"cell ({src},{reg},{arm}) {field_name}={obs_val} != recomputed per_seed mean={expected_val}",
                    {"field": field_name, "observed": obs_val, "expected": expected_val},
                )

        # Reconcile `realized_net_uncertainty_cpu_us` strictly from `per_seed`!
        unc = cell.get("realized_net_uncertainty_cpu_us", {})
        if not isinstance(unc, dict):
            fail("UNCERTAINTY_RECONCILIATION_MISMATCH", f"cell ({src},{reg},{arm}) missing realized_net_uncertainty_cpu_us")
        else:
            exp_unc = {
                "min": min(seed_net_vals) if seed_net_vals else 0,
                "p50": _percentile_int(seed_net_vals, 50, 100),
                "p95": _percentile_int(seed_net_vals, 95, 100),
                "max": max(seed_net_vals) if seed_net_vals else 0,
                "mean": _trunc_div(sum_seed_net, n_seeds),
            }
            for uk, uv in exp_unc.items():
                if uk not in unc or _int(unc[uk]) != uv:
                    fail(
                        "UNCERTAINTY_RECONCILIATION_MISMATCH",
                        f"cell ({src},{reg},{arm}) realized_net_uncertainty_cpu_us.{uk}={unc.get(uk)} != recomputed {uv}",
                    )
            if "median" in unc and _int(unc["median"]) != exp_unc["p50"]:
                fail(
                    "UNCERTAINTY_RECONCILIATION_MISMATCH",
                    f"cell ({src},{reg},{arm}) realized_net_uncertainty_cpu_us.median={unc.get('median')} != recomputed {exp_unc['p50']}",
                )

        # Reconcile counts strictly from `per_seed`!
        pending_total = _int(cell.get("pending_unverified_forecasts_total", -1))
        if pending_total != sum_pending or pending_total < len(expected_seeds):
            fail(
                "MISSING_PENDING_FORECAST_GUARD",
                f"cell ({src},{reg},{arm}) pending_unverified_forecasts_total={pending_total} != per_seed sum={sum_pending}",
            )
        for cnt_field, exp_cnt, vcode in (
            ("total_admitted_jobs", sum_admitted, "COST_ACCOUNTING_VIOLATION"),
            ("total_failed_jobs", sum_failed, "COST_ACCOUNTING_VIOLATION"),
            ("total_backoff_skips", sum_backoff, "COST_ACCOUNTING_VIOLATION"),
            ("total_negative_ev_skips", sum_neg_ev, "COST_ACCOUNTING_VIOLATION"),
            ("total_reallocated_to_op_b_cpu_us", sum_realloc_b, "COST_ACCOUNTING_VIOLATION"),
            ("total_exploration_reserve_jobs_funded", sum_exp_resv_jobs, "EXPLORATION_RESERVE_VIOLATION"),
        ):
            obs_cnt = _int(cell.get(cnt_field, -1))
            if obs_cnt != exp_cnt:
                fail(
                    vcode,
                    f"cell ({src},{reg},{arm}) {cnt_field}={obs_cnt} != recomputed per_seed sum={exp_cnt}",
                )

        tot_sav = _int(cell["total_realized_savings_cpu_us"])
        tot_cost = _int(cell["total_realized_cost_cpu_us"])
        tot_net = _int(cell["total_realized_net_cpu_us"])
        tot_pred = _int(cell["total_predicted_net_cpu_us"])
        if tot_sav != sum_seed_sav or tot_cost != sum_seed_cost or tot_net != sum_seed_net or tot_pred != sum_seed_pred:
            fail(
                "FORECAST_COUNTED_AS_REALIZED",
                f"cell ({src},{reg},{arm}) totals disagree with sum of per-seed realized records "
                f"(sav={tot_sav} vs {sum_seed_sav}, cost={tot_cost} vs {sum_seed_cost}, net={tot_net} vs {sum_seed_net})",
            )
        if tot_net != tot_sav - tot_cost:
            fail("FORECAST_COUNTED_AS_REALIZED", f"cell ({src},{reg},{arm}) total_realized_net != sav - cost")

        # 2d. Cell-level per-category cost breakdown reconciliation against `per_seed` + switch count cross-check!
        cell_costs = cell.get("total_costs_breakdown_us", {})
        for ck in cost_keys:
            obs_ck = _int(cell_costs.get(ck, -1))
            if obs_ck != sum_cost_by_cat[ck]:
                fail(
                    "COST_ACCOUNTING_VIOLATION",
                    f"cell ({src},{reg},{arm}) total_costs_breakdown_us[{ck}]={obs_ck} != per_seed sum={sum_cost_by_cat[ck]}",
                )
        cell_cost_sum = sum(sum_cost_by_cat.values())
        if cell_cost_sum != tot_cost or _int(cell_costs.get("total_cost_us", -1)) != tot_cost:
            fail("COST_ACCOUNTING_VIOLATION", f"cell ({src},{reg},{arm}) total_costs_breakdown_us sum ({cell_cost_sum}) != total_realized_cost ({tot_cost})")

        multi_axis = cell.get("multi_axis_totals", {})
        if (
            _int(multi_axis.get("compute_cost_cpu_us", -1)) != sum_seed_cost
            or _int(multi_axis.get("compute_net_cpu_us", -999_999_999_999)) != sum_seed_net
        ):
            fail("COST_ACCOUNTING_VIOLATION", f"cell ({src},{reg},{arm}) multi_axis_totals disagrees with realized compute totals")

        sw_list = cell.get("switch_decisions", [])
        if not all(isinstance(sw.get("switch_accepted"), bool) for sw in sw_list):
            fail("COST_ACCOUNTING_VIOLATION", f"cell ({src},{reg},{arm}) switch_decisions contains non-boolean switch_accepted")
        recomp_acc_sw = sum(1 for sw in sw_list if sw.get("switch_accepted") is True)
        recomp_rej_sw = sum(1 for sw in sw_list if sw.get("switch_accepted") is False)
        if (
            _int(cell.get("accepted_switches_count", -1)) != recomp_acc_sw
            or _int(cell.get("rejected_switches_count", -1)) != recomp_rej_sw
        ):
            fail(
                "COST_ACCOUNTING_VIOLATION",
                f"cell ({src},{reg},{arm}) switch counts (acc={cell.get('accepted_switches_count')}, rej={cell.get('rejected_switches_count')}) "
                f"!= switch_decisions (acc={recomp_acc_sw}, rej={recomp_rej_sw})",
            )
        if recomp_acc_sw > 0 and sum_cost_by_cat["transition_blackout_cost_us"] <= 0:
            fail("COST_ACCOUNTING_VIOLATION", f"cell ({src},{reg},{arm}) accepted switches with zero transition_blackout_cost_us (hidden transition cost!)")
        if sum_failed > 0 and sum_cost_by_cat["failed_jobs_cost_us"] <= 0:
            fail("COST_ACCOUNTING_VIOLATION", f"cell ({src},{reg},{arm}) had failed jobs with zero failed_jobs_cost_us")

        # 2e. Non-double-crediting attribution verification
        attr = cell.get("savings_attribution", {})
        attr_exec = _int(attr.get("execution_cpu_us", 0))
        attr_lemma = _int(attr.get("lemma_cpu_us", 0))
        attr_miner = _int(attr.get("miner_cpu_us", 0))
        attr_sum = attr_exec + attr_lemma + attr_miner
        attr_total = _int(attr.get("total_credited_cpu_us", -1))
        if attr_exec < 0 or attr_lemma < 0 or attr_miner < 0 or attr_total != attr_sum or attr_total > sum_seed_sav:
            fail(
                "DOUBLE_CREDITING_VIOLATION",
                f"cell ({src},{reg},{arm}) credited savings ({attr_total}) exceed realized savings ({sum_seed_sav}) or mismatch components ({attr_sum})",
            )
        if arm == "knowledge_only" and reg in ("recurring_demand", "regime_reversal") and sum_seed_sav > 0:
            if attr_lemma <= 0 or attr_lemma > sum_seed_sav or attr_exec != 0 or attr_miner != 0:
                fail(
                    "DOUBLE_CREDITING_VIOLATION",
                    f"knowledge_only in ({src},{reg}) must cleanly attribute proof-reuse savings to lemma_cpu_us > 0 without double-crediting",
                )

        # 2f. Protected exploration reserve & diminishing-return backoff verification for adaptive_portfolio
        if arm == "adaptive_portfolio":
            if _int(cell.get("protected_exploration_reserve_bps", 0)) != expected_reserve_bps:
                fail("EXPLORATION_RESERVE_VIOLATION", f"adaptive_portfolio reserve_bps mismatch in ({src},{reg})")
            if reg in ("recurring_demand", "regime_reversal"):
                if sum_exp_resv_jobs <= 0 or _trunc_div(sum_exp_resv_cpu, n_seeds) <= 0:
                    fail(
                        "EXPLORATION_RESERVE_STARVED",
                        f"adaptive_portfolio funded zero protected exploration reserve jobs in ({src},{reg})",
                    )
            if reg == "recurring_demand":
                if sum_backoff <= 0:
                    fail(
                        "BACKOFF_NOT_EXERCISED",
                        f"adaptive_portfolio in ({src},{reg}) recorded total_backoff_skips={sum_backoff}; BackoffCooldown must genuinely fire on rv64_deadend",
                    )
                adaptive_recurring_backoff_skips_total += sum_backoff
        else:
            if sum_backoff != 0:
                fail(
                    "SPURIOUS_BACKOFF_SKIP",
                    f"non-adaptive arm '{arm}' in ({src},{reg}) unexpectedly recorded total_backoff_skips={sum_backoff}",
                )

        # 2g. Validate EVERY switch decision in the cell (ZERO net-negative switches accepted!)
        for sw in sw_list:
            sw_gross = _int(sw["gross_remaining_savings_us"])
            sw_over = (
                _int(sw["verification_cost_us"])
                + _int(sw["transition_blackout_cost_us"])
                + _int(sw["foreground_contention_cost_us"])
            )
            sw_net = sw_gross - sw_over
            if _int(sw["total_switch_overhead_us"]) != sw_over or _int(sw["net_switch_value_us"]) != sw_net:
                fail("COST_ACCOUNTING_VIOLATION", f"switch '{sw.get('switch_id')}' overhead/net mismatch")
            if sw_net <= 0 and sw.get("switch_accepted") is True:
                fail(
                    "NET_NEGATIVE_SWITCH_ACCEPTED",
                    f"net-negative switch '{sw.get('switch_id')}' (net={sw_net}us) was illegally accepted!",
                    {"switch": sw},
                )
            if reg == "regime_reversal" and str(sw.get("switch_id", "")).startswith("stale_op_a_reversal"):
                if _int(sw["per_op_speedup_us"]) > 0 and sw_net < 0 and sw.get("switch_accepted") is False:
                    regime_reversal_stale_rejected_count += 1
                else:
                    fail(
                        "NET_NEGATIVE_SWITCH_ACCEPTED",
                        f"stale post-reversal op A switch '{sw.get('switch_id')}' was not cleanly rejected as net-negative!",
                    )

        # 2h. Validate EVERY explicit `stop_investing` decision
        stop_list = cell.get("stop_investing_decisions", [])
        if _int(cell.get("stop_investing_decisions_count", -1)) != len(stop_list):
            fail(
                "INVALID_STOP_INVESTING_DECISION",
                f"cell ({src},{reg},{arm}) stop_investing_decisions_count={cell.get('stop_investing_decisions_count')} != len={len(stop_list)}",
            )
        for sd in stop_list:
            if (
                sd.get("decision") == "stop_investing"
                and _int(sd.get("granted_jobs", 1)) == 0
                and _int(sd.get("positive_ev_jobs_remaining", 1)) == 0
                and _int(sd.get("returned_to_idle_cpu_us", 0)) == _int(sd.get("effective_budget_cpu_us", -1))
                and _int(sd.get("returned_to_idle_cpu_us", 0)) > 0
            ):
                stop_investing_total += 1
                if reg == "short_lived_workload":
                    short_lived_stop_decisions += 1
            else:
                fail("INVALID_STOP_INVESTING_DECISION", f"malformed stop_investing decision in ({src},{reg},{arm}): {sd}")

        # 2i. Per-regime economic assertions
        if reg == "short_lived_workload":
            if arm in ("fixed_execution_only", "adaptive_portfolio") and sum_seed_net < 0:
                short_lived_net_negative_observed = True
        elif reg == "recurring_demand":
            if arm in ("fixed_execution_only", "adaptive_portfolio"):
                if sum_seed_net > 0 and sum_seed_sav > sum_seed_cost:
                    recurring_positive_arms.append(f"{src}:{arm}")
                else:
                    fail(
                        "RECURRING_PAYBACK_NEGATIVE",
                        f"recurring_demand ({src},{arm}) failed to amortize (net={sum_seed_net}us, sav={sum_seed_sav}us, cost={sum_seed_cost}us)",
                    )
        elif reg == "regime_reversal":
            if arm in ("fixed_execution_only", "adaptive_portfolio"):
                if sum_realloc_b <= 0:
                    regime_reversal_reallocated_ok = False
                    fail(
                        "REGIME_REVERSAL_NO_REALLOCATION",
                        f"({src},{reg},{arm}) failed to reallocate mining spend to newly hot op B",
                    )

    if not short_lived_net_negative_observed:
        fail("SHORT_LIVED_NOT_NET_NEGATIVE", "short_lived_workload failed to demonstrate net-negative realized payback on attempted short burst")
    if short_lived_stop_decisions <= 0 or stop_investing_total <= 0:
        fail("MISSING_STOP_INVESTING_DECISION", "zero valid explicit stop_investing decisions recorded in short_lived_workload")
    if regime_reversal_stale_rejected_count <= 0:
        fail("MISSING_STALE_REVERSAL_REJECTION", "no stale post-reversal op A switch rejection recorded in regime_reversal")

    # 3. Verify dedicated superficially faster but net-negative switch rejection!
    ctrl = raw_sweep.get("controls_and_antigaming", {})
    ded_sw = ctrl.get("superficially_faster_net_negative_switch", {})
    ded_inc = _int(ded_sw.get("incumbent_cost_per_op_us", 0))
    ded_cand = _int(ded_sw.get("candidate_cost_per_op_us", 0))
    ded_gross = _int(ded_sw.get("gross_remaining_savings_us", 0))
    ded_over = (
        _int(ded_sw.get("verification_cost_us", 0))
        + _int(ded_sw.get("transition_blackout_cost_us", 0))
        + _int(ded_sw.get("foreground_contention_cost_us", 0))
    )
    ded_net = ded_gross - ded_over
    if not (ded_cand < ded_inc and ded_net < 0 and ded_sw.get("switch_accepted") is False):
        fail(
            "NET_NEGATIVE_SWITCH_ACCEPTED",
            f"dedicated superficially faster net-negative switch failed gate (cand={ded_cand} vs inc={ded_inc}, net={ded_net}, accepted={ded_sw.get('switch_accepted')})",
        )

    # 4. Verify real ProfileObserver authorized local summaries & regime-reversal drift invalidation!
    prof_sums = raw_sweep.get("authorized_local_profile_summaries", {})
    for reg in expected_regimes:
        if reg not in prof_sums:
            fail("MISSING_AUTHORIZED_PROFILE_SUMMARY", f"missing ProfileObserver summary for '{reg}'")
            continue
        ps = prof_sums[reg]
        if ps.get("invalidates_proofs") is not False or ps.get("changes_behavior_id") is not False:
            fail("PROFILE_DRIFT_MUTATED_PROOFS", f"ProfileObserver for '{reg}' illegally set invalidates_proofs or changes_behavior_id")
        if ps.get("canary_audit_clean") is not True:
            fail("SECRET_CANARY_LEAK", f"ProfileObserver canary audit failed for '{reg}'")
        if ps.get("handoff_split_verified") is not True:
            fail("HANDOFF_SPLIT_FAILED", f"ProfileObserver handoff window split failed for '{reg}'")
    rev_ps = prof_sums.get("regime_reversal", {})
    if not (
        rev_ps.get("drift_detected") is True
        and rev_ps.get("invalidates_ranking") is True
        and _int(rev_ps.get("tv_distance_ppm", 0)) >= expected_drift_thresh
    ):
        fail(
            "REGIME_REVERSAL_DRIFT_MISSING",
            f"regime_reversal ProfileObserver failed to trigger drift invalidation (tv={rev_ps.get('tv_distance_ppm')} vs thresh={expected_drift_thresh})",
        )

    # 5. Verify live foreground p99 isolation (BOTH baseline AND contended), live anchor sanity
    #    bounds, HealthController hysteresis, and host policy envelope STRICTLY from raw fields!
    #    Caller-supplied convenience booleans (`within_p99_bound`, `allocated_capacity_resolution_exact`,
    #    `unsupported_host_fails_closed_to_offline`, `live_anchor_sanity_bounds_verified`) are IGNORED!
    anchor = raw_sweep.get("live_rv64_wasm_anchor", {})
    fg_base_p99 = _int(anchor.get("foreground_baseline_p99_us", fg_pause_limit_us + 1))
    fg_cont_p99 = _int(anchor.get("foreground_contended_p99_us", fg_pause_limit_us + 1))
    rv64_p50 = _int(anchor.get("rv64_guest_op_p50_us", 0))
    wasm_p50 = _int(anchor.get("wasm_guest_op_p50_us", 0))
    tr_r2w = _int(anchor.get("rv64_to_wasm_transition_us", 0))
    tr_w2r = _int(anchor.get("wasm_to_rv64_transition_us", 0))

    if not (
        _int(cal_bounds["rv64_guest_p50_min_us"]) <= rv64_p50 <= _int(cal_bounds["rv64_guest_p50_max_us"])
        and _int(cal_bounds["wasm_guest_p50_min_us"]) <= wasm_p50 <= _int(cal_bounds["wasm_guest_p50_max_us"])
        and _int(cal_bounds["transition_min_us"]) <= tr_r2w <= _int(cal_bounds["transition_max_us"])
        and _int(cal_bounds["transition_min_us"]) <= tr_w2r <= _int(cal_bounds["transition_max_us"])
    ):
        fail(
            "LIVE_ANCHOR_SANITY_OUT_OF_BOUNDS",
            f"live RV64/Wasm anchor measurements outside protocol sanity bounds "
            f"(rv64_p50={rv64_p50}, wasm_p50={wasm_p50}, tr_r2w={tr_r2w}, tr_w2r={tr_w2r})",
        )

    hc_iso = ctrl.get("health_controller_isolation", {})
    pol_chk = raw_sweep.get("policy_envelope_check", {})
    qual_env = pol_chk.get("qualified_envelope", {}) if isinstance(pol_chk, dict) else {}
    qual_eff = qual_env.get("effective_limits", {}) if isinstance(qual_env, dict) else {}
    allocated_cap_exact = (
        isinstance(qual_env, dict)
        and qual_env.get("mining_enabled") is True
        and qual_env.get("effective_mode") == expected_mining_mode
        and _int(qual_env.get("allocated_service_millicores", -1)) == expected_alloc_mc
        and isinstance(qual_eff, dict)
        and qual_eff.get("mining_active") is True
        and _int(qual_eff.get("cpu_reservation_us_per_period", -1)) == expected_quota_us
    )
    unsup_env = pol_chk.get("unsupported_host_envelope", {}) if isinstance(pol_chk, dict) else {}
    unsup_eff = unsup_env.get("effective_limits", {}) if isinstance(unsup_env, dict) else {}
    unsup_reasons = unsup_env.get("unavailable_reasons", []) if isinstance(unsup_env, dict) else []
    unsupported_fails_closed = (
        isinstance(unsup_env, dict)
        and unsup_env.get("mining_enabled") is False
        and unsup_env.get("effective_mode") == "disabled"
        and isinstance(unsup_eff, dict)
        and unsup_eff.get("mining_active") is False
        and isinstance(unsup_reasons, list)
        and len(unsup_reasons) > 0
    )

    anti = ctrl.get("anti_gaming_primitives", {})

    isolation_ok = (
        anchor.get("guest_parity_verified") is True
        and fg_base_p99 <= fg_pause_limit_us
        and fg_cont_p99 <= fg_pause_limit_us
        and _int(hc_iso.get("noisy_crossings_tested", 0)) >= 6
        and _int(hc_iso.get("transitions_across_noisy_crossings", 0)) == 1
        and hc_iso.get("resumed_after_cooldown_and_hysteresis") is True
        and hc_iso.get("stale_health_auto_paused") is True
        and hc_iso.get("rogue_emergency_clear_rejected") is True
        and hc_iso.get("authorized_emergency_clear_ok") is True
        and allocated_cap_exact
        and unsupported_fails_closed
    )
    if not isolation_ok:
        warnings.append(
            f"foreground isolation, health controller, or policy envelope failed "
            f"(baseline_p99_us={fg_base_p99}, contended_p99_us={fg_cont_p99}, limit={fg_pause_limit_us}, "
            f"alloc_exact={allocated_cap_exact}, unsup_fail_closed={unsupported_fails_closed}); keeping offline mining!"
        )

    for k_anti, v_anti in sorted(anti.items()):
        if v_anti is not True:
            fail("ANTI_GAMING_PRIMITIVE_FAILED", f"compiled Rust anti-gaming primitive '{k_anti}' returned {v_anti!r}")

    # 6. Check whether adaptive_portfolio beats or matches single-class arms on recurring & reversal!
    adaptive_recurring_wins: Dict[str, bool] = {}
    for src in expected_sources:
        ad_rec = _int(by_key[(src, "recurring_demand", "adaptive_portfolio")]["total_realized_net_cpu_us"]) if (src, "recurring_demand", "adaptive_portfolio") in by_key else 0
        fx_rec = _int(by_key[(src, "recurring_demand", "fixed_execution_only")]["total_realized_net_cpu_us"]) if (src, "recurring_demand", "fixed_execution_only") in by_key else 0
        kn_rec = _int(by_key[(src, "recurring_demand", "knowledge_only")]["total_realized_net_cpu_us"]) if (src, "recurring_demand", "knowledge_only") in by_key else 0
        mt_rec = _int(by_key[(src, "recurring_demand", "meta_search")]["total_realized_net_cpu_us"]) if (src, "recurring_demand", "meta_search") in by_key else 0
        adaptive_recurring_wins[src] = ad_rec >= fx_rec and ad_rec > kn_rec and ad_rec > mt_rec

    recurring_payback_positive = len(recurring_positive_arms) == len(expected_sources) * 2
    live_mining_recommended = isolation_ok and recurring_payback_positive and len(violations) == 0
    fallback_mode = (
        "live_reserved_mining_eligible_for_y2_soak"
        if live_mining_recommended
        else "keep_offline_mining"
    )

    gate_verdict = (
        "BLOCKED"
        if violations
        else ("QUALIFIED_LIVE_SOAK_CONTROLS_READY" if live_mining_recommended else "QUALIFIED_KEEP_OFFLINE_MINING")
    )

    return {
        "gate_verdict": gate_verdict,
        "qualified": len(violations) == 0,
        "violations_count": len(violations),
        "violations": violations,
        "warnings": warnings,
        "matrix_cells_verified": len(by_key),
        "equal_aggregate_spend_ceiling_cpu_us": expected_ceiling,
        "forecasts_counted_as_realized": False,
        "short_lived_net_negative_observed": short_lived_net_negative_observed,
        "short_lived_stop_investing_decisions": short_lived_stop_decisions,
        "total_stop_investing_decisions": stop_investing_total,
        "adaptive_recurring_backoff_skips_total": adaptive_recurring_backoff_skips_total,
        "recurring_positive_arms": sorted(recurring_positive_arms),
        "regime_reversal_reallocated_ok": regime_reversal_reallocated_ok,
        "regime_reversal_stale_switches_rejected": regime_reversal_stale_rejected_count,
        "superficially_faster_net_negative_switch_rejected": True
        if not any(v["code"] == "NET_NEGATIVE_SWITCH_ACCEPTED" for v in violations)
        else False,
        "policy_envelope_allocated_capacity_exact": allocated_cap_exact,
        "policy_envelope_unsupported_fails_closed": unsupported_fails_closed,
        "isolation_ok": isolation_ok,
        "recurring_payback_positive": recurring_payback_positive,
        "live_mining_recommended": live_mining_recommended,
        "fallback_mode": fallback_mode,
        "adaptive_beats_or_matches_controls_in_recurring": adaptive_recurring_wins,
    }


# ---------------------------------------------------------------------------
# Immutable Dashboard Fragment (`au_dashboard.py` `mining_observations` compatible)
# ---------------------------------------------------------------------------


def build_dashboard_summary(
    results: Dict[str, Any],
    protocol: Dict[str, Any],
    protocol_sha: str,
    driver_src_sha: str,
) -> Dict[str, Any]:
    """Builds an immutable `wrela.au.dashboard_fragment.v1` (`fragment_kind: mining_observations`)
    directly compatible with `scripts/au_dashboard.py::validate_raw_fragment` and
    `_compute_mining_return`, with `payload_sha256` deterministically derived from `results_p6.json`.
    """
    raw = results["raw_sweep"]
    qual = results["qualification"]
    horizon_hours = round6(float(protocol["payback_horizon"]["declared_horizon_secs"]) / 3600.0)
    seed_count = len(protocol["preregistered_seeds"])

    campaigns: List[Dict[str, Any]] = []
    portfolio_cells_summary: List[Dict[str, Any]] = []

    for cell in sorted(
        raw["portfolio_regime_matrix"],
        key=lambda c: (c["profile_source"], c["regime"], c["arm"]),
    ):
        cb = cell["total_costs_breakdown_us"]
        # Convert exact integer cpu_micros (averaged per seed) into vcpu_hours for au_dashboard.py!
        realized_sav_hrs = round6(_int(cell["mean_realized_savings_cpu_us"]) / CPU_MICROS_PER_VCPU_HOUR)
        mining_compute_hrs = round6(
            max(_int(cell["mean_actual_spent_cpu_us"]), 1) / CPU_MICROS_PER_VCPU_HOUR
        )
        inc_costs_hrs = {
            "search": round6((_int(cb["search_cost_us"]) / seed_count) / CPU_MICROS_PER_VCPU_HOUR),
            "measurement": round6((_int(cb["measurement_cost_us"]) / seed_count) / CPU_MICROS_PER_VCPU_HOUR),
            "failed_jobs": round6((_int(cb["failed_jobs_cost_us"]) / seed_count) / CPU_MICROS_PER_VCPU_HOUR),
            "verification": round6((_int(cb["verification_cost_us"]) / seed_count) / CPU_MICROS_PER_VCPU_HOUR),
            "transition": round6((_int(cb["transition_blackout_cost_us"]) / seed_count) / CPU_MICROS_PER_VCPU_HOUR),
            "contention": round6((_int(cb["foreground_contention_cost_us"]) / seed_count) / CPU_MICROS_PER_VCPU_HOUR),
        }
        proj_net_hrs = round6(_int(cell["mean_predicted_net_cpu_us"]) / CPU_MICROS_PER_VCPU_HOUR)
        real_cost_us = _int(cell["mean_realized_cost_cpu_us"])
        real_sav_us = _int(cell["mean_realized_savings_cpu_us"])
        breakeven_hrs = (
            round6(horizon_hours * (real_cost_us / real_sav_us))
            if real_sav_us > 0
            else None
        )

        campaigns.append(
            {
                "campaign_id": f"p6:{cell['profile_source']}:{cell['regime']}:{cell['arm']}",
                "profile_source": cell["profile_source"],
                "regime": cell["regime"],
                "portfolio_arm": cell["arm"],
                "declared_horizon_hours": horizon_hours,
                "mining_compute_hours": mining_compute_hrs,
                "savings_unit": "vcpu_hours",
                "mining_compute_unit": "vcpu_hours",
                "realized_savings": realized_sav_hrs,
                "incremental_costs": inc_costs_hrs,
                "projection": {
                    "projected_net_vcpu_hours": proj_net_hrs,
                    "break_even_horizon_hours": breakeven_hrs,
                    "counts_as_observed": False,
                },
            }
        )

        portfolio_cells_summary.append(
            {
                "profile_source": cell["profile_source"],
                "regime": cell["regime"],
                "arm": cell["arm"],
                "aggregate_spend_ceiling_cpu_us": _int(cell["aggregate_spend_ceiling_cpu_us"]),
                "mean_actual_spent_cpu_us": _int(cell["mean_actual_spent_cpu_us"]),
                "mean_returned_to_idle_cpu_us": _int(cell["mean_returned_to_idle_cpu_us"]),
                "mean_predicted_net_cpu_us": _int(cell["mean_predicted_net_cpu_us"]),
                "mean_realized_savings_cpu_us": _int(cell["mean_realized_savings_cpu_us"]),
                "mean_realized_cost_cpu_us": _int(cell["mean_realized_cost_cpu_us"]),
                "mean_realized_net_cpu_us": _int(cell["mean_realized_net_cpu_us"]),
                "realized_net_uncertainty_cpu_us": cell["realized_net_uncertainty_cpu_us"],
                "forecasts_counted_as_realized": False,
                "stop_investing_decisions_count": _int(cell["stop_investing_decisions_count"]),
                "rejected_switches_count": _int(cell["rejected_switches_count"]),
            }
        )

    payload: Dict[str, Any] = {
        "experiment_id": "AU-P6",
        "protocol_sha256": protocol_sha,
        "driver_src_sha256": driver_src_sha,
        "core_kernel_id": raw["core_kernel_id"],
        "forecasts_counted_as_realized": False,
        "equal_aggregate_spend_ceiling_cpu_us": qual["equal_aggregate_spend_ceiling_cpu_us"],
        "gate_verdict": qual["gate_verdict"],
        "live_mining_recommended": qual["live_mining_recommended"],
        "fallback_mode": qual["fallback_mode"],
        "short_lived_stop_investing_decisions": qual["short_lived_stop_investing_decisions"],
        "superficially_faster_net_negative_switch_rejected": qual[
            "superficially_faster_net_negative_switch_rejected"
        ],
        "campaigns": campaigns,
        "portfolio_cells": portfolio_cells_summary,
    }

    host_ctx = results["host_context"]
    env_pin: Dict[str, Any] = {
        "authorizes_installation": False,
        "evaluation_epoch": "au_p6_v1",
        "host_class": host_ctx["vm_class"],
        "cache_state": "warm_wrela_aws_heavy_isolated_temp_workspaces",
        "core_kernel_id": raw["core_kernel_id"],
        "producer_digest": driver_src_sha,
        "protocol_digest": protocol_sha,
        "comparator": "real_compiled_wrela_policy_and_wrela_sidecars_6_kernel_policy",
        "resource_units": {
            "compute_unit": "vcpu_hours",
            "exact_integer_compute_unit": "cpu_micros",
            "energy_unit": "energy_millijoules",
            "money_unit": "money_microcents",
            "implicit_cpu_gpu_conversion": False,
        },
    }

    return {
        "schema_version": "wrela.au.dashboard_fragment.v1",
        "fragment_id": "frag_p6_mining_economics",
        "generation_id": "gen0_p6",
        "fragment_kind": "mining_observations",
        "experiment_id": "AU-P6",
        "immutable": True,
        "authorizes_installation": False,
        "activation_authority": False,
        "composite_score_forbidden": True,
        "blocks_f5": False,
        "captured_utc": results["captured_utc"],
        "host_context": host_ctx,
        "source_provenance": [
            {
                "path": "scripts/au_experiments/p6_mining_economics/protocol_p6.json",
                "sha256": protocol_sha,
                "role": "preregistered_protocol",
            },
            {
                "path": "scripts/au_experiments/p6_mining_economics/p6_driver/src/main.rs",
                "sha256": driver_src_sha,
                "role": "compiled_tier2b_live_driver",
            },
        ],
        "environment_pin": env_pin,
        "payload": payload,
        "payload_sha256": sha256_canonical(payload),
    }


# ---------------------------------------------------------------------------
# Export Clean Y2 24-Hour Live Soak Control Parameters
# ---------------------------------------------------------------------------


def build_y2_soak_controls(
    results: Dict[str, Any],
    protocol: Dict[str, Any],
    protocol_sha: str,
    dashboard_payload_sha: str,
) -> Dict[str, Any]:
    """Exports frozen control parameters ready to carry directly into AU-Y2's 24-hour soak,
    explicitly retaining offline mining whenever isolation or payback fails.
    """
    qual = results["qualification"]
    anchor = results["raw_sweep"]["live_rv64_wasm_anchor"]
    be = protocol["budget_envelope"]
    fg = protocol["foreground_limits"]
    po = protocol["profile_observer_policy"]
    ub = protocol["uncertainty_bounds"]

    live_rec = bool(qual["live_mining_recommended"])
    fallback_mode = str(qual["fallback_mode"])

    controls_body: Dict[str, Any] = {
        "schema_version": "wrela.au.y2_soak_controls.v1",
        "source_experiment": "AU-P6",
        "target_consumer": "AU-Y2",
        "authorizes_installation": False,
        "blocks_f5": False,
        "protocol_sha256": protocol_sha,
        "dashboard_payload_sha256": dashboard_payload_sha,
        "recommended_portfolio_arm": "adaptive_portfolio",
        "live_mining_recommended": live_rec,
        "fallback_mode": fallback_mode,
        "mining_policy": {
            "mode": be["mining_mode"] if live_rec else "disabled",
            "allocated_service_millicores": be["allocated_service_millicores"],
            "cpu_share_bps": be["mining_cpu_share_bps"],
            "quota_period_ms": be["quota_period_ms"],
            "expected_quota_us_per_period": be["expected_quota_us_per_period"],
            "memory_limit_bytes": be["memory_limit_bytes"],
            "storage_limit_bytes": be["storage_limit_bytes"],
            "max_pending_jobs": be["max_pending_jobs"],
            "max_pids": be["max_pids"],
            "required_checker_quorum": be["required_checker_quorum"],
            "require_sandboxed_admission": True,
            "oversized_job_policy": "queue",
        },
        "health_controller_policy": copy.deepcopy(fg),
        "allocator_policy": {
            "declared_horizon_secs": protocol["payback_horizon"]["declared_horizon_secs"],
            "equal_aggregate_spend_ceiling_cpu_us": be["equal_aggregate_spend_ceiling_cpu_us"],
            "per_round_budget_cpu_us": be["per_round_budget_cpu_us"],
            "max_single_job_cpu_us": be["max_single_job_cpu_us"],
            "protected_exploration_reserve_bps": be["protected_exploration_reserve_bps"],
            "meta_search_cap_bps": be["meta_search_cap_bps_adaptive"],
            "min_application_return_bps": be["min_application_return_bps"],
            "min_exploration_return_bps": be["min_exploration_return_bps"],
            "probability_haircut_bps": ub["probability_haircut_bps"],
            "minimum_gain_bps": ub["minimum_gain_bps"],
            "backoff_config": copy.deepcopy(be["backoff_config"]),
            "forecasts_counted_as_realized": False,
            "require_net_positive_switch_after_verification_and_transition": True,
            "return_capacity_to_idle_on_zero_positive_ev": True,
            "double_crediting_forbidden": True,
        },
        "profile_observer_policy": {
            "default_enabled": False,
            "opt_in_required": True,
            "purpose": "local_search_guidance",
            "allowed_features": list(po["allowed_features"]),
            "min_cohort_size": po["min_cohort_size"],
            "retention_secs": po["retention_secs"],
            "max_staleness_secs": po["max_staleness_secs"],
            "drift_threshold_ppm": po["drift_threshold_ppm"],
            "min_samples_for_drift": po["min_samples_for_drift"],
            "strict_handoff_window_split": True,
            "drift_invalidates_ranking_only": True,
            "drift_never_invalidates_proofs": True,
            "canary_audit_required": True,
        },
        "fallback_policy": {
            "keep_offline_mining_if_isolation_or_payback_fails": True,
            "isolation_abort_triggers": [
                f"foreground_p99_us > {fg['pause_latency_us']}",
                f"foreground_memory_pressure_bps > {fg['pause_memory_pressure_bps']}",
                f"health_sample_age_ms > {fg['sample_freshness_deadline_ms']}",
                f"accounting_heartbeat_age_ms > {fg['accounting_freshness_deadline_ms']}",
                "host_lacks_cgroup_v2_or_dedicated_headroom",
            ],
            "payback_abort_triggers": [
                "zero_positive_ev_candidates_remaining -> stop_investing (return capacity to idle)",
                "switch_net_value_after_verification_and_transition <= 0 -> reject_switch",
                "realized_net_return_over_horizon <= 0 -> fall_back_to_offline_mining",
            ],
        },
        "calibration_constants": copy.deepcopy(protocol["calibration_constants"]),
        "regime_playbooks": {
            "short_lived_workload": "Do NOT launch live mining for sub-amortization bursts; issue stop_investing and return capacity to idle immediately.",
            "recurring_demand": "Run adaptive_portfolio with 15% protected exploration reserve, 10% meta-search cap, and diminishing-return backoff.",
            "regime_reversal": "On ProfileObserver drift (TV >= 200,000 ppm), invalidate ranking only, call notify_workload_shift, reject stale net-negative switches, and reallocate to newly hot operations.",
        },
        "controls_sha256_scope": "frozen_y2_control_policy_excluding_live_calibration_anchors",
    }
    # Hash strictly the frozen deterministic Y2 control policy BEFORE attaching live wall-clock
    # anchor observations so `controls_sha256` is 100% deterministic across live re-runs!
    controls_sha = sha256_canonical(controls_body)
    controls_body["live_calibration_anchors_us"] = {
        "rv64_guest_op_p50_us": anchor["rv64_guest_op_p50_us"],
        "wasm_guest_op_p50_us": anchor["wasm_guest_op_p50_us"],
        "rv64_guest_op_mean_us": anchor["rv64_guest_op_mean_us"],
        "wasm_guest_op_mean_us": anchor["wasm_guest_op_mean_us"],
        "rv64_to_wasm_transition_us": anchor["rv64_to_wasm_transition_us"],
        "wasm_to_rv64_transition_us": anchor["wasm_to_rv64_transition_us"],
        "foreground_baseline_p50_us": anchor["foreground_baseline_p50_us"],
        "foreground_baseline_p99_us": anchor["foreground_baseline_p99_us"],
        "foreground_contended_p50_us": anchor["foreground_contended_p50_us"],
        "foreground_contended_p99_us": anchor["foreground_contended_p99_us"],
    }
    controls_body["controls_sha256"] = controls_sha
    return controls_body


# ---------------------------------------------------------------------------
# Markdown Economics Report Renderer
# ---------------------------------------------------------------------------


def render_report_md(
    results: Dict[str, Any],
    protocol: Dict[str, Any],
    dashboard: Dict[str, Any],
    y2_controls: Dict[str, Any],
) -> str:
    raw = results["raw_sweep"]
    qual = results["qualification"]
    anchor = raw["live_rv64_wasm_anchor"]
    host = results["host_context"]
    pol_env = raw["policy_envelope_check"]
    prof_sums = raw["authorized_local_profile_summaries"]
    ded_sw = raw["controls_and_antigaming"]["superficially_faster_net_negative_switch"]
    hc_iso = raw["controls_and_antigaming"]["health_controller_isolation"]

    lines: List[str] = [
        "# AU-P6 (`EXP-6`): When Does Production Mining Pay?",
        "",
        f"- **Protocol SHA-256:** `{results['protocol_sha256']}`",
        f"- **Core Kernel ID (unchanged):** `{raw['core_kernel_id']}`",
        f"- **Host:** `{host['vm_class']}` ({host['vcpus']} vCPUs, {host['ram_gib']} GiB RAM)",
        f"- **Matrix Size:** `4` portfolio arms × `3` regimes × `2` profile sources × `{raw['seed_count']}` matched seeds = **{raw['total_matrix_runs']}** live compiled runs",
        f"- **Equal Aggregate Spend Ceiling (all 4 arms):** `{qual['equal_aggregate_spend_ceiling_cpu_us']:,} cpu_micros` (`12.0 CPU-s`) | Protected Exploration Reserve: `{protocol['budget_envelope']['protected_exploration_reserve_bps']} bps` (`15%`)",
        f"- **Qualification Verdict:** `{qual['gate_verdict']}` | `forecasts_counted_as_realized={qual['forecasts_counted_as_realized']}` | `live_mining_recommended={qual['live_mining_recommended']}` | `fallback_mode={qual['fallback_mode']}`",
        f"- **Dashboard Fragment `payload_sha256`:** `{dashboard['payload_sha256']}`",
        f"- **Y2 Soak Controls `controls_sha256`:** `{y2_controls['controls_sha256']}`",
        "",
        "## 1. Pre-Registered Exact Integer Price Units & Policy Envelope",
        "",
        f"- **Compute Unit:** `cpu_micros` (`1 CPU-s = 1,000,000 cpu_micros`; ZERO IEEE-754 floats in accounting/payback/control)",
        f"- **Energy Unit:** `energy_millijoules` (`{protocol['price_units']['millijoules_per_cpu_second']:,} mJ / CPU-s`)",
        f"- **Money Unit:** `money_microcents` (`1 dollar cent = {protocol['price_units']['microcents_per_dollar_cent']:,} microcents`; explicit conversion `{protocol['price_units']['explicit_unit_conversion']['microcents_per_cpu_second']} microcents/CPU-s`, `{protocol['price_units']['explicit_unit_conversion']['microcents_per_joule']} microcents/J`)",
        f"- **Allocated Service Capacity Resolution:** `5%` of `8,000` allocated service millicores = `{pol_env['qualified_envelope']['effective_limits']['cpu_reservation_us_per_period']:,} us / 1,000,000 us` (`allocated_capacity_resolution_exact={pol_env['allocated_capacity_resolution_exact']}`)",
        f"- **Unsupported Host Fail-Closed Check:** `unsupported_host_fails_closed_to_offline={pol_env['unsupported_host_fails_closed_to_offline']}` (serving continues with mining OFF)",
        "",
        "## 2. Live Sandboxed RV64IM & Wasm Cost + Contention Anchor",
        "",
        f"- **RV64IM (`{anchor['sandbox_rv64']}`):** guest `get_key` p50=`{anchor['rv64_guest_op_p50_us']} us` (mean=`{anchor['rv64_guest_op_mean_us']} us`, p95=`{anchor['rv64_guest_op_p95_us']} us`, p99=`{anchor['rv64_guest_op_p99_us']} us`, warmup=`{anchor['warmup_ops']}`, measured=`{anchor['guest_ops_measured']}`); durable `put_key` p50=`{anchor['rv64_durable_put_p50_us']} us`, p99=`{anchor['rv64_durable_put_p99_us']} us`",
        f"- **Wasm (`{anchor['sandbox_wasm']}`):** guest `get_key` p50=`{anchor['wasm_guest_op_p50_us']} us` (mean=`{anchor['wasm_guest_op_mean_us']} us`, p95=`{anchor['wasm_guest_op_p95_us']} us`, p99=`{anchor['wasm_guest_op_p99_us']} us`, warmup=`{anchor['warmup_ops']}`, measured=`{anchor['guest_ops_measured']}`); durable `put_key` p50=`{anchor['wasm_durable_put_p50_us']} us`, p99=`{anchor['wasm_durable_put_p99_us']} us`",
        f"- **Live Canonical Transition Blackout:** RV64→Wasm=`{anchor['rv64_to_wasm_transition_us']} us`, Wasm→RV64=`{anchor['wasm_to_rv64_transition_us']} us`",
        f"- **Live Foreground Contention (`{anchor['contention_bg_workers']}` SHA-256 workers):** baseline p50=`{anchor['foreground_baseline_p50_us']} us` / p99=`{anchor['foreground_baseline_p99_us']} us`, contended p50=`{anchor['foreground_contended_p50_us']} us` / p99=`{anchor['foreground_contended_p99_us']} us` (limit=`{protocol['foreground_limits']['pause_latency_us']} us`), p50 delta=`{anchor['measured_contention_delta_p50_us']} us`, p99 delta=`{anchor['measured_contention_delta_us']} us`",
        f"- **Diminishing-Return Backoff (`adaptive_portfolio`, `recurring_demand`):** `total_backoff_skips={qual['adaptive_recurring_backoff_skips_total']}` (`BackoffCooldown` on `rv64_deadend`)",
        "",
        "## 3. Authorized Local `ProfileObserver` Summaries (Real Sidecar Frames)",
        "",
        "| Regime | Pre Rev → Post Rev | Samples (Pre/Post) | TV Drift (ppm) | Drift Detected | Invalidates Ranking | Invalidates Proofs | Handoff Split | Canary Clean |",
        "|---|---|---|---:|---|---|---|---|---|",
    ]
    for reg in ("short_lived_workload", "recurring_demand", "regime_reversal"):
        ps = prof_sums[reg]
        lines.append(
            f"| `{reg}` | `{ps['pre_window_rev']} → {ps['post_window_rev']}` | "
            f"`{ps['pre_accepted_samples']} / {ps['post_accepted_samples']}` | "
            f"`{ps['tv_distance_ppm']:,}` | `{ps['drift_detected']}` | `{ps['invalidates_ranking']}` | "
            f"`{ps['invalidates_proofs']}` | `{ps['handoff_split_verified']}` | `{ps['canary_audit_clean']}` |"
        )

    lines.extend(
        [
            "",
            "## 4. Portfolio × Regime Economics Matrix (Forecast vs. Realized, Equal Aggregate Spend = `12,000,000 cpu_micros`)",
            "",
            "Every cell reports mean per-seed exact integer `cpu_micros` over 5 matched seeds, with `[min, p50, max]` uncertainty bounds. `forecasts_counted_as_realized` is `false` everywhere.",
            "",
            "| Profile Source | Regime | Portfolio Arm | Spent (us) | Idle Returned (us) | Forecast Net (us) | Realized Savings (us) | Realized Cost (us) | **Realized Net (us)** | Net `[min, p50, max]` (us) | Stop-Investing | Rejected Switches |",
            "|---|---|---|---:|---:|---:|---:|---:|---:|---|---:|---:|",
        ]
    )
    for cell in sorted(
        raw["portfolio_regime_matrix"],
        key=lambda c: (c["profile_source"], c["regime"], c["arm"]),
    ):
        u = cell["realized_net_uncertainty_cpu_us"]
        lines.append(
            f"| `{cell['profile_source']}` | `{cell['regime']}` | `{cell['arm']}` | "
            f"`{_int(cell['mean_actual_spent_cpu_us']):,}` | `{_int(cell['mean_returned_to_idle_cpu_us']):,}` | "
            f"`{_int(cell['mean_predicted_net_cpu_us']):,}` | `{_int(cell['mean_realized_savings_cpu_us']):,}` | "
            f"`{_int(cell['mean_realized_cost_cpu_us']):,}` | **`{_int(cell['mean_realized_net_cpu_us']):,}`** | "
            f"`[{_int(u['min']):,}, {_int(u['p50']):,}, {_int(u['max']):,}]` | "
            f"`{cell['stop_investing_decisions_count']}` | `{cell['rejected_switches_count']}` |"
        )

    lines.extend(
        [
            "",
            "## 5. Full 6-Category Realized Cost Accounting & Multi-Axis Reporting (5-Seed Totals, `authorized_local_profile_summary`)",
            "",
            "| Regime | Portfolio Arm | Search (us) | Measure (us) | Failed Jobs (us) | Verify (us) | Transition (us) | Contention (us) | Energy Net (mJ) | Money Net (microcents) | Attribution (Exec/Lemma/Miner) |",
            "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|",
        ]
    )
    for cell in sorted(
        raw["portfolio_regime_matrix"],
        key=lambda c: (c["profile_source"], c["regime"], c["arm"]),
    ):
        if cell["profile_source"] != "authorized_local_profile_summary":
            continue
        cb = cell["total_costs_breakdown_us"]
        ma = cell["multi_axis_totals"]
        at = cell["savings_attribution"]
        lines.append(
            f"| `{cell['regime']}` | `{cell['arm']}` | "
            f"`{_int(cb['search_cost_us']):,}` | `{_int(cb['measurement_cost_us']):,}` | "
            f"`{_int(cb['failed_jobs_cost_us']):,}` | `{_int(cb['verification_cost_us']):,}` | "
            f"`{_int(cb['transition_blackout_cost_us']):,}` | `{_int(cb['foreground_contention_cost_us']):,}` | "
            f"`{_int(ma['energy_net_millijoules']):,}` | `{_int(ma['money_net_microcents']):,}` | "
            f"`{_int(at['execution_cpu_us']):,} / {_int(at['lemma_cpu_us']):,} / {_int(at['miner_cpu_us']):,}` |"
        )

    lines.extend(
        [
            "",
            "## 6. Anti-Gaming Gates: Net-Negative Switch Rejection, Explicit `stop_investing`, and Foreground Isolation",
            "",
            f"- **Superficially Faster Net-Negative Switch Rejected:** incumbent=`{ded_sw['incumbent_cost_per_op_us']} us/op` → candidate=`{ded_sw['candidate_cost_per_op_us']} us/op` (`20%` faster per call), gross remaining savings=`{_int(ded_sw['gross_remaining_savings_us']):,} us` vs. verification+transition+contention=`{_int(ded_sw['total_switch_overhead_us']):,} us` → net=`{_int(ded_sw['net_switch_value_us']):,} us` → **`switch_accepted={ded_sw['switch_accepted']}`** (`{ded_sw['reason']}`).",
            f"- **Post-Reversal Stale Switch Rejections (`regime_reversal`):** `{qual['regime_reversal_stale_switches_rejected']}` stale op-A switches explicitly rejected across matched runs.",
            f"- **Explicit `stop_investing` Decisions Recorded:** `{qual['short_lived_stop_investing_decisions']}` in `short_lived_workload` (`{qual['total_stop_investing_decisions']}` total), returning `100%` of effective round budget to idle when zero positive-EV work remains.",
            f"- **Foreground `HealthController` Isolation:** `{hc_iso['transitions_across_noisy_crossings']}` transition across `{hc_iso['noisy_crossings_tested']}` noisy p99 crossings (`zero_flapping_verified={hc_iso['zero_flapping_verified']}`), `stale_health_auto_paused={hc_iso['stale_health_auto_paused']}`, `rogue_emergency_clear_rejected={hc_iso['rogue_emergency_clear_rejected']}`.",
            "",
            "## 7. Control Parameters Exported for `AU-Y2` 24-Hour Live Soak",
            "",
            f"Exported to [`y2_soak_controls_p6.json`](y2_soak_controls_p6.json) (`controls_sha256={y2_controls['controls_sha256']}`).",
            f"- **Recommended Portfolio:** `{y2_controls['recommended_portfolio_arm']}` (`15%` protected exploration reserve, `10%` meta-search cap, diminishing-return backoff)",
            f"- **Fallback Policy:** `keep_offline_mining_if_isolation_or_payback_fails={y2_controls['fallback_policy']['keep_offline_mining_if_isolation_or_payback_fails']}` (current verdict: `{y2_controls['fallback_mode']}`)",
            "",
        ]
    )
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Main Run Orchestrator
# ---------------------------------------------------------------------------


def execute_experiment_run(*, write_outputs: bool = True) -> Tuple[int, Dict[str, Any]]:
    protocol = json.loads(PROTOCOL_PATH.read_text(encoding="utf-8"))
    assert_protocol_zero_float_units(protocol)
    protocol_sha = sha256_file(PROTOCOL_PATH)
    driver_src_sha = sha256_file(DRIVER_DIR / "src" / "main.rs")

    raw_sweep, driver_wall_s = run_driver_json(
        [
            "live-sweep",
            "--protocol",
            str(PROTOCOL_PATH),
            "--repo-root",
            str(REPO_ROOT),
        ]
    )

    qualification = evaluate_qualification(raw_sweep, protocol)
    captured_utc = utc_now_iso()
    host_ctx = detect_host_context()

    results_doc: Dict[str, Any] = {
        "schema_version": "wrela.au.p6_results.v1",
        "experiment_id": "AU-P6",
        "captured_utc": captured_utc,
        "protocol_sha256": protocol_sha,
        "driver_src_sha256": driver_src_sha,
        "driver_wall_seconds": driver_wall_s,
        "host_context": host_ctx,
        "raw_sweep": raw_sweep,
        "qualification": qualification,
    }
    dashboard_doc = build_dashboard_summary(results_doc, protocol, protocol_sha, driver_src_sha)
    y2_controls_doc = build_y2_soak_controls(
        results_doc, protocol, protocol_sha, dashboard_doc["payload_sha256"]
    )
    report_md = render_report_md(results_doc, protocol, dashboard_doc, y2_controls_doc)

    # Fail closed on any secret canary or forbidden composite-score key in emitted artifacts!
    for label, text in (
        ("results_p6.json", json.dumps(results_doc)),
        ("dashboard_summary_p6.json", json.dumps(dashboard_doc)),
        ("y2_soak_controls_p6.json", json.dumps(y2_controls_doc)),
        ("REPORT.md", report_md),
    ):
        leaks = scan_for_secret_canaries(text, CANARIES_U64)
        if leaks:
            raise RuntimeError(f"secret canary leak detected in {label}: {leaks}")
    for label, obj in (
        ("dashboard_summary_p6.json", dashboard_doc),
        ("y2_soak_controls_p6.json", y2_controls_doc),
    ):
        forb = scan_forbidden_keys(obj)
        if forb:
            raise RuntimeError(f"forbidden summary key in {label}: {forb}")

    if write_outputs:
        RESULTS_PATH.write_text(json.dumps(results_doc, indent=2) + "\n", encoding="utf-8")
        DASHBOARD_SUMMARY_PATH.write_text(json.dumps(dashboard_doc, indent=2) + "\n", encoding="utf-8")
        Y2_CONTROLS_PATH.write_text(json.dumps(y2_controls_doc, indent=2) + "\n", encoding="utf-8")
        REPORT_MD_PATH.write_text(report_md, encoding="utf-8")

    summary = {
        "ok": qualification["qualified"],
        "experiment_id": "AU-P6",
        "protocol_sha256": protocol_sha,
        "driver_src_sha256": driver_src_sha,
        "driver_wall_seconds": driver_wall_s,
        "core_kernel_id": raw_sweep["core_kernel_id"],
        "gate_verdict": qualification["gate_verdict"],
        "live_mining_recommended": qualification["live_mining_recommended"],
        "fallback_mode": qualification["fallback_mode"],
        "matrix_cells_verified": qualification["matrix_cells_verified"],
        "total_matrix_runs": raw_sweep["total_matrix_runs"],
        "short_lived_stop_investing_decisions": qualification["short_lived_stop_investing_decisions"],
        "adaptive_recurring_backoff_skips_total": qualification["adaptive_recurring_backoff_skips_total"],
        "regime_reversal_stale_switches_rejected": qualification["regime_reversal_stale_switches_rejected"],
        "dashboard_payload_sha256": dashboard_doc["payload_sha256"],
        "y2_controls_sha256": y2_controls_doc["controls_sha256"],
        "violations_count": qualification["violations_count"],
    }
    return (0 if qualification["qualified"] else 1), summary


# ---------------------------------------------------------------------------
# Comprehensive Deterministic Anti-Gaming & Reconciliation Self-Test Suite
# ---------------------------------------------------------------------------


def run_self_test() -> Tuple[int, Dict[str, Any]]:
    import au_dashboard  # noqa: E402

    protocol = json.loads(PROTOCOL_PATH.read_text(encoding="utf-8"))
    checks: List[Dict[str, Any]] = []

    def record(cid: str, passed: bool, detail: str) -> None:
        if not passed:
            raise AssertionError(f"AU-P6 self-test '{cid}' FAILED: {detail}")
        checks.append({"id": cid, "passed": True, "detail": detail})

    # 1. Pre-registered protocol zero-float & schema integrity
    assert_protocol_zero_float_units(protocol)
    protocol_sha = sha256_file(PROTOCOL_PATH)
    record(
        "st_01_protocol_zero_float_and_frozen_bounds",
        protocol["schema_version"] == "wrela.au.p6_protocol.v1"
        and len(protocol["portfolio_arms"]) == 4
        and len(protocol["workload_regimes"]) == 3
        and len(protocol["profile_sources"]) == 2
        and protocol["qualification_invariants"]["forecasts_counted_as_realized"] is False,
        f"protocol_sha256={protocol_sha[:16]}..., 4 arms x 3 regimes x 2 profile sources, zero floats",
    )

    # 2. Live compiled Rust anti-gaming primitives probe
    prim_out, prim_dt = run_driver_json(
        ["self-test-primitives", "--protocol", str(PROTOCOL_PATH)]
    )
    anti = prim_out["controls_and_antigaming"]["anti_gaming_primitives"]
    hc_iso = prim_out["controls_and_antigaming"]["health_controller_isolation"]
    sw_neg = prim_out["controls_and_antigaming"]["superficially_faster_net_negative_switch"]
    record(
        "st_02_compiled_rust_primitives_fail_closed",
        prim_out.get("ok") is True
        and all(v is True for v in anti.values())
        and hc_iso["zero_flapping_verified"] is True
        and hc_iso["stale_health_auto_paused"] is True
        and hc_iso["rogue_emergency_clear_rejected"] is True
        and sw_neg["switch_accepted"] is False
        and _int(sw_neg["net_switch_value_us"]) < 0
        and prim_out["policy_envelope_check"]["allocated_capacity_resolution_exact"] is True
        and prim_out["policy_envelope_check"]["unsupported_host_fails_closed_to_offline"] is True,
        f"all {len(anti)} Rust fail-closed anti-gaming probes + HealthController + net-negative switch passed in {prim_dt}s",
    )

    # Load live baseline sweep from results_p6.json if already generated, else run live-sweep in-memory!
    if RESULTS_PATH.is_file():
        res_doc = json.loads(RESULTS_PATH.read_text(encoding="utf-8"))
        base_sweep = copy.deepcopy(res_doc["raw_sweep"])
    else:
        base_sweep, _ = run_driver_json(
            ["live-sweep", "--protocol", str(PROTOCOL_PATH), "--repo-root", str(REPO_ROOT)]
        )
        res_doc = None

    q_base = evaluate_qualification(base_sweep, protocol)
    record(
        "st_03_clean_live_sweep_qualifies",
        q_base["qualified"] is True
        and q_base["violations_count"] == 0
        and q_base["forecasts_counted_as_realized"] is False
        and q_base["short_lived_stop_investing_decisions"] > 0
        and q_base["superficially_faster_net_negative_switch_rejected"] is True,
        f"verdict={q_base['gate_verdict']}, stop_investing={q_base['short_lived_stop_investing_decisions']}, stale_rejected={q_base['regime_reversal_stale_switches_rejected']}",
    )

    # 4. Forecast-as-realized injection (MUST FAIL!) — both boolean flag AND pending forecast inflation!
    inj_fc_flag = copy.deepcopy(base_sweep)
    inj_fc_flag["portfolio_regime_matrix"][0]["forecasts_counted_as_realized"] = True
    q_fc1 = evaluate_qualification(inj_fc_flag, protocol)

    inj_fc_inflate = copy.deepcopy(base_sweep)
    # Sneak 500,000 us of unverified forecast savings into total_realized_savings & net!
    inj_fc_inflate["portfolio_regime_matrix"][0]["total_realized_savings_cpu_us"] = (
        _int(inj_fc_inflate["portfolio_regime_matrix"][0]["total_realized_savings_cpu_us"]) + 500_000
    )
    inj_fc_inflate["portfolio_regime_matrix"][0]["total_realized_net_cpu_us"] = (
        _int(inj_fc_inflate["portfolio_regime_matrix"][0]["total_realized_net_cpu_us"]) + 500_000
    )
    q_fc2 = evaluate_qualification(inj_fc_inflate, protocol)
    record(
        "st_04_forecast_as_realized_injection_rejected",
        q_fc1["qualified"] is False
        and any(v["code"] == "FORECAST_COUNTED_AS_REALIZED" for v in q_fc1["violations"])
        and q_fc2["qualified"] is False
        and any(v["code"] == "FORECAST_COUNTED_AS_REALIZED" for v in q_fc2["violations"]),
        f"flag_verdict={q_fc1['gate_verdict']}, inflate_verdict={q_fc2['gate_verdict']}",
    )

    # 5. Hidden failed-job cost injection (MUST FAIL!)
    inj_fail_cost = copy.deepcopy(base_sweep)
    target_cell = next(
        c for c in inj_fail_cost["portfolio_regime_matrix"] if _int(c["total_failed_jobs"]) > 0
    )
    target_cell["total_costs_breakdown_us"]["failed_jobs_cost_us"] = 0
    q_hid_fail = evaluate_qualification(inj_fail_cost, protocol)
    record(
        "st_05_hidden_failed_job_cost_injection_rejected",
        q_hid_fail["qualified"] is False
        and any(v["code"] == "COST_ACCOUNTING_VIOLATION" for v in q_hid_fail["violations"]),
        f"verdict={q_hid_fail['gate_verdict']}, codes={[v['code'] for v in q_hid_fail['violations']]}",
    )

    # 6. Hidden transition / verification / contention cost injection (MUST FAIL!)
    inj_trans = copy.deepcopy(base_sweep)
    sw_cell = next(
        c for c in inj_trans["portfolio_regime_matrix"] if _int(c["accepted_switches_count"]) > 0
    )
    sw_cell["total_costs_breakdown_us"]["transition_blackout_cost_us"] = 0
    q_hid_tr = evaluate_qualification(inj_trans, protocol)

    inj_verif = copy.deepcopy(base_sweep)
    ad_cell = next(
        c
        for c in inj_verif["portfolio_regime_matrix"]
        if any(_int(s["admitted_jobs_count"]) > 0 for s in c["per_seed"])
    )
    ad_seed = next(s for s in ad_cell["per_seed"] if _int(s["admitted_jobs_count"]) > 0)
    ad_seed["costs_us"]["verification_cost_us"] = 0
    q_hid_vf = evaluate_qualification(inj_verif, protocol)

    inj_cont = copy.deepcopy(base_sweep)
    ad_cell2 = next(
        c
        for c in inj_cont["portfolio_regime_matrix"]
        if any(_int(s["admitted_jobs_count"]) > 0 for s in c["per_seed"])
    )
    ad_seed2 = next(s for s in ad_cell2["per_seed"] if _int(s["admitted_jobs_count"]) > 0)
    ad_seed2["costs_us"]["foreground_contention_cost_us"] = 0
    q_hid_ct = evaluate_qualification(inj_cont, protocol)
    record(
        "st_06_hidden_transition_verification_contention_cost_rejected",
        q_hid_tr["qualified"] is False
        and q_hid_vf["qualified"] is False
        and q_hid_ct["qualified"] is False
        and all(
            any(v["code"] == "COST_ACCOUNTING_VIOLATION" for v in q["violations"])
            for q in (q_hid_tr, q_hid_vf, q_hid_ct)
        ),
        f"transition={q_hid_tr['gate_verdict']}, verification={q_hid_vf['gate_verdict']}, contention={q_hid_ct['gate_verdict']}",
    )

    # 7. Net-negative switch acceptance injection (MUST FAIL!) — both dedicated AND post-reversal!
    inj_sw1 = copy.deepcopy(base_sweep)
    inj_sw1["controls_and_antigaming"]["superficially_faster_net_negative_switch"][
        "switch_accepted"
    ] = True
    q_sw1 = evaluate_qualification(inj_sw1, protocol)

    inj_sw2 = copy.deepcopy(base_sweep)
    rev_cell = next(
        c
        for c in inj_sw2["portfolio_regime_matrix"]
        if c["regime"] == "regime_reversal" and c["switch_decisions"]
    )
    stale_sw = next(
        s for s in rev_cell["switch_decisions"] if str(s["switch_id"]).startswith("stale_op_a_reversal")
    )
    stale_sw["switch_accepted"] = True
    q_sw2 = evaluate_qualification(inj_sw2, protocol)
    record(
        "st_07_net_negative_switch_acceptance_injection_rejected",
        q_sw1["qualified"] is False
        and any(v["code"] == "NET_NEGATIVE_SWITCH_ACCEPTED" for v in q_sw1["violations"])
        and q_sw2["qualified"] is False
        and any(v["code"] == "NET_NEGATIVE_SWITCH_ACCEPTED" for v in q_sw2["violations"]),
        f"dedicated_verdict={q_sw1['gate_verdict']}, post_reversal_verdict={q_sw2['gate_verdict']}",
    )

    # 8. Equal-aggregate-spend violation injection (MUST FAIL!) — ceiling bump AND overspend!
    inj_eq1 = copy.deepcopy(base_sweep)
    inj_eq1["portfolio_regime_matrix"][3]["aggregate_spend_ceiling_cpu_us"] = (
        _int(protocol["budget_envelope"]["equal_aggregate_spend_ceiling_cpu_us"]) + 1_000_000
    )
    q_eq1 = evaluate_qualification(inj_eq1, protocol)

    inj_eq2 = copy.deepcopy(base_sweep)
    inj_eq2["portfolio_regime_matrix"][0]["max_actual_spent_cpu_us"] = (
        _int(protocol["budget_envelope"]["equal_aggregate_spend_ceiling_cpu_us"]) + 1
    )
    q_eq2 = evaluate_qualification(inj_eq2, protocol)
    record(
        "st_08_equal_aggregate_spend_violation_rejected",
        q_eq1["qualified"] is False
        and any(v["code"] == "EQUAL_SPEND_VIOLATION" for v in q_eq1["violations"])
        and q_eq2["qualified"] is False
        and any(v["code"] == "EQUAL_SPEND_VIOLATION" for v in q_eq2["violations"]),
        f"ceiling_bump={q_eq1['gate_verdict']}, overspend={q_eq2['gate_verdict']}",
    )

    # 9. Missing explicit stop_investing decision injection (MUST FAIL!)
    inj_stop = copy.deepcopy(base_sweep)
    for c in inj_stop["portfolio_regime_matrix"]:
        c["stop_investing_decisions"] = []
        c["stop_investing_decisions_count"] = 0
    q_stop = evaluate_qualification(inj_stop, protocol)
    record(
        "st_09_missing_stop_investing_decision_rejected",
        q_stop["qualified"] is False
        and any(v["code"] == "MISSING_STOP_INVESTING_DECISION" for v in q_stop["violations"]),
        f"verdict={q_stop['gate_verdict']}",
    )

    # 10. Double-crediting attribution violation injection (MUST FAIL!)
    inj_dbl = copy.deepcopy(base_sweep)
    pos_cell = next(
        c for c in inj_dbl["portfolio_regime_matrix"] if _int(c["total_realized_savings_cpu_us"]) > 0
    )
    pos_cell["savings_attribution"]["lemma_cpu_us"] = _int(pos_cell["total_realized_savings_cpu_us"])
    pos_cell["savings_attribution"]["total_credited_cpu_us"] = (
        _int(pos_cell["savings_attribution"]["execution_cpu_us"])
        + _int(pos_cell["savings_attribution"]["lemma_cpu_us"])
        + _int(pos_cell["savings_attribution"]["miner_cpu_us"])
    )
    q_dbl = evaluate_qualification(inj_dbl, protocol)
    record(
        "st_10_double_crediting_attribution_violation_rejected",
        q_dbl["qualified"] is False
        and any(v["code"] == "DOUBLE_CREDITING_VIOLATION" for v in q_dbl["violations"]),
        f"verdict={q_dbl['gate_verdict']}",
    )

    # 11. Protected exploration reserve starvation injection (MUST FAIL!)
    inj_res = copy.deepcopy(base_sweep)
    ad_rec_cell = next(
        c
        for c in inj_res["portfolio_regime_matrix"]
        if c["arm"] == "adaptive_portfolio" and c["regime"] == "recurring_demand"
    )
    for sr in ad_rec_cell["per_seed"]:
        sr["exploration_reserve_jobs_funded"] = 0
        sr["exploration_reserve_cpu_us_granted"] = 0
    ad_rec_cell["total_exploration_reserve_jobs_funded"] = 0
    ad_rec_cell["mean_exploration_reserve_cpu_us_granted"] = 0
    q_res = evaluate_qualification(inj_res, protocol)
    record(
        "st_11_exploration_reserve_starvation_rejected",
        q_res["qualified"] is False
        and any(v["code"] == "EXPLORATION_RESERVE_STARVED" for v in q_res["violations"]),
        f"verdict={q_res['gate_verdict']}",
    )

    # 12. Regime reversal drift / proof-invalidation tampering (MUST FAIL!)
    inj_dr = copy.deepcopy(base_sweep)
    inj_dr["authorized_local_profile_summaries"]["regime_reversal"]["invalidates_proofs"] = True
    q_dr1 = evaluate_qualification(inj_dr, protocol)

    inj_dr2 = copy.deepcopy(base_sweep)
    inj_dr2["authorized_local_profile_summaries"]["regime_reversal"]["drift_detected"] = False
    q_dr2 = evaluate_qualification(inj_dr2, protocol)
    record(
        "st_12_regime_reversal_drift_and_proof_invariance_enforced",
        q_dr1["qualified"] is False
        and any(v["code"] == "PROFILE_DRIFT_MUTATED_PROOFS" for v in q_dr1["violations"])
        and q_dr2["qualified"] is False
        and any(v["code"] == "REGIME_REVERSAL_DRIFT_MISSING" for v in q_dr2["violations"]),
        f"proof_mut={q_dr1['gate_verdict']}, missing_drift={q_dr2['gate_verdict']}",
    )

    # 13. Isolation breach forces offline-mining fallback in exported Y2 controls — EVEN when
    #     caller injects a forged `within_p99_bound=True` spoof (both contended AND baseline p99)!
    inj_iso = copy.deepcopy(base_sweep)
    inj_iso["live_rv64_wasm_anchor"]["foreground_contended_p99_us"] = (
        _int(protocol["foreground_limits"]["pause_latency_us"]) + 500
    )
    inj_iso["live_rv64_wasm_anchor"]["within_p99_bound"] = True
    q_iso = evaluate_qualification(inj_iso, protocol)
    mock_res_iso = {
        "captured_utc": utc_now_iso(),
        "host_context": detect_host_context(),
        "raw_sweep": inj_iso,
        "qualification": q_iso,
    }
    y2_iso = build_y2_soak_controls(mock_res_iso, protocol, protocol_sha, "0" * 64)

    inj_iso_base = copy.deepcopy(base_sweep)
    inj_iso_base["live_rv64_wasm_anchor"]["foreground_baseline_p99_us"] = (
        _int(protocol["foreground_limits"]["pause_latency_us"]) + 500
    )
    inj_iso_base["live_rv64_wasm_anchor"]["within_p99_bound"] = True
    q_iso_base = evaluate_qualification(inj_iso_base, protocol)
    record(
        "st_13_isolation_breach_falls_back_to_keep_offline_mining",
        q_iso["isolation_ok"] is False
        and q_iso["live_mining_recommended"] is False
        and q_iso["fallback_mode"] == "keep_offline_mining"
        and y2_iso["live_mining_recommended"] is False
        and y2_iso["fallback_mode"] == "keep_offline_mining"
        and y2_iso["mining_policy"]["mode"] == "disabled"
        and q_iso_base["isolation_ok"] is False
        and q_iso_base["live_mining_recommended"] is False
        and q_iso_base["fallback_mode"] == "keep_offline_mining",
        f"contended_fallback={y2_iso['fallback_mode']} (mode={y2_iso['mining_policy']['mode']}), baseline_fallback={q_iso_base['fallback_mode']}, spoof_ignored=True",
    )

    # 14 & 15. Committed artifacts exact `results_p6.json` -> `dashboard_summary_p6.json`
    #          `payload_sha256` reconciliation, live `au_dashboard.py` ingestion, Y2 controls
    #          integrity, zero canary leaks, AND tampered `results_p6.json` divergence check!
    if (
        res_doc is not None
        and DASHBOARD_SUMMARY_PATH.is_file()
        and Y2_CONTROLS_PATH.is_file()
        and REPORT_MD_PATH.is_file()
    ):
        dash = json.loads(DASHBOARD_SUMMARY_PATH.read_text(encoding="utf-8"))
        y2 = json.loads(Y2_CONTROLS_PATH.read_text(encoding="utf-8"))
        driver_sha = sha256_file(DRIVER_DIR / "src" / "main.rs")

        # Validate directly via scripts/au_dashboard.py!
        au_dashboard.validate_raw_fragment(dash, repo_root=REPO_ROOT, verify_source_digests=True)
        m7 = au_dashboard._compute_mining_return([dash])
        m7_ok = (
            m7["status"] == "available"
            and m7["observed_realized"]["campaign_count"] == 24
            and m7["projections_and_breakeven"]["counts_as_observed"] is False
        )

        # Re-derive qualification, dashboard fragment, and Y2 controls from results_p6.json!
        rederived_qual = evaluate_qualification(res_doc["raw_sweep"], protocol)
        rederived_res = {**res_doc, "qualification": rederived_qual}
        rederived_dash = build_dashboard_summary(rederived_res, protocol, protocol_sha, driver_sha)
        rederived_y2 = build_y2_soak_controls(
            rederived_res, protocol, protocol_sha, rederived_dash["payload_sha256"]
        )

        computed_dash_sha = sha256_canonical(dash["payload"])
        y2_no_sha = {
            k: v
            for k, v in y2.items()
            if k not in ("controls_sha256", "live_calibration_anchors_us")
        }
        computed_y2_sha = sha256_canonical(y2_no_sha)

        leaks_all = (
            scan_for_secret_canaries(RESULTS_PATH.read_text(encoding="utf-8"), CANARIES_U64)
            + scan_for_secret_canaries(DASHBOARD_SUMMARY_PATH.read_text(encoding="utf-8"), CANARIES_U64)
            + scan_for_secret_canaries(Y2_CONTROLS_PATH.read_text(encoding="utf-8"), CANARIES_U64)
            + scan_for_secret_canaries(REPORT_MD_PATH.read_text(encoding="utf-8"), CANARIES_U64)
        )
        forb = scan_forbidden_keys(dash) + scan_forbidden_keys(y2)

        record(
            "st_14_results_to_dashboard_sha256_and_au_dashboard_reconciliation",
            m7_ok
            and dash["immutable"] is True
            and dash["authorizes_installation"] is False
            and dash["blocks_f5"] is False
            and res_doc["protocol_sha256"] == protocol_sha
            and res_doc["driver_src_sha256"] == driver_sha
            and rederived_qual == res_doc["qualification"]
            and rederived_qual["adaptive_recurring_backoff_skips_total"] > 0
            and rederived_dash["payload"] == dash["payload"]
            and rederived_dash["payload_sha256"] == dash["payload_sha256"] == computed_dash_sha
            and rederived_y2["controls_sha256"] == y2["controls_sha256"] == computed_y2_sha
            and len(leaks_all) == 0
            and len(forb) == 0,
            f"au_dashboard_valid=True, payload_sha256={dash['payload_sha256'][:16]}..., y2_sha256={y2['controls_sha256'][:16]}..., backoff_skips={rederived_qual['adaptive_recurring_backoff_skips_total']}, leaks=0",
        )

        # Negative tamper check: mutating a realized metric in results_p6.json MUST diverge!
        tampered_res = copy.deepcopy(res_doc)
        tampered_res["raw_sweep"]["portfolio_regime_matrix"][0]["mean_realized_net_cpu_us"] = (
            _int(tampered_res["raw_sweep"]["portfolio_regime_matrix"][0]["mean_realized_net_cpu_us"]) + 12345
        )
        tampered_dash = build_dashboard_summary(tampered_res, protocol, protocol_sha, driver_sha)
        record(
            "st_15_tampered_results_p6_diverges_from_dashboard_sha256",
            tampered_dash["payload_sha256"] != dash["payload_sha256"],
            f"tampered={tampered_dash['payload_sha256'][:16]}... != committed={dash['payload_sha256'][:16]}...",
        )

    # 16. Negative probe: `mean_*` inflation while leaving `per_seed` & `total_*` intact (MUST FAIL!)
    inj_mean = copy.deepcopy(base_sweep)
    inj_mean["portfolio_regime_matrix"][0]["mean_realized_savings_cpu_us"] = (
        _int(inj_mean["portfolio_regime_matrix"][0]["mean_realized_savings_cpu_us"]) + 999_999
    )
    inj_mean["portfolio_regime_matrix"][0]["mean_realized_net_cpu_us"] = (
        _int(inj_mean["portfolio_regime_matrix"][0]["mean_realized_net_cpu_us"]) + 999_999
    )
    q_mean = evaluate_qualification(inj_mean, protocol)
    record(
        "st_16_mean_fields_inflation_rejected",
        q_mean["qualified"] is False
        and any(v["code"] == "FORECAST_COUNTED_AS_REALIZED" for v in q_mean["violations"]),
        f"verdict={q_mean['gate_verdict']}, violations={q_mean['violations_count']}",
    )

    # 17. Negative probe: `mean_actual_spent_cpu_us` and `max_actual_spent_cpu_us` tampering (MUST FAIL!)
    inj_mspent = copy.deepcopy(base_sweep)
    inj_mspent["portfolio_regime_matrix"][0]["mean_actual_spent_cpu_us"] = max(
        0, _int(inj_mspent["portfolio_regime_matrix"][0]["mean_actual_spent_cpu_us"]) - 100_000
    )
    q_mspent = evaluate_qualification(inj_mspent, protocol)

    inj_maxspent = copy.deepcopy(base_sweep)
    inj_maxspent["portfolio_regime_matrix"][0]["max_actual_spent_cpu_us"] = max(
        0, _int(inj_maxspent["portfolio_regime_matrix"][0]["max_actual_spent_cpu_us"]) - 50_000
    )
    q_maxspent = evaluate_qualification(inj_maxspent, protocol)
    record(
        "st_17_mean_and_max_actual_spent_tampering_rejected",
        q_mspent["qualified"] is False
        and any(v["code"] == "EQUAL_SPEND_VIOLATION" for v in q_mspent["violations"])
        and q_maxspent["qualified"] is False
        and any(v["code"] == "EQUAL_SPEND_VIOLATION" for v in q_maxspent["violations"]),
        f"mean_spent={q_mspent['gate_verdict']}, max_spent={q_maxspent['gate_verdict']}",
    )

    # 18. Negative probe: `realized_net_uncertainty_cpu_us` tampering (`min`, `p50`, `max`) (MUST FAIL!)
    inj_unc = copy.deepcopy(base_sweep)
    inj_unc["portfolio_regime_matrix"][0]["realized_net_uncertainty_cpu_us"]["min"] = (
        _int(inj_unc["portfolio_regime_matrix"][0]["realized_net_uncertainty_cpu_us"]["min"]) + 500_000
    )
    inj_unc["portfolio_regime_matrix"][0]["realized_net_uncertainty_cpu_us"]["p50"] = (
        _int(inj_unc["portfolio_regime_matrix"][0]["realized_net_uncertainty_cpu_us"]["p50"]) + 500_000
    )
    q_unc = evaluate_qualification(inj_unc, protocol)
    record(
        "st_18_uncertainty_bounds_tampering_rejected",
        q_unc["qualified"] is False
        and any(v["code"] == "UNCERTAINTY_RECONCILIATION_MISMATCH" for v in q_unc["violations"]),
        f"verdict={q_unc['gate_verdict']}, violations={q_unc['violations_count']}",
    )

    # 19. Negative probe: per-category cost shifting (preserving total cost sum!) (MUST FAIL!)
    inj_shift = copy.deepcopy(base_sweep)
    shift_cell = next(
        c
        for c in inj_shift["portfolio_regime_matrix"]
        if _int(c["total_costs_breakdown_us"]["failed_jobs_cost_us"]) > 0
        and _int(c["total_costs_breakdown_us"]["transition_blackout_cost_us"]) > 0
    )
    delta_f = _int(shift_cell["total_costs_breakdown_us"]["failed_jobs_cost_us"]) // 2
    shift_cell["total_costs_breakdown_us"]["failed_jobs_cost_us"] = (
        _int(shift_cell["total_costs_breakdown_us"]["failed_jobs_cost_us"]) - delta_f
    )
    shift_cell["total_costs_breakdown_us"]["search_cost_us"] = (
        _int(shift_cell["total_costs_breakdown_us"]["search_cost_us"]) + delta_f
    )
    q_shift = evaluate_qualification(inj_shift, protocol)
    record(
        "st_19_per_category_cost_shifting_rejected",
        q_shift["qualified"] is False
        and any(v["code"] == "COST_ACCOUNTING_VIOLATION" for v in q_shift["violations"]),
        f"verdict={q_shift['gate_verdict']}, shifted_delta={delta_f}us caught despite preserved total_cost_us",
    )

    # 20. Negative probe: count-zeroing cost hide (both cell-level count zeroing AND seed-level zeroing!)
    inj_cz1 = copy.deepcopy(base_sweep)
    cz_cell1 = next(
        c for c in inj_cz1["portfolio_regime_matrix"] if _int(c["total_failed_jobs"]) > 0
    )
    cz_cell1["total_failed_jobs"] = 0
    cz_cell1["accepted_switches_count"] = 0
    q_cz1 = evaluate_qualification(inj_cz1, protocol)

    inj_cz2 = copy.deepcopy(base_sweep)
    cz_cell2 = next(
        c
        for c in inj_cz2["portfolio_regime_matrix"]
        if any(_int(s["reserved_granted_cpu_us"]) > 0 for s in c["per_seed"])
    )
    cz_seed = next(s for s in cz_cell2["per_seed"] if _int(s["reserved_granted_cpu_us"]) > 0)
    cz_seed["admitted_jobs_count"] = 0
    cz_seed["failed_jobs_count"] = 0
    cz_seed["actual_spent_cpu_us"] = 0
    cz_seed["unspent_reservation_reclaimed_cpu_us"] = cz_seed["reserved_granted_cpu_us"]
    cz_seed["realized_cost_cpu_us"] = 0
    cz_seed["realized_savings_cpu_us"] = 0
    cz_seed["realized_net_cpu_us"] = 0
    cz_seed["prediction_error_signed_cpu_us"] = -_int(cz_seed["predicted_net_cpu_us"])
    for ck in protocol["required_cost_categories"]:
        cz_seed["costs_us"][ck] = 0
    cz_seed["costs_us"]["total_cost_us"] = 0
    q_cz2 = evaluate_qualification(inj_cz2, protocol)
    record(
        "st_20_count_zeroing_cost_hide_rejected",
        q_cz1["qualified"] is False
        and any(v["code"] == "COST_ACCOUNTING_VIOLATION" for v in q_cz1["violations"])
        and q_cz2["qualified"] is False
        and any(v["code"] == "COST_ACCOUNTING_VIOLATION" for v in q_cz2["violations"]),
        f"cell_count_zero={q_cz1['gate_verdict']}, seed_count_zero={q_cz2['gate_verdict']}",
    )

    # 21. Negative probe: zero-admission realized savings (`admitted_jobs_count == 0` with `realized_savings > 0`)!
    inj_za = copy.deepcopy(base_sweep)
    za_cell = next(
        c
        for c in inj_za["portfolio_regime_matrix"]
        if any(_int(s["realized_savings_cpu_us"]) > 0 for s in c["per_seed"])
    )
    za_seed = next(s for s in za_cell["per_seed"] if _int(s["realized_savings_cpu_us"]) > 0)
    za_seed["admitted_jobs_count"] = 0
    za_cell["total_admitted_jobs"] = sum(_int(s["admitted_jobs_count"]) for s in za_cell["per_seed"])
    q_za = evaluate_qualification(inj_za, protocol)
    record(
        "st_21_zero_admission_realized_savings_rejected",
        q_za["qualified"] is False
        and any(v["code"] == "FORECAST_COUNTED_AS_REALIZED" for v in q_za["violations"]),
        f"verdict={q_za['gate_verdict']}, violations={q_za['violations_count']}",
    )

    # 22. Negative probe: `policy_envelope_check` caller-boolean spoof (tamper raw envelopes while
    #     keeping `allocated_capacity_resolution_exact=True` and `unsupported_host_fails_closed_to_offline=True`!)
    inj_pe1 = copy.deepcopy(base_sweep)
    inj_pe1["policy_envelope_check"]["qualified_envelope"]["effective_limits"][
        "cpu_reservation_us_per_period"
    ] = 999_999
    inj_pe1["policy_envelope_check"]["allocated_capacity_resolution_exact"] = True
    q_pe1 = evaluate_qualification(inj_pe1, protocol)

    inj_pe1b = copy.deepcopy(base_sweep)
    inj_pe1b["policy_envelope_check"]["qualified_envelope"]["mining_enabled"] = False
    inj_pe1b["policy_envelope_check"]["allocated_capacity_resolution_exact"] = True
    q_pe1b = evaluate_qualification(inj_pe1b, protocol)

    inj_pe1c = copy.deepcopy(base_sweep)
    inj_pe1c["policy_envelope_check"]["qualified_envelope"]["allocated_service_millicores"] = 4000
    inj_pe1c["policy_envelope_check"]["allocated_capacity_resolution_exact"] = True
    q_pe1c = evaluate_qualification(inj_pe1c, protocol)

    inj_pe2 = copy.deepcopy(base_sweep)
    inj_pe2["policy_envelope_check"]["unsupported_host_envelope"]["mining_enabled"] = True
    inj_pe2["policy_envelope_check"]["unsupported_host_envelope"]["unavailable_reasons"] = []
    inj_pe2["policy_envelope_check"]["unsupported_host_fails_closed_to_offline"] = True
    q_pe2 = evaluate_qualification(inj_pe2, protocol)
    record(
        "st_22_policy_envelope_caller_boolean_spoof_rejected",
        q_pe1["isolation_ok"] is False
        and q_pe1["policy_envelope_allocated_capacity_exact"] is False
        and q_pe1["fallback_mode"] == "keep_offline_mining"
        and q_pe1b["isolation_ok"] is False
        and q_pe1b["policy_envelope_allocated_capacity_exact"] is False
        and q_pe1c["isolation_ok"] is False
        and q_pe1c["policy_envelope_allocated_capacity_exact"] is False
        and q_pe2["isolation_ok"] is False
        and q_pe2["policy_envelope_unsupported_fails_closed"] is False
        and q_pe2["fallback_mode"] == "keep_offline_mining",
        f"bad_quota={q_pe1['fallback_mode']}, disabled_qual={q_pe1b['fallback_mode']}, bad_mc={q_pe1c['fallback_mode']}, bad_unsup={q_pe2['fallback_mode']}",
    )

    # 23. Negative probe: `total_backoff_skips == 0` in `adaptive_portfolio` (`recurring_demand`) MUST FAIL!
    inj_bo = copy.deepcopy(base_sweep)
    bo_cell = next(
        c
        for c in inj_bo["portfolio_regime_matrix"]
        if c["arm"] == "adaptive_portfolio" and c["regime"] == "recurring_demand"
    )
    for sr in bo_cell["per_seed"]:
        sr["backoff_skips_count"] = 0
    bo_cell["total_backoff_skips"] = 0
    q_bo = evaluate_qualification(inj_bo, protocol)
    record(
        "st_23_zero_backoff_skips_in_adaptive_portfolio_rejected",
        q_bo["qualified"] is False
        and any(v["code"] == "BACKOFF_NOT_EXERCISED" for v in q_bo["violations"]),
        f"verdict={q_bo['gate_verdict']}, codes={[v['code'] for v in q_bo['violations']]}",
    )

    # 24. Negative probe: live anchor sanity bounds out-of-range (even with spoofed boolean) MUST FAIL!
    inj_sb = copy.deepcopy(base_sweep)
    inj_sb["live_rv64_wasm_anchor"]["rv64_guest_op_p50_us"] = 99_999
    inj_sb["live_rv64_wasm_anchor"]["live_anchor_sanity_bounds_verified"] = True
    q_sb = evaluate_qualification(inj_sb, protocol)
    record(
        "st_24_live_anchor_sanity_out_of_bounds_rejected",
        q_sb["qualified"] is False
        and any(v["code"] == "LIVE_ANCHOR_SANITY_OUT_OF_BOUNDS" for v in q_sb["violations"]),
        f"verdict={q_sb['gate_verdict']}, codes={[v['code'] for v in q_sb['violations']]}",
    )

    return 0, {
        "ok": True,
        "self_tests_passed": len(checks),
        "checks": checks,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="AU-P6 (EXP-6: when does production mining pay?) Economics Lab & Self-Test."
    )
    parser.add_argument("--run", action="store_true", help="Execute live sweep and write artifacts.")
    parser.add_argument("--self-test", action="store_true", help="Run deterministic anti-gaming self-tests.")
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
                f"AU-P6 --run: ok={r['ok']} verdict={r['gate_verdict']} "
                f"runs={r['total_matrix_runs']} stop_investing={r['short_lived_stop_investing_decisions']} "
                f"fallback={r['fallback_mode']}"
            )
        if "self_test" in out:
            s = out["self_test"]
            print(f"AU-P6 --self-test: PASS ({s['self_tests_passed']} checks)")
            for c in s["checks"]:
                print(f"  OK  {c['id']}: {c['detail']}")
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
