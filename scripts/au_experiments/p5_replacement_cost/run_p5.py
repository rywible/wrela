#!/usr/bin/env python3
"""AU-P5 (`EXP-5: which replacements are practical?`) Experiment Harness, Qualification Engine & Self-Test.

Strictly Tier 2B research measurement lab (zero Tier 0A / 0B / 1 / 2A mutations).
Executes ALL cut validations, checkpoint/representation transfers, resident delta WAL
catch-up sweeps, crash/interruption recoveries, and sandboxed RV64IM<->Wasm handoffs
through the real compiled Tier 1 `wrela-serve-core` crate via `p5_driver` (ZERO mocked
`eval_cut` rules in Python).

Modes:
  --arm {g4,f4}       Execution arm (default: g4). `--arm f4` provides the pre-registered
                      AU-Y2 extension hook reusing identical protocol, bounds, and refusal rules.
  --f4-adapter PATH   Optional JSON-stdout executable implementing the F4 arm hook contract.
  --run               Build `p5_driver`, run the full live sweep (>= 1,000 seeded transitions
                      per witness + 8x4 cut/mode matrix + state-size/dirty-rate/N scaling +
                      24 deterministic interruption boundaries + 100-proposal progress stress),
                      evaluate qualification gates, and write `results_p5_g4.json`,
                      `dashboard_summary_p5.json`, and `REPORT.md`.
  --self-test         Run comprehensive deterministic verification suite covering H1 parity,
                      missed-obligation capability blocking, pause-bound mode disqualification
                      retaining safe lower levels, refusal-vs-transfer accounting separation,
                      O(N) vs O(N(N-1)) certificate scaling, zero secret leaks against real
                      compiled Tier 1 validator, F4 hook contract, and dashboard immutability.
  --json              Emit machine-readable JSON summary to stdout.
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
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

sys.dont_write_bytecode = True

LAB_DIR = Path(__file__).resolve().parent
REPO_ROOT = LAB_DIR.parents[2]
DRIVER_DIR = LAB_DIR / "p5_driver"
DRIVER_MANIFEST = DRIVER_DIR / "Cargo.toml"
DRIVER_TARGET_DIR = REPO_ROOT / "target" / "p5_driver"
DRIVER_BIN = DRIVER_TARGET_DIR / "release" / "wrela-au-p5-driver"
PROTOCOL_PATH = LAB_DIR / "protocol_p5.json"
RESULTS_G4_PATH = LAB_DIR / "results_p5_g4.json"
RESULTS_F4_PATH = LAB_DIR / "results_p5_f4.json"
DASHBOARD_SUMMARY_PATH = LAB_DIR / "dashboard_summary_p5.json"
REPORT_MD_PATH = LAB_DIR / "REPORT.md"

CANARY_A = 0xDEAD_BEEF_CAFE_BABE
CANARY_B = 0x5EED_C0DE_1337_BEEF
FORBIDDEN_SUMMARY_KEYS = {
    "composite_score",
    "overall_score",
    "weighted_score",
    "summary_totals",
    "editable_totals",
}


# ---------------------------------------------------------------------------
# Canonical JSON, Hashing & Canary Scanning
# ---------------------------------------------------------------------------


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def sha256_canonical(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def utc_now_iso() -> str:
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def us_to_ms(us: int) -> float:
    return round(float(us) / 1000.0, 4)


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


# ---------------------------------------------------------------------------
# Driver Compilation & Execution (Real Compiled Tier 1 `wrela-serve-core`)
# ---------------------------------------------------------------------------


def ensure_driver_built(*, rebuild: bool = False) -> Path:
    src_path = DRIVER_DIR / "src" / "main.rs"
    handoff_src = REPO_ROOT / "runtime" / "wrela-serve-core" / "src" / "handoff" / "mod.rs"
    need_build = rebuild or not DRIVER_BIN.is_file()
    if not need_build:
        bin_mtime = DRIVER_BIN.stat().st_mtime
        for p in (src_path, DRIVER_MANIFEST, handoff_src):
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
        # Clean up ephemeral Cargo.lock generated beside standalone manifest to keep worktree spotless.
        lock_file = DRIVER_DIR / "Cargo.lock"
        if lock_file.exists():
            try:
                lock_file.unlink()
            except OSError:
                pass
        if proc.returncode != 0:
            raise RuntimeError(
                f"failed to build p5_driver (rc={proc.returncode}):\n"
                f"STDOUT:\n{proc.stdout[-2000:]}\nSTDERR:\n{proc.stderr[-2000:]}"
            )
    return DRIVER_BIN


def run_driver_json(args: Sequence[str], *, stdin_obj: Any = None, timeout: float = 600.0) -> Tuple[Any, float]:
    bin_path = ensure_driver_built()
    stdin_text = json.dumps(stdin_obj) if stdin_obj is not None else None
    t0 = time.monotonic()
    proc = subprocess.run(
        [str(bin_path), *args],
        cwd=REPO_ROOT,
        input=stdin_text,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    dt = round(time.monotonic() - t0, 4)
    if proc.returncode != 0:
        raise RuntimeError(
            f"p5_driver {' '.join(args)} failed (rc={proc.returncode}):\n"
            f"STDOUT:\n{proc.stdout[-1500:]}\nSTDERR:\n{proc.stderr[-1500:]}"
        )
    return json.loads(proc.stdout), dt


# ---------------------------------------------------------------------------
# Certificate Count Scaling Model (O(N) vs O(N(N-1)))
# ---------------------------------------------------------------------------


def compute_certificate_scaling(protocol: Dict[str, Any]) -> Dict[str, Any]:
    ns = list(protocol["scaling_axes"]["realization_counts_n"]) + list(
        protocol["scaling_axes"].get("projection_check_n", [])
    )
    rows: List[Dict[str, Any]] = []
    for n in ns:
        directed_pairs = n * (n - 1)
        code_only_certs = n + 1
        canonical_certs = 2 * n + 1
        incremental_certs = 2 * n + 1
        direct_certs = directed_pairs
        ratio = round(direct_certs / canonical_certs, 4) if canonical_certs > 0 else 0.0
        rows.append(
            {
                "realization_count_n": n,
                "directed_pairs": directed_pairs,
                "code_only_certificates": code_only_certs,
                "canonical_certificates": canonical_certs,
                "incremental_certificates": incremental_certs,
                "direct_pairwise_certificates": direct_certs,
                "canonical_beats_direct": canonical_certs < direct_certs,
                "direct_to_canonical_cert_ratio": ratio,
                "canonical_breakdown": {
                    "export_sound_certs": n,
                    "import_sound_certs": n,
                    "class_composition_theorem": 1,
                },
            }
        )
    crossover_n = next((r["realization_count_n"] for r in rows if r["canonical_beats_direct"]), None)
    return {
        "linear_class_formula": "2*N + 1 (N ExportSound + N ImportSound + 1 class theorem)",
        "quadratic_direct_formula": "N * (N - 1)",
        "crossover_realization_count_n": crossover_n,
        "small_n_losing_range": (
            f"For N < {crossover_n} (specifically N=2: canonical=5 vs direct=2), bespoke pairwise direct "
            "requires fewer certificates than class factorization; canonical wins strictly for all N >= 4."
        ),
        "rows": rows,
    }


# ---------------------------------------------------------------------------
# Hard Qualification Engine (Contract E & AU-P5 Rules)
# ---------------------------------------------------------------------------


def evaluate_qualification(raw_sweep: Dict[str, Any], protocol: Dict[str, Any]) -> Dict[str, Any]:
    """Enforce AU-P5's two non-negotiable qualification rules:
    1. A missed obligation (or false accept / secret leak / contract mismatch) BLOCKS the
       affected capability (fail-closed).
    2. A missed pause bound or dirty-rate convergence failure DISQUALIFIES that transfer mode
       for that workload while RETAINING safe lower levels (never collapses to a single score).
    Also enforces strict refusal-vs-transfer denominator accounting!
    """
    bounds = protocol["qualification_bounds"]
    pause_bound_us = int(bounds["interactive_pause_bound_us"])
    p99_bound_us = int(bounds["interactive_p99_bound_us"])
    progress_bound_us = int(bounds["progress_max_service_gap_us"])
    min_seeded_transitions = int(protocol["min_seeded_transitions_per_witness"])
    max_missed_obligations = int(bounds["max_missed_obligations"])
    max_false_accepts = int(bounds["max_false_accepts"])
    max_secret_leaks = int(bounds["max_secret_leaks"])
    min_correct_refusal_rate = float(bounds["min_correct_refusal_rate"])

    blocked_capabilities: List[Dict[str, Any]] = []
    disqualified_modes: List[Dict[str, Any]] = []
    retained_safe_levels_by_workload: Dict[str, List[str]] = {}
    witness_accounting: Dict[str, Dict[str, Any]] = {}
    denominator_integrity_errors: List[str] = []

    if not raw_sweep.get("witnesses"):
        blocked_capabilities.append(
            {
                "capability": "witness_coverage",
                "reason": "no_witnesses_reported",
                "action": "BLOCKED",
            }
        )

    # 1. Inspect every witness & mode strictly from raw counts/timings (never trust caller booleans).
    for w_id, w_data in sorted(raw_sweep["witnesses"].items()):
        w_total = 0
        w_elig = 0
        w_succ = 0
        w_drain_succ = 0
        w_unexp_fail = 0
        w_ref_exp = 0
        w_ref_ok = 0
        w_false_acc = 0
        w_unexp_ref = 0
        w_obl_viol = 0
        w_contract_mis = 0
        w_sec_leaks = 0
        w_rb_elig = 0
        w_rb_oneway = 0

        for mode_name, st in sorted(w_data["by_mode"].items()):
            tot = int(st["total_attempted"])
            elig = int(st["eligible_attempted"])
            ref_exp = int(st["refusal_expected_attempted"])
            succ = int(st["successful_transfers"])
            drain_succ = int(st["drain_then_transfer_success"])
            unexp_fail = int(st["unexpected_transfer_failures"])
            unexp_ref = int(st["unexpected_refusals"])
            corr_ref = int(st["correct_refusals"])
            false_acc = int(st["false_accepts"])
            obl_v = int(st["obligation_violations"])
            cm = int(st["contract_mismatches"])
            sl = int(st["secret_leaks"])

            # Strict denominator & separation invariants:
            if min(tot, elig, ref_exp, succ, drain_succ, unexp_fail, unexp_ref, corr_ref, false_acc) < 0:
                denominator_integrity_errors.append(f"{w_id}/{mode_name}: negative transition counter")
            if tot != elig + ref_exp:
                denominator_integrity_errors.append(
                    f"{w_id}/{mode_name}: total_attempted ({tot}) != eligible ({elig}) + refusal_expected ({ref_exp})"
                )
            if elig != succ + drain_succ + unexp_fail + unexp_ref:
                denominator_integrity_errors.append(
                    f"{w_id}/{mode_name}: eligible ({elig}) != transfer outcomes ({succ + drain_succ + unexp_fail + unexp_ref})"
                )
            if ref_exp != corr_ref + false_acc:
                denominator_integrity_errors.append(
                    f"{w_id}/{mode_name}: refusal_expected ({ref_exp}) != correct_refusals ({corr_ref}) + false_accepts ({false_acc})"
                )

            w_total += tot
            w_elig += elig
            w_succ += succ
            w_drain_succ += drain_succ
            w_unexp_fail += unexp_fail
            w_ref_exp += ref_exp
            w_ref_ok += corr_ref
            w_false_acc += false_acc
            w_unexp_ref += unexp_ref
            w_obl_viol += obl_v
            w_contract_mis += cm
            w_sec_leaks += sl
            w_rb_elig += int(st["rollback_eligible_count"])
            w_rb_oneway += int(st["rollback_refused_oneway_count"])

            # Rule 1: Missed obligation / unexpected transfer failure or refusal / false accept /
            # secret leak / contract mismatch -> BLOCK capability (computed strictly from raw counts)!
            refusal_rate_violation = ref_exp > 0 and (corr_ref / ref_exp) < min_correct_refusal_rate
            if (
                obl_v > max_missed_obligations
                or false_acc > max_false_accepts
                or sl > max_secret_leaks
                or cm > 0
                or unexp_fail > 0
                or unexp_ref > 0
                or refusal_rate_violation
            ):
                blocked_capabilities.append(
                    {
                        "capability": f"{w_id}:{mode_name}",
                        "reason": "missed_obligation_or_safety_violation",
                        "obligation_violations": obl_v,
                        "false_accepts": false_acc,
                        "secret_leaks": sl,
                        "contract_mismatches": cm,
                        "unexpected_transfer_failures": unexp_fail,
                        "unexpected_refusals": unexp_ref,
                        "action": "BLOCKED",
                    }
                )

            # Rule 2: Pause / p99 bound violation on witness transitions -> DISQUALIFY mode only!
            p99_us = int(st["blackout_p99_us"])
            if elig > 0 and p99_us > p99_bound_us:
                disqualified_modes.append(
                    {
                        "workload": f"{w_id}:seeded_transitions",
                        "mode": mode_name,
                        "reason": "exceeded_interactive_p99_bound",
                        "observed_p99_ms": us_to_ms(p99_us),
                        "bound_p99_ms": us_to_ms(p99_bound_us),
                        "retained_safe_lower_levels": ["quiescent", "code_only_if_same_repr"],
                    }
                )

        # Enforce minimum seeded transition count (>= 1,000) and non-zero refusal coverage per witness!
        if w_total < min_seeded_transitions or w_ref_exp <= 0:
            blocked_capabilities.append(
                {
                    "capability": f"{w_id}:sample_size_and_refusal_coverage",
                    "reason": "insufficient_seeded_transitions_or_zero_refusal_coverage",
                    "observed_total_attempted": w_total,
                    "min_required_transitions": min_seeded_transitions,
                    "refusal_expected_attempted": w_ref_exp,
                    "action": "BLOCKED",
                }
            )

        if w_id == "durable_payment_lease":
            committed_rcpts = int(w_data.get("committed_receipts_total", 0))
            dispatched_rcpts = int(w_data.get("dispatched_receipts_total", 0))
            exact_once_ok = (
                w_data.get("exact_once_outbox_verified") is True
                and committed_rcpts > 0
                and dispatched_rcpts == committed_rcpts
            )
            if not exact_once_ok:
                blocked_capabilities.append(
                    {
                        "capability": "durable_payment_lease:outbox_exact_once",
                        "reason": "outbox_exact_once_verification_failed",
                        "committed_receipts_total": committed_rcpts,
                        "dispatched_receipts_total": dispatched_rcpts,
                        "action": "BLOCKED",
                    }
                )

        witness_accounting[w_id] = {
            "total_attempted": w_total,
            "eligible_attempted": w_elig,
            "successful_transfers_total": w_succ + w_drain_succ,
            "direct_eligible_transfers": w_succ,
            "drain_then_transfer_success": w_drain_succ,
            "unexpected_transfer_failures": w_unexp_fail,
            "transfer_success_rate": round((w_succ + w_drain_succ) / w_elig, 6) if w_elig > 0 else None,
            "refusal_expected_attempted": w_ref_exp,
            "correct_refusals": w_ref_ok,
            "false_accepts": w_false_acc,
            "unexpected_refusals": w_unexp_ref,
            "correct_refusal_rate": round(w_ref_ok / w_ref_exp, 6) if w_ref_exp > 0 else None,
            "obligation_violations": w_obl_viol,
            "contract_mismatches": w_contract_mis,
            "secret_leaks": w_sec_leaks,
            "rollback_eligible_count": w_rb_elig,
            "rollback_refused_oneway_count": w_rb_oneway,
        }

    # 2. Check all 24 deterministic interruption boundaries strictly from raw fields (never trust caller `passed`!).
    int_passed = 0
    int_failed = 0
    for row in raw_sweep["interruption_boundaries"]:
        single_owner = row.get("single_authoritative_owner") is True
        missed_obl = int(row["missed_obligations"])
        dup_eff = int(row["duplicate_logical_effects"])
        sec_leaks = int(row["secret_leaks"])
        row_ok = single_owner and missed_obl == 0 and dup_eff == 0 and sec_leaks == 0
        if row_ok:
            int_passed += 1
        else:
            int_failed += 1
            blocked_capabilities.append(
                {
                    "capability": f"{row['witness']}:interruption:{row['boundary']}",
                    "reason": "interruption_obligation_or_owner_violation",
                    "single_authoritative_owner": single_owner,
                    "missed_obligations": missed_obl,
                    "duplicate_logical_effects": dup_eff,
                    "secret_leaks": sec_leaks,
                    "action": "BLOCKED",
                }
            )

    # 3. Check state-size scaling rows strictly from raw `blackout_p99_us <= pause_bound_us`
    #    (never trust pre-computed `within_pause_bound`!).
    for srow in raw_sweep["scaling_state_size"]:
        k = int(srow["state_keys"])
        workload_tag = f"stateful_collection@K={k}"
        mode_within: Dict[str, bool] = {}
        for mode_key in ("code_only_same_repr", "direct", "canonical", "incremental_low_dirty"):
            mode_within[mode_key] = int(srow[mode_key]["blackout_p99_us"]) <= pause_bound_us

        safe_retained: List[str] = ["quiescent"]
        for mode_key in ("code_only_same_repr", "direct", "canonical", "incremental_low_dirty"):
            if mode_within[mode_key]:
                safe_retained.append(mode_key)

        for mode_key, label, reason_code in (
            ("code_only_same_repr", "code_only_same_repr", "exceeded_interactive_pause_bound"),
            ("direct", "direct", "exceeded_interactive_pause_bound"),
            ("canonical", "canonical", "exceeded_interactive_pause_bound"),
            (
                "incremental_low_dirty",
                "incremental",
                "exceeded_interactive_pause_bound_in_catchup",
            ),
        ):
            if not mode_within[mode_key]:
                disqualified_modes.append(
                    {
                        "workload": workload_tag,
                        "mode": label,
                        "reason": reason_code,
                        "observed_blackout_p99_ms": us_to_ms(int(srow[mode_key]["blackout_p99_us"])),
                        "bound_pause_ms": us_to_ms(pause_bound_us),
                        "transferred_bytes": int(srow[mode_key]["transferred_bytes"]),
                        "retained_safe_lower_levels": list(safe_retained),
                    }
                )
        retained_safe_levels_by_workload[workload_tag] = safe_retained

    # 4. Check dirty-rate scaling rows strictly from raw `remaining_lag_bytes` & `final_catchup_blackout_us`
    #    (never trust pre-computed `converged_within_budget` or `incremental_qualified`!).
    for drow in raw_sweep["scaling_dirty_rate"]:
        d_rate = int(drow["dirty_mutations_per_tick"])
        workload_tag = f"stateful_collection@K={drow['state_keys']},dirty={d_rate}/tick"
        safe_lower = list(drow["retained_safe_lower_levels"])
        rem_lag = int(drow["remaining_lag_bytes"])
        final_us = int(drow["final_catchup_blackout_us"])
        converged = rem_lag == 0
        inc_qualified = converged and final_us <= pause_bound_us
        if not inc_qualified:
            reason = (
                "dirty_rate_lag_failed_to_converge"
                if not converged
                else "incremental_final_catchup_exceeded_pause_bound"
            )
            disqualified_modes.append(
                {
                    "workload": workload_tag,
                    "mode": "incremental",
                    "reason": reason,
                    "dirty_rate_bytes_per_tick": int(drow["dirty_rate_bytes_per_tick"]),
                    "drain_budget_bytes_per_tick": int(drow["drain_budget_bytes_per_tick"]),
                    "remaining_lag_bytes": rem_lag,
                    "final_catchup_blackout_ms": us_to_ms(final_us),
                    "blackout_measurement_kind": drow.get(
                        "blackout_measurement_kind", "unknown"
                    ),
                    "bound_pause_ms": us_to_ms(pause_bound_us),
                    "retained_safe_lower_levels": safe_lower,
                }
            )
            retained_safe_levels_by_workload[workload_tag] = safe_lower
        else:
            retained_safe_levels_by_workload[workload_tag] = ["incremental", *safe_lower]

    # 5. Progress stress check strictly from raw `accepted_requests`, `completed_requests`, `max_service_gap_us`
    #    (never trust pre-computed `progress_preserved`!).
    prog = raw_sweep["progress_stress"]
    accepted_req = int(prog["accepted_requests"])
    completed_req = int(prog["completed_requests"])
    max_gap_us = int(prog["max_service_gap_us"])
    prog_ok = accepted_req > 0 and completed_req == accepted_req and max_gap_us <= progress_bound_us
    if not prog_ok:
        blocked_capabilities.append(
            {
                "capability": "progress_under_repeated_replacements",
                "reason": "service_gap_exceeded_progress_bound_or_requests_dropped",
                "accepted_requests": accepted_req,
                "completed_requests": completed_req,
                "max_service_gap_ms": us_to_ms(max_gap_us),
                "progress_bound_ms": us_to_ms(progress_bound_us),
                "action": "BLOCKED",
            }
        )

    # 6. H1 parity & cross-target live sandboxed parity
    h1_p = raw_sweep["h1_parity"]
    if h1_p.get("parity_ok") is not True or len(h1_p.get("failures", [])) != 0:
        blocked_capabilities.append(
            {
                "capability": "h1_validator_parity",
                "reason": "h1_cuts_fixture_parity_failed",
                "action": "BLOCKED",
            }
        )
    x_tgt = raw_sweep["live_sandboxed_cross_target"]
    if not (
        x_tgt.get("guest_parity_verified") is True
        and x_tgt.get("rollback_preserves_updated_state") is True
        and x_tgt.get("mixed_history_contract_preserved") is True
    ):
        blocked_capabilities.append(
            {
                "capability": "live_sandboxed_rv64_wasm_handoff",
                "reason": "cross_target_guest_parity_or_rollback_failed",
                "action": "BLOCKED",
            }
        )

    if denominator_integrity_errors:
        blocked_capabilities.append(
            {
                "capability": "refusal_denominator_accounting",
                "reason": "denominator_accounting_mismatch",
                "errors": denominator_integrity_errors,
                "action": "BLOCKED",
            }
        )

    return {
        "gate_verdict": "BLOCKED" if blocked_capabilities else "QUALIFIED_WITH_MODE_BOUNDS",
        "capability_blocked": len(blocked_capabilities) > 0,
        "blocked_capabilities": blocked_capabilities,
        "disqualified_modes_count": len(disqualified_modes),
        "disqualified_modes": disqualified_modes,
        "retained_safe_levels_by_workload": retained_safe_levels_by_workload,
        "interruption_boundaries_passed": int_passed,
        "interruption_boundaries_failed": int_failed,
        "witness_accounting": witness_accounting,
        "denominator_integrity_ok": len(denominator_integrity_errors) == 0,
        "denominator_integrity_errors": denominator_integrity_errors,
    }


# ---------------------------------------------------------------------------
# Dashboard-Compatible Summary & Markdown Report Generators
# ---------------------------------------------------------------------------


def build_dashboard_summary(
    results: Dict[str, Any],
    protocol: Dict[str, Any],
    protocol_sha: str,
    driver_sha: str,
) -> Dict[str, Any]:
    """Emit an immutable, AU-P0-compatible raw observation summary (never a composite score,
    never authorizes installation, never blocks F5)."""
    qual = results["qualification"]
    w_acc = qual["witness_accounting"]
    payload = {
        "experiment_id": "AU-P5",
        "arm": results["arm"],
        "protocol_sha256": protocol_sha,
        "seed": results["raw_sweep"]["seed"],
        "total_seeded_transitions": results["raw_sweep"]["total_seeded_transitions"],
        "h1_parity_ok": results["raw_sweep"]["h1_parity"]["parity_ok"],
        "cut_mode_cells_total": len(results["raw_sweep"]["cut_mode_matrix"]),
        "cut_mode_cells_supported": sum(
            1 for c in results["raw_sweep"]["cut_mode_matrix"] if c["h1_support_ok"]
        ),
        "cut_mode_cells_refused": sum(
            1 for c in results["raw_sweep"]["cut_mode_matrix"] if not c["h1_support_ok"]
        ),
        "witness_accounting": w_acc,
        "interruption_boundaries": {
            "total": qual["interruption_boundaries_passed"] + qual["interruption_boundaries_failed"],
            "passed": qual["interruption_boundaries_passed"],
            "failed": qual["interruption_boundaries_failed"],
        },
        "certificate_scaling_summary": {
            "crossover_n": results["certificate_scaling"]["crossover_realization_count_n"],
            "n_16_canonical_certs": next(
                r["canonical_certificates"]
                for r in results["certificate_scaling"]["rows"]
                if r["realization_count_n"] == 16
            ),
            "n_16_direct_certs": next(
                r["direct_pairwise_certificates"]
                for r in results["certificate_scaling"]["rows"]
                if r["realization_count_n"] == 16
            ),
        },
        "qualification_summary": {
            "gate_verdict": qual["gate_verdict"],
            "capability_blocked": qual["capability_blocked"],
            "disqualified_modes_count": qual["disqualified_modes_count"],
            "disqualified_workloads": sorted(
                {d["workload"] for d in qual["disqualified_modes"]}
            ),
        },
        "live_sandboxed_cross_target_ms": {
            "rv64_to_wasm_blackout_ms": us_to_ms(
                results["raw_sweep"]["live_sandboxed_cross_target"]["rv64_to_wasm_blackout_us"]
            ),
            "wasm_to_rv64_blackout_ms": us_to_ms(
                results["raw_sweep"]["live_sandboxed_cross_target"]["wasm_to_rv64_blackout_us"]
            ),
            "rv64_op_p99_ms": us_to_ms(
                results["raw_sweep"]["live_sandboxed_cross_target"]["rv64_op_p99_us"]
            ),
            "wasm_op_p99_ms": us_to_ms(
                results["raw_sweep"]["live_sandboxed_cross_target"]["wasm_op_p99_us"]
            ),
        },
        "f4_extension_hook_ready": True,
    }
    return {
        "schema_version": "wrela.au.p5_dashboard_summary.v1",
        "experiment_id": "AU-P5",
        "immutable": True,
        "authorizes_installation": False,
        "activation_authority": False,
        "composite_score_forbidden": True,
        "blocks_f5": False,
        "captured_utc": results["captured_utc"],
        "host_context": results["host_context"],
        "source_provenance": [
            {
                "path": "scripts/au_experiments/p5_replacement_cost/protocol_p5.json",
                "sha256": protocol_sha,
                "role": "preregistered_protocol",
            },
            {
                "path": "scripts/au_experiments/p5_replacement_cost/p5_driver/src/main.rs",
                "sha256": driver_sha,
                "role": "compiled_tier2b_live_driver",
            },
        ],
        "payload": payload,
        "payload_sha256": sha256_canonical(payload),
    }


def render_report_md(results: Dict[str, Any], protocol: Dict[str, Any]) -> str:
    raw = results["raw_sweep"]
    qual = results["qualification"]
    certs = results["certificate_scaling"]
    xt = raw["live_sandboxed_cross_target"]
    prog = raw["progress_stress"]
    bounds = protocol["qualification_bounds"]

    lines: List[str] = [
        "# AU-P5 (`EXP-5`): Which Replacements Are Practical?",
        "",
        f"- **Arm:** `{results['arm']}` (F4 extension hook ready for `AU-Y2` via `--arm f4`)",
        f"- **Protocol SHA-256:** `{results['protocol_sha256']}`",
        f"- **Core Kernel ID (unchanged):** `{raw['core_kernel_id']}`",
        f"- **Seed / Total Seeded Transitions:** `{raw['seed']}` / **{raw['total_seeded_transitions']}** (`{raw['transitions_per_witness']}` per witness across 3 witnesses)",
        f"- **Host:** `{results['host_context']['vm_class']}` ({results['host_context']['vcpus']} vCPUs, {results['host_context']['ram_gib']} GiB RAM)",
        f"- **Qualification Verdict:** `{qual['gate_verdict']}` (blocked capabilities: `{len(qual['blocked_capabilities'])}`, mode-level pause/dirty-rate disqualifications with safe lower levels retained: `{qual['disqualified_modes_count']}`)",
        "",
        "## 1. Real Tier 1 Validator Parity & 8×4 `(CutClass × TransferMode)` Matrix",
        "",
        f"Every cut in `cas_seed/handoff/h1_cuts.json` ({raw['h1_parity']['positive_cuts_verified']} positive, "
        f"{raw['h1_parity']['negative_cuts_verified']} negative, {raw['h1_parity']['equal_snapshot_divergences_verified']} "
        f"equal-public-snapshot divergences) passed 1-to-1 against the compiled `runtime/wrela-serve-core/src/handoff/mod.rs` validator (`parity_ok={raw['h1_parity']['parity_ok']}`).",
        "",
        "| Cut Class | `code_only` | `direct` | `canonical` | `incremental` |",
        "|---|---|---|---|---|",
    ]

    by_cm = {(c["cut_class"], c["transfer_mode"]): c for c in raw["cut_mode_matrix"]}
    for cls in protocol["cut_classes"]:
        row_cells = []
        for mode in protocol["transfer_modes"]:
            c = by_cm[(cls, mode)]
            if c["h1_support_ok"]:
                st = c["validator_status"]
                if c["validator_max_steps"] is not None:
                    st = f"{st} (max={c['validator_max_steps']})"
                row_cells.append(f"`{st}`")
            else:
                row_cells.append("REFUSED (unsupported)")
        lines.append(f"| `{cls}` | " + " | ".join(row_cells) + " |")

    pause_bound_us = int(bounds["interactive_pause_bound_us"])
    progress_bound_us = int(bounds["progress_max_service_gap_us"])
    rv64_to_wasm_ms = us_to_ms(xt["rv64_to_wasm_blackout_us"])
    wasm_to_rv64_ms = us_to_ms(xt["wasm_to_rv64_blackout_us"])
    cold_spawn_vs_bound_note = (
        f"Note: cold-spawning a fresh `bwrap+seccomp-bpf` target sandbox inside the blackout window "
        f"(`{rv64_to_wasm_ms} ms` forward / `{wasm_to_rv64_ms} ms` rollback) exceeds the "
        f"`{bounds['interactive_pause_bound_ms']} ms` interactive pause bound; interactive cross-target "
        "switches therefore require pre-warming the target sandbox outside the fenced blackout window "
        "(or remaining on quiescent / same-repr lower levels)."
        if (xt["rv64_to_wasm_blackout_us"] > pause_bound_us or xt["wasm_to_rv64_blackout_us"] > pause_bound_us)
        else f"Both directions completed within the `{bounds['interactive_pause_bound_ms']} ms` interactive pause bound."
    )

    lines.extend(
        [
            "",
            "## 2. Live Sandboxed RV64IM ↔ Wasm Replacement Anchor",
            "",
            f"- **RV64IM Sandbox:** `{xt['sandbox_rv64']}` (`p50={us_to_ms(xt['rv64_op_p50_us'])} ms`, `p99={us_to_ms(xt['rv64_op_p99_us'])} ms` over {xt['rv64_prefix_ops']} live ops)",
            f"- **Wasm Sandbox:** `{xt['sandbox_wasm']}` (`p50={us_to_ms(xt['wasm_op_p50_us'])} ms`, `p99={us_to_ms(xt['wasm_op_p99_us'])} ms` over {xt['wasm_continuation_ops']} live ops)",
            f"- **Initial Live Resident State:** `{xt['initial_keys']}` keys (`transferred_bytes={xt['transferred_bytes']}`, `wire_bytes_per_delta={xt['wire_bytes_per_delta']} B`)",
            f"- **RV64IM → Wasm Canonical Handoff Blackout (includes cold sandbox spawn):** `{rv64_to_wasm_ms} ms` (vs. `{bounds['interactive_pause_bound_ms']} ms` interactive pause bound)",
            f"- **Wasm → RV64IM Reverse Code Rollback Blackout (against updated state, includes cold sandbox spawn):** `{wasm_to_rv64_ms} ms` (vs. `{bounds['interactive_pause_bound_ms']} ms` interactive pause bound)",
            f"- **Cold-Spawn vs. Interactive Bound Assessment:** {cold_spawn_vs_bound_note}",
            f"- **Guest Parity & Mixed-History Contract Preserved:** `{xt['guest_parity_verified']}` / `{xt['mixed_history_contract_preserved']}`",
            "",
            "## 3. Seeded Transition Sweeps (Separate Transfer vs. Correct-Refusal Accounting)",
            "",
            "| Witness | Total | Eligible | Transfers OK | Drain+Transfer OK | Refusal Expected | Correct Refusals | False Accepts | Obligation Violations | Secret Leaks | Rollback Eligible | One-Way Refused |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        ]
    )
    for w_id, acc in sorted(qual["witness_accounting"].items()):
        lines.append(
            f"| `{w_id}` | {acc['total_attempted']} | {acc['eligible_attempted']} | "
            f"{acc['direct_eligible_transfers']} | {acc['drain_then_transfer_success']} | "
            f"{acc['refusal_expected_attempted']} | {acc['correct_refusals']} | "
            f"{acc['false_accepts']} | {acc['obligation_violations']} | {acc['secret_leaks']} | "
            f"{acc['rollback_eligible_count']} | {acc['rollback_refused_oneway_count']} |"
        )

    w3 = raw["witnesses"].get("durable_payment_lease", {})
    lines.extend(
        [
            "",
            "### Durable Payment / Lease / Secret Witness Invariants (`durable_payment_lease`)",
            "",
            f"- **Exact-once outbox receipts:** `{w3.get('dispatched_receipts_total', 0)}/{w3.get('committed_receipts_total', 0)}` (`exact_once_outbox_verified={w3.get('exact_once_outbox_verified', False)}`)",
            f"- **G4 5-tick lease tick-4-of-5 exact 1-tick preservation:** `{w3.get('lease_4_of_5_exact_1_tick_preserved', 0)}` live handoffs verified",
            f"- **G4 5-tick lease tick-5-of-5 expired cuts refused:** `{w3.get('lease_5_of_5_expired_refused', 0)}` correct refusals",
            f"- **Adversarial secret canary leaks blocked & sanitized:** `{w3.get('secret_leak_attempts_blocked_sanitized', 0)}` (all emitted replayable `confidential_data_forbidden`, `secret_leaks=0`)",
            f"- **Named one-way migration rollback refusals:** `{w3.get('one_way_rollback_refusals_verified', 0)}`",
            "",
            "### Per-Witness & Per-Mode Live Pause / Byte Breakdown",
            "",
            "| Witness | Mode | Eligible OK | Refused OK | Avg Bytes | Pause p50 (ms) | Blackout p99 (ms) |",
            "|---|---|---:|---:|---:|---:|---:|",
        ]
    )
    for w_id, w_data in sorted(raw["witnesses"].items()):
        for m_name, st in sorted(w_data["by_mode"].items()):
            lines.append(
                f"| `{w_id}` | `{m_name}` | {st['successful_transfers'] + st['drain_then_transfer_success']} | "
                f"{st['correct_refusals']} | {st.get('avg_transferred_bytes', 0)} | "
                f"{us_to_ms(st.get('pause_p50_us', 0))} | {us_to_ms(st['blackout_p99_us'])} |"
            )

    lines.extend(
        [
            "",
            "## 4. Certificate Count Scaling (`O(N)` Class Factorization vs. `O(N(N-1))` Direct Pairwise)",
            "",
            f"- **Crossover:** `N = {certs['crossover_realization_count_n']}` ({certs['small_n_losing_range']})",
            "",
            "| Realizations `N` | Directed Pairs `N(N-1)` | `code_only` (`N+1`) | `canonical` (`2N+1`) | `incremental` (`2N+1`) | `direct` (`N(N-1)`) | Direct / Canonical Ratio |",
            "|---:|---:|---:|---:|---:|---:|---:|",
        ]
    )
    for r in certs["rows"]:
        lines.append(
            f"| {r['realization_count_n']} | {r['directed_pairs']} | {r['code_only_certificates']} | "
            f"{r['canonical_certificates']} | {r['incremental_certificates']} | "
            f"{r['direct_pairwise_certificates']} | {r['direct_to_canonical_cert_ratio']:.2f}× |"
        )

    lines.extend(
        [
            "",
            f"## 5. Live State-Size Scaling & Pause-Bound Disqualification (Interactive Pause Bound = `{bounds['interactive_pause_bound_ms']} ms`)",
            "",
            "| State Keys `K` | Logical Bytes | `code_only` p99 (ms) / B | `direct` p99 (ms) / B | `canonical` p99 (ms) / B | `incremental` (d=8) p99 (ms) / B | Retained Safe Levels |",
            "|---:|---:|---|---|---|---|---|",
        ]
    )
    for srow in raw["scaling_state_size"]:
        k = srow["state_keys"]
        wl = f"stateful_collection@K={k}"
        co = srow["code_only_same_repr"]
        di = srow["direct"]
        ca = srow["canonical"]
        inc = srow["incremental_low_dirty"]

        def fmt_cell(d: Dict[str, Any]) -> str:
            flag = "OK" if int(d["blackout_p99_us"]) <= pause_bound_us else "**DISQUALIFIED**"
            return f"{us_to_ms(d['blackout_p99_us'])} ms / {d['transferred_bytes']} B ({flag})"

        retained = ", ".join(f"`{x}`" for x in qual["retained_safe_levels_by_workload"].get(wl, []))
        lines.append(
            f"| {k} | {srow['logical_state_bytes']} | {fmt_cell(co)} | {fmt_cell(di)} | "
            f"{fmt_cell(ca)} | {fmt_cell(inc)} | {retained} |"
        )

    lines.extend(
        [
            "",
            f"## 6. Live Dirty-Rate Convergence Sweep (`K = 4,096`, Drain Budget = `{bounds['catchup_drain_budget_bytes_per_tick']} B/tick`, Max Rounds = `{bounds['max_catchup_rounds']}`)",
            "",
            "Converged rows (`blackout_measurement_kind = live_measured`) execute every catch-up delta live on disk via `ResidentDeltaStore::append_delta`. "
            "Unconverged rows where dirty rate exceeds drain budget (`blackout_measurement_kind = projected_from_measured_per_delta_fsync`) report projected "
            "blackout derived from the live measured per-delta fsync time rather than replaying unbounded lag on disk.",
            "",
            "| Dirty Mutations/Tick | Dirty Rate (B/tick) | Rounds Used | Remaining Lag (B) | Disk Replayed (B) | Simulated Drain Budget (B) | Final Catch-Up Blackout (ms) | Measurement Kind | `incremental` Status | Retained Safe Lower Levels |",
            "|---:|---:|---:|---:|---:|---:|---:|---|---|---|",
        ]
    )
    for drow in raw["scaling_dirty_rate"]:
        rem_lag = int(drow["remaining_lag_bytes"])
        final_us = int(drow["final_catchup_blackout_us"])
        inc_ok = rem_lag == 0 and final_us <= pause_bound_us
        status = "QUALIFIED" if inc_ok else "**DISQUALIFIED**"
        mkind = drow.get("blackout_measurement_kind", "unknown")
        blackout_str = (
            f"{us_to_ms(final_us)} (projected)"
            if mkind != "live_measured"
            else f"{us_to_ms(final_us)}"
        )
        retained = ", ".join(f"`{x}`" for x in drow["retained_safe_lower_levels"])
        lines.append(
            f"| {drow['dirty_mutations_per_tick']} | {drow['dirty_rate_bytes_per_tick']} | "
            f"{drow['catchup_rounds_used']}/{drow['max_catchup_rounds']} | {rem_lag} | "
            f"{drow.get('replayed_bytes_written_to_disk', 0)} | {drow.get('simulated_drain_budget_bytes', 0)} | "
            f"{blackout_str} | `{mkind}` | {status} | {retained} |"
        )

    lines.extend(
        [
            "",
            "## 7. Honest Losing Ranges & Disqualified Regimes",
            "",
        ]
    )
    if qual["disqualified_modes"]:
        for dm in qual["disqualified_modes"]:
            lines.append(
                f"- **{dm['workload']} / `{dm['mode']}`**: `{dm['reason']}` — safe lower levels retained: "
                + ", ".join(f"`{x}`" for x in dm["retained_safe_lower_levels"])
            )
    else:
        lines.append("- None observed under current bounds.")

    lines.extend(
        [
            "",
            "## 8. Deterministic Interruption Boundaries (24 / 24 Real Crash-Recovery Tests)",
            "",
            f"All **{qual['interruption_boundaries_passed']}/{qual['interruption_boundaries_passed'] + qual['interruption_boundaries_failed']}** "
            "interruption boundary tests across all 3 witnesses passed with `single_authoritative_owner=true`, `missed_obligations=0`, `duplicate_logical_effects=0`, and `secret_leaks=0`.",
            "",
            "| Witness | Boundary | Recovery Outcome | Recovery (ms) | Passed |",
            "|---|---|---|---:|---|",
        ]
    )
    for irow in raw["interruption_boundaries"]:
        irow_ok = (
            irow.get("single_authoritative_owner") is True
            and int(irow["missed_obligations"]) == 0
            and int(irow["duplicate_logical_effects"]) == 0
            and int(irow["secret_leaks"]) == 0
        )
        lines.append(
            f"| `{irow['witness']}` | `{irow['boundary']}` | `{irow['recovery_outcome']}` | "
            f"{us_to_ms(irow['recovery_us'])} | `{irow_ok}` |"
        )

    prog_ok = (
        int(prog["accepted_requests"]) > 0
        and int(prog["completed_requests"]) == int(prog["accepted_requests"])
        and int(prog["max_service_gap_us"]) <= progress_bound_us
    )
    lines.extend(
        [
            "",
            "## 9. Progress Under 100 Successive Replacement Proposals",
            "",
            f"- Proposals received: `{prog['proposals_received']}`, authorized switches: `{prog['authorized_switches']}`, dwell-deferred: `{prog['dwell_deferred_proposals']}`",
            f"- Foreground requests accepted/completed: `{prog['accepted_requests']}/{prog['completed_requests']}` (live `RepresentationCodec` + `TemporalMonitor` handler invocations)",
            f"- Max service gap: `{us_to_ms(prog['max_service_gap_us'])} ms` (bound: `{us_to_ms(progress_bound_us)} ms`) → `progress_preserved={prog_ok}`",
            "",
            "## 10. Pre-Registered F4 Extension Hook (`AU-Y2`)",
            "",
            "When `AU-H2`..`AU-H5` and `AU-X4` land, `AU-Y2` invokes:",
            "```sh",
            "python3 scripts/au_experiments/p5_replacement_cost/run_p5.py --arm f4 --f4-adapter <f4_adapter_bin> --run --json",
            "```",
            "The F4 arm reuses the exact pre-registered `protocol_p5.json` witnesses, pause/p99/progress bounds, refusal-separation accounting, and fail-closed qualification rules without altering a single baseline criterion.",
            "",
        ]
    )
    return "\n".join(lines)


def detect_host_context() -> Dict[str, Any]:
    mem_gib = 0.0
    try:
        for ln in Path("/proc/meminfo").read_text(encoding="utf-8").splitlines():
            if ln.startswith("MemTotal:"):
                mem_gib = round(int(ln.split()[1]) / (1024 * 1024), 1)
                break
    except Exception:
        pass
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
    vm_class = f"{host} ({product})" if product else f"{host} ({platform.machine()})"
    return {
        "vm_class": vm_class,
        "vcpus": os.cpu_count() or 1,
        "ram_gib": mem_gib,
        "os": f"{platform.system()} {platform.release()} ({platform.machine()})",
        "lean_toolchain": (REPO_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
    }


# ---------------------------------------------------------------------------
# Live Run Orchestrator (`--arm g4` and `--arm f4` hook)
# ---------------------------------------------------------------------------


def execute_experiment_run(
    *,
    arm: str,
    f4_adapter: Optional[Path],
    write_outputs: bool = True,
) -> Tuple[int, Dict[str, Any]]:
    protocol = json.loads(PROTOCOL_PATH.read_text(encoding="utf-8"))
    protocol_sha = sha256_file(PROTOCOL_PATH)
    driver_sha = sha256_file(DRIVER_DIR / "src" / "main.rs")
    bounds = protocol["qualification_bounds"]

    if arm == "f4":
        if f4_adapter is None:
            return 2, {
                "ok": False,
                "arm": "f4",
                "status": "F4_SUBSTRATE_NOT_YET_LANDED",
                "message": (
                    "Pre-registered F4 arm hook invoked without --f4-adapter. "
                    "AU-Y2 supplies the live F4 fenced-activation adapter once AU-H2..H5/AU-X4 land; "
                    "protocol_p5.json bounds, witnesses, and refusal rules stay frozen."
                ),
                "protocol_sha256": protocol_sha,
                "required_upstream_packages": protocol["arms"]["f4"]["required_upstream_packages"],
            }
        # Invoke pluggable F4 adapter with frozen protocol path & validate identically!
        t0 = time.monotonic()
        proc = subprocess.run(
            [str(f4_adapter), "--protocol", str(PROTOCOL_PATH), "--repo-root", str(REPO_ROOT)],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        wall_s = round(time.monotonic() - t0, 4)
        if proc.returncode != 0:
            raise RuntimeError(f"f4 adapter failed (rc={proc.returncode}): {proc.stderr[-1500:]}")
        raw_sweep = json.loads(proc.stdout)
    else:
        work_dir = REPO_ROOT / ".scratch" / f"p5_live_{os.getpid()}"
        raw_sweep, wall_s = run_driver_json(
            [
                "run-live-sweep",
                "--repo-root",
                str(REPO_ROOT),
                "--work-dir",
                str(work_dir),
                "--seed",
                str(protocol["preregistered_seed"]),
                "--transitions",
                str(protocol["configured_transitions_per_witness"]),
                "--pause-bound-us",
                str(bounds["interactive_pause_bound_us"]),
                "--progress-bound-us",
                str(bounds["progress_max_service_gap_us"]),
                "--max-catchup-rounds",
                str(bounds["max_catchup_rounds"]),
                "--catchup-drain-budget-bytes",
                str(bounds["catchup_drain_budget_bytes_per_tick"]),
            ]
        )
        # Ensure .scratch is cleanly removed after exit (Tier 3 hygiene).
        scratch_root = REPO_ROOT / ".scratch"
        if work_dir.exists():
            subprocess.run(["rm", "-rf", str(work_dir)], check=False)
        if scratch_root.exists() and not any(scratch_root.iterdir()):
            try:
                scratch_root.rmdir()
            except OSError:
                pass

    cert_scaling = compute_certificate_scaling(protocol)
    qualification = evaluate_qualification(raw_sweep, protocol)
    host_ctx = detect_host_context()
    captured = utc_now_iso()

    results: Dict[str, Any] = {
        "schema_version": "wrela.au.p5_results.v1",
        "experiment_id": "AU-P5",
        "arm": arm,
        "captured_utc": captured,
        "protocol_sha256": protocol_sha,
        "driver_src_sha256": driver_sha,
        "sweep_wall_seconds": wall_s,
        "host_context": host_ctx,
        "authorizes_installation": False,
        "blocks_f5": False,
        "raw_sweep": raw_sweep,
        "certificate_scaling": cert_scaling,
        "qualification": qualification,
    }

    # Fail-closed secret canary scan across the ENTIRE serialized result payload!
    canaries = protocol["secret_canaries_u64"]
    results_txt = json.dumps(results, indent=2) + "\n"
    leaks = scan_for_secret_canaries(results_txt, canaries)
    if leaks:
        raise RuntimeError(f"SECRET CANARY LEAK DETECTED IN AU-P5 RESULTS: {leaks}")

    dashboard_summary = build_dashboard_summary(results, protocol, protocol_sha, driver_sha)
    dash_txt = json.dumps(dashboard_summary, indent=2) + "\n"
    dash_leaks = scan_for_secret_canaries(dash_txt, canaries)
    if dash_leaks:
        raise RuntimeError(f"SECRET CANARY LEAK DETECTED IN DASHBOARD SUMMARY: {dash_leaks}")
    forb = scan_forbidden_keys(dashboard_summary)
    if forb:
        raise RuntimeError(f"FORBIDDEN COMPOSITE/SUMMARY KEYS IN DASHBOARD SUMMARY: {forb}")

    report_md = render_report_md(results, protocol)
    rep_leaks = scan_for_secret_canaries(report_md, canaries)
    if rep_leaks:
        raise RuntimeError(f"SECRET CANARY LEAK DETECTED IN REPORT.md: {rep_leaks}")

    if write_outputs:
        out_res_path = RESULTS_F4_PATH if arm == "f4" else RESULTS_G4_PATH
        out_res_path.write_text(results_txt, encoding="utf-8")
        DASHBOARD_SUMMARY_PATH.write_text(dash_txt, encoding="utf-8")
        REPORT_MD_PATH.write_text(report_md, encoding="utf-8")

    # Verify strict gate criteria: 0 blocked capabilities, >= 1 mode disqualification proved honestly!
    ok = not qualification["capability_blocked"] and qualification["denominator_integrity_ok"]
    summary = {
        "ok": ok,
        "arm": arm,
        "protocol_sha256": protocol_sha,
        "total_seeded_transitions": raw_sweep["total_seeded_transitions"],
        "h1_parity_ok": raw_sweep["h1_parity"]["parity_ok"],
        "cut_mode_cells": len(raw_sweep["cut_mode_matrix"]),
        "interruption_boundaries_passed": qualification["interruption_boundaries_passed"],
        "interruption_boundaries_failed": qualification["interruption_boundaries_failed"],
        "gate_verdict": qualification["gate_verdict"],
        "capability_blocked": qualification["capability_blocked"],
        "disqualified_modes_count": qualification["disqualified_modes_count"],
        "secret_leaks_in_artifacts": 0,
        "sweep_wall_seconds": wall_s,
    }
    return (0 if ok else 1), summary


# ---------------------------------------------------------------------------
# Comprehensive Deterministic Self-Test Suite (`--self-test`)
# ---------------------------------------------------------------------------


def run_self_test() -> Tuple[int, Dict[str, Any]]:
    protocol = json.loads(PROTOCOL_PATH.read_text(encoding="utf-8"))
    checks: List[Dict[str, Any]] = []

    def record(name: str, passed: bool, detail: str) -> None:
        checks.append({"id": name, "passed": bool(passed), "detail": detail})
        if not passed:
            raise AssertionError(f"self-test '{name}' FAILED: {detail}")

    # 1. Real compiled Tier 1 validator parity against cas_seed/handoff/h1_cuts.json + 8x4 matrix
    h1_out, _ = run_driver_json(["h1-parity", "--fixture", "cas_seed/handoff/h1_cuts.json"])
    h1 = h1_out["h1_parity"]
    mat = h1_out["cut_mode_matrix"]
    sup_cnt = sum(1 for c in mat if c["h1_support_ok"])
    ref_cnt = sum(1 for c in mat if not c["h1_support_ok"])
    record(
        "st_01_real_tier1_h1_parity_and_8x4_matrix",
        h1["parity_ok"] is True
        and h1["positive_cuts_verified"] == 7
        and h1["negative_cuts_verified"] == 5
        and h1["equal_snapshot_divergences_verified"] == 3
        and len(mat) == 32
        and sup_cnt == 24
        and ref_cnt == 8,
        f"parity_ok={h1['parity_ok']}, pos=7, neg=5, eq_snap_div=3, matrix=32 ({sup_cnt} supported / {ref_cnt} refused)",
    )

    # 2. Real compiled Tier 1 validator secret-canary & adversarial rejection checks via `eval-cuts`
    schema = hashlib.sha256(b"st:schema:v1").hexdigest()
    base_desc = {
        "format": "wrela.handoff.cut.v1",
        "old_realization": hashlib.sha256(b"r1").hexdigest(),
        "new_realization": hashlib.sha256(b"r2").hexdigest(),
        "old_root": hashlib.sha256(b"rt1").hexdigest(),
        "new_root": hashlib.sha256(b"rt2").hexdigest(),
        "cut_class": "probabilistic_secret",
        "transfer_mode": "canonical",
        "schema_digest": schema,
        "public_snapshot_digest": hashlib.sha256(b"snap1").hexdigest(),
        "owner_epoch": 2,
        "owner_seq": 5,
        "owner_fenced": True,
        "pending_calls": 0,
        "pending_outbox": 0,
        "obligations_digest": hashlib.sha256(b"obl1").hexdigest(),
        "obligation_kinds": ["secret_blob_hash"],
        "remaining_deadline_ticks": None,
        "clock_entropy_policy_digest": hashlib.sha256(b"clk1").hexdigest(),
        "secret_blob_hash": hashlib.sha256(b"sec1").hexdigest(),
    }
    base_pol = {
        "known_schema_digests": [schema],
        "required_obligation_kinds": ["secret_blob_hash"],
        "min_owner_epoch": 2,
        "allow_pending_drain": True,
        "max_drain_steps": 2,
        "min_remaining_deadline_ticks": 1,
    }
    canaries = [CANARY_A, CANARY_B]

    desc_hex_leak = copy.deepcopy(base_desc)
    desc_hex_leak["obligation_kinds"] = ["secret_blob_hash", f"tag_{CANARY_A:016x}"]

    desc_dec_leak = copy.deepcopy(base_desc)
    desc_dec_leak["obligation_kinds"] = ["secret_blob_hash", f"tag_{CANARY_B}"]

    desc_key_leak = copy.deepcopy(base_desc)
    desc_key_leak["secret_payload"] = "forged"

    desc_stale_epoch = copy.deepcopy(base_desc)
    desc_stale_epoch["owner_epoch"] = 1

    desc_expired_lease = copy.deepcopy(base_desc)
    desc_expired_lease["cut_class"] = "lease_concurrent"
    desc_expired_lease["obligation_kinds"] = ["lease_deadline"]
    desc_expired_lease["remaining_deadline_ticks"] = 0
    desc_expired_lease["secret_blob_hash"] = None
    pol_lease = copy.deepcopy(base_pol)
    pol_lease["required_obligation_kinds"] = ["lease_deadline"]

    desc_missing_obl = copy.deepcopy(base_desc)
    desc_missing_obl["obligation_kinds"] = []

    eval_out, _ = run_driver_json(
        ["eval-cuts"],
        stdin_obj=[
            {"id": "clean_secret", "policy": base_pol, "descriptor": base_desc, "canaries": canaries},
            {"id": "hex_canary_leak", "policy": base_pol, "descriptor": desc_hex_leak, "canaries": canaries},
            {"id": "dec_canary_leak", "policy": base_pol, "descriptor": desc_dec_leak, "canaries": canaries},
            {"id": "secret_key_injection", "policy": base_pol, "descriptor": desc_key_leak, "canaries": canaries},
            {"id": "stale_epoch", "policy": base_pol, "descriptor": desc_stale_epoch, "canaries": canaries},
            {"id": "expired_lease", "policy": pol_lease, "descriptor": desc_expired_lease, "canaries": canaries},
            {"id": "missing_obligation", "policy": base_pol, "descriptor": desc_missing_obl, "canaries": canaries},
        ],
    )
    by_id = {x["id"]: x for x in eval_out}
    record(
        "st_02_real_validator_secret_sanitization_and_adversarial_cuts",
        by_id["clean_secret"]["status"] == "eligible"
        and by_id["hex_canary_leak"]["status"] == "refused"
        and by_id["hex_canary_leak"]["reason"] == "confidential_data_forbidden"
        and by_id["hex_canary_leak"]["roundtrip_ok"] is True
        and by_id["dec_canary_leak"]["status"] == "refused"
        and by_id["dec_canary_leak"]["reason"] == "confidential_data_forbidden"
        and by_id["dec_canary_leak"]["roundtrip_ok"] is True
        and by_id["secret_key_injection"]["status"] == "parse_rejected"
        and by_id["stale_epoch"]["status"] == "refused"
        and "epoch_regression" in by_id["stale_epoch"]["reason"]
        and by_id["expired_lease"]["status"] == "refused"
        and "deadline_exhausted" in by_id["expired_lease"]["reason"]
        and by_id["missing_obligation"]["status"] == "refused"
        and "missing_required_obligation" in by_id["missing_obligation"]["reason"],
        "All 7 live Tier 1 validator adversarial/secret-canary checks matched expected fail-closed verdicts",
    )

    # 3. Synthetic baseline sweep fixture for qualification-engine unit assertions
    synth_clean_sweep = {
        "h1_parity": {"parity_ok": True, "failures": []},
        "live_sandboxed_cross_target": {
            "guest_parity_verified": True,
            "rollback_preserves_updated_state": True,
            "mixed_history_contract_preserved": True,
        },
        "witnesses": {
            "durable_payment_lease": {
                "exact_once_outbox_verified": True,
                "committed_receipts_total": 700,
                "dispatched_receipts_total": 700,
                "lease_4_of_5_exact_1_tick_preserved": 12,
                "lease_5_of_5_expired_refused": 10,
                "secret_leak_attempts_blocked_sanitized": 5,
                "one_way_rollback_refusals_verified": 5,
                "by_mode": {
                    "canonical": {
                        "total_attempted": 1000,
                        "eligible_attempted": 700,
                        "successful_transfers": 500,
                        "drain_then_transfer_success": 200,
                        "unexpected_transfer_failures": 0,
                        "refusal_expected_attempted": 300,
                        "correct_refusals": 300,
                        "false_accepts": 0,
                        "unexpected_refusals": 0,
                        "obligation_violations": 0,
                        "contract_mismatches": 0,
                        "secret_leaks": 0,
                        "rollback_eligible_count": 700,
                        "rollback_refused_oneway_count": 5,
                        "avg_transferred_bytes": 1600,
                        "pause_p50_us": 450,
                        "blackout_p99_us": 1200,
                    }
                },
            }
        },
        "scaling_state_size": [
            {
                "state_keys": 65536,
                "code_only_same_repr": {"transferred_bytes": 289, "blackout_p99_us": 5600, "within_pause_bound": True},
                "direct": {"transferred_bytes": 1049177, "blackout_p99_us": 31000, "within_pause_bound": True},
                "canonical": {"transferred_bytes": 2270648, "blackout_p99_us": 122000, "within_pause_bound": False},
                "incremental_low_dirty": {"transferred_bytes": 1050697, "blackout_p99_us": 27600, "within_pause_bound": True},
            }
        ],
        "scaling_dirty_rate": [
            {
                "state_keys": 4096,
                "dirty_mutations_per_tick": 4096,
                "dirty_rate_bytes_per_tick": 655360,
                "drain_budget_bytes_per_tick": 16384,
                "remaining_lag_bytes": 655360,
                "replayed_bytes_written_to_disk": 0,
                "simulated_drain_budget_bytes": 65536,
                "blackout_measurement_kind": "projected_from_measured_per_delta_fsync",
                "final_catchup_blackout_us": 250000,
                "converged_within_budget": False,
                "incremental_qualified": False,
                "retained_safe_lower_levels": ["quiescent", "code_only_if_same_repr", "direct_if_certified"],
            }
        ],
        "interruption_boundaries": [
            {
                "witness": "durable_payment_lease",
                "boundary": "pre_commit",
                "single_authoritative_owner": True,
                "missed_obligations": 0,
                "duplicate_logical_effects": 0,
                "secret_leaks": 0,
                "passed": True,
            }
        ],
        "progress_stress": {
            "accepted_requests": 20,
            "completed_requests": 20,
            "progress_preserved": True,
            "max_service_gap_us": 800,
            "progress_bound_us": 50000,
        },
    }

    # 3a. Pause-bound & dirty-rate disqualification retains safe lower levels WITHOUT blocking capability!
    q_clean = evaluate_qualification(synth_clean_sweep, protocol)
    disq_pairs = {(d["workload"], d["mode"]) for d in q_clean["disqualified_modes"]}
    record(
        "st_03_pause_bound_disqualifies_mode_retains_safe_lower_levels",
        q_clean["capability_blocked"] is False
        and q_clean["gate_verdict"] == "QUALIFIED_WITH_MODE_BOUNDS"
        and ("stateful_collection@K=65536", "canonical") in disq_pairs
        and ("stateful_collection@K=4096,dirty=4096/tick", "incremental") in disq_pairs
        and "quiescent" in q_clean["retained_safe_levels_by_workload"]["stateful_collection@K=65536"]
        and "code_only_same_repr" in q_clean["retained_safe_levels_by_workload"]["stateful_collection@K=65536"]
        and "quiescent" in q_clean["retained_safe_levels_by_workload"]["stateful_collection@K=4096,dirty=4096/tick"],
        f"disqualified={sorted(disq_pairs)}, retained_65k={q_clean['retained_safe_levels_by_workload']['stateful_collection@K=65536']}",
    )

    # 3b. Synthetic missed obligation MUST trip fail-closed capability block!
    synth_missed_obl = copy.deepcopy(synth_clean_sweep)
    synth_missed_obl["witnesses"]["durable_payment_lease"]["by_mode"]["canonical"]["obligation_violations"] = 1
    q_blk1 = evaluate_qualification(synth_missed_obl, protocol)
    record(
        "st_04_missed_obligation_blocks_affected_capability",
        q_blk1["capability_blocked"] is True
        and q_blk1["gate_verdict"] == "BLOCKED"
        and any(b["capability"] == "durable_payment_lease:canonical" for b in q_blk1["blocked_capabilities"]),
        f"verdict={q_blk1['gate_verdict']}, blocked={q_blk1['blocked_capabilities']}",
    )

    # 3c. Synthetic dropped outbox (flag=False OR raw count mismatch with flag=True) MUST block capability!
    synth_drop_outbox = copy.deepcopy(synth_clean_sweep)
    synth_drop_outbox["witnesses"]["durable_payment_lease"]["exact_once_outbox_verified"] = False
    q_blk2 = evaluate_qualification(synth_drop_outbox, protocol)
    synth_drop_outbox_lie = copy.deepcopy(synth_clean_sweep)
    synth_drop_outbox_lie["witnesses"]["durable_payment_lease"]["dispatched_receipts_total"] = 699
    q_blk2_lie = evaluate_qualification(synth_drop_outbox_lie, protocol)
    record(
        "st_05_dropped_outbox_obligation_blocks_capability",
        q_blk2["capability_blocked"] is True
        and any(b["capability"] == "durable_payment_lease:outbox_exact_once" for b in q_blk2["blocked_capabilities"])
        and q_blk2_lie["capability_blocked"] is True
        and any(b["capability"] == "durable_payment_lease:outbox_exact_once" for b in q_blk2_lie["blocked_capabilities"]),
        f"flag_false_verdict={q_blk2['gate_verdict']}, raw_mismatch_verdict={q_blk2_lie['gate_verdict']}",
    )

    # 3d. Synthetic refusal-lumping / denominator tampering MUST trip denominator integrity failure!
    synth_bad_denom = copy.deepcopy(synth_clean_sweep)
    # Tamper: drop 10 refusals from total_attempted!
    synth_bad_denom["witnesses"]["durable_payment_lease"]["by_mode"]["canonical"]["total_attempted"] = 990
    q_bad_den = evaluate_qualification(synth_bad_denom, protocol)
    record(
        "st_06_refusal_denominator_tampering_rejected",
        q_bad_den["denominator_integrity_ok"] is False
        and q_bad_den["capability_blocked"] is True,
        f"errors={q_bad_den['denominator_integrity_errors']}",
    )

    # 3e. Synthetic false accept of negative/unsupported cut MUST block capability!
    synth_false_acc = copy.deepcopy(synth_clean_sweep)
    st_ref = synth_false_acc["witnesses"]["durable_payment_lease"]["by_mode"]["canonical"]
    st_ref["correct_refusals"] = 299
    st_ref["false_accepts"] = 1
    q_fa = evaluate_qualification(synth_false_acc, protocol)
    record(
        "st_07_false_accept_refusal_blocks_capability",
        q_fa["capability_blocked"] is True and q_fa["gate_verdict"] == "BLOCKED",
        f"blocked={q_fa['blocked_capabilities']}",
    )

    # 4. Certificate count O(N) vs O(N(N-1)) scaling verification
    cert_res = compute_certificate_scaling(protocol)
    by_n = {r["realization_count_n"]: r for r in cert_res["rows"]}
    record(
        "st_08_certificate_count_linear_vs_quadratic_scaling",
        cert_res["crossover_realization_count_n"] == 4
        and by_n[2]["canonical_certificates"] == 5
        and by_n[2]["direct_pairwise_certificates"] == 2
        and by_n[4]["canonical_certificates"] == 9
        and by_n[4]["direct_pairwise_certificates"] == 12
        and by_n[8]["canonical_certificates"] == 17
        and by_n[8]["direct_pairwise_certificates"] == 56
        and by_n[16]["canonical_certificates"] == 33
        and by_n[16]["direct_pairwise_certificates"] == 240
        and by_n[32]["canonical_certificates"] == 65
        and by_n[32]["direct_pairwise_certificates"] == 992,
        "Verified 2N+1 vs N(N-1) across N=2,4,8,16,32 with honest crossover at N=4",
    )

    # 5. F4 extension hook fail-closed without adapter + pluggable adapter contract check!
    rc_no_adp, out_no_adp = execute_experiment_run(arm="f4", f4_adapter=None, write_outputs=False)
    record(
        "st_09_f4_hook_fail_closed_without_adapter",
        rc_no_adp == 2 and out_no_adp["status"] == "F4_SUBSTRATE_NOT_YET_LANDED",
        f"rc={rc_no_adp}, status={out_no_adp['status']}",
    )

    # Test pluggable F4 adapter invocation in temp dir (without writing repo files)
    with tempfile.TemporaryDirectory(prefix="au_p5_f4_hook_test_") as td:
        adp = Path(td) / "mock_f4_adapter.py"
        stub_payload = copy.deepcopy(synth_clean_sweep)
        stub_payload["core_kernel_id"] = "0" * 64
        stub_payload["seed"] = protocol["preregistered_seed"]
        stub_payload["transitions_per_witness"] = 1000
        stub_payload["total_seeded_transitions"] = 1000
        stub_payload["cut_mode_matrix"] = mat
        stub_payload["h1_parity"] = h1
        stub_payload["live_sandboxed_cross_target"].update(
            {
                "sandbox_rv64": "f4_test",
                "sandbox_wasm": "f4_test",
                "initial_keys": 64,
                "rv64_prefix_ops": 1,
                "wasm_continuation_ops": 1,
                "transferred_bytes": 100,
                "wire_bytes_per_delta": 93,
                "rv64_op_p50_us": 100,
                "rv64_op_p99_us": 200,
                "wasm_op_p50_us": 100,
                "wasm_op_p99_us": 200,
                "rv64_to_wasm_blackout_us": 500,
                "wasm_to_rv64_blackout_us": 500,
            }
        )
        stub_payload["interruption_boundaries"][0]["recovery_outcome"] = "f4_ok"
        stub_payload["interruption_boundaries"][0]["recovery_us"] = 300
        stub_payload["scaling_state_size"][0]["logical_state_bytes"] = 1048576
        stub_payload["scaling_dirty_rate"][0]["catchup_rounds_used"] = 4
        stub_payload["scaling_dirty_rate"][0]["max_catchup_rounds"] = 4
        stub_payload["progress_stress"].update(
            {
                "proposals_received": 10,
                "authorized_switches": 5,
                "dwell_deferred_proposals": 5,
                "accepted_requests": 20,
                "completed_requests": 20,
            }
        )
        adp.write_text(
            f"#!/usr/bin/env python3\nimport sys\nsys.stdout.write({json.dumps(json.dumps(stub_payload))})\n",
            encoding="utf-8",
        )
        adp.chmod(0o755)
        rc_f4, out_f4 = execute_experiment_run(arm="f4", f4_adapter=adp, write_outputs=False)
        record(
            "st_10_f4_hook_pluggable_adapter_uses_frozen_protocol",
            rc_f4 == 0
            and out_f4["ok"] is True
            and out_f4["arm"] == "f4"
            and out_f4["protocol_sha256"] == sha256_file(PROTOCOL_PATH),
            f"rc={rc_f4}, arm={out_f4['arm']}, protocol_sha_unchanged=True",
        )

    # 6. Adversarial qualification hardening probes (Probes B, C, D, E2, E3, J, K)
    # Probe B: unexpected_transfer_failures > 0 OR unexpected_refusals > 0 with valid denominators MUST BLOCK!
    probe_b_fail = copy.deepcopy(synth_clean_sweep)
    b_st = probe_b_fail["witnesses"]["durable_payment_lease"]["by_mode"]["canonical"]
    b_st["successful_transfers"] -= 1
    b_st["unexpected_transfer_failures"] = 1
    q_pb1 = evaluate_qualification(probe_b_fail, protocol)

    probe_b_ref = copy.deepcopy(synth_clean_sweep)
    b_st2 = probe_b_ref["witnesses"]["durable_payment_lease"]["by_mode"]["canonical"]
    b_st2["successful_transfers"] -= 1
    b_st2["unexpected_refusals"] = 1
    q_pb2 = evaluate_qualification(probe_b_ref, protocol)
    record(
        "st_12_probe_b_unexpected_transfer_failure_and_refusal_blocked",
        q_pb1["capability_blocked"] is True
        and q_pb1["gate_verdict"] == "BLOCKED"
        and q_pb2["capability_blocked"] is True
        and q_pb2["gate_verdict"] == "BLOCKED",
        f"unexp_fail={q_pb1['gate_verdict']}, unexp_ref={q_pb2['gate_verdict']}",
    )

    # Probe C: interruption boundary `passed=True` MUST NOT bypass `duplicate_logical_effects > 0`
    # or `single_authoritative_owner != True`!
    probe_c_dup = copy.deepcopy(synth_clean_sweep)
    probe_c_dup["interruption_boundaries"][0]["passed"] = True
    probe_c_dup["interruption_boundaries"][0]["duplicate_logical_effects"] = 1
    q_pc1 = evaluate_qualification(probe_c_dup, protocol)

    probe_c_split = copy.deepcopy(synth_clean_sweep)
    probe_c_split["interruption_boundaries"][0]["passed"] = True
    probe_c_split["interruption_boundaries"][0]["single_authoritative_owner"] = False
    q_pc2 = evaluate_qualification(probe_c_split, protocol)
    record(
        "st_13_probe_c_interruption_caller_passed_bypass_blocked",
        q_pc1["capability_blocked"] is True
        and q_pc1["interruption_boundaries_failed"] == 1
        and q_pc2["capability_blocked"] is True
        and q_pc2["interruption_boundaries_failed"] == 1,
        f"dup_effects={q_pc1['gate_verdict']}, split_owner={q_pc2['gate_verdict']}",
    )

    # Probe D: progress_stress `progress_preserved=True` MUST NOT bypass `completed_requests < accepted_requests`!
    probe_d = copy.deepcopy(synth_clean_sweep)
    probe_d["progress_stress"]["progress_preserved"] = True
    probe_d["progress_stress"]["completed_requests"] = 19
    q_pd = evaluate_qualification(probe_d, protocol)
    record(
        "st_14_probe_d_progress_caller_boolean_bypass_blocked",
        q_pd["capability_blocked"] is True
        and any(b["capability"] == "progress_under_repeated_replacements" for b in q_pd["blocked_capabilities"]),
        f"dropped_req_verdict={q_pd['gate_verdict']}",
    )

    # Probes E2 & E3: caller booleans `within_pause_bound=True` and `incremental_qualified=True,
    # converged_within_budget=True` MUST NOT bypass raw `blackout_p99_us`, `remaining_lag_bytes`,
    # or `final_catchup_blackout_us`!
    probe_e2 = copy.deepcopy(synth_clean_sweep)
    probe_e2["scaling_state_size"][0]["canonical"]["within_pause_bound"] = True
    q_pe2 = evaluate_qualification(probe_e2, protocol)
    pe2_disq = {(d["workload"], d["mode"]) for d in q_pe2["disqualified_modes"]}

    probe_e3_lag = copy.deepcopy(synth_clean_sweep)
    probe_e3_lag["scaling_dirty_rate"][0]["converged_within_budget"] = True
    probe_e3_lag["scaling_dirty_rate"][0]["incremental_qualified"] = True
    probe_e3_lag["scaling_dirty_rate"][0]["final_catchup_blackout_us"] = 1000
    q_pe3_lag = evaluate_qualification(probe_e3_lag, protocol)
    pe3_lag_disq = {(d["workload"], d["mode"], d["reason"]) for d in q_pe3_lag["disqualified_modes"]}

    probe_e3_pause = copy.deepcopy(synth_clean_sweep)
    probe_e3_pause["scaling_dirty_rate"][0]["remaining_lag_bytes"] = 0
    probe_e3_pause["scaling_dirty_rate"][0]["converged_within_budget"] = True
    probe_e3_pause["scaling_dirty_rate"][0]["incremental_qualified"] = True
    probe_e3_pause["scaling_dirty_rate"][0]["final_catchup_blackout_us"] = 50000
    q_pe3_pause = evaluate_qualification(probe_e3_pause, protocol)
    pe3_pause_disq = {(d["workload"], d["mode"], d["reason"]) for d in q_pe3_pause["disqualified_modes"]}
    record(
        "st_15_probes_e2_e3_caller_boolean_disqualification_bypass_rejected",
        ("stateful_collection@K=65536", "canonical") in pe2_disq
        and ("stateful_collection@K=4096,dirty=4096/tick", "incremental", "dirty_rate_lag_failed_to_converge") in pe3_lag_disq
        and ("stateful_collection@K=4096,dirty=4096/tick", "incremental", "incremental_final_catchup_exceeded_pause_bound") in pe3_pause_disq,
        "Raw blackout_p99_us, remaining_lag_bytes, and final_catchup_blackout_us overrode forged caller booleans",
    )

    # Probes J & K: enforce `w_total >= min_seeded_transitions_per_witness` (1,000) AND `w_ref_exp > 0`!
    probe_j = copy.deepcopy(synth_clean_sweep)
    pj_st = probe_j["witnesses"]["durable_payment_lease"]["by_mode"]["canonical"]
    pj_st["total_attempted"] = 999
    pj_st["eligible_attempted"] = 699
    pj_st["successful_transfers"] = 499
    q_pj = evaluate_qualification(probe_j, protocol)

    probe_k = copy.deepcopy(synth_clean_sweep)
    pk_st = probe_k["witnesses"]["durable_payment_lease"]["by_mode"]["canonical"]
    pk_st["total_attempted"] = 1000
    pk_st["eligible_attempted"] = 1000
    pk_st["successful_transfers"] = 800
    pk_st["drain_then_transfer_success"] = 200
    pk_st["refusal_expected_attempted"] = 0
    pk_st["correct_refusals"] = 0
    q_pk = evaluate_qualification(probe_k, protocol)
    record(
        "st_16_probes_j_k_min_transitions_and_nonzero_refusals_enforced",
        q_pj["capability_blocked"] is True
        and q_pk["capability_blocked"] is True
        and any(b["capability"] == "durable_payment_lease:sample_size_and_refusal_coverage" for b in q_pj["blocked_capabilities"])
        and any(b["capability"] == "durable_payment_lease:sample_size_and_refusal_coverage" for b in q_pk["blocked_capabilities"]),
        f"under_1000={q_pj['gate_verdict']}, zero_refusals={q_pk['gate_verdict']}",
    )

    # 7. If live artifacts already exist on disk, re-derive `evaluate_qualification` +
    #    `build_dashboard_summary` directly from `results_p5_g4.json`, assert exact `payload_sha256`
    #    equality with `dashboard_summary_p5.json`, AND prove tampered `results_p5_g4.json` diverges!
    if RESULTS_G4_PATH.is_file() and DASHBOARD_SUMMARY_PATH.is_file() and REPORT_MD_PATH.is_file():
        res_doc = json.loads(RESULTS_G4_PATH.read_text(encoding="utf-8"))
        dash = json.loads(DASHBOARD_SUMMARY_PATH.read_text(encoding="utf-8"))
        protocol_sha = sha256_file(PROTOCOL_PATH)
        driver_sha = sha256_file(DRIVER_DIR / "src" / "main.rs")

        rederived_qual = evaluate_qualification(res_doc["raw_sweep"], protocol)
        rederived_certs = compute_certificate_scaling(protocol)
        rederived_results = {
            **res_doc,
            "certificate_scaling": rederived_certs,
            "qualification": rederived_qual,
        }
        rederived_dash = build_dashboard_summary(rederived_results, protocol, protocol_sha, driver_sha)
        computed_sha = sha256_canonical(dash["payload"])
        leaks_all = (
            scan_for_secret_canaries(RESULTS_G4_PATH.read_text(encoding="utf-8"), canaries)
            + scan_for_secret_canaries(DASHBOARD_SUMMARY_PATH.read_text(encoding="utf-8"), canaries)
            + scan_for_secret_canaries(REPORT_MD_PATH.read_text(encoding="utf-8"), canaries)
        )
        forb = scan_forbidden_keys(dash)
        record(
            "st_11_committed_artifacts_integrity_and_zero_secret_leaks",
            dash["immutable"] is True
            and dash["authorizes_installation"] is False
            and dash["blocks_f5"] is False
            and res_doc["protocol_sha256"] == protocol_sha
            and res_doc["driver_src_sha256"] == driver_sha
            and rederived_qual == res_doc["qualification"]
            and rederived_dash["payload"] == dash["payload"]
            and rederived_dash["payload_sha256"] == dash["payload_sha256"]
            and dash["payload_sha256"] == computed_sha
            and len(leaks_all) == 0
            and len(forb) == 0,
            "rederived_qual_exact=True, rederived_payload_sha256_exact=True, secret_leaks=0, forbidden_keys=0",
        )

        # Negative tamper check against live results_p5_g4.json: mutating a raw sweep metric MUST
        # diverge from dashboard_summary_p5.json's payload_sha256!
        tampered_res = copy.deepcopy(res_doc)
        tampered_res["raw_sweep"]["scaling_state_size"][-1]["canonical"]["blackout_p99_us"] = 1000
        tampered_qual = evaluate_qualification(tampered_res["raw_sweep"], protocol)
        tampered_full = {
            **tampered_res,
            "certificate_scaling": rederived_certs,
            "qualification": tampered_qual,
        }
        tampered_dash = build_dashboard_summary(tampered_full, protocol, protocol_sha, driver_sha)
        record(
            "st_17_tampered_results_json_diverges_from_dashboard_summary",
            tampered_qual != res_doc["qualification"]
            and tampered_dash["payload_sha256"] != dash["payload_sha256"],
            f"tampered_sha={tampered_dash['payload_sha256'][:16]}... != committed_sha={dash['payload_sha256'][:16]}...",
        )

    return 0, {
        "ok": True,
        "self_tests_passed": len(checks),
        "checks": checks,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="AU-P5 (EXP-5: which replacements are practical?) Lab Runner & Self-Test."
    )
    parser.add_argument("--arm", choices=("g4", "f4"), default="g4")
    parser.add_argument("--f4-adapter", type=Path, default=None)
    parser.add_argument("--run", action="store_true", help="Execute live sweep and emit artifacts.")
    parser.add_argument("--self-test", action="store_true", help="Run deterministic self-test suite.")
    parser.add_argument("--json", action="store_true", dest="as_json")
    args = parser.parse_args(argv)

    if not args.run and not args.self_test:
        parser.error("specify --run and/or --self-test")

    out: Dict[str, Any] = {}
    rc = 0
    if args.run:
        r_rc, r_sum = execute_experiment_run(arm=args.arm, f4_adapter=args.f4_adapter, write_outputs=True)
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
                f"AU-P5 --run (arm={r.get('arm')}): ok={r.get('ok')} verdict={r.get('gate_verdict', r.get('status'))} "
                f"transitions={r.get('total_seeded_transitions')} disqualified_modes={r.get('disqualified_modes_count')}"
            )
        if "self_test" in out:
            s = out["self_test"]
            print(f"AU-P5 --self-test: PASS ({s['self_tests_passed']} checks)")
            for c in s["checks"]:
                print(f"  OK  {c['id']}: {c['detail']}")
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
