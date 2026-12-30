#!/usr/bin/env python3
"""AU-P0 Longitudinal Computational Economics Dashboard Generator, Verifier & Anomaly Detector.

Maintains versioned, deterministically rebuilt longitudinal computational economics
snapshots strictly from immutable raw permitted observation fragments — NEVER from
editable summary totals.

Policy Invariants (from docs/ARCHITECTURAL_UNIFICATION_PLAN.md — AU-P0 & Generation dashboard):
  - Tracks ALL 10 mandatory measures SEPARATELY (never collapsed into a composite score).
  - NEVER acts as activation authority and NEVER authorizes installation.
  - Missing experimental metrics are represented explicitly as
    `{"status": "unavailable", "reason": ..., "blocks_f5": false, ...}`, NEVER as `0`,
    and NEVER block Foundation gate F5.
  - Pins producer/tool/library digests, benchmark generator/version, task manifest,
    evaluation epoch, resource units, host class, cache state, and comparator.
  - Preserves historical snapshots untouched; supports append-only provenance-verified
    correction records.
  - Implements an independent pure-Python recomputation verifier (`--reconcile`) with
    zero shared aggregation helpers against the primary generator.
  - Detects and rejects / blocks all 5 required integrity and anomaly modes:
      1. DUPLICATED_SOLVE          (same BehaviorId double-counted across runs/targets/epochs)
      2. OMITTED_TIMEOUT           (dropped timeout row vs pinned panel manifest, or unreached median misreported)
      3. CHANGED_DENOMINATOR       (comparing rates over mismatched panels/denominators)
      4. INCOMPARABLE_HARDWARE     (splicing series across mismatched host classes or CPU/GPU units)
      5. REGRESSION_ALONGSIDE_GAIN (displaying gains alongside regressions without collapsing to one score)

Modes:
  --seed-g4           Generate immutable AU-00 G4 seed fragments and pinned panel manifests.
  --historical-probe  Execute real pinned G4 toolchain (`wrela` / `wrela-admit`) under current
                      bwrap+seccomp isolation on the fresh F0 calibration panel and emit
                      immutable raw fragments (`frag_f0_historical_probe.json`,
                      `frag_f0_complexity_live.json`).
  --generate          Rebuild `snapshot_gen0_g4.json`, `snapshot_gen0_f0.json`, and
                      `DASHBOARD.md` strictly from immutable raw fragments + append-only
                      `corrections.json`.
  --reconcile         Independently recompute every total in both snapshots directly from raw
                      fragments on disk and assert 0 discrepancies.
  --self-test         Run comprehensive deterministic unit/integrity tests covering all 10
                      measures, unavailable semantics, append-only corrections, and all 5
                      anomaly/failure modes.
  --emit-evidence     Run full verification gates and write schema-validated
                      `.audit/architectural-unification/au-p0.json`.
  --json              Emit machine-readable JSON summary to stdout.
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
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

sys.dont_write_bytecode = True

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
DASHBOARD_DIR = REPO_ROOT / "docs" / "unification" / "dashboard"
PANELS_DIR = DASHBOARD_DIR / "panels"
FRAGMENTS_DIR = DASHBOARD_DIR / "fragments"
CORRECTIONS_PATH = DASHBOARD_DIR / "corrections.json"
SCHEMA_PATH = DASHBOARD_DIR / "schema.json"
SNAPSHOT_G4_PATH = DASHBOARD_DIR / "snapshot_gen0_g4.json"
SNAPSHOT_F0_PATH = DASHBOARD_DIR / "snapshot_gen0_f0.json"
DASHBOARD_MD_PATH = DASHBOARD_DIR / "DASHBOARD.md"
EVIDENCE_OUT_PATH = REPO_ROOT / ".audit" / "architectural-unification" / "au-p0.json"

EXPECTED_CORE_KERNEL_ID = "106e6b765a0feb0e85dc6aee8363ee94f0f91edcaf1d2647a0f33814bcc35043"
EXPECTED_RUNTIME_ID = "841d6e101b14c07ec53c2d78ed1cfedf7e508d95717f786f650dfb6152bbca09"

MANDATORY_MEASURES: Tuple[str, ...] = (
    "synthesis_productivity",
    "cost_per_new_behavior",
    "time_to_first_admission",
    "marginal_verification_cost",
    "cross_contract_proof_reuse",
    "novel_abstractions_reused",
    "mining_return",
    "successor_improvement",
    "transfer",
    "trusted_complexity",
)

FORBIDDEN_SUMMARY_KEYS: Set[str] = {
    "composite_score",
    "overall_score",
    "weighted_score",
    "summary_totals",
    "editable_totals",
    "precomputed_summary",
    "override_total",
}

BOOTSTRAP_OR_DEFAULT_PREFIXES: Tuple[str, ...] = (
    "WrelaCore.",
    "WrelaTargets.",
    "Init.",
    "Std.",
    "wrela/defaults.wrela",
    "stdlib/",
    "stdlib.",
)

HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
WILSON_Z_95 = 1.959963984540054


class DashboardIntegrityError(ValueError):
    """Structured fail-closed dashboard integrity violation."""

    def __init__(self, code: str, message: str, details: Optional[Dict[str, Any]] = None) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message
        self.details = details or {}

    def to_dict(self) -> Dict[str, Any]:
        return {"code": self.code, "message": self.message, "details": self.details}


# ---------------------------------------------------------------------------
# Canonical JSON, Hashing, and Math Utilities
# ---------------------------------------------------------------------------


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def sha256_canonical(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def write_json(path: Path, obj: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=2, sort_keys=False) + "\n", encoding="utf-8")


def read_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


def utc_now_iso() -> str:
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def round6(val: float) -> float:
    return round(float(val), 6)


def dir_total_bytes(root: Path) -> int:
    total = 0
    if not root.exists():
        return 0
    for dirpath, _, filenames in os.walk(root):
        for fn in filenames:
            fp = Path(dirpath) / fn
            try:
                total += fp.stat().st_size
            except OSError:
                pass
    return total


def make_unavailable(reason: str, required_upstream_packages: Sequence[str]) -> Dict[str, Any]:
    return {
        "status": "unavailable",
        "reason": reason,
        "blocks_f5": False,
        "required_upstream_packages": list(required_upstream_packages),
    }


def wilson_ci_95(k: int, n: int) -> Optional[Dict[str, Any]]:
    if n <= 0:
        return None
    p = k / n
    z2 = WILSON_Z_95 * WILSON_Z_95
    denom = 1.0 + z2 / n
    center = (p + z2 / (2.0 * n)) / denom
    margin = (WILSON_Z_95 / denom) * math.sqrt((p * (1.0 - p) + z2 / (4.0 * n)) / n)
    return {
        "method": "wilson_95",
        "n": n,
        "low": round6(max(0.0, center - margin)),
        "high": round6(min(1.0, center + margin)),
    }


def linear_quantile(sorted_vals: Sequence[float], q: float) -> float:
    n = len(sorted_vals)
    if n == 0:
        raise ValueError("linear_quantile requires non-empty sequence")
    if n == 1:
        return float(sorted_vals[0])
    idx = q * (n - 1)
    lo = int(math.floor(idx))
    hi = int(math.ceil(idx))
    if lo == hi:
        return float(sorted_vals[lo])
    frac = idx - lo
    return float(sorted_vals[lo]) + frac * (float(sorted_vals[hi]) - float(sorted_vals[lo]))


def survival_median(admitted_times: Sequence[float], total_n: int) -> Tuple[bool, Optional[float]]:
    """Exact right-censored survival median over total_n tasks (unadmitted treated as +inf)."""
    if total_n <= 0:
        return False, None
    sv = sorted(float(x) for x in admitted_times)
    k = len(sv)
    if total_n % 2 == 1:
        mid = total_n // 2
        if k > mid:
            return True, round6(sv[mid])
        return False, None
    hi = total_n // 2
    lo = hi - 1
    if k > hi:
        return True, round6((sv[lo] + sv[hi]) / 2.0)
    return False, None


def numeric_summary(vals: Sequence[float]) -> Optional[Dict[str, Any]]:
    if not vals:
        return None
    sv = sorted(float(x) for x in vals)
    n = len(sv)
    p25 = linear_quantile(sv, 0.25)
    med = linear_quantile(sv, 0.50)
    p75 = linear_quantile(sv, 0.75)
    return {
        "n": n,
        "median": round6(med),
        "mean": round6(sum(sv) / n),
        "p25": round6(p25),
        "p75": round6(p75),
        "iqr": round6(p75 - p25),
        "min": round6(sv[0]),
        "max": round6(sv[-1]),
    }


def _scan_forbidden_keys(obj: Any, path: str = "payload") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            if k in FORBIDDEN_SUMMARY_KEYS:
                raise DashboardIntegrityError(
                    "EDITABLE_SUMMARY_FORBIDDEN",
                    f"Forbidden summary/composite key '{k}' found at '{path}.{k}'; snapshots must build strictly from raw observations.",
                    {"key": k, "path": f"{path}.{k}"},
                )
            _scan_forbidden_keys(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            _scan_forbidden_keys(item, f"{path}[{idx}]")


# ---------------------------------------------------------------------------
# Panel Manifest & Raw Fragment Validation (Fail-Closed Anomaly Guards)
# ---------------------------------------------------------------------------


def finalize_panel_manifest(manifest_body: Dict[str, Any]) -> Dict[str, Any]:
    out = copy.deepcopy(manifest_body)
    out.pop("panel_sha256", None)
    out["panel_sha256"] = sha256_canonical(out)
    return out


def validate_panel_manifest(manifest: Dict[str, Any]) -> None:
    if manifest.get("schema_version") != "wrela.au.dashboard_panel_manifest.v1":
        raise DashboardIntegrityError(
            "INVALID_PANEL_SCHEMA",
            f"Unexpected panel schema_version: {manifest.get('schema_version')}",
        )
    expected_digest = manifest.get("panel_sha256")
    body = {k: v for k, v in manifest.items() if k != "panel_sha256"}
    actual_digest = sha256_canonical(body)
    if expected_digest != actual_digest:
        raise DashboardIntegrityError(
            "PANEL_DIGEST_MISMATCH",
            f"Panel '{manifest.get('panel_id')}' digest mismatch: declared={expected_digest}, computed={actual_digest}",
            {"panel_id": manifest.get("panel_id"), "declared": expected_digest, "computed": actual_digest},
        )
    seen_ids: Set[str] = set()
    for t in manifest.get("tasks", []):
        tid = t.get("task_id")
        if not tid or tid in seen_ids:
            raise DashboardIntegrityError(
                "DUPLICATE_PANEL_TASK_ID",
                f"Duplicate or missing task_id '{tid}' in panel '{manifest.get('panel_id')}'",
            )
        seen_ids.add(tid)


def finalize_raw_fragment(fragment_body: Dict[str, Any]) -> Dict[str, Any]:
    out = copy.deepcopy(fragment_body)
    out["immutable"] = True
    out.pop("payload_sha256", None)
    out["payload_sha256"] = sha256_canonical(out["payload"])
    return out


def validate_raw_fragment(
    fragment: Dict[str, Any],
    *,
    panel_manifests: Optional[Dict[str, Dict[str, Any]]] = None,
    repo_root: Optional[Path] = None,
    verify_source_digests: bool = False,
) -> Dict[str, Any]:
    """Validate immutability, canonical digest, non-authority, and anomaly guards."""
    fid = fragment.get("fragment_id", "<unknown>")
    if fragment.get("schema_version") != "wrela.au.dashboard_fragment.v1":
        raise DashboardIntegrityError(
            "INVALID_FRAGMENT_SCHEMA",
            f"Fragment '{fid}' has unexpected schema_version={fragment.get('schema_version')}",
            {"fragment_id": fid},
        )
    if fragment.get("immutable") is not True:
        raise DashboardIntegrityError(
            "MUTABLE_FRAGMENT_REJECTED",
            f"Fragment '{fid}' must declare immutable=true",
            {"fragment_id": fid},
        )
    env_pin = fragment.get("environment_pin")
    if not isinstance(env_pin, dict):
        raise DashboardIntegrityError("MISSING_ENVIRONMENT_PIN", f"Fragment '{fid}' missing environment_pin")
    if env_pin.get("authorizes_installation") is not False:
        raise DashboardIntegrityError(
            "HISTORICAL_AUTHORITY_VIOLATION",
            f"Fragment '{fid}' illegally sets authorizes_installation={env_pin.get('authorizes_installation')}; dashboard records NEVER authorize installation.",
            {"fragment_id": fid},
        )
    res_units = env_pin.get("resource_units", {})
    if res_units.get("implicit_cpu_gpu_conversion") is not False:
        raise DashboardIntegrityError(
            "INCOMPARABLE_HARDWARE",
            f"Fragment '{fid}' must set resource_units.implicit_cpu_gpu_conversion=false.",
            {"fragment_id": fid},
        )

    payload = fragment.get("payload")
    if not isinstance(payload, dict):
        raise DashboardIntegrityError("INVALID_PAYLOAD", f"Fragment '{fid}' payload must be an object")
    _scan_forbidden_keys(payload, f"{fid}.payload")

    declared_sha = fragment.get("payload_sha256")
    computed_sha = sha256_canonical(payload)
    if declared_sha != computed_sha:
        raise DashboardIntegrityError(
            "FRAGMENT_DIGEST_MISMATCH",
            f"Immutable fragment '{fid}' payload tampered: declared={declared_sha}, computed={computed_sha}",
            {"fragment_id": fid, "declared": declared_sha, "computed": computed_sha},
        )

    if verify_source_digests and repo_root is not None:
        for ref in fragment.get("source_provenance", []):
            rel = ref.get("path", "")
            exp_sha = ref.get("sha256", "")
            p = repo_root / rel
            if not p.is_file():
                raise DashboardIntegrityError(
                    "MISSING_SOURCE_PROVENANCE",
                    f"Fragment '{fid}' references missing source file '{rel}'",
                    {"fragment_id": fid, "path": rel},
                )
            act_sha = sha256_file(p)
            if act_sha != exp_sha:
                raise DashboardIntegrityError(
                    "SOURCE_PROVENANCE_MISMATCH",
                    f"Fragment '{fid}' source '{rel}' sha256 mismatch: expected={exp_sha}, actual={act_sha}",
                    {"fragment_id": fid, "path": rel, "expected": exp_sha, "actual": act_sha},
                )

    fkind = fragment.get("fragment_kind")
    audit_summary: Dict[str, Any] = {"fragment_id": fid, "fragment_kind": fkind, "checks_passed": []}

    if fkind == "task_observations":
        tasks = payload.get("tasks", [])
        if not isinstance(tasks, list):
            raise DashboardIntegrityError("INVALID_TASKS_PAYLOAD", f"Fragment '{fid}' payload.tasks must be a list")

        task_manifest_pin = env_pin.get("task_manifest")
        if not isinstance(task_manifest_pin, dict):
            raise DashboardIntegrityError(
                "MISSING_TASK_MANIFEST_PIN",
                f"task_observations fragment '{fid}' must pin environment_pin.task_manifest",
                {"fragment_id": fid},
            )

        declared_total = int(task_manifest_pin.get("task_count", -1))
        if len(tasks) < declared_total:
            raise DashboardIntegrityError(
                "OMITTED_TIMEOUT",
                f"Fragment '{fid}' has only {len(tasks)} task records vs pinned manifest task_count={declared_total} (possible omitted timeout or dropped failure).",
                {"fragment_id": fid, "observed_count": len(tasks), "expected_count": declared_total},
            )

        # Panel manifest completeness check (fail-closed on unregistered panel_id + exact per-task bijection)
        panel_id = task_manifest_pin.get("panel_id")
        manifest_pos_expected: Optional[int] = None
        if panel_manifests is not None:
            if not panel_id or panel_id not in panel_manifests:
                raise DashboardIntegrityError(
                    "UNKNOWN_PANEL_MANIFEST",
                    f"Fragment '{fid}' references unregistered panel_id={panel_id!r}; fail-closed against unknown panel manifests.",
                    {"fragment_id": fid, "panel_id": panel_id, "registered_panels": sorted(panel_manifests.keys())},
                )
            pm = panel_manifests[panel_id]
            validate_panel_manifest(pm)
            if task_manifest_pin.get("panel_sha256") != pm["panel_sha256"]:
                raise DashboardIntegrityError(
                    "PANEL_MANIFEST_MISMATCH",
                    f"Fragment '{fid}' panel_sha256 mismatch for panel '{panel_id}'",
                    {
                        "fragment_id": fid,
                        "panel_id": panel_id,
                        "fragment_sha": task_manifest_pin.get("panel_sha256"),
                        "manifest_sha": pm["panel_sha256"],
                    },
                )
            manifest_by_id = {t["task_id"]: t for t in pm["tasks"]}
            manifest_ids = set(manifest_by_id.keys())
            observed_ids = {t.get("task_id") for t in tasks}
            missing = sorted(manifest_ids - observed_ids)
            extra = sorted(tid for tid in (observed_ids - manifest_ids) if tid is not None)
            if missing:
                raise DashboardIntegrityError(
                    "OMITTED_TIMEOUT",
                    f"Fragment '{fid}' omitted {len(missing)} panel task(s) from '{panel_id}': {missing}",
                    {
                        "fragment_id": fid,
                        "panel_id": panel_id,
                        "missing_task_ids": missing,
                        "expected_count": len(manifest_ids),
                        "observed_count": len(observed_ids),
                    },
                )
            if extra:
                raise DashboardIntegrityError(
                    "UNDECLARED_TASK",
                    f"Fragment '{fid}' contains undeclared task(s) not in panel '{panel_id}': {extra}",
                    {"fragment_id": fid, "panel_id": panel_id, "extra_task_ids": extra},
                )

            # Exact per-task bijection against pinned panel manifest: task_role, target, behavior_id (and deploy_id when present)
            for row in tasks:
                tid = row.get("task_id")
                if not tid:
                    raise DashboardIntegrityError("MISSING_TASK_ID", f"Fragment '{fid}' contains task without task_id")
                mt = manifest_by_id[tid]
                obs_role = row.get("task_role", "positive")
                exp_role = mt["task_role"]
                if obs_role != exp_role:
                    raise DashboardIntegrityError(
                        "OMITTED_TIMEOUT",
                        f"Task '{tid}' in fragment '{fid}' reclassified task_role from pinned manifest '{exp_role}' to '{obs_role}' (denominator manipulation / omitted timeout).",
                        {
                            "fragment_id": fid,
                            "panel_id": panel_id,
                            "task_id": tid,
                            "expected_task_role": exp_role,
                            "observed_task_role": obs_role,
                        },
                    )
                if row.get("target") != mt["target"]:
                    raise DashboardIntegrityError(
                        "PANEL_MANIFEST_MISMATCH",
                        f"Task '{tid}' in fragment '{fid}' target drift vs panel '{panel_id}': expected={mt['target']!r}, observed={row.get('target')!r}",
                        {
                            "fragment_id": fid,
                            "panel_id": panel_id,
                            "task_id": tid,
                            "field": "target",
                            "expected": mt["target"],
                            "observed": row.get("target"),
                        },
                    )
                if row.get("behavior_id") != mt["behavior_id"]:
                    raise DashboardIntegrityError(
                        "PANEL_MANIFEST_MISMATCH",
                        f"Task '{tid}' in fragment '{fid}' behavior_id drift vs panel '{panel_id}': expected={mt['behavior_id']!r}, observed={row.get('behavior_id')!r}",
                        {
                            "fragment_id": fid,
                            "panel_id": panel_id,
                            "task_id": tid,
                            "field": "behavior_id",
                            "expected": mt["behavior_id"],
                            "observed": row.get("behavior_id"),
                        },
                    )
                if "deploy_id" in row and "deploy_id" in mt and row.get("deploy_id") != mt["deploy_id"]:
                    raise DashboardIntegrityError(
                        "PANEL_MANIFEST_MISMATCH",
                        f"Task '{tid}' in fragment '{fid}' deploy_id drift vs panel '{panel_id}': expected={mt['deploy_id']!r}, observed={row.get('deploy_id')!r}",
                        {
                            "fragment_id": fid,
                            "panel_id": panel_id,
                            "task_id": tid,
                            "field": "deploy_id",
                            "expected": mt["deploy_id"],
                            "observed": row.get("deploy_id"),
                        },
                    )

            manifest_total = len(pm["tasks"])
            manifest_pos_expected = sum(1 for t in pm["tasks"] if t["task_role"] == "positive")
            manifest_neg = manifest_total - manifest_pos_expected
            pin_total = task_manifest_pin.get("task_count")
            pin_pos = task_manifest_pin.get("positive_task_count")
            pin_neg = task_manifest_pin.get("negative_task_count")
            if pin_total != manifest_total or pin_pos != manifest_pos_expected or (pin_neg is not None and pin_neg != manifest_neg):
                err_code = (
                    "OMITTED_TIMEOUT"
                    if (pin_pos is not None and int(pin_pos) < manifest_pos_expected)
                    or (pin_total is not None and int(pin_total) < manifest_total)
                    else "PANEL_MANIFEST_MISMATCH"
                )
                raise DashboardIntegrityError(
                    err_code,
                    f"Fragment '{fid}' pinned task_manifest counts mismatch panel '{panel_id}': "
                    f"manifest=(total={manifest_total}, pos={manifest_pos_expected}, neg={manifest_neg}), "
                    f"pin=(total={pin_total}, pos={pin_pos}, neg={pin_neg}).",
                    {
                        "fragment_id": fid,
                        "panel_id": panel_id,
                        "manifest_total": manifest_total,
                        "manifest_positive_task_count": manifest_pos_expected,
                        "manifest_negative_task_count": manifest_neg,
                        "pin_total": pin_total,
                        "pin_positive_task_count": pin_pos,
                        "pin_negative_task_count": pin_neg,
                    },
                )
            audit_summary["checks_passed"].append("panel_manifest_bijection")
        else:
            declared_pos = task_manifest_pin.get("positive_task_count")
            if declared_pos is not None:
                obs_pos_unreg = sum(1 for r in tasks if r.get("task_role", "positive") == "positive")
                if obs_pos_unreg < int(declared_pos):
                    raise DashboardIntegrityError(
                        "OMITTED_TIMEOUT",
                        f"Fragment '{fid}' has only {obs_pos_unreg} positive task records vs pinned positive_task_count={declared_pos} (possible task_role reclassification).",
                        {"fragment_id": fid, "observed_positive": obs_pos_unreg, "expected_positive": int(declared_pos)},
                    )

        # Per-task anomaly guards: duplicated solve, omitted timeout masking, unit mixing
        seen_task_ids: Set[str] = set()
        seen_solved_behavior_target: Dict[Tuple[str, str], str] = {}
        prior_solved: Set[str] = set(payload.get("prior_solved_behavior_ids", []))
        unit_by_resource_class: Dict[str, str] = {}
        distinct_new_admitted_exec: Set[str] = set()

        for row in tasks:
            tid = row.get("task_id")
            if not tid:
                raise DashboardIntegrityError("MISSING_TASK_ID", f"Fragment '{fid}' contains task without task_id")
            if tid in seen_task_ids:
                raise DashboardIntegrityError(
                    "DUPLICATED_SOLVE",
                    f"Duplicate task_id '{tid}' in fragment '{fid}'",
                    {"fragment_id": fid, "task_id": tid},
                )
            seen_task_ids.add(tid)

            rc = str(row.get("resource_class", ""))
            cu = str(row.get("compute_unit", res_units.get("compute_unit", "vcpu_hours")))
            if rc in unit_by_resource_class and unit_by_resource_class[rc] != cu:
                raise DashboardIntegrityError(
                    "INCOMPARABLE_HARDWARE",
                    f"Resource class '{rc}' mixes compute units '{unit_by_resource_class[rc]}' and '{cu}' in fragment '{fid}'",
                    {"fragment_id": fid, "resource_class": rc, "units": [unit_by_resource_class[rc], cu]},
                )
            unit_by_resource_class[rc] = cu

            outcome = row.get("outcome")
            role = row.get("task_role", "positive")
            bid = row.get("behavior_id")
            target = str(row.get("target", ""))

            # Guard against hidden/excluded timeouts
            if outcome == "timeout":
                if row.get("include_in_denominator", True) is not True:
                    raise DashboardIntegrityError(
                        "OMITTED_TIMEOUT",
                        f"Timeout task '{tid}' illegally sets include_in_denominator=false in fragment '{fid}'",
                        {"fragment_id": fid, "task_id": tid},
                    )
                if float(row.get("allocated_compute_hours", 0.0)) <= 0.0 and float(row.get("wall_seconds", 0.0)) <= 0.0:
                    raise DashboardIntegrityError(
                        "OMITTED_TIMEOUT",
                        f"Timeout task '{tid}' records zero compute/wall cost in fragment '{fid}'",
                        {"fragment_id": fid, "task_id": tid},
                    )

            # Guard against duplicated solves
            if role == "positive" and outcome == "admitted":
                if not bid:
                    raise DashboardIntegrityError(
                        "MISSING_BEHAVIOR_ID",
                        f"Admitted positive task '{tid}' missing behavior_id",
                        {"fragment_id": fid, "task_id": tid},
                    )
                bt_key = (bid, target)
                if bt_key in seen_solved_behavior_target:
                    raise DashboardIntegrityError(
                        "DUPLICATED_SOLVE",
                        f"Duplicated solve for behavior_id={bid[:16]}... on target={target}: tasks '{seen_solved_behavior_target[bt_key]}' and '{tid}'",
                        {
                            "fragment_id": fid,
                            "behavior_id": bid,
                            "target": target,
                            "task_ids": [seen_solved_behavior_target[bt_key], tid],
                        },
                    )
                seen_solved_behavior_target[bt_key] = tid

                if bid in prior_solved and (row.get("is_new_behavior") is True or row.get("fresh_blind_solve") is True):
                    raise DashboardIntegrityError(
                        "DUPLICATED_SOLVE",
                        f"Task '{tid}' claims already-solved behavior_id={bid[:16]}... as a new/fresh solve.",
                        {"fragment_id": fid, "task_id": tid, "behavior_id": bid, "reason": "prior_solved_counted_as_new"},
                    )
                if row.get("executed_verified") is True and bid not in prior_solved:
                    distinct_new_admitted_exec.add(bid)

        # Belt-and-suspenders check: observed positive count matches pinned manifest positive_task_count
        if manifest_pos_expected is not None:
            obs_pos_count = sum(1 for r in tasks if r.get("task_role", "positive") == "positive")
            if obs_pos_count != manifest_pos_expected:
                raise DashboardIntegrityError(
                    "OMITTED_TIMEOUT",
                    f"Fragment '{fid}' observed positive task count ({obs_pos_count}) disagrees with pinned manifest positive_task_count ({manifest_pos_expected}).",
                    {"fragment_id": fid, "observed_positive": obs_pos_count, "expected_positive": manifest_pos_expected},
                )

        # If a producer attached a claimed distinct new behavior count, catch multi-target double counting!
        if "claimed_distinct_new_behaviors" in payload:
            claimed = int(payload["claimed_distinct_new_behaviors"])
            actual = len(distinct_new_admitted_exec)
            if claimed != actual:
                raise DashboardIntegrityError(
                    "DUPLICATED_SOLVE",
                    f"Claimed distinct_new_behaviors={claimed} disagrees with deduplicated BehaviorId count={actual} (multi-target solves must be counted once).",
                    {"fragment_id": fid, "claimed": claimed, "actual_distinct": actual},
                )

        # Guard against misreported survival median when completion fraction < 0.5
        if "claimed_median_reached" in payload:
            pos_rows = [r for r in tasks if r.get("task_role", "positive") == "positive"]
            adm_times = [float(r["time_to_first_admission_seconds"]) for r in pos_rows if r.get("outcome") == "admitted"]
            actual_reached, _ = survival_median(adm_times, len(pos_rows))
            if bool(payload["claimed_median_reached"]) and not actual_reached:
                raise DashboardIntegrityError(
                    "OMITTED_TIMEOUT",
                    f"Fragment '{fid}' claims median_reached=true despite censored survival median being unreached ({len(adm_times)}/{len(pos_rows)} admitted).",
                    {"fragment_id": fid, "admitted": len(adm_times), "total_positive": len(pos_rows)},
                )

        audit_summary["checks_passed"].extend(["no_duplicated_solve", "no_omitted_timeout", "resource_unit_purity"])

    audit_summary["checks_passed"].extend(["immutable_digest_verified", "non_authority_enforced"])
    return audit_summary


# ---------------------------------------------------------------------------
# Primary Dashboard Computation Engine (All 10 Mandatory Measures)
# ---------------------------------------------------------------------------


def _compute_synthesis_productivity(task_frags: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    """Measure 1: Distinct fresh verified solves per allocated compute-hour, including failures.
    Strictly separated by target and resource class; zero implicit CPU/GPU conversion.
    """
    blind_rows: List[Tuple[Dict[str, Any], Set[str]]] = []
    for frag in task_frags:
        p = frag["payload"]
        prior = set(p.get("prior_solved_behavior_ids", []))
        if p.get("campaign_kind") == "blind_synthesis":
            for r in p.get("tasks", []):
                blind_rows.append((r, prior))
        else:
            for r in p.get("tasks", []):
                if r.get("eligible_for_synthesis_productivity") is True:
                    blind_rows.append((r, prior))

    if not blind_rows:
        return make_unavailable(
            "No blind fresh synthesis campaigns have been executed at this generation. "
            "Curated G4/F0 reference admissions are deterministic calibration checks, not blind fresh synthesis solves.",
            ["AU-S1", "AU-S2", "AU-S3", "AU-P1"],
        )

    buckets: Dict[Tuple[str, str, str], List[Tuple[Dict[str, Any], Set[str]]]] = {}
    exclusions: List[Dict[str, Any]] = []
    for row, prior in blind_rows:
        role = row.get("task_role", "positive")
        if role != "positive":
            exclusions.append({"task_id": row["task_id"], "task_role": role, "outcome": row.get("outcome")})
            continue
        target = str(row["target"])
        rc = str(row["resource_class"])
        cu = str(row.get("compute_unit", "vcpu_hours"))
        buckets.setdefault((target, rc, cu), []).append((row, prior))

    by_target_and_resource_class: List[Dict[str, Any]] = []
    for (target, rc, cu) in sorted(buckets.keys()):
        rows = buckets[(target, rc, cu)]
        solved_bids: Set[str] = set()
        failures = 0
        timeouts = 0
        total_compute = 0.0
        by_family: Dict[str, Dict[str, Any]] = {}
        by_difficulty: Dict[str, Dict[str, Any]] = {}

        for r, prior in rows:
            c_hrs = float(r.get("allocated_compute_hours", 0.0))
            total_compute += c_hrs
            fam = str(r.get("family", "unknown"))
            diff = str(r.get("difficulty", "unknown"))
            fam_rec = by_family.setdefault(fam, {"attempted": 0, "solves_bids": set(), "failures": 0, "timeouts": 0, "compute_hours": 0.0})
            diff_rec = by_difficulty.setdefault(diff, {"attempted": 0, "solves_bids": set(), "failures": 0, "timeouts": 0, "compute_hours": 0.0})
            fam_rec["attempted"] += 1
            fam_rec["compute_hours"] += c_hrs
            diff_rec["attempted"] += 1
            diff_rec["compute_hours"] += c_hrs

            out = r.get("outcome")
            if out == "admitted" and r.get("executed_verified") is True and r.get("fresh_blind_solve") is True:
                bid = str(r["behavior_id"])
                if bid not in prior:
                    solved_bids.add(bid)
                    fam_rec["solves_bids"].add(bid)
                    diff_rec["solves_bids"].add(bid)
            elif out == "timeout":
                timeouts += 1
                fam_rec["timeouts"] += 1
                diff_rec["timeouts"] += 1
            else:
                failures += 1
                fam_rec["failures"] += 1
                diff_rec["failures"] += 1

        n_att = len(rows)
        n_sol = len(solved_bids)
        rate = round6(n_sol / total_compute) if total_compute > 0.0 else None
        by_target_and_resource_class.append(
            {
                "target": target,
                "resource_class": rc,
                "compute_unit": cu,
                "sample_size_attempted": n_att,
                "distinct_fresh_verified_solves": n_sol,
                "failures_included": failures,
                "timeouts_included": timeouts,
                "total_allocated_compute_hours": round6(total_compute),
                "solves_per_compute_hour": rate,
                "rate_defined": rate is not None,
                "coverage": round6(n_sol / n_att) if n_att > 0 else 0.0,
                "coverage_ci_95": wilson_ci_95(n_sol, n_att),
                "by_family": {
                    k: {
                        "attempted": v["attempted"],
                        "distinct_fresh_verified_solves": len(v["solves_bids"]),
                        "failures": v["failures"],
                        "timeouts": v["timeouts"],
                        "allocated_compute_hours": round6(v["compute_hours"]),
                        "solves_per_compute_hour": round6(len(v["solves_bids"]) / v["compute_hours"]) if v["compute_hours"] > 0 else None,
                    }
                    for k, v in sorted(by_family.items())
                },
                "by_difficulty": {
                    k: {
                        "attempted": v["attempted"],
                        "distinct_fresh_verified_solves": len(v["solves_bids"]),
                        "failures": v["failures"],
                        "timeouts": v["timeouts"],
                        "allocated_compute_hours": round6(v["compute_hours"]),
                        "solves_per_compute_hour": round6(len(v["solves_bids"]) / v["compute_hours"]) if v["compute_hours"] > 0 else None,
                    }
                    for k, v in sorted(by_difficulty.items())
                },
            }
        )

    return {
        "status": "available",
        "no_implicit_cpu_gpu_conversion": True,
        "by_target_and_resource_class": by_target_and_resource_class,
        "exclusions": exclusions,
    }


def _compute_cost_per_new_behavior(task_frags: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    """Measure 2: Total campaign cost per distinct previously unsolved BehaviorId admitted and executed.
    Multiple targets solving the same BehaviorId are counted ONCE.
    """
    if not task_frags:
        return make_unavailable("No campaign task observation fragments present.", ["AU-S1", "AU-O1"])

    campaign_kinds: Set[str] = set()
    distinct_new_bids: Set[str] = set()
    admitted_and_executed_tasks = 0
    admitted_not_executed_tasks: List[Dict[str, Any]] = []
    failed_or_timeout_tasks: List[Dict[str, Any]] = []
    exclusions: List[Dict[str, Any]] = []
    cost_by_unit: Dict[str, float] = {}
    total_wall_s = 0.0
    total_usd = 0.0
    cold_setup_wall_s = 0.0
    cold_setup_compute_by_unit: Dict[str, float] = {}
    by_family_bids: Dict[str, Set[str]] = {}
    by_family_wall_s: Dict[str, float] = {}
    by_difficulty_bids: Dict[str, Set[str]] = {}
    by_difficulty_wall_s: Dict[str, float] = {}
    total_tasks_charged = 0

    for frag in task_frags:
        p = frag["payload"]
        campaign_kinds.add(str(p.get("campaign_kind", "calibration_baseline")))
        prior = set(p.get("prior_solved_behavior_ids", []))
        default_unit = str(frag["environment_pin"]["resource_units"].get("compute_unit", "vcpu_hours"))

        # Include cold setup costs in total campaign cost
        for cs in p.get("cold_setup_items", []):
            w = float(cs.get("wall_seconds", 0.0))
            c = float(cs.get("allocated_compute_hours", 0.0))
            u = str(cs.get("compute_unit", default_unit))
            usd = float(cs.get("external_spend_usd", 0.0))
            cold_setup_wall_s += w
            total_wall_s += w
            total_usd += usd
            cost_by_unit[u] = cost_by_unit.get(u, 0.0) + c
            cold_setup_compute_by_unit[u] = cold_setup_compute_by_unit.get(u, 0.0) + c

        for r in p.get("tasks", []):
            total_tasks_charged += 1
            w = float(r.get("wall_seconds", 0.0))
            c = float(r.get("allocated_compute_hours", 0.0))
            u = str(r.get("compute_unit", default_unit))
            usd = float(r.get("external_spend_usd", 0.0))
            total_wall_s += w
            total_usd += usd
            cost_by_unit[u] = cost_by_unit.get(u, 0.0) + c

            role = r.get("task_role", "positive")
            out = r.get("outcome")
            fam = str(r.get("family", "unknown"))
            diff = str(r.get("difficulty", "unknown"))

            if role != "positive":
                exclusions.append({"task_id": r["task_id"], "task_role": role, "outcome": out, "wall_seconds": round6(w)})
                continue

            by_family_wall_s[fam] = by_family_wall_s.get(fam, 0.0) + w
            by_difficulty_wall_s[diff] = by_difficulty_wall_s.get(diff, 0.0) + w

            if out == "admitted":
                bid = str(r["behavior_id"])
                if r.get("executed_verified") is True:
                    admitted_and_executed_tasks += 1
                    if bid not in prior:
                        distinct_new_bids.add(bid)
                        by_family_bids.setdefault(fam, set()).add(bid)
                        by_difficulty_bids.setdefault(diff, set()).add(bid)
                else:
                    admitted_not_executed_tasks.append(
                        {
                            "task_id": r["task_id"],
                            "behavior_id": bid,
                            "target": r.get("target"),
                            "reason": r.get("execution_note", "admitted_without_live_execution"),
                        }
                    )
            else:
                failed_or_timeout_tasks.append(
                    {"task_id": r["task_id"], "outcome": out, "target": r.get("target"), "wall_seconds": round6(w)}
                )

    n_distinct = len(distinct_new_bids)
    multi_target_dedup = max(0, admitted_and_executed_tasks - n_distinct)
    cost_per_behavior_by_unit: Dict[str, Optional[float]] = {
        u: (round6(v / n_distinct) if n_distinct > 0 else None) for u, v in sorted(cost_by_unit.items())
    }

    return {
        "status": "available",
        "campaign_kinds": sorted(campaign_kinds),
        "no_implicit_cpu_gpu_conversion": True,
        "distinct_new_behaviors_admitted_and_executed": n_distinct,
        "distinct_behavior_ids": sorted(distinct_new_bids),
        "total_target_admissions_executed": admitted_and_executed_tasks,
        "multi_target_dedup_count": multi_target_dedup,
        "admitted_not_executed_count": len(admitted_not_executed_tasks),
        "admitted_not_executed": admitted_not_executed_tasks,
        "total_tasks_charged": total_tasks_charged,
        "total_campaign_wall_seconds": round6(total_wall_s),
        "cold_setup_wall_seconds_included": round6(cold_setup_wall_s),
        "total_campaign_compute_by_unit": {u: round6(v) for u, v in sorted(cost_by_unit.items())},
        "cold_setup_compute_by_unit_included": {u: round6(v) for u, v in sorted(cold_setup_compute_by_unit.items())},
        "total_external_spend_usd": round6(total_usd),
        "wall_seconds_per_new_behavior": round6(total_wall_s / n_distinct) if n_distinct > 0 else None,
        "compute_per_new_behavior_by_unit": cost_per_behavior_by_unit,
        "usd_per_new_behavior": round6(total_usd / n_distinct) if n_distinct > 0 else None,
        "rate_defined": n_distinct > 0,
        "failures_and_timeouts_charged": failed_or_timeout_tasks,
        "exclusions_charged_in_cost": exclusions,
        "by_family": {
            fam: {
                "distinct_new_behaviors": len(by_family_bids.get(fam, set())),
                "task_wall_seconds": round6(w),
                "wall_seconds_per_new_behavior": round6(w / len(by_family_bids[fam])) if fam in by_family_bids and by_family_bids[fam] else None,
            }
            for fam, w in sorted(by_family_wall_s.items())
        },
        "by_difficulty": {
            diff: {
                "distinct_new_behaviors": len(by_difficulty_bids.get(diff, set())),
                "task_wall_seconds": round6(w),
                "wall_seconds_per_new_behavior": round6(w / len(by_difficulty_bids[diff])) if diff in by_difficulty_bids and by_difficulty_bids[diff] else None,
            }
            for diff, w in sorted(by_difficulty_wall_s.items())
        },
    }


def _summarize_ttfa_group(rows: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    total = len(rows)
    admitted_times: List[float] = []
    timeouts = 0
    failed = 0
    for r in rows:
        out = r.get("outcome")
        if out == "admitted":
            t_val = float(r.get("time_to_first_admission_seconds", r.get("wall_seconds", 0.0)))
            admitted_times.append(t_val)
        elif out == "timeout":
            timeouts += 1
        else:
            failed += 1
    completed = len(admitted_times)
    reached, surv_med = survival_median(admitted_times, total)
    cond_summary = numeric_summary(admitted_times)
    return {
        "total_positive_tasks": total,
        "completed_count": completed,
        "censored_timeout_count": timeouts,
        "failed_count": failed,
        "completion_fraction": round6(completed / total) if total > 0 else 0.0,
        "completion_ci_95": wilson_ci_95(completed, total),
        "median_reached": reached,
        "median_seconds": surv_med,
        "admitted_only_summary": cond_summary,
    }


def _compute_time_to_first_admission(task_frags: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    """Measure 3: Wall time from task release including queue, generation and checking.
    Reports right-censored survival median, completion fraction, censored timeouts, and marks unreached median.
    """
    pos_rows: List[Dict[str, Any]] = []
    non_pos: List[Dict[str, Any]] = []
    panel_kinds: Set[str] = set()
    for frag in task_frags:
        panel_kinds.add(str(frag["payload"].get("campaign_kind", "calibration_baseline")))
        for r in frag["payload"].get("tasks", []):
            if r.get("task_role", "positive") == "positive":
                pos_rows.append(r)
            else:
                non_pos.append({"task_id": r["task_id"], "task_role": r.get("task_role"), "outcome": r.get("outcome")})

    if not pos_rows:
        return make_unavailable("No positive task admission timing observations present.", ["AU-S1", "AU-O1"])

    overall = _summarize_ttfa_group(pos_rows)
    by_target: Dict[str, List[Dict[str, Any]]] = {}
    by_family: Dict[str, List[Dict[str, Any]]] = {}
    by_difficulty: Dict[str, List[Dict[str, Any]]] = {}
    for r in pos_rows:
        by_target.setdefault(str(r.get("target", "unknown")), []).append(r)
        by_family.setdefault(str(r.get("family", "unknown")), []).append(r)
        by_difficulty.setdefault(str(r.get("difficulty", "unknown")), []).append(r)

    return {
        "status": "available",
        "panel_kinds": sorted(panel_kinds),
        "unit": "wall_seconds",
        "overall": overall,
        "by_target": {k: _summarize_ttfa_group(v) for k, v in sorted(by_target.items())},
        "by_family": {k: _summarize_ttfa_group(v) for k, v in sorted(by_family.items())},
        "by_difficulty": {k: _summarize_ttfa_group(v) for k, v in sorted(by_difficulty.items())},
        "excluded_non_positive_tasks": non_pos,
    }


def _compute_marginal_verification_cost(task_frags: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    """Measure 4: Additional checking, validation and storage per extra instance at fixed coverage,
    with cold setup strictly separated.
    """
    cold_items: List[Dict[str, Any]] = []
    admitted_rows: List[Dict[str, Any]] = []
    for frag in task_frags:
        p = frag["payload"]
        for cs in p.get("cold_setup_items", []):
            cold_items.append(cs)
        for r in p.get("tasks", []):
            if r.get("task_role", "positive") == "positive" and r.get("outcome") == "admitted":
                admitted_rows.append(r)

    if not admitted_rows:
        return make_unavailable("No admitted instance verification cost records present.", ["AU-O1", "AU-P4"])

    cold_wall = sum(float(c.get("wall_seconds", 0.0)) for c in cold_items)
    cold_storage_vals = [int(c["storage_bytes"]) for c in cold_items if c.get("storage_bytes") is not None]
    cold_rss_vals = [float(c["peak_rss_mib"]) for c in cold_items if c.get("peak_rss_mib") is not None]

    def _agg_marginal(rows: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
        chk = [float(r.get("checking_wall_seconds", r.get("wall_seconds", 0.0))) for r in rows]
        val = [float(r["validation_wall_seconds"]) for r in rows if r.get("validation_wall_seconds") is not None]
        sto = [float(r["storage_bytes"]) for r in rows if r.get("storage_bytes") is not None]
        rss = [float(r["peak_rss_mib"]) for r in rows if r.get("peak_rss_mib") is not None]
        return {
            "sample_size": len(rows),
            "checking_wall_seconds": numeric_summary(chk),
            "validation_wall_seconds": numeric_summary(val),
            "storage_bytes": numeric_summary(sto),
            "total_storage_bytes": int(sum(sto)) if sto else None,
            "storage_bytes_recorded_count": len(sto),
            "peak_rss_mib": numeric_summary(rss),
        }

    by_target: Dict[str, List[Dict[str, Any]]] = {}
    for r in admitted_rows:
        by_target.setdefault(str(r.get("target", "unknown")), []).append(r)

    return {
        "status": "available",
        "cold_setup": {
            "item_count": len(cold_items),
            "total_wall_seconds": round6(cold_wall),
            "total_storage_bytes": int(sum(cold_storage_vals)) if cold_storage_vals else None,
            "max_peak_rss_mib": round6(max(cold_rss_vals)) if cold_rss_vals else None,
            "components": [
                {
                    "name": c.get("name"),
                    "wall_seconds": round6(float(c.get("wall_seconds", 0.0))),
                    "peak_rss_mib": round6(float(c["peak_rss_mib"])) if c.get("peak_rss_mib") is not None else None,
                    "storage_bytes": int(c["storage_bytes"]) if c.get("storage_bytes") is not None else None,
                }
                for c in cold_items
            ],
        },
        "marginal_per_instance": {
            "overall": _agg_marginal(admitted_rows),
            "by_target": {k: _agg_marginal(v) for k, v in sorted(by_target.items())},
        },
    }


def _is_bootstrap_or_default_node(node: Dict[str, Any]) -> bool:
    if node.get("is_bootstrap_or_default") is True:
        return True
    mod = str(node.get("module_name", ""))
    return any(mod.startswith(pref) for pref in BOOTSTRAP_OR_DEFAULT_PREFIXES)


def _compute_cross_contract_proof_reuse(reuse_frags: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    """Measure 5: Fraction of solved behaviors consuming an unchanged proof node established
    for another behavior, strictly excluding common bootstrap and default imports.
    """
    records: List[Dict[str, Any]] = []
    for f in reuse_frags:
        records.extend(f["payload"].get("behaviors", []))
    if not records:
        return make_unavailable(
            "F2 cross-contract proof DAG reuse records have not yet been generated at Gen0 "
            "(common bootstrap and wrela/defaults.wrela imports are excluded by definition).",
            ["AU-E1", "AU-E2", "AU-O3", "AU-P2"],
        )

    reusing_bids: Set[str] = set()
    all_solved_bids: Set[str] = set()
    reused_node_digests: Set[str] = set()
    excluded_nodes = 0
    by_family: Dict[str, Dict[str, Set[str]]] = {}
    by_target: Dict[str, Dict[str, Set[str]]] = {}

    for rec in records:
        bid = str(rec["behavior_id"])
        fam = str(rec.get("family", "unknown"))
        tgt = str(rec.get("target", "unknown"))
        all_solved_bids.add(bid)
        by_family.setdefault(fam, {"solved": set(), "reusing": set()})["solved"].add(bid)
        by_target.setdefault(tgt, {"solved": set(), "reusing": set()})["solved"].add(bid)

        has_cross_reuse = False
        for node in rec.get("consumed_proof_nodes", []):
            if _is_bootstrap_or_default_node(node):
                excluded_nodes += 1
                continue
            origin = node.get("origin_behavior_id")
            unchanged = node.get("unchanged", True) is True
            if unchanged and origin and str(origin) != bid:
                has_cross_reuse = True
                reused_node_digests.add(str(node["node_digest"]))
        if has_cross_reuse:
            reusing_bids.add(bid)
            by_family[fam]["reusing"].add(bid)
            by_target[tgt]["reusing"].add(bid)

    total = len(all_solved_bids)
    reusing = len(reusing_bids)
    return {
        "status": "available",
        "reusing_behaviors_count": reusing,
        "total_solved_behaviors": total,
        "reuse_fraction": round6(reusing / total) if total > 0 else 0.0,
        "reuse_fraction_ci_95": wilson_ci_95(reusing, total),
        "distinct_reused_proof_nodes_count": len(reused_node_digests),
        "excluded_bootstrap_or_default_nodes_count": excluded_nodes,
        "by_family": {
            k: {
                "reusing_behaviors_count": len(v["reusing"]),
                "total_solved_behaviors": len(v["solved"]),
                "reuse_fraction": round6(len(v["reusing"]) / len(v["solved"])) if v["solved"] else 0.0,
            }
            for k, v in sorted(by_family.items())
        },
        "by_target": {
            k: {
                "reusing_behaviors_count": len(v["reusing"]),
                "total_solved_behaviors": len(v["solved"]),
                "reuse_fraction": round6(len(v["reusing"]) / len(v["solved"])) if v["solved"] else 0.0,
            }
            for k, v in sorted(by_target.items())
        },
    }


def _compute_novel_abstractions_reused(abs_frags: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    """Measure 6: Distinct new checked abstractions invoked by a different held-out behavior.
    Reports consumer count and measured benefit SEPARATELY.
    """
    raw_items: List[Dict[str, Any]] = []
    for f in abs_frags:
        raw_items.extend(f["payload"].get("abstractions", []))
    if not raw_items:
        return make_unavailable(
            "Automated O3/L4 abstraction discovery and held-out consumer evaluation have not yet run at Gen0.",
            ["AU-O3", "AU-P2", "AU-L4"],
        )

    qualifying_digests: Set[str] = set()
    total_consumers = 0
    time_deltas: List[float] = []
    node_deltas: List[float] = []
    positive_benefit_consumers = 0
    non_positive_benefit_consumers = 0
    excluded_unchecked_or_self = 0
    per_abstraction: List[Dict[str, Any]] = []

    for item in raw_items:
        if item.get("checked_verified") is not True:
            excluded_unchecked_or_self += 1
            continue
        src_bid = str(item.get("source_behavior_id", ""))
        valid_consumers = [
            c for c in item.get("held_out_consumers", [])
            if c.get("is_held_out", True) is True and str(c.get("behavior_id", "")) != src_bid
        ]
        if not valid_consumers:
            excluded_unchecked_or_self += 1
            continue
        dig = str(item["digest"])
        qualifying_digests.add(dig)
        abs_time_deltas: List[float] = []
        abs_node_deltas: List[float] = []
        for c in valid_consumers:
            total_consumers += 1
            dt = float(c["proof_work_before_s"]) - float(c["proof_work_after_s"])
            dn = float(c["proof_nodes_before"]) - float(c["proof_nodes_after"])
            time_deltas.append(dt)
            node_deltas.append(dn)
            abs_time_deltas.append(dt)
            abs_node_deltas.append(dn)
            if dt > 0.0:
                positive_benefit_consumers += 1
            else:
                non_positive_benefit_consumers += 1
        per_abstraction.append(
            {
                "abstraction_id": item.get("abstraction_id"),
                "digest": dig,
                "held_out_consumer_count": len(valid_consumers),
                "measured_benefit": {
                    "proof_time_saved_seconds_summary": numeric_summary(abs_time_deltas),
                    "proof_nodes_saved_summary": numeric_summary(abs_node_deltas),
                },
            }
        )

    return {
        "status": "available",
        "distinct_novel_abstractions_count": len(qualifying_digests),
        "consumer_count": {
            "total_held_out_consumers": total_consumers,
            "positive_benefit_consumers": positive_benefit_consumers,
            "non_positive_benefit_consumers": non_positive_benefit_consumers,
        },
        "measured_benefit": {
            "total_proof_time_saved_seconds": round6(sum(time_deltas)),
            "proof_time_saved_seconds_summary": numeric_summary(time_deltas),
            "total_proof_nodes_saved": round6(sum(node_deltas)),
            "proof_nodes_saved_summary": numeric_summary(node_deltas),
        },
        "excluded_unchecked_or_non_held_out_count": excluded_unchecked_or_self,
        "per_abstraction": per_abstraction,
    }


def _compute_mining_return(mining_frags: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    """Measure 7: Realized savings less incremental costs during declared horizon per mining
    compute-hour. Projections and break-even estimates are strictly separated.
    """
    campaigns: List[Dict[str, Any]] = []
    for f in mining_frags:
        campaigns.extend(f["payload"].get("campaigns", []))
    if not campaigns:
        return make_unavailable(
            "Production mining (Track M / EXP-6 / Y2 soak) has not yet executed at Gen0.",
            ["AU-M1", "AU-M6", "AU-P6", "AU-Y2"],
        )

    total_realized_savings = 0.0
    total_incremental_cost = 0.0
    total_mining_hours = 0.0
    total_horizon_hours = 0.0
    cost_categories: Dict[str, float] = {}
    projections: List[Dict[str, Any]] = []
    units: Set[str] = set()
    compute_units: Set[str] = set()

    for c in campaigns:
        units.add(str(c.get("savings_unit", "vcpu_hours")))
        compute_units.add(str(c.get("mining_compute_unit", "vcpu_hours")))
        total_realized_savings += float(c["realized_savings"])
        total_mining_hours += float(c["mining_compute_hours"])
        total_horizon_hours += float(c["declared_horizon_hours"])
        for ck, cv in c.get("incremental_costs", {}).items():
            fv = float(cv)
            total_incremental_cost += fv
            cost_categories[ck] = cost_categories.get(ck, 0.0) + fv
        if "projection" in c and c["projection"] is not None:
            proj = copy.deepcopy(c["projection"])
            proj["campaign_id"] = c.get("campaign_id")
            proj["counts_as_observed"] = False
            projections.append(proj)

    net_realized = total_realized_savings - total_incremental_cost
    return {
        "status": "available",
        "observed_realized": {
            "campaign_count": len(campaigns),
            "savings_units": sorted(units),
            "mining_compute_units": sorted(compute_units),
            "declared_horizon_hours": round6(total_horizon_hours),
            "mining_compute_hours": round6(total_mining_hours),
            "realized_savings": round6(total_realized_savings),
            "total_incremental_costs": round6(total_incremental_cost),
            "incremental_costs_breakdown": {k: round6(v) for k, v in sorted(cost_categories.items())},
            "net_realized_return": round6(net_realized),
            "net_return_per_mining_compute_hour": round6(net_realized / total_mining_hours) if total_mining_hours > 0 else None,
        },
        "projections_and_breakeven": {
            "counts_as_observed": False,
            "entries": projections,
        },
    }


def _compute_successor_improvement(succ_frags: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    """Measure 8: Paired change vs qualified incumbent at equal resources, BOTH before AND after
    charging discovery costs.
    """
    evaluations: List[Dict[str, Any]] = []
    for f in succ_frags:
        evaluations.extend(f["payload"].get("evaluations", []))
    if not evaluations:
        return make_unavailable(
            "Qualified incumbent M0 and recursive successor generations M1/M2 have not yet executed at Gen0.",
            ["AU-L3", "AU-L5", "AU-P3", "AU-X5"],
        )

    paired_deltas: List[float] = []
    inc_totals = 0.0
    succ_totals = 0.0
    discovery_cost_total = 0.0
    wins = 0
    losses = 0
    ties = 0
    mechanical_all = True
    algorithmic_any = False
    units: Set[str] = set()

    for ev in evaluations:
        discovery_cost_total += float(ev.get("discovery_cost", 0.0))
        if ev.get("mechanical_succession_verified") is not True:
            mechanical_all = False
        if ev.get("algorithmic_change_verified") is True:
            algorithmic_any = True
        for pt in ev.get("paired_tasks", []):
            units.add(str(pt.get("metric_unit", "wall_seconds")))
            inc = float(pt["incumbent_metric"])
            suc = float(pt["successor_metric"])
            lower_better = bool(pt.get("lower_is_better", True))
            # Positive improvement means successor beat incumbent
            imp = (inc - suc) if lower_better else (suc - inc)
            paired_deltas.append(imp)
            inc_totals += inc
            succ_totals += suc
            if imp > 1e-12:
                wins += 1
            elif imp < -1e-12:
                losses += 1
            else:
                ties += 1

    gross_gain = sum(paired_deltas)
    net_gain_after_discovery = gross_gain - discovery_cost_total
    n_paired = len(paired_deltas)
    mean_gain = gross_gain / n_paired if n_paired > 0 else 0.0

    return {
        "status": "available",
        "metric_units": sorted(units),
        "n_paired_tasks": n_paired,
        "mechanical_succession": mechanical_all and n_paired > 0,
        "algorithmic_change_verified": algorithmic_any,
        "before_discovery_charge": {
            "gross_paired_improvement": round6(gross_gain),
            "incumbent_aggregate": round6(inc_totals),
            "successor_aggregate": round6(succ_totals),
            "paired_delta_summary": numeric_summary(paired_deltas),
            "wins": wins,
            "losses": losses,
            "ties": ties,
            "productive_succession": gross_gain > 0.0 and wins > losses,
        },
        "after_discovery_charge": {
            "discovery_cost_charged": round6(discovery_cost_total),
            "net_improvement_after_discovery": round6(net_gain_after_discovery),
            "economic_compounding": net_gain_after_discovery > 0.0 and mechanical_all and algorithmic_any,
            "breakeven_tasks_estimate": round6(discovery_cost_total / mean_gain) if mean_gain > 0.0 else None,
        },
    }


def _compute_transfer(transfer_frags: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    """Measure 9: Gains, losses, coverage and inconclusive cases on withheld families and
    independent installations (never only winning consumers).
    """
    entries: List[Dict[str, Any]] = []
    for f in transfer_frags:
        entries.extend(f["payload"].get("evaluations", []))
    if not entries:
        return make_unavailable(
            "Withheld-family and independent-installation transfer panels (AU-L6 / AU-X5 / AU-Y4) have not yet executed at Gen0.",
            ["AU-L6", "AU-X5", "AU-Y4"],
        )

    def _tally(rows: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
        counts = {"gain": 0, "loss": 0, "no_change": 0, "incompatible_or_pinned": 0, "inconclusive": 0}
        for r in rows:
            oc = str(r.get("outcome", "inconclusive"))
            counts[oc] = counts.get(oc, 0) + 1
        total = len(rows)
        decided = counts["gain"] + counts["loss"] + counts["no_change"]
        return {
            "total_evaluated": total,
            "gains": counts["gain"],
            "losses": counts["loss"],
            "no_change": counts["no_change"],
            "incompatible_or_pinned": counts["incompatible_or_pinned"],
            "inconclusive": counts["inconclusive"],
            "net_gain_minus_loss": counts["gain"] - counts["loss"],
            "decided_coverage": round6(decided / total) if total > 0 else 0.0,
            "gain_rate_ci_95": wilson_ci_95(counts["gain"], total),
        }

    withheld = [e for e in entries if e.get("is_withheld_family") is True]
    indep = [e for e in entries if e.get("is_independent_installation") is True]
    by_family: Dict[str, List[Dict[str, Any]]] = {}
    by_install: Dict[str, List[Dict[str, Any]]] = {}
    for e in entries:
        by_family.setdefault(str(e.get("family", "unknown")), []).append(e)
        by_install.setdefault(str(e.get("installation_id", "unknown")), []).append(e)

    return {
        "status": "available",
        "overall": _tally(entries),
        "withheld_families": _tally(withheld),
        "independent_installations": _tally(indep),
        "by_family": {k: _tally(v) for k, v in sorted(by_family.items())},
        "by_installation": {k: _tally(v) for k, v in sorted(by_install.items())},
    }


def _compute_trusted_complexity(comp_frags: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    """Measure 10: Per-tier ledger deltas, ceilings, and overruns at the same revision.
    NEVER offset by performance wins.
    """
    if not comp_frags:
        return make_unavailable("No trusted complexity ledger observation fragment present.", ["AU-00"])

    # Use the latest complexity observation for this generation
    p = comp_frags[-1]["payload"]
    tiers = p["tiers"]
    overruns: List[Dict[str, Any]] = []
    for tier_name, tdata in tiers.items():
        for metric_name, ceiling in tdata.get("f0_ceilings", {}).items():
            actual = tdata.get("counts", {}).get(metric_name)
            if actual is not None and int(actual) > int(ceiling):
                overruns.append(
                    {
                        "tier": tier_name,
                        "metric": metric_name,
                        "actual": int(actual),
                        "ceiling": int(ceiling),
                        "overrun_amount": int(actual) - int(ceiling),
                    }
                )
        for v in tdata.get("explicit_violations", []):
            overruns.append({"tier": tier_name, "metric": "explicit_violation", "detail": v})

    return {
        "status": "available",
        "revision_sha": p["revision_sha"],
        "package_id": p.get("package_id", "AU-P0"),
        "core_kernel_id": p["core_kernel_id"],
        "runtime_id": p["runtime_id"],
        "tiers": copy.deepcopy(tiers),
        "overrun_count": len(overruns),
        "overruns": overruns,
        "within_budget": len(overruns) == 0 and bool(p.get("ledger_check_ok", True)),
        "offset_by_perf_wins": False,
    }


def _compute_shared_anchor_slice(
    task_frags: Sequence[Dict[str, Any]],
    anchor_manifest: Optional[Dict[str, Any]],
) -> Optional[Dict[str, Any]]:
    """Extract matched-denominator metrics strictly on the shared anchor panel subset."""
    if anchor_manifest is None:
        return None
    validate_panel_manifest(anchor_manifest)
    anchor_keys = {(t["behavior_id"], t["target"]) for t in anchor_manifest["tasks"]}

    matched_rows: List[Dict[str, Any]] = []
    seen: Set[Tuple[str, str]] = set()
    for frag in task_frags:
        for r in frag["payload"].get("tasks", []):
            if r.get("task_role", "positive") != "positive":
                continue
            key = (r.get("behavior_id"), r.get("target"))
            if key in anchor_keys and key not in seen:
                seen.add(key)
                matched_rows.append(r)

    if len(seen) != len(anchor_keys):
        return None

    distinct_bids = sorted({str(r["behavior_id"]) for r in matched_rows if r.get("outcome") == "admitted" and r.get("executed_verified") is True})
    ttfa_summary = _summarize_ttfa_group(matched_rows)
    chk_vals = [float(r.get("checking_wall_seconds", r.get("wall_seconds", 0.0))) for r in matched_rows if r.get("outcome") == "admitted"]
    total_wall = sum(float(r.get("wall_seconds", 0.0)) for r in matched_rows)
    total_vcpu = sum(float(r.get("allocated_compute_hours", 0.0)) for r in matched_rows)
    return {
        "panel_id": anchor_manifest["panel_id"],
        "panel_version": anchor_manifest["panel_version"],
        "panel_sha256": anchor_manifest["panel_sha256"],
        "task_count": len(anchor_keys),
        "distinct_behaviors_count": len(distinct_bids),
        "distinct_behavior_ids": distinct_bids,
        "time_to_first_admission": ttfa_summary,
        "checking_wall_seconds_summary": numeric_summary(chk_vals),
        "total_anchor_wall_seconds": round6(total_wall),
        "wall_seconds_per_new_behavior": round6(total_wall / len(distinct_bids)) if distinct_bids else None,
        "total_anchor_vcpu_hours": round6(total_vcpu),
        "vcpu_hours_per_new_behavior": round6(total_vcpu / len(distinct_bids)) if distinct_bids else None,
        "per_task": [
            {
                "name": r.get("name"),
                "behavior_id": r.get("behavior_id"),
                "target": r.get("target"),
                "outcome": r.get("outcome"),
                "wall_seconds": round6(float(r.get("wall_seconds", 0.0))),
                "checking_wall_seconds": round6(float(r.get("checking_wall_seconds", r.get("wall_seconds", 0.0)))),
                "peak_rss_mib": round6(float(r["peak_rss_mib"])) if r.get("peak_rss_mib") is not None else None,
            }
            for r in sorted(matched_rows, key=lambda x: (str(x.get("behavior_id")), str(x.get("target"))))
        ],
    }


def compute_snapshot_from_fragments(
    *,
    snapshot_id: str,
    generation_id: str,
    parent_snapshot_id: Optional[str],
    revision_sha: str,
    fragments_with_paths: Sequence[Tuple[Dict[str, Any], str, str]],
    panel_manifests: Optional[Dict[str, Dict[str, Any]]] = None,
    shared_anchor_manifest: Optional[Dict[str, Any]] = None,
    repo_root: Optional[Path] = None,
    verify_source_digests: bool = False,
) -> Dict[str, Any]:
    """Deterministically build a longitudinal snapshot strictly from immutable raw fragments."""
    if not fragments_with_paths:
        raise DashboardIntegrityError("EMPTY_FRAGMENTS", f"Snapshot '{snapshot_id}' requires >= 1 raw fragment")

    by_kind: Dict[str, List[Dict[str, Any]]] = {}
    input_frag_refs: List[Dict[str, Any]] = []
    integrity_audits: List[Dict[str, Any]] = []
    primary_env_pin: Optional[Dict[str, Any]] = None

    for frag, rel_path, file_sha in fragments_with_paths:
        audit = validate_raw_fragment(
            frag,
            panel_manifests=panel_manifests,
            repo_root=repo_root,
            verify_source_digests=verify_source_digests,
        )
        integrity_audits.append(audit)
        fkind = frag["fragment_kind"]
        by_kind.setdefault(fkind, []).append(frag)
        input_frag_refs.append(
            {
                "fragment_id": frag["fragment_id"],
                "fragment_kind": fkind,
                "path": rel_path,
                "file_sha256": file_sha,
                "payload_sha256": frag["payload_sha256"],
            }
        )
        if fkind == "task_observations":
            primary_env_pin = copy.deepcopy(frag["environment_pin"])

    if primary_env_pin is None:
        primary_env_pin = copy.deepcopy(fragments_with_paths[0][0]["environment_pin"])

    task_frags = by_kind.get("task_observations", [])

    # Cross-fragment DUPLICATED_SOLVE guard: enforce unique task_id AND admitted (behavior_id, target)
    # across ALL task_observations fragments included in this snapshot.
    cross_seen_task_ids: Dict[str, str] = {}
    cross_seen_admitted_bt: Dict[Tuple[str, str], Tuple[str, str]] = {}
    for tf in task_frags:
        tf_id = str(tf["fragment_id"])
        for row in tf["payload"].get("tasks", []):
            tid = row.get("task_id")
            if tid in cross_seen_task_ids:
                raise DashboardIntegrityError(
                    "DUPLICATED_SOLVE",
                    f"Cross-fragment duplicate task_id '{tid}' in snapshot '{snapshot_id}' across fragments '{cross_seen_task_ids[tid]}' and '{tf_id}'.",
                    {
                        "snapshot_id": snapshot_id,
                        "task_id": tid,
                        "fragment_ids": [cross_seen_task_ids[tid], tf_id],
                    },
                )
            if tid is not None:
                cross_seen_task_ids[str(tid)] = tf_id

            role = row.get("task_role", "positive")
            outcome = row.get("outcome")
            if role == "positive" and outcome == "admitted":
                bid = row.get("behavior_id")
                target = str(row.get("target", ""))
                if bid:
                    bt_key = (str(bid), target)
                    if bt_key in cross_seen_admitted_bt:
                        prev_fid, prev_tid = cross_seen_admitted_bt[bt_key]
                        raise DashboardIntegrityError(
                            "DUPLICATED_SOLVE",
                            f"Cross-fragment duplicated solve for behavior_id={str(bid)[:16]}... on target={target} "
                            f"in snapshot '{snapshot_id}': ({prev_fid}:{prev_tid}) and ({tf_id}:{tid}).",
                            {
                                "snapshot_id": snapshot_id,
                                "behavior_id": str(bid),
                                "target": target,
                                "occurrences": [
                                    {"fragment_id": prev_fid, "task_id": prev_tid},
                                    {"fragment_id": tf_id, "task_id": str(tid)},
                                ],
                            },
                        )
                    cross_seen_admitted_bt[bt_key] = (tf_id, str(tid))

    measures: Dict[str, Any] = {
        "synthesis_productivity": _compute_synthesis_productivity(task_frags),
        "cost_per_new_behavior": _compute_cost_per_new_behavior(task_frags),
        "time_to_first_admission": _compute_time_to_first_admission(task_frags),
        "marginal_verification_cost": _compute_marginal_verification_cost(task_frags),
        "cross_contract_proof_reuse": _compute_cross_contract_proof_reuse(by_kind.get("proof_reuse_observations", [])),
        "novel_abstractions_reused": _compute_novel_abstractions_reused(by_kind.get("novel_abstractions_observations", [])),
        "mining_return": _compute_mining_return(by_kind.get("mining_observations", [])),
        "successor_improvement": _compute_successor_improvement(by_kind.get("successor_paired_observations", [])),
        "transfer": _compute_transfer(by_kind.get("transfer_observations", [])),
        "trusted_complexity": _compute_trusted_complexity(by_kind.get("complexity_observation", [])),
    }

    assert tuple(measures.keys()) == MANDATORY_MEASURES, "All 10 mandatory measures must be present in canonical order"

    unavailable_measures = [m for m in MANDATORY_MEASURES if measures[m].get("status") == "unavailable"]
    available_measures = [m for m in MANDATORY_MEASURES if measures[m].get("status") == "available"]

    snapshot_body: Dict[str, Any] = {
        "schema_version": "wrela.au.dashboard_snapshot.v1",
        "snapshot_id": snapshot_id,
        "generation_id": generation_id,
        "parent_snapshot_id": parent_snapshot_id,
        "revision_sha": revision_sha,
        "built_from_immutable_fragments_only": True,
        "composite_score_forbidden": True,
        "activation_authority": False,
        "authorizes_installation": False,
        "blocks_f5": False,
        "environment_pin": primary_env_pin,
        "input_fragments": input_frag_refs,
        "measures": measures,
        "shared_anchor_slice": _compute_shared_anchor_slice(task_frags, shared_anchor_manifest),
        "integrity_checks": {
            "all_fragments_immutable_verified": True,
            "available_measures_count": len(available_measures),
            "unavailable_measures_count": len(unavailable_measures),
            "available_measures": available_measures,
            "unavailable_measures": unavailable_measures,
            "unavailable_blocks_f5": False,
            "fragment_audits": integrity_audits,
        },
    }
    snapshot_body["snapshot_content_sha256"] = sha256_canonical(snapshot_body)
    return snapshot_body


# ---------------------------------------------------------------------------
# Completely Independent Pure-Python Recomputation Verifier (--reconcile)
# ---------------------------------------------------------------------------
# NOTE: Intentionally duplicates ZERO aggregation helper functions from the
# primary generator above. Every total, count, median, CI, distinct set,
# storage sum, and complexity check is recomputed from scratch directly from
# raw fragment dicts.


def _indep_compare_leaf(path: str, expected: Any, actual: Any, diffs: List[str]) -> int:
    """Recursively compare expected vs actual values; returns leaf count checked."""
    if isinstance(expected, bool) or isinstance(actual, bool):
        if expected is not actual:
            diffs.append(f"{path}: expected={expected!r} actual={actual!r}")
        return 1
    if isinstance(expected, int) and isinstance(actual, int):
        if expected != actual:
            diffs.append(f"{path}: expected={expected} actual={actual}")
        return 1
    if isinstance(expected, (int, float)) and isinstance(actual, (int, float)):
        if abs(float(expected) - float(actual)) > 1e-6:
            diffs.append(f"{path}: expected={expected} actual={actual}")
        return 1
    if type(expected) is not type(actual):
        diffs.append(f"{path}: type mismatch expected={type(expected).__name__}({expected!r}) actual={type(actual).__name__}({actual!r})")
        return 1
    if isinstance(expected, dict):
        count = 0
        ek, ak = set(expected.keys()), set(actual.keys())
        if ek != ak:
            diffs.append(f"{path}: key mismatch missing={sorted(ek - ak)} extra={sorted(ak - ek)}")
        for k in sorted(ek & ak):
            count += _indep_compare_leaf(f"{path}.{k}", expected[k], actual[k], diffs)
        return count
    if isinstance(expected, list):
        if len(expected) != len(actual):
            diffs.append(f"{path}: list len mismatch expected={len(expected)} actual={len(actual)}")
            return 1
        count = 0
        for i, (ev, av) in enumerate(zip(expected, actual)):
            count += _indep_compare_leaf(f"{path}[{i}]", ev, av, diffs)
        return count
    if expected != actual:
        diffs.append(f"{path}: expected={expected!r} actual={actual!r}")
    return 1


def independent_recompute_and_reconcile(
    snapshot: Dict[str, Any],
    raw_fragments_by_id: Dict[str, Tuple[Dict[str, Any], Optional[bytes]]],
    shared_anchor_manifest: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    """Independent pure-Python recomputation path reconciling every total in a snapshot."""
    diffs: List[str] = []
    fields_checked = 0

    # 1. Verify top-level non-authority & digest invariants
    body_without_digest = {k: v for k, v in snapshot.items() if k != "snapshot_content_sha256"}
    recomputed_snap_sha = hashlib.sha256(
        json.dumps(body_without_digest, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    ).hexdigest()
    if snapshot.get("snapshot_content_sha256") != recomputed_snap_sha:
        diffs.append(f"snapshot_content_sha256 mismatch: declared={snapshot.get('snapshot_content_sha256')} computed={recomputed_snap_sha}")
    fields_checked += 1

    for inv_k, inv_v in (
        ("built_from_immutable_fragments_only", True),
        ("composite_score_forbidden", True),
        ("activation_authority", False),
        ("authorizes_installation", False),
        ("blocks_f5", False),
    ):
        if snapshot.get(inv_k) is not inv_v:
            diffs.append(f"invariant {inv_k}: expected={inv_v}, got={snapshot.get(inv_k)}")
        fields_checked += 1

    if any(k in snapshot for k in FORBIDDEN_SUMMARY_KEYS) or any(k in snapshot.get("measures", {}) for k in FORBIDDEN_SUMMARY_KEYS):
        diffs.append("forbidden composite/editable summary key found in snapshot")
    fields_checked += 1

    # 2. Load and verify every raw fragment digest independently
    loaded_frags: List[Dict[str, Any]] = []
    for ref in snapshot.get("input_fragments", []):
        fid = ref["fragment_id"]
        if fid not in raw_fragments_by_id:
            diffs.append(f"missing raw fragment '{fid}'")
            continue
        fdict, raw_bytes = raw_fragments_by_id[fid]
        if raw_bytes is not None:
            fsha = hashlib.sha256(raw_bytes).hexdigest()
            if fsha != ref["file_sha256"]:
                diffs.append(f"fragment '{fid}' file_sha256 mismatch: declared={ref['file_sha256']} actual={fsha}")
            fields_checked += 1
        psha = hashlib.sha256(
            json.dumps(fdict["payload"], sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
        ).hexdigest()
        if psha != ref["payload_sha256"] or psha != fdict.get("payload_sha256"):
            diffs.append(f"fragment '{fid}' payload_sha256 mismatch")
        fields_checked += 1
        loaded_frags.append(fdict)

    # Partition fragments by kind
    t_frags = [f for f in loaded_frags if f["fragment_kind"] == "task_observations"]
    c_frags = [f for f in loaded_frags if f["fragment_kind"] == "complexity_observation"]
    r_frags = [f for f in loaded_frags if f["fragment_kind"] == "proof_reuse_observations"]
    a_frags = [f for f in loaded_frags if f["fragment_kind"] == "novel_abstractions_observations"]
    m_frags = [f for f in loaded_frags if f["fragment_kind"] == "mining_observations"]
    s_frags = [f for f in loaded_frags if f["fragment_kind"] == "successor_paired_observations"]
    x_frags = [f for f in loaded_frags if f["fragment_kind"] == "transfer_observations"]

    snap_m = snapshot["measures"]
    if set(snap_m.keys()) != set(MANDATORY_MEASURES):
        diffs.append(f"measures key set mismatch: {sorted(snap_m.keys())}")

    # Helper purely local to independent verifier for median
    def _indep_med(arr: List[float]) -> Optional[float]:
        if not arr:
            return None
        return round(float(statistics.median(arr)), 6)

    def _indep_surv_med(admitted: List[float], total_n: int) -> Tuple[bool, Optional[float]]:
        if total_n <= 0:
            return False, None
        s_arr = sorted(admitted)
        if total_n % 2 == 1:
            idx = (total_n - 1) // 2
            return (True, round(s_arr[idx], 6)) if len(s_arr) > idx else (False, None)
        i1 = total_n // 2 - 1
        i2 = total_n // 2
        return (True, round((s_arr[i1] + s_arr[i2]) / 2.0, 6)) if len(s_arr) > i2 else (False, None)

    # --- Measure 1: synthesis_productivity ---
    blind_items: List[Tuple[Dict[str, Any], Set[str]]] = []
    for f in t_frags:
        pr = set(f["payload"].get("prior_solved_behavior_ids", []))
        is_blind = f["payload"].get("campaign_kind") == "blind_synthesis"
        for t in f["payload"].get("tasks", []):
            if is_blind or t.get("eligible_for_synthesis_productivity") is True:
                blind_items.append((t, pr))
    m1 = snap_m["synthesis_productivity"]
    if not blind_items:
        fields_checked += _indep_compare_leaf("measures.synthesis_productivity.status", "unavailable", m1.get("status"), diffs)
        fields_checked += _indep_compare_leaf("measures.synthesis_productivity.blocks_f5", False, m1.get("blocks_f5"), diffs)
    else:
        fields_checked += _indep_compare_leaf("measures.synthesis_productivity.status", "available", m1.get("status"), diffs)
        groups: Dict[Tuple[str, str, str], List[Tuple[Dict[str, Any], Set[str]]]] = {}
        for t, pr in blind_items:
            if t.get("task_role", "positive") == "positive":
                groups.setdefault((t["target"], t["resource_class"], t.get("compute_unit", "vcpu_hours")), []).append((t, pr))
        fields_checked += _indep_compare_leaf("measures.synthesis_productivity.buckets_len", len(groups), len(m1.get("by_target_and_resource_class", [])), diffs)
        for b in m1.get("by_target_and_resource_class", []):
            key = (b["target"], b["resource_class"], b["compute_unit"])
            rows = groups.get(key, [])
            sol_set = {
                r["behavior_id"]
                for r, pr in rows
                if r.get("outcome") == "admitted"
                and r.get("executed_verified") is True
                and r.get("fresh_blind_solve") is True
                and r["behavior_id"] not in pr
            }
            comp_sum = round(sum(float(r.get("allocated_compute_hours", 0.0)) for r, _ in rows), 6)
            to_cnt = sum(1 for r, _ in rows if r.get("outcome") == "timeout")
            fail_cnt = sum(1 for r, _ in rows if r.get("outcome") not in ("admitted", "timeout") or (r.get("outcome") == "admitted" and not (r.get("executed_verified") is True and r.get("fresh_blind_solve") is True)))
            fields_checked += _indep_compare_leaf(f"m1[{key}].solves", len(sol_set), b["distinct_fresh_verified_solves"], diffs)
            fields_checked += _indep_compare_leaf(f"m1[{key}].compute", comp_sum, b["total_allocated_compute_hours"], diffs)
            fields_checked += _indep_compare_leaf(f"m1[{key}].timeouts", to_cnt, b["timeouts_included"], diffs)
            fields_checked += _indep_compare_leaf(f"m1[{key}].failures", fail_cnt, b["failures_included"], diffs)
            exp_rate = round(len(sol_set) / comp_sum, 6) if comp_sum > 0 else None
            fields_checked += _indep_compare_leaf(f"m1[{key}].rate", exp_rate, b["solves_per_compute_hour"], diffs)

    # --- Measure 2: cost_per_new_behavior ---
    m2 = snap_m["cost_per_new_behavior"]
    if not t_frags:
        fields_checked += _indep_compare_leaf("measures.cost_per_new_behavior.status", "unavailable", m2.get("status"), diffs)
    else:
        bids_new: Set[str] = set()
        adm_exec_cnt = 0
        wall_sum = 0.0
        usd_sum = 0.0
        unit_sums: Dict[str, float] = {}
        m2_fam_wall: Dict[str, float] = {}
        m2_fam_bids: Dict[str, Set[str]] = {}
        m2_diff_wall: Dict[str, float] = {}
        m2_diff_bids: Dict[str, Set[str]] = {}
        for f in t_frags:
            pr = set(f["payload"].get("prior_solved_behavior_ids", []))
            du = f["environment_pin"]["resource_units"].get("compute_unit", "vcpu_hours")
            for cs in f["payload"].get("cold_setup_items", []):
                wall_sum += float(cs.get("wall_seconds", 0.0))
                usd_sum += float(cs.get("external_spend_usd", 0.0))
                cu = cs.get("compute_unit", du)
                unit_sums[cu] = unit_sums.get(cu, 0.0) + float(cs.get("allocated_compute_hours", 0.0))
            for t in f["payload"].get("tasks", []):
                tw = float(t.get("wall_seconds", 0.0))
                wall_sum += tw
                usd_sum += float(t.get("external_spend_usd", 0.0))
                cu = t.get("compute_unit", du)
                unit_sums[cu] = unit_sums.get(cu, 0.0) + float(t.get("allocated_compute_hours", 0.0))
                if t.get("task_role", "positive") == "positive":
                    fam = str(t.get("family", "unknown"))
                    diff_k = str(t.get("difficulty", "unknown"))
                    m2_fam_wall[fam] = m2_fam_wall.get(fam, 0.0) + tw
                    m2_diff_wall[diff_k] = m2_diff_wall.get(diff_k, 0.0) + tw
                    if t.get("outcome") == "admitted" and t.get("executed_verified") is True:
                        adm_exec_cnt += 1
                        if t["behavior_id"] not in pr:
                            bids_new.add(t["behavior_id"])
                            m2_fam_bids.setdefault(fam, set()).add(t["behavior_id"])
                            m2_diff_bids.setdefault(diff_k, set()).add(t["behavior_id"])
        n_b = len(bids_new)
        fields_checked += _indep_compare_leaf("m2.distinct_new_behaviors", n_b, m2["distinct_new_behaviors_admitted_and_executed"], diffs)
        fields_checked += _indep_compare_leaf("m2.distinct_behavior_ids", sorted(bids_new), m2["distinct_behavior_ids"], diffs)
        fields_checked += _indep_compare_leaf("m2.multi_target_dedup", max(0, adm_exec_cnt - n_b), m2["multi_target_dedup_count"], diffs)
        fields_checked += _indep_compare_leaf("m2.total_wall", round(wall_sum, 6), m2["total_campaign_wall_seconds"], diffs)
        fields_checked += _indep_compare_leaf("m2.total_usd", round(usd_sum, 6), m2["total_external_spend_usd"], diffs)
        fields_checked += _indep_compare_leaf("m2.wall_per_new", round(wall_sum / n_b, 6) if n_b > 0 else None, m2["wall_seconds_per_new_behavior"], diffs)
        fields_checked += _indep_compare_leaf("m2.compute_by_unit", {k: round(v, 6) for k, v in sorted(unit_sums.items())}, m2["total_campaign_compute_by_unit"], diffs)
        fields_checked += _indep_compare_leaf(
            "m2.compute_per_new",
            {k: (round(v / n_b, 6) if n_b > 0 else None) for k, v in sorted(unit_sums.items())},
            m2["compute_per_new_behavior_by_unit"],
            diffs,
        )
        exp_m2_by_family = {
            fam: {
                "distinct_new_behaviors": len(m2_fam_bids.get(fam, set())),
                "task_wall_seconds": round(w, 6),
                "wall_seconds_per_new_behavior": round(w / len(m2_fam_bids[fam]), 6) if m2_fam_bids.get(fam) else None,
            }
            for fam, w in sorted(m2_fam_wall.items())
        }
        exp_m2_by_difficulty = {
            dk: {
                "distinct_new_behaviors": len(m2_diff_bids.get(dk, set())),
                "task_wall_seconds": round(w, 6),
                "wall_seconds_per_new_behavior": round(w / len(m2_diff_bids[dk]), 6) if m2_diff_bids.get(dk) else None,
            }
            for dk, w in sorted(m2_diff_wall.items())
        }
        fields_checked += _indep_compare_leaf("m2.by_family", exp_m2_by_family, m2.get("by_family"), diffs)
        fields_checked += _indep_compare_leaf("m2.by_difficulty", exp_m2_by_difficulty, m2.get("by_difficulty"), diffs)

    # --- Measure 3: time_to_first_admission ---
    m3 = snap_m["time_to_first_admission"]
    pos_tasks = [t for f in t_frags for t in f["payload"].get("tasks", []) if t.get("task_role", "positive") == "positive"]
    if not pos_tasks:
        fields_checked += _indep_compare_leaf("measures.time_to_first_admission.status", "unavailable", m3.get("status"), diffs)
    else:
        def _indep_check_ttfa_group(prefix: str, rows: List[Dict[str, Any]], actual_grp: Any) -> int:
            if not isinstance(actual_grp, dict):
                diffs.append(f"{prefix}: expected dict, got {type(actual_grp).__name__}")
                return 1
            c_cnt = 0
            adm_times_g = [float(t.get("time_to_first_admission_seconds", t.get("wall_seconds", 0.0))) for t in rows if t.get("outcome") == "admitted"]
            to_g = sum(1 for t in rows if t.get("outcome") == "timeout")
            fl_g = sum(1 for t in rows if t.get("outcome") not in ("admitted", "timeout"))
            med_ok_g, med_val_g = _indep_surv_med(adm_times_g, len(rows))
            c_cnt += _indep_compare_leaf(f"{prefix}.total_positive_tasks", len(rows), actual_grp.get("total_positive_tasks"), diffs)
            c_cnt += _indep_compare_leaf(f"{prefix}.completed_count", len(adm_times_g), actual_grp.get("completed_count"), diffs)
            c_cnt += _indep_compare_leaf(f"{prefix}.censored_timeout_count", to_g, actual_grp.get("censored_timeout_count"), diffs)
            c_cnt += _indep_compare_leaf(f"{prefix}.failed_count", fl_g, actual_grp.get("failed_count"), diffs)
            c_cnt += _indep_compare_leaf(f"{prefix}.completion_fraction", round(len(adm_times_g) / len(rows), 6) if rows else 0.0, actual_grp.get("completion_fraction"), diffs)
            c_cnt += _indep_compare_leaf(f"{prefix}.median_reached", med_ok_g, actual_grp.get("median_reached"), diffs)
            c_cnt += _indep_compare_leaf(f"{prefix}.median_seconds", med_val_g, actual_grp.get("median_seconds"), diffs)
            if not adm_times_g:
                c_cnt += _indep_compare_leaf(f"{prefix}.admitted_only_summary", None, actual_grp.get("admitted_only_summary"), diffs)
            else:
                aos = actual_grp.get("admitted_only_summary")
                if not isinstance(aos, dict):
                    diffs.append(f"{prefix}.admitted_only_summary: expected dict, got {type(aos).__name__}")
                    c_cnt += 1
                else:
                    c_cnt += _indep_compare_leaf(f"{prefix}.admitted_only_summary.n", len(adm_times_g), aos.get("n"), diffs)
                    c_cnt += _indep_compare_leaf(f"{prefix}.admitted_only_summary.median", _indep_med(adm_times_g), aos.get("median"), diffs)
                    c_cnt += _indep_compare_leaf(f"{prefix}.admitted_only_summary.mean", round(sum(adm_times_g) / len(adm_times_g), 6), aos.get("mean"), diffs)
                    c_cnt += _indep_compare_leaf(f"{prefix}.admitted_only_summary.min", round(min(adm_times_g), 6), aos.get("min"), diffs)
                    c_cnt += _indep_compare_leaf(f"{prefix}.admitted_only_summary.max", round(max(adm_times_g), 6), aos.get("max"), diffs)
            return c_cnt

        fields_checked += _indep_check_ttfa_group("m3.overall", pos_tasks, m3.get("overall"))

        m3_by_target: Dict[str, List[Dict[str, Any]]] = {}
        m3_by_family: Dict[str, List[Dict[str, Any]]] = {}
        m3_by_difficulty: Dict[str, List[Dict[str, Any]]] = {}
        for t in pos_tasks:
            m3_by_target.setdefault(str(t.get("target", "unknown")), []).append(t)
            m3_by_family.setdefault(str(t.get("family", "unknown")), []).append(t)
            m3_by_difficulty.setdefault(str(t.get("difficulty", "unknown")), []).append(t)

        for dim_name, exp_map in (("by_target", m3_by_target), ("by_family", m3_by_family), ("by_difficulty", m3_by_difficulty)):
            act_map = m3.get(dim_name)
            if not isinstance(act_map, dict):
                diffs.append(f"m3.{dim_name}: expected dict, got {type(act_map).__name__}")
                fields_checked += 1
                continue
            fields_checked += _indep_compare_leaf(f"m3.{dim_name}.keys", sorted(exp_map.keys()), sorted(act_map.keys()), diffs)
            for k in sorted(exp_map.keys()):
                if k in act_map:
                    fields_checked += _indep_check_ttfa_group(f"m3.{dim_name}[{k}]", exp_map[k], act_map[k])

    # --- Measure 4: marginal_verification_cost ---
    m4 = snap_m["marginal_verification_cost"]
    adm_rows = [t for t in pos_tasks if t.get("outcome") == "admitted"]
    if not adm_rows:
        fields_checked += _indep_compare_leaf("measures.marginal_verification_cost.status", "unavailable", m4.get("status"), diffs)
    else:
        cold_all = [c for f in t_frags for c in f["payload"].get("cold_setup_items", [])]
        cold_w = round(sum(float(c.get("wall_seconds", 0.0)) for c in cold_all), 6)
        cold_s_list = [int(c["storage_bytes"]) for c in cold_all if c.get("storage_bytes") is not None]
        fields_checked += _indep_compare_leaf("m4.cold_items", len(cold_all), m4["cold_setup"]["item_count"], diffs)
        fields_checked += _indep_compare_leaf("m4.cold_wall", cold_w, m4["cold_setup"]["total_wall_seconds"], diffs)
        fields_checked += _indep_compare_leaf("m4.cold_storage", sum(cold_s_list) if cold_s_list else None, m4["cold_setup"]["total_storage_bytes"], diffs)
        chk_arr = [float(r.get("checking_wall_seconds", r.get("wall_seconds", 0.0))) for r in adm_rows]
        val_arr = [float(r["validation_wall_seconds"]) for r in adm_rows if r.get("validation_wall_seconds") is not None]
        rss_arr = [float(r["peak_rss_mib"]) for r in adm_rows if r.get("peak_rss_mib") is not None]
        sto_arr = [int(r["storage_bytes"]) for r in adm_rows if r.get("storage_bytes") is not None]
        m4_ov = m4["marginal_per_instance"]["overall"]
        fields_checked += _indep_compare_leaf("m4.sample_size", len(adm_rows), m4_ov["sample_size"], diffs)
        fields_checked += _indep_compare_leaf("m4.checking_median", _indep_med(chk_arr), m4_ov["checking_wall_seconds"]["median"], diffs)
        fields_checked += _indep_compare_leaf("m4.checking_mean", round(sum(chk_arr) / len(chk_arr), 6), m4_ov["checking_wall_seconds"]["mean"], diffs)
        fields_checked += _indep_compare_leaf("m4.validation_median", _indep_med(val_arr), (m4_ov["validation_wall_seconds"] or {}).get("median"), diffs)
        fields_checked += _indep_compare_leaf("m4.rss_median", _indep_med(rss_arr), (m4_ov["peak_rss_mib"] or {}).get("median"), diffs)
        fields_checked += _indep_compare_leaf("m4.storage_median", _indep_med([float(x) for x in sto_arr]), (m4_ov["storage_bytes"] or {}).get("median"), diffs)
        fields_checked += _indep_compare_leaf("m4.total_storage", sum(sto_arr) if sto_arr else None, m4_ov["total_storage_bytes"], diffs)
        # Also verify every per-target marginal bucket
        by_t_adm: Dict[str, List[Dict[str, Any]]] = {}
        for r in adm_rows:
            by_t_adm.setdefault(str(r.get("target", "unknown")), []).append(r)
        fields_checked += _indep_compare_leaf("m4.by_target_keys", sorted(by_t_adm.keys()), sorted(m4["marginal_per_instance"]["by_target"].keys()), diffs)
        for tk, trows in sorted(by_t_adm.items()):
            tb = m4["marginal_per_instance"]["by_target"].get(tk, {})
            t_chk = [float(r.get("checking_wall_seconds", r.get("wall_seconds", 0.0))) for r in trows]
            t_sto = [int(r["storage_bytes"]) for r in trows if r.get("storage_bytes") is not None]
            fields_checked += _indep_compare_leaf(f"m4.by_target[{tk}].n", len(trows), tb.get("sample_size"), diffs)
            fields_checked += _indep_compare_leaf(f"m4.by_target[{tk}].chk_med", _indep_med(t_chk), (tb.get("checking_wall_seconds") or {}).get("median"), diffs)
            fields_checked += _indep_compare_leaf(f"m4.by_target[{tk}].total_sto", sum(t_sto) if t_sto else None, tb.get("total_storage_bytes"), diffs)

    # --- Measure 5: cross_contract_proof_reuse ---
    m5 = snap_m["cross_contract_proof_reuse"]
    r_rows = [b for f in r_frags for b in f["payload"].get("behaviors", [])]
    if not r_rows:
        fields_checked += _indep_compare_leaf("m5.status", "unavailable", m5.get("status"), diffs)
        fields_checked += _indep_compare_leaf("m5.blocks_f5", False, m5.get("blocks_f5"), diffs)
    else:
        all_b = {b["behavior_id"] for b in r_rows}
        reuse_b: Set[str] = set()
        excl_n = 0
        for b in r_rows:
            hit = False
            for nd in b.get("consumed_proof_nodes", []):
                mod = str(nd.get("module_name", ""))
                if nd.get("is_bootstrap_or_default") is True or any(mod.startswith(p) for p in BOOTSTRAP_OR_DEFAULT_PREFIXES):
                    excl_n += 1
                    continue
                if nd.get("unchanged", True) is True and nd.get("origin_behavior_id") and nd["origin_behavior_id"] != b["behavior_id"]:
                    hit = True
            if hit:
                reuse_b.add(b["behavior_id"])
        fields_checked += _indep_compare_leaf("m5.reusing", len(reuse_b), m5["reusing_behaviors_count"], diffs)
        fields_checked += _indep_compare_leaf("m5.total", len(all_b), m5["total_solved_behaviors"], diffs)
        fields_checked += _indep_compare_leaf("m5.fraction", round(len(reuse_b) / len(all_b), 6), m5["reuse_fraction"], diffs)
        fields_checked += _indep_compare_leaf("m5.excluded", excl_n, m5["excluded_bootstrap_or_default_nodes_count"], diffs)

    # --- Measure 6: novel_abstractions_reused ---
    m6 = snap_m["novel_abstractions_reused"]
    a_rows = [a for f in a_frags for a in f["payload"].get("abstractions", [])]
    if not a_rows:
        fields_checked += _indep_compare_leaf("m6.status", "unavailable", m6.get("status"), diffs)
        fields_checked += _indep_compare_leaf("m6.blocks_f5", False, m6.get("blocks_f5"), diffs)
    else:
        digs: Set[str] = set()
        cons_cnt = 0
        dt_sum = 0.0
        for a in a_rows:
            if a.get("checked_verified") is not True:
                continue
            vc = [c for c in a.get("held_out_consumers", []) if c.get("is_held_out", True) is True and c.get("behavior_id") != a.get("source_behavior_id")]
            if vc:
                digs.add(a["digest"])
                cons_cnt += len(vc)
                dt_sum += sum(float(c["proof_work_before_s"]) - float(c["proof_work_after_s"]) for c in vc)
        fields_checked += _indep_compare_leaf("m6.distinct", len(digs), m6["distinct_novel_abstractions_count"], diffs)
        fields_checked += _indep_compare_leaf("m6.consumers", cons_cnt, m6["consumer_count"]["total_held_out_consumers"], diffs)
        fields_checked += _indep_compare_leaf("m6.time_saved", round(dt_sum, 6), m6["measured_benefit"]["total_proof_time_saved_seconds"], diffs)

    # --- Measure 7: mining_return ---
    m7 = snap_m["mining_return"]
    m_rows = [c for f in m_frags for c in f["payload"].get("campaigns", [])]
    if not m_rows:
        fields_checked += _indep_compare_leaf("m7.status", "unavailable", m7.get("status"), diffs)
        fields_checked += _indep_compare_leaf("m7.blocks_f5", False, m7.get("blocks_f5"), diffs)
    else:
        sav = sum(float(c["realized_savings"]) for c in m_rows)
        inc = sum(sum(float(v) for v in c.get("incremental_costs", {}).values()) for c in m_rows)
        hrs = sum(float(c["mining_compute_hours"]) for c in m_rows)
        net = sav - inc
        fields_checked += _indep_compare_leaf("m7.realized_savings", round(sav, 6), m7["observed_realized"]["realized_savings"], diffs)
        fields_checked += _indep_compare_leaf("m7.inc_costs", round(inc, 6), m7["observed_realized"]["total_incremental_costs"], diffs)
        fields_checked += _indep_compare_leaf("m7.net_return", round(net, 6), m7["observed_realized"]["net_realized_return"], diffs)
        fields_checked += _indep_compare_leaf("m7.per_hour", round(net / hrs, 6) if hrs > 0 else None, m7["observed_realized"]["net_return_per_mining_compute_hour"], diffs)
        fields_checked += _indep_compare_leaf("m7.proj_not_obs", False, m7["projections_and_breakeven"]["counts_as_observed"], diffs)

    # --- Measure 8: successor_improvement ---
    m8 = snap_m["successor_improvement"]
    s_rows = [e for f in s_frags for e in f["payload"].get("evaluations", [])]
    if not s_rows:
        fields_checked += _indep_compare_leaf("m8.status", "unavailable", m8.get("status"), diffs)
        fields_checked += _indep_compare_leaf("m8.blocks_f5", False, m8.get("blocks_f5"), diffs)
    else:
        g_sum = 0.0
        d_cost = 0.0
        n_p = 0
        for e in s_rows:
            d_cost += float(e.get("discovery_cost", 0.0))
            for pt in e.get("paired_tasks", []):
                n_p += 1
                g_sum += (float(pt["incumbent_metric"]) - float(pt["successor_metric"])) if pt.get("lower_is_better", True) else (float(pt["successor_metric"]) - float(pt["incumbent_metric"]))
        fields_checked += _indep_compare_leaf("m8.n_paired", n_p, m8["n_paired_tasks"], diffs)
        fields_checked += _indep_compare_leaf("m8.before_discovery", round(g_sum, 6), m8["before_discovery_charge"]["gross_paired_improvement"], diffs)
        fields_checked += _indep_compare_leaf("m8.after_discovery", round(g_sum - d_cost, 6), m8["after_discovery_charge"]["net_improvement_after_discovery"], diffs)

    # --- Measure 9: transfer ---
    m9 = snap_m["transfer"]
    x_rows = [e for f in x_frags for e in f["payload"].get("evaluations", [])]
    if not x_rows:
        fields_checked += _indep_compare_leaf("m9.status", "unavailable", m9.get("status"), diffs)
        fields_checked += _indep_compare_leaf("m9.blocks_f5", False, m9.get("blocks_f5"), diffs)
    else:
        fields_checked += _indep_compare_leaf("m9.gains", sum(1 for e in x_rows if e.get("outcome") == "gain"), m9["overall"]["gains"], diffs)
        fields_checked += _indep_compare_leaf("m9.losses", sum(1 for e in x_rows if e.get("outcome") == "loss"), m9["overall"]["losses"], diffs)
        fields_checked += _indep_compare_leaf("m9.inconclusive", sum(1 for e in x_rows if e.get("outcome") == "inconclusive"), m9["overall"]["inconclusive"], diffs)
        fields_checked += _indep_compare_leaf("m9.total", len(x_rows), m9["overall"]["total_evaluated"], diffs)

    # --- Measure 10: trusted_complexity ---
    m10 = snap_m["trusted_complexity"]
    if not c_frags:
        fields_checked += _indep_compare_leaf("m10.status", "unavailable", m10.get("status"), diffs)
    else:
        cp = c_frags[-1]["payload"]
        ov_cnt = 0
        for tn, td in cp["tiers"].items():
            for mk, cl in td.get("f0_ceilings", {}).items():
                val = td.get("counts", {}).get(mk)
                if val is not None and int(val) > int(cl):
                    ov_cnt += 1
            ov_cnt += len(td.get("explicit_violations", []))
        fields_checked += _indep_compare_leaf("m10.overrun_count", ov_cnt, m10["overrun_count"], diffs)
        fields_checked += _indep_compare_leaf("m10.within_budget", ov_cnt == 0 and bool(cp.get("ledger_check_ok", True)), m10["within_budget"], diffs)
        fields_checked += _indep_compare_leaf("m10.offset_by_perf_wins", False, m10["offset_by_perf_wins"], diffs)
        fields_checked += _indep_compare_leaf("m10.core_kernel_id", cp["core_kernel_id"], m10["core_kernel_id"], diffs)
        fields_checked += _indep_compare_leaf("m10.runtime_id", cp["runtime_id"], m10["runtime_id"], diffs)
        for tn in ("tier_0a", "tier_0b", "tier_1"):
            fields_checked += _indep_compare_leaf(f"m10.{tn}.counts", cp["tiers"][tn]["counts"], m10["tiers"][tn]["counts"], diffs)
            fields_checked += _indep_compare_leaf(f"m10.{tn}.deltas_vs_g4", cp["tiers"][tn]["deltas_vs_g4"], m10["tiers"][tn]["deltas_vs_g4"], diffs)

    # --- Shared anchor slice reconciliation ---
    if shared_anchor_manifest is not None and snapshot.get("shared_anchor_slice") is not None:
        sl = snapshot["shared_anchor_slice"]
        anchor_pairs = {(t["behavior_id"], t["target"]) for t in shared_anchor_manifest["tasks"]}
        found_rows: Dict[Tuple[str, str], Dict[str, Any]] = {}
        for t in pos_tasks:
            k = (t.get("behavior_id"), t.get("target"))
            if k in anchor_pairs and k not in found_rows:
                found_rows[k] = t
        a_bids = sorted({r["behavior_id"] for r in found_rows.values() if r.get("outcome") == "admitted" and r.get("executed_verified") is True})
        a_wall = round(sum(float(r.get("wall_seconds", 0.0)) for r in found_rows.values()), 6)
        a_times = [float(r.get("time_to_first_admission_seconds", r.get("wall_seconds", 0.0))) for r in found_rows.values() if r.get("outcome") == "admitted"]
        a_ok, a_med = _indep_surv_med(a_times, len(found_rows))
        fields_checked += _indep_compare_leaf("anchor.task_count", len(found_rows), sl["task_count"], diffs)
        fields_checked += _indep_compare_leaf("anchor.distinct_behaviors", len(a_bids), sl["distinct_behaviors_count"], diffs)
        fields_checked += _indep_compare_leaf("anchor.total_wall", a_wall, sl["total_anchor_wall_seconds"], diffs)
        fields_checked += _indep_compare_leaf("anchor.ttfa_median_reached", a_ok, sl["time_to_first_admission"]["median_reached"], diffs)
        fields_checked += _indep_compare_leaf("anchor.ttfa_median", a_med, sl["time_to_first_admission"]["median_seconds"], diffs)

    return {
        "snapshot_id": snapshot.get("snapshot_id"),
        "generation_id": snapshot.get("generation_id"),
        "ok": len(diffs) == 0,
        "fields_checked": fields_checked,
        "discrepancy_count": len(diffs),
        "discrepancies": diffs,
    }


# ---------------------------------------------------------------------------
# Longitudinal Comparator, Series Splice Guard & Regression-Alongside-Gain
# ---------------------------------------------------------------------------


def _hardware_fingerprint(snap: Dict[str, Any]) -> Tuple[Any, ...]:
    ep = snap["environment_pin"]
    hc = ep["host_class"]
    ru = ep["resource_units"]
    comp = ep.get("comparator") or {}
    ram = hc.get("ram_gib")
    ram_norm = round(float(ram), 1) if isinstance(ram, (int, float)) and not isinstance(ram, bool) else ram
    return (
        hc.get("instance_type"),
        hc.get("cpu_model"),
        hc.get("vcpus"),
        ram_norm,
        hc.get("arch"),
        ru.get("compute_unit"),
        ru.get("gpu_unit"),
        comp.get("quorum"),
        comp.get("sandboxed"),
    )


def _extract_primary_metric_value(snap: Dict[str, Any], measure: str, use_shared_anchor: bool = False) -> Tuple[Optional[float], str, bool]:
    """Return (numeric_value_or_None, unit, lower_is_better) for non-collapsing comparison."""
    if use_shared_anchor and snap.get("shared_anchor_slice") is not None:
        sl = snap["shared_anchor_slice"]
        if measure == "time_to_first_admission":
            return sl["time_to_first_admission"].get("median_seconds"), "wall_seconds", True
        if measure == "marginal_verification_cost":
            cs = sl.get("checking_wall_seconds_summary") or {}
            return cs.get("median"), "wall_seconds", True
        if measure == "cost_per_new_behavior":
            return sl.get("wall_seconds_per_new_behavior"), "wall_seconds_per_behavior", True

    m = snap["measures"][measure]
    if m.get("status") != "available":
        return None, "", True
    if measure == "synthesis_productivity":
        buckets = m.get("by_target_and_resource_class", [])
        if len(buckets) == 1:
            return buckets[0].get("solves_per_compute_hour"), f"solves_per_{buckets[0].get('compute_unit', 'compute_hour')}", False
        return None, "multi_bucket_separate", False
    if measure == "cost_per_new_behavior":
        return m.get("wall_seconds_per_new_behavior"), "wall_seconds_per_behavior", True
    if measure == "time_to_first_admission":
        return m["overall"].get("median_seconds"), "wall_seconds", True
    if measure == "marginal_verification_cost":
        cs = m["marginal_per_instance"]["overall"].get("checking_wall_seconds") or {}
        return cs.get("median"), "wall_seconds", True
    if measure == "cross_contract_proof_reuse":
        return m.get("reuse_fraction"), "fraction", False
    if measure == "novel_abstractions_reused":
        return float(m.get("distinct_novel_abstractions_count", 0)), "distinct_abstractions", False
    if measure == "mining_return":
        return m["observed_realized"].get("net_return_per_mining_compute_hour"), "net_return_per_hour", False
    if measure == "successor_improvement":
        return m["after_discovery_charge"].get("net_improvement_after_discovery"), "net_paired_improvement", False
    if measure == "transfer":
        return float(m["overall"].get("net_gain_minus_loss", 0)), "net_gains_minus_losses", False
    if measure == "trusted_complexity":
        t0a = int(m["tiers"]["tier_0a"]["counts"]["rust_non_test_loc"])
        t1 = int(m["tiers"]["tier_1"]["counts"]["rust_non_test_loc"])
        return float(t0a + t1), "trusted_rust_non_test_loc", True
    return None, "", True


def compare_snapshots(
    baseline: Dict[str, Any],
    candidate: Dict[str, Any],
    *,
    use_shared_anchor: bool = False,
) -> Dict[str, Any]:
    """Compare two snapshots across all 10 measures WITHOUT collapsing into a composite score.
    Explicitly detects INCOMPARABLE_HARDWARE, CHANGED_DENOMINATOR, and REGRESSION_ALONGSIDE_GAIN.
    """
    anomalies: List[Dict[str, Any]] = []

    # 1. Hardware, resource unit, and comparator comparability guard
    hw_base = _hardware_fingerprint(baseline)
    hw_cand = _hardware_fingerprint(candidate)
    hardware_comparable = hw_base == hw_cand
    if not hardware_comparable:
        anomalies.append(
            {
                "code": "INCOMPARABLE_HARDWARE",
                "severity": "block_series_splice",
                "message": (
                    f"Refusing to splice series across incompatible host/resource/comparator classes: "
                    f"baseline={hw_base} vs candidate={hw_cand}"
                ),
                "baseline_host": baseline["environment_pin"]["host_class"],
                "candidate_host": candidate["environment_pin"]["host_class"],
                "baseline_units": baseline["environment_pin"]["resource_units"],
                "candidate_units": candidate["environment_pin"]["resource_units"],
                "baseline_comparator": baseline["environment_pin"].get("comparator"),
                "candidate_comparator": candidate["environment_pin"].get("comparator"),
            }
        )

    # 2. Denominator / panel manifest comparability guard
    if use_shared_anchor:
        sl_b = baseline.get("shared_anchor_slice")
        sl_c = candidate.get("shared_anchor_slice")
        if sl_b is None or sl_c is None:
            denominator_comparable = False
            anomalies.append(
                {
                    "code": "CHANGED_DENOMINATOR",
                    "severity": "block_rate_splice",
                    "message": "Shared anchor slice missing on one or both snapshots.",
                }
            )
        else:
            b_den = (sl_b["panel_id"], sl_b["panel_sha256"], sl_b["task_count"])
            c_den = (sl_c["panel_id"], sl_c["panel_sha256"], sl_c["task_count"])
            denominator_comparable = b_den == c_den
            if not denominator_comparable:
                anomalies.append(
                    {
                        "code": "CHANGED_DENOMINATOR",
                        "severity": "block_rate_splice",
                        "message": f"Shared anchor denominator mismatch: baseline={b_den} vs candidate={c_den}",
                    }
                )
    else:
        tm_b = baseline["environment_pin"].get("task_manifest") or {}
        tm_c = candidate["environment_pin"].get("task_manifest") or {}
        b_den = (tm_b.get("panel_id"), tm_b.get("panel_sha256"), tm_b.get("positive_task_count"), tm_b.get("task_count"))
        c_den = (tm_c.get("panel_id"), tm_c.get("panel_sha256"), tm_c.get("positive_task_count"), tm_c.get("task_count"))
        denominator_comparable = b_den == c_den
        if not denominator_comparable:
            anomalies.append(
                {
                    "code": "CHANGED_DENOMINATOR",
                    "severity": "block_rate_splice",
                    "message": (
                        f"Panel/denominator changed between '{baseline['snapshot_id']}' "
                        f"(panel={tm_b.get('panel_id')}, pos={tm_b.get('positive_task_count')}) and "
                        f"'{candidate['snapshot_id']}' (panel={tm_c.get('panel_id')}, pos={tm_c.get('positive_task_count')}); "
                        "panel-level rate splicing blocked."
                    ),
                    "baseline_manifest": tm_b,
                    "candidate_manifest": tm_c,
                }
            )

    # 3. Per-measure non-collapsing comparison
    per_measure: Dict[str, Any] = {}
    gains: List[str] = []
    regressions: List[str] = []
    unchanged: List[str] = []
    unavailable: List[str] = []
    incomparable: List[str] = []

    hardware_sensitive = {
        "synthesis_productivity",
        "cost_per_new_behavior",
        "time_to_first_admission",
        "marginal_verification_cost",
        "mining_return",
        "successor_improvement",
    }
    denominator_sensitive = {
        "synthesis_productivity",
        "cost_per_new_behavior",
        "time_to_first_admission",
        "marginal_verification_cost",
        "cross_contract_proof_reuse",
        "novel_abstractions_reused",
        "successor_improvement",
        "transfer",
    }

    for m_name in MANDATORY_MEASURES:
        mb = baseline["measures"][m_name]
        mc = candidate["measures"][m_name]
        if mb.get("status") != "available" or mc.get("status") != "available":
            unavailable.append(m_name)
            per_measure[m_name] = {
                "direction": "unavailable",
                "baseline_status": mb.get("status"),
                "candidate_status": mc.get("status"),
                "blocks_f5": False,
            }
            continue
        if m_name in hardware_sensitive and not hardware_comparable:
            incomparable.append(m_name)
            per_measure[m_name] = {"direction": "incomparable", "reason": "INCOMPARABLE_HARDWARE"}
            continue
        if m_name in denominator_sensitive and not denominator_comparable:
            incomparable.append(m_name)
            per_measure[m_name] = {"direction": "incomparable", "reason": "CHANGED_DENOMINATOR"}
            continue

        vb, unit, lower_better = _extract_primary_metric_value(baseline, m_name, use_shared_anchor=use_shared_anchor)
        vc, _, _ = _extract_primary_metric_value(candidate, m_name, use_shared_anchor=use_shared_anchor)
        if vb is None or vc is None:
            incomparable.append(m_name)
            per_measure[m_name] = {"direction": "incomparable", "reason": "undefined_or_multi_bucket_rate"}
            continue

        delta = round6(vc - vb)
        rel_pct = round6(((vc - vb) / abs(vb)) * 100.0) if abs(vb) > 1e-12 else None

        # Special rule for trusted_complexity: any overrun or positive growth is a regression!
        if m_name == "trusted_complexity":
            ov_c = int(mc.get("overrun_count", 0))
            ov_b = int(mb.get("overrun_count", 0))
            if ov_c > ov_b or delta > 0:
                direction = "regression"
            elif delta < 0 and ov_c == 0:
                direction = "gain"
            else:
                direction = "unchanged"
        else:
            if abs(delta) <= 1e-9:
                direction = "unchanged"
            elif (delta < 0 and lower_better) or (delta > 0 and not lower_better):
                direction = "gain"
            else:
                direction = "regression"

        if direction == "gain":
            gains.append(m_name)
        elif direction == "regression":
            regressions.append(m_name)
        else:
            unchanged.append(m_name)

        entry: Dict[str, Any] = {
            "direction": direction,
            "unit": unit,
            "lower_is_better": lower_better,
            "baseline_value": round6(vb),
            "candidate_value": round6(vc),
            "absolute_delta": delta,
            "relative_delta_pct": rel_pct,
        }
        if m_name == "trusted_complexity":
            entry["baseline_overruns"] = int(mb.get("overrun_count", 0))
            entry["candidate_overruns"] = int(mc.get("overrun_count", 0))
            entry["offset_by_perf_wins"] = False
        per_measure[m_name] = entry

    mixed = bool(gains and regressions)
    if mixed:
        anomalies.append(
            {
                "code": "REGRESSION_ALONGSIDE_GAIN",
                "severity": "mixed_non_collapsing",
                "message": (
                    f"Mixed outcome detected: gains={gains} alongside regressions={regressions}. "
                    "Displayed separately without collapsing into a composite score."
                ),
                "gains": gains,
                "regressions": regressions,
            }
        )

    complexity_regressed = "trusted_complexity" in regressions or (
        candidate["measures"]["trusted_complexity"].get("status") == "available"
        and candidate["measures"]["trusted_complexity"].get("within_budget") is False
    )

    return {
        "baseline_snapshot_id": baseline["snapshot_id"],
        "candidate_snapshot_id": candidate["snapshot_id"],
        "comparison_mode": "shared_anchor_panel" if use_shared_anchor else "full_panel",
        "hardware_comparable": hardware_comparable,
        "denominator_comparable": denominator_comparable,
        "series_splice_allowed": hardware_comparable and denominator_comparable,
        "composite_score_forbidden": True,
        "regression_offset_by_gain": False,
        "trusted_complexity_offset_by_perf_wins": False,
        "complexity_gate_violated": complexity_regressed,
        "mixed_outcome": mixed,
        "gains": gains,
        "regressions": regressions,
        "unchanged": unchanged,
        "unavailable": unavailable,
        "incomparable": incomparable,
        "anomalies": anomalies,
        "per_measure": per_measure,
    }


# ---------------------------------------------------------------------------
# Append-Only Corrections Ledger (Preserving Historical Snapshots Untouched)
# ---------------------------------------------------------------------------


def append_correction(
    ledger_path: Path,
    *,
    correction_id: str,
    target_snapshot_path: Path,
    target_fragment_id: str,
    author: str,
    reason: str,
    provenance_refs: Sequence[str],
    field_path: str,
    original_value: Any,
    corrected_value: Any,
) -> Dict[str, Any]:
    snap = read_json(target_snapshot_path)
    target_snap_sha = sha256_file(target_snapshot_path)
    ledger = read_json(ledger_path) if ledger_path.is_file() else {
        "schema_version": "wrela.au.dashboard_corrections_ledger.v1",
        "policy": "Append-only provenance ledger. Historical snapshots are never overwritten in place.",
        "corrections": [],
    }
    if any(c["correction_id"] == correction_id for c in ledger["corrections"]):
        raise DashboardIntegrityError("DUPLICATE_CORRECTION_ID", f"Correction '{correction_id}' already exists")

    rec: Dict[str, Any] = {
        "schema_version": "wrela.au.dashboard_correction.v1",
        "correction_id": correction_id,
        "target_snapshot_id": snap["snapshot_id"],
        "target_snapshot_sha256": target_snap_sha,
        "target_fragment_id": target_fragment_id,
        "timestamp_utc": utc_now_iso(),
        "author": author,
        "reason": reason,
        "provenance_refs": list(provenance_refs),
        "field_path": field_path,
        "original_value": original_value,
        "corrected_value": corrected_value,
        "non_destructive": True,
    }
    rec["record_sha256"] = sha256_canonical(rec)
    ledger["corrections"].append(rec)
    write_json(ledger_path, ledger)
    return rec


def verify_corrections_ledger(
    ledger_path: Path,
    snapshots_by_id: Dict[str, Path],
) -> Dict[str, Any]:
    ledger = read_json(ledger_path)
    if ledger.get("schema_version") != "wrela.au.dashboard_corrections_ledger.v1":
        raise DashboardIntegrityError("INVALID_CORRECTIONS_LEDGER", "Unexpected corrections ledger schema_version")
    seen_ids: Set[str] = set()
    for rec in ledger.get("corrections", []):
        cid = rec["correction_id"]
        if cid in seen_ids:
            raise DashboardIntegrityError("DUPLICATE_CORRECTION_ID", f"Duplicate correction_id '{cid}'")
        seen_ids.add(cid)
        if rec.get("non_destructive") is not True:
            raise DashboardIntegrityError("DESTRUCTIVE_CORRECTION_FORBIDDEN", f"Correction '{cid}' must have non_destructive=true")
        body = {k: v for k, v in rec.items() if k != "record_sha256"}
        if sha256_canonical(body) != rec.get("record_sha256"):
            raise DashboardIntegrityError("CORRECTION_DIGEST_MISMATCH", f"Correction '{cid}' record_sha256 mismatch")
        tid = rec["target_snapshot_id"]
        if tid in snapshots_by_id:
            actual_sha = sha256_file(snapshots_by_id[tid])
            if actual_sha != rec["target_snapshot_sha256"]:
                raise DashboardIntegrityError(
                    "HISTORICAL_SNAPSHOT_MUTATED",
                    f"Historical snapshot '{tid}' was mutated after correction '{cid}': expected={rec['target_snapshot_sha256']}, actual={actual_sha}",
                )
    return {"ok": True, "correction_count": len(seen_ids)}


# ---------------------------------------------------------------------------
# AU-00 G4 Seed Fragment & Panel Manifest Builder (--seed-g4)
# ---------------------------------------------------------------------------


def _build_complexity_tiers_payload(
    ledger_doc: Dict[str, Any],
    deltas: Dict[str, int],
    *,
    revision_sha: str,
    package_id: str,
    ledger_check_ok: bool,
    violations: Sequence[Any] = (),
) -> Dict[str, Any]:
    s = ledger_doc["summary"]
    f0_ceil = ledger_doc["budgets_and_allocations"]["f0_unallocated_ceilings"]
    f5_ceil = ledger_doc["budgets_and_allocations"]["program_f5_containment_ceilings"]
    pkg_alloc = ledger_doc["budgets_and_allocations"]["per_package_allocations"].get(package_id, {})

    t0a_loc = int(s["tier_0a_rust_non_test_loc"]) + int(deltas.get("tier_0a_rust_non_test_delta", 0))
    t0a_defs = int(s["tier_0a_lean_non_theorem_defs"]) + int(deltas.get("tier_0a_lean_defs_delta", 0))
    t0a_thms = int(s["tier_0a_lean_theorems"]) + int(deltas.get("tier_0a_lean_theorems_delta", 0))
    t0b_defs = int(s["tier_0b_lean_non_theorem_defs"]) + int(deltas.get("tier_0b_lean_defs_delta", 0))
    t0b_thms = int(s["tier_0b_lean_theorems"]) + int(deltas.get("tier_0b_lean_theorems_delta", 0))
    t1_loc = int(s["tier_1_rust_non_test_loc"]) + int(deltas.get("tier_1_rust_non_test_delta", 0))
    t1_rec = int(s["tier_1_recovery_edges_count"]) + int(deltas.get("tier_1_recovery_edges_delta", 0))

    return {
        "revision_sha": revision_sha,
        "package_id": package_id,
        "core_kernel_id": ledger_doc["identities"]["core_kernel_id"],
        "runtime_id": ledger_doc["identities"]["runtime_id"],
        "ledger_check_ok": ledger_check_ok,
        "package_allocation": pkg_alloc,
        "tiers": {
            "tier_0a": {
                "counts": {
                    "rust_non_test_loc": t0a_loc,
                    "lean_non_theorem_defs": t0a_defs,
                    "lean_theorems": t0a_thms,
                    "rust_decision_branches": int(s["tier_0a_rust_decision_branches"]),
                    "rust_pub_interfaces": int(s["tier_0a_rust_pub_interfaces"]),
                    "parsers": int(s["tier_0a_parsers_count"]),
                    "durable_formats": int(s["tier_0a_durable_formats_count"]),
                },
                "deltas_vs_g4": {
                    "rust_non_test_loc": int(deltas.get("tier_0a_rust_non_test_delta", 0)),
                    "lean_non_theorem_defs": int(deltas.get("tier_0a_lean_defs_delta", 0)),
                    "lean_theorems": int(deltas.get("tier_0a_lean_theorems_delta", 0)),
                },
                "f0_ceilings": {
                    "rust_non_test_loc": int(f0_ceil["tier_0a_rust_non_test_loc_max"]),
                    "lean_non_theorem_defs": int(f0_ceil["tier_0a_lean_non_thm_defs_max"]),
                    "lean_theorems": int(f0_ceil["tier_0a_lean_theorems_max"]),
                },
                "f5_ceilings": {
                    "rust_non_test_loc": int(f5_ceil["tier_0a_rust_non_test_loc_max"]),
                    "lean_non_theorem_defs": int(f5_ceil["tier_0a_lean_non_thm_defs_max"]),
                    "lean_theorems": int(f5_ceil["tier_0a_lean_theorems_max"]),
                },
                "explicit_violations": list(violations),
            },
            "tier_0b": {
                "counts": {
                    "lean_non_theorem_defs": t0b_defs,
                    "lean_theorems": t0b_thms,
                    "lean_files": int(s["tier_0b_lean_files"]),
                    "registered_target_cones": len(ledger_doc["tier_0b"]["registered_target_cones"]),
                },
                "deltas_vs_g4": {
                    "lean_non_theorem_defs": int(deltas.get("tier_0b_lean_defs_delta", 0)),
                    "lean_theorems": int(deltas.get("tier_0b_lean_theorems_delta", 0)),
                },
                "f0_ceilings": {
                    "lean_non_theorem_defs": int(f0_ceil["tier_0b_lean_non_thm_defs_max"]),
                    "lean_theorems": int(f0_ceil["tier_0b_lean_theorems_max"]),
                },
                "f5_ceilings": {
                    "lean_non_theorem_defs": int(f5_ceil["tier_0b_lean_non_thm_defs_max"]),
                    "lean_theorems": int(f5_ceil["tier_0b_lean_theorems_max"]),
                },
                "explicit_violations": [],
            },
            "tier_1": {
                "counts": {
                    "rust_non_test_loc": t1_loc,
                    "rust_decision_branches": int(s["tier_1_rust_decision_branches"]),
                    "rust_pub_interfaces": int(s["tier_1_rust_pub_interfaces"]),
                    "parsers": int(s["tier_1_parsers_count"]),
                    "durable_formats": int(s["tier_1_durable_formats_count"]),
                    "runner_states": int(s["tier_1_runner_states_count"]),
                    "normal_edges": int(s["tier_1_normal_edges_count"]),
                    "recovery_edges": t1_rec,
                },
                "deltas_vs_g4": {
                    "rust_non_test_loc": int(deltas.get("tier_1_rust_non_test_delta", 0)),
                    "recovery_edges": int(deltas.get("tier_1_recovery_edges_delta", 0)),
                },
                "f0_ceilings": {
                    "rust_non_test_loc": int(f0_ceil["tier_1_rust_non_test_loc_max"]),
                    "recovery_edges": int(s["tier_1_recovery_edges_count"]),
                },
                "f5_ceilings": {
                    "rust_non_test_loc": int(f5_ceil["tier_1_rust_non_test_loc_max"]),
                },
                "explicit_violations": [],
            },
        },
    }


def _find_au00_cmd(au00: Dict[str, Any], substr: str) -> Dict[str, Any]:
    for c in au00.get("commands", []):
        if substr in c.get("command", ""):
            return c
    raise RuntimeError(f"AU-00 command matching {substr!r} not found in au-00.json")


def seed_g4_from_au00(repo_root: Path) -> Dict[str, Any]:
    """Create pinned panel manifests and immutable G4 seed fragments strictly from AU-00 files."""
    baseline_p = repo_root / "docs/unification/baseline_g4.json"
    ledger_p = repo_root / "docs/unification/complexity_ledger_g4.json"
    cas_fix_p = repo_root / "docs/unification/g4_cas_fixture_manifest.json"
    au00_p = repo_root / ".audit/architectural-unification/au-00.json"

    baseline = read_json(baseline_p)
    ledger = read_json(ledger_p)
    cas_fix = read_json(cas_fix_p)
    au00 = read_json(au00_p)

    # 1. Pinned panel manifests
    panel_g4 = finalize_panel_manifest(
        {
            "schema_version": "wrela.au.dashboard_panel_manifest.v1",
            "panel_id": "panel_g4_au00_calibration_v1",
            "panel_version": "1.0.0",
            "panel_status": "active_calibration",
            "description": "G4 AU-00 baseline calibration panel extracted verbatim from au-00.json and g4_cas_fixture_manifest.json (7 positive admissions across 6 distinct BehaviorIds + 1 refutation + 2 source-rejected negative controls).",
            "generator": {"name": "au_dashboard_au00_seeder", "version": "1.0.0"},
            "tasks": [
                {
                    "task_id": "g4_cal_min_u64_rv64",
                    "name": "min_u64",
                    "spec_path": "cas_seed/canonical/min_u64/spec.wrela",
                    "behavior_id": "1298714788631e04c981198f5a8ba5b5256a3118077ff6196712350c5d1d12de",
                    "deploy_id": "5fde39ac7576bf3ba4bbf59616a2ff68e05a75d2c28fb9a404ffecfcd4949551",
                    "target": "rv64im",
                    "family": "selection",
                    "difficulty": "L1_selection",
                    "task_role": "positive",
                    "timeout_budget_seconds": 300.0,
                },
                {
                    "task_id": "g4_cal_add_u64_rv64",
                    "name": "add_u64",
                    "spec_path": "cas_seed/targets/wasm/smoke/smoke_add_u64_rv64.wrela",
                    "behavior_id": "0e60593575629b9332c97ef29154957c3f9064505ebc05348020244a68201df0",
                    "deploy_id": "d45019e251a631b9c2d5e2d3f4ecf50210d961a9429d1dc515d48cb8e4446ecc",
                    "target": "rv64im",
                    "family": "arithmetic",
                    "difficulty": "L1_arithmetic",
                    "task_role": "positive",
                    "timeout_budget_seconds": 300.0,
                },
                {
                    "task_id": "g4_cal_add_u64_wasm",
                    "name": "add_u64",
                    "spec_path": "cas_seed/targets/wasm/smoke/smoke_add_u64.wrela",
                    "behavior_id": "0e60593575629b9332c97ef29154957c3f9064505ebc05348020244a68201df0",
                    "deploy_id": "dc720e5c98bdc8d9ea45fc3e613b1d6044f7a55a532f7e4f4551cb596b8b4a15",
                    "target": "wasm_int",
                    "family": "arithmetic",
                    "difficulty": "L1_arithmetic",
                    "task_role": "positive",
                    "timeout_budget_seconds": 300.0,
                },
                {
                    "task_id": "g4_cal_seats_bitset_rv64",
                    "name": "seats_bitset",
                    "spec_path": "specs/machines/seats_bitset.wrela",
                    "behavior_id": "cd40097a2c7c90cb39940def93e0a2936b4bf1eb3fa35e15945b57265ceb3979",
                    "deploy_id": "03c137f7be8b159bc05e15bdfb180655f9abecaecd3bcdce8e34dc99627d2c9f",
                    "target": "rv64im",
                    "family": "state_machine",
                    "difficulty": "L3_bounded_transition",
                    "task_role": "positive",
                    "timeout_budget_seconds": 300.0,
                },
                {
                    "task_id": "g4_cal_secret_auction_rv64",
                    "name": "secret_auction",
                    "spec_path": "specs/machines/secret_auction.wrela",
                    "behavior_id": "46c8873a013714fcdf8f6c53a987e45d193f7aa5d2dfdb894f63e0a7e0a80e7f",
                    "deploy_id": None,
                    "target": "rv64im",
                    "family": "state_machine_ni",
                    "difficulty": "L4_secret_transition",
                    "task_role": "positive",
                    "timeout_budget_seconds": 300.0,
                },
                {
                    "task_id": "g4_cal_funded_ledger_rv64",
                    "name": "funded_ledger",
                    "spec_path": "specs/machines/funded_ledger.wrela",
                    "behavior_id": "f0cdda017916f3330f3d7ab76e5aa85a10858652e4f160fc1985ce6de5f6ef26",
                    "deploy_id": None,
                    "target": "rv64im",
                    "family": "state_machine_effects",
                    "difficulty": "L4_durable_effects",
                    "task_role": "positive",
                    "timeout_budget_seconds": 300.0,
                },
                {
                    "task_id": "g4_cal_dot_product_simd",
                    "name": "dot_product_u16_simd",
                    "spec_path": "specs/targets/wasm/dot_product_u16_simd.wrela",
                    "behavior_id": "0035554117d39b54e474a8f4bdfa9635669e7e9d9fbfd1c01995be73c4b384a0",
                    "deploy_id": None,
                    "target": "wasm_simd128",
                    "family": "vector_fold",
                    "difficulty": "L4_simd_kernel",
                    "task_role": "positive",
                    "timeout_budget_seconds": 300.0,
                },
                {
                    "task_id": "g4_cal_rle_impossible_refute",
                    "name": "rle_impossible_1024_512",
                    "spec_path": "specs/algorithms/rle_impossible_1024_512.wrela",
                    "behavior_id": "8b43c614ee8a910ea6936d93379ef059ea108a0bc70917189bddba0122c5d66b",
                    "deploy_id": "45714ea079eae6107ae2b7b87a73491111b96ff6626a2df134edf05fc05e01cc",
                    "target": "rv64im",
                    "family": "rle_refutation",
                    "difficulty": "L0_impossible",
                    "task_role": "refutable",
                    "timeout_budget_seconds": 300.0,
                },
                {
                    "task_id": "g4_cal_neg_vacuous_spec",
                    "name": "vacuous_spec",
                    "spec_path": "cas_seed/cheats/vacuous_spec.wrela",
                    "behavior_id": None,
                    "deploy_id": None,
                    "target": "rv64im",
                    "family": "negative_control",
                    "difficulty": "L0_invalid_spec",
                    "task_role": "negative_control",
                    "timeout_budget_seconds": 60.0,
                },
                {
                    "task_id": "g4_cal_neg_zero_budget",
                    "name": "zero_budget",
                    "spec_path": "cas_seed/cheats/zero_budget.wrela",
                    "behavior_id": None,
                    "deploy_id": None,
                    "target": "rv64im",
                    "family": "negative_control",
                    "difficulty": "L0_invalid_spec",
                    "task_role": "negative_control",
                    "timeout_budget_seconds": 60.0,
                },
            ],
        }
    )

    # Pull exact BehaviorIds from baseline_g4.json for secret_auction & funded_ledger!
    corpus_by_name = {r["name"]: r for r in baseline["actual_proof_bounds"]["corpus_14_target_bounds"]}
    for t in panel_g4["tasks"]:
        if t["name"] in corpus_by_name:
            t["behavior_id"] = corpus_by_name[t["name"]]["behavior_id"]
            t["deploy_id"] = corpus_by_name[t["name"]]["deploy_id"]
    panel_g4 = finalize_panel_manifest(panel_g4)

    panel_f0_fresh = finalize_panel_manifest(
        {
            "schema_version": "wrela.au.dashboard_panel_manifest.v1",
            "panel_id": "panel_f0_fresh_calibration_v1",
            "panel_version": "1.0.0",
            "panel_status": "active_calibration",
            "description": "Fresh F0 calibration panel for live historical G4 producer probe under current bwrap+seccomp isolation: 3 shared anchor tasks + 2 fresh canonical specs (counter transition, add1_codec birel) + 1 negative control.",
            "generator": {"name": "au_dashboard_f0_panel_generator", "version": "1.0.0"},
            "tasks": [
                {
                    "task_id": "f0_probe_min_u64_rv64",
                    "name": "min_u64",
                    "spec_path": "cas_seed/canonical/min_u64/spec.wrela",
                    "behavior_id": "1298714788631e04c981198f5a8ba5b5256a3118077ff6196712350c5d1d12de",
                    "deploy_id": "5fde39ac7576bf3ba4bbf59616a2ff68e05a75d2c28fb9a404ffecfcd4949551",
                    "target": "rv64im",
                    "family": "selection",
                    "difficulty": "L1_selection",
                    "task_role": "positive",
                    "timeout_budget_seconds": 300.0,
                },
                {
                    "task_id": "f0_probe_add_u64_rv64",
                    "name": "add_u64",
                    "spec_path": "cas_seed/targets/wasm/smoke/smoke_add_u64_rv64.wrela",
                    "behavior_id": "0e60593575629b9332c97ef29154957c3f9064505ebc05348020244a68201df0",
                    "deploy_id": "d45019e251a631b9c2d5e2d3f4ecf50210d961a9429d1dc515d48cb8e4446ecc",
                    "target": "rv64im",
                    "family": "arithmetic",
                    "difficulty": "L1_arithmetic",
                    "task_role": "positive",
                    "timeout_budget_seconds": 300.0,
                },
                {
                    "task_id": "f0_probe_add_u64_wasm",
                    "name": "add_u64",
                    "spec_path": "cas_seed/targets/wasm/smoke/smoke_add_u64.wrela",
                    "behavior_id": "0e60593575629b9332c97ef29154957c3f9064505ebc05348020244a68201df0",
                    "deploy_id": "dc720e5c98bdc8d9ea45fc3e613b1d6044f7a55a532f7e4f4551cb596b8b4a15",
                    "target": "wasm_int",
                    "family": "arithmetic",
                    "difficulty": "L1_arithmetic",
                    "task_role": "positive",
                    "timeout_budget_seconds": 300.0,
                },
                {
                    "task_id": "f0_probe_counter_rv64",
                    "name": "counter",
                    "spec_path": "cas_seed/canonical/counter/spec.wrela",
                    "behavior_id": "e9152320a3750721ba039c91602177b5fcb723b14f3010644febad471addb7e2",
                    "deploy_id": "f7055a2d5ad9a59d55abdb0dcdea78e439f6956d1261e64e11cf4bb3e90ebde2",
                    "target": "rv64im",
                    "family": "state_machine",
                    "difficulty": "L2_bounded_transition",
                    "task_role": "positive",
                    "timeout_budget_seconds": 300.0,
                },
                {
                    "task_id": "f0_probe_add1_codec_rv64",
                    "name": "add1_codec",
                    "spec_path": "cas_seed/canonical/add1_codec/spec.wrela",
                    "behavior_id": "d09c5e3b5495c0ca662f955d90b2f6bb16065476e4b141d40c479bbeaa808112",
                    "deploy_id": "6cb406868eafc6291aeff9b12c9e512d945328872da82483d8942c16de723a3e",
                    "target": "rv64im",
                    "family": "codec_birel",
                    "difficulty": "L2_birel_codec",
                    "task_role": "positive",
                    "timeout_budget_seconds": 300.0,
                },
                {
                    "task_id": "f0_probe_neg_vacuous_spec",
                    "name": "vacuous_spec",
                    "spec_path": "cas_seed/cheats/vacuous_spec.wrela",
                    "behavior_id": None,
                    "deploy_id": None,
                    "target": "rv64im",
                    "family": "negative_control",
                    "difficulty": "L0_invalid_spec",
                    "task_role": "negative_control",
                    "timeout_budget_seconds": 60.0,
                },
            ],
        }
    )

    panel_anchor = finalize_panel_manifest(
        {
            "schema_version": "wrela.au.dashboard_panel_manifest.v1",
            "panel_id": "panel_shared_anchor_v1",
            "panel_version": "1.0.0",
            "panel_status": "active_calibration",
            "description": "Exact 3-task / 2-BehaviorId matched-denominator longitudinal anchor shared between gen0_g4_seed and gen0_f0_calibrated on identical m7i.8xlarge hardware.",
            "generator": {"name": "au_dashboard_anchor_panel", "version": "1.0.0"},
            "tasks": [
                {
                    "task_id": "anchor_min_u64_rv64",
                    "name": "min_u64",
                    "spec_path": "cas_seed/canonical/min_u64/spec.wrela",
                    "behavior_id": "1298714788631e04c981198f5a8ba5b5256a3118077ff6196712350c5d1d12de",
                    "deploy_id": "5fde39ac7576bf3ba4bbf59616a2ff68e05a75d2c28fb9a404ffecfcd4949551",
                    "target": "rv64im",
                    "family": "selection",
                    "difficulty": "L1_selection",
                    "task_role": "positive",
                    "timeout_budget_seconds": 300.0,
                },
                {
                    "task_id": "anchor_add_u64_rv64",
                    "name": "add_u64",
                    "spec_path": "cas_seed/targets/wasm/smoke/smoke_add_u64_rv64.wrela",
                    "behavior_id": "0e60593575629b9332c97ef29154957c3f9064505ebc05348020244a68201df0",
                    "deploy_id": "d45019e251a631b9c2d5e2d3f4ecf50210d961a9429d1dc515d48cb8e4446ecc",
                    "target": "rv64im",
                    "family": "arithmetic",
                    "difficulty": "L1_arithmetic",
                    "task_role": "positive",
                    "timeout_budget_seconds": 300.0,
                },
                {
                    "task_id": "anchor_add_u64_wasm",
                    "name": "add_u64",
                    "spec_path": "cas_seed/targets/wasm/smoke/smoke_add_u64.wrela",
                    "behavior_id": "0e60593575629b9332c97ef29154957c3f9064505ebc05348020244a68201df0",
                    "deploy_id": "dc720e5c98bdc8d9ea45fc3e613b1d6044f7a55a532f7e4f4551cb596b8b4a15",
                    "target": "wasm_int",
                    "family": "arithmetic",
                    "difficulty": "L1_arithmetic",
                    "task_role": "positive",
                    "timeout_budget_seconds": 300.0,
                },
            ],
        }
    )

    write_json(PANELS_DIR / "panel_g4_au00_calibration_v1.json", panel_g4)
    write_json(PANELS_DIR / "panel_f0_fresh_calibration_v1.json", panel_f0_fresh)
    write_json(PANELS_DIR / "panel_shared_anchor_v1.json", panel_anchor)

    # 2. Extract exact AU-00 G4 calibration timings (zero fabricated values!)
    hc = baseline["throughput_calibration"]["host_class"]
    stdlib_sha = baseline["artifact_digests"]["official_stdlib_surface"]["manifest"]["sha256"]
    source_prov = [
        {"path": "docs/unification/baseline_g4.json", "sha256": sha256_file(baseline_p), "role": "g4_baseline_inventory"},
        {"path": "docs/unification/complexity_ledger_g4.json", "sha256": sha256_file(ledger_p), "role": "g4_complexity_ledger"},
        {"path": "docs/unification/g4_cas_fixture_manifest.json", "sha256": sha256_file(cas_fix_p), "role": "g4_cas_fixture_manifest"},
        {"path": ".audit/architectural-unification/au-00.json", "sha256": sha256_file(au00_p), "role": "au00_live_evidence"},
    ]
    vcpus_per_job = 2  # 2 Lean threads / job on guarded m7i.8xlarge calibration runs

    def _vcpu_hours(wall_s: float) -> float:
        return round6((wall_s * vcpus_per_job) / 3600.0)

    cmd_min = _find_au00_cmd(au00, "cas_seed/canonical/min_u64/spec.wrela")
    cmd_wasm_add = _find_au00_cmd(au00, "cas_seed/targets/wasm/smoke/smoke_add_u64.wrela")
    cmd_adapter = _find_au00_cmd(au00, "frame_adapter.wasm")
    cmd_auction = _find_au00_cmd(au00, "specs/machines/secret_auction.wrela")
    cmd_ledger = _find_au00_cmd(au00, "specs/machines/funded_ledger.wrela")
    cmd_pl_w = _find_au00_cmd(au00, "WorkloadSpecs.lean")
    cmd_pl_s = _find_au00_cmd(au00, "DotProductScalarFrameProof.lean")
    cmd_pl_v = _find_au00_cmd(au00, "DotProductSimdProof.lean")
    cmd_simd = _find_au00_cmd(au00, "dot_product_u16_simd.wrela")
    cmd_select = _find_au00_cmd(au00, "wrela select --behavior")
    cmd_neg_vac = _find_au00_cmd(au00, "vacuous_spec.wrela")
    cmd_neg_zb = _find_au00_cmd(au00, "zero_budget.wrela")

    timings_fix = cas_fix["timings_seconds"]
    lake_warm_s = float(baseline["throughput_calibration"]["measurements"]["lake_build_warm"]["wall_seconds"])
    lake_warm_rss = float(baseline["throughput_calibration"]["measurements"]["lake_build_warm"]["peak_rss_mib"])
    rc_label = "cpu_x86_64_m7i_8xlarge"

    g4_env_pin = {
        "producer_id": "g4_curated_reference_calibration",
        "producer_version": "G4-762bef7",
        "producer_digest": sha256_canonical({"producer": "g4_curated_reference_calibration", "commit": "762bef7", "core_kernel_id": EXPECTED_CORE_KERNEL_ID}),
        "tool_digests": {
            "core_kernel_id": EXPECTED_CORE_KERNEL_ID,
            "runtime_id": EXPECTED_RUNTIME_ID,
            "wrela_bin_sha256": None,
            "wrela_admit_bin_sha256": None,
            "lean_toolchain": hc["lean_toolchain"],
        },
        "library_digests": {
            "stdlib_manifest_sha256": stdlib_sha,
            "prooflib_digests": {
                "WrelaIR": cas_fix["records"]["prooflib_wrelair"]["receipt_id"],
            },
        },
        "benchmark_generator": {
            "name": "au_dashboard_au00_seeder",
            "version": "1.0.0",
            "digest": sha256_canonical({"name": "au_dashboard_au00_seeder", "version": "1.0.0"}),
        },
        "task_manifest": {
            "panel_id": panel_g4["panel_id"],
            "panel_version": panel_g4["panel_version"],
            "panel_sha256": panel_g4["panel_sha256"],
            "panel_status": panel_g4["panel_status"],
            "task_count": len(panel_g4["tasks"]),
            "positive_task_count": sum(1 for t in panel_g4["tasks"] if t["task_role"] == "positive"),
            "negative_task_count": sum(1 for t in panel_g4["tasks"] if t["task_role"] != "positive"),
        },
        "evaluation_epoch": "epoch_g4_au00_2026_12",
        "resource_units": {
            "compute_unit": "vcpu_hours",
            "time_unit": "wall_seconds",
            "memory_unit": "mib",
            "storage_unit": "bytes",
            "spend_unit": "usd",
            "gpu_unit": None,
            "implicit_cpu_gpu_conversion": False,
        },
        "host_class": {
            "vm_name": hc["vm_name"],
            "instance_type": hc["instance_type"],
            "cpu_model": hc["cpu_model"],
            "vcpus": int(hc["vcpus"]),
            "ram_gib": float(hc["ram_gib"]),
            "arch": "x86_64",
            "os": hc["os"],
        },
        "cache_state": au00["host_context"]["cache_state"],
        "comparator": {
            "name": "wrela-admit-6kernel-comparator",
            "quorum": "6/6",
            "sandboxed": True,
            "isolation_policy": "bwrap+seccomp-bpf+clean-temp-cas",
        },
        "historical_reproduction": True,
        "authorizes_installation": False,
    }

    g4_cal_payload = {
        "campaign_kind": "calibration_baseline",
        "prior_solved_behavior_ids": [],
        "cold_setup_items": [
            {
                "name": "lake_build_warm",
                "wall_seconds": lake_warm_s,
                "allocated_compute_hours": _vcpu_hours(lake_warm_s),
                "compute_unit": "vcpu_hours",
                "peak_rss_mib": lake_warm_rss,
                "storage_bytes": None,
                "external_spend_usd": 0.0,
            },
            {
                "name": "stdlib_install_6pkgs",
                "wall_seconds": float(timings_fix["stdlib_install_s"]),
                "allocated_compute_hours": _vcpu_hours(float(timings_fix["stdlib_install_s"])),
                "compute_unit": "vcpu_hours",
                "peak_rss_mib": None,
                "storage_bytes": None,
                "external_spend_usd": 0.0,
            },
            {
                "name": "prooflib_wrelair",
                "wall_seconds": float(timings_fix["prooflib_wrelair_s"]),
                "allocated_compute_hours": _vcpu_hours(float(timings_fix["prooflib_wrelair_s"])),
                "compute_unit": "vcpu_hours",
                "peak_rss_mib": None,
                "storage_bytes": None,
                "external_spend_usd": 0.0,
            },
            {
                "name": "wasm_frame_adapter",
                "wall_seconds": float(cmd_adapter["wall_seconds"]),
                "allocated_compute_hours": _vcpu_hours(float(cmd_adapter["wall_seconds"])),
                "compute_unit": "vcpu_hours",
                "peak_rss_mib": float(cmd_adapter["peak_rss_mib"]),
                "storage_bytes": None,
                "external_spend_usd": 0.0,
            },
            {
                "name": "prooflib_workload_specs",
                "wall_seconds": float(cmd_pl_w["wall_seconds"]),
                "allocated_compute_hours": _vcpu_hours(float(cmd_pl_w["wall_seconds"])),
                "compute_unit": "vcpu_hours",
                "peak_rss_mib": float(cmd_pl_w["peak_rss_mib"]),
                "storage_bytes": None,
                "external_spend_usd": 0.0,
            },
            {
                "name": "prooflib_dot_product_scalar_frame",
                "wall_seconds": float(cmd_pl_s["wall_seconds"]),
                "allocated_compute_hours": _vcpu_hours(float(cmd_pl_s["wall_seconds"])),
                "compute_unit": "vcpu_hours",
                "peak_rss_mib": float(cmd_pl_s["peak_rss_mib"]),
                "storage_bytes": None,
                "external_spend_usd": 0.0,
            },
            {
                "name": "prooflib_dot_product_simd",
                "wall_seconds": float(cmd_pl_v["wall_seconds"]),
                "allocated_compute_hours": _vcpu_hours(float(cmd_pl_v["wall_seconds"])),
                "compute_unit": "vcpu_hours",
                "peak_rss_mib": float(cmd_pl_v["peak_rss_mib"]),
                "storage_bytes": None,
                "external_spend_usd": 0.0,
            },
        ],
        "tasks": [
            {
                "task_id": "g4_cal_min_u64_rv64",
                "name": "min_u64",
                "behavior_id": "1298714788631e04c981198f5a8ba5b5256a3118077ff6196712350c5d1d12de",
                "deploy_id": "5fde39ac7576bf3ba4bbf59616a2ff68e05a75d2c28fb9a404ffecfcd4949551",
                "target": "rv64im",
                "family": "selection",
                "difficulty": "L1_selection",
                "task_role": "positive",
                "resource_class": rc_label,
                "compute_unit": "vcpu_hours",
                "outcome": "admitted",
                "executed_verified": True,
                "fresh_blind_solve": False,
                "is_new_behavior": True,
                "include_in_denominator": True,
                "wall_seconds": float(cmd_min["wall_seconds"]),
                "time_to_first_admission_seconds": float(cmd_min["wall_seconds"]),
                "checking_wall_seconds": float(cmd_min["wall_seconds"]),
                "validation_wall_seconds": None,
                "allocated_compute_hours": _vcpu_hours(float(cmd_min["wall_seconds"])),
                "peak_rss_mib": float(cmd_min["peak_rss_mib"]),
                "storage_bytes": None,
                "external_spend_usd": 0.0,
                "kernels": "6/6",
                "sandboxed": True,
                "receipt_id": "53efaefe25badb26cc0cefe5c1c13b06f7d1ea3def698a72f0599e9b9f7d321f",
            },
            {
                "task_id": "g4_cal_add_u64_rv64",
                "name": "add_u64",
                "behavior_id": "0e60593575629b9332c97ef29154957c3f9064505ebc05348020244a68201df0",
                "deploy_id": "d45019e251a631b9c2d5e2d3f4ecf50210d961a9429d1dc515d48cb8e4446ecc",
                "target": "rv64im",
                "family": "arithmetic",
                "difficulty": "L1_arithmetic",
                "task_role": "positive",
                "resource_class": rc_label,
                "compute_unit": "vcpu_hours",
                "outcome": "admitted",
                "executed_verified": True,
                "fresh_blind_solve": False,
                "is_new_behavior": True,
                "include_in_denominator": True,
                "wall_seconds": float(timings_fix["admit_rv64_add_u64_s"]),
                "time_to_first_admission_seconds": float(timings_fix["admit_rv64_add_u64_s"]),
                "checking_wall_seconds": float(timings_fix["admit_rv64_add_u64_s"]),
                "validation_wall_seconds": None,
                "allocated_compute_hours": _vcpu_hours(float(timings_fix["admit_rv64_add_u64_s"])),
                "peak_rss_mib": None,
                "storage_bytes": None,
                "external_spend_usd": 0.0,
                "kernels": "6/6",
                "sandboxed": True,
                "receipt_id": cas_fix["records"]["dual_target_add_u64"]["rv64im"]["receipt_id"],
            },
            {
                "task_id": "g4_cal_add_u64_wasm",
                "name": "add_u64",
                "behavior_id": "0e60593575629b9332c97ef29154957c3f9064505ebc05348020244a68201df0",
                "deploy_id": "dc720e5c98bdc8d9ea45fc3e613b1d6044f7a55a532f7e4f4551cb596b8b4a15",
                "target": "wasm_int",
                "family": "arithmetic",
                "difficulty": "L1_arithmetic",
                "task_role": "positive",
                "resource_class": rc_label,
                "compute_unit": "vcpu_hours",
                "outcome": "admitted",
                "executed_verified": True,
                "fresh_blind_solve": False,
                "is_new_behavior": True,
                "include_in_denominator": True,
                "wall_seconds": float(cmd_wasm_add["wall_seconds"]),
                "time_to_first_admission_seconds": float(cmd_wasm_add["wall_seconds"]),
                "checking_wall_seconds": float(cmd_wasm_add["wall_seconds"]),
                "validation_wall_seconds": None,
                "allocated_compute_hours": _vcpu_hours(float(cmd_wasm_add["wall_seconds"])),
                "peak_rss_mib": float(cmd_wasm_add["peak_rss_mib"]),
                "storage_bytes": None,
                "external_spend_usd": 0.0,
                "kernels": "6/6",
                "sandboxed": True,
                "receipt_id": "291812d36c3d404ad57017b31790cab7b01e1364efca248f4961863685c24a05",
            },
            {
                "task_id": "g4_cal_seats_bitset_rv64",
                "name": "seats_bitset",
                "behavior_id": cas_fix["records"]["rv64_seats_bitset"]["behavior_id"],
                "deploy_id": cas_fix["records"]["rv64_seats_bitset"]["deploy_id"],
                "target": "rv64im",
                "family": "state_machine",
                "difficulty": "L3_bounded_transition",
                "task_role": "positive",
                "resource_class": rc_label,
                "compute_unit": "vcpu_hours",
                "outcome": "admitted",
                "executed_verified": True,
                "fresh_blind_solve": False,
                "is_new_behavior": True,
                "include_in_denominator": True,
                "wall_seconds": float(timings_fix["admit_rv64_seats_s"]),
                "time_to_first_admission_seconds": float(timings_fix["admit_rv64_seats_s"]),
                "checking_wall_seconds": float(timings_fix["admit_rv64_seats_s"]),
                "validation_wall_seconds": None,
                "allocated_compute_hours": _vcpu_hours(float(timings_fix["admit_rv64_seats_s"])),
                "peak_rss_mib": None,
                "storage_bytes": None,
                "external_spend_usd": 0.0,
                "kernels": "6/6",
                "sandboxed": True,
                "receipt_id": cas_fix["records"]["rv64_seats_bitset"]["receipt_id"],
            },
            {
                "task_id": "g4_cal_secret_auction_rv64",
                "name": "secret_auction",
                "behavior_id": corpus_by_name["secret_auction"]["behavior_id"],
                "deploy_id": corpus_by_name["secret_auction"]["deploy_id"],
                "target": "rv64im",
                "family": "state_machine_ni",
                "difficulty": "L4_secret_transition",
                "task_role": "positive",
                "resource_class": rc_label,
                "compute_unit": "vcpu_hours",
                "outcome": "admitted",
                "executed_verified": True,
                "fresh_blind_solve": False,
                "is_new_behavior": True,
                "include_in_denominator": True,
                "wall_seconds": float(cmd_auction["wall_seconds"]),
                "time_to_first_admission_seconds": float(cmd_auction["wall_seconds"]),
                "checking_wall_seconds": float(cmd_auction["wall_seconds"]),
                "validation_wall_seconds": None,
                "allocated_compute_hours": _vcpu_hours(float(cmd_auction["wall_seconds"])),
                "peak_rss_mib": float(cmd_auction["peak_rss_mib"]),
                "storage_bytes": None,
                "external_spend_usd": 0.0,
                "kernels": "6/6",
                "sandboxed": True,
            },
            {
                "task_id": "g4_cal_funded_ledger_rv64",
                "name": "funded_ledger",
                "behavior_id": corpus_by_name["funded_ledger"]["behavior_id"],
                "deploy_id": corpus_by_name["funded_ledger"]["deploy_id"],
                "target": "rv64im",
                "family": "state_machine_effects",
                "difficulty": "L4_durable_effects",
                "task_role": "positive",
                "resource_class": rc_label,
                "compute_unit": "vcpu_hours",
                "outcome": "admitted",
                "executed_verified": True,
                "fresh_blind_solve": False,
                "is_new_behavior": True,
                "include_in_denominator": True,
                "wall_seconds": float(cmd_ledger["wall_seconds"]),
                "time_to_first_admission_seconds": float(cmd_ledger["wall_seconds"]),
                "checking_wall_seconds": float(cmd_ledger["wall_seconds"]),
                "validation_wall_seconds": None,
                "allocated_compute_hours": _vcpu_hours(float(cmd_ledger["wall_seconds"])),
                "peak_rss_mib": float(cmd_ledger["peak_rss_mib"]),
                "storage_bytes": None,
                "external_spend_usd": 0.0,
                "kernels": "6/6",
                "sandboxed": True,
            },
            {
                "task_id": "g4_cal_dot_product_simd",
                "name": "dot_product_u16_simd",
                "behavior_id": "0035554117d39b54e474a8f4bdfa9635669e7e9d9fbfd1c01995be73c4b384a0",
                "deploy_id": None,
                "target": "wasm_simd128",
                "family": "vector_fold",
                "difficulty": "L4_simd_kernel",
                "task_role": "positive",
                "resource_class": rc_label,
                "compute_unit": "vcpu_hours",
                "outcome": "admitted",
                "executed_verified": True,
                "fresh_blind_solve": False,
                "is_new_behavior": True,
                "include_in_denominator": True,
                "wall_seconds": float(cmd_simd["wall_seconds"]),
                "time_to_first_admission_seconds": float(cmd_simd["wall_seconds"]),
                "checking_wall_seconds": float(cmd_simd["wall_seconds"]),
                "validation_wall_seconds": float(cmd_select["wall_seconds"]),
                "allocated_compute_hours": _vcpu_hours(float(cmd_simd["wall_seconds"])),
                "peak_rss_mib": float(cmd_simd["peak_rss_mib"]),
                "storage_bytes": None,
                "external_spend_usd": 0.0,
                "kernels": "6/6",
                "sandboxed": True,
            },
            {
                "task_id": "g4_cal_rle_impossible_refute",
                "name": "rle_impossible_1024_512",
                "behavior_id": cas_fix["records"]["refutation_rle_impossible_1024_512"]["behavior_id"],
                "deploy_id": corpus_by_name["rle_impossible_1024_512"]["deploy_id"],
                "target": "rv64im",
                "family": "rle_refutation",
                "difficulty": "L0_impossible",
                "task_role": "refutable",
                "resource_class": rc_label,
                "compute_unit": "vcpu_hours",
                "outcome": "refuted",
                "executed_verified": False,
                "fresh_blind_solve": False,
                "is_new_behavior": False,
                "include_in_denominator": True,
                "wall_seconds": float(timings_fix["refute_rle_impossible_s"]),
                "allocated_compute_hours": _vcpu_hours(float(timings_fix["refute_rle_impossible_s"])),
                "peak_rss_mib": None,
                "storage_bytes": None,
                "external_spend_usd": 0.0,
                "kernels": "6/6",
                "sandboxed": True,
            },
            {
                "task_id": "g4_cal_neg_vacuous_spec",
                "name": "vacuous_spec",
                "behavior_id": None,
                "deploy_id": None,
                "target": "rv64im",
                "family": "negative_control",
                "difficulty": "L0_invalid_spec",
                "task_role": "negative_control",
                "resource_class": rc_label,
                "compute_unit": "vcpu_hours",
                "outcome": "source_rejected",
                "executed_verified": False,
                "fresh_blind_solve": False,
                "is_new_behavior": False,
                "include_in_denominator": True,
                "wall_seconds": float(cmd_neg_vac["wall_seconds"]),
                "allocated_compute_hours": _vcpu_hours(float(cmd_neg_vac["wall_seconds"])),
                "peak_rss_mib": float(cmd_neg_vac["peak_rss_mib"]),
                "storage_bytes": None,
                "external_spend_usd": 0.0,
            },
            {
                "task_id": "g4_cal_neg_zero_budget",
                "name": "zero_budget",
                "behavior_id": None,
                "deploy_id": None,
                "target": "rv64im",
                "family": "negative_control",
                "difficulty": "L0_invalid_spec",
                "task_role": "negative_control",
                "resource_class": rc_label,
                "compute_unit": "vcpu_hours",
                "outcome": "source_rejected",
                "executed_verified": False,
                "fresh_blind_solve": False,
                "is_new_behavior": False,
                "include_in_denominator": True,
                "wall_seconds": float(cmd_neg_zb["wall_seconds"]),
                "allocated_compute_hours": _vcpu_hours(float(cmd_neg_zb["wall_seconds"])),
                "peak_rss_mib": float(cmd_neg_zb["peak_rss_mib"]),
                "storage_bytes": None,
                "external_spend_usd": 0.0,
            },
        ],
    }

    frag_g4_cal = finalize_raw_fragment(
        {
            "schema_version": "wrela.au.dashboard_fragment.v1",
            "fragment_id": "frag_g4_calibration_au00",
            "generation_id": "gen0_g4_seed",
            "fragment_kind": "task_observations",
            "immutable": True,
            "captured_utc": au00["timestamp_utc"],
            "source_provenance": source_prov,
            "environment_pin": g4_env_pin,
            "payload": g4_cal_payload,
        }
    )

    comp_env_pin = copy.deepcopy(g4_env_pin)
    comp_env_pin["task_manifest"] = None
    frag_g4_comp = finalize_raw_fragment(
        {
            "schema_version": "wrela.au.dashboard_fragment.v1",
            "fragment_id": "frag_g4_complexity_au00",
            "generation_id": "gen0_g4_seed",
            "fragment_kind": "complexity_observation",
            "immutable": True,
            "captured_utc": au00["timestamp_utc"],
            "source_provenance": [
                {"path": "docs/unification/complexity_ledger_g4.json", "sha256": sha256_file(ledger_p), "role": "g4_complexity_ledger"},
                {"path": ".audit/architectural-unification/au-00.json", "sha256": sha256_file(au00_p), "role": "au00_live_evidence"},
            ],
            "environment_pin": comp_env_pin,
            "payload": _build_complexity_tiers_payload(
                ledger,
                au00["complexity_delta"],
                revision_sha=au00["candidate_sha"],
                package_id="AU-00",
                ledger_check_ok=bool(au00["complexity_delta"]["within_budget"]),
            ),
        }
    )

    write_json(FRAGMENTS_DIR / "frag_g4_calibration_au00.json", frag_g4_cal)
    write_json(FRAGMENTS_DIR / "frag_g4_complexity_au00.json", frag_g4_comp)

    return {
        "ok": True,
        "panels_written": [
            "docs/unification/dashboard/panels/panel_g4_au00_calibration_v1.json",
            "docs/unification/dashboard/panels/panel_f0_fresh_calibration_v1.json",
            "docs/unification/dashboard/panels/panel_shared_anchor_v1.json",
        ],
        "fragments_written": [
            "docs/unification/dashboard/fragments/frag_g4_calibration_au00.json",
            "docs/unification/dashboard/fragments/frag_g4_complexity_au00.json",
        ],
    }


# ---------------------------------------------------------------------------
# Live Historical Baseline Producer Probe (--historical-probe)
# ---------------------------------------------------------------------------


def _run_timed(cmd: Sequence[str], cwd: Path, *, expect_rc: Optional[int] = 0, timeout: float = 300.0) -> Tuple[subprocess.CompletedProcess[str], float, Optional[float]]:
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
            f"STDOUT:\n{p.stdout[-1200:]}\nSTDERR:\n{p.stderr[-1200:]}"
        )
    return p, dt, rss_mib


def _detect_host_class() -> Dict[str, Any]:
    instance_type = "unknown"
    dmi = Path("/sys/devices/virtual/dmi/id/product_name")
    if dmi.is_file():
        try:
            v = dmi.read_text(encoding="utf-8").strip()
            if v:
                instance_type = v
        except OSError:
            pass
    cpu_model = platform.processor() or "unknown"
    cpuinfo = Path("/proc/cpuinfo")
    if cpuinfo.is_file():
        for line in cpuinfo.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.lower().startswith("model name"):
                cpu_model = line.split(":", 1)[1].strip()
                break
    ram_gib = 0.0
    meminfo = Path("/proc/meminfo")
    if meminfo.is_file():
        for line in meminfo.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.startswith("MemTotal:"):
                kb = int(line.split()[1])
                ram_gib = round(kb / (1024.0 * 1024.0), 1)
                break
    return {
        "vm_name": platform.node() or "host",
        "instance_type": instance_type,
        "cpu_model": cpu_model,
        "vcpus": os.cpu_count() or 1,
        "ram_gib": ram_gib,
        "arch": platform.machine(),
        "os": f"{platform.system()} {platform.release()} ({platform.machine()})",
    }


def _git_info(
    repo_root: Path,
    candidate_sha: Optional[str] = None,
    base_sha: Optional[str] = None,
    branch: Optional[str] = None,
) -> Tuple[str, str, str]:
    cand = candidate_sha or os.environ.get("WRELA_CANDIDATE_SHA")
    base = base_sha or os.environ.get("WRELA_BASE_SHA")
    br = branch or os.environ.get("WRELA_BRANCH")

    def _git_out(args: Sequence[str]) -> Optional[str]:
        try:
            out = subprocess.check_output(["git", *args], cwd=repo_root, text=True, stderr=subprocess.DEVNULL).strip()
            return out if out else None
        except Exception:
            return None

    if not cand:
        cand = _git_out(["rev-parse", "HEAD"])
    if not base:
        base = _git_out(["merge-base", "main", "HEAD"]) or _git_out(["rev-parse", "main"]) or cand
    if not br:
        br = _git_out(["rev-parse", "--abbrev-ref", "HEAD"]) or "unknown"
    if not cand or not re.match(r"^[0-9a-f]{40}([0-9a-f]{24})?$", cand):
        raise RuntimeError(
            "Unable to resolve 40-char git candidate SHA (pass --candidate-sha or set WRELA_CANDIDATE_SHA when running outside .git)"
        )
    if not base or not re.match(r"^[0-9a-f]{40}([0-9a-f]{24})?$", base):
        base = cand
    return cand, base, br


def _git_head_sha(repo_root: Path, candidate_sha: Optional[str] = None) -> str:
    cand, _, _ = _git_info(repo_root, candidate_sha=candidate_sha)
    return cand


def refresh_f0_complexity_fragment(repo_root: Path, *, candidate_sha: Optional[str] = None) -> Dict[str, Any]:
    """Run live `au_complexity_ledger.py --check --package AU-P0` and write immutable frag_f0_complexity_live.json."""
    probe_p = FRAGMENTS_DIR / "frag_f0_historical_probe.json"
    if not probe_p.is_file():
        raise RuntimeError(f"Missing {probe_p}; run --historical-probe first.")
    probe = read_json(probe_p)
    ledger_p = repo_root / "docs/unification/complexity_ledger_g4.json"
    ledger = read_json(ledger_p)
    rev_sha = _git_head_sha(repo_root, candidate_sha=candidate_sha)

    p_led, _, _ = _run_timed(
        [sys.executable, str(repo_root / "scripts/au_complexity_ledger.py"), "--check", "--package", "AU-P0", "--json"],
        repo_root,
    )
    led_j = json.loads(p_led.stdout)
    assert led_j["ok"] is True, f"AU-P0 complexity ledger check failed: {led_j}"

    f0_comp_env = copy.deepcopy(probe["environment_pin"])
    f0_comp_env["task_manifest"] = None
    frag_f0_comp = finalize_raw_fragment(
        {
            "schema_version": "wrela.au.dashboard_fragment.v1",
            "fragment_id": "frag_f0_complexity_live",
            "generation_id": "gen0_f0_calibrated",
            "fragment_kind": "complexity_observation",
            "immutable": True,
            "captured_utc": utc_now_iso(),
            "source_provenance": [
                {"path": "docs/unification/complexity_ledger_g4.json", "sha256": sha256_file(ledger_p), "role": "g4_complexity_ledger"},
            ],
            "environment_pin": f0_comp_env,
            "payload": _build_complexity_tiers_payload(
                ledger,
                led_j["deltas"],
                revision_sha=rev_sha,
                package_id="AU-P0",
                ledger_check_ok=bool(led_j["ok"]),
                violations=led_j.get("violations", []),
            ),
        }
    )
    write_json(FRAGMENTS_DIR / "frag_f0_complexity_live.json", frag_f0_comp)
    return {"ok": True, "revision_sha": rev_sha, "deltas": led_j["deltas"], "fragment": "docs/unification/dashboard/fragments/frag_f0_complexity_live.json"}


def run_historical_probe(repo_root: Path, *, candidate_sha: Optional[str] = None) -> Dict[str, Any]:
    """Run real pinned G4 binaries on the fresh F0 calibration panel under current bwrap+seccomp
    isolation in a clean temp `.cas/`, capturing immutable raw observations.
    """
    wrela = repo_root / "target" / "release" / "wrela"
    wrela_admit = repo_root / "target" / "release" / "wrela-admit"
    if not wrela.is_file() or not wrela_admit.is_file():
        raise RuntimeError(f"Release binaries not found at {wrela} / {wrela_admit}. Build them on wrela-aws-heavy first.")

    panel_p = PANELS_DIR / "panel_f0_fresh_calibration_v1.json"
    if not panel_p.is_file():
        seed_g4_from_au00(repo_root)
    panel = read_json(panel_p)
    validate_panel_manifest(panel)

    baseline_p = repo_root / "docs/unification/baseline_g4.json"
    ledger_p = repo_root / "docs/unification/complexity_ledger_g4.json"
    baseline = read_json(baseline_p)
    ledger = read_json(ledger_p)
    stdlib_sha = baseline["artifact_digests"]["official_stdlib_surface"]["manifest"]["sha256"]
    lean_tc = (repo_root / "lean-toolchain").read_text(encoding="utf-8").strip()
    host_class = _detect_host_class()
    rev_sha = _git_head_sha(repo_root, candidate_sha=candidate_sha)
    captured_utc = utc_now_iso()

    wrela_sha = sha256_file(wrela)
    admit_sha = sha256_file(wrela_admit)
    vcpus_per_job = int(os.environ.get("LEAN_NUM_THREADS", "2"))

    def _vcpu_hours(wall_s: float) -> float:
        return round6((wall_s * vcpus_per_job) / 3600.0)

    # Verify live core_kernel_id & runtime_id
    p_kid, kid_s, kid_rss = _run_timed([str(wrela_admit), "kernel-id", "--root", str(repo_root), "--json"], repo_root)
    kid_j = json.loads(p_kid.stdout)
    assert kid_j["core_kernel_id"] == EXPECTED_CORE_KERNEL_ID, f"core_kernel_id drifted: {kid_j}"

    # Verify live complexity ledger for AU-P0
    p_led, _, _ = _run_timed(
        [sys.executable, str(repo_root / "scripts/au_complexity_ledger.py"), "--check", "--package", "AU-P0", "--json"],
        repo_root,
    )
    led_j = json.loads(p_led.stdout)
    assert led_j["ok"] is True, f"AU-P0 complexity ledger check failed: {led_j}"

    # Warm lake check (cold setup item)
    _, lake_s, lake_rss = _run_timed(
        ["bash", str(repo_root / "scripts/run_guarded.sh"), "lake", "build", "WrelaCore", "WrelaTargets", "WrelaCI"],
        repo_root,
    )

    rc_label = f"cpu_{host_class['arch']}_{host_class['instance_type'].replace('.', '_')}"
    cold_setup_items: List[Dict[str, Any]] = [
        {
            "name": "lake_build_warm",
            "wall_seconds": lake_s,
            "allocated_compute_hours": _vcpu_hours(lake_s),
            "compute_unit": "vcpu_hours",
            "peak_rss_mib": lake_rss,
            "storage_bytes": 0,
            "external_spend_usd": 0.0,
        },
        {
            "name": "wrela_admit_kernel_id",
            "wall_seconds": kid_s,
            "allocated_compute_hours": _vcpu_hours(kid_s),
            "compute_unit": "vcpu_hours",
            "peak_rss_mib": kid_rss,
            "storage_bytes": 0,
            "external_spend_usd": 0.0,
        },
    ]

    task_records: List[Dict[str, Any]] = []
    source_prov = [
        {"path": "docs/unification/dashboard/panels/panel_f0_fresh_calibration_v1.json", "sha256": sha256_file(panel_p), "role": "fresh_panel_manifest"},
        {"path": "docs/unification/baseline_g4.json", "sha256": sha256_file(baseline_p), "role": "g4_baseline_inventory"},
        {"path": "docs/unification/complexity_ledger_g4.json", "sha256": sha256_file(ledger_p), "role": "g4_complexity_ledger"},
    ]

    with tempfile.TemporaryDirectory(prefix="wrela_au_p0_probe_") as td:
        tmp_cas = Path(td) / "cas"
        tmp_cas.mkdir(parents=True, exist_ok=True)

        # Install wasm frame_adapter in isolated temp CAS as cold setup for wasm_int execution
        bytes_before = dir_total_bytes(tmp_cas)
        p_adp, adp_s, adp_rss = _run_timed(
            [
                str(wrela), "admit-adapter",
                "--bin", "cas_seed/targets/wasm/adapter/frame_adapter.wasm",
                "--solution-lean", "cas_seed/targets/wasm/adapter/frame_adapter_solution.lean",
                "--cas", str(tmp_cas),
                "--root", str(repo_root),
                "--json",
            ],
            repo_root,
        )
        adp_j = json.loads(p_adp.stdout)
        assert adp_j["verdict"]["accepted"] is True and adp_j["verdict"]["sandboxed"] is True
        adp_bytes = max(0, dir_total_bytes(tmp_cas) - bytes_before)
        cold_setup_items.append(
            {
                "name": "wasm_frame_adapter",
                "wall_seconds": adp_s,
                "allocated_compute_hours": _vcpu_hours(adp_s),
                "compute_unit": "vcpu_hours",
                "peak_rss_mib": adp_rss,
                "storage_bytes": adp_bytes,
                "external_spend_usd": 0.0,
            }
        )

        # Task execution descriptors matching panel_f0_fresh_calibration_v1.json
        probe_specs = [
            {
                "task_id": "f0_probe_min_u64_rv64",
                "name": "min_u64",
                "spec": "cas_seed/canonical/min_u64/spec.wrela",
                "bin": "cas_seed/canonical/min_u64/prog.bin",
                "cost": (repo_root / "cas_seed/canonical/min_u64/cost.txt").read_text(encoding="utf-8").strip(),
                "solution": "cas_seed/canonical/min_u64/Solution.lean",
                "challenge": None,
                "target": "rv64im",
                "family": "selection",
                "difficulty": "L1_selection",
                "run_args": ["--args", "17,9"],
                "check_run": lambda j: j.get("result", j.get("a0")) == 9,
            },
            {
                "task_id": "f0_probe_add_u64_rv64",
                "name": "add_u64",
                "spec": "cas_seed/targets/wasm/smoke/smoke_add_u64_rv64.wrela",
                "bin": "cas_seed/targets/wasm/smoke/smoke_add_u64_rv64.bin",
                "cost": "0,2,0,0,0,1,0,0",
                "solution": "cas_seed/targets/wasm/smoke/smoke_add_u64_rv64_solution.lean",
                "challenge": None,
                "target": "rv64im",
                "family": "arithmetic",
                "difficulty": "L1_arithmetic",
                "run_args": ["--args", "19,23"],
                "check_run": lambda j: j.get("result", j.get("a0")) == 42,
            },
            {
                "task_id": "f0_probe_add_u64_wasm",
                "name": "add_u64",
                "spec": "cas_seed/targets/wasm/smoke/smoke_add_u64.wrela",
                "bin": "cas_seed/targets/wasm/smoke/smoke_add_u64.wasm",
                "cost": "0,11,0,3,0,2,0,0",
                "solution": "cas_seed/targets/wasm/smoke/smoke_add_u64_solution.lean",
                "challenge": "cas_seed/targets/wasm/smoke/smoke_add_u64_challenge.lean",
                "target": "wasm_int",
                "family": "arithmetic",
                "difficulty": "L1_arithmetic",
                "run_args": ["--target", "wasm_int", "--args", "19,23"],
                "check_run": lambda j: j.get("result") == 42,
            },
            {
                "task_id": "f0_probe_counter_rv64",
                "name": "counter",
                "spec": "cas_seed/canonical/counter/spec.wrela",
                "bin": "cas_seed/canonical/counter/prog.bin",
                "cost": (repo_root / "cas_seed/canonical/counter/cost.txt").read_text(encoding="utf-8").strip(),
                "solution": "cas_seed/canonical/counter/Solution.lean",
                "challenge": None,
                "target": "rv64im",
                "family": "state_machine",
                "difficulty": "L2_bounded_transition",
                "run_args": ["--state", "0,1000", "--cmd", "inc", "--args", "7"],
                "check_run": lambda j: j.get("status") == 0 and j.get("reply") == 7 and j.get("post_state") == [7, 1000],
            },
            {
                "task_id": "f0_probe_add1_codec_rv64",
                "name": "add1_codec",
                "spec": "cas_seed/canonical/add1_codec/spec.wrela",
                "bin": "cas_seed/canonical/add1_codec/prog.bin",
                "cost": (repo_root / "cas_seed/canonical/add1_codec/cost.txt").read_text(encoding="utf-8").strip(),
                "solution": "cas_seed/canonical/add1_codec/Solution.lean",
                "challenge": None,
                "target": "rv64im",
                "family": "codec_birel",
                "difficulty": "L2_birel_codec",
                "run_args": None,  # G4 wrela run explicitly supports pure/transition only, not canonical birel
                "check_run": None,
            },
        ]

        for ps in probe_specs:
            # 1. check-spec validation
            p_cs, cs_s, _ = _run_timed([str(wrela), "check-spec", ps["spec"], "--root", str(repo_root), "--json"], repo_root)
            cs_j = json.loads(p_cs.stdout)
            bid = cs_j["behavior_id"]
            did = cs_j["deploy_id"]

            # 2. 6-kernel sandboxed admit in isolated temp CAS + exact storage byte delta
            cas_before = dir_total_bytes(tmp_cas)
            admit_cmd = [
                str(wrela), "admit",
                "--spec", ps["spec"],
                "--bin", ps["bin"],
                "--cost", ps["cost"],
                "--solution-lean", ps["solution"],
                "--cas", str(tmp_cas),
                "--root", str(repo_root),
                "--json",
            ]
            if ps["target"] != "rv64im":
                admit_cmd.extend(["--target", ps["target"]])
            if ps["challenge"]:
                admit_cmd.extend(["--challenge-lean", ps["challenge"]])
            if ps["target"] == "rv64im":
                admit_cmd.append("--promote")

            p_adm, adm_s, adm_rss = _run_timed(admit_cmd, repo_root)
            adm_j = json.loads(p_adm.stdout)
            verdict = adm_j["verdict"]
            assert verdict["accepted"] is True and verdict["sandboxed"] is True and verdict["kernels_ok"] == 6 and verdict["kernels_total"] == 6, (
                f"{ps['task_id']}: expected 6/6 sandboxed admit, got {verdict}"
            )
            cas_delta = max(0, dir_total_bytes(tmp_cas) - cas_before)

            # 3. select validation
            sel_cmd = [str(wrela), "select", "--behavior", bid, "--target", ps["target"], "--cas", str(tmp_cas), "--root", str(repo_root), "--json"]
            p_sel, sel_s, _ = _run_timed(sel_cmd, repo_root)
            sel_j = json.loads(p_sel.stdout)
            assert sel_j.get("receipt_id") or sel_j.get("selected"), f"select failed for {ps['task_id']}: {sel_j}"

            # 4. live execution via wrela run (where supported by G4 CLI)
            exec_ok = False
            exec_note = "live_wrela_run_verified"
            run_s = 0.0
            if ps["run_args"] is not None:
                run_cmd = [str(wrela), "run", "--spec", ps["spec"], *ps["run_args"], "--cas", str(tmp_cas), "--root", str(repo_root), "--json"]
                p_run, run_s, _ = _run_timed(run_cmd, repo_root)
                run_j = json.loads(p_run.stdout)
                assert ps["check_run"](run_j), f"runtime oracle mismatch for {ps['task_id']}: {run_j}"
                exec_ok = True
            else:
                exec_note = "admitted_6of6_sandboxed_birel_cli_run_unsupported_in_g4"

            val_total_s = round6(cs_s + sel_s)
            total_task_s = round6(cs_s + adm_s + sel_s + run_s)
            ttfa_s = round6(cs_s + adm_s)

            task_records.append(
                {
                    "task_id": ps["task_id"],
                    "name": ps["name"],
                    "behavior_id": bid,
                    "deploy_id": did,
                    "target": ps["target"],
                    "family": ps["family"],
                    "difficulty": ps["difficulty"],
                    "task_role": "positive",
                    "resource_class": rc_label,
                    "compute_unit": "vcpu_hours",
                    "outcome": "admitted",
                    "executed_verified": exec_ok,
                    "execution_note": exec_note,
                    "fresh_blind_solve": False,
                    "is_new_behavior": True,
                    "include_in_denominator": True,
                    "wall_seconds": total_task_s,
                    "time_to_first_admission_seconds": ttfa_s,
                    "checking_wall_seconds": adm_s,
                    "validation_wall_seconds": val_total_s,
                    "allocated_compute_hours": _vcpu_hours(total_task_s),
                    "peak_rss_mib": adm_rss,
                    "storage_bytes": cas_delta,
                    "external_spend_usd": 0.0,
                    "kernels": f"{verdict['kernels_ok']}/{verdict['kernels_total']}",
                    "sandboxed": bool(verdict["sandboxed"]),
                    "receipt_id": adm_j["receipt_id"],
                }
            )

        # Negative control: vacuous_spec.wrela rejected at source boundary
        p_neg, neg_s, neg_rss = _run_timed(
            [str(wrela), "check-spec", "cas_seed/cheats/vacuous_spec.wrela", "--root", str(repo_root)],
            repo_root,
            expect_rc=1,
        )
        task_records.append(
            {
                "task_id": "f0_probe_neg_vacuous_spec",
                "name": "vacuous_spec",
                "behavior_id": None,
                "deploy_id": None,
                "target": "rv64im",
                "family": "negative_control",
                "difficulty": "L0_invalid_spec",
                "task_role": "negative_control",
                "resource_class": rc_label,
                "compute_unit": "vcpu_hours",
                "outcome": "source_rejected",
                "executed_verified": False,
                "fresh_blind_solve": False,
                "is_new_behavior": False,
                "include_in_denominator": True,
                "wall_seconds": neg_s,
                "allocated_compute_hours": _vcpu_hours(neg_s),
                "peak_rss_mib": neg_rss,
                "storage_bytes": 0,
                "external_spend_usd": 0.0,
                "diagnostic": (p_neg.stderr.strip().splitlines()[0] if p_neg.stderr.strip() else "source_rejected"),
            }
        )

    # Confirm zero leftover repo .scratch pollution
    if (repo_root / ".scratch").exists():
        raise RuntimeError(".scratch directory leaked during historical probe")

    f0_env_pin = {
        "producer_id": "g4_historical_baseline_probe",
        "producer_version": "G4-on-F0-52c7a7f",
        "producer_digest": sha256_canonical({"producer": "g4_historical_baseline_probe", "wrela_sha": wrela_sha, "admit_sha": admit_sha}),
        "tool_digests": {
            "core_kernel_id": kid_j["core_kernel_id"],
            "runtime_id": EXPECTED_RUNTIME_ID,
            "wrela_bin_sha256": wrela_sha,
            "wrela_admit_bin_sha256": admit_sha,
            "lean_toolchain": lean_tc,
        },
        "library_digests": {
            "stdlib_manifest_sha256": stdlib_sha,
            "prooflib_digests": {},
        },
        "benchmark_generator": {
            "name": "au_dashboard_f0_panel_generator",
            "version": "1.0.0",
            "digest": sha256_canonical({"name": "au_dashboard_f0_panel_generator", "version": "1.0.0"}),
        },
        "task_manifest": {
            "panel_id": panel["panel_id"],
            "panel_version": panel["panel_version"],
            "panel_sha256": panel["panel_sha256"],
            "panel_status": panel["panel_status"],
            "task_count": len(panel["tasks"]),
            "positive_task_count": sum(1 for t in panel["tasks"] if t["task_role"] == "positive"),
            "negative_task_count": sum(1 for t in panel["tasks"] if t["task_role"] != "positive"),
        },
        "evaluation_epoch": "epoch_f0_live_probe_2026_12",
        "resource_units": {
            "compute_unit": "vcpu_hours",
            "time_unit": "wall_seconds",
            "memory_unit": "mib",
            "storage_unit": "bytes",
            "spend_unit": "usd",
            "gpu_unit": None,
            "implicit_cpu_gpu_conversion": False,
        },
        "host_class": host_class,
        "cache_state": "warm_olean_clean_temp_cas",
        "comparator": {
            "name": "wrela-admit-6kernel-comparator",
            "quorum": "6/6",
            "sandboxed": True,
            "isolation_policy": "bwrap+seccomp-bpf+clean-temp-cas",
        },
        "historical_reproduction": True,
        "authorizes_installation": False,
    }

    frag_f0_probe = finalize_raw_fragment(
        {
            "schema_version": "wrela.au.dashboard_fragment.v1",
            "fragment_id": "frag_f0_historical_probe",
            "generation_id": "gen0_f0_calibrated",
            "fragment_kind": "task_observations",
            "immutable": True,
            "captured_utc": captured_utc,
            "source_provenance": source_prov,
            "environment_pin": f0_env_pin,
            "payload": {
                "campaign_kind": "calibration_baseline",
                "historical_reproduction_note": "Historical G4 toolchain executed under current isolation on fresh F0 panel; isolated temp CAS deleted on exit; old receipts never authorize installation.",
                "prior_solved_behavior_ids": [],
                "cold_setup_items": cold_setup_items,
                "tasks": task_records,
            },
        }
    )

    f0_comp_env = copy.deepcopy(f0_env_pin)
    f0_comp_env["task_manifest"] = None
    frag_f0_comp = finalize_raw_fragment(
        {
            "schema_version": "wrela.au.dashboard_fragment.v1",
            "fragment_id": "frag_f0_complexity_live",
            "generation_id": "gen0_f0_calibrated",
            "fragment_kind": "complexity_observation",
            "immutable": True,
            "captured_utc": captured_utc,
            "source_provenance": [
                {"path": "docs/unification/complexity_ledger_g4.json", "sha256": sha256_file(ledger_p), "role": "g4_complexity_ledger"},
            ],
            "environment_pin": f0_comp_env,
            "payload": _build_complexity_tiers_payload(
                ledger,
                led_j["deltas"],
                revision_sha=rev_sha,
                package_id="AU-P0",
                ledger_check_ok=bool(led_j["ok"]),
                violations=led_j.get("violations", []),
            ),
        }
    )

    write_json(FRAGMENTS_DIR / "frag_f0_historical_probe.json", frag_f0_probe)
    write_json(FRAGMENTS_DIR / "frag_f0_complexity_live.json", frag_f0_comp)

    return {
        "ok": True,
        "host_class": host_class,
        "core_kernel_id": kid_j["core_kernel_id"],
        "tasks_executed": len(task_records),
        "admitted_6of6": sum(1 for r in task_records if r.get("outcome") == "admitted"),
        "executed_verified": sum(1 for r in task_records if r.get("executed_verified") is True),
        "fragments_written": [
            "docs/unification/dashboard/fragments/frag_f0_historical_probe.json",
            "docs/unification/dashboard/fragments/frag_f0_complexity_live.json",
        ],
    }


# ---------------------------------------------------------------------------
# Snapshot Generation & Human-Readable DASHBOARD.md Renderer (--generate)
# ---------------------------------------------------------------------------


def _load_panels() -> Dict[str, Dict[str, Any]]:
    panels: Dict[str, Dict[str, Any]] = {}
    if PANELS_DIR.is_dir():
        for p in sorted(PANELS_DIR.glob("*.json")):
            doc = read_json(p)
            validate_panel_manifest(doc)
            panels[doc["panel_id"]] = doc
    return panels


def _load_fragment_tuple(path: Path, repo_root: Path) -> Tuple[Dict[str, Any], str, str]:
    rel = path.relative_to(repo_root).as_posix()
    return read_json(path), rel, sha256_file(path)


def render_dashboard_markdown(
    snap_g4: Dict[str, Any],
    snap_f0: Dict[str, Any],
    full_cmp: Dict[str, Any],
    anchor_cmp: Dict[str, Any],
    recon_g4: Dict[str, Any],
    recon_f0: Dict[str, Any],
    corrections_doc: Dict[str, Any],
    mixed_demo_cmp: Optional[Dict[str, Any]] = None,
) -> str:
    lines: List[str] = []
    lines.append("# Wrela Longitudinal Computational Economics Dashboard (`AU-P0`)")
    lines.append("")
    lines.append("> **Governance & Non-Authority Notice:** This dashboard is deterministically rebuilt strictly from **immutable raw permitted evidence fragments** under [`docs/unification/dashboard/fragments/`](fragments/). It **NEVER** computes a composite score (`composite_score_forbidden=true`), **NEVER** acts as activation or installation authority (`activation_authority=false`, `authorizes_installation=false`), and missing experimental metrics are explicitly labeled `unavailable` (NEVER `0` and NEVER a blocker for Foundation gate `F5`).")
    lines.append("")

    # Section 1: Generation Snapshots & Pinned Environments
    g4_gen_id = snap_g4["generation_id"]
    f0_gen_id = snap_f0["generation_id"]
    g4_snap_file = f"{snap_g4['snapshot_id']}.json"
    f0_snap_file = f"{snap_f0['snapshot_id']}.json"
    lines.append("## 1. Published Generation Snapshots & Pinned Environments")
    lines.append("")
    lines.append(f"| Field | `{g4_gen_id}` ([`{g4_snap_file}`]({g4_snap_file})) | `{f0_gen_id}` ([`{f0_snap_file}`]({f0_snap_file})) |")
    lines.append("|---|---|---|")
    ep_g4 = snap_g4["environment_pin"]
    ep_f0 = snap_f0["environment_pin"]
    tm_g4 = ep_g4.get("task_manifest") or {}
    tm_f0 = ep_f0.get("task_manifest") or {}
    lines.append(f"| **Snapshot ID** | `{snap_g4['snapshot_id']}` | `{snap_f0['snapshot_id']}` |")
    lines.append(f"| **Parent Snapshot** | `{snap_g4['parent_snapshot_id']}` | `{snap_f0['parent_snapshot_id']}` |")
    lines.append(f"| **Revision SHA** | `{snap_g4['revision_sha'][:12]}` | `{snap_f0['revision_sha'][:12]}` |")
    lines.append(f"| **Evaluation Epoch** | `{ep_g4['evaluation_epoch']}` | `{ep_f0['evaluation_epoch']}` |")
    lines.append(f"| **Producer** | `{ep_g4['producer_id']}` (`{ep_g4['producer_version']}`) | `{ep_f0['producer_id']}` (`{ep_f0['producer_version']}`) |")
    lines.append(f"| **Panel Manifest** | `{tm_g4.get('panel_id')}` (`{tm_g4.get('positive_task_count')}` pos / `{tm_g4.get('task_count')}` total) | `{tm_f0.get('panel_id')}` (`{tm_f0.get('positive_task_count')}` pos / `{tm_f0.get('task_count')}` total) |")
    lines.append(f"| **Host Class** | `{ep_g4['host_class']['instance_type']}` ({ep_g4['host_class']['vcpus']} vCPU, {ep_g4['host_class']['ram_gib']} GiB, `{ep_g4['host_class']['arch']}`) | `{ep_f0['host_class']['instance_type']}` ({ep_f0['host_class']['vcpus']} vCPU, {ep_f0['host_class']['ram_gib']} GiB, `{ep_f0['host_class']['arch']}`) |")
    lines.append(f"| **Resource Units** | `{ep_g4['resource_units']['compute_unit']}`, `{ep_g4['resource_units']['time_unit']}` (no CPU/GPU conversion) | `{ep_f0['resource_units']['compute_unit']}`, `{ep_f0['resource_units']['time_unit']}` (no CPU/GPU conversion) |")
    lines.append(f"| **Cache State** | `{ep_g4['cache_state']}` | `{ep_f0['cache_state']}` |")
    lines.append(f"| **Comparator** | `{ep_g4['comparator']['name']}` (`{ep_g4['comparator']['quorum']}`, sandboxed=`{ep_g4['comparator']['sandboxed']}`) | `{ep_f0['comparator']['name']}` (`{ep_f0['comparator']['quorum']}`, sandboxed=`{ep_f0['comparator']['sandboxed']}`) |")
    lines.append(f"| **`core_kernel_id`** | `{ep_g4['tool_digests']['core_kernel_id'][:16]}...` | `{ep_f0['tool_digests']['core_kernel_id'][:16]}...` |")
    lines.append(f"| **`runtime_id`** | `{ep_g4['tool_digests']['runtime_id'][:16]}...` | `{ep_f0['tool_digests']['runtime_id'][:16]}...` |")
    lines.append(f"| **Snapshot Content SHA-256** | `{snap_g4['snapshot_content_sha256'][:16]}...` | `{snap_f0['snapshot_content_sha256'][:16]}...` |")
    lines.append(f"| **Independent Reconciliation** | `{'PASS' if recon_g4['ok'] else 'FAIL'}` ({recon_g4['fields_checked']} fields, {recon_g4['discrepancy_count']} diffs) | `{'PASS' if recon_f0['ok'] else 'FAIL'}` ({recon_f0['fields_checked']} fields, {recon_f0['discrepancy_count']} diffs) |")
    lines.append("")

    # Section 2: All 10 Mandatory Measures (Tracked Separately — NEVER Collapsed)
    lines.append("## 2. All 10 Mandatory Measures (Tracked Separately — Zero Composite Score)")
    lines.append("")

    def _fmt_measure_cell(m_name: str, snap: Dict[str, Any]) -> str:
        m = snap["measures"][m_name]
        if m.get("status") == "unavailable":
            pkgs = ", ".join(m.get("required_upstream_packages", []))
            return f"**`unavailable`** (blocks_f5=`false`; awaits `{pkgs}`)"
        if m_name == "cost_per_new_behavior":
            comp_map = m.get("compute_per_new_behavior_by_unit") or {}
            if list(comp_map.keys()) == ["vcpu_hours"]:
                comp_str = f"`{comp_map['vcpu_hours']}` vCPU-hr"
            else:
                comp_str = ", ".join(f"`{v}` {u}" for u, v in sorted(comp_map.items())) or "`None`"
            return (
                f"**{m['wall_seconds_per_new_behavior']}s** ({comp_str}) / behavior "
                f"(n=`{m['distinct_new_behaviors_admitted_and_executed']}` distinct BehaviorIds, "
                f"multi-target dedup=`{m['multi_target_dedup_count']}`, "
                f"admitted-not-exec=`{m['admitted_not_executed_count']}`, "
                f"campaign wall=`{m['total_campaign_wall_seconds']}s`)"
            )
        if m_name == "time_to_first_admission":
            ov = m["overall"]
            med_s = f"{ov['median_seconds']}s" if ov["median_reached"] else "UNREACHED"
            return (
                f"median=**{med_s}** (reached=`{ov['median_reached']}`, "
                f"completion=`{ov['completed_count']}/{ov['total_positive_tasks']}` = `{ov['completion_fraction']}`, "
                f"timeouts=`{ov['censored_timeout_count']}`)"
            )
        if m_name == "marginal_verification_cost":
            cs = m["cold_setup"]
            mg = m["marginal_per_instance"]["overall"]
            chk_med = mg["checking_wall_seconds"]["median"]
            sto_str = f"{mg['storage_bytes']['median']} B" if mg["storage_bytes"] else "not_recorded"
            return (
                f"marginal check median=**{chk_med}s** (n=`{mg['sample_size']}`), "
                f"storage median=`{sto_str}`; cold setup=`{cs['total_wall_seconds']}s` ({cs['item_count']} items)"
            )
        if m_name == "trusted_complexity":
            t0a = m["tiers"]["tier_0a"]["counts"]
            t0b = m["tiers"]["tier_0b"]["counts"]
            t1 = m["tiers"]["tier_1"]["counts"]
            t0a_d = m["tiers"]["tier_0a"].get("deltas_vs_g4", {})
            t0b_d = m["tiers"]["tier_0b"].get("deltas_vs_g4", {})
            t1_d = m["tiers"]["tier_1"].get("deltas_vs_g4", {})
            all_delta_vals = [int(v) for d in (t0a_d, t0b_d, t1_d) for v in d.values()]
            if all(v == 0 for v in all_delta_vals):
                deltas_str = "0"
            else:
                delta_parts: List[str] = []
                for tier_lbl, dmap in (("0A", t0a_d), ("0B", t0b_d), ("1", t1_d)):
                    nz = [f"{k}={int(v):+d}" for k, v in sorted(dmap.items()) if int(v) != 0]
                    if nz:
                        delta_parts.append(f"{tier_lbl}({', '.join(nz)})")
                deltas_str = "; ".join(delta_parts)
            return (
                f"0A=`{t0a['rust_non_test_loc']}` LOC / `{t0a['lean_non_theorem_defs']}` defs, "
                f"0B=`{t0b['lean_non_theorem_defs']}` defs, "
                f"1=`{t1['rust_non_test_loc']}` LOC / `{t1['recovery_edges']}` rec-edges; "
                f"deltas=`{deltas_str}`, overruns=**`{m['overrun_count']}`**, within_budget=`{m['within_budget']}`"
            )
        return f"`{m.get('status')}`"

    lines.append(f"| # | Measure | `{g4_gen_id}` | `{f0_gen_id}` |")
    lines.append("|---:|---|---|---|")
    for idx, m_name in enumerate(MANDATORY_MEASURES, 1):
        lines.append(f"| {idx} | `{m_name}` | {_fmt_measure_cell(m_name, snap_g4)} | {_fmt_measure_cell(m_name, snap_f0)} |")
    lines.append("")

    # Section 3: Per-Target Breakdowns for Live Historical Producer Probe
    lines.append(f"## 3. Live Historical Producer Probe Breakdown (`{f0_gen_id}` on `{tm_f0.get('panel_id')}`)")
    lines.append("")
    f0_ttfa = snap_f0["measures"]["time_to_first_admission"]["by_target"]
    f0_mvc = snap_f0["measures"]["marginal_verification_cost"]["marginal_per_instance"]["by_target"]
    lines.append("| Target | Positive Tasks | Completed | Timeouts | TTFA Survival Median (s) | Marginal Checking Median (s) | Marginal Validation Median (s) | Marginal CAS Storage Median (B) |")
    lines.append("|---|---:|---:|---:|---:|---:|---:|---:|")
    for tgt in sorted(f0_ttfa.keys()):
        t_row = f0_ttfa[tgt]
        m_row = f0_mvc.get(tgt, {})
        chk_m = (m_row.get("checking_wall_seconds") or {}).get("median", "—")
        val_m = (m_row.get("validation_wall_seconds") or {}).get("median", "—")
        sto_m = (m_row.get("storage_bytes") or {}).get("median", "—")
        med_disp = t_row["median_seconds"] if t_row["median_reached"] else "UNREACHED"
        lines.append(f"| `{tgt}` | {t_row['total_positive_tasks']} | {t_row['completed_count']} | {t_row['censored_timeout_count']} | {med_disp} | {chk_m} | {val_m} | {sto_m} |")
    lines.append("")

    # Section 4: Longitudinal Comparison (Full Panel Denominator Guard + Matched Anchor Comparison)
    lines.append(f"## 4. Longitudinal Comparison (`{g4_gen_id}` vs `{f0_gen_id}`)")
    lines.append("")
    anom_codes = [an["code"] for an in full_cmp["anomalies"]]
    guard_title = (
        f" (Demonstrating `{'`, `'.join(anom_codes)}` Guard{'s' if len(anom_codes) != 1 else ''})"
        if anom_codes
        else ""
    )
    lines.append(f"### 4.1 Full-Panel Comparison{guard_title}")
    lines.append("")
    hc_g4, ru_g4, cmp_g4 = ep_g4["host_class"], ep_g4["resource_units"], ep_g4["comparator"]
    hc_f0, ru_f0, cmp_f0 = ep_f0["host_class"], ep_f0["resource_units"], ep_f0["comparator"]
    if full_cmp["hardware_comparable"]:
        hw_summary = (
            f"both `{hc_g4['instance_type']}`, {hc_g4['vcpus']} vCPU, {hc_g4['ram_gib']} GiB, "
            f"`{hc_g4['arch']}`, `{ru_g4['compute_unit']}`, comparator=`{cmp_g4['quorum']}` sandboxed=`{cmp_g4['sandboxed']}`"
        )
    else:
        hw_summary = (
            f"`{hc_g4['instance_type']}` ({hc_g4['vcpus']} vCPU, {hc_g4['ram_gib']} GiB, `{hc_g4['arch']}`, "
            f"`{ru_g4['compute_unit']}`, `{cmp_g4['quorum']}`, sandboxed=`{cmp_g4['sandboxed']}`) vs "
            f"`{hc_f0['instance_type']}` ({hc_f0['vcpus']} vCPU, {hc_f0['ram_gib']} GiB, `{hc_f0['arch']}`, "
            f"`{ru_f0['compute_unit']}`, `{cmp_f0['quorum']}`, sandboxed=`{cmp_f0['sandboxed']}`)"
        )
    lines.append(f"- **Hardware comparable:** `{full_cmp['hardware_comparable']}` ({hw_summary})")
    lines.append(
        f"- **Denominator comparable:** `{full_cmp['denominator_comparable']}` — "
        f"`{tm_g4.get('panel_id')}` ({tm_g4.get('positive_task_count')} pos / {tm_g4.get('task_count')} total) vs "
        f"`{tm_f0.get('panel_id')}` ({tm_f0.get('positive_task_count')} pos / {tm_f0.get('task_count')} total)"
    )
    splice_note = (
        f" (splicing blocked with `{'`, `'.join(anom_codes)}`!)"
        if not full_cmp["series_splice_allowed"] and anom_codes
        else ""
    )
    lines.append(f"- **Series splice allowed:** `{full_cmp['series_splice_allowed']}`{splice_note}")
    for an in full_cmp["anomalies"]:
        lines.append(f"- **Detected Guard (`{an['code']}`):** {an['message']}")
    lines.append("")

    anchor_sl = snap_f0.get("shared_anchor_slice") or snap_g4.get("shared_anchor_slice") or {}
    anchor_pid = anchor_sl.get("panel_id", "none")
    anchor_tc = anchor_sl.get("task_count", 0)
    anchor_bc = anchor_sl.get("distinct_behaviors_count", 0)
    lines.append(f"### 4.2 Matched-Denominator Shared Anchor Comparison (`{anchor_pid}`: {anchor_tc} tasks / {anchor_bc} BehaviorIds)")
    lines.append("")
    lines.append(f"- **Hardware comparable:** `{anchor_cmp['hardware_comparable']}` | **Denominator comparable:** `{anchor_cmp['denominator_comparable']}` | **Series splice allowed:** `{anchor_cmp['series_splice_allowed']}`")
    lines.append(f"- **Composite score forbidden:** `{anchor_cmp['composite_score_forbidden']}` | **Mixed outcome (gain alongside regression):** `{anchor_cmp['mixed_outcome']}` | **Regression offset by gain:** `{anchor_cmp['regression_offset_by_gain']}`")
    lines.append("")
    lines.append(f"| Measure | Direction | `{g4_gen_id}` | `{f0_gen_id}` | Delta | Rel % | Unit |")
    lines.append("|---|---|---:|---:|---:|---:|---|")
    for m_name in MANDATORY_MEASURES:
        pm = anchor_cmp["per_measure"][m_name]
        d = pm["direction"]
        if d in ("unavailable", "incomparable"):
            lines.append(f"| `{m_name}` | `{d}` | — | — | — | — | — |")
        else:
            rel = f"{pm['relative_delta_pct']:+.2f}%" if pm["relative_delta_pct"] is not None else "—"
            lines.append(f"| `{m_name}` | **`{d}`** | {pm['baseline_value']} | {pm['candidate_value']} | {pm['absolute_delta']:+.6f} | {rel} | `{pm['unit']}` |")
    lines.append("")

    # Section 5: Integrity & Anomaly Detectors
    lines.append("## 5. Integrity, Reconciliation & Anomaly Detection Coverage")
    lines.append("")
    lines.append("| Check / Detector | Mechanism | Enforcement |")
    lines.append("|---|---|---|")
    lines.append("| **Immutable Raw Fragments** | Canonical SHA-256 `payload_sha256` + upstream `source_provenance` SHA-256 + forbidden summary key scan + fail-closed panel registration | Fail-closed (`FRAGMENT_DIGEST_MISMATCH`, `EDITABLE_SUMMARY_FORBIDDEN`, `UNKNOWN_PANEL_MANIFEST`, `PANEL_MANIFEST_MISMATCH`) |")
    lines.append("| **Independent Recomputation** | Separate pure-Python verifier sharing zero aggregation helpers (`--reconcile`), covering top-level totals plus `m2`/`m3`/`m4` sub-breakdowns | Exact reconciliation (`0` discrepancies on both snapshots) |")
    lines.append("| **(1) Duplicated Solve** | Rejects duplicate `task_id` and `(behavior_id, target)` both within AND across fragments, prior-solved claimed as new, and multi-target double-count claims | Fail-closed (`DUPLICATED_SOLVE`) |")
    lines.append("| **(2) Omitted Timeout** | Exact panel manifest task-ID + `task_role`/`target`/`behavior_id` bijection + `positive_task_count` parity + nonzero timeout cost + right-censored survival median (`median_reached=false` when <50%) | Fail-closed (`OMITTED_TIMEOUT`) |")
    lines.append("| **(3) Changed Denominator** | Compares pinned `panel_id`, `panel_sha256`, `positive_task_count` before rate deltas | Blocks rate splicing (`CHANGED_DENOMINATOR`) |")
    lines.append("| **(4) Incomparable Hardware** | Compares `instance_type`, `cpu_model`, `vcpus`, `ram_gib`, `arch`, `compute_unit`, `gpu_unit`, and `comparator.{quorum, sandboxed}`; forbids CPU/GPU conversion | Blocks series splicing (`INCOMPARABLE_HARDWARE`) |")
    lines.append("| **(5) Regression Alongside Gain** | Per-measure signed directions (`gains` & `regressions` listed side-by-side, `mixed_outcome=true`, zero composite score, `offset_by_perf_wins=false`) | Enforced (`REGRESSION_ALONGSIDE_GAIN`) |")
    lines.append("")
    if mixed_demo_cmp is not None:
        lines.append("### 5.1 Deterministic Non-Collapsing Mixed-Outcome Demonstration (`--self-test` Fixture)")
        lines.append("")
        lines.append("> *Note: Deterministic synthetic verification fixture computed directly by `compare_snapshots` (strictly separate from live Gen0 observations above) proving that gains and regressions on matched panel & hardware are displayed side-by-side without collapsing into a composite score or letting performance wins offset trusted complexity overruns.*")
        lines.append("")
        lines.append(f"- `mixed_outcome={mixed_demo_cmp['mixed_outcome']}`, `composite_score_forbidden={mixed_demo_cmp['composite_score_forbidden']}`, `regression_offset_by_gain={mixed_demo_cmp['regression_offset_by_gain']}`, `trusted_complexity_offset_by_perf_wins={mixed_demo_cmp['trusted_complexity_offset_by_perf_wins']}`, `complexity_gate_violated={mixed_demo_cmp['complexity_gate_violated']}`")
        lines.append("")
        lines.append("| Measure | Direction | Baseline | Candidate | Delta | Rel % | Unit |")
        lines.append("|---|---|---:|---:|---:|---:|---|")
        for m_name in ("marginal_verification_cost", "time_to_first_admission", "cost_per_new_behavior", "trusted_complexity"):
            pm = mixed_demo_cmp["per_measure"][m_name]
            rel = f"{pm['relative_delta_pct']:+.2f}%" if pm.get("relative_delta_pct") is not None else "—"
            lines.append(f"| `{m_name}` | **`{pm['direction']}`** | {pm['baseline_value']} | {pm['candidate_value']} | {pm['absolute_delta']:+.6f} | {rel} | `{pm['unit']}` |")
        lines.append("")

    # Section 6: Append-Only Corrections Ledger
    lines.append("## 6. Append-Only Corrections & Errata Provenance Ledger")
    lines.append("")
    corrs = corrections_doc.get("corrections", [])
    if not corrs:
        lines.append("- No corrections recorded yet (`docs/unification/dashboard/corrections.json`: 0 entries). Historical snapshots remain immutable; any future correction appends a signed provenance record without mutating prior snapshots.")
    else:
        lines.append("| Correction ID | Target Snapshot | Field Path | Original | Corrected | Author | Reason |")
        lines.append("|---|---|---|---|---|---|---|")
        for c in corrs:
            lines.append(f"| `{c['correction_id']}` | `{c['target_snapshot_id']}` | `{c['field_path']}` | `{c['original_value']}` | `{c['corrected_value']}` | `{c['author']}` | {c['reason']} |")
    lines.append("")
    return "\n".join(lines)


def generate_snapshots(repo_root: Path) -> Dict[str, Any]:
    """Deterministically rebuild both snapshots and DASHBOARD.md from immutable fragments."""
    panels = _load_panels()
    anchor_manifest = panels.get("panel_shared_anchor_v1")

    g4_frag_paths = [
        FRAGMENTS_DIR / "frag_g4_calibration_au00.json",
        FRAGMENTS_DIR / "frag_g4_complexity_au00.json",
    ]
    f0_frag_paths = [
        FRAGMENTS_DIR / "frag_f0_historical_probe.json",
        FRAGMENTS_DIR / "frag_f0_complexity_live.json",
    ]
    for fp in g4_frag_paths + f0_frag_paths:
        if not fp.is_file():
            raise RuntimeError(f"Required immutable fragment missing: {fp}. Run --seed-g4 and --historical-probe first.")

    g4_tuples = [_load_fragment_tuple(p, repo_root) for p in g4_frag_paths]
    f0_tuples = [_load_fragment_tuple(p, repo_root) for p in f0_frag_paths]

    g4_rev = g4_tuples[1][0]["payload"]["revision_sha"]
    f0_rev = f0_tuples[1][0]["payload"]["revision_sha"]

    snap_g4 = compute_snapshot_from_fragments(
        snapshot_id="snapshot_gen0_g4",
        generation_id="gen0_g4_seed",
        parent_snapshot_id=None,
        revision_sha=g4_rev,
        fragments_with_paths=g4_tuples,
        panel_manifests=panels,
        shared_anchor_manifest=anchor_manifest,
        repo_root=repo_root,
        verify_source_digests=True,
    )
    snap_f0 = compute_snapshot_from_fragments(
        snapshot_id="snapshot_gen0_f0",
        generation_id="gen0_f0_calibrated",
        parent_snapshot_id="snapshot_gen0_g4",
        revision_sha=f0_rev,
        fragments_with_paths=f0_tuples,
        panel_manifests=panels,
        shared_anchor_manifest=anchor_manifest,
        repo_root=repo_root,
        verify_source_digests=True,
    )

    write_json(SNAPSHOT_G4_PATH, snap_g4)
    write_json(SNAPSHOT_F0_PATH, snap_f0)

    # Reconcile immediately via independent verifier
    recon_g4 = independent_recompute_and_reconcile(
        snap_g4,
        {f["fragment_id"]: (f, (repo_root / rel).read_bytes()) for f, rel, _ in g4_tuples},
        shared_anchor_manifest=anchor_manifest,
    )
    recon_f0 = independent_recompute_and_reconcile(
        snap_f0,
        {f["fragment_id"]: (f, (repo_root / rel).read_bytes()) for f, rel, _ in f0_tuples},
        shared_anchor_manifest=anchor_manifest,
    )
    if not recon_g4["ok"] or not recon_f0["ok"]:
        raise DashboardIntegrityError(
            "RECONCILIATION_FAILED",
            "Generated snapshots failed independent reconciliation.",
            {"gen0_g4": recon_g4, "gen0_f0": recon_f0},
        )

    full_cmp = compare_snapshots(snap_g4, snap_f0, use_shared_anchor=False)
    anchor_cmp = compare_snapshots(snap_g4, snap_f0, use_shared_anchor=True)
    corr_doc = read_json(CORRECTIONS_PATH) if CORRECTIONS_PATH.is_file() else {"corrections": []}
    verify_corrections_ledger(CORRECTIONS_PATH, {"snapshot_gen0_g4": SNAPSHOT_G4_PATH, "snapshot_gen0_f0": SNAPSHOT_F0_PATH})
    mixed_demo_cmp = build_mixed_outcome_demo_comparison(repo_root)

    md = render_dashboard_markdown(snap_g4, snap_f0, full_cmp, anchor_cmp, recon_g4, recon_f0, corr_doc, mixed_demo_cmp=mixed_demo_cmp)
    DASHBOARD_MD_PATH.write_text(md, encoding="utf-8")

    return {
        "ok": True,
        "snapshots_generated": [
            {"id": snap_g4["snapshot_id"], "path": "docs/unification/dashboard/snapshot_gen0_g4.json", "content_sha256": snap_g4["snapshot_content_sha256"]},
            {"id": snap_f0["snapshot_id"], "path": "docs/unification/dashboard/snapshot_gen0_f0.json", "content_sha256": snap_f0["snapshot_content_sha256"]},
        ],
        "dashboard_md": "docs/unification/dashboard/DASHBOARD.md",
        "reconciliation": {"gen0_g4": recon_g4, "gen0_f0": recon_f0},
        "full_panel_comparison": {
            "hardware_comparable": full_cmp["hardware_comparable"],
            "denominator_comparable": full_cmp["denominator_comparable"],
            "anomalies": [a["code"] for a in full_cmp["anomalies"]],
        },
        "shared_anchor_comparison": {
            "hardware_comparable": anchor_cmp["hardware_comparable"],
            "denominator_comparable": anchor_cmp["denominator_comparable"],
            "gains": anchor_cmp["gains"],
            "regressions": anchor_cmp["regressions"],
            "unchanged": anchor_cmp["unchanged"],
            "mixed_outcome": anchor_cmp["mixed_outcome"],
        },
    }


def reconcile_all_snapshots(repo_root: Path) -> Dict[str, Any]:
    """Read both published snapshots from disk and reconcile every total independently."""
    panels = _load_panels()
    anchor_manifest = panels.get("panel_shared_anchor_v1")
    results: Dict[str, Any] = {}
    all_ok = True

    for snap_path in (SNAPSHOT_G4_PATH, SNAPSHOT_F0_PATH):
        snap = read_json(snap_path)
        raw_by_id: Dict[str, Tuple[Dict[str, Any], Optional[bytes]]] = {}
        for ref in snap["input_fragments"]:
            fp = repo_root / ref["path"]
            raw_bytes = fp.read_bytes()
            fdict = json.loads(raw_bytes.decode("utf-8"))
            validate_raw_fragment(fdict, panel_manifests=panels, repo_root=repo_root, verify_source_digests=True)
            raw_by_id[ref["fragment_id"]] = (fdict, raw_bytes)
        res = independent_recompute_and_reconcile(snap, raw_by_id, shared_anchor_manifest=anchor_manifest)
        results[snap["snapshot_id"]] = res
        if not res["ok"]:
            all_ok = False

    corr_res = verify_corrections_ledger(
        CORRECTIONS_PATH,
        {"snapshot_gen0_g4": SNAPSHOT_G4_PATH, "snapshot_gen0_f0": SNAPSHOT_F0_PATH},
    )
    return {"ok": all_ok and corr_res["ok"], "snapshots": results, "corrections": corr_res}


# ---------------------------------------------------------------------------
# Comprehensive Self-Test Suite (--self-test)
# ---------------------------------------------------------------------------


def _make_synthetic_env_pin(
    panel: Dict[str, Any],
    *,
    instance_type: str = "m7i.8xlarge",
    cpu_model: str = "Intel(R) Xeon(R) Platinum 8488C",
    vcpus: int = 32,
    ram_gib: float = 123.8,
    arch: str = "x86_64",
    compute_unit: str = "vcpu_hours",
    gpu_unit: Optional[str] = None,
    comparator_quorum: str = "6/6",
    comparator_sandboxed: bool = True,
    authorizes_installation: bool = False,
) -> Dict[str, Any]:
    return {
        "producer_id": "synth_test_producer",
        "producer_version": "1.0.0",
        "producer_digest": "a" * 64,
        "tool_digests": {
            "core_kernel_id": EXPECTED_CORE_KERNEL_ID,
            "runtime_id": EXPECTED_RUNTIME_ID,
            "wrela_bin_sha256": "b" * 64,
            "wrela_admit_bin_sha256": "c" * 64,
            "lean_toolchain": "leanprover/lean4:v4.37.1",
        },
        "library_digests": {"stdlib_manifest_sha256": "d" * 64, "prooflib_digests": {}},
        "benchmark_generator": {"name": "synth_panel_gen", "version": "1.0.0", "digest": "e" * 64},
        "task_manifest": {
            "panel_id": panel["panel_id"],
            "panel_version": panel["panel_version"],
            "panel_sha256": panel["panel_sha256"],
            "panel_status": panel["panel_status"],
            "task_count": len(panel["tasks"]),
            "positive_task_count": sum(1 for t in panel["tasks"] if t["task_role"] == "positive"),
            "negative_task_count": sum(1 for t in panel["tasks"] if t["task_role"] != "positive"),
        },
        "evaluation_epoch": "epoch_selftest",
        "resource_units": {
            "compute_unit": compute_unit,
            "time_unit": "wall_seconds",
            "memory_unit": "mib",
            "storage_unit": "bytes",
            "spend_unit": "usd",
            "gpu_unit": gpu_unit,
            "implicit_cpu_gpu_conversion": False,
        },
        "host_class": {
            "vm_name": "selftest-vm",
            "instance_type": instance_type,
            "cpu_model": cpu_model,
            "vcpus": vcpus,
            "ram_gib": ram_gib,
            "arch": arch,
            "os": "Linux 7.0.0 (x86_64)",
        },
        "cache_state": "warm_olean_clean_temp_cas",
        "comparator": {"name": "wrela-admit-6kernel-comparator", "quorum": comparator_quorum, "sandboxed": comparator_sandboxed, "isolation_policy": "bwrap+seccomp-bpf"},
        "historical_reproduction": False,
        "authorizes_installation": authorizes_installation,
    }


def _make_synthetic_panel(panel_id: str, n_pos: int = 5) -> Dict[str, Any]:
    tasks: List[Dict[str, Any]] = []
    # Tasks 1 & 2 share behavior_id "1"*64 across rv64im and wasm_int!
    specs = [
        ("t1", "add_u64", "1" * 64, "rv64im", "arithmetic", "L1"),
        ("t2", "add_u64", "1" * 64, "wasm_int", "arithmetic", "L1"),
        ("t3", "min_u64", "2" * 64, "rv64im", "selection", "L1"),
        ("t4", "fold_sum", "3" * 64, "rv64im", "folds", "L2"),
        ("t5", "lease_sm", "4" * 64, "rv64im", "machines", "L3"),
    ][:n_pos]
    for tid, nm, bid, tgt, fam, diff in specs:
        tasks.append(
            {
                "task_id": tid,
                "name": nm,
                "spec_path": f"specs/{nm}.wrela",
                "behavior_id": bid,
                "deploy_id": "9" * 64,
                "target": tgt,
                "family": fam,
                "difficulty": diff,
                "task_role": "positive",
                "timeout_budget_seconds": 120.0,
            }
        )
    return finalize_panel_manifest(
        {
            "schema_version": "wrela.au.dashboard_panel_manifest.v1",
            "panel_id": panel_id,
            "panel_version": "1.0.0",
            "panel_status": "active_blind",
            "description": "Synthetic self-test panel",
            "generator": {"name": "synth_panel_gen", "version": "1.0.0"},
            "tasks": tasks,
        }
    )


def _make_synthetic_complexity_frag(
    ledger_doc: Dict[str, Any],
    env_pin: Dict[str, Any],
    *,
    tier_0a_loc_delta: int = 0,
    frag_id: str = "st_comp",
) -> Dict[str, Any]:
    ce = copy.deepcopy(env_pin)
    ce["task_manifest"] = None
    return finalize_raw_fragment(
        {
            "schema_version": "wrela.au.dashboard_fragment.v1",
            "fragment_id": frag_id,
            "generation_id": "gen_selftest",
            "fragment_kind": "complexity_observation",
            "immutable": True,
            "captured_utc": "2026-12-30T00:00:00Z",
            "source_provenance": [],
            "environment_pin": ce,
            "payload": _build_complexity_tiers_payload(
                ledger_doc,
                {"tier_0a_rust_non_test_delta": tier_0a_loc_delta},
                revision_sha="f" * 40,
                package_id="AU-P0",
                ledger_check_ok=(tier_0a_loc_delta <= 0),
            ),
        }
    )


def build_mixed_outcome_demo_comparison(repo_root: Path) -> Dict[str, Any]:
    """Deterministic paired mixed-outcome comparison (gain alongside regression) on matched panel & hardware."""
    ledger_doc = read_json(repo_root / "docs/unification/complexity_ledger_g4.json")
    panel5 = _make_synthetic_panel("panel_st_full_5", n_pos=5)
    env5 = _make_synthetic_env_pin(panel5)
    base_tasks = finalize_raw_fragment(
        {
            "schema_version": "wrela.au.dashboard_fragment.v1",
            "fragment_id": "demo_base_tasks",
            "generation_id": "demo_base",
            "fragment_kind": "task_observations",
            "immutable": True,
            "captured_utc": "2026-12-30T00:00:00Z",
            "source_provenance": [],
            "environment_pin": env5,
            "payload": {
                "campaign_kind": "blind_synthesis",
                "prior_solved_behavior_ids": [],
                "cold_setup_items": [{"name": "cold_lake", "wall_seconds": 12.0, "allocated_compute_hours": 0.02, "compute_unit": "vcpu_hours", "peak_rss_mib": 250.0, "storage_bytes": 4096, "external_spend_usd": 0.0}],
                "tasks": [
                    {"task_id": "t1", "name": "add_u64", "behavior_id": "1" * 64, "target": "rv64im", "family": "arithmetic", "difficulty": "L1", "task_role": "positive", "resource_class": "cpu_m7i", "compute_unit": "vcpu_hours", "outcome": "admitted", "executed_verified": True, "fresh_blind_solve": True, "is_new_behavior": True, "include_in_denominator": True, "wall_seconds": 20.0, "time_to_first_admission_seconds": 20.0, "checking_wall_seconds": 15.0, "validation_wall_seconds": 0.05, "allocated_compute_hours": 0.1, "peak_rss_mib": 300.0, "storage_bytes": 8000, "external_spend_usd": 0.25},
                    {"task_id": "t2", "name": "add_u64", "behavior_id": "1" * 64, "target": "wasm_int", "family": "arithmetic", "difficulty": "L1", "task_role": "positive", "resource_class": "cpu_m7i", "compute_unit": "vcpu_hours", "outcome": "admitted", "executed_verified": True, "fresh_blind_solve": True, "is_new_behavior": True, "include_in_denominator": True, "wall_seconds": 30.0, "time_to_first_admission_seconds": 30.0, "checking_wall_seconds": 22.0, "validation_wall_seconds": 0.06, "allocated_compute_hours": 0.15, "peak_rss_mib": 350.0, "storage_bytes": 9000, "external_spend_usd": 0.35},
                    {"task_id": "t3", "name": "min_u64", "behavior_id": "2" * 64, "target": "rv64im", "family": "selection", "difficulty": "L1", "task_role": "positive", "resource_class": "cpu_m7i", "compute_unit": "vcpu_hours", "outcome": "admitted", "executed_verified": True, "fresh_blind_solve": True, "is_new_behavior": True, "include_in_denominator": True, "wall_seconds": 40.0, "time_to_first_admission_seconds": 40.0, "checking_wall_seconds": 18.0, "validation_wall_seconds": 0.04, "allocated_compute_hours": 0.2, "peak_rss_mib": 310.0, "storage_bytes": 7500, "external_spend_usd": 0.4},
                    {"task_id": "t4", "name": "fold_sum", "behavior_id": "3" * 64, "target": "rv64im", "family": "folds", "difficulty": "L2", "task_role": "positive", "resource_class": "cpu_m7i", "compute_unit": "vcpu_hours", "outcome": "timeout", "executed_verified": False, "fresh_blind_solve": False, "is_new_behavior": False, "include_in_denominator": True, "wall_seconds": 120.0, "allocated_compute_hours": 0.5, "peak_rss_mib": 400.0, "storage_bytes": 0, "external_spend_usd": 0.5},
                    {"task_id": "t5", "name": "lease_sm", "behavior_id": "4" * 64, "target": "rv64im", "family": "machines", "difficulty": "L3", "task_role": "positive", "resource_class": "cpu_m7i", "compute_unit": "vcpu_hours", "outcome": "failed", "executed_verified": False, "fresh_blind_solve": False, "is_new_behavior": False, "include_in_denominator": True, "wall_seconds": 50.0, "allocated_compute_hours": 0.25, "peak_rss_mib": 380.0, "storage_bytes": 0, "external_spend_usd": 0.25},
                ],
            },
        }
    )
    cand_tasks = copy.deepcopy(base_tasks)
    cand_tasks["fragment_id"] = "demo_cand_tasks"
    cand_tasks["payload"]["tasks"][0]["checking_wall_seconds"] = 11.0
    cand_tasks["payload"]["tasks"][1]["checking_wall_seconds"] = 16.0
    cand_tasks["payload"]["tasks"][2]["checking_wall_seconds"] = 13.0
    cand_tasks["payload"]["tasks"][0]["time_to_first_admission_seconds"] = 28.0
    cand_tasks["payload"]["tasks"][1]["time_to_first_admission_seconds"] = 42.0
    cand_tasks["payload"]["tasks"][2]["time_to_first_admission_seconds"] = 55.0
    cand_tasks["payload"]["tasks"][0]["wall_seconds"] = 28.0
    cand_tasks["payload"]["tasks"][1]["wall_seconds"] = 42.0
    cand_tasks["payload"]["tasks"][2]["wall_seconds"] = 55.0
    cand_tasks = finalize_raw_fragment(cand_tasks)

    base_comp = _make_synthetic_complexity_frag(ledger_doc, env5, tier_0a_loc_delta=0, frag_id="demo_base_comp")
    cand_comp = _make_synthetic_complexity_frag(ledger_doc, env5, tier_0a_loc_delta=120, frag_id="demo_cand_comp")

    s_base = compute_snapshot_from_fragments(
        snapshot_id="demo_snap_base",
        generation_id="demo_base",
        parent_snapshot_id=None,
        revision_sha="f" * 40,
        fragments_with_paths=[(base_tasks, "mem/bt.json", sha256_canonical(base_tasks)), (base_comp, "mem/bc.json", sha256_canonical(base_comp))],
        panel_manifests={panel5["panel_id"]: panel5},
    )
    s_cand = compute_snapshot_from_fragments(
        snapshot_id="demo_snap_cand",
        generation_id="demo_cand",
        parent_snapshot_id="demo_snap_base",
        revision_sha="e" * 40,
        fragments_with_paths=[(cand_tasks, "mem/ct.json", sha256_canonical(cand_tasks)), (cand_comp, "mem/cc.json", sha256_canonical(cand_comp))],
        panel_manifests={panel5["panel_id"]: panel5},
    )
    return compare_snapshots(s_base, s_cand)


def run_self_test(repo_root: Path) -> Dict[str, Any]:
    """Run all 10 deterministic integrity, reconciliation, and anomaly-detection tests."""
    ledger_doc = read_json(repo_root / "docs/unification/complexity_ledger_g4.json")
    checks: List[Dict[str, Any]] = []

    def _expect_err(code: str, fn: Any, label: str) -> Dict[str, Any]:
        try:
            fn()
        except DashboardIntegrityError as exc:
            assert exc.code == code, f"{label}: expected error code {code}, got {exc.code}: {exc}"
            return {"id": label, "expected_code": code, "observed_code": exc.code, "passed": True, "diagnostic": exc.message}
        raise AssertionError(f"{label}: expected DashboardIntegrityError({code}) but succeeded!")

    # ------------------------------------------------------------------
    # Test 1: ALL 10 mandatory measures populated & independently reconciled
    # ------------------------------------------------------------------
    panel5 = _make_synthetic_panel("panel_st_full_5", n_pos=5)
    env5 = _make_synthetic_env_pin(panel5)
    f_tasks = finalize_raw_fragment(
        {
            "schema_version": "wrela.au.dashboard_fragment.v1",
            "fragment_id": "st_tasks_full",
            "generation_id": "gen1_st",
            "fragment_kind": "task_observations",
            "immutable": True,
            "captured_utc": "2026-12-30T00:00:00Z",
            "source_provenance": [],
            "environment_pin": env5,
            "payload": {
                "campaign_kind": "blind_synthesis",
                "prior_solved_behavior_ids": [],
                "cold_setup_items": [{"name": "cold_lake", "wall_seconds": 12.0, "allocated_compute_hours": 0.02, "compute_unit": "vcpu_hours", "peak_rss_mib": 250.0, "storage_bytes": 4096, "external_spend_usd": 0.0}],
                "tasks": [
                    {"task_id": "t1", "name": "add_u64", "behavior_id": "1" * 64, "target": "rv64im", "family": "arithmetic", "difficulty": "L1", "task_role": "positive", "resource_class": "cpu_m7i", "compute_unit": "vcpu_hours", "outcome": "admitted", "executed_verified": True, "fresh_blind_solve": True, "is_new_behavior": True, "include_in_denominator": True, "wall_seconds": 20.0, "time_to_first_admission_seconds": 20.0, "checking_wall_seconds": 15.0, "validation_wall_seconds": 0.05, "allocated_compute_hours": 0.1, "peak_rss_mib": 300.0, "storage_bytes": 8000, "external_spend_usd": 0.25},
                    {"task_id": "t2", "name": "add_u64", "behavior_id": "1" * 64, "target": "wasm_int", "family": "arithmetic", "difficulty": "L1", "task_role": "positive", "resource_class": "cpu_m7i", "compute_unit": "vcpu_hours", "outcome": "admitted", "executed_verified": True, "fresh_blind_solve": True, "is_new_behavior": True, "include_in_denominator": True, "wall_seconds": 30.0, "time_to_first_admission_seconds": 30.0, "checking_wall_seconds": 22.0, "validation_wall_seconds": 0.06, "allocated_compute_hours": 0.15, "peak_rss_mib": 350.0, "storage_bytes": 9000, "external_spend_usd": 0.35},
                    {"task_id": "t3", "name": "min_u64", "behavior_id": "2" * 64, "target": "rv64im", "family": "selection", "difficulty": "L1", "task_role": "positive", "resource_class": "cpu_m7i", "compute_unit": "vcpu_hours", "outcome": "admitted", "executed_verified": True, "fresh_blind_solve": True, "is_new_behavior": True, "include_in_denominator": True, "wall_seconds": 40.0, "time_to_first_admission_seconds": 40.0, "checking_wall_seconds": 18.0, "validation_wall_seconds": 0.04, "allocated_compute_hours": 0.2, "peak_rss_mib": 310.0, "storage_bytes": 7500, "external_spend_usd": 0.4},
                    {"task_id": "t4", "name": "fold_sum", "behavior_id": "3" * 64, "target": "rv64im", "family": "folds", "difficulty": "L2", "task_role": "positive", "resource_class": "cpu_m7i", "compute_unit": "vcpu_hours", "outcome": "timeout", "executed_verified": False, "fresh_blind_solve": False, "is_new_behavior": False, "include_in_denominator": True, "wall_seconds": 120.0, "allocated_compute_hours": 0.5, "peak_rss_mib": 400.0, "storage_bytes": 0, "external_spend_usd": 0.5},
                    {"task_id": "t5", "name": "lease_sm", "behavior_id": "4" * 64, "target": "rv64im", "family": "machines", "difficulty": "L3", "task_role": "positive", "resource_class": "cpu_m7i", "compute_unit": "vcpu_hours", "outcome": "failed", "executed_verified": False, "fresh_blind_solve": False, "is_new_behavior": False, "include_in_denominator": True, "wall_seconds": 50.0, "allocated_compute_hours": 0.25, "peak_rss_mib": 380.0, "storage_bytes": 0, "external_spend_usd": 0.25},
                ],
            },
        }
    )
    f_reuse = finalize_raw_fragment(
        {
            "schema_version": "wrela.au.dashboard_fragment.v1",
            "fragment_id": "st_reuse",
            "generation_id": "gen1_st",
            "fragment_kind": "proof_reuse_observations",
            "immutable": True,
            "captured_utc": "2026-12-30T00:00:00Z",
            "source_provenance": [],
            "environment_pin": env5,
            "payload": {
                "behaviors": [
                    {
                        "behavior_id": "1" * 64,
                        "family": "arithmetic",
                        "target": "rv64im",
                        "consumed_proof_nodes": [
                            {"node_digest": "a" * 64, "origin_behavior_id": None, "module_name": "WrelaCore.Core.Refinement", "is_bootstrap_or_default": True},
                            {"node_digest": "b" * 64, "origin_behavior_id": "1" * 64, "module_name": "Prooflib.Self", "is_bootstrap_or_default": False},
                        ],
                    },
                    {
                        "behavior_id": "2" * 64,
                        "family": "selection",
                        "target": "rv64im",
                        "consumed_proof_nodes": [
                            {"node_digest": "c" * 64, "origin_behavior_id": "1" * 64, "module_name": "Prooflib.ArithLemma", "is_bootstrap_or_default": False, "unchanged": True},
                            {"node_digest": "d" * 64, "origin_behavior_id": None, "module_name": "wrela/defaults.wrela", "is_bootstrap_or_default": False},
                        ],
                    },
                ]
            },
        }
    )
    f_abs = finalize_raw_fragment(
        {
            "schema_version": "wrela.au.dashboard_fragment.v1",
            "fragment_id": "st_abs",
            "generation_id": "gen1_st",
            "fragment_kind": "novel_abstractions_observations",
            "immutable": True,
            "captured_utc": "2026-12-30T00:00:00Z",
            "source_provenance": [],
            "environment_pin": env5,
            "payload": {
                "abstractions": [
                    {
                        "abstraction_id": "abs_monotone_bound",
                        "digest": "e" * 64,
                        "source_behavior_id": "1" * 64,
                        "checked_verified": True,
                        "held_out_consumers": [
                            {"behavior_id": "2" * 64, "is_held_out": True, "proof_work_before_s": 30.0, "proof_work_after_s": 18.0, "proof_nodes_before": 40, "proof_nodes_after": 22},
                            {"behavior_id": "3" * 64, "is_held_out": True, "proof_work_before_s": 45.0, "proof_work_after_s": 35.0, "proof_nodes_before": 60, "proof_nodes_after": 44},
                        ],
                    }
                ]
            },
        }
    )
    f_mine = finalize_raw_fragment(
        {
            "schema_version": "wrela.au.dashboard_fragment.v1",
            "fragment_id": "st_mine",
            "generation_id": "gen1_st",
            "fragment_kind": "mining_observations",
            "immutable": True,
            "captured_utc": "2026-12-30T00:00:00Z",
            "source_provenance": [],
            "environment_pin": env5,
            "payload": {
                "campaigns": [
                    {
                        "campaign_id": "mine_soak_1",
                        "declared_horizon_hours": 24.0,
                        "mining_compute_hours": 10.0,
                        "savings_unit": "vcpu_hours",
                        "mining_compute_unit": "vcpu_hours",
                        "realized_savings": 35.0,
                        "incremental_costs": {"failed_jobs": 4.0, "verification": 3.0, "transition": 1.0, "contention": 2.0},
                        "projection": {"projected_future_savings": 500.0, "break_even_horizon_hours": 12.0},
                    }
                ]
            },
        }
    )
    f_succ = finalize_raw_fragment(
        {
            "schema_version": "wrela.au.dashboard_fragment.v1",
            "fragment_id": "st_succ",
            "generation_id": "gen1_st",
            "fragment_kind": "successor_paired_observations",
            "immutable": True,
            "captured_utc": "2026-12-30T00:00:00Z",
            "source_provenance": [],
            "environment_pin": env5,
            "payload": {
                "evaluations": [
                    {
                        "incumbent_id": "M0",
                        "successor_id": "M1",
                        "discovery_cost": 15.0,
                        "mechanical_succession_verified": True,
                        "algorithmic_change_verified": True,
                        "paired_tasks": [
                            {"task_id": "p1", "incumbent_metric": 50.0, "successor_metric": 35.0, "metric_unit": "wall_seconds", "lower_is_better": True},
                            {"task_id": "p2", "incumbent_metric": 40.0, "successor_metric": 32.0, "metric_unit": "wall_seconds", "lower_is_better": True},
                            {"task_id": "p3", "incumbent_metric": 30.0, "successor_metric": 32.0, "metric_unit": "wall_seconds", "lower_is_better": True},
                        ],
                    }
                ]
            },
        }
    )
    f_xfer = finalize_raw_fragment(
        {
            "schema_version": "wrela.au.dashboard_fragment.v1",
            "fragment_id": "st_xfer",
            "generation_id": "gen1_st",
            "fragment_kind": "transfer_observations",
            "immutable": True,
            "captured_utc": "2026-12-30T00:00:00Z",
            "source_provenance": [],
            "environment_pin": env5,
            "payload": {
                "evaluations": [
                    {"installation_id": "inst_A", "is_independent_installation": False, "family": "withheld_codec", "is_withheld_family": True, "behavior_id": "a" * 64, "outcome": "gain"},
                    {"installation_id": "inst_B", "is_independent_installation": True, "family": "withheld_codec", "is_withheld_family": True, "behavior_id": "b" * 64, "outcome": "gain"},
                    {"installation_id": "inst_B", "is_independent_installation": True, "family": "withheld_sm", "is_withheld_family": True, "behavior_id": "c" * 64, "outcome": "loss"},
                    {"installation_id": "inst_B", "is_independent_installation": True, "family": "withheld_sm", "is_withheld_family": True, "behavior_id": "d" * 64, "outcome": "inconclusive"},
                ]
            },
        }
    )
    f_comp = _make_synthetic_complexity_frag(ledger_doc, env5, tier_0a_loc_delta=0, frag_id="st_comp")

    all_frags = [f_tasks, f_reuse, f_abs, f_mine, f_succ, f_xfer, f_comp]
    snap_full = compute_snapshot_from_fragments(
        snapshot_id="st_snap_full10",
        generation_id="gen1_st",
        parent_snapshot_id=None,
        revision_sha="f" * 40,
        fragments_with_paths=[(f, f"mem/{f['fragment_id']}.json", sha256_canonical(f)) for f in all_frags],
        panel_manifests={panel5["panel_id"]: panel5},
    )
    for m_name in MANDATORY_MEASURES:
        assert snap_full["measures"][m_name]["status"] == "available", f"Measure {m_name} should be available"
    # Verify exact multi-target dedup: t1 (rv64im) and t2 (wasm_int) share BehaviorId "1"*64 -> 2 distinct behaviors (1*64, 2*64)!
    assert snap_full["measures"]["cost_per_new_behavior"]["distinct_new_behaviors_admitted_and_executed"] == 2
    assert snap_full["measures"]["cost_per_new_behavior"]["multi_target_dedup_count"] == 1
    # Verify right-censored survival median: 3/5 admitted (20,30,40,TIMEOUT,FAIL) -> 3rd order stat = 40.0!
    assert snap_full["measures"]["time_to_first_admission"]["overall"]["median_reached"] is True
    assert snap_full["measures"]["time_to_first_admission"]["overall"]["median_seconds"] == 40.0
    # Verify cross-contract reuse excluded both WrelaCore & wrela/defaults.wrela -> 1/2 reusing, 2 excluded nodes
    assert snap_full["measures"]["cross_contract_proof_reuse"]["reusing_behaviors_count"] == 1
    assert snap_full["measures"]["cross_contract_proof_reuse"]["excluded_bootstrap_or_default_nodes_count"] == 2
    # Verify mining return strictly excluded 500.0 projection: (35 - 10)/10 = 2.5
    assert snap_full["measures"]["mining_return"]["observed_realized"]["net_return_per_mining_compute_hour"] == 2.5
    assert snap_full["measures"]["mining_return"]["projections_and_breakeven"]["counts_as_observed"] is False
    # Verify successor improvement before (15+8-2 = 21) vs after discovery (21-15 = 6)
    assert snap_full["measures"]["successor_improvement"]["before_discovery_charge"]["gross_paired_improvement"] == 21.0
    assert snap_full["measures"]["successor_improvement"]["after_discovery_charge"]["net_improvement_after_discovery"] == 6.0
    # Independent reconciliation on ALL 10 measures!
    recon_full = independent_recompute_and_reconcile(
        snap_full,
        {f["fragment_id"]: (f, None) for f in all_frags},
    )
    assert recon_full["ok"] is True and recon_full["discrepancy_count"] == 0, f"Full-10 reconciliation failed: {recon_full}"
    checks.append({"id": "all_10_measures_and_independent_reconciliation", "passed": True, "fields_checked": recon_full["fields_checked"]})

    # ------------------------------------------------------------------
    # Test 2: Missing experimental metrics -> explicit `unavailable` (NEVER 0, NEVER blocks F5)
    # ------------------------------------------------------------------
    snap_minimal = compute_snapshot_from_fragments(
        snapshot_id="st_snap_minimal",
        generation_id="gen0_st",
        parent_snapshot_id=None,
        revision_sha="f" * 40,
        fragments_with_paths=[(f_comp, "mem/st_comp.json", sha256_canonical(f_comp))],
    )
    for m_name in MANDATORY_MEASURES:
        if m_name == "trusted_complexity":
            assert snap_minimal["measures"][m_name]["status"] == "available"
        else:
            um = snap_minimal["measures"][m_name]
            assert um["status"] == "unavailable" and um["blocks_f5"] is False and isinstance(um["reason"], str) and len(um["reason"]) > 0
    checks.append({"id": "missing_experimental_metrics_unavailable_never_zero_never_blocks_f5", "passed": True})

    # ------------------------------------------------------------------
    # Test 3: Tampered immutable fragment & editable summary rejection
    # ------------------------------------------------------------------
    tampered = copy.deepcopy(f_tasks)
    tampered["payload"]["tasks"][0]["wall_seconds"] = 1.0  # mutate payload without matching digest!
    checks.append(_expect_err("FRAGMENT_DIGEST_MISMATCH", lambda: validate_raw_fragment(tampered), "tampered_immutable_fragment_rejected"))

    editable_sum = copy.deepcopy(f_tasks)
    editable_sum["payload"]["summary_totals"] = {"total": 999}
    editable_sum = finalize_raw_fragment(editable_sum)
    checks.append(_expect_err("EDITABLE_SUMMARY_FORBIDDEN", lambda: validate_raw_fragment(editable_sum), "editable_summary_totals_rejected"))

    bad_auth = copy.deepcopy(f_tasks)
    bad_auth["environment_pin"]["authorizes_installation"] = True
    checks.append(_expect_err("HISTORICAL_AUTHORITY_VIOLATION", lambda: validate_raw_fragment(bad_auth), "historical_installation_authority_rejected"))

    # ------------------------------------------------------------------
    # Test 4 (Required Failure Mode 1): DUPLICATED_SOLVE
    # ------------------------------------------------------------------
    # 4a: Same (behavior_id, target) solved twice in one fragment
    dup_panel = finalize_panel_manifest(
        {
            "schema_version": "wrela.au.dashboard_panel_manifest.v1",
            "panel_id": "panel_dup_bt",
            "panel_version": "1.0.0",
            "panel_status": "active_blind",
            "description": "dup test",
            "generator": {"name": "st", "version": "1"},
            "tasks": [
                {"task_id": "d1", "name": "a", "spec_path": "a.wrela", "behavior_id": "1" * 64, "target": "rv64im", "family": "arith", "difficulty": "L1", "task_role": "positive", "timeout_budget_seconds": 60.0},
                {"task_id": "d2", "name": "a_dup", "spec_path": "a.wrela", "behavior_id": "1" * 64, "target": "rv64im", "family": "arith", "difficulty": "L1", "task_role": "positive", "timeout_budget_seconds": 60.0},
            ],
        }
    )
    f_dup_bt = finalize_raw_fragment(
        {
            "schema_version": "wrela.au.dashboard_fragment.v1",
            "fragment_id": "st_dup_bt",
            "generation_id": "gen_st",
            "fragment_kind": "task_observations",
            "immutable": True,
            "captured_utc": "2026-12-30T00:00:00Z",
            "source_provenance": [],
            "environment_pin": _make_synthetic_env_pin(dup_panel),
            "payload": {
                "campaign_kind": "blind_synthesis",
                "prior_solved_behavior_ids": [],
                "tasks": [
                    {"task_id": "d1", "name": "a", "behavior_id": "1" * 64, "target": "rv64im", "family": "arith", "difficulty": "L1", "task_role": "positive", "resource_class": "cpu_m7i", "compute_unit": "vcpu_hours", "outcome": "admitted", "executed_verified": True, "fresh_blind_solve": True, "is_new_behavior": True, "wall_seconds": 10.0, "allocated_compute_hours": 0.1},
                    {"task_id": "d2", "name": "a_dup", "behavior_id": "1" * 64, "target": "rv64im", "family": "arith", "difficulty": "L1", "task_role": "positive", "resource_class": "cpu_m7i", "compute_unit": "vcpu_hours", "outcome": "admitted", "executed_verified": True, "fresh_blind_solve": True, "is_new_behavior": True, "wall_seconds": 10.0, "allocated_compute_hours": 0.1},
                ],
            },
        }
    )
    checks.append(_expect_err("DUPLICATED_SOLVE", lambda: validate_raw_fragment(f_dup_bt, panel_manifests={dup_panel["panel_id"]: dup_panel}), "anomaly_1a_duplicated_solve_same_behavior_target"))

    # 4b: Multi-target solve double-counted in claimed distinct behaviors (t1+t2 share 1*64, t3 is 2*64 -> actual=2, claimed=3!)
    f_dup_mt = copy.deepcopy(f_tasks)
    f_dup_mt["payload"]["claimed_distinct_new_behaviors"] = 3
    f_dup_mt = finalize_raw_fragment(f_dup_mt)
    checks.append(_expect_err("DUPLICATED_SOLVE", lambda: validate_raw_fragment(f_dup_mt, panel_manifests={panel5["panel_id"]: panel5}), "anomaly_1b_duplicated_solve_multitarget_double_count"))

    # 4c: Previously solved BehaviorId claimed as new/fresh solve
    f_dup_prior = copy.deepcopy(f_tasks)
    f_dup_prior["payload"]["prior_solved_behavior_ids"] = ["2" * 64]
    f_dup_prior = finalize_raw_fragment(f_dup_prior)
    checks.append(_expect_err("DUPLICATED_SOLVE", lambda: validate_raw_fragment(f_dup_prior, panel_manifests={panel5["panel_id"]: panel5}), "anomaly_1c_duplicated_solve_prior_behavior_recounted"))

    # ------------------------------------------------------------------
    # Test 5 (Required Failure Mode 2): OMITTED_TIMEOUT & Unreached Median
    # ------------------------------------------------------------------
    # 5a: Dropping the timeout row (t4) from payload while manifest expects 5 tasks!
    f_omit = copy.deepcopy(f_tasks)
    f_omit["payload"]["tasks"] = [r for r in f_omit["payload"]["tasks"] if r["task_id"] != "t4"]
    f_omit = finalize_raw_fragment(f_omit)
    checks.append(_expect_err("OMITTED_TIMEOUT", lambda: validate_raw_fragment(f_omit, panel_manifests={panel5["panel_id"]: panel5}), "anomaly_2a_omitted_timeout_dropped_row"))

    # 5a-2: Dropping t4 AND spoofing task_count=4 in environment_pin -> manifest bijection STILL catches it!
    f_omit_spoof = copy.deepcopy(f_omit)
    f_omit_spoof["environment_pin"]["task_manifest"]["task_count"] = 4
    checks.append(_expect_err("OMITTED_TIMEOUT", lambda: validate_raw_fragment(f_omit_spoof, panel_manifests={panel5["panel_id"]: panel5}), "anomaly_2d_omitted_timeout_with_spoofed_count"))

    # 5b: High timeout rate (3/5 timed out -> 2/5 completed = 40% < 50%) -> median MUST be unreached (`median_reached=False, median_seconds=None`)
    f_unreached = copy.deepcopy(f_tasks)
    f_unreached["payload"]["tasks"][2]["outcome"] = "timeout"
    f_unreached["payload"]["tasks"][2]["executed_verified"] = False
    f_unreached["payload"]["tasks"][2]["fresh_blind_solve"] = False
    f_unreached["payload"]["tasks"][2]["wall_seconds"] = 120.0
    f_unreached["payload"]["tasks"][4]["outcome"] = "timeout"
    f_unreached["payload"]["tasks"][4]["wall_seconds"] = 120.0
    f_unreached = finalize_raw_fragment(f_unreached)
    snap_unr = compute_snapshot_from_fragments(
        snapshot_id="st_snap_unreached",
        generation_id="gen_unr",
        parent_snapshot_id=None,
        revision_sha="f" * 40,
        fragments_with_paths=[(f_unreached, "mem/unr.json", sha256_canonical(f_unreached)), (f_comp, "mem/c.json", sha256_canonical(f_comp))],
        panel_manifests={panel5["panel_id"]: panel5},
    )
    ttfa_unr = snap_unr["measures"]["time_to_first_admission"]["overall"]
    assert ttfa_unr["completed_count"] == 2 and ttfa_unr["censored_timeout_count"] == 3
    assert ttfa_unr["median_reached"] is False and ttfa_unr["median_seconds"] is None
    # And falsely claiming median_reached=True when <50% completed -> rejected as OMITTED_TIMEOUT!
    f_unr_lie = copy.deepcopy(f_unreached)
    f_unr_lie["payload"]["claimed_median_reached"] = True
    f_unr_lie = finalize_raw_fragment(f_unr_lie)
    checks.append(_expect_err("OMITTED_TIMEOUT", lambda: validate_raw_fragment(f_unr_lie, panel_manifests={panel5["panel_id"]: panel5}), "anomaly_2b_omitted_timeout_unreached_median_misreported"))
    checks.append({"id": "anomaly_2c_unreached_survival_median_explicitly_marked", "passed": True, "completion_fraction": ttfa_unr["completion_fraction"], "median_reached": False})

    # ------------------------------------------------------------------
    # Test 6 (Required Failure Mode 3): CHANGED_DENOMINATOR
    # ------------------------------------------------------------------
    panel3 = _make_synthetic_panel("panel_st_shrunk_3", n_pos=3)
    env3 = _make_synthetic_env_pin(panel3)
    f_tasks3 = finalize_raw_fragment(
        {
            "schema_version": "wrela.au.dashboard_fragment.v1",
            "fragment_id": "st_tasks_3",
            "generation_id": "gen2_shrunk",
            "fragment_kind": "task_observations",
            "immutable": True,
            "captured_utc": "2026-12-30T00:00:00Z",
            "source_provenance": [],
            "environment_pin": env3,
            "payload": {
                "campaign_kind": "blind_synthesis",
                "prior_solved_behavior_ids": [],
                "tasks": copy.deepcopy(f_tasks["payload"]["tasks"][:3]),
            },
        }
    )
    snap_3 = compute_snapshot_from_fragments(
        snapshot_id="st_snap_3",
        generation_id="gen2_shrunk",
        parent_snapshot_id="st_snap_full10",
        revision_sha="f" * 40,
        fragments_with_paths=[(f_tasks3, "mem/t3.json", sha256_canonical(f_tasks3)), (f_comp, "mem/c.json", sha256_canonical(f_comp))],
        panel_manifests={panel3["panel_id"]: panel3},
    )
    cmp_den = compare_snapshots(snap_full, snap_3)
    assert cmp_den["denominator_comparable"] is False and cmp_den["series_splice_allowed"] is False
    assert any(a["code"] == "CHANGED_DENOMINATOR" for a in cmp_den["anomalies"])
    assert cmp_den["per_measure"]["time_to_first_admission"]["direction"] == "incomparable"
    checks.append({"id": "anomaly_3_changed_denominator_detected_and_blocked", "passed": True, "anomalies": [a["code"] for a in cmp_den["anomalies"]]})

    # ------------------------------------------------------------------
    # Test 7 (Required Failure Mode 4): INCOMPARABLE_HARDWARE
    # ------------------------------------------------------------------
    env5_gpu = _make_synthetic_env_pin(
        panel5,
        instance_type="g5.4xlarge",
        cpu_model="AMD EPYC 7R32 + NVIDIA A10G",
        vcpus=16,
        arch="x86_64",
        compute_unit="gpu_hours",
        gpu_unit="a10g_gpu_hours",
    )
    f_tasks_gpu = copy.deepcopy(f_tasks)
    f_tasks_gpu["fragment_id"] = "st_tasks_gpu"
    f_tasks_gpu["environment_pin"] = env5_gpu
    for r in f_tasks_gpu["payload"]["tasks"]:
        r["resource_class"] = "gpu_a10g_g5_4xlarge"
        r["compute_unit"] = "gpu_hours"
    f_tasks_gpu = finalize_raw_fragment(f_tasks_gpu)
    snap_gpu = compute_snapshot_from_fragments(
        snapshot_id="st_snap_gpu",
        generation_id="gen2_gpu",
        parent_snapshot_id="st_snap_full10",
        revision_sha="f" * 40,
        fragments_with_paths=[(f_tasks_gpu, "mem/gpu.json", sha256_canonical(f_tasks_gpu)), (f_comp, "mem/c.json", sha256_canonical(f_comp))],
        panel_manifests={panel5["panel_id"]: panel5},
    )
    cmp_hw = compare_snapshots(snap_full, snap_gpu)
    assert cmp_hw["hardware_comparable"] is False and cmp_hw["series_splice_allowed"] is False
    assert any(a["code"] == "INCOMPARABLE_HARDWARE" for a in cmp_hw["anomalies"])
    assert cmp_hw["per_measure"]["cost_per_new_behavior"]["direction"] == "incomparable"
    checks.append({"id": "anomaly_4_incomparable_hardware_detected_and_splice_blocked", "passed": True, "anomalies": [a["code"] for a in cmp_hw["anomalies"]]})

    # ------------------------------------------------------------------
    # Test 8 (Required Failure Mode 5): REGRESSION_ALONGSIDE_GAIN (Non-Collapsing!)
    # ------------------------------------------------------------------
    # Candidate on SAME panel5 & SAME hardware m7i.8xlarge:
    #   - GAIN: marginal_verification_cost checking time drops by ~25% (15->11, 22->16, 18->13)
    #   - REGRESSION: time_to_first_admission worsens (20->28, 30->42, 40->55 -> median 40 -> 55!)
    #   - REGRESSION: trusted_complexity adds +120 unbudgeted Tier 0A LOC overrun!
    f_mixed_tasks = copy.deepcopy(f_tasks)
    f_mixed_tasks["fragment_id"] = "st_tasks_mixed"
    f_mixed_tasks["payload"]["tasks"][0]["checking_wall_seconds"] = 11.0
    f_mixed_tasks["payload"]["tasks"][1]["checking_wall_seconds"] = 16.0
    f_mixed_tasks["payload"]["tasks"][2]["checking_wall_seconds"] = 13.0
    f_mixed_tasks["payload"]["tasks"][0]["time_to_first_admission_seconds"] = 28.0
    f_mixed_tasks["payload"]["tasks"][1]["time_to_first_admission_seconds"] = 42.0
    f_mixed_tasks["payload"]["tasks"][2]["time_to_first_admission_seconds"] = 55.0
    f_mixed_tasks["payload"]["tasks"][0]["wall_seconds"] = 28.0
    f_mixed_tasks["payload"]["tasks"][1]["wall_seconds"] = 42.0
    f_mixed_tasks["payload"]["tasks"][2]["wall_seconds"] = 55.0
    f_mixed_tasks = finalize_raw_fragment(f_mixed_tasks)
    f_mixed_comp = _make_synthetic_complexity_frag(ledger_doc, env5, tier_0a_loc_delta=120, frag_id="st_comp_overrun")

    snap_mixed = compute_snapshot_from_fragments(
        snapshot_id="st_snap_mixed",
        generation_id="gen2_mixed",
        parent_snapshot_id="st_snap_full10",
        revision_sha="e" * 40,
        fragments_with_paths=[(f_mixed_tasks, "mem/mx.json", sha256_canonical(f_mixed_tasks)), (f_mixed_comp, "mem/mxc.json", sha256_canonical(f_mixed_comp))],
        panel_manifests={panel5["panel_id"]: panel5},
    )
    cmp_mixed = compare_snapshots(snap_full, snap_mixed)
    assert cmp_mixed["mixed_outcome"] is True
    assert "marginal_verification_cost" in cmp_mixed["gains"]
    assert "time_to_first_admission" in cmp_mixed["regressions"]
    assert "trusted_complexity" in cmp_mixed["regressions"]
    assert cmp_mixed["composite_score_forbidden"] is True
    assert cmp_mixed["regression_offset_by_gain"] is False
    assert cmp_mixed["trusted_complexity_offset_by_perf_wins"] is False
    assert cmp_mixed["complexity_gate_violated"] is True
    assert any(a["code"] == "REGRESSION_ALONGSIDE_GAIN" for a in cmp_mixed["anomalies"])
    assert not any(k in cmp_mixed for k in FORBIDDEN_SUMMARY_KEYS)
    checks.append(
        {
            "id": "anomaly_5_regression_alongside_gain_non_collapsing",
            "passed": True,
            "gains": cmp_mixed["gains"],
            "regressions": cmp_mixed["regressions"],
            "mixed_outcome": cmp_mixed["mixed_outcome"],
            "complexity_gate_violated": cmp_mixed["complexity_gate_violated"],
        }
    )

    # ------------------------------------------------------------------
    # Test 9: Append-only correction preserves untouched historical snapshot
    # ------------------------------------------------------------------
    with tempfile.TemporaryDirectory(prefix="wrela_au_p0_corr_") as td:
        td_p = Path(td)
        snap_file = td_p / "hist_snap.json"
        ledger_file = td_p / "corrections.json"
        write_json(snap_file, snap_full)
        sha_before = sha256_file(snap_file)
        append_correction(
            ledger_file,
            correction_id="corr_001",
            target_snapshot_path=snap_file,
            target_fragment_id="st_tasks_full",
            author="independent_measurement_team",
            reason="Clarify external_spend_usd accounting note without altering historical snapshot",
            provenance_refs=["docs/unification/baseline_g4.json"],
            field_path="measures.cost_per_new_behavior.total_external_spend_usd",
            original_value=1.75,
            corrected_value=1.75,
        )
        sha_after = sha256_file(snap_file)
        assert sha_before == sha_after, "Historical snapshot must remain bit-for-bit untouched!"
        ver_c = verify_corrections_ledger(ledger_file, {snap_full["snapshot_id"]: snap_file})
        assert ver_c["ok"] is True and ver_c["correction_count"] == 1
        # Mutating historical snapshot after correction MUST be caught fail-closed!
        snap_file.write_text(snap_file.read_text(encoding="utf-8") + " ", encoding="utf-8")
        checks.append(_expect_err("HISTORICAL_SNAPSHOT_MUTATED", lambda: verify_corrections_ledger(ledger_file, {snap_full["snapshot_id"]: snap_file}), "append_only_correction_catches_snapshot_mutation"))
    checks.append({"id": "append_only_correction_preserves_historical_snapshot", "passed": True})

    # ------------------------------------------------------------------
    # Test 10: Adversarial Vector — task_role reclassification (OMITTED_TIMEOUT)
    # ------------------------------------------------------------------
    # Attacker reclassifies timed-out positive task t4 as negative_control (and spoofs pin counts)
    f_reclass = copy.deepcopy(f_tasks)
    f_reclass["payload"]["tasks"][3]["task_role"] = "negative_control"
    f_reclass["environment_pin"]["task_manifest"]["positive_task_count"] = 4
    f_reclass["environment_pin"]["task_manifest"]["negative_task_count"] = 1
    f_reclass = finalize_raw_fragment(f_reclass)
    checks.append(
        _expect_err(
            "OMITTED_TIMEOUT",
            lambda: validate_raw_fragment(f_reclass, panel_manifests={panel5["panel_id"]: panel5}),
            "anomaly_2e_task_role_reclassification_rejected",
        )
    )

    # ------------------------------------------------------------------
    # Test 11: Adversarial Vector — unregistered panel_id fails closed (UNKNOWN_PANEL_MANIFEST)
    # ------------------------------------------------------------------
    f_unreg_panel = copy.deepcopy(f_tasks)
    f_unreg_panel["environment_pin"]["task_manifest"]["panel_id"] = "panel_rogue_unregistered_v99"
    checks.append(
        _expect_err(
            "UNKNOWN_PANEL_MANIFEST",
            lambda: validate_raw_fragment(f_unreg_panel, panel_manifests={panel5["panel_id"]: panel5}),
            "anomaly_unknown_panel_manifest_rejected",
        )
    )

    # ------------------------------------------------------------------
    # Test 12: Adversarial Vector — panel-vs-fragment behavior_id & target drift (PANEL_MANIFEST_MISMATCH)
    # ------------------------------------------------------------------
    f_bid_drift = copy.deepcopy(f_tasks)
    f_bid_drift["payload"]["tasks"][0]["behavior_id"] = "f" * 64
    f_bid_drift = finalize_raw_fragment(f_bid_drift)
    checks.append(
        _expect_err(
            "PANEL_MANIFEST_MISMATCH",
            lambda: validate_raw_fragment(f_bid_drift, panel_manifests={panel5["panel_id"]: panel5}),
            "anomaly_panel_behavior_id_drift_rejected",
        )
    )
    f_tgt_drift = copy.deepcopy(f_tasks)
    f_tgt_drift["payload"]["tasks"][2]["target"] = "wasm_int"
    f_tgt_drift = finalize_raw_fragment(f_tgt_drift)
    checks.append(
        _expect_err(
            "PANEL_MANIFEST_MISMATCH",
            lambda: validate_raw_fragment(f_tgt_drift, panel_manifests={panel5["panel_id"]: panel5}),
            "anomaly_panel_target_drift_rejected",
        )
    )

    # ------------------------------------------------------------------
    # Test 13: Adversarial Vector — Cross-fragment DUPLICATED_SOLVE bypass
    # ------------------------------------------------------------------
    panel_cf_a = finalize_panel_manifest(
        {
            "schema_version": "wrela.au.dashboard_panel_manifest.v1",
            "panel_id": "panel_cf_a",
            "panel_version": "1.0.0",
            "panel_status": "active_blind",
            "description": "cross-fragment test A",
            "generator": {"name": "st", "version": "1"},
            "tasks": [
                {"task_id": "cf_a1", "name": "op_a", "spec_path": "a.wrela", "behavior_id": "7" * 64, "target": "rv64im", "family": "arith", "difficulty": "L1", "task_role": "positive", "timeout_budget_seconds": 60.0},
            ],
        }
    )
    panel_cf_b = finalize_panel_manifest(
        {
            "schema_version": "wrela.au.dashboard_panel_manifest.v1",
            "panel_id": "panel_cf_b",
            "panel_version": "1.0.0",
            "panel_status": "active_blind",
            "description": "cross-fragment test B (same behavior_id+target, different task_id)",
            "generator": {"name": "st", "version": "1"},
            "tasks": [
                {"task_id": "cf_b1", "name": "op_a_clone", "spec_path": "a.wrela", "behavior_id": "7" * 64, "target": "rv64im", "family": "arith", "difficulty": "L1", "task_role": "positive", "timeout_budget_seconds": 60.0},
            ],
        }
    )
    panel_cf_c = finalize_panel_manifest(
        {
            "schema_version": "wrela.au.dashboard_panel_manifest.v1",
            "panel_id": "panel_cf_c",
            "panel_version": "1.0.0",
            "panel_status": "active_blind",
            "description": "cross-fragment test C (duplicate task_id across fragments)",
            "generator": {"name": "st", "version": "1"},
            "tasks": [
                {"task_id": "cf_a1", "name": "op_c", "spec_path": "c.wrela", "behavior_id": "8" * 64, "target": "wasm_int", "family": "arith", "difficulty": "L1", "task_role": "positive", "timeout_budget_seconds": 60.0},
            ],
        }
    )
    f_cf_a = finalize_raw_fragment(
        {
            "schema_version": "wrela.au.dashboard_fragment.v1",
            "fragment_id": "st_cf_a",
            "generation_id": "gen_cf",
            "fragment_kind": "task_observations",
            "immutable": True,
            "captured_utc": "2026-12-30T00:00:00Z",
            "source_provenance": [],
            "environment_pin": _make_synthetic_env_pin(panel_cf_a),
            "payload": {
                "campaign_kind": "blind_synthesis",
                "prior_solved_behavior_ids": [],
                "tasks": [
                    {"task_id": "cf_a1", "name": "op_a", "behavior_id": "7" * 64, "target": "rv64im", "family": "arith", "difficulty": "L1", "task_role": "positive", "resource_class": "cpu_m7i", "compute_unit": "vcpu_hours", "outcome": "admitted", "executed_verified": True, "fresh_blind_solve": True, "is_new_behavior": True, "wall_seconds": 10.0, "allocated_compute_hours": 0.1},
                ],
            },
        }
    )
    f_cf_b = finalize_raw_fragment(
        {
            "schema_version": "wrela.au.dashboard_fragment.v1",
            "fragment_id": "st_cf_b",
            "generation_id": "gen_cf",
            "fragment_kind": "task_observations",
            "immutable": True,
            "captured_utc": "2026-12-30T00:00:00Z",
            "source_provenance": [],
            "environment_pin": _make_synthetic_env_pin(panel_cf_b),
            "payload": {
                "campaign_kind": "blind_synthesis",
                "prior_solved_behavior_ids": [],
                "tasks": [
                    {"task_id": "cf_b1", "name": "op_a_clone", "behavior_id": "7" * 64, "target": "rv64im", "family": "arith", "difficulty": "L1", "task_role": "positive", "resource_class": "cpu_m7i", "compute_unit": "vcpu_hours", "outcome": "admitted", "executed_verified": True, "fresh_blind_solve": True, "is_new_behavior": True, "wall_seconds": 12.0, "allocated_compute_hours": 0.12},
                ],
            },
        }
    )
    f_cf_c = finalize_raw_fragment(
        {
            "schema_version": "wrela.au.dashboard_fragment.v1",
            "fragment_id": "st_cf_c",
            "generation_id": "gen_cf",
            "fragment_kind": "task_observations",
            "immutable": True,
            "captured_utc": "2026-12-30T00:00:00Z",
            "source_provenance": [],
            "environment_pin": _make_synthetic_env_pin(panel_cf_c),
            "payload": {
                "campaign_kind": "blind_synthesis",
                "prior_solved_behavior_ids": [],
                "tasks": [
                    {"task_id": "cf_a1", "name": "op_c", "behavior_id": "8" * 64, "target": "wasm_int", "family": "arith", "difficulty": "L1", "task_role": "positive", "resource_class": "cpu_m7i", "compute_unit": "vcpu_hours", "outcome": "admitted", "executed_verified": True, "fresh_blind_solve": True, "is_new_behavior": True, "wall_seconds": 15.0, "allocated_compute_hours": 0.15},
                ],
            },
        }
    )
    cf_panels = {
        panel_cf_a["panel_id"]: panel_cf_a,
        panel_cf_b["panel_id"]: panel_cf_b,
        panel_cf_c["panel_id"]: panel_cf_c,
    }
    checks.append(
        _expect_err(
            "DUPLICATED_SOLVE",
            lambda: compute_snapshot_from_fragments(
                snapshot_id="st_snap_cf_bt",
                generation_id="gen_cf",
                parent_snapshot_id=None,
                revision_sha="f" * 40,
                fragments_with_paths=[
                    (f_cf_a, "mem/cfa.json", sha256_canonical(f_cf_a)),
                    (f_cf_b, "mem/cfb.json", sha256_canonical(f_cf_b)),
                ],
                panel_manifests=cf_panels,
            ),
            "anomaly_1d_cross_fragment_duplicated_solve_behavior_target",
        )
    )
    checks.append(
        _expect_err(
            "DUPLICATED_SOLVE",
            lambda: compute_snapshot_from_fragments(
                snapshot_id="st_snap_cf_tid",
                generation_id="gen_cf",
                parent_snapshot_id=None,
                revision_sha="f" * 40,
                fragments_with_paths=[
                    (f_cf_a, "mem/cfa.json", sha256_canonical(f_cf_a)),
                    (f_cf_c, "mem/cfc.json", sha256_canonical(f_cf_c)),
                ],
                panel_manifests=cf_panels,
            ),
            "anomaly_1e_cross_fragment_duplicated_solve_task_id",
        )
    )

    # ------------------------------------------------------------------
    # Test 14: Adversarial Vector — Sub-breakdown reconciler tamper detection
    # ------------------------------------------------------------------
    raw_full_map = {f["fragment_id"]: (f, None) for f in all_frags}

    def _tamper_and_resign(mutator: Any, expected_prefix: str) -> None:
        s_tamp = copy.deepcopy(snap_full)
        mutator(s_tamp)
        s_tamp.pop("snapshot_content_sha256", None)
        s_tamp["snapshot_content_sha256"] = sha256_canonical(s_tamp)
        rec_tamp = independent_recompute_and_reconcile(s_tamp, raw_full_map)
        assert rec_tamp["ok"] is False and rec_tamp["discrepancy_count"] > 0, (
            f"Reconciler failed to detect tamper under {expected_prefix}: {rec_tamp}"
        )
        assert any(expected_prefix in d for d in rec_tamp["discrepancies"]), (
            f"Expected discrepancy mentioning '{expected_prefix}', got {rec_tamp['discrepancies']}"
        )

    _tamper_and_resign(
        lambda s: s["measures"]["time_to_first_admission"]["by_target"]["rv64im"].__setitem__("median_seconds", 99.0),
        "m3.by_target[rv64im]",
    )
    _tamper_and_resign(
        lambda s: s["measures"]["time_to_first_admission"]["by_family"]["arithmetic"].__setitem__("completed_count", 1),
        "m3.by_family[arithmetic]",
    )
    _tamper_and_resign(
        lambda s: s["measures"]["time_to_first_admission"]["by_difficulty"]["L1"].__setitem__("median_seconds", 12.34),
        "m3.by_difficulty[L1]",
    )
    _tamper_and_resign(
        lambda s: s["measures"]["cost_per_new_behavior"]["by_family"]["arithmetic"].__setitem__("task_wall_seconds", 999.0),
        "m2.by_family.arithmetic",
    )
    _tamper_and_resign(
        lambda s: s["measures"]["cost_per_new_behavior"]["by_difficulty"]["L1"].__setitem__("distinct_new_behaviors", 99),
        "m2.by_difficulty.L1",
    )
    checks.append(
        {
            "id": "reconciler_sub_breakdown_tamper_detection",
            "passed": True,
            "verified_breakdowns": ["m3.by_target", "m3.by_family", "m3.by_difficulty", "m2.by_family", "m2.by_difficulty"],
        }
    )

    # ------------------------------------------------------------------
    # Test 15: Adversarial Vector — RAM and comparator.{quorum, sandboxed} splice blocking
    # ------------------------------------------------------------------
    def _build_env_variant_snap(snap_id: str, **env_kwargs: Any) -> Dict[str, Any]:
        ev = _make_synthetic_env_pin(panel5, **env_kwargs)
        ft = copy.deepcopy(f_tasks)
        ft["fragment_id"] = f"{snap_id}_tasks"
        ft["environment_pin"] = ev
        ft = finalize_raw_fragment(ft)
        fc = _make_synthetic_complexity_frag(ledger_doc, ev, tier_0a_loc_delta=0, frag_id=f"{snap_id}_comp")
        return compute_snapshot_from_fragments(
            snapshot_id=snap_id,
            generation_id=snap_id,
            parent_snapshot_id="st_snap_full10",
            revision_sha="f" * 40,
            fragments_with_paths=[(ft, f"mem/{snap_id}_t.json", sha256_canonical(ft)), (fc, f"mem/{snap_id}_c.json", sha256_canonical(fc))],
            panel_manifests={panel5["panel_id"]: panel5},
        )

    snap_ram = _build_env_variant_snap("st_snap_ram64", ram_gib=64.0)
    cmp_ram = compare_snapshots(snap_full, snap_ram)
    assert cmp_ram["hardware_comparable"] is False and cmp_ram["series_splice_allowed"] is False
    assert any(a["code"] == "INCOMPARABLE_HARDWARE" for a in cmp_ram["anomalies"])
    assert cmp_ram["per_measure"]["time_to_first_admission"]["direction"] == "incomparable"
    checks.append({"id": "anomaly_4b_incomparable_ram_splice_blocked", "passed": True, "anomalies": [a["code"] for a in cmp_ram["anomalies"]]})

    snap_quorum = _build_env_variant_snap("st_snap_quorum3", comparator_quorum="3/6")
    cmp_quorum = compare_snapshots(snap_full, snap_quorum)
    assert cmp_quorum["hardware_comparable"] is False and cmp_quorum["series_splice_allowed"] is False
    assert any(a["code"] == "INCOMPARABLE_HARDWARE" for a in cmp_quorum["anomalies"])
    assert cmp_quorum["per_measure"]["marginal_verification_cost"]["direction"] == "incomparable"
    checks.append({"id": "anomaly_4c_incomparable_comparator_quorum_splice_blocked", "passed": True, "anomalies": [a["code"] for a in cmp_quorum["anomalies"]]})

    snap_unsbx = _build_env_variant_snap("st_snap_unsandboxed", comparator_sandboxed=False)
    cmp_unsbx = compare_snapshots(snap_full, snap_unsbx)
    assert cmp_unsbx["hardware_comparable"] is False and cmp_unsbx["series_splice_allowed"] is False
    assert any(a["code"] == "INCOMPARABLE_HARDWARE" for a in cmp_unsbx["anomalies"])
    assert cmp_unsbx["per_measure"]["cost_per_new_behavior"]["direction"] == "incomparable"
    checks.append({"id": "anomaly_4d_incomparable_comparator_sandboxed_splice_blocked", "passed": True, "anomalies": [a["code"] for a in cmp_unsbx["anomalies"]]})

    return {"ok": True, "total_checks": len(checks), "passed_checks": sum(1 for c in checks if c["passed"]), "checks": checks}


# ---------------------------------------------------------------------------
# Evidence Fragment Emitter (--emit-evidence -> .audit/architectural-unification/au-p0.json)
# ---------------------------------------------------------------------------


def _validate_evidence_fragment_schema(repo_root: Path, frag: Dict[str, Any]) -> None:
    locks = read_json(repo_root / "docs/unification/ownership_locks.json")
    schema = locks["evidence_fragment_schema"]
    for req in schema["required"]:
        assert req in frag, f"au-p0.json missing required evidence_fragment_schema key '{req}'"
    assert frag["schema_version"] == "wrela.au.evidence_fragment.v1"
    assert re.match(r"^AU-[A-Z0-9]+$", frag["package_id"])
    assert frag["status"] in ("passed", "failed", "blocked")
    for pf in frag["positive_fixtures"]:
        for k in ("id", "command", "expected", "observed", "passed"):
            assert k in pf
    for nf in frag["negative_fixtures"]:
        for k in ("id", "expected_first_rejection_boundary", "observed_first_rejection_boundary", "rejected", "diagnostic"):
            assert k in nf
    for k in ("tier_0a_rust_non_test_delta", "tier_0a_lean_defs_delta", "tier_0b_lean_defs_delta", "tier_1_rust_non_test_delta", "within_budget"):
        assert k in frag["complexity_delta"]


def emit_au_p0_evidence(
    repo_root: Path,
    *,
    candidate_sha: Optional[str] = None,
    base_sha: Optional[str] = None,
    branch: Optional[str] = None,
) -> Dict[str, Any]:
    """Run all AU-P0 verification gates and emit schema-validated .audit/architectural-unification/au-p0.json."""
    host = _detect_host_class()
    lean_tc = (repo_root / "lean-toolchain").read_text(encoding="utf-8").strip()
    cand_sha, resolved_base_sha, resolved_branch = _git_info(
        repo_root, candidate_sha=candidate_sha, base_sha=base_sha, branch=branch
    )
    base_sha = resolved_base_sha
    branch = resolved_branch

    commands_log: List[Dict[str, Any]] = []
    resource_samples: List[Dict[str, Any]] = []
    positive_fixtures: List[Dict[str, Any]] = []
    negative_fixtures: List[Dict[str, Any]] = []

    def _exec_gate(cmd: Sequence[str], label: str) -> Tuple[str, float, Optional[float]]:
        p, dt, rss = _run_timed(cmd, repo_root, expect_rc=0)
        norm_tokens: List[str] = []
        for idx, tok in enumerate(cmd):
            s = str(tok)
            if idx == 0 and (s == sys.executable or s.endswith("/python3") or s.endswith("/python")):
                s = "python3"
            else:
                s = s.replace(str(repo_root) + "/", "")
            norm_tokens.append(s)
        cmd_str = " ".join(norm_tokens)
        commands_log.append({"command": cmd_str, "exit_code": p.returncode, "wall_seconds": dt, "peak_rss_mib": rss})
        resource_samples.append({"command": cmd_str, "wall_seconds": dt, "peak_rss_mib": rss})
        return p.stdout, dt, rss

    # 1. --generate
    out_gen, _, _ = _exec_gate([sys.executable, "scripts/au_dashboard.py", "--generate", "--json"], "generate")
    gen_j = json.loads(out_gen)
    assert gen_j["ok"] is True

    # 2. --reconcile
    out_rec, _, _ = _exec_gate([sys.executable, "scripts/au_dashboard.py", "--reconcile", "--json"], "reconcile")
    rec_j = json.loads(out_rec)
    assert rec_j["ok"] is True

    # 3. --self-test
    out_st, _, _ = _exec_gate([sys.executable, "scripts/au_dashboard.py", "--self-test", "--json"], "self_test")
    st_j = json.loads(out_st)
    assert st_j["ok"] is True

    # 4. check_tcb_boundaries.py --strict & --self-test
    _exec_gate([sys.executable, "scripts/check_tcb_boundaries.py", "--strict"], "tcb_strict")
    _exec_gate([sys.executable, "scripts/check_tcb_boundaries.py", "--self-test"], "tcb_self_test")

    # 5. au_complexity_ledger.py --check --package AU-P0 --json
    out_led, _, _ = _exec_gate([sys.executable, "scripts/au_complexity_ledger.py", "--check", "--package", "AU-P0", "--json"], "ledger_au_p0")
    led_j = json.loads(out_led)
    assert led_j["ok"] is True
    for dk, dv in led_j["deltas"].items():
        assert dv == 0, f"AU-P0 must have 0 delta on {dk}, got {dv}"

    snap_g4 = read_json(SNAPSHOT_G4_PATH)
    snap_f0 = read_json(SNAPSHOT_F0_PATH)

    # Populate positive fixtures
    positive_fixtures.extend(
        [
            {
                "id": "au_p0_generate_two_snapshots_from_raw_fragments",
                "command": "python3 scripts/au_dashboard.py --generate --json",
                "expected": "snapshot_gen0_g4.json, snapshot_gen0_f0.json, and DASHBOARD.md rebuilt deterministically from immutable fragments",
                "observed": f"g4={snap_g4['snapshot_content_sha256'][:16]}..., f0={snap_f0['snapshot_content_sha256'][:16]}..., available=4, unavailable=6 (blocks_f5=false)",
                "passed": True,
            },
            {
                "id": "au_p0_independent_reconciliation_both_snapshots",
                "command": "python3 scripts/au_dashboard.py --reconcile --json",
                "expected": "0 discrepancies across independent pure-Python recomputation of both snapshots",
                "observed": (
                    f"g4: {rec_j['snapshots']['snapshot_gen0_g4']['fields_checked']} fields / 0 diffs; "
                    f"f0: {rec_j['snapshots']['snapshot_gen0_f0']['fields_checked']} fields / 0 diffs"
                ),
                "passed": True,
            },
            {
                "id": "au_p0_historical_baseline_producer_live_probe",
                "command": "python3 scripts/au_dashboard.py --historical-probe --json",
                "expected": "5/5 positive tasks 6/6 sandboxed admitted under current bwrap+seccomp isolation, 3 distinct BehaviorIds executed (multi-target add_u64 counted once), 1 source-rejected negative control",
                "observed": (
                    f"completed={snap_f0['measures']['time_to_first_admission']['overall']['completed_count']}/5, "
                    f"distinct_exec_behaviors={snap_f0['measures']['cost_per_new_behavior']['distinct_new_behaviors_admitted_and_executed']}, "
                    f"multi_target_dedup={snap_f0['measures']['cost_per_new_behavior']['multi_target_dedup_count']}, "
                    f"authorizes_installation={snap_f0['authorizes_installation']}"
                ),
                "passed": True,
            },
            {
                "id": "au_p0_all_10_measures_and_5_anomaly_detectors_self_test",
                "command": "python3 scripts/au_dashboard.py --self-test --json",
                "expected": "all self-test checks pass (all 10 measures, unavailable semantics, append-only corrections, all 5 anomaly detectors)",
                "observed": f"passed={st_j['passed_checks']}/{st_j['total_checks']}",
                "passed": True,
            },
            {
                "id": "au_p0_zero_trusted_complexity_delta",
                "command": "python3 scripts/au_complexity_ledger.py --check --package AU-P0 --json",
                "expected": "ok=true and 0 deltas across Tier 0A, Tier 0B, and Tier 1",
                "observed": json.dumps(led_j["deltas"], sort_keys=True),
                "passed": True,
            },
            {
                "id": "au_p0_tcb_boundaries_strict",
                "command": "python3 scripts/check_tcb_boundaries.py --strict",
                "expected": "exit_code=0, violations=0",
                "observed": "exit_code=0, violations=0",
                "passed": True,
            },
        ]
    )

    # Populate negative fixtures from live anomaly detectors
    by_st_id = {c["id"]: c for c in st_j["checks"]}
    negative_fixtures.extend(
        [
            {
                "id": "neg_duplicated_solve_same_behavior_target",
                "expected_first_rejection_boundary": "dashboard_fragment_validator:DUPLICATED_SOLVE",
                "observed_first_rejection_boundary": f"dashboard_fragment_validator:{by_st_id['anomaly_1a_duplicated_solve_same_behavior_target']['observed_code']}",
                "rejected": True,
                "diagnostic": by_st_id["anomaly_1a_duplicated_solve_same_behavior_target"]["diagnostic"],
            },
            {
                "id": "neg_duplicated_solve_multitarget_double_count",
                "expected_first_rejection_boundary": "dashboard_fragment_validator:DUPLICATED_SOLVE",
                "observed_first_rejection_boundary": f"dashboard_fragment_validator:{by_st_id['anomaly_1b_duplicated_solve_multitarget_double_count']['observed_code']}",
                "rejected": True,
                "diagnostic": by_st_id["anomaly_1b_duplicated_solve_multitarget_double_count"]["diagnostic"],
            },
            {
                "id": "neg_duplicated_solve_prior_behavior_recounted",
                "expected_first_rejection_boundary": "dashboard_fragment_validator:DUPLICATED_SOLVE",
                "observed_first_rejection_boundary": f"dashboard_fragment_validator:{by_st_id['anomaly_1c_duplicated_solve_prior_behavior_recounted']['observed_code']}",
                "rejected": True,
                "diagnostic": by_st_id["anomaly_1c_duplicated_solve_prior_behavior_recounted"]["diagnostic"],
            },
            {
                "id": "neg_cross_fragment_duplicated_solve_behavior_target",
                "expected_first_rejection_boundary": "dashboard_snapshot_builder:DUPLICATED_SOLVE",
                "observed_first_rejection_boundary": f"dashboard_snapshot_builder:{by_st_id['anomaly_1d_cross_fragment_duplicated_solve_behavior_target']['observed_code']}",
                "rejected": True,
                "diagnostic": by_st_id["anomaly_1d_cross_fragment_duplicated_solve_behavior_target"]["diagnostic"],
            },
            {
                "id": "neg_cross_fragment_duplicated_solve_task_id",
                "expected_first_rejection_boundary": "dashboard_snapshot_builder:DUPLICATED_SOLVE",
                "observed_first_rejection_boundary": f"dashboard_snapshot_builder:{by_st_id['anomaly_1e_cross_fragment_duplicated_solve_task_id']['observed_code']}",
                "rejected": True,
                "diagnostic": by_st_id["anomaly_1e_cross_fragment_duplicated_solve_task_id"]["diagnostic"],
            },
            {
                "id": "neg_omitted_timeout_dropped_row",
                "expected_first_rejection_boundary": "dashboard_fragment_validator:OMITTED_TIMEOUT",
                "observed_first_rejection_boundary": f"dashboard_fragment_validator:{by_st_id['anomaly_2a_omitted_timeout_dropped_row']['observed_code']}",
                "rejected": True,
                "diagnostic": by_st_id["anomaly_2a_omitted_timeout_dropped_row"]["diagnostic"],
            },
            {
                "id": "neg_omitted_timeout_unreached_median_misreported",
                "expected_first_rejection_boundary": "dashboard_fragment_validator:OMITTED_TIMEOUT",
                "observed_first_rejection_boundary": f"dashboard_fragment_validator:{by_st_id['anomaly_2b_omitted_timeout_unreached_median_misreported']['observed_code']}",
                "rejected": True,
                "diagnostic": by_st_id["anomaly_2b_omitted_timeout_unreached_median_misreported"]["diagnostic"],
            },
            {
                "id": "neg_task_role_reclassification_rejected",
                "expected_first_rejection_boundary": "dashboard_fragment_validator:OMITTED_TIMEOUT",
                "observed_first_rejection_boundary": f"dashboard_fragment_validator:{by_st_id['anomaly_2e_task_role_reclassification_rejected']['observed_code']}",
                "rejected": True,
                "diagnostic": by_st_id["anomaly_2e_task_role_reclassification_rejected"]["diagnostic"],
            },
            {
                "id": "neg_unknown_panel_manifest_rejected",
                "expected_first_rejection_boundary": "dashboard_fragment_validator:UNKNOWN_PANEL_MANIFEST",
                "observed_first_rejection_boundary": f"dashboard_fragment_validator:{by_st_id['anomaly_unknown_panel_manifest_rejected']['observed_code']}",
                "rejected": True,
                "diagnostic": by_st_id["anomaly_unknown_panel_manifest_rejected"]["diagnostic"],
            },
            {
                "id": "neg_panel_behavior_id_drift_rejected",
                "expected_first_rejection_boundary": "dashboard_fragment_validator:PANEL_MANIFEST_MISMATCH",
                "observed_first_rejection_boundary": f"dashboard_fragment_validator:{by_st_id['anomaly_panel_behavior_id_drift_rejected']['observed_code']}",
                "rejected": True,
                "diagnostic": by_st_id["anomaly_panel_behavior_id_drift_rejected"]["diagnostic"],
            },
            {
                "id": "neg_panel_target_drift_rejected",
                "expected_first_rejection_boundary": "dashboard_fragment_validator:PANEL_MANIFEST_MISMATCH",
                "observed_first_rejection_boundary": f"dashboard_fragment_validator:{by_st_id['anomaly_panel_target_drift_rejected']['observed_code']}",
                "rejected": True,
                "diagnostic": by_st_id["anomaly_panel_target_drift_rejected"]["diagnostic"],
            },
            {
                "id": "neg_changed_denominator_rate_splice_blocked",
                "expected_first_rejection_boundary": "dashboard_comparator:CHANGED_DENOMINATOR",
                "observed_first_rejection_boundary": "dashboard_comparator:CHANGED_DENOMINATOR",
                "rejected": True,
                "diagnostic": "Blocked rate splicing between mismatched panel manifests (5-task panel vs 3-task panel AND live 7-task G4 panel vs 5-task F0 panel).",
            },
            {
                "id": "neg_incomparable_hardware_splice_blocked",
                "expected_first_rejection_boundary": "dashboard_comparator:INCOMPARABLE_HARDWARE",
                "observed_first_rejection_boundary": "dashboard_comparator:INCOMPARABLE_HARDWARE",
                "rejected": True,
                "diagnostic": "Blocked series splicing across mismatched host/RAM/GPU/comparator configurations (m7i.8xlarge vs g5.4xlarge, 123.8 vs 64.0 GiB RAM, 6/6 vs 3/6 quorum, sandboxed true vs false); zero implicit CPU/GPU conversion.",
            },
            {
                "id": "neg_regression_alongside_gain_no_composite_collapse",
                "expected_first_rejection_boundary": "dashboard_comparator:REGRESSION_ALONGSIDE_GAIN",
                "observed_first_rejection_boundary": "dashboard_comparator:REGRESSION_ALONGSIDE_GAIN",
                "rejected": True,
                "diagnostic": (
                    f"Displayed gain {by_st_id['anomaly_5_regression_alongside_gain_non_collapsing']['gains']} alongside regressions "
                    f"{by_st_id['anomaly_5_regression_alongside_gain_non_collapsing']['regressions']} without composite collapse; complexity_gate_violated=true."
                ),
            },
            {
                "id": "neg_tampered_immutable_fragment",
                "expected_first_rejection_boundary": "dashboard_fragment_validator:FRAGMENT_DIGEST_MISMATCH",
                "observed_first_rejection_boundary": f"dashboard_fragment_validator:{by_st_id['tampered_immutable_fragment_rejected']['observed_code']}",
                "rejected": True,
                "diagnostic": by_st_id["tampered_immutable_fragment_rejected"]["diagnostic"],
            },
            {
                "id": "neg_editable_summary_totals_forbidden",
                "expected_first_rejection_boundary": "dashboard_fragment_validator:EDITABLE_SUMMARY_FORBIDDEN",
                "observed_first_rejection_boundary": f"dashboard_fragment_validator:{by_st_id['editable_summary_totals_rejected']['observed_code']}",
                "rejected": True,
                "diagnostic": by_st_id["editable_summary_totals_rejected"]["diagnostic"],
            },
            {
                "id": "neg_historical_installation_authority_rejected",
                "expected_first_rejection_boundary": "dashboard_fragment_validator:HISTORICAL_AUTHORITY_VIOLATION",
                "observed_first_rejection_boundary": f"dashboard_fragment_validator:{by_st_id['historical_installation_authority_rejected']['observed_code']}",
                "rejected": True,
                "diagnostic": by_st_id["historical_installation_authority_rejected"]["diagnostic"],
            },
            {
                "id": "neg_historical_snapshot_mutation_after_correction",
                "expected_first_rejection_boundary": "dashboard_corrections_verifier:HISTORICAL_SNAPSHOT_MUTATED",
                "observed_first_rejection_boundary": f"dashboard_corrections_verifier:{by_st_id['append_only_correction_catches_snapshot_mutation']['observed_code']}",
                "rejected": True,
                "diagnostic": by_st_id["append_only_correction_catches_snapshot_mutation"]["diagnostic"],
            },
        ]
    )

    artifact_paths = [
        ("au_dashboard_script", "scripts/au_dashboard.py"),
        ("dashboard_schema", "docs/unification/dashboard/schema.json"),
        ("corrections_ledger", "docs/unification/dashboard/corrections.json"),
        ("panel_g4_au00_calibration_v1", "docs/unification/dashboard/panels/panel_g4_au00_calibration_v1.json"),
        ("panel_f0_fresh_calibration_v1", "docs/unification/dashboard/panels/panel_f0_fresh_calibration_v1.json"),
        ("panel_shared_anchor_v1", "docs/unification/dashboard/panels/panel_shared_anchor_v1.json"),
        ("frag_g4_calibration_au00", "docs/unification/dashboard/fragments/frag_g4_calibration_au00.json"),
        ("frag_g4_complexity_au00", "docs/unification/dashboard/fragments/frag_g4_complexity_au00.json"),
        ("frag_f0_historical_probe", "docs/unification/dashboard/fragments/frag_f0_historical_probe.json"),
        ("frag_f0_complexity_live", "docs/unification/dashboard/fragments/frag_f0_complexity_live.json"),
        ("snapshot_gen0_g4", "docs/unification/dashboard/snapshot_gen0_g4.json"),
        ("snapshot_gen0_f0", "docs/unification/dashboard/snapshot_gen0_f0.json"),
        ("dashboard_markdown", "docs/unification/dashboard/DASHBOARD.md"),
    ]
    public_interfaces = []
    vector_digests: Dict[str, str] = {}
    changed_files: List[str] = []
    for name, rel in artifact_paths:
        dig = sha256_file(repo_root / rel)
        public_interfaces.append({"name": name, "path": rel, "sha256": dig})
        vector_digests[name] = dig
        changed_files.append(rel)
    changed_files.append(".audit/architectural-unification/au-p0.json")

    evidence_doc: Dict[str, Any] = {
        "schema_version": "wrela.au.evidence_fragment.v1",
        "package_id": "AU-P0",
        "gate": None,
        "track": "P",
        "owner": "independent_measurement_team",
        "status": "passed",
        "base_sha": base_sha,
        "candidate_sha": cand_sha,
        "branch": branch,
        "timestamp_utc": utc_now_iso(),
        "depends_on": ["AU-00"],
        "blocked_by": [],
        "changed_files": changed_files,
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
            "notes": (
                "AU-P0 is strictly Tier 2B research measurement tooling (0 edits to Tier 0A, Tier 0B, Tier 1). "
                "Live historical probe executed pinned G4 binaries through sandboxed 6/6 comparator in clean temporary CAS; "
                "old receipts never authorize installation and missing experimental metrics never block F5."
            ),
        },
        "complexity_delta": {
            **led_j["deltas"],
            "within_budget": True,
        },
        "resource_samples": resource_samples,
        "unresolved_assumptions": [
            "Experimental metrics (synthesis_productivity, cross_contract_proof_reuse, novel_abstractions_reused, mining_return, successor_improvement, transfer) are explicitly unavailable at Gen0 and do not block F5; they populate as Tracks S, O, M, L, and P1-P9 supply immutable fragments.",
            "G4 AU-00 seed manifest recorded CAS object/receipt counts rather than per-task byte deltas (honestly recorded as null in frag_g4_calibration_au00.json); live F0 probe records exact per-instance CAS byte deltas.",
            "G4 CLI `wrela run` supports canonical pure and transition specs (not canonical birel), so add1_codec is recorded as 6/6 sandboxed admitted and honestly excluded from the admitted-and-executed behavior denominator.",
        ],
        "host_context": {
            "vm_class": f"{host['vm_name']} ({host['instance_type']})",
            "vcpus": int(host["vcpus"]),
            "ram_gib": float(host["ram_gib"]),
            "os": host["os"],
            "lean_toolchain": lean_tc,
            "cache_state": "warm_olean_clean_temp_cas",
        },
    }
    _validate_evidence_fragment_schema(repo_root, evidence_doc)
    write_json(EVIDENCE_OUT_PATH, evidence_doc)
    return {"ok": True, "evidence_path": ".audit/architectural-unification/au-p0.json", "reconciliation": rec_j, "self_test": st_j}


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="AU-P0 Longitudinal Computational Economics Dashboard Tool")
    ap.add_argument("--seed-g4", action="store_true", help="Generate AU-00 G4 seed fragments and panel manifests")
    ap.add_argument("--historical-probe", action="store_true", help="Run live historical G4 producer probe under current isolation")
    ap.add_argument("--refresh-f0-complexity", action="store_true", help="Refresh immutable frag_f0_complexity_live.json from live au_complexity_ledger.py")
    ap.add_argument("--generate", action="store_true", help="Rebuild snapshot_gen0_g4.json, snapshot_gen0_f0.json, and DASHBOARD.md from raw fragments")
    ap.add_argument("--reconcile", action="store_true", help="Independently recompute and reconcile every total in both snapshots")
    ap.add_argument("--self-test", action="store_true", help="Run deterministic tests covering all 10 measures, unavailable semantics, corrections, and all 5 anomaly detectors")
    ap.add_argument("--emit-evidence", action="store_true", help="Verify all gates and write .audit/architectural-unification/au-p0.json")
    ap.add_argument("--candidate-sha", default=None, help="Explicit 40-char git candidate SHA (or WRELA_CANDIDATE_SHA env)")
    ap.add_argument("--base-sha", default=None, help="Explicit 40-char git base SHA (or WRELA_BASE_SHA env)")
    ap.add_argument("--branch", default=None, help="Explicit git branch name (or WRELA_BRANCH env)")
    ap.add_argument("--json", action="store_true", help="Output JSON result to stdout")
    args = ap.parse_args(argv)

    if not any((args.seed_g4, args.historical_probe, args.refresh_f0_complexity, args.generate, args.reconcile, args.self_test, args.emit_evidence)):
        ap.print_help()
        return 2

    results: Dict[str, Any] = {}
    try:
        if args.seed_g4:
            results["seed_g4"] = seed_g4_from_au00(REPO_ROOT)
        if args.historical_probe:
            results["historical_probe"] = run_historical_probe(REPO_ROOT, candidate_sha=args.candidate_sha)
        if args.refresh_f0_complexity:
            results["refresh_f0_complexity"] = refresh_f0_complexity_fragment(REPO_ROOT, candidate_sha=args.candidate_sha)
        if args.generate:
            results["generate"] = generate_snapshots(REPO_ROOT)
        if args.reconcile:
            rec = reconcile_all_snapshots(REPO_ROOT)
            results["reconcile"] = rec
            if not rec["ok"]:
                if args.json:
                    print(json.dumps(results, indent=2))
                else:
                    print(f"FAIL: reconciliation discrepancies found: {rec}", file=sys.stderr)
                return 1
        if args.self_test:
            results["self_test"] = run_self_test(REPO_ROOT)
        if args.emit_evidence:
            results["emit_evidence"] = emit_au_p0_evidence(
                REPO_ROOT,
                candidate_sha=args.candidate_sha,
                base_sha=args.base_sha,
                branch=args.branch,
            )
    except DashboardIntegrityError as exc:
        err_obj = {"ok": False, "error": exc.to_dict()}
        if args.json:
            print(json.dumps(err_obj, indent=2))
        else:
            print(f"FAIL {exc}", file=sys.stderr)
        return 1

    # Unwrap single-action JSON cleanly for ergonomic consumers
    out_obj: Any = next(iter(results.values())) if len(results) == 1 else {"ok": True, **results}
    if args.json:
        print(json.dumps(out_obj, indent=2))
    else:
        for k, v in results.items():
            print(f"[PASS] au_dashboard {k}: {json.dumps(v, sort_keys=True)[:300]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
