#!/usr/bin/env python3
"""Repository DAG checker and prerequisite blocker verifier for Architectural Unification.

Parses all work packages (`### AU-...`) and their authoritative `**Depends on:**`
declarations directly from `docs/ARCHITECTURAL_UNIFICATION_PLAN.md` plus package
ownership assignments from `docs/unification/ownership_locks.json`.

Enforces:
  1. Unique package IDs (60 packages in the clean-break AU delivery plan; AU-E4 dropped).
  2. Known parent IDs (`G4` or valid `AU-*` ID).
  3. Strict acyclicity + exact topological level computation (11 levels, Level 4 count = 6).
  4. `AU-00` (`F0`) is the SOLE direct dependent of `G4` and EVERY other package transitively depends on `AU-00` (zero F0 bypass).
  5. Transitive gate ancestry (`F0`..`F5`, `R1`..`R4`, plus `R1 >= F2`, `R2 >= F4`, `R3 >= F2`).
  6. Reachability of every package from `AU-X6` (F5=28), `AU-Y4` (R4=59), or optional `AU-L2`.
  7. Zero research (`O*`, `S*`, `M*`, `L*`, `P*`, `Y*`, `X5`) dependency in transitive closure of `F5` (`AU-X6`).
  8. Zero release (`F0`..`F5`, `R1`..`R4`) dependency on optional `AU-L2`.
  9. Zero prerequisite path (in either direction) between `R1` (`AU-Y1`), `R2` (`AU-Y2`), and `R3` (`AU-X5`).
 10. `R4` (`AU-Y4`) transitively includes `F5` (`AU-X6`) and all of `R1`–`R3` (`AU-Y1`, `AU-Y2`, `AU-X5`).
 11. Every package has an assigned owner in `docs/unification/ownership_locks.json` (and no orphan owner entries).
 12. Explicit prerequisite blocker status reporting (`--check-ready <AU-ID> --completed <...>`).
"""

from __future__ import annotations

import argparse
import collections
import copy
import json
import re
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_PLAN_PATH = REPO_ROOT / "docs" / "ARCHITECTURAL_UNIFICATION_PLAN.md"
DEFAULT_LOCKS_PATH = REPO_ROOT / "docs" / "unification" / "ownership_locks.json"

EXTERNAL_ROOTS = frozenset({"G4"})
OPTIONAL_ENDPOINTS = frozenset({"AU-L2"})

GATES: Dict[str, str] = {
    "F0": "AU-00",
    "F1": "AU-X1",
    "F2": "AU-X2",
    "F3": "AU-X3",
    "F4": "AU-X4",
    "F5": "AU-X6",
    "R1": "AU-Y1",
    "R2": "AU-Y2",
    "R3": "AU-X5",
    "R4": "AU-Y4",
}

FOUNDATION_GATES = ("F0", "F1", "F2", "F3", "F4", "F5")
RESEARCH_GATES = ("R1", "R2", "R3", "R4")
INDEPENDENT_R_GATES = ("R1", "R2", "R3")
RESEARCH_FOUNDATION_PREREQS: Tuple[Tuple[str, str], ...] = (
    ("R1", "F2"),
    ("R2", "F4"),
    ("R3", "F2"),
)
RELEASE_ENDPOINTS = ("AU-X6", "AU-Y4")
DROPPED_PACKAGES = frozenset({"AU-E4"})
EXPECTED_PACKAGE_COUNT = 60
EXPECTED_F5_COUNT = 28
EXPECTED_R4_COUNT = 59
EXPECTED_LEVEL4_COUNT = 6

_HEADING_RE = re.compile(r"^###\s+(AU-[A-Z0-9]+)\s+·\s+(.+?)\s*$")
_DEPENDS_RE = re.compile(r"^\*\*Depends on:\*\*\s*([^.\n]+)\.")


def is_research_package(pkg_id: str) -> bool:
    """Return True if `pkg_id` belongs to a research track (`O*`, `S*`, `M*`, `L*`, `P*`, `Y*`, or `AU-X5`)."""
    if pkg_id == "AU-X5":
        return True
    if not pkg_id.startswith("AU-"):
        return False
    suffix = pkg_id[3:]
    if not suffix:
        return False
    return suffix[0] in ("O", "S", "M", "L", "P", "Y")


def parse_plan_markdown(plan_text: str) -> Tuple[List[Dict[str, Any]], List[str]]:
    """Parse all `### AU-...` headings and their `**Depends on:**` lines from plan markdown."""
    lines = plan_text.splitlines()
    packages: List[Dict[str, Any]] = []
    parse_errors: List[str] = []

    i = 0
    while i < len(lines):
        m = _HEADING_RE.match(lines[i])
        if m:
            pkg_id = m.group(1)
            title = m.group(2).strip()
            line_no = i + 1
            deps: Optional[List[str]] = None
            # Scan forward until next heading or Depends on line (within next 6 lines)
            j = i + 1
            while j < len(lines) and j <= i + 8:
                if lines[j].startswith("### ") or lines[j].startswith("## "):
                    break
                dm = _DEPENDS_RE.match(lines[j].strip())
                if dm:
                    raw_deps = dm.group(1).strip()
                    deps = [tok.strip() for tok in raw_deps.split(",") if tok.strip()]
                    break
                j += 1
            if deps is None:
                parse_errors.append(f"{pkg_id} (line {line_no}): missing '**Depends on:** ...' declaration")
                deps = []
            packages.append(
                {
                    "id": pkg_id,
                    "title": title,
                    "line": line_no,
                    "depends_on": deps,
                }
            )
        i += 1

    return packages, parse_errors


def _find_cycle(graph: Dict[str, List[str]]) -> Optional[List[str]]:
    """Return a concrete cycle path if one exists in `graph` (`node -> parents`)."""
    WHITE, GRAY, BLACK = 0, 1, 2
    color: Dict[str, int] = {n: WHITE for n in graph}
    stack: List[str] = []
    pos_in_stack: Dict[str, int] = {}

    def dfs(u: str) -> Optional[List[str]]:
        color[u] = GRAY
        pos_in_stack[u] = len(stack)
        stack.append(u)
        for v in graph.get(u, []):
            if v not in graph:
                continue
            if color[v] == GRAY:
                return stack[pos_in_stack[v] :] + [v]
            if color[v] == WHITE:
                cyc = dfs(v)
                if cyc is not None:
                    return cyc
        stack.pop()
        del pos_in_stack[u]
        color[u] = BLACK
        return None

    for node in sorted(graph):
        if color[node] == WHITE:
            cyc = dfs(node)
            if cyc is not None:
                return cyc
    return None


def _ancestors(node: str, parents_map: Dict[str, List[str]]) -> Set[str]:
    """Compute transitive ancestors of `node` (excluding `node` itself)."""
    seen: Set[str] = set()
    q = collections.deque(parents_map.get(node, []))
    while q:
        cur = q.popleft()
        if cur in seen:
            continue
        seen.add(cur)
        for p in parents_map.get(cur, []):
            if p not in seen:
                q.append(p)
    return seen


def validate_dag(
    packages: Sequence[Dict[str, Any]],
    package_owners: Optional[Dict[str, Any]] = None,
    *,
    expected_count: Optional[int] = EXPECTED_PACKAGE_COUNT,
    enforce_clean_break_shape: bool = True,
) -> Dict[str, Any]:
    """Validate all structural, gate-isolation, reachability, and ownership invariants."""
    errors: List[Dict[str, Any]] = []

    # 1. Unique IDs
    seen_ids: Dict[str, int] = {}
    parents_map: Dict[str, List[str]] = {}
    titles: Dict[str, str] = {}
    for pkg in packages:
        pid = pkg["id"]
        if pid in seen_ids:
            errors.append(
                {
                    "rule": "unique_id",
                    "package": pid,
                    "message": f"duplicate package ID '{pid}' (first at line {seen_ids[pid]}, again at line {pkg.get('line', '?')})",
                }
            )
        else:
            seen_ids[pid] = int(pkg.get("line", 0))
            parents_map[pid] = list(pkg["depends_on"])
            titles[pid] = str(pkg.get("title", ""))

    if expected_count is not None and len(parents_map) != expected_count:
        errors.append(
            {
                "rule": "expected_package_count",
                "message": f"expected {expected_count} unique AU packages, found {len(parents_map)}",
            }
        )

    all_ids = set(parents_map.keys())

    # 2. Known parents + no self-dependency
    for pid in sorted(parents_map):
        deps = parents_map[pid]
        if not deps:
            errors.append(
                {
                    "rule": "missing_parent",
                    "package": pid,
                    "message": f"package '{pid}' has no parents (must depend on 'G4' or AU-* packages)",
                }
            )
        for dep in deps:
            if dep == pid:
                errors.append(
                    {
                        "rule": "cycle",
                        "package": pid,
                        "message": f"self-dependency cycle on '{pid}'",
                    }
                )
            elif dep not in all_ids and dep not in EXTERNAL_ROOTS:
                errors.append(
                    {
                        "rule": "unknown_parent",
                        "package": pid,
                        "parent": dep,
                        "message": f"package '{pid}' depends on unknown parent '{dep}'",
                    }
                )

    # 3. Acyclicity
    cycle = _find_cycle(parents_map)
    if cycle is not None:
        errors.append(
            {
                "rule": "cycle",
                "cycle": cycle,
                "message": f"dependency cycle detected: {' -> '.join(cycle)}",
            }
        )

    # 4. Topological levels (only when acyclic)
    levels: Dict[str, int] = {}
    level_buckets: Dict[int, List[str]] = {}
    if cycle is None:
        # Memoized longest-path depth from external roots (G4 = level 0, AU-00 = level 1, ...)
        def compute_level(u: str) -> int:
            if u in levels:
                return levels[u]
            valid_deps = [d for d in parents_map.get(u, []) if d in all_ids or d in EXTERNAL_ROOTS]
            if not valid_deps:
                levels[u] = 1
                return 1
            lvl = 1 + max(0 if d in EXTERNAL_ROOTS else compute_level(d) for d in valid_deps)
            levels[u] = lvl
            return lvl

        for pid in sorted(all_ids):
            lvl = compute_level(pid)
            level_buckets.setdefault(lvl, []).append(pid)

    # 5. Transitive gate ancestry
    gate_ancestry: Dict[str, List[str]] = {}
    gate_closures: Dict[str, Set[str]] = {}
    if cycle is None:
        for gate_name, gate_pkg in GATES.items():
            if gate_pkg not in all_ids:
                errors.append(
                    {
                        "rule": "missing_gate_package",
                        "gate": gate_name,
                        "package": gate_pkg,
                        "message": f"gate {gate_name} package '{gate_pkg}' not found in DAG",
                    }
                )
                continue
            anc = _ancestors(gate_pkg, parents_map)
            closure = (anc & all_ids) | {gate_pkg}
            gate_closures[gate_name] = closure
            gate_ancestry[gate_name] = sorted(closure)

        # 4b. F0 sole root / zero F0 bypass invariant:
        #     AU-00 must be the SOLE direct dependent of G4, and EVERY other package must transitively depend on AU-00.
        if "AU-00" not in all_ids:
            errors.append(
                {
                    "rule": "missing_gate_package",
                    "gate": "F0",
                    "package": "AU-00",
                    "message": "gate F0 package 'AU-00' not found in DAG",
                }
            )
        else:
            if parents_map.get("AU-00") != ["G4"]:
                errors.append(
                    {
                        "rule": "f0_root_declaration",
                        "package": "AU-00",
                        "depends_on": parents_map.get("AU-00"),
                        "message": f"AU-00 (F0) must depend strictly on ['G4'], got {parents_map.get('AU-00')}",
                    }
                )
            for pid in sorted(all_ids):
                if pid == "AU-00":
                    continue
                if any(d in EXTERNAL_ROOTS for d in parents_map.get(pid, [])):
                    errors.append(
                        {
                            "rule": "f0_bypass_direct_g4",
                            "package": pid,
                            "depends_on": parents_map.get(pid, []),
                            "message": f"F0 bypass: package '{pid}' directly depends on external root G4 (only AU-00 may depend directly on G4)",
                        }
                    )
                if "AU-00" not in _ancestors(pid, parents_map):
                    errors.append(
                        {
                            "rule": "f0_bypass_missing_ancestor",
                            "package": pid,
                            "message": f"F0 bypass: package '{pid}' does not transitively depend on AU-00 (F0)",
                        }
                    )

        # Gate progression: F0 < F1 < F2 < F3 < F4 < F5
        for prev_g, next_g in zip(FOUNDATION_GATES, FOUNDATION_GATES[1:]):
            prev_pkg = GATES[prev_g]
            if next_g in gate_closures and prev_pkg not in gate_closures[next_g]:
                errors.append(
                    {
                        "rule": "foundation_gate_chain",
                        "gate": next_g,
                        "missing_ancestor_gate": prev_g,
                        "message": f"gate {next_g} ({GATES[next_g]}) must transitively include {prev_g} ({prev_pkg})",
                    }
                )

        # Research-to-foundation gate ancestry: R1 >= F2, R2 >= F4, R3 >= F2
        for res_g, fnd_g in RESEARCH_FOUNDATION_PREREQS:
            fnd_pkg = GATES[fnd_g]
            if res_g in gate_closures and fnd_pkg not in gate_closures[res_g]:
                errors.append(
                    {
                        "rule": "research_foundation_gate_ancestry",
                        "research_gate": res_g,
                        "research_package": GATES[res_g],
                        "required_foundation_gate": fnd_g,
                        "required_foundation_package": fnd_pkg,
                        "message": f"gate {res_g} ({GATES[res_g]}) must transitively depend on {fnd_g} ({fnd_pkg})",
                    }
                )

        # Clean-break 60-package plan invariants (AU-E4 dropped; F5=28, R4=59, L4=6)
        present_dropped = sorted(DROPPED_PACKAGES & all_ids)
        if present_dropped:
            errors.append(
                {
                    "rule": "dropped_package_present",
                    "packages": present_dropped,
                    "message": f"dropped clean-break packages unexpectedly present in DAG: {present_dropped}",
                }
            )
        if enforce_clean_break_shape:
            f5_cnt = len(gate_closures.get("F5", set()))
            if f5_cnt != EXPECTED_F5_COUNT:
                errors.append(
                    {
                        "rule": "expected_f5_count",
                        "expected": EXPECTED_F5_COUNT,
                        "actual": f5_cnt,
                        "message": f"expected F5 closure size {EXPECTED_F5_COUNT}, found {f5_cnt}",
                    }
                )
            r4_cnt = len(gate_closures.get("R4", set()))
            if r4_cnt != EXPECTED_R4_COUNT:
                errors.append(
                    {
                        "rule": "expected_r4_count",
                        "expected": EXPECTED_R4_COUNT,
                        "actual": r4_cnt,
                        "message": f"expected R4 closure size {EXPECTED_R4_COUNT}, found {r4_cnt}",
                    }
                )
            opt_eps = sorted(OPTIONAL_ENDPOINTS & all_ids)
            if opt_eps != ["AU-L2"]:
                errors.append(
                    {
                        "rule": "expected_optional_endpoints",
                        "expected": ["AU-L2"],
                        "actual": opt_eps,
                        "message": f"expected optional endpoints ['AU-L2'], found {opt_eps}",
                    }
                )
            lvl4_cnt = len(level_buckets.get(4, []))
            if lvl4_cnt != EXPECTED_LEVEL4_COUNT:
                errors.append(
                    {
                        "rule": "expected_level4_count",
                        "expected": EXPECTED_LEVEL4_COUNT,
                        "actual": lvl4_cnt,
                        "level4_packages": level_buckets.get(4, []),
                        "message": f"expected Level 4 count {EXPECTED_LEVEL4_COUNT}, found {lvl4_cnt} ({level_buckets.get(4, [])})",
                    }
                )

        # 6. Reachability of every package from AU-X6, AU-Y4, or optional AU-L2
        reachable: Set[str] = set()
        for root_ep in ("AU-X6", "AU-Y4", "AU-L2"):
            if root_ep in all_ids:
                reachable.add(root_ep)
                reachable |= _ancestors(root_ep, parents_map) & all_ids
        orphans = sorted(all_ids - reachable)
        if orphans:
            errors.append(
                {
                    "rule": "orphan_unreachable",
                    "orphans": orphans,
                    "message": f"packages unreachable from AU-X6, AU-Y4, or optional AU-L2: {orphans}",
                }
            )

        # 7. Zero research dependency in transitive closure of F5 (AU-X6)
        if "F5" in gate_closures:
            illegal_research = sorted(p for p in gate_closures["F5"] if is_research_package(p))
            if illegal_research:
                errors.append(
                    {
                        "rule": "f5_zero_research_dependency",
                        "illegal_packages": illegal_research,
                        "message": f"F5 (AU-X6) illegally depends on research packages: {illegal_research}",
                    }
                )

        # 8. Zero release (F0..F5, R1..R4) dependency on optional AU-L2
        for gate_name in (*FOUNDATION_GATES, *RESEARCH_GATES):
            if gate_name in gate_closures and "AU-L2" in gate_closures[gate_name]:
                errors.append(
                    {
                        "rule": "release_zero_l2_dependency",
                        "gate": gate_name,
                        "package": GATES[gate_name],
                        "message": f"release gate {gate_name} ({GATES[gate_name]}) illegally depends on optional AU-L2",
                    }
                )

        # 9. Zero prerequisite path between R1 (AU-Y1), R2 (AU-Y2), and R3 (AU-X5)
        for i, g_a in enumerate(INDEPENDENT_R_GATES):
            for g_b in INDEPENDENT_R_GATES[i + 1 :]:
                pkg_a, pkg_b = GATES[g_a], GATES[g_b]
                if g_a in gate_closures and pkg_b in gate_closures[g_a]:
                    errors.append(
                        {
                            "rule": "independent_r_gates",
                            "from_gate": g_a,
                            "to_gate": g_b,
                            "message": f"illegal prerequisite path: {g_a} ({pkg_a}) depends on {g_b} ({pkg_b})",
                        }
                    )
                if g_b in gate_closures and pkg_a in gate_closures[g_b]:
                    errors.append(
                        {
                            "rule": "independent_r_gates",
                            "from_gate": g_b,
                            "to_gate": g_a,
                            "message": f"illegal prerequisite path: {g_b} ({pkg_b}) depends on {g_a} ({pkg_a})",
                        }
                    )

        # 10. R4 (AU-Y4) transitively includes F5 (AU-X6) and all of R1..R3
        if "R4" in gate_closures:
            r4_closure = gate_closures["R4"]
            for req_gate in ("F5", "R1", "R2", "R3"):
                req_pkg = GATES[req_gate]
                if req_pkg not in r4_closure:
                    errors.append(
                        {
                            "rule": "r4_required_ancestors",
                            "missing_gate": req_gate,
                            "missing_package": req_pkg,
                            "message": f"R4 (AU-Y4) must transitively include {req_gate} ({req_pkg})",
                        }
                    )

    # 11. Ownership coverage check
    if package_owners is not None:
        owner_ids = set(package_owners.keys())
        missing_owners = sorted(all_ids - owner_ids)
        for pid in missing_owners:
            errors.append(
                {
                    "rule": "missing_owner",
                    "package": pid,
                    "message": f"package '{pid}' has no assigned owner in ownership_locks.json",
                }
            )
        extra_owners = sorted(owner_ids - all_ids)
        for pid in extra_owners:
            errors.append(
                {
                    "rule": "unknown_owner_entry",
                    "package": pid,
                    "message": f"ownership_locks.json lists unknown package '{pid}' not present in plan",
                }
            )
        for pid in sorted(all_ids & owner_ids):
            entry = package_owners[pid]
            if not isinstance(entry, dict) or not str(entry.get("owner", "")).strip():
                errors.append(
                    {
                        "rule": "missing_owner",
                        "package": pid,
                        "message": f"package '{pid}' has an empty owner field in ownership_locks.json",
                    }
                )

    return {
        "ok": len(errors) == 0,
        "package_count": len(parents_map),
        "max_topological_level": max(level_buckets.keys()) if level_buckets else 0,
        "levels": {str(k): level_buckets[k] for k in sorted(level_buckets)},
        "level_counts": {str(k): len(level_buckets[k]) for k in sorted(level_buckets)},
        "gate_counts": {g: len(gate_ancestry[g]) for g in gate_ancestry},
        "gate_ancestry": gate_ancestry,
        "f5_package_count": len(gate_closures.get("F5", set())),
        "r4_package_count": len(gate_closures.get("R4", set())),
        "optional_endpoints": sorted(OPTIONAL_ENDPOINTS & all_ids),
        "errors": errors,
    }


def check_package_ready(
    packages: Sequence[Dict[str, Any]],
    target_pkg: str,
    completed: Set[str],
    *,
    include_g4: bool = True,
) -> Dict[str, Any]:
    """Check whether `target_pkg` is READY or BLOCKED given `completed` package IDs."""
    parents_map = {p["id"]: list(p["depends_on"]) for p in packages}
    if target_pkg not in parents_map:
        return {
            "package": target_pkg,
            "status": "UNKNOWN_PACKAGE",
            "ready": False,
            "missing_direct_parents": [],
            "missing_transitive_ancestors": [],
            "error": f"package '{target_pkg}' not found in DAG",
        }
    eff_completed = set(completed)
    if include_g4:
        eff_completed |= EXTERNAL_ROOTS

    direct_parents = parents_map[target_pkg]
    missing_direct = sorted(p for p in direct_parents if p not in eff_completed)
    all_anc = _ancestors(target_pkg, parents_map)
    missing_transitive = sorted(p for p in all_anc if p not in eff_completed)

    ready = len(missing_direct) == 0 and len(missing_transitive) == 0
    return {
        "package": target_pkg,
        "status": "READY" if ready else "BLOCKED",
        "ready": ready,
        "direct_parents": direct_parents,
        "missing_direct_parents": missing_direct,
        "missing_transitive_ancestors": missing_transitive,
    }


def run_self_test(plan_path: Path, locks_path: Path) -> Dict[str, Any]:
    """Exercise every mandatory failure mode against isolated in-memory DAG mutations."""
    plan_text = plan_path.read_text(encoding="utf-8")
    base_pkgs, parse_errors = parse_plan_markdown(plan_text)
    if parse_errors:
        raise RuntimeError(f"base plan parse failed: {parse_errors}")
    locks_data = json.loads(locks_path.read_text(encoding="utf-8"))
    base_owners = locks_data["package_owners"]

    base_res = validate_dag(base_pkgs, base_owners)
    if not base_res["ok"]:
        raise RuntimeError(f"base DAG failed before self-test: {base_res['errors']}")

    cases: List[Dict[str, Any]] = []

    def expect_failure(
        name: str,
        expected_rule: str,
        pkgs: List[Dict[str, Any]],
        owners: Dict[str, Any],
        *,
        exp_cnt: Optional[int] = EXPECTED_PACKAGE_COUNT,
        strict_shape: bool = False,
    ) -> None:
        res = validate_dag(pkgs, owners, expected_count=exp_cnt, enforce_clean_break_shape=strict_shape)
        rules = [e["rule"] for e in res["errors"]]
        passed = (not res["ok"]) and (expected_rule in rules)
        cases.append(
            {
                "case": name,
                "expected_rule": expected_rule,
                "observed_rules": rules,
                "passed": passed,
            }
        )
        if not passed:
            raise AssertionError(f"self-test '{name}' failed: expected rule '{expected_rule}', got {res['errors']}")

    # 1. Missing owner
    owners_missing = copy.deepcopy(base_owners)
    del owners_missing["AU-R1"]
    expect_failure("missing_owner", "missing_owner", copy.deepcopy(base_pkgs), owners_missing)

    # 2. Duplicate ID
    pkgs_dup = copy.deepcopy(base_pkgs)
    pkgs_dup.append({"id": "AU-R1", "title": "dup", "line": 9999, "depends_on": ["AU-00"]})
    expect_failure("duplicate_id", "unique_id", pkgs_dup, base_owners, exp_cnt=None)

    # 3. Unknown parent
    pkgs_unk = copy.deepcopy(base_pkgs)
    for p in pkgs_unk:
        if p["id"] == "AU-R1":
            p["depends_on"].append("AU-Z99")
    expect_failure("unknown_parent", "unknown_parent", pkgs_unk, base_owners)

    # 4. Cycle (AU-R1 -> AU-R2 -> AU-R1)
    pkgs_cyc = copy.deepcopy(base_pkgs)
    for p in pkgs_cyc:
        if p["id"] == "AU-R1":
            p["depends_on"].append("AU-R2")
    expect_failure("cycle_r1_r2", "cycle", pkgs_cyc, base_owners)

    # 5. Orphan / unreachable package
    pkgs_orph = copy.deepcopy(base_pkgs)
    pkgs_orph.append({"id": "AU-ORPH1", "title": "orphan", "line": 9998, "depends_on": ["AU-00"]})
    owners_orph = copy.deepcopy(base_owners)
    owners_orph["AU-ORPH1"] = {"track": "R", "owner": "orphan_owner"}
    expect_failure("orphan_unreachable", "orphan_unreachable", pkgs_orph, owners_orph, exp_cnt=EXPECTED_PACKAGE_COUNT + 1)

    # 6. F0 bypass: direct G4 edge and missing AU-00 ancestor
    pkgs_f0_direct = copy.deepcopy(base_pkgs)
    for p in pkgs_f0_direct:
        if p["id"] == "AU-P0":
            p["depends_on"] = ["G4", "AU-00"]
    expect_failure("f0_bypass_direct_g4", "f0_bypass_direct_g4", pkgs_f0_direct, base_owners)

    pkgs_f0_missing = copy.deepcopy(base_pkgs)
    for p in pkgs_f0_missing:
        if p["id"] == "AU-P0":
            p["depends_on"] = ["G4"]
    expect_failure("f0_bypass_missing_ancestor", "f0_bypass_missing_ancestor", pkgs_f0_missing, base_owners)

    # 7. Research-to-foundation gate ancestry: R1 >= F2, R2 >= F4, R3 >= F2
    pkgs_r1_no_f2 = copy.deepcopy(base_pkgs)
    for p in pkgs_r1_no_f2:
        if p["id"] == "AU-S3":
            p["depends_on"] = [d for d in p["depends_on"] if d != "AU-X2"]
    expect_failure("r1_missing_f2_ancestry", "research_foundation_gate_ancestry", pkgs_r1_no_f2, base_owners)

    pkgs_r2_no_f4 = copy.deepcopy(base_pkgs)
    for p in pkgs_r2_no_f4:
        if p["id"] == "AU-M6":
            p["depends_on"] = [d for d in p["depends_on"] if d != "AU-X4"]
    expect_failure("r2_missing_f4_ancestry", "research_foundation_gate_ancestry", pkgs_r2_no_f4, base_owners)

    pkgs_r3_no_f2 = copy.deepcopy(base_pkgs)
    for p in pkgs_r3_no_f2:
        if p["id"] == "AU-L5":
            p["depends_on"] = [d for d in p["depends_on"] if d != "AU-X2"]
    expect_failure("r3_missing_f2_ancestry", "research_foundation_gate_ancestry", pkgs_r3_no_f2, base_owners)

    # 8. Illegal edge: research -> F5 (AU-X6 depends on AU-P1)
    pkgs_res_f5 = copy.deepcopy(base_pkgs)
    for p in pkgs_res_f5:
        if p["id"] == "AU-X6":
            p["depends_on"].append("AU-P1")
    expect_failure("illegal_edge_research_to_f5", "f5_zero_research_dependency", pkgs_res_f5, base_owners)

    # 9. Illegal edge: optional AU-L2 -> release (AU-Y4 and AU-X6 depend on AU-L2)
    pkgs_l2_rel = copy.deepcopy(base_pkgs)
    for p in pkgs_l2_rel:
        if p["id"] == "AU-Y4":
            p["depends_on"].append("AU-L2")
    expect_failure("illegal_edge_l2_to_r4", "release_zero_l2_dependency", pkgs_l2_rel, base_owners)

    pkgs_l2_f5 = copy.deepcopy(base_pkgs)
    for p in pkgs_l2_f5:
        if p["id"] == "AU-X6":
            p["depends_on"].append("AU-L2")
    expect_failure("illegal_edge_l2_to_f5", "release_zero_l2_dependency", pkgs_l2_f5, base_owners)

    # 10. Illegal edges between independent R1, R2, R3
    pkgs_r1_r2 = copy.deepcopy(base_pkgs)
    for p in pkgs_r1_r2:
        if p["id"] == "AU-Y2":
            p["depends_on"].append("AU-Y1")
    expect_failure("illegal_edge_r1_to_r2", "independent_r_gates", pkgs_r1_r2, base_owners)

    pkgs_r2_r3 = copy.deepcopy(base_pkgs)
    for p in pkgs_r2_r3:
        if p["id"] == "AU-X5":
            p["depends_on"].append("AU-Y2")
    expect_failure("illegal_edge_r2_to_r3", "independent_r_gates", pkgs_r2_r3, base_owners)

    pkgs_r1_r3 = copy.deepcopy(base_pkgs)
    for p in pkgs_r1_r3:
        if p["id"] == "AU-X5":
            p["depends_on"].append("AU-Y1")
    expect_failure("illegal_edge_r1_to_r3", "independent_r_gates", pkgs_r1_r3, base_owners)

    # 11. R4 missing F5, R1, R2, or R3
    for label, drop_id in (
        ("r4_missing_f5", "AU-X6"),
        ("r4_missing_r1", "AU-Y1"),
        ("r4_missing_r2", "AU-Y2"),
        ("r4_missing_r3", "AU-X5"),
    ):
        pkgs_drop = copy.deepcopy(base_pkgs)
        for p in pkgs_drop:
            if p["id"] == "AU-Y4":
                p["depends_on"] = [d for d in p["depends_on"] if d != drop_id]
        expect_failure(label, "r4_required_ancestors", pkgs_drop, base_owners)

    # 12. Unavailable prerequisite explicitly recorded as BLOCKED (and READY when satisfied)
    blocked = check_package_ready(base_pkgs, "AU-X1", {"AU-00", "AU-R1", "AU-T1"})
    if blocked["status"] != "BLOCKED" or "AU-R4" not in blocked["missing_direct_parents"] or "AU-T2" not in blocked["missing_direct_parents"]:
        raise AssertionError(f"blocked status check failed: {blocked}")
    cases.append(
        {
            "case": "unavailable_prerequisite_blocked",
            "expected_rule": "BLOCKED",
            "observed_status": blocked["status"],
            "missing_direct_parents": blocked["missing_direct_parents"],
            "passed": True,
        }
    )

    ready = check_package_ready(base_pkgs, "AU-R1", {"AU-00"})
    if ready["status"] != "READY" or not ready["ready"]:
        raise AssertionError(f"ready status check failed: {ready}")
    cases.append(
        {
            "case": "available_prerequisite_ready",
            "expected_rule": "READY",
            "observed_status": ready["status"],
            "passed": True,
        }
    )

    return {
        "ok": True,
        "self_test_passed": len(cases),
        "cases": cases,
    }


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description="Repository DAG checker and prerequisite blocker verifier for Architectural Unification."
    )
    p.add_argument("--plan", type=Path, default=DEFAULT_PLAN_PATH, help="Path to ARCHITECTURAL_UNIFICATION_PLAN.md")
    p.add_argument("--locks", type=Path, default=DEFAULT_LOCKS_PATH, help="Path to docs/unification/ownership_locks.json")
    p.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output")
    p.add_argument("--self-test", action="store_true", help="Run full negative-case self-test suite")
    p.add_argument("--check-ready", metavar="AU-ID", help="Check whether package AU-ID is READY or BLOCKED")
    p.add_argument(
        "--completed",
        action="append",
        default=[],
        help="Comma-separated or repeated completed package IDs (used with --check-ready)",
    )
    p.add_argument(
        "--without-g4",
        action="store_true",
        help="Treat external root G4 as not yet completed (used with --check-ready)",
    )
    return p


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = build_parser().parse_args(argv)

    if args.self_test:
        res = run_self_test(args.plan, args.locks)
        if args.as_json:
            print(json.dumps(res, indent=2))
        else:
            print(f"au_dag_check --self-test: PASS ({res['self_test_passed']} cases)")
            for c in res["cases"]:
                print(f"  OK  {c['case']} -> {c['expected_rule']}")
        return 0

    plan_text = args.plan.read_text(encoding="utf-8")
    packages, parse_errors = parse_plan_markdown(plan_text)
    if parse_errors:
        payload = {"ok": False, "parse_errors": parse_errors}
        print(json.dumps(payload, indent=2) if args.as_json else f"PARSE ERROR: {parse_errors}", file=sys.stderr)
        return 1

    if args.check_ready:
        completed: Set[str] = set()
        for item in args.completed:
            for tok in item.split(","):
                t = tok.strip()
                if t:
                    completed.add(t)
        res = check_package_ready(packages, args.check_ready, completed, include_g4=not args.without_g4)
        if args.as_json:
            print(json.dumps(res, indent=2))
        else:
            print(f"{res['package']}: {res['status']}")
            if not res["ready"]:
                print(f"  missing_direct_parents: {res['missing_direct_parents']}")
                print(f"  missing_transitive_ancestors: {res['missing_transitive_ancestors']}")
        return 0 if res["ready"] else 2

    locks_data = json.loads(args.locks.read_text(encoding="utf-8"))
    report = validate_dag(packages, locks_data.get("package_owners", {}))
    if args.as_json:
        print(json.dumps(report, indent=2))
    else:
        status = "PASS" if report["ok"] else "FAIL"
        print(
            f"au_dag_check: {status} | packages={report['package_count']} "
            f"levels={report['max_topological_level']} F5={report['f5_package_count']} "
            f"R4={report['r4_package_count']} optional={report['optional_endpoints']}"
        )
        for lvl, ids in report["levels"].items():
            print(f"  L{int(lvl):2d} ({len(ids):2d}): {' '.join(ids)}")
        for err in report["errors"]:
            print(f"  FAIL [{err['rule']}]: {err['message']}", file=sys.stderr)
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
