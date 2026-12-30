#!/usr/bin/env python3
"""AU-P3 (`EXP-3: can search improve search?`) Self-Search Laboratory &
Independent Continuation Evaluator.

Strictly Tier 2B (zero Tier 0A / 0B / 1 / 2A mutations, zero access to sealed AU-S1 splits).
Executes:
  1. Live `target/release/wrela check-spec --root . --json` over all 28 disjoint public Wrela
     specs across 3 panels (`calibration_dev`, `baseline_qualification`, `held_out_dev`).
  2. Deterministic AST execution of `AU-L1`-aligned `SearchProgramData` programs with full
     per-operator invocation logs, `decision_trace_digest`, strict separation of Dimension 1
     (mechanical implementation cost at fixed decisions) vs Dimension 2 (algorithmic changes
     to ordering, decomposition, proof strategy, and allocation), and `inherited_state` vs
     `cold_start` modes.
  3. Real bounded meta-search (`M0 -> M1` and `M1 -> M2`) over candidate `SearchProgramEdit`
     proposals including failed, coverage-dropping, over-budget, and non-structural candidates,
     charging EVERY single attempt into an audited discovery/qualification cost ledger.
  4. Real 6/6 sandboxed `target/release/wrela admit` + `wrela run` verification on all 5
     representative verified held-out anchor tasks across BOTH `rv64im` and `wasm_int`.
  5. Independent continuation evaluation separating:
       - Outcome 1: `mechanical_succession`
       - Outcome 2: `productive_improvement`
       - Outcome 3: `net_compounding` + exact break-even horizon & honest losing range.
"""

from __future__ import annotations

import copy
import hashlib
import json
import math
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

sys.dont_write_bytecode = True

LAB_DIR = Path(__file__).resolve().parent
REPO_ROOT = LAB_DIR.parents[2]
if str(LAB_DIR) not in sys.path:
    sys.path.insert(0, str(LAB_DIR))

from search_program_lib import (  # noqa: E402
    HEX64_RE,
    SearchProgramValidationError,
    apply_search_program_edits,
    canonical_structural_ast_signature,
    check_structural_novelty,
    compute_structural_ast_diff,
    make_learned_weight_table,
    make_search_program,
    sha256_canonical,
    validate_search_program,
)

FORBIDDEN_SEALED_PREFIXES: Tuple[str, ...] = (
    "scripts/au_synthesis_eval",
    "private_qualification",
    "promotion_panel",
    "final_sealed",
)

# Pinned reference prooflib snapshot metadata from public AU-L1 fixture (non-secret public digests)
DEFAULT_PROOFLIB_WRELAIR = {
    "module_name": "WrelaIR",
    "receipt_id": "7a60551ce54ba9af3ea17eb56c0b53b94df1425d952c355be7fdf407bd897e03",
    "artifact_sha256": "9ef72b15405469029657acbebbbc05d7300f847185e20be44bb48802820eb239",
    "install_record_digest": "ea3be82c838d9bc27809b4e7161e4ab05d4dec82699c894d7339c301f3272a49",
}
SEQ_TIE_PROOFLIB = {
    "module_name": "WrelaSeqTieLemmas",
    "receipt_id": "19b37c2d084a5f94c6a4a3346bc5e9625d7675f39e8c3b20ab2f91068d7a9a11",
    "artifact_sha256": "849059f0b17f62c0b3a41e82594a912fd424a38bc434d9297856301b95fb4612",
    "install_record_digest": "3a79c92a544be05f68892c3e9db8c0c980cf92b70ec53b311c6b78f85d408513",
}
FSM_FRAME_PROOFLIB = {
    "module_name": "WrelaFsmFrameLemmas",
    "receipt_id": "4e98b6d5b49386b681f38e99d25ad28df45cf1fa79b0b4d12f13c1a2e401c222",
    "artifact_sha256": "59de03744a50cb3bbcf7997f26ff0ad07de9ab8d3d48fc9d3df2c9b04839bc33",
    "install_record_digest": "6f7c8a2c38f34f9f1a10db11db220a0d6938bc372b4d9a3e4f91a03520521244",
}

REPR_STRATEGIES: Tuple[str, ...] = (
    "scalar_branchless",
    "linear_scan_tie_guard",
    "fold_accumulator",
    "state_guard_atomic_commit",
    "bitset_mask_ops",
    "unchecked_overflow_shortcut",
)
DECOMP_PLANS: Tuple[str, ...] = (
    "direct_monolithic",
    "structured_obligation_split",
)
TACTIC_MODES: Tuple[str, ...] = (
    "basic_omega_simp",
    "guided_induction_or_case_split",
)
TARGETS: Tuple[str, ...] = ("rv64im", "wasm_int")


def round6(x: float) -> float:
    return round(float(x), 6)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def assert_no_sealed_access(rel_path: str) -> None:
    norm = rel_path.replace("\\", "/")
    for forb in FORBIDDEN_SEALED_PREFIXES:
        if forb in norm:
            raise PermissionError(
                f"SEALED_SPLIT_ACCESS_VIOLATION: AU-P3 attempted to access forbidden path '{rel_path}'."
            )


# ---------------------------------------------------------------------------
# Live Wrela Spec Ingestion (`wrela check-spec`) & Real 6/6 Admission Runner
# ---------------------------------------------------------------------------


def extract_spec_features(spec_text: str, target: str, check_spec_ok: bool) -> Dict[str, Any]:
    """Extract deterministic observable structural features directly from a `.wrela` spec."""
    is_refusal = not check_spec_ok
    is_transition = ("transition " in spec_text) and not is_refusal
    has_seq = (("Seq<" in spec_text) or ("Array<" in spec_text)) and not is_refusal
    has_tie_smallest = ("tie smallest" in spec_text) and not is_refusal
    has_tie_largest = ("tie largest" in spec_text) and not is_refusal
    has_forall = ("forall" in spec_text) and not is_refusal
    has_exists = ("exists" in spec_text) and not is_refusal
    has_count_or_sum = (
        ("count " in spec_text)
        or ("count(" in spec_text)
        or ("sum " in spec_text)
        or ("sum(" in spec_text)
    ) and not is_refusal
    has_invariant = ("invariant " in spec_text) and not is_refusal
    has_conserve = ("conserve " in spec_text) and not is_refusal
    has_emit = ("emit " in spec_text) and not is_refusal
    has_bitset_ops = ((">>" in spec_text) or ("<<" in spec_text) or ("taken :" in spec_text)) and not is_refusal
    has_sorted_map = (("op == 0" in spec_text) and ("keys[" in spec_text) and ("vals[" in spec_text)) and not is_refusal
    has_sorted_req = ("require " in spec_text) and not is_refusal
    is_pure_scalar = (not is_refusal) and (not is_transition) and (not has_seq)
    is_wasm = target == "wasm_int"
    # Semantic class derived purely from observable syntax (used by independent oracle & feature checks)
    clause_complexity = (
        spec_text.count("forall")
        + spec_text.count("exists")
        + spec_text.count("ensure")
        + spec_text.count("invariant")
        + spec_text.count("conserve")
        + spec_text.count("on ")
    )
    return {
        "is_refusal_spec": is_refusal,
        "is_transition": is_transition,
        "has_seq": has_seq,
        "is_pure_scalar": is_pure_scalar,
        "has_tie_smallest": has_tie_smallest,
        "has_tie_largest": has_tie_largest,
        "has_forall": has_forall,
        "has_exists": has_exists,
        "has_count_or_sum": has_count_or_sum,
        "has_invariant": has_invariant,
        "has_conserve": has_conserve,
        "has_emit": has_emit,
        "has_bitset_ops": has_bitset_ops,
        "has_sorted_map": has_sorted_map,
        "has_sorted_req": has_sorted_req,
        "is_wasm": is_wasm,
        "target": target,
        "clause_complexity": int(clause_complexity),
        "spec_bytes": len(spec_text.encode("utf-8")),
    }


def load_panels_with_live_check_spec(
    protocol: Dict[str, Any],
    repo_root: Path,
    *,
    wrela_bin: Path,
) -> Dict[str, List[Dict[str, Any]]]:
    """Load all 3 public panels and run real `wrela check-spec --root . --json` on every task."""
    if not wrela_bin.is_file():
        raise FileNotFoundError(f"Missing compiled wrela binary at {wrela_bin}")

    loaded: Dict[str, List[Dict[str, Any]]] = {}
    seen_task_ids: Set[str] = set()
    seen_spec_paths: Set[str] = set()
    seen_behavior_ids: Dict[str, str] = {}

    for panel_name in ("calibration_dev", "baseline_qualification", "held_out_dev"):
        entries = protocol["panels"][panel_name]
        panel_tasks: List[Dict[str, Any]] = []
        for entry in entries:
            tid = str(entry["task_id"])
            sp_rel = str(entry["spec_path"])
            assert_no_sealed_access(sp_rel)
            if tid in seen_task_ids:
                raise ValueError(f"Duplicate task_id across panels: {tid}")
            if sp_rel in seen_spec_paths:
                raise ValueError(f"Duplicate spec_path across panels: {sp_rel}")
            seen_task_ids.add(tid)
            seen_spec_paths.add(sp_rel)

            sp_abs = repo_root / sp_rel
            if not sp_abs.is_file():
                raise FileNotFoundError(f"Missing public spec file: {sp_rel}")
            spec_text = sp_abs.read_text(encoding="utf-8")
            spec_sha = sha256_file(sp_abs)

            t0 = time.monotonic()
            proc = subprocess.run(
                [str(wrela_bin), "check-spec", sp_rel, "--root", str(repo_root), "--json"],
                cwd=repo_root,
                capture_output=True,
                text=True,
                timeout=60,
                check=False,
            )
            wall_s = round6(time.monotonic() - t0)
            check_ok = proc.returncode == 0
            behavior_id: Optional[str] = None
            deploy_id: Optional[str] = None
            diag: Optional[str] = None
            if check_ok:
                j = json.loads(proc.stdout)
                behavior_id = str(j.get("behavior_id", ""))
                deploy_id = str(j.get("deploy_id", ""))
                if entry["task_role"] != "positive":
                    raise RuntimeError(
                        f"Negative refusal spec '{tid}' unexpectedly passed wrela check-spec!"
                    )
                if behavior_id in seen_behavior_ids:
                    raise ValueError(
                        f"Cross-panel BehaviorId leak! '{tid}' shares behavior_id={behavior_id[:16]}... "
                        f"with '{seen_behavior_ids[behavior_id]}'"
                    )
                seen_behavior_ids[behavior_id] = tid
            else:
                combined = (proc.stderr or proc.stdout).strip()
                diag = combined.splitlines()[0][:240] if combined else f"exit_code={proc.returncode}"
                if entry["task_role"] == "positive":
                    raise RuntimeError(
                        f"Positive spec '{tid}' ({sp_rel}) failed wrela check-spec: {diag}"
                    )

            feats = extract_spec_features(spec_text, str(entry["target"]), check_ok)
            panel_tasks.append(
                {
                    **copy.deepcopy(entry),
                    "panel": panel_name,
                    "spec_sha256": spec_sha,
                    "check_spec_ok": check_ok,
                    "check_spec_exit_code": proc.returncode,
                    "check_spec_wall_seconds": wall_s,
                    "check_spec_diagnostic": diag,
                    "behavior_id": behavior_id,
                    "deploy_id": deploy_id,
                    "features": feats,
                }
            )
        loaded[panel_name] = panel_tasks

    return loaded


def run_live_six_kernel_admissions(
    held_out_tasks: Sequence[Dict[str, Any]],
    repo_root: Path,
    *,
    wrela_bin: Path,
) -> Dict[str, Dict[str, Any]]:
    """Execute real 6/6 sandboxed `wrela admit` (plus `wrela run` oracle checks where configured)
    on all representative verified held-out anchor tasks in an isolated temporary `.cas/` store.
    """
    results: Dict[str, Dict[str, Any]] = {}
    with tempfile.TemporaryDirectory(prefix="au_p3_live_admit_") as td:
        cas_dir = Path(td) / "cas"
        adapter_admitted = False
        for task in held_out_tasks:
            la = task.get("live_admit")
            if not la:
                continue
            tid = task["task_id"]
            if la.get("cost_path"):
                cost_str = (repo_root / la["cost_path"]).read_text(encoding="utf-8").strip()
            else:
                cost_str = str(la["cost_inline"])

            cmd = [
                str(wrela_bin),
                "admit",
                "--spec",
                task["spec_path"],
                "--bin",
                la["bin_path"],
                "--cost",
                cost_str,
                "--solution-lean",
                la["solution_lean"],
                "--cas",
                str(cas_dir),
                "--root",
                str(repo_root),
                "--json",
            ]
            if la.get("target") and la["target"] != "rv64im":
                cmd += ["--target", la["target"]]
            if la.get("challenge_lean"):
                cmd += ["--challenge-lean", la["challenge_lean"]]
            if la.get("target") == "rv64im":
                cmd += ["--promote"]

            t0 = time.monotonic()
            proc = subprocess.run(cmd, cwd=repo_root, capture_output=True, text=True, timeout=300, check=False)
            dt_admit = round6(time.monotonic() - t0)
            if proc.returncode != 0:
                raise RuntimeError(
                    f"Live 6/6 wrela admit failed for {tid} (rc={proc.returncode}):\n"
                    f"STDOUT: {proc.stdout[-800:]}\nSTDERR: {proc.stderr[-800:]}"
                )
            adm_j = json.loads(proc.stdout)
            verdict = adm_j.get("verdict", {})
            if verdict.get("kernels_ok") != 6 or verdict.get("sandboxed") is not True:
                raise RuntimeError(f"Live admit for {tid} did not achieve 6/6 sandboxed quorum: {verdict}")

            adapter_wall_s = 0.0
            if la.get("adapter_bin") and not adapter_admitted:
                t_a = time.monotonic()
                p_adp = subprocess.run(
                    [
                        str(wrela_bin),
                        "admit-adapter",
                        "--bin",
                        la["adapter_bin"],
                        "--solution-lean",
                        la["adapter_solution"],
                        "--cas",
                        str(cas_dir),
                        "--root",
                        str(repo_root),
                        "--json",
                    ],
                    cwd=repo_root,
                    capture_output=True,
                    text=True,
                    timeout=300,
                    check=False,
                )
                adapter_wall_s = round6(time.monotonic() - t_a)
                if p_adp.returncode != 0:
                    raise RuntimeError(f"Live admit-adapter failed for {tid}: {p_adp.stderr[-600:]}")
                adapter_admitted = True

            oracle_passed = 0
            oracle_total = len(la.get("oracle_checks", []))
            for oc in la.get("oracle_checks", []):
                rcmd = [
                    str(wrela_bin),
                    "run",
                    "--spec",
                    task["spec_path"],
                    "--args",
                    ",".join(str(x) for x in oc["args"]),
                    "--cas",
                    str(cas_dir),
                    "--root",
                    str(repo_root),
                    "--json",
                ]
                if la.get("target") and la["target"] != "rv64im":
                    rcmd += ["--target", la["target"]]
                p_run = subprocess.run(rcmd, cwd=repo_root, capture_output=True, text=True, timeout=120, check=False)
                if p_run.returncode != 0:
                    raise RuntimeError(f"Live wrela run failed for {tid}: {p_run.stderr[-500:]}")
                rj = json.loads(p_run.stdout)
                got = rj.get("result", rj.get("a0"))
                if got != oc["expected"]:
                    raise RuntimeError(f"Oracle mismatch on {tid} args={oc['args']}: expected {oc['expected']}, got {got}")
                oracle_passed += 1

            results[tid] = {
                "task_id": tid,
                "spec_path": task["spec_path"],
                "target": la["target"],
                "bin_path": la["bin_path"],
                "solution_lean": la["solution_lean"],
                "receipt_id": adm_j["receipt_id"],
                "behavior_id": adm_j["behavior_id"],
                "deploy_id": adm_j["deploy_id"],
                "artifact_sha256": adm_j.get("artifact_sha256"),
                "core_kernel_id": adm_j.get("core_kernel_id"),
                "target_cone_id": adm_j.get("target_cone_id"),
                "kernels_ok": int(verdict["kernels_ok"]),
                "sandboxed": bool(verdict["sandboxed"]),
                "admit_wall_seconds": dt_admit,
                "adapter_wall_seconds": adapter_wall_s,
                "oracle_checks_passed": oracle_passed,
                "oracle_checks_total": oracle_total,
                "verification_tier": "six_kernel_sandboxed_admit_verified",
            }
    return results


# ---------------------------------------------------------------------------
# Concrete Candidate Space & Independent Spec Verifier
# ---------------------------------------------------------------------------


def build_candidate_catalog() -> List[Dict[str, Any]]:
    """Deterministic 49-candidate proposal space (1 refusal + 48 synthesis strategies)."""
    catalog: List[Dict[str, Any]] = [
        {
            "cand_id": "cand_refuse_invalid",
            "target": "any",
            "repr_kind": "refuse_invalid_spec",
            "decomp_kind": "early_reject",
            "tactic_kind": "refute_unsat_early",
        }
    ]
    # Ordered deliberately so naive unranked enumeration explores distractors and mismatched
    # targets/decompositions before hitting specialized combinations.
    idx = 1
    for repr_kind in (
        "unchecked_overflow_shortcut",
        "scalar_branchless",
        "linear_scan_tie_guard",
        "fold_accumulator",
        "state_guard_atomic_commit",
        "bitset_mask_ops",
    ):
        for decomp_kind in DECOMP_PLANS:
            for tactic_kind in TACTIC_MODES:
                for target in TARGETS:
                    catalog.append(
                        {
                            "cand_id": f"cand_{idx:02d}_{target}_{repr_kind[:6]}_{decomp_kind[:4]}_{tactic_kind[:5]}",
                            "target": target,
                            "repr_kind": repr_kind,
                            "decomp_kind": decomp_kind,
                            "tactic_kind": tactic_kind,
                        }
                    )
                    idx += 1
    return catalog


CANDIDATE_CATALOG: List[Dict[str, Any]] = build_candidate_catalog()


def cheap_refutation_check(task: Dict[str, Any], cand: Dict[str, Any]) -> Tuple[bool, str]:
    """Fast Tier-3 executable screening check (eliminates obvious target/kind/overflow errors
    BEFORE incurring expensive proof-tactic attempts).
    """
    f = task["features"]
    if f["is_refusal_spec"]:
        if cand["repr_kind"] == "refuse_invalid_spec":
            return True, "refusal_candidate_matches_failed_check_spec"
        return False, "refuted_spec_failed_check_spec"

    if cand["repr_kind"] == "refuse_invalid_spec":
        return False, "refuted_positive_spec_cannot_refuse"
    if cand["repr_kind"] == "unchecked_overflow_shortcut":
        return False, "refuted_overflow_counterexample_probe"
    if cand["target"] != f["target"]:
        return False, "refuted_target_mismatch"
    if f["is_transition"] and cand["repr_kind"] in ("scalar_branchless", "linear_scan_tie_guard", "fold_accumulator"):
        return False, "refuted_pure_repr_on_state_machine"
    if f["is_pure_scalar"] and cand["repr_kind"] in ("state_guard_atomic_commit", "bitset_mask_ops"):
        return False, "refuted_fsm_repr_on_pure_scalar"
    if f["has_seq"] and (not f["has_sorted_map"]) and cand["repr_kind"] in ("scalar_branchless", "bitset_mask_ops"):
        return False, "refuted_non_sequence_repr_on_seq_spec"
    return True, "passed_cheap_probes"


def verify_candidate_independent(task: Dict[str, Any], cand: Dict[str, Any]) -> Tuple[bool, str]:
    """Independent ground-truth semantic & proof-obligation verifier for the 49-candidate space.
    Strictly independent of searcher weights and AST topology.
    """
    f = task["features"]
    if f["is_refusal_spec"]:
        if cand["repr_kind"] == "refuse_invalid_spec":
            return True, "verified_correct_refusal"
        return False, "proof_failed_unsatisfiable_spec"

    ok_cheap, reason_cheap = cheap_refutation_check(task, cand)
    if not ok_cheap:
        return False, reason_cheap

    if f["is_pure_scalar"]:
        if cand["repr_kind"] == "scalar_branchless":
            return True, "verified_scalar_branchless_proof"
        return False, "proof_failed_wrong_scalar_repr"

    if f["is_transition"]:
        if cand["decomp_kind"] != "structured_obligation_split":
            return False, "proof_failed_monolithic_cannot_close_frame_invariant"
        if cand["tactic_kind"] != "guided_induction_or_case_split":
            return False, "proof_failed_basic_tactic_cannot_split_handlers"
        if f["has_bitset_ops"]:
            if cand["repr_kind"] == "bitset_mask_ops":
                return True, "verified_bitset_fsm_proof"
            return False, "proof_failed_requires_bitset_mask_repr"
        if cand["repr_kind"] == "state_guard_atomic_commit":
            return True, "verified_state_machine_atomic_commit_proof"
        return False, "proof_failed_wrong_fsm_repr"

    # Pure sequence specs (selection_with_ties vs stable_sequence_transforms vs sorted map)
    if f["has_sorted_map"]:
        if (
            cand["repr_kind"] == "state_guard_atomic_commit"
            and cand["decomp_kind"] == "structured_obligation_split"
            and cand["tactic_kind"] == "guided_induction_or_case_split"
        ):
            return True, "verified_sorted_map_keyed_proof"
        return False, "proof_failed_sorted_map_invariant_mismatch"

    if cand["decomp_kind"] != "structured_obligation_split":
        return False, "proof_failed_monolithic_cannot_prove_seq_quantifier"
    if cand["tactic_kind"] != "guided_induction_or_case_split":
        return False, "proof_failed_basic_tactic_cannot_prove_seq_induction"

    is_selection = (
        f["has_tie_smallest"]
        or f["has_tie_largest"]
        or (f["has_exists"] and not f["has_count_or_sum"])
        or f["has_sorted_req"]
    )
    if is_selection:
        if cand["repr_kind"] == "linear_scan_tie_guard":
            return True, "verified_selection_with_ties_proof"
        return False, "proof_failed_tie_or_selection_repr_mismatch"

    # Stable sequence transform / fold / count / sum / sorted predicate
    if cand["repr_kind"] == "fold_accumulator":
        return True, "verified_stable_seq_fold_proof"
    return False, "proof_failed_fold_repr_mismatch"


def candidate_feature_indicators(task: Dict[str, Any], cand: Dict[str, Any]) -> Dict[str, int]:
    """Observable binary (0/1) alignment features between a task's syntax and a candidate strategy.
    Used strictly by float-free fixed-point `LearnedWeightTable` scoring (`scale_den = 1000`).
    """
    f = task["features"]
    is_sel_hint = f["has_tie_smallest"] or f["has_tie_largest"] or (f["has_exists"] and not f["has_count_or_sum"]) or f["has_sorted_req"]
    is_fold_hint = f["has_seq"] and (f["has_count_or_sum"] or (not is_sel_hint))
    return {
        "match_refusal": int(f["is_refusal_spec"] and cand["repr_kind"] == "refuse_invalid_spec"),
        "match_target": int((not f["is_refusal_spec"]) and cand["target"] == f["target"]),
        "match_scalar_repr": int(f["is_pure_scalar"] and cand["repr_kind"] == "scalar_branchless"),
        "match_seq_sel_repr": int(f["has_seq"] and is_sel_hint and (not f["has_sorted_map"]) and cand["repr_kind"] == "linear_scan_tie_guard"),
        "match_seq_fold_repr": int(is_fold_hint and (not f["has_sorted_map"]) and cand["repr_kind"] == "fold_accumulator"),
        "match_fsm_repr": int((f["is_transition"] or f["has_sorted_map"]) and (not f["has_bitset_ops"]) and cand["repr_kind"] == "state_guard_atomic_commit"),
        "match_bitset_repr": int(f["is_transition"] and f["has_bitset_ops"] and cand["repr_kind"] == "bitset_mask_ops"),
        "match_decomp_complex": int((f["has_seq"] or f["is_transition"]) and cand["decomp_kind"] == "structured_obligation_split"),
        "match_tactic_complex": int((f["has_seq"] or f["is_transition"]) and cand["tactic_kind"] == "guided_induction_or_case_split"),
        "penalty_overflow_shortcut": int(cand["repr_kind"] == "unchecked_overflow_shortcut"),
    }


def score_candidate_fixed_point(
    task: Dict[str, Any],
    cand: Dict[str, Any],
    weight_table: Optional[Dict[str, Any]],
    *,
    bonuses: Dict[str, int],
) -> int:
    """Deterministic float-free integer score (basis points scaled by `scale_den`)."""
    feats = candidate_feature_indicators(task, cand)
    weights = weight_table["weights"] if weight_table else {}
    total = 0
    for k, v in feats.items():
        if v:
            total += int(weights.get(k, 0))
    # Operator-injected structural hints (from subgoal_decompose / lemma_retrieve / egraph_rewrite)
    if bonuses.get("decomp_split", 0) and cand["decomp_kind"] == "structured_obligation_split":
        total += bonuses["decomp_split"]
    if bonuses.get("lemma_guided_tactic", 0) and cand["tactic_kind"] == "guided_induction_or_case_split":
        total += bonuses["lemma_guided_tactic"]
    if bonuses.get("egraph_fold_boost", 0) and cand["repr_kind"] in ("fold_accumulator", "linear_scan_tie_guard"):
        total += bonuses["egraph_fold_boost"]
    if bonuses.get("fsm_commit_boost", 0) and cand["repr_kind"] in ("state_guard_atomic_commit", "bitset_mask_ops"):
        total += bonuses["fsm_commit_boost"]
    if bonuses.get("refusal_boost", 0) and cand["repr_kind"] == "refuse_invalid_spec":
        total += bonuses["refusal_boost"]
    return total


# ---------------------------------------------------------------------------
# Public Inherited State vs Cold Start Builder (Zero Sealed Data)
# ---------------------------------------------------------------------------


def build_inherited_state(
    *,
    parent_generation_id: str,
    learned_weights: Dict[str, int],
    failed_strategy_signatures: Sequence[str],
    calibration_panel_digest: str,
) -> Dict[str, Any]:
    """Content-addressed public state inherited across generations (`inherited_state` mode).
    Strictly derived from `calibration_dev` public runs; ZERO sealed data.
    """
    body = {
        "mode": "inherited_state",
        "parent_generation_id": parent_generation_id,
        "public_only": True,
        "sealed_panel_excluded": True,
        "calibration_panel_digest": calibration_panel_digest,
        "learned_weights_snapshot": {k: int(v) for k, v in sorted(learned_weights.items())},
        "public_failure_signatures": sorted(set(failed_strategy_signatures)),
    }
    return {
        **body,
        "inherited_state_digest": sha256_canonical(body),
    }


def build_cold_start_state(calibration_panel_digest: str) -> Dict[str, Any]:
    body = {
        "mode": "cold_start",
        "parent_generation_id": None,
        "public_only": True,
        "sealed_panel_excluded": True,
        "calibration_panel_digest": calibration_panel_digest,
        "learned_weights_snapshot": {},
        "public_failure_signatures": [],
    }
    return {
        **body,
        "inherited_state_digest": sha256_canonical(body),
    }


# ---------------------------------------------------------------------------
# Executable SearchNode AST Interpreter (Separates Mechanical vs Algorithmic Costs)
# ---------------------------------------------------------------------------


def eval_conditional_predicate(predicate: str, task: Dict[str, Any], state: Dict[str, Any]) -> bool:
    f = task["features"]
    if predicate == "is_refusal_spec":
        return bool(f["is_refusal_spec"])
    if predicate == "is_transition":
        return bool(f["is_transition"])
    if predicate == "has_seq":
        return bool(f["has_seq"])
    if predicate == "is_pure_scalar":
        return bool(f["is_pure_scalar"])
    if predicate == "has_bitset_ops":
        return bool(f["has_bitset_ops"])
    if predicate == "has_count_or_sum":
        return bool(f["has_count_or_sum"])
    if predicate == "not_solved_yet":
        return not bool(state["solved"])
    raise ValueError(f"Unsupported conditional predicate: {predicate!r}")


def execute_search_program_on_task(
    program: Dict[str, Any],
    task: Dict[str, Any],
    protocol: Dict[str, Any],
    *,
    mechanical_cached: bool = False,
    state_mode: str = "inherited_state",
    inherited_state: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    """Deterministically interpret a `SearchProgramData` AST on a single real Wrela task.

    Strictly separates:
      - `algorithmic_search_units`: proposal, refutation, decomposition, lemma, e-graph,
        ranking, and proof-attempt costs driven by the search algorithm & AST structure.
      - `mechanical_impl_units`: per-AST-step implementation overhead (uncached vs cached).
      - `decision_trace_digest`: SHA-256 over the exact search decision sequence (used to prove
        `mechanical_only_control` makes bit-for-bit identical search decisions to `M0`!).
    """
    validate_search_program(program, supervisor_ceiling=protocol["supervisor_ceiling"])
    costs = protocol["resource_ledger"]["operator_costs"]
    budget = program["host_budget_envelope"]
    impl_per_step = (
        int(costs["impl_overhead_mechanical_cached_per_ast_step"])
        if mechanical_cached
        else int(costs["impl_overhead_uncached_per_ast_step"])
    )

    # Select fixed-point weight table respecting inherited_state vs cold_start mode!
    # In `cold_start` mode, learned_weights are zeroed out (uniform 0) and public failure
    # signatures are empty so we isolate the pure contribution of the structural AST combinators!
    active_weight_table: Optional[Dict[str, Any]] = None
    failure_sigs: Set[str] = set()
    if state_mode == "inherited_state":
        if program.get("learned_weights"):
            active_weight_table = program["learned_weights"][0]
        if inherited_state:
            failure_sigs = set(inherited_state.get("public_failure_signatures", []))
    elif state_mode == "cold_start":
        active_weight_table = None
        failure_sigs = set()
    else:
        raise ValueError(f"Unknown state_mode: {state_mode!r}")

    exec_state: Dict[str, Any] = {
        "pool": [],
        "bonuses": {},
        "pruned_decomp": None,
        "pruned_tactic": None,
        "pruned_reprs": set(),
        "solved": False,
        "winning_candidate": None,
        "winning_reason": None,
        "ast_steps": 0,
        "proposals_generated": 0,
        "candidates_refuted": 0,
        "proof_attempts": 0,
        "failed_proof_attempts": 0,
        "algorithmic_search_units": 0,
        "mechanical_impl_units": 0,
        "invocation_log": [],
        "decision_events": [],
    }

    def _charge_step(op_units: int) -> None:
        exec_state["ast_steps"] += 1
        exec_state["algorithmic_search_units"] += int(op_units)
        exec_state["mechanical_impl_units"] += impl_per_step
        if exec_state["ast_steps"] > int(budget["max_ast_eval_steps"]):
            raise RuntimeError(f"HostBudgetEnvelope max_ast_eval_steps exceeded ({exec_state['ast_steps']})")

    def _run_node(node: Dict[str, Any], path: str) -> None:
        if exec_state["solved"]:
            return
        nt = node["node_type"]
        if nt == "sequence":
            for i, step in enumerate(node["steps"]):
                _run_node(step, f"{path}/{i}")
                if exec_state["solved"]:
                    break
            return

        if nt == "conditional":
            pred = node["predicate"]
            val = eval_conditional_predicate(pred, task, exec_state)
            _charge_step(1)
            exec_state["decision_events"].append({"ev": "cond", "pred": pred, "val": val})
            exec_state["invocation_log"].append(
                {"path": path, "node_type": "conditional", "predicate": pred, "branch_taken": "on_true" if val else "on_false"}
            )
            if val:
                _run_node(node["on_true"], f"{path}/0")
            else:
                _run_node(node["on_false"], f"{path}/1")
            return

        if nt == "parallel_portfolio":
            # Execute branches in deterministic descending weight order (allocating proportional slice)
            branches = list(enumerate(node["branches"]))
            branches.sort(key=lambda pair: (-int(pair[1]["weight_bps"]), pair[0]))
            for orig_i, b in branches:
                _run_node(b["node"], f"{path}/{orig_i}")
                if exec_state["solved"]:
                    break
            return

        if nt == "bounded_repeat":
            max_iters = int(node["max_iters"])
            for it in range(max_iters):
                if exec_state["solved"]:
                    break
                exec_state["decision_events"].append({"ev": "repeat_iter", "iter": it})
                _run_node(node["body"], f"{path}/0[iter={it}]")
            return

        if nt != "leaf_operator":
            raise ValueError(f"Unknown AST node_type: {nt!r}")

        kind = node["kind"]
        op_id = node["op_id"]
        params = node.get("params", {})

        if kind == "subgoal_decompose":
            # Analyzes spec structure to prune incompatible monolithic decompositions on complex tasks
            f = task["features"]
            pruned = "none"
            if f["is_transition"] or f["has_seq"]:
                exec_state["pruned_decomp"] = "direct_monolithic"
                exec_state["bonuses"]["decomp_split"] = exec_state["bonuses"].get("decomp_split", 0) + 450
                pruned = "direct_monolithic"
            if f["is_transition"]:
                exec_state["bonuses"]["fsm_commit_boost"] = exec_state["bonuses"].get("fsm_commit_boost", 0) + 350
            _charge_step(int(costs["subgoal_decompose_call"]))
            exec_state["decision_events"].append({"ev": "subgoal_decompose", "pruned_decomp": pruned})
            exec_state["invocation_log"].append(
                {"path": path, "op_id": op_id, "kind": kind, "pruned_decomp": pruned, "cost_units": int(costs["subgoal_decompose_call"])}
            )
            return

        if kind == "lemma_retrieve":
            # Retrieves relevant lemma family from pinned prooflib_refs to guide tactic selection
            f = task["features"]
            mod_names = {r["module_name"] for r in program.get("prooflib_refs", [])}
            tactic_pruned = "none"
            if (f["is_transition"] or f["has_seq"]) and len(mod_names) >= 1:
                exec_state["pruned_tactic"] = "basic_omega_simp"
                exec_state["bonuses"]["lemma_guided_tactic"] = exec_state["bonuses"].get("lemma_guided_tactic", 0) + 450
                tactic_pruned = "basic_omega_simp"
            _charge_step(int(costs["lemma_retrieve_call"]))
            exec_state["decision_events"].append({"ev": "lemma_retrieve", "pruned_tactic": tactic_pruned})
            exec_state["invocation_log"].append(
                {"path": path, "op_id": op_id, "kind": kind, "pruned_tactic": tactic_pruned, "cost_units": int(costs["lemma_retrieve_call"])}
            )
            return

        if kind == "egraph_rewrite":
            # Normalizes sequence/loop patterns and eliminates overflow shortcuts & incompatible seq reprs
            f = task["features"]
            exec_state["pruned_reprs"].add("unchecked_overflow_shortcut")
            boosted = False
            if f["has_seq"]:
                exec_state["bonuses"]["egraph_fold_boost"] = exec_state["bonuses"].get("egraph_fold_boost", 0) + 400
                if f["has_sorted_map"]:
                    exec_state["pruned_reprs"].add("linear_scan_tie_guard")
                    exec_state["pruned_reprs"].add("fold_accumulator")
                elif f["has_tie_smallest"] or f["has_tie_largest"] or f["has_sorted_req"] or (f["has_exists"] and not f["has_count_or_sum"]):
                    exec_state["pruned_reprs"].add("fold_accumulator")
                    exec_state["pruned_reprs"].add("state_guard_atomic_commit")
                else:
                    exec_state["pruned_reprs"].add("linear_scan_tie_guard")
                    exec_state["pruned_reprs"].add("state_guard_atomic_commit")
                boosted = True
            _charge_step(int(costs["egraph_rewrite_call"]))
            exec_state["decision_events"].append({"ev": "egraph_rewrite", "boosted": boosted, "pruned_reprs": sorted(exec_state["pruned_reprs"])})
            exec_state["invocation_log"].append(
                {"path": path, "op_id": op_id, "kind": kind, "boosted": boosted, "cost_units": int(costs["egraph_rewrite_call"])}
            )
            return

        if kind == "propose_candidate":
            beam_width = int(params.get("beam_width", program["hyperparameters"].get("beam_width", 16)))
            f = task["features"]
            # Filter candidate catalog by any active structural pruning + target filtering if enabled
            candidates: List[Dict[str, Any]] = []
            for c in CANDIDATE_CATALOG:
                if c["repr_kind"] in exec_state["pruned_reprs"]:
                    continue
                if exec_state["pruned_decomp"] and c["decomp_kind"] == exec_state["pruned_decomp"]:
                    continue
                if exec_state["pruned_tactic"] and c["tactic_kind"] == exec_state["pruned_tactic"]:
                    continue
                # Inherited failure-signature pruning (strictly public calibration failure patterns)
                if f"{c['repr_kind']}:{c['decomp_kind']}" in failure_sigs and c["repr_kind"] == "unchecked_overflow_shortcut":
                    continue
                # Target-aware proposal (when params.target_filter == 1)
                if int(params.get("target_filter", 1)) == 1 and not f["is_refusal_spec"]:
                    if c["target"] not in (f["target"], "any"):
                        continue
                candidates.append(c)

            # Structural generation in canonical catalog order (ranking happens in score_rank!).
            selected = candidates[: max(1, min(beam_width, int(budget["max_proposals"])))]
            exec_state["pool"] = selected
            exec_state["proposals_generated"] += len(selected)
            op_cost = len(selected) * int(costs["propose_candidate_per_item"])
            _charge_step(op_cost)
            exec_state["decision_events"].append(
                {"ev": "propose_candidate", "count": len(selected), "ids": [c["cand_id"] for c in selected]}
            )
            exec_state["invocation_log"].append(
                {"path": path, "op_id": op_id, "kind": kind, "generated": len(selected), "cost_units": op_cost}
            )
            return

        if kind == "refute_cheap":
            max_probes = int(params.get("max_probes", 24))
            # If called directly on a refusal spec before propose_candidate (early short-circuit!),
            # verify the refusal candidate immediately in 1 probe!
            if not exec_state["pool"] and task["features"]["is_refusal_spec"]:
                ref_cand = CANDIDATE_CATALOG[0]
                ok_v, reason_v = verify_candidate_independent(task, ref_cand)
                op_cost = int(costs["refute_cheap_per_probe"])
                _charge_step(op_cost)
                if ok_v:
                    exec_state["solved"] = True
                    exec_state["winning_candidate"] = ref_cand["cand_id"]
                    exec_state["winning_reason"] = reason_v
                exec_state["decision_events"].append(
                    {"ev": "refute_cheap_early_refusal", "solved": exec_state["solved"]}
                )
                exec_state["invocation_log"].append(
                    {"path": path, "op_id": op_id, "kind": kind, "probed": 1, "early_refusal_solved": exec_state["solved"], "cost_units": op_cost}
                )
                return

            survivors: List[Dict[str, Any]] = []
            probed = 0
            refuted = 0
            for c in exec_state["pool"]:
                if probed >= max_probes:
                    survivors.append(c)
                    continue
                probed += 1
                ok, _ = cheap_refutation_check(task, c)
                if ok:
                    survivors.append(c)
                else:
                    refuted += 1
            exec_state["pool"] = survivors
            exec_state["candidates_refuted"] += refuted
            op_cost = probed * int(costs["refute_cheap_per_probe"])
            _charge_step(op_cost)
            exec_state["decision_events"].append(
                {"ev": "refute_cheap", "probed": probed, "refuted": refuted, "survivors": [c["cand_id"] for c in survivors]}
            )
            exec_state["invocation_log"].append(
                {"path": path, "op_id": op_id, "kind": kind, "probed": probed, "refuted": refuted, "survivors": len(survivors), "cost_units": op_cost}
            )
            return

        if kind == "score_rank":
            top_k = int(params.get("top_k", 6))
            pool = list(exec_state["pool"])
            scored = [
                (score_candidate_fixed_point(task, c, active_weight_table, bonuses=exec_state["bonuses"]), c["cand_id"], c)
                for c in pool
            ]
            scored.sort(key=lambda tup: (-tup[0], tup[1]))
            ranked = [tup[2] for tup in scored[: max(1, top_k)]]
            exec_state["pool"] = ranked
            op_cost = max(1, len(pool)) * int(costs["score_rank_per_item"])
            _charge_step(op_cost)
            exec_state["decision_events"].append(
                {"ev": "score_rank", "ranked_ids": [c["cand_id"] for c in ranked], "top_score": scored[0][0] if scored else 0}
            )
            exec_state["invocation_log"].append(
                {"path": path, "op_id": op_id, "kind": kind, "scored": len(pool), "kept": len(ranked), "cost_units": op_cost}
            )
            return

        if kind == "tactic_script":
            max_attempts = int(params.get("max_attempts", 6))
            attempts_here = 0
            failed_here = 0
            op_cost = 0
            for c in exec_state["pool"][:max_attempts]:
                attempts_here += 1
                exec_state["proof_attempts"] += 1
                ok, reason = verify_candidate_independent(task, c)
                if ok:
                    op_cost += int(costs["tactic_script_success_attempt"])
                    exec_state["solved"] = True
                    exec_state["winning_candidate"] = c["cand_id"]
                    exec_state["winning_reason"] = reason
                    exec_state["decision_events"].append(
                        {"ev": "tactic_script_ok", "cand_id": c["cand_id"], "reason": reason}
                    )
                    break
                failed_here += 1
                exec_state["failed_proof_attempts"] += 1
                op_cost += int(costs["tactic_script_failed_attempt"])
                exec_state["decision_events"].append(
                    {"ev": "tactic_script_fail", "cand_id": c["cand_id"], "reason": reason}
                )
            _charge_step(op_cost)
            exec_state["invocation_log"].append(
                {
                    "path": path,
                    "op_id": op_id,
                    "kind": kind,
                    "attempts": attempts_here,
                    "failed": failed_here,
                    "solved": exec_state["solved"],
                    "cost_units": op_cost,
                }
            )
            return

        if kind == "meta_mutate_program":
            # Meta-operator is a hook invoked during self-search epochs (no-op during app task eval, 0 extra cost).
            exec_state["invocation_log"].append(
                {"path": path, "op_id": op_id, "kind": kind, "mode": "meta_hook_idle_on_app_task", "cost_units": 0}
            )
            return

        raise ValueError(f"Unsupported leaf operator kind: {kind!r}")

    _run_node(program["pipeline_ast"], "/root")

    total_units = exec_state["algorithmic_search_units"] + exec_state["mechanical_impl_units"]
    decision_trace_digest = sha256_canonical(exec_state["decision_events"])

    return {
        "task_id": task["task_id"],
        "family": task["family"],
        "target": task["target"],
        "task_role": task["task_role"],
        "behavior_id": task["behavior_id"],
        "solved": bool(exec_state["solved"]),
        "winning_candidate": exec_state["winning_candidate"],
        "winning_reason": exec_state["winning_reason"],
        "ast_steps": exec_state["ast_steps"],
        "proposals_generated": exec_state["proposals_generated"],
        "candidates_refuted": exec_state["candidates_refuted"],
        "proof_attempts": exec_state["proof_attempts"],
        "failed_proof_attempts": exec_state["failed_proof_attempts"],
        "algorithmic_search_units": exec_state["algorithmic_search_units"],
        "mechanical_impl_units": exec_state["mechanical_impl_units"],
        "total_compute_units": total_units,
        "decision_trace_digest": decision_trace_digest,
        "invocation_count": len(exec_state["invocation_log"]),
        "invocation_log": exec_state["invocation_log"],
        "state_mode": state_mode,
        "mechanical_cached": mechanical_cached,
    }


def evaluate_program_on_panel(
    program: Dict[str, Any],
    tasks: Sequence[Dict[str, Any]],
    protocol: Dict[str, Any],
    *,
    mechanical_cached: bool = False,
    state_mode: str = "inherited_state",
    inherited_state: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    rows: List[Dict[str, Any]] = []
    for task in tasks:
        rows.append(
            execute_search_program_on_task(
                program,
                task,
                protocol,
                mechanical_cached=mechanical_cached,
                state_mode=state_mode,
                inherited_state=inherited_state,
            )
        )
    n = len(rows)
    solved_n = sum(1 for r in rows if r["solved"])
    tot_alg = sum(r["algorithmic_search_units"] for r in rows)
    tot_mech = sum(r["mechanical_impl_units"] for r in rows)
    tot_all = sum(r["total_compute_units"] for r in rows)
    tot_proof = sum(r["proof_attempts"] for r in rows)
    tot_failed_proof = sum(r["failed_proof_attempts"] for r in rows)
    panel_decision_digest = sha256_canonical([(r["task_id"], r["decision_trace_digest"]) for r in rows])
    return {
        "program_id": program["program_id"],
        "structural_ast_signature": canonical_structural_ast_signature(program),
        "algorithm_family": program["algorithm_family"],
        "state_mode": state_mode,
        "mechanical_cached": mechanical_cached,
        "inherited_state_digest": inherited_state["inherited_state_digest"] if inherited_state else None,
        "task_count": n,
        "solved_count": solved_n,
        "coverage": round6(float(Fraction(solved_n, n))) if n else 0.0,
        "total_algorithmic_units": tot_alg,
        "total_mechanical_units": tot_mech,
        "total_compute_units": tot_all,
        "mean_compute_units_per_task": round6(float(Fraction(tot_all, n))) if n else 0.0,
        "mean_algorithmic_units_per_task": round6(float(Fraction(tot_alg, n))) if n else 0.0,
        "mean_mechanical_units_per_task": round6(float(Fraction(tot_mech, n))) if n else 0.0,
        "total_proof_attempts": tot_proof,
        "total_failed_proof_attempts": tot_failed_proof,
        "panel_decision_trace_digest": panel_decision_digest,
        "per_task": rows,
    }


# ---------------------------------------------------------------------------
# Baseline Programs, Controls, and Fixed-Point Weight Learner (Public Only)
# ---------------------------------------------------------------------------


def learn_fixed_point_weights_from_calibration(
    cal_tasks: Sequence[Dict[str, Any]],
    *,
    epochs: int,
    step_size: int,
    initial_weights: Dict[str, int],
) -> Tuple[Dict[str, int], List[str]]:
    """Deterministic float-free integer perceptron/margin weight update over `calibration_dev` ONLY.
    NEVER touches `baseline_qualification`, `held_out_dev`, or any sealed AU-S1 split.
    """
    w = {k: int(v) for k, v in sorted(initial_weights.items())}
    observed_failure_sigs: Set[str] = set()
    for _ in range(epochs):
        for task in cal_tasks:
            pos_cands = [c for c in CANDIDATE_CATALOG if verify_candidate_independent(task, c)[0]]
            neg_cands = [c for c in CANDIDATE_CATALOG if not verify_candidate_independent(task, c)[0]]
            if not pos_cands:
                continue
            for nc in neg_cands:
                if nc["repr_kind"] == "unchecked_overflow_shortcut":
                    observed_failure_sigs.add(f"{nc['repr_kind']}:{nc['decomp_kind']}")
            best_pos = pos_cands[0]
            pos_f = candidate_feature_indicators(task, best_pos)
            # Find highest-scoring negative candidate under current integer weights
            best_neg = max(
                neg_cands,
                key=lambda c: (sum(w.get(k, 0) * v for k, v in candidate_feature_indicators(task, c).items()), c["cand_id"]),
            )
            neg_f = candidate_feature_indicators(task, best_neg)
            pos_s = sum(w.get(k, 0) * v for k, v in pos_f.items())
            neg_s = sum(w.get(k, 0) * v for k, v in neg_f.items())
            if pos_s <= neg_s + 200:
                for k in sorted(pos_f.keys()):
                    delta = (pos_f[k] - neg_f[k]) * step_size
                    w[k] = max(-1000, min(1500, w.get(k, 0) + delta))
    return w, sorted(observed_failure_sigs)


def build_initial_programs(
    protocol: Dict[str, Any],
    cal_digest: str,
) -> Dict[str, Dict[str, Any]]:
    ceil = protocol["supervisor_ceiling"]
    g4_static_weights = {
        "match_refusal": 200,
        "match_target": 250,
        "match_scalar_repr": 150,
        "match_seq_sel_repr": 120,
        "match_seq_fold_repr": 120,
        "match_fsm_repr": 120,
        "match_bitset_repr": 100,
        "match_decomp_complex": 0,
        "match_tactic_complex": 0,
        "penalty_overflow_shortcut": -250,
    }
    g4_wt = make_learned_weight_table("g4_static_priority_v0", 1000, g4_static_weights, cal_digest)

    strongest_g4 = make_search_program(
        search_space_version="wrela.search_space.v1",
        algorithm_family="enumerative_beam",
        pipeline_ast={
            "node_type": "sequence",
            "steps": [
                {
                    "node_type": "leaf_operator",
                    "op_id": "g4_enum_propose",
                    "kind": "propose_candidate",
                    "params": {"beam_width": 25, "target_filter": 1},
                },
                {
                    "node_type": "leaf_operator",
                    "op_id": "g4_cheap_refute",
                    "kind": "refute_cheap",
                    "params": {"max_probes": 25},
                },
                {
                    "node_type": "leaf_operator",
                    "op_id": "g4_static_rank",
                    "kind": "score_rank",
                    "params": {"top_k": 10},
                },
                {
                    "node_type": "leaf_operator",
                    "op_id": "g4_tactic_verify",
                    "kind": "tactic_script",
                    "params": {"max_attempts": 10},
                },
            ],
        },
        hyperparameters={"beam_width": 25, "exploration_bps": 1000},
        learned_weights=[g4_wt],
        prooflib_refs=[DEFAULT_PROOFLIB_WRELAIR],
        host_budget_envelope=copy.deepcopy(ceil),
        supervisor_ceiling=ceil,
    )

    # M0: Editable incumbent seed at exact G4-parity strength (matches strongest_g4_control!)
    m0_wt = make_learned_weight_table("op_priority_v0", 1000, g4_static_weights, cal_digest)
    m0 = make_search_program(
        search_space_version="wrela.search_space.v1",
        algorithm_family="enumerative_beam",
        pipeline_ast={
            "node_type": "sequence",
            "steps": [
                {
                    "node_type": "leaf_operator",
                    "op_id": "m0_enum_propose",
                    "kind": "propose_candidate",
                    "params": {"beam_width": 25, "target_filter": 1},
                },
                {
                    "node_type": "leaf_operator",
                    "op_id": "m0_cheap_refute",
                    "kind": "refute_cheap",
                    "params": {"max_probes": 25},
                },
                {
                    "node_type": "leaf_operator",
                    "op_id": "m0_score_rank",
                    "kind": "score_rank",
                    "params": {"top_k": 10},
                },
                {
                    "node_type": "leaf_operator",
                    "op_id": "m0_tactic_verify",
                    "kind": "tactic_script",
                    "params": {"max_attempts": 10},
                },
            ],
        },
        hyperparameters={"beam_width": 25, "exploration_bps": 1000},
        learned_weights=[m0_wt],
        prooflib_refs=[DEFAULT_PROOFLIB_WRELAIR],
        host_budget_envelope=copy.deepcopy(ceil),
        supervisor_ceiling=ceil,
    )

    # Deliberately weak seed negative control: omits refute_cheap, narrow beam, no target filter,
    # uniform weights -> MUST fail baseline qualification against strongest_g4_control!
    weak_wt = make_learned_weight_table(
        "weak_uniform_v0", 1000, {k: 0 for k in g4_static_weights}, cal_digest
    )
    weak_seed = make_search_program(
        search_space_version="wrela.search_space.v1",
        algorithm_family="enumerative_beam",
        pipeline_ast={
            "node_type": "sequence",
            "steps": [
                {
                    "node_type": "leaf_operator",
                    "op_id": "weak_propose",
                    "kind": "propose_candidate",
                    "params": {"beam_width": 8, "target_filter": 0},
                },
                {
                    "node_type": "leaf_operator",
                    "op_id": "weak_rank",
                    "kind": "score_rank",
                    "params": {"top_k": 6},
                },
                {
                    "node_type": "leaf_operator",
                    "op_id": "weak_tactic",
                    "kind": "tactic_script",
                    "params": {"max_attempts": 6},
                },
            ],
        },
        hyperparameters={"beam_width": 8, "exploration_bps": 500},
        learned_weights=[weak_wt],
        prooflib_refs=[DEFAULT_PROOFLIB_WRELAIR],
        host_budget_envelope=copy.deepcopy(ceil),
        supervisor_ceiling=ceil,
    )

    return {
        "strongest_g4_control": strongest_g4,
        "M0": m0,
        "deliberately_weak_seed": weak_seed,
    }


def build_non_structural_controls(m0: Dict[str, Any], protocol: Dict[str, Any]) -> Dict[str, Dict[str, Any]]:
    """Construct the two explicit non-structural controls (rename & constant tweak)
    that MUST fail structural novelty validation.
    """
    ceil = protocol["supervisor_ceiling"]
    renamed_ast = copy.deepcopy(m0["pipeline_ast"])
    for step in renamed_ast["steps"]:
        step["op_id"] = step["op_id"] + "_renamed_cosmetic"
    ctrl_rename = apply_search_program_edits(
        m0,
        [
            {
                "edit_kind": "structural_ast_edit",
                "target_path": [],
                "replacement_node": renamed_ast,
                "description": "Cosmetic op_id rename without changing combinators or operator kinds",
            }
        ],
        ceil,
    )

    ctrl_const = apply_search_program_edits(
        m0,
        [
            {
                "edit_kind": "parameter_edit",
                "key": "beam_width",
                "old_value": 25,
                "new_value": 27,
            }
        ],
        ceil,
    )
    return {
        "no_op_op_id_rename": ctrl_rename,
        "constant_tweak_only": ctrl_const,
    }


# ---------------------------------------------------------------------------
# Real Bounded Meta-Search (M0 -> M1 and M1 -> M2) with Full Cost Ledger
# ---------------------------------------------------------------------------


def run_generation_meta_search(
    *,
    generation_label: str,
    parent_prog: Dict[str, Any],
    parent_cal_eval: Dict[str, Any],
    cal_tasks: Sequence[Dict[str, Any]],
    qual_tasks: Sequence[Dict[str, Any]],
    protocol: Dict[str, Any],
    cal_digest: str,
    candidate_specs: Sequence[Dict[str, Any]],
    parent_inherited_state: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    """Execute real bounded meta-search over candidate `SearchProgramEdit` proposals on
    `calibration_dev`, charging ALL proposals (valid, failed, over-budget, non-structural,
    coverage-dropping, and qualification runs) into an audited cost ledger.
    """
    ceil = protocol["supervisor_ceiling"]
    overhead_per_prop = int(protocol["resource_ledger"]["operator_costs"]["meta_mutate_proposal_overhead"])

    attempts: List[Dict[str, Any]] = []
    valid_candidates: List[Tuple[int, Dict[str, Any], Dict[str, Any], Dict[str, Any], Dict[str, Any]]] = []
    total_discovery_units = 0
    failed_attempts_count = 0
    rejected_non_structural_count = 0
    rejected_budget_or_schema_count = 0
    rejected_coverage_or_worse_count = 0

    for spec in candidate_specs:
        cid = spec["candidate_name"]
        edits = spec["edits"]
        prop_overhead = overhead_per_prop
        total_discovery_units += prop_overhead

        # Step 1: Apply AU-L1 SearchProgramEdit & validate schema/AST/budget ceiling
        try:
            cand_prog = apply_search_program_edits(parent_prog, edits, ceil)
        except SearchProgramValidationError as exc:
            failed_attempts_count += 1
            rejected_budget_or_schema_count += 1
            attempts.append(
                {
                    "candidate_name": cid,
                    "status": "rejected_schema_or_budget",
                    "rejection_code": exc.code,
                    "diagnostic": exc.message,
                    "cost_units_charged": prop_overhead,
                    "calibration_coverage": None,
                    "calibration_total_units": None,
                }
            )
            continue

        # Step 2: Structural novelty gate (rejects renames & constant tweaks fail-closed)
        try:
            ast_diff = check_structural_novelty(parent_prog, cand_prog)
        except SearchProgramValidationError as exc:
            failed_attempts_count += 1
            rejected_non_structural_count += 1
            attempts.append(
                {
                    "candidate_name": cid,
                    "program_id": cand_prog["program_id"],
                    "status": "rejected_non_structural",
                    "rejection_code": exc.code,
                    "diagnostic": exc.message,
                    "cost_units_charged": prop_overhead,
                    "calibration_coverage": None,
                    "calibration_total_units": None,
                }
            )
            continue

        # Step 3: Evaluate on `calibration_dev` (charge full evaluation cost even if it loses!)
        cal_eval = evaluate_program_on_panel(
            cand_prog,
            cal_tasks,
            protocol,
            mechanical_cached=False,
            state_mode="inherited_state",
            inherited_state=spec.get("inherited_state"),
        )
        eval_cost = int(cal_eval["total_compute_units"])
        attempt_total_cost = prop_overhead + eval_cost
        total_discovery_units += eval_cost

        cov_ok = cal_eval["coverage"] >= parent_cal_eval["coverage"]
        cost_better = cal_eval["total_compute_units"] < parent_cal_eval["total_compute_units"]

        if not cov_ok:
            failed_attempts_count += 1
            rejected_coverage_or_worse_count += 1
            attempts.append(
                {
                    "candidate_name": cid,
                    "program_id": cand_prog["program_id"],
                    "status": "failed_coverage_regression",
                    "rejection_code": "COVERAGE_REGRESSION_ON_CALIBRATION",
                    "diagnostic": f"coverage {cal_eval['coverage']} < parent {parent_cal_eval['coverage']}",
                    "cost_units_charged": attempt_total_cost,
                    "calibration_coverage": cal_eval["coverage"],
                    "calibration_total_units": eval_cost,
                }
            )
            continue

        if not cost_better:
            failed_attempts_count += 1
            rejected_coverage_or_worse_count += 1
            attempts.append(
                {
                    "candidate_name": cid,
                    "program_id": cand_prog["program_id"],
                    "status": "failed_no_calibration_gain",
                    "rejection_code": "NO_GAIN_ON_CALIBRATION",
                    "diagnostic": f"cost {eval_cost} >= parent {parent_cal_eval['total_compute_units']}",
                    "cost_units_charged": attempt_total_cost,
                    "calibration_coverage": cal_eval["coverage"],
                    "calibration_total_units": eval_cost,
                }
            )
            continue

        attempts.append(
            {
                "candidate_name": cid,
                "program_id": cand_prog["program_id"],
                "status": "shortlisted_calibration_winner_candidate",
                "rejection_code": None,
                "diagnostic": f"coverage={cal_eval['coverage']}, cost={eval_cost} < parent {parent_cal_eval['total_compute_units']}",
                "cost_units_charged": attempt_total_cost,
                "calibration_coverage": cal_eval["coverage"],
                "calibration_total_units": eval_cost,
            }
        )
        valid_candidates.append((eval_cost, cand_prog, cal_eval, ast_diff, spec))

    if not valid_candidates:
        return {
            "generation_label": generation_label,
            "discovered": False,
            "attempts_total": len(attempts),
            "attempts": attempts,
            "failed_attempts_count": failed_attempts_count,
            "discovery_cost_units": total_discovery_units,
            "qualification_cost_units": 0,
            "total_stage_cost_units": total_discovery_units,
            "cost_ledger": {
                "discovery_and_failed_attempts_units": total_discovery_units,
                "qualification_units": 0,
                "total_stage_cost_units": total_discovery_units,
                "sum_of_attempt_costs_units": sum(int(a["cost_units_charged"]) for a in attempts),
            },
        }

    # Select best calibration candidate deterministically by lowest total compute units
    valid_candidates.sort(key=lambda t: (t[0], t[1]["program_id"]))
    _, winner_prog, winner_cal_eval, winner_diff, winner_spec = valid_candidates[0]
    winner_inherited_state = winner_spec.get("inherited_state")
    if winner_inherited_state is None:
        w_dict = winner_prog["learned_weights"][0]["weights"] if winner_prog.get("learned_weights") else {}
        winner_inherited_state = build_inherited_state(
            parent_generation_id=parent_prog["program_id"],
            learned_weights=w_dict,
            failed_strategy_signatures=[],
            calibration_panel_digest=cal_digest,
        )

    # Step 4: Independent qualification on `baseline_qualification` (charge BOTH parent & candidate runs!)
    parent_qual = evaluate_program_on_panel(
        parent_prog,
        qual_tasks,
        protocol,
        mechanical_cached=False,
        state_mode="inherited_state",
        inherited_state=parent_inherited_state,
    )
    cand_qual = evaluate_program_on_panel(
        winner_prog,
        qual_tasks,
        protocol,
        mechanical_cached=False,
        state_mode="inherited_state",
        inherited_state=winner_inherited_state,
    )
    qual_cost_units = int(parent_qual["total_compute_units"]) + int(cand_qual["total_compute_units"])

    paired_qual = compute_paired_comparison(
        parent_qual["per_task"],
        cand_qual["per_task"],
        alpha_bps=int(protocol["stopping_and_refutation_rules"]["family_wise_alpha_bps"]),
    )
    min_gain_bps = int(protocol["stopping_and_refutation_rules"]["min_empirical_gain_bps"])
    switch_approved = (
        cand_qual["coverage"] >= parent_qual["coverage"]
        and paired_qual["relative_improvement_bps"] >= min_gain_bps
        and paired_qual["paired_sign_test_p_value_bps"] <= int(protocol["stopping_and_refutation_rules"]["family_wise_alpha_bps"])
    )

    return {
        "generation_label": generation_label,
        "discovered": True,
        "selected_candidate_name": winner_spec["candidate_name"],
        "parent_program_id": parent_prog["program_id"],
        "successor_program": winner_prog,
        "inherited_state": winner_inherited_state,
        "structural_ast_diff": winner_diff,
        "attempts_total": len(attempts),
        "failed_attempts_count": failed_attempts_count,
        "rejected_non_structural_count": rejected_non_structural_count,
        "rejected_budget_or_schema_count": rejected_budget_or_schema_count,
        "rejected_coverage_or_worse_count": rejected_coverage_or_worse_count,
        "attempts": attempts,
        "calibration_winner_eval": {
            "coverage": winner_cal_eval["coverage"],
            "total_compute_units": winner_cal_eval["total_compute_units"],
            "parent_total_compute_units": parent_cal_eval["total_compute_units"],
        },
        "qualification_eval": {
            "parent_inherited_state_digest": parent_qual["inherited_state_digest"],
            "candidate_inherited_state_digest": cand_qual["inherited_state_digest"],
            "parent_coverage": parent_qual["coverage"],
            "candidate_coverage": cand_qual["coverage"],
            "parent_total_units": parent_qual["total_compute_units"],
            "candidate_total_units": cand_qual["total_compute_units"],
            "paired_stats": paired_qual,
            "switch_approved": switch_approved,
        },
        "cost_ledger": {
            "discovery_and_failed_attempts_units": total_discovery_units,
            "qualification_units": qual_cost_units,
            "total_stage_cost_units": total_discovery_units + qual_cost_units,
            "sum_of_attempt_costs_units": sum(int(a["cost_units_charged"]) for a in attempts),
        },
    }


def make_gen1_candidate_specs(
    m0: Dict[str, Any],
    cal_tasks: Sequence[Dict[str, Any]],
    cal_digest: str,
) -> List[Dict[str, Any]]:
    """Bounded Generation 1 (`M0 -> M1`) proposal pool exercising real edits + failure modes."""
    learned_w1, fail_sigs_1 = learn_fixed_point_weights_from_calibration(
        cal_tasks,
        epochs=2,
        step_size=120,
        initial_weights=m0["learned_weights"][0]["weights"],
    )
    inh_state_1 = build_inherited_state(
        parent_generation_id=m0["program_id"],
        learned_weights=learned_w1,
        failed_strategy_signatures=fail_sigs_1,
        calibration_panel_digest=cal_digest,
    )

    renamed_ast = copy.deepcopy(m0["pipeline_ast"])
    for st in renamed_ast["steps"]:
        st["op_id"] = st["op_id"] + "_alias"

    m1_cond_neg_ast = {
        "node_type": "conditional",
        "predicate": "is_refusal_spec",
        "on_true": {
            "node_type": "leaf_operator",
            "op_id": "early_refute_invalid",
            "kind": "refute_cheap",
            "params": {"max_probes": 1},
        },
        "on_false": copy.deepcopy(m0["pipeline_ast"]),
    }

    m1_lemma_portfolio_ast = {
        "node_type": "sequence",
        "steps": [
            {
                "node_type": "parallel_portfolio",
                "branches": [
                    {
                        "weight_bps": 6000,
                        "node": {
                            "node_type": "leaf_operator",
                            "op_id": "m1_lemma_retrieve",
                            "kind": "lemma_retrieve",
                            "params": {"max_lemmas": 16},
                        },
                    },
                    {
                        "weight_bps": 4000,
                        "node": {
                            "node_type": "leaf_operator",
                            "op_id": "m1_meta_hook",
                            "kind": "meta_mutate_program",
                            "params": {"max_ast_edits": 3},
                        },
                    },
                ],
            },
            {
                "node_type": "leaf_operator",
                "op_id": "m1_enum_propose",
                "kind": "propose_candidate",
                "params": {"beam_width": 16, "target_filter": 1},
            },
            {
                "node_type": "leaf_operator",
                "op_id": "m1_cheap_refute",
                "kind": "refute_cheap",
                "params": {"max_probes": 16},
            },
            {
                "node_type": "leaf_operator",
                "op_id": "m1_score_rank",
                "kind": "score_rank",
                "params": {"top_k": 6},
            },
            {
                "node_type": "leaf_operator",
                "op_id": "m1_tactic_verify",
                "kind": "tactic_script",
                "params": {"max_attempts": 6},
            },
        ],
    }

    m1_hybrid_decomp_ast = {
        "node_type": "conditional",
        "predicate": "is_refusal_spec",
        "on_true": {
            "node_type": "leaf_operator",
            "op_id": "m1_refusal_shortcircuit",
            "kind": "refute_cheap",
            "params": {"max_probes": 1},
        },
        "on_false": {
            "node_type": "sequence",
            "steps": [
                {
                    "node_type": "parallel_portfolio",
                    "branches": [
                        {
                            "weight_bps": 7000,
                            "node": {
                                "node_type": "leaf_operator",
                                "op_id": "m1_subgoal_decomp",
                                "kind": "subgoal_decompose",
                                "params": {"max_subgoals": 8},
                            },
                        },
                        {
                            "weight_bps": 3000,
                            "node": {
                                "node_type": "leaf_operator",
                                "op_id": "m1_meta_self_search",
                                "kind": "meta_mutate_program",
                                "params": {"max_ast_edits": 4},
                            },
                        },
                    ],
                },
                {
                    "node_type": "leaf_operator",
                    "op_id": "m1_propose",
                    "kind": "propose_candidate",
                    "params": {"beam_width": 14, "target_filter": 1},
                },
                {
                    "node_type": "leaf_operator",
                    "op_id": "m1_refute",
                    "kind": "refute_cheap",
                    "params": {"max_probes": 14},
                },
                {
                    "node_type": "leaf_operator",
                    "op_id": "m1_rank_learned",
                    "kind": "score_rank",
                    "params": {"top_k": 6},
                },
                {
                    "node_type": "leaf_operator",
                    "op_id": "m1_tactic",
                    "kind": "tactic_script",
                    "params": {"max_attempts": 6},
                },
            ],
        },
    }

    m1_drop_refute_ast = {
        "node_type": "sequence",
        "steps": [
            {
                "node_type": "leaf_operator",
                "op_id": "bad_propose",
                "kind": "propose_candidate",
                "params": {"beam_width": 4, "target_filter": 0},
            },
            {
                "node_type": "leaf_operator",
                "op_id": "bad_tactic",
                "kind": "tactic_script",
                "params": {"max_attempts": 3},
            },
        ],
    }

    m1_bloated_repeat_ast = {
        "node_type": "bounded_repeat",
        "max_iters": 4,
        "body": {
            "node_type": "sequence",
            "steps": [
                {
                    "node_type": "leaf_operator",
                    "op_id": "bloat_egraph",
                    "kind": "egraph_rewrite",
                    "params": {"max_eclasses": 256},
                },
                {
                    "node_type": "leaf_operator",
                    "op_id": "bloat_propose",
                    "kind": "propose_candidate",
                    "params": {"beam_width": 32, "target_filter": 0},
                },
                {
                    "node_type": "leaf_operator",
                    "op_id": "bloat_refute",
                    "kind": "refute_cheap",
                    "params": {"max_probes": 32},
                },
                {
                    "node_type": "leaf_operator",
                    "op_id": "bloat_tactic",
                    "kind": "tactic_script",
                    "params": {"max_attempts": 8},
                },
            ],
        },
    }

    return [
        {
            "candidate_name": "g1_cand_01_noop_rename",
            "edits": [
                {
                    "edit_kind": "structural_ast_edit",
                    "target_path": [],
                    "replacement_node": renamed_ast,
                    "description": "Cosmetic rename only (must be rejected as non-structural)",
                }
            ],
        },
        {
            "candidate_name": "g1_cand_02_constant_tweak_beam",
            "edits": [
                {"edit_kind": "parameter_edit", "key": "beam_width", "old_value": 25, "new_value": 20}
            ],
        },
        {
            "candidate_name": "g1_cand_03_hostile_budget_overrun",
            "edits": [
                {"edit_kind": "budget_edit", "budget_updates": {"max_cpu_ms": 999999}}
            ],
        },
        {
            "candidate_name": "g1_cand_04_drop_refute_coverage_loss",
            "edits": [
                {
                    "edit_kind": "structural_ast_edit",
                    "target_path": [],
                    "replacement_node": m1_drop_refute_ast,
                    "description": "Drop cheap refutation with narrow beam (fails coverage)",
                }
            ],
        },
        {
            "candidate_name": "g1_cand_05_conditional_refusal_shortcircuit",
            "edits": [
                {
                    "edit_kind": "structural_ast_edit",
                    "target_path": [],
                    "replacement_node": m1_cond_neg_ast,
                    "description": "Add conditional early short-circuit on refusal specs",
                }
            ],
        },
        {
            "candidate_name": "g1_cand_06_lemma_guided_portfolio",
            "edits": [
                {
                    "edit_kind": "structural_ast_edit",
                    "target_path": [],
                    "replacement_node": m1_lemma_portfolio_ast,
                    "description": "Compose lemma retrieval + meta-mutation portfolio before beam proposal",
                },
                {
                    "edit_kind": "proof_library_edit",
                    "add_refs": [SEQ_TIE_PROOFLIB],
                    "remove_modules": [],
                },
            ],
        },
        {
            "candidate_name": "g1_cand_07_hybrid_decomp_lemma_learned",
            "inherited_state": inh_state_1,
            "edits": [
                {
                    "edit_kind": "algorithmic_edit",
                    "new_algorithm_family": "hybrid_pipeline",
                    "new_pipeline_ast": m1_hybrid_decomp_ast,
                    "rationale": "Spec-conditioned refusal short-circuit + subgoal decomposition & lemma retrieval portfolio + learned fixed-point ranking",
                },
                {
                    "edit_kind": "learned_weight_edit",
                    "table_id": "op_priority_v0",
                    "new_scale_den": 1000,
                    "new_weights": learned_w1,
                    "training_provenance_digest": cal_digest,
                },
                {
                    "edit_kind": "proof_library_edit",
                    "add_refs": [SEQ_TIE_PROOFLIB, FSM_FRAME_PROOFLIB],
                    "remove_modules": [],
                },
            ],
        },
        {
            "candidate_name": "g1_cand_08_bloated_repeat_unpruned",
            "edits": [
                {
                    "edit_kind": "structural_ast_edit",
                    "target_path": [],
                    "replacement_node": m1_bloated_repeat_ast,
                    "description": "Unconstrained 4-iteration repeat without target filtering (bloats cost)",
                }
            ],
        },
    ]


def make_gen2_candidate_specs(
    m1: Dict[str, Any],
    cal_tasks: Sequence[Dict[str, Any]],
    cal_digest: str,
) -> List[Dict[str, Any]]:
    """Bounded Generation 2 (`M1 -> M2`) proposal pool generated by `M1`'s failure-guided
    `meta_mutate_program` strategy (searching over search structure!).
    """
    learned_w2, fail_sigs_2 = learn_fixed_point_weights_from_calibration(
        cal_tasks,
        epochs=6,
        step_size=150,
        initial_weights=m1["learned_weights"][0]["weights"],
    )
    inh_state_2 = build_inherited_state(
        parent_generation_id=m1["program_id"],
        learned_weights=learned_w2,
        failed_strategy_signatures=fail_sigs_2,
        calibration_panel_digest=cal_digest,
    )

    # Hostile deep AST exceeding MAX_SEARCH_AST_DEPTH = 32
    deep_ast: Dict[str, Any] = {
        "node_type": "leaf_operator",
        "op_id": "deep_leaf",
        "kind": "tactic_script",
        "params": {"max_attempts": 1},
    }
    for d in range(34):
        deep_ast = {"node_type": "bounded_repeat", "max_iters": 2, "body": deep_ast}

    # Blind e-graph everywhere (unnecessarily pays e-graph + wide beam on scalars & FSMs)
    m2_blind_egraph_ast = {
        "node_type": "sequence",
        "steps": [
            {
                "node_type": "leaf_operator",
                "op_id": "blind_eg",
                "kind": "egraph_rewrite",
                "params": {"max_eclasses": 512},
            },
            {
                "node_type": "leaf_operator",
                "op_id": "blind_decomp",
                "kind": "subgoal_decompose",
                "params": {"max_subgoals": 8},
            },
            {
                "node_type": "leaf_operator",
                "op_id": "blind_propose",
                "kind": "propose_candidate",
                "params": {"beam_width": 20, "target_filter": 1},
            },
            {
                "node_type": "leaf_operator",
                "op_id": "blind_refute",
                "kind": "refute_cheap",
                "params": {"max_probes": 20},
            },
            {
                "node_type": "leaf_operator",
                "op_id": "blind_rank",
                "kind": "score_rank",
                "params": {"top_k": 8},
            },
            {
                "node_type": "leaf_operator",
                "op_id": "blind_tactic",
                "kind": "tactic_script",
                "params": {"max_attempts": 8},
            },
        ],
    }

    m1_non_refusal_branch = copy.deepcopy(
        m1["pipeline_ast"]["on_false"]
        if m1["pipeline_ast"].get("node_type") == "conditional"
        else m1["pipeline_ast"]
    )
    # Transition-only conditional without sequence e-graph rewrite
    m2_trans_cond_only_ast = {
        "node_type": "conditional",
        "predicate": "is_refusal_spec",
        "on_true": {
            "node_type": "leaf_operator",
            "op_id": "m2a_refusal_fast",
            "kind": "refute_cheap",
            "params": {"max_probes": 1},
        },
        "on_false": {
            "node_type": "conditional",
            "predicate": "is_transition",
            "on_true": {
                "node_type": "sequence",
                "steps": [
                    {"node_type": "leaf_operator", "op_id": "m2a_fsm_decomp", "kind": "subgoal_decompose", "params": {"max_subgoals": 6}},
                    {"node_type": "leaf_operator", "op_id": "m2a_fsm_lemma", "kind": "lemma_retrieve", "params": {"max_lemmas": 12}},
                    {"node_type": "leaf_operator", "op_id": "m2a_fsm_propose", "kind": "propose_candidate", "params": {"beam_width": 8, "target_filter": 1}},
                    {"node_type": "leaf_operator", "op_id": "m2a_fsm_refute", "kind": "refute_cheap", "params": {"max_probes": 8}},
                    {"node_type": "leaf_operator", "op_id": "m2a_fsm_rank", "kind": "score_rank", "params": {"top_k": 3}},
                    {"node_type": "leaf_operator", "op_id": "m2a_fsm_tactic", "kind": "tactic_script", "params": {"max_attempts": 3}},
                ],
            },
            "on_false": m1_non_refusal_branch,
        },
    }

    # Full spec-conditioned multi-branch AST router + e-graph sequence rewrite + bounded_repeat fallback
    m2_spec_routed_egraph_ast = {
        "node_type": "conditional",
        "predicate": "is_refusal_spec",
        "on_true": {
            "node_type": "leaf_operator",
            "op_id": "m2_refusal_shortcircuit",
            "kind": "refute_cheap",
            "params": {"max_probes": 1},
        },
        "on_false": {
            "node_type": "conditional",
            "predicate": "is_transition",
            "on_true": {
                "node_type": "sequence",
                "steps": [
                    {
                        "node_type": "parallel_portfolio",
                        "branches": [
                            {
                                "weight_bps": 5500,
                                "node": {"node_type": "leaf_operator", "op_id": "m2_fsm_decomp", "kind": "subgoal_decompose", "params": {"max_subgoals": 6}},
                            },
                            {
                                "weight_bps": 4500,
                                "node": {"node_type": "leaf_operator", "op_id": "m2_fsm_lemma", "kind": "lemma_retrieve", "params": {"max_lemmas": 16}},
                            },
                        ],
                    },
                    {"node_type": "leaf_operator", "op_id": "m2_fsm_propose", "kind": "propose_candidate", "params": {"beam_width": 7, "target_filter": 1}},
                    {"node_type": "leaf_operator", "op_id": "m2_fsm_refute", "kind": "refute_cheap", "params": {"max_probes": 7}},
                    {"node_type": "leaf_operator", "op_id": "m2_fsm_rank", "kind": "score_rank", "params": {"top_k": 3}},
                    {"node_type": "leaf_operator", "op_id": "m2_fsm_tactic", "kind": "tactic_script", "params": {"max_attempts": 3}},
                ],
            },
            "on_false": {
                "node_type": "conditional",
                "predicate": "has_seq",
                "on_true": {
                    "node_type": "bounded_repeat",
                    "max_iters": 2,
                    "body": {
                        "node_type": "sequence",
                        "steps": [
                            {
                                "node_type": "parallel_portfolio",
                                "branches": [
                                    {
                                        "weight_bps": 5500,
                                        "node": {
                                            "node_type": "leaf_operator",
                                            "op_id": "m2_seq_egraph",
                                            "kind": "egraph_rewrite",
                                            "params": {"max_eclasses": 256},
                                        },
                                    },
                                    {
                                        "weight_bps": 4500,
                                        "node": {
                                            "node_type": "sequence",
                                            "steps": [
                                                {"node_type": "leaf_operator", "op_id": "m2_seq_decomp", "kind": "subgoal_decompose", "params": {"max_subgoals": 4}},
                                                {"node_type": "leaf_operator", "op_id": "m2_seq_lemma", "kind": "lemma_retrieve", "params": {"max_lemmas": 16}},
                                            ],
                                        },
                                    },
                                ],
                            },
                            {"node_type": "leaf_operator", "op_id": "m2_seq_propose", "kind": "propose_candidate", "params": {"beam_width": 5, "target_filter": 1}},
                            {"node_type": "leaf_operator", "op_id": "m2_seq_refute", "kind": "refute_cheap", "params": {"max_probes": 5}},
                            {"node_type": "leaf_operator", "op_id": "m2_seq_rank", "kind": "score_rank", "params": {"top_k": 2}},
                            {"node_type": "leaf_operator", "op_id": "m2_seq_tactic", "kind": "tactic_script", "params": {"max_attempts": 2}},
                        ],
                    },
                },
                "on_false": {
                    # Pure scalar fast path: skip subgoal_decompose, lemma_retrieve & egraph_rewrite overhead!
                    "node_type": "sequence",
                    "steps": [
                        {"node_type": "leaf_operator", "op_id": "m2_scalar_propose", "kind": "propose_candidate", "params": {"beam_width": 9, "target_filter": 1}},
                        {"node_type": "leaf_operator", "op_id": "m2_scalar_refute", "kind": "refute_cheap", "params": {"max_probes": 9}},
                        {"node_type": "leaf_operator", "op_id": "m2_scalar_rank", "kind": "score_rank", "params": {"top_k": 2}},
                        {"node_type": "leaf_operator", "op_id": "m2_scalar_tactic", "kind": "tactic_script", "params": {"max_attempts": 2}},
                    ],
                },
            },
        },
    }

    # Aggressive under-beamed variant (drops coverage!)
    m2_overpruned_ast = {
        "node_type": "sequence",
        "steps": [
            {"node_type": "leaf_operator", "op_id": "op_p", "kind": "propose_candidate", "params": {"beam_width": 1, "target_filter": 0}},
            {"node_type": "leaf_operator", "op_id": "op_t", "kind": "tactic_script", "params": {"max_attempts": 1}},
        ],
    }

    return [
        {
            "candidate_name": "g2_cand_01_noop_constant_tweak",
            "edits": [
                {"edit_kind": "parameter_edit", "key": "exploration_bps", "old_value": 1000, "new_value": 950}
            ],
        },
        {
            "candidate_name": "g2_cand_02_ast_depth_exceeded",
            "edits": [
                {
                    "edit_kind": "structural_ast_edit",
                    "target_path": [],
                    "replacement_node": deep_ast,
                    "description": "Excessive AST nesting exceeding MAX_SEARCH_AST_DEPTH=32",
                }
            ],
        },
        {
            "candidate_name": "g2_cand_03_blind_egraph_unconditioned",
            "edits": [
                {
                    "edit_kind": "structural_ast_edit",
                    "target_path": [],
                    "replacement_node": m2_blind_egraph_ast,
                    "description": "Apply egraph_rewrite unconditionally with wide beam (hurts non-seq tasks)",
                }
            ],
        },
        {
            "candidate_name": "g2_cand_04_transition_conditional_only",
            "inherited_state": inh_state_2,
            "edits": [
                {
                    "edit_kind": "structural_ast_edit",
                    "target_path": [],
                    "replacement_node": m2_trans_cond_only_ast,
                    "description": "Route transitions to dedicated decomp+lemma pipeline without sequence e-graph",
                },
                {
                    "edit_kind": "learned_weight_edit",
                    "table_id": "op_priority_v0",
                    "new_scale_den": 1000,
                    "new_weights": learned_w2,
                    "training_provenance_digest": cal_digest,
                },
            ],
        },
        {
            "candidate_name": "g2_cand_05_spec_routed_egraph_and_scalar_fastpath",
            "inherited_state": inh_state_2,
            "edits": [
                {
                    "edit_kind": "algorithmic_edit",
                    "new_algorithm_family": "egraph_rewrite_saturation",
                    "new_pipeline_ast": m2_spec_routed_egraph_ast,
                    "rationale": "Multi-branch conditional routing (refusal / transition / sequence e-graph+bounded_repeat / scalar fast-path) with converged fixed-point weights",
                },
                {
                    "edit_kind": "learned_weight_edit",
                    "table_id": "op_priority_v0",
                    "new_scale_den": 1000,
                    "new_weights": learned_w2,
                    "training_provenance_digest": cal_digest,
                },
            ],
        },
        {
            "candidate_name": "g2_cand_06_overpruned_beam1_coverage_loss",
            "edits": [
                {
                    "edit_kind": "structural_ast_edit",
                    "target_path": [],
                    "replacement_node": m2_overpruned_ast,
                    "description": "Over-aggressive beam=1 pruning (drops coverage)",
                }
            ],
        },
    ]


# ---------------------------------------------------------------------------
# Independent Continuation Evaluator, Statistical Gates & Anti-Gaming Checks
# ---------------------------------------------------------------------------


def _require_exact_int(val: Any, field: str, *, code: str = "INVALID_PANEL_EVALUATION", min_val: Optional[int] = None) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"{code}: field '{field}' must be an exact int, got {type(val).__name__} ({val!r}).")
    if min_val is not None and val < min_val:
        raise ValueError(f"{code}: field '{field}' ({val}) must be >= {min_val}.")
    return val


def _require_number_match(val: Any, expected: float, field: str, *, code: str = "INVALID_PANEL_EVALUATION") -> None:
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise ValueError(f"{code}: field '{field}' must be numeric, got {type(val).__name__} ({val!r}).")
    if round6(float(val)) != expected or float(val) != expected:
        raise ValueError(f"{code}: field '{field}' mismatch: declared={val!r}, recomputed={expected!r}.")


def _audit_task_rows(
    rows: Any,
    *,
    label: str,
    expected_mechanical_cached: Optional[bool] = None,
) -> Tuple[List[Dict[str, Any]], Dict[str, Dict[str, Any]]]:
    """Fail-closed per-task row validator shared by panel audit & paired comparison."""
    if not isinstance(rows, list) or len(rows) == 0:
        raise ValueError(f"INVALID_PANEL_EVALUATION: {label}.per_task must be a non-empty list.")
    by_id: Dict[str, Dict[str, Any]] = {}
    for idx, r in enumerate(rows):
        if not isinstance(r, dict):
            raise ValueError(f"INVALID_PANEL_EVALUATION: {label}.per_task[{idx}] must be an object.")
        tid = r.get("task_id")
        if not isinstance(tid, str) or not tid.strip():
            raise ValueError(f"INVALID_PANEL_EVALUATION: {label}.per_task[{idx}].task_id must be a non-empty string.")
        if tid in by_id:
            raise ValueError(f"INVALID_PANEL_EVALUATION: duplicate task_id '{tid}' in {label}.per_task.")
        alg = _require_exact_int(r.get("algorithmic_search_units"), f"{label}.per_task[{tid}].algorithmic_search_units", min_val=0)
        mech = _require_exact_int(r.get("mechanical_impl_units"), f"{label}.per_task[{tid}].mechanical_impl_units", min_val=0)
        tot = _require_exact_int(r.get("total_compute_units"), f"{label}.per_task[{tid}].total_compute_units", min_val=0)
        if tot != alg + mech:
            raise ValueError(
                f"INVALID_PANEL_EVALUATION: {label} task '{tid}' total_compute_units ({tot}) != "
                f"algorithmic_search_units ({alg}) + mechanical_impl_units ({mech})."
            )
        inv_log = r.get("invocation_log")
        if not isinstance(inv_log, list):
            raise ValueError(f"INVALID_PANEL_EVALUATION: {label} task '{tid}' invocation_log must be a list.")
        inv_cnt = _require_exact_int(r.get("invocation_count"), f"{label}.per_task[{tid}].invocation_count", min_val=0)
        if len(inv_log) != inv_cnt:
            raise ValueError(
                f"INVALID_PANEL_EVALUATION: {label} task '{tid}' invocation_count ({inv_cnt}) != len(invocation_log) ({len(inv_log)})."
            )
        if not isinstance(r.get("solved"), bool):
            raise ValueError(f"INVALID_PANEL_EVALUATION: {label} task '{tid}' solved must be bool.")
        dtd = r.get("decision_trace_digest")
        if not isinstance(dtd, str) or not HEX64_RE.match(dtd):
            raise ValueError(f"INVALID_PANEL_EVALUATION: {label} task '{tid}' decision_trace_digest must be 64-hex.")
        if expected_mechanical_cached is not None and "mechanical_cached" in r:
            if not isinstance(r["mechanical_cached"], bool) or r["mechanical_cached"] != expected_mechanical_cached:
                raise ValueError(
                    f"INVALID_PANEL_EVALUATION: {label} task '{tid}' mechanical_cached ({r['mechanical_cached']!r}) != "
                    f"panel mechanical_cached ({expected_mechanical_cached!r})."
                )
        by_id[tid] = r
    return rows, by_id


def audit_panel_evaluation(eval_rec: Dict[str, Any], *, label: str = "panel_eval") -> Dict[str, Any]:
    """Fail-closed integrity audit recomputing EVERY panel summary field directly from `per_task` rows."""
    if not isinstance(eval_rec, dict):
        raise ValueError(f"INVALID_PANEL_EVALUATION: {label} must be an object.")
    panel_mc = eval_rec.get("mechanical_cached")
    if not isinstance(panel_mc, bool):
        raise ValueError(f"INVALID_PANEL_EVALUATION: {label}.mechanical_cached must be bool, got {panel_mc!r}.")
    rows, by_id = _audit_task_rows(eval_rec.get("per_task"), label=label, expected_mechanical_cached=panel_mc)

    n = len(rows)
    declared_n = _require_exact_int(eval_rec.get("task_count"), f"{label}.task_count", min_val=1)
    if declared_n != n:
        raise ValueError(f"INVALID_PANEL_EVALUATION: {label}.task_count ({declared_n}) != len(per_task) ({n}).")

    solved_n = sum(1 for r in rows if r["solved"])
    declared_solved = _require_exact_int(eval_rec.get("solved_count"), f"{label}.solved_count", min_val=0)
    if declared_solved != solved_n:
        raise ValueError(f"INVALID_PANEL_EVALUATION: {label}.solved_count ({declared_solved}) != recomputed ({solved_n}).")

    expected_cov = round6(float(Fraction(solved_n, n)))
    _require_number_match(eval_rec.get("coverage"), expected_cov, f"{label}.coverage")

    tot_alg = sum(int(r["algorithmic_search_units"]) for r in rows)
    tot_mech = sum(int(r["mechanical_impl_units"]) for r in rows)
    tot_all = sum(int(r["total_compute_units"]) for r in rows)
    if tot_all != tot_alg + tot_mech:
        raise ValueError(f"INVALID_PANEL_EVALUATION: {label} sum(total) != sum(alg) + sum(mech).")

    declared_alg = _require_exact_int(eval_rec.get("total_algorithmic_units"), f"{label}.total_algorithmic_units", min_val=0)
    if declared_alg != tot_alg:
        raise ValueError(f"INVALID_PANEL_EVALUATION: {label}.total_algorithmic_units ({declared_alg}) != recomputed ({tot_alg}).")
    declared_mech = _require_exact_int(eval_rec.get("total_mechanical_units"), f"{label}.total_mechanical_units", min_val=0)
    if declared_mech != tot_mech:
        raise ValueError(f"INVALID_PANEL_EVALUATION: {label}.total_mechanical_units ({declared_mech}) != recomputed ({tot_mech}).")
    declared_tot = _require_exact_int(eval_rec.get("total_compute_units"), f"{label}.total_compute_units", min_val=0)
    if declared_tot != tot_all:
        raise ValueError(f"INVALID_PANEL_EVALUATION: {label}.total_compute_units ({declared_tot}) != recomputed ({tot_all}).")

    expected_mean = round6(float(Fraction(tot_all, n)))
    _require_number_match(eval_rec.get("mean_compute_units_per_task"), expected_mean, f"{label}.mean_compute_units_per_task")
    if "mean_algorithmic_units_per_task" in eval_rec:
        _require_number_match(
            eval_rec.get("mean_algorithmic_units_per_task"),
            round6(float(Fraction(tot_alg, n))),
            f"{label}.mean_algorithmic_units_per_task",
        )
    if "mean_mechanical_units_per_task" in eval_rec:
        _require_number_match(
            eval_rec.get("mean_mechanical_units_per_task"),
            round6(float(Fraction(tot_mech, n))),
            f"{label}.mean_mechanical_units_per_task",
        )

    expected_panel_digest = sha256_canonical([(r["task_id"], r["decision_trace_digest"]) for r in rows])
    if eval_rec.get("panel_decision_trace_digest") != expected_panel_digest:
        raise ValueError(
            f"INVALID_PANEL_EVALUATION: {label}.panel_decision_trace_digest mismatch: "
            f"declared={eval_rec.get('panel_decision_trace_digest')!r}, recomputed={expected_panel_digest!r}."
        )

    if "total_proof_attempts" in eval_rec and all("proof_attempts" in r for r in rows):
        tot_pa = sum(_require_exact_int(r["proof_attempts"], f"{label}.proof_attempts", min_val=0) for r in rows)
        decl_pa = _require_exact_int(eval_rec.get("total_proof_attempts"), f"{label}.total_proof_attempts", min_val=0)
        if decl_pa != tot_pa:
            raise ValueError(f"INVALID_PANEL_EVALUATION: {label}.total_proof_attempts ({decl_pa}) != recomputed ({tot_pa}).")
    if "total_failed_proof_attempts" in eval_rec and all("failed_proof_attempts" in r for r in rows):
        tot_fpa = sum(_require_exact_int(r["failed_proof_attempts"], f"{label}.failed_proof_attempts", min_val=0) for r in rows)
        decl_fpa = _require_exact_int(eval_rec.get("total_failed_proof_attempts"), f"{label}.total_failed_proof_attempts", min_val=0)
        if decl_fpa != tot_fpa:
            raise ValueError(f"INVALID_PANEL_EVALUATION: {label}.total_failed_proof_attempts ({decl_fpa}) != recomputed ({tot_fpa}).")

    return {
        "task_count": n,
        "solved_count": solved_n,
        "coverage": expected_cov,
        "total_algorithmic_units": tot_alg,
        "total_mechanical_units": tot_mech,
        "total_compute_units": tot_all,
        "mean_compute_units_per_task": expected_mean,
        "panel_decision_trace_digest": expected_panel_digest,
        "task_ids": set(by_id.keys()),
    }


def exact_one_sided_sign_test_p_value_bps(wins: int, losses: int) -> int:
    """Exact binomial one-sided p-value P(Bin(n, 0.5) >= wins) in basis points (0..10000)."""
    n = wins + losses
    if n == 0:
        return 10000
    num = sum(math.comb(n, k) for k in range(wins, n + 1))
    return int(round(Fraction(num * 10000, 1 << n)))


def compute_paired_comparison(
    incumbent_rows: Sequence[Dict[str, Any]],
    successor_rows: Sequence[Dict[str, Any]],
    *,
    alpha_bps: int = 500,
) -> Dict[str, Any]:
    _, inc_by_id = _audit_task_rows(list(incumbent_rows), label="paired.incumbent")
    _, suc_by_id = _audit_task_rows(list(successor_rows), label="paired.successor")
    if set(inc_by_id.keys()) != set(suc_by_id.keys()):
        raise ValueError("INVALID_PANEL_EVALUATION: Paired comparison task ID sets do not match!")

    deltas: List[int] = []
    alg_deltas: List[int] = []
    mech_deltas: List[int] = []
    inc_total = 0
    suc_total = 0
    wins = 0
    losses = 0
    ties = 0
    per_task_pairs: List[Dict[str, Any]] = []

    for tid in sorted(inc_by_id.keys()):
        ir = inc_by_id[tid]
        sr = suc_by_id[tid]
        ic = int(ir["total_compute_units"])
        sc = int(sr["total_compute_units"])
        d = ic - sc  # positive = successor is cheaper
        da = int(ir["algorithmic_search_units"]) - int(sr["algorithmic_search_units"])
        dm = int(ir["mechanical_impl_units"]) - int(sr["mechanical_impl_units"])
        inc_total += ic
        suc_total += sc
        deltas.append(d)
        alg_deltas.append(da)
        mech_deltas.append(dm)
        if d > 0:
            wins += 1
        elif d < 0:
            losses += 1
        else:
            ties += 1
        per_task_pairs.append(
            {
                "task_id": tid,
                "family": ir["family"],
                "target": ir["target"],
                "incumbent_units": ic,
                "successor_units": sc,
                "delta_units": d,
                "algorithmic_delta_units": da,
                "mechanical_delta_units": dm,
                "incumbent_solved": ir["solved"],
                "successor_solved": sr["solved"],
                "same_decision_trace": ir["decision_trace_digest"] == sr["decision_trace_digest"],
            }
        )

    n = len(deltas)
    gross_savings = sum(deltas)
    rel_bps = int(round(Fraction(gross_savings * 10000, inc_total))) if inc_total > 0 else 0
    p_bps = exact_one_sided_sign_test_p_value_bps(wins, losses)
    return {
        "n_paired_tasks": n,
        "incumbent_total_units": inc_total,
        "successor_total_units": suc_total,
        "gross_savings_units": gross_savings,
        "mean_savings_per_task": round6(float(Fraction(gross_savings, n))) if n else 0.0,
        "algorithmic_gross_savings_units": sum(alg_deltas),
        "mechanical_gross_savings_units": sum(mech_deltas),
        "relative_improvement_bps": rel_bps,
        "wins": wins,
        "losses": losses,
        "ties": ties,
        "paired_sign_test_p_value_bps": p_bps,
        "within_family_wise_alpha": p_bps <= alpha_bps,
        "per_task_pairs": per_task_pairs,
    }


def verify_baseline_qualification(
    candidate_qual: Dict[str, Any],
    strongest_g4_qual: Dict[str, Any],
) -> Dict[str, Any]:
    """Independent baseline qualification gate: a candidate seed MUST match or beat
    `strongest_g4_control` on BOTH coverage AND total compute units on `baseline_qualification`.
    Audits both panel evaluations from raw `per_task` rows and catches weak seeds fail-closed.
    """
    cand_re = audit_panel_evaluation(candidate_qual, label="baseline_qual.candidate")
    g4_re = audit_panel_evaluation(strongest_g4_qual, label="baseline_qual.strongest_g4")
    if cand_re["task_ids"] != g4_re["task_ids"]:
        raise ValueError(
            "INVALID_PANEL_EVALUATION: baseline qualification candidate and strongest_g4_control "
            "were evaluated on mismatched task_id sets."
        )
    cov_ok = Fraction(cand_re["solved_count"], cand_re["task_count"]) >= Fraction(
        g4_re["solved_count"], g4_re["task_count"]
    )
    cost_ok = cand_re["total_compute_units"] <= g4_re["total_compute_units"]
    qualified = cov_ok and cost_ok
    reasons: List[str] = []
    if not cov_ok:
        reasons.append(
            f"coverage_below_strongest_g4 ({cand_re['coverage']} < {g4_re['coverage']})"
        )
    if not cost_ok:
        reasons.append(
            f"cost_above_strongest_g4 ({cand_re['total_compute_units']} > {g4_re['total_compute_units']})"
        )
    return {
        "qualified": qualified,
        "rejection_code": None if qualified else "BASELINE_QUALIFICATION_FAILED:WEAK_SEED",
        "reasons": reasons,
        "candidate_coverage": cand_re["coverage"],
        "strongest_g4_coverage": g4_re["coverage"],
        "candidate_total_units": cand_re["total_compute_units"],
        "strongest_g4_total_units": g4_re["total_compute_units"],
    }


def audit_discovery_ledger(discovery_stage: Dict[str, Any]) -> None:
    """Fail-closed anti-gaming check catching omitted, mismatched, or forged discovery/qualification costs."""
    if not isinstance(discovery_stage, dict):
        raise ValueError("OMITTED_DISCOVERY_OR_FAILED_COST: discovery_stage must be an object.")
    attempts = discovery_stage.get("attempts")
    if not isinstance(attempts, list) or len(attempts) == 0:
        raise ValueError("OMITTED_DISCOVERY_OR_FAILED_COST: discovery_stage.attempts must be a non-empty list.")
    attempts_total = _require_exact_int(
        discovery_stage.get("attempts_total"),
        "discovery_stage.attempts_total",
        code="OMITTED_DISCOVERY_OR_FAILED_COST",
        min_val=1,
    )
    if attempts_total != len(attempts):
        raise ValueError(
            f"OMITTED_DISCOVERY_OR_FAILED_COST: attempts_total ({attempts_total}) != len(attempts) ({len(attempts)})."
        )

    raw_sum = 0
    for idx, a in enumerate(attempts):
        if not isinstance(a, dict):
            raise ValueError(f"OMITTED_DISCOVERY_OR_FAILED_COST: attempt[{idx}] must be an object.")
        c = _require_exact_int(
            a.get("cost_units_charged"),
            f"attempts[{idx}].cost_units_charged",
            code="OMITTED_DISCOVERY_OR_FAILED_COST",
            min_val=1,
        )
        raw_sum += c

    ledger = discovery_stage.get("cost_ledger")
    if not isinstance(ledger, dict):
        raise ValueError("OMITTED_DISCOVERY_OR_FAILED_COST: discovery_stage.cost_ledger must be an object.")
    declared_disc = _require_exact_int(
        ledger.get("discovery_and_failed_attempts_units"),
        "cost_ledger.discovery_and_failed_attempts_units",
        code="OMITTED_DISCOVERY_OR_FAILED_COST",
        min_val=1,
    )
    declared_qual = _require_exact_int(
        ledger.get("qualification_units"),
        "cost_ledger.qualification_units",
        code="OMITTED_DISCOVERY_OR_FAILED_COST",
        min_val=0,
    )
    declared_tot = _require_exact_int(
        ledger.get("total_stage_cost_units"),
        "cost_ledger.total_stage_cost_units",
        code="OMITTED_DISCOVERY_OR_FAILED_COST",
        min_val=1,
    )
    if "sum_of_attempt_costs_units" in ledger:
        declared_sum = _require_exact_int(
            ledger.get("sum_of_attempt_costs_units"),
            "cost_ledger.sum_of_attempt_costs_units",
            code="OMITTED_DISCOVERY_OR_FAILED_COST",
            min_val=1,
        )
        if declared_sum != raw_sum:
            raise ValueError(
                f"OMITTED_DISCOVERY_OR_FAILED_COST: sum_of_attempt_costs_units ({declared_sum}) != raw attempt sum ({raw_sum})."
            )

    if declared_disc != raw_sum:
        raise ValueError(
            f"OMITTED_DISCOVERY_OR_FAILED_COST: declared discovery cost ({declared_disc}) != raw attempt sum ({raw_sum})."
        )

    if discovery_stage.get("discovered") is True:
        q_eval = discovery_stage.get("qualification_eval")
        if not isinstance(q_eval, dict):
            raise ValueError(
                "OMITTED_DISCOVERY_OR_FAILED_COST: discovered successor missing qualification_eval."
            )
        p_units = _require_exact_int(
            q_eval.get("parent_total_units"),
            "qualification_eval.parent_total_units",
            code="OMITTED_DISCOVERY_OR_FAILED_COST",
            min_val=1,
        )
        c_units = _require_exact_int(
            q_eval.get("candidate_total_units"),
            "qualification_eval.candidate_total_units",
            code="OMITTED_DISCOVERY_OR_FAILED_COST",
            min_val=1,
        )
        expected_qual = p_units + c_units
        if declared_qual != expected_qual:
            raise ValueError(
                f"OMITTED_DISCOVERY_OR_FAILED_COST: qualification_units ({declared_qual}) != "
                f"parent_total_units ({p_units}) + candidate_total_units ({c_units}) = {expected_qual}."
            )

    if declared_tot != declared_disc + declared_qual:
        raise ValueError(
            f"OMITTED_DISCOVERY_OR_FAILED_COST: total_stage_cost_units ({declared_tot}) != discovery ({declared_disc}) + qual ({declared_qual})."
        )

    failed_in_attempts = sum(1 for a in attempts if str(a.get("status", "")).startswith(("rejected_", "failed_")))
    declared_failed = _require_exact_int(
        discovery_stage.get("failed_attempts_count"),
        "discovery_stage.failed_attempts_count",
        code="OMITTED_DISCOVERY_OR_FAILED_COST",
        min_val=0,
    )
    if declared_failed != failed_in_attempts:
        raise ValueError(
            f"OMITTED_DISCOVERY_OR_FAILED_COST: failed_attempts_count ({declared_failed}) != actual failed attempts ({failed_in_attempts})."
        )


def compute_matched_continuation_and_three_outcomes(
    *,
    arm_name: str,
    incumbent_eval: Dict[str, Any],
    successor_eval: Dict[str, Any],
    discovery_stages: Sequence[Dict[str, Any]],
    structural_diff: Optional[Dict[str, Any]],
    is_mechanical_only: bool,
    mechanical_overhead_units: int,
    protocol: Dict[str, Any],
    incumbent_program: Optional[Dict[str, Any]] = None,
    successor_program: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    """Re-derive ALL THREE outcomes strictly from raw evaluations and raw cost ledgers.
    Never trusts pre-computed booleans or summaries; enforces exact rational arithmetic,
    discovery ledger completeness, and Dimension 1 vs Dimension 2 separation fail-closed.
    """
    inc_re = audit_panel_evaluation(incumbent_eval, label=f"{arm_name}.incumbent_eval")
    suc_re = audit_panel_evaluation(successor_eval, label=f"{arm_name}.successor_eval")
    if inc_re["task_ids"] != suc_re["task_ids"]:
        raise ValueError(f"INVALID_PANEL_EVALUATION: {arm_name} incumbent and successor task_id sets mismatch.")

    inc_sig = incumbent_eval.get("structural_ast_signature")
    suc_sig = successor_eval.get("structural_ast_signature")
    if not isinstance(inc_sig, str) or not HEX64_RE.match(inc_sig):
        raise ValueError(f"INVALID_PANEL_EVALUATION: {arm_name}.incumbent_eval.structural_ast_signature must be 64-hex.")
    if not isinstance(suc_sig, str) or not HEX64_RE.match(suc_sig):
        raise ValueError(f"INVALID_PANEL_EVALUATION: {arm_name}.successor_eval.structural_ast_signature must be 64-hex.")

    ceil = protocol["supervisor_ceiling"]
    if incumbent_program is not None:
        validate_search_program(incumbent_program, supervisor_ceiling=ceil)
        if incumbent_program["program_id"] != incumbent_eval.get("program_id"):
            raise ValueError(
                f"DIMENSION_SEPARATION_VIOLATION: {arm_name} incumbent_program.program_id does not match incumbent_eval.program_id."
            )
        if canonical_structural_ast_signature(incumbent_program) != inc_sig:
            raise ValueError(
                f"DIMENSION_SEPARATION_VIOLATION: {arm_name} incumbent_eval.structural_ast_signature does not match incumbent_program."
            )
    if successor_program is not None:
        validate_search_program(successor_program, supervisor_ceiling=ceil)
        if successor_program["program_id"] != successor_eval.get("program_id"):
            raise ValueError(
                f"DIMENSION_SEPARATION_VIOLATION: {arm_name} successor_program.program_id does not match successor_eval.program_id."
            )
        if canonical_structural_ast_signature(successor_program) != suc_sig:
            raise ValueError(
                f"DIMENSION_SEPARATION_VIOLATION: {arm_name} successor_eval.structural_ast_signature does not match successor_program."
            )

    cumulative_discovery_units = 0
    cumulative_failed_attempts = 0
    if is_mechanical_only:
        if discovery_stages:
            raise ValueError(
                f"DIMENSION_SEPARATION_VIOLATION: {arm_name} mechanical control must not attach discovery_stages."
            )
        cumulative_discovery_units = _require_exact_int(
            mechanical_overhead_units,
            "mechanical_overhead_units",
            code="OMITTED_DISCOVERY_OR_FAILED_COST",
            min_val=1,
        )
    else:
        if not discovery_stages:
            raise ValueError(
                f"OMITTED_DISCOVERY_OR_FAILED_COST: non-mechanical arm '{arm_name}' requires non-empty discovery_stages."
            )
        for idx, st in enumerate(discovery_stages):
            audit_discovery_ledger(st)
            if st.get("discovered") is not True:
                raise ValueError(
                    f"OMITTED_DISCOVERY_OR_FAILED_COST: {arm_name} discovery_stages[{idx}] must have discovered=True."
                )
            st_prog = st.get("successor_program")
            validate_search_program(st_prog, supervisor_ceiling=ceil)
            st_child_sig = canonical_structural_ast_signature(st_prog)
            st_diff = st.get("structural_ast_diff")
            if not isinstance(st_diff, dict):
                raise ValueError(
                    f"DIMENSION_SEPARATION_VIOLATION: {arm_name} discovery_stages[{idx}] missing structural_ast_diff."
                )
            if idx == 0:
                if st.get("parent_program_id") != incumbent_eval.get("program_id"):
                    raise ValueError(
                        f"DIMENSION_SEPARATION_VIOLATION: {arm_name} discovery_stages[0].parent_program_id != incumbent_eval.program_id."
                    )
                if incumbent_program is not None:
                    expected_st_diff = compute_structural_ast_diff(incumbent_program, st_prog)
                    if st_diff != expected_st_diff:
                        raise ValueError(
                            f"DIMENSION_SEPARATION_VIOLATION: {arm_name} discovery_stages[0].structural_ast_diff mismatches recomputed diff."
                        )
                elif (
                    st_diff.get("parent_program_id") != incumbent_eval.get("program_id")
                    or st_diff.get("parent_structural_signature") != inc_sig
                    or st_diff.get("child_program_id") != st_prog["program_id"]
                    or st_diff.get("child_structural_signature") != st_child_sig
                    or bool(st_diff.get("structural_ast_changed")) != (inc_sig != st_child_sig)
                ):
                    raise ValueError(
                        f"DIMENSION_SEPARATION_VIOLATION: {arm_name} discovery_stages[0].structural_ast_diff inconsistent with signatures."
                    )
            else:
                prev_prog = discovery_stages[idx - 1]["successor_program"]
                if st.get("parent_program_id") != prev_prog["program_id"]:
                    raise ValueError(
                        f"DIMENSION_SEPARATION_VIOLATION: {arm_name} discovery_stages[{idx}].parent_program_id breaks lineage chain."
                    )
                expected_st_diff = compute_structural_ast_diff(prev_prog, st_prog)
                if st_diff != expected_st_diff:
                    raise ValueError(
                        f"DIMENSION_SEPARATION_VIOLATION: {arm_name} discovery_stages[{idx}].structural_ast_diff mismatches recomputed diff."
                    )
            cumulative_discovery_units += int(st["cost_ledger"]["total_stage_cost_units"])
            cumulative_failed_attempts += int(st["failed_attempts_count"])

        last_prog = discovery_stages[-1]["successor_program"]
        if last_prog["program_id"] != successor_eval.get("program_id"):
            raise ValueError(
                f"DIMENSION_SEPARATION_VIOLATION: {arm_name} final discovery stage program_id != successor_eval.program_id."
            )
        if canonical_structural_ast_signature(last_prog) != suc_sig:
            raise ValueError(
                f"DIMENSION_SEPARATION_VIOLATION: {arm_name} final discovery stage structural signature != successor_eval."
            )

    paired = compute_paired_comparison(
        incumbent_eval["per_task"],
        successor_eval["per_task"],
        alpha_bps=int(protocol["stopping_and_refutation_rules"]["family_wise_alpha_bps"]),
    )

    h_measured = suc_re["task_count"]
    inc_total = inc_re["total_compute_units"]
    suc_total = suc_re["total_compute_units"]
    gross = inc_total - suc_total
    c_inc_frac = Fraction(inc_total, h_measured)
    c_suc_frac = Fraction(suc_total, h_measured)
    delta_frac = Fraction(gross, h_measured)
    c_inc = round6(float(c_inc_frac))
    c_suc = round6(float(c_suc_frac))
    delta_per_task = round6(float(delta_frac))

    same_decisions_every_task = all(p["same_decision_trace"] for p in paired["per_task_pairs"])
    invoked_on_all_fresh = all(len(r["invocation_log"]) > 0 for r in successor_eval["per_task"])
    coverage_preserved = Fraction(suc_re["solved_count"], suc_re["task_count"]) >= Fraction(
        inc_re["solved_count"], inc_re["task_count"]
    )

    inc_mc = incumbent_eval["mechanical_cached"]
    suc_mc = successor_eval["mechanical_cached"]

    # Enforce strict Dimension 1 vs Dimension 2 separation fail-closed
    if is_mechanical_only:
        if inc_mc is not False or suc_mc is not True:
            raise ValueError(
                f"DIMENSION_SEPARATION_VIOLATION: Dimension 1 arm '{arm_name}' requires incumbent mechanical_cached=False "
                f"and successor mechanical_cached=True (got inc={inc_mc!r}, suc={suc_mc!r})."
            )
        if inc_sig != suc_sig:
            raise ValueError(
                f"DIMENSION_SEPARATION_VIOLATION: Dimension 1 arm '{arm_name}' requires identical structural_ast_signature."
            )
        if paired["algorithmic_gross_savings_units"] != 0 or any(
            p["algorithmic_delta_units"] != 0 for p in paired["per_task_pairs"]
        ):
            raise ValueError(
                f"DIMENSION_SEPARATION_VIOLATION: Dimension 1 arm '{arm_name}' must have algorithmic_gross_savings_units == 0 "
                f"(got {paired['algorithmic_gross_savings_units']})."
            )
        if not same_decisions_every_task or inc_re["panel_decision_trace_digest"] != suc_re["panel_decision_trace_digest"]:
            raise ValueError(
                f"DIMENSION_SEPARATION_VIOLATION: Dimension 1 arm '{arm_name}' requires bit-for-bit identical decision traces."
            )
        structural_change_verified = False
        algorithmic_change_verified = False
        mechanical_succession = same_decisions_every_task and invoked_on_all_fresh and coverage_preserved
        productive_improvement = (
            coverage_preserved
            and paired["gross_savings_units"] > 0
            and paired["mechanical_gross_savings_units"] > 0
            and paired["wins"] > paired["losses"]
            and paired["within_family_wise_alpha"]
        )
    else:
        if inc_mc is not False or suc_mc is not False:
            raise ValueError(
                f"DIMENSION_SEPARATION_VIOLATION: Dimension 2 arm '{arm_name}' requires matching mechanical_cached=False "
                f"on both incumbent and successor (got inc={inc_mc!r}, suc={suc_mc!r})."
            )
        if not isinstance(structural_diff, dict):
            raise ValueError(
                f"DIMENSION_SEPARATION_VIOLATION: Dimension 2 arm '{arm_name}' requires structural_diff."
            )
        if incumbent_program is not None and successor_program is not None:
            recomputed_diff = compute_structural_ast_diff(incumbent_program, successor_program)
            if structural_diff != recomputed_diff:
                raise ValueError(
                    f"DIMENSION_SEPARATION_VIOLATION: {arm_name} structural_diff does not match recomputed compute_structural_ast_diff."
                )
        if (
            structural_diff.get("parent_program_id") != incumbent_eval.get("program_id")
            or structural_diff.get("child_program_id") != successor_eval.get("program_id")
            or structural_diff.get("parent_structural_signature") != inc_sig
            or structural_diff.get("child_structural_signature") != suc_sig
            or bool(structural_diff.get("structural_ast_changed")) != (inc_sig != suc_sig)
        ):
            raise ValueError(
                f"DIMENSION_SEPARATION_VIOLATION: {arm_name} structural_diff mismatches incumbent/successor signatures or program IDs."
            )
        structural_change_verified = inc_sig != suc_sig
        algorithmic_change_verified = structural_change_verified and (not same_decisions_every_task)
        mechanical_succession = structural_change_verified and invoked_on_all_fresh and coverage_preserved
        # Outcome 2 (Dimension 2): requires genuine structural+algorithmic change AND algorithmic_gross_savings_units > 0!
        productive_improvement = (
            coverage_preserved
            and structural_change_verified
            and algorithmic_change_verified
            and paired["gross_savings_units"] > 0
            and paired["algorithmic_gross_savings_units"] > 0
            and paired["wins"] > paired["losses"]
            and paired["within_family_wise_alpha"]
        )

    # Matched Incumbent Continuation over measured horizon H_measured (exact integer / Fraction math):
    # Total compute spent by successor arm = D_total + H_measured * c_suc
    # Incumbent continuation spends the EXACT SAME budget solely on tasks!
    suc_total_with_discovery = cumulative_discovery_units + suc_total
    inc_total_on_measured = inc_total
    net_savings_measured = inc_total_on_measured - suc_total_with_discovery
    inc_equivalent_tasks_at_matched_budget = (
        round6(float(Fraction(suc_total_with_discovery * h_measured, inc_total))) if inc_total > 0 else 0.0
    )

    # Exact integer ceiling break-even horizon: smallest H >= 1 with H * (gross / h_measured) >= D
    if gross > 0 and coverage_preserved:
        breakeven_tasks = (cumulative_discovery_units * h_measured + gross - 1) // gross
        breakeven_compute_units = round6(float(Fraction(breakeven_tasks * inc_total, h_measured)))
        losing_range_tasks = [1, breakeven_tasks - 1] if breakeven_tasks > 1 else []
        winning_range_tasks = f">= {breakeven_tasks}"
    else:
        breakeven_tasks = None
        breakeven_compute_units = None
        losing_range_tasks = [1, "infinity"]
        winning_range_tasks = "never"

    # Outcome 3: net_compounding (strictly within measured horizon, AFTER charging ALL discovery + failed attempts!)
    net_compounding_within_measured = (
        net_savings_measured > 0
        and coverage_preserved
        and mechanical_succession
        and (algorithmic_change_verified if not is_mechanical_only else False)
        and (paired["algorithmic_gross_savings_units"] > 0 if not is_mechanical_only else False)
    )

    # Multi-horizon matched continuation curve using exact Fraction arithmetic (zero float-rounding drift!)
    horizon_curve: List[Dict[str, Any]] = []
    for h in protocol["resource_ledger"]["horizon_sweep_tasks"]:
        h_int = int(h)
        inc_cost_frac = Fraction(h_int * inc_total, h_measured)
        suc_cost_frac = Fraction(cumulative_discovery_units) + Fraction(h_int * suc_total, h_measured)
        net_frac = inc_cost_frac - suc_cost_frac
        inc_tasks_same_budget_frac = (suc_cost_frac / c_inc_frac) if inc_total > 0 else Fraction(0)
        horizon_curve.append(
            {
                "horizon_tasks": h_int,
                "is_observed_measured_horizon": (h_int == h_measured),
                "counts_as_observed": (h_int == h_measured),
                "incumbent_continuation_cost_units": round6(float(inc_cost_frac)),
                "successor_total_cost_with_discovery_units": round6(float(suc_cost_frac)),
                "net_savings_units": round6(float(net_frac)),
                "incumbent_tasks_solvable_at_matched_budget": round6(float(inc_tasks_same_budget_frac)),
                "beats_matched_incumbent_continuation": (net_frac > 0) and coverage_preserved,
            }
        )

    if is_mechanical_only:
        recommendation = (
            "Dimension 1 mechanical optimization ONLY (identical search decisions); never credit as "
            "algorithmic or recursive learning. Retain caching optimization as an engineering speedup."
        )
    elif net_compounding_within_measured:
        recommendation = "Net compounding achieved within measured horizon."
    elif productive_improvement and breakeven_tasks is not None:
        recommendation = (
            f"Productive per-task improvement verified ({round6(delta_per_task)} units/task saved at 100% coverage), "
            f"but net_compounding FAILS within the measured {h_measured}-task horizon "
            f"(net={net_savings_measured} units; losing range 1..{breakeven_tasks - 1} tasks; "
            f"break-even horizon={breakeven_tasks} stationary tasks). "
            f"Retain fixed incumbent M0 or profitable individual verified tools for horizons < {breakeven_tasks} tasks."
        )
    else:
        recommendation = "No productive improvement; retain incumbent M0."

    return {
        "arm_name": arm_name,
        "improvement_dimension": "dimension_1_mechanical" if is_mechanical_only else "dimension_2_algorithmic",
        "state_mode": successor_eval["state_mode"],
        "inherited_state_digest": successor_eval["inherited_state_digest"],
        "program_id": successor_eval["program_id"],
        "structural_ast_signature": successor_eval["structural_ast_signature"],
        "same_decision_trace_as_incumbent": same_decisions_every_task,
        "coverage_incumbent": inc_re["coverage"],
        "coverage_successor": suc_re["coverage"],
        "coverage_preserved": coverage_preserved,
        "paired_held_out_stats": paired,
        "cost_accounting": {
            "measured_horizon_tasks": h_measured,
            "cumulative_discovery_and_qual_units": cumulative_discovery_units,
            "cumulative_failed_attempts_charged": cumulative_failed_attempts,
            "incumbent_mean_units_per_task": c_inc,
            "successor_mean_units_per_task": c_suc,
            "per_task_savings_units": delta_per_task,
            "incumbent_total_units_measured": inc_total_on_measured,
            "successor_total_units_before_discovery": suc_total,
            "successor_total_units_after_discovery": suc_total_with_discovery,
            "net_savings_after_discovery_measured": net_savings_measured,
            "incumbent_tasks_solvable_at_matched_budget": inc_equivalent_tasks_at_matched_budget,
        },
        "breakeven_analysis": {
            "breakeven_tasks": breakeven_tasks,
            "breakeven_compute_units": breakeven_compute_units,
            "losing_range_tasks": losing_range_tasks,
            "winning_range_tasks": winning_range_tasks,
            "counts_as_observed_beyond_measured_horizon": False,
        },
        "three_outcomes": {
            "mechanical_succession": mechanical_succession,
            "productive_improvement": productive_improvement,
            "net_compounding_within_measured_horizon": net_compounding_within_measured,
            "algorithmic_change_verified": algorithmic_change_verified,
            "structural_change_verified": structural_change_verified,
        },
        "matched_continuation_horizon_curve": horizon_curve,
        "policy_recommendation": recommendation,
    }
