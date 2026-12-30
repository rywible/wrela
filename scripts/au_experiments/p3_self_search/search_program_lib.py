#!/usr/bin/env python3
"""AU-L1-aligned SearchProgramData representation, canonical hashing, AST diffing,
and fail-closed structural novelty validation for AU-P3 (EXP-3: can search improve search?).

Implements exact bit-for-bit canonical JSON and domain-separated SHA-256 parity with
`tooling/wrela-policy/src/lineage/search_program.rs` (`wrela.au.search_program.v1` and
`wrela.au.learned_weight_table.v1`), strictly float-free integer fixed-point weights,
host-budget ceiling enforcement, and structural AST novelty checks that reject no-op
renames and parameter/constant tweaks.
"""

from __future__ import annotations

import copy
import hashlib
import json
import re
import sys
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

sys.dont_write_bytecode = True

SEARCH_PROGRAM_SCHEMA_VERSION = "wrela.au.search_program.v1"
SEARCH_PROGRAM_HASH_DOMAIN = "wrela.au.search_program.v1"
WEIGHT_TABLE_HASH_DOMAIN = "wrela.au.learned_weight_table.v1"

MAX_SEARCH_AST_DEPTH = 32
MAX_SEARCH_AST_NODES = 256

HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
ZERO_DIGEST = "0" * 64

VALID_BUILTIN_ALGORITHMS: Set[str] = {
    "enumerative_beam",
    "constraint_guided_smt",
    "egraph_rewrite_saturation",
    "evolutionary_map_elites",
    "parallel_mcts",
    "learned_neural_guided",
    "hybrid_pipeline",
}

VALID_BUILTIN_OPERATORS: Set[str] = {
    "propose_candidate",
    "refute_cheap",
    "tactic_script",
    "egraph_rewrite",
    "subgoal_decompose",
    "lemma_retrieve",
    "score_rank",
    "meta_mutate_program",
}


class SearchProgramValidationError(ValueError):
    """Fail-closed validation or structural-edit rejection error."""

    def __init__(self, code: str, message: str, details: Optional[Dict[str, Any]] = None) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message
        self.details = details or {}

    def to_dict(self) -> Dict[str, Any]:
        return {"code": self.code, "message": self.message, "details": self.details}


# ---------------------------------------------------------------------------
# Exact AU-L1 Canonical JSON & Domain-Separated SHA-256
# ---------------------------------------------------------------------------


def canonical_json_bytes(obj: Any) -> bytes:
    """Matches `wrela_admit::json::JsonValue::to_canonical_string`."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def sha256_canonical(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def domain_sha256(domain: str, obj: Any) -> str:
    """Exact parity with `wrela_admit::sha256::Hasher::update_domain` + `update_len_prefixed`."""
    payload = canonical_json_bytes(obj)
    dom_bytes = domain.encode("utf-8")
    h = hashlib.sha256()
    h.update(b"\x00" + len(dom_bytes).to_bytes(8, "big") + dom_bytes)
    h.update(b"\x01" + len(payload).to_bytes(8, "big") + payload)
    return h.hexdigest()


def _assert_exact_int(val: Any, field: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise SearchProgramValidationError(
            "NON_INTEGER_FIELD",
            f"Field '{field}' must be an exact integer (floats/bools forbidden), got {type(val).__name__}.",
            {"field": field},
        )
    return val


def _assert_nonzero_digest(val: Any, field: str) -> str:
    if not isinstance(val, str) or not HEX64_RE.match(val) or val == ZERO_DIGEST:
        raise SearchProgramValidationError(
            "INVALID_DIGEST",
            f"Field '{field}' must be a non-zero 64-hex SHA-256 digest.",
            {"field": field, "value": val},
        )
    return val


# ---------------------------------------------------------------------------
# SearchNode AST Helpers, Bounds, Path Replacement, Structural Signature & Diff
# ---------------------------------------------------------------------------


def ast_node_count(node: Dict[str, Any]) -> int:
    nt = node.get("node_type")
    if nt == "leaf_operator":
        return 1
    if nt == "sequence":
        return 1 + sum(ast_node_count(s) for s in node.get("steps", []))
    if nt == "parallel_portfolio":
        return 1 + sum(ast_node_count(b["node"]) for b in node.get("branches", []))
    if nt == "conditional":
        return 1 + ast_node_count(node["on_true"]) + ast_node_count(node["on_false"])
    if nt == "bounded_repeat":
        return 1 + ast_node_count(node["body"])
    raise SearchProgramValidationError("INVALID_AST_NODE", f"Unknown node_type: {nt!r}")


def ast_max_depth(node: Dict[str, Any]) -> int:
    nt = node.get("node_type")
    if nt == "leaf_operator":
        return 1
    if nt == "sequence":
        steps = node.get("steps", [])
        return 1 + (max((ast_max_depth(s) for s in steps), default=0))
    if nt == "parallel_portfolio":
        branches = node.get("branches", [])
        return 1 + (max((ast_max_depth(b["node"]) for b in branches), default=0))
    if nt == "conditional":
        return 1 + max(ast_max_depth(node["on_true"]), ast_max_depth(node["on_false"]))
    if nt == "bounded_repeat":
        return 1 + ast_max_depth(node["body"])
    raise SearchProgramValidationError("INVALID_AST_NODE", f"Unknown node_type: {nt!r}")


def validate_operator_kind(kind: str) -> None:
    if kind in VALID_BUILTIN_OPERATORS:
        return
    if isinstance(kind, str) and kind.startswith("custom_op:") and kind[len("custom_op:") :].strip():
        return
    raise SearchProgramValidationError("INVALID_OPERATOR_KIND", f"Unknown operator kind '{kind}'.")


def validate_algorithm_family(fam: str) -> None:
    if fam in VALID_BUILTIN_ALGORITHMS:
        return
    if isinstance(fam, str) and fam.startswith("custom:") and fam[len("custom:") :].strip():
        return
    raise SearchProgramValidationError("INVALID_ALGORITHM_FAMILY", f"Unknown algorithm_family '{fam}'.")


def validate_ast_node(node: Dict[str, Any], *, depth: int = 1) -> None:
    if depth > MAX_SEARCH_AST_DEPTH:
        raise SearchProgramValidationError(
            "AST_DEPTH_EXCEEDED",
            f"Search AST depth {depth} exceeds MAX_SEARCH_AST_DEPTH={MAX_SEARCH_AST_DEPTH}.",
            {"depth": depth, "max": MAX_SEARCH_AST_DEPTH},
        )
    if not isinstance(node, dict):
        raise SearchProgramValidationError("INVALID_AST_NODE", "AST node must be an object.")
    nt = node.get("node_type")
    if nt == "leaf_operator":
        op_id = node.get("op_id")
        if not isinstance(op_id, str) or not op_id.strip():
            raise SearchProgramValidationError("INVALID_FIELD", "leaf_operator.op_id must be non-empty.")
        validate_operator_kind(str(node.get("kind", "")))
        params = node.get("params")
        if not isinstance(params, dict):
            raise SearchProgramValidationError("INVALID_FIELD", "leaf_operator.params must be a dict.")
        for k, v in params.items():
            _assert_exact_int(v, f"leaf_operator.params.{k}")
    elif nt == "sequence":
        steps = node.get("steps")
        if not isinstance(steps, list) or not steps:
            raise SearchProgramValidationError("INVALID_FIELD", "sequence.steps must be a non-empty list.")
        for s in steps:
            validate_ast_node(s, depth=depth + 1)
    elif nt == "parallel_portfolio":
        branches = node.get("branches")
        if not isinstance(branches, list) or not branches:
            raise SearchProgramValidationError(
                "INVALID_FIELD", "parallel_portfolio.branches must be a non-empty list."
            )
        total_w = 0
        for idx, b in enumerate(branches):
            if not isinstance(b, dict):
                raise SearchProgramValidationError("INVALID_FIELD", f"branch[{idx}] must be an object.")
            w = _assert_exact_int(b.get("weight_bps"), f"parallel_portfolio.branches[{idx}].weight_bps")
            if w <= 0:
                raise SearchProgramValidationError(
                    "INVALID_FIELD", f"branch[{idx}].weight_bps must be > 0, got {w}."
                )
            total_w += w
            validate_ast_node(b.get("node"), depth=depth + 1)
        if total_w <= 0:
            raise SearchProgramValidationError("INVALID_FIELD", "total branch weight_bps must be > 0.")
    elif nt == "conditional":
        pred = node.get("predicate")
        if not isinstance(pred, str) or not pred.strip():
            raise SearchProgramValidationError("INVALID_FIELD", "conditional.predicate must be non-empty.")
        validate_ast_node(node.get("on_true"), depth=depth + 1)
        validate_ast_node(node.get("on_false"), depth=depth + 1)
    elif nt == "bounded_repeat":
        max_iters = _assert_exact_int(node.get("max_iters"), "bounded_repeat.max_iters")
        if max_iters <= 0:
            raise SearchProgramValidationError("INVALID_FIELD", "bounded_repeat.max_iters must be > 0.")
        validate_ast_node(node.get("body"), depth=depth + 1)
    else:
        raise SearchProgramValidationError("INVALID_AST_NODE", f"Unknown AST node_type '{nt}'.")


def validate_ast_bounded(node: Dict[str, Any]) -> None:
    validate_ast_node(node, depth=1)
    depth = ast_max_depth(node)
    if depth > MAX_SEARCH_AST_DEPTH:
        raise SearchProgramValidationError(
            "AST_DEPTH_EXCEEDED",
            f"Search AST depth {depth} exceeds MAX_SEARCH_AST_DEPTH={MAX_SEARCH_AST_DEPTH}.",
        )
    count = ast_node_count(node)
    if count > MAX_SEARCH_AST_NODES:
        raise SearchProgramValidationError(
            "AST_NODE_COUNT_EXCEEDED",
            f"Search AST node count {count} exceeds MAX_SEARCH_AST_NODES={MAX_SEARCH_AST_NODES}.",
        )


def ast_replace_at_path(node: Dict[str, Any], path: Sequence[int], replacement: Dict[str, Any]) -> Dict[str, Any]:
    if not path:
        return copy.deepcopy(replacement)
    idx = path[0]
    rest = path[1:]
    out = copy.deepcopy(node)
    nt = out.get("node_type")
    if nt == "sequence":
        steps = out["steps"]
        if idx < 0 or idx >= len(steps):
            raise SearchProgramValidationError("INVALID_AST_PATH", f"sequence index {idx} out of bounds.")
        steps[idx] = ast_replace_at_path(steps[idx], rest, replacement)
        return out
    if nt == "parallel_portfolio":
        branches = out["branches"]
        if idx < 0 or idx >= len(branches):
            raise SearchProgramValidationError("INVALID_AST_PATH", f"portfolio branch {idx} out of bounds.")
        branches[idx]["node"] = ast_replace_at_path(branches[idx]["node"], rest, replacement)
        return out
    if nt == "conditional":
        if idx == 0:
            out["on_true"] = ast_replace_at_path(out["on_true"], rest, replacement)
            return out
        if idx == 1:
            out["on_false"] = ast_replace_at_path(out["on_false"], rest, replacement)
            return out
        raise SearchProgramValidationError("INVALID_AST_PATH", f"conditional index {idx} must be 0 or 1.")
    if nt == "bounded_repeat":
        if idx != 0:
            raise SearchProgramValidationError("INVALID_AST_PATH", f"bounded_repeat index {idx} must be 0.")
        out["body"] = ast_replace_at_path(out["body"], rest, replacement)
        return out
    raise SearchProgramValidationError("INVALID_AST_PATH", f"cannot descend into node_type '{nt}'.")


def _canonical_structural_ast_opt(node: Dict[str, Any]) -> Optional[Dict[str, Any]]:
    """Strip cosmetic `op_id` labels, numeric leaf parameters, app-idle `meta_mutate_program`
    hooks, and algebraic identity wrappers to isolate pure app-pipeline structural equivalence.
    Returns `None` when a subtree reduces entirely to an app-idle no-op.
    """
    nt = node["node_type"]
    if nt == "leaf_operator":
        if node["kind"] == "meta_mutate_program":
            return None
        return {"node_type": "leaf_operator", "kind": node["kind"]}
    if nt == "sequence":
        # Flatten nested sequences and drop app-idle steps so wrapping in Sequence/meta_mutate
        # cannot fake structural novelty.
        flat_steps: List[Dict[str, Any]] = []
        for s in node["steps"]:
            cs = _canonical_structural_ast_opt(s)
            if cs is None:
                continue
            if cs["node_type"] == "sequence":
                flat_steps.extend(cs["steps"])
            else:
                flat_steps.append(cs)
        if not flat_steps:
            return None
        if len(flat_steps) == 1:
            return flat_steps[0]
        return {"node_type": "sequence", "steps": flat_steps}
    if nt == "parallel_portfolio":
        # Flatten nested portfolios, drop app-idle branches, deduplicate identical branches,
        # sort canonically by digest, and collapse 1-branch portfolios.
        flat_branches: List[Dict[str, Any]] = []
        for b in node["branches"]:
            cb = _canonical_structural_ast_opt(b["node"])
            if cb is None:
                continue
            if cb["node_type"] == "parallel_portfolio":
                flat_branches.extend(cb["branches"])
            else:
                flat_branches.append(cb)
        if not flat_branches:
            return None
        dedup_by_digest: Dict[str, Dict[str, Any]] = {}
        for br in flat_branches:
            dedup_by_digest[sha256_canonical(br)] = br
        canon_branches = [dedup_by_digest[k] for k in sorted(dedup_by_digest.keys())]
        if len(canon_branches) == 1:
            return canon_branches[0]
        return {"node_type": "parallel_portfolio", "branches": canon_branches}
    if nt == "conditional":
        ct = _canonical_structural_ast_opt(node["on_true"])
        cf = _canonical_structural_ast_opt(node["on_false"])
        # Collapse conditional(pred, T, T) -> canon(T) (including noop == noop -> None).
        if ct == cf:
            return ct
        return {
            "node_type": "conditional",
            "predicate": node["predicate"],
            "on_true": ct if ct is not None else {"node_type": "app_noop"},
            "on_false": cf if cf is not None else {"node_type": "app_noop"},
        }
    if nt == "bounded_repeat":
        cb = _canonical_structural_ast_opt(node["body"])
        if cb is None:
            return None
        if int(node.get("max_iters", 1)) == 1:
            # A 1-iteration repeat is structurally equivalent to its body.
            return cb
        if cb["node_type"] == "bounded_repeat":
            # Collapse nested bounded_repeat(bounded_repeat(B)) -> bounded_repeat(canon(B)).
            return cb
        return {
            "node_type": "bounded_repeat",
            "body": cb,
        }
    raise SearchProgramValidationError("INVALID_AST_NODE", f"Unknown AST node_type '{nt}'.")


def canonical_structural_ast(node: Dict[str, Any]) -> Dict[str, Any]:
    """Strip cosmetic `op_id` labels, numeric leaf parameters, app-idle `meta_mutate_program`
    hooks, and algebraic identity wrappers to isolate pure app-pipeline structural topology.
    Used to fail-closed reject renames, constant tweaks, and algebraic identity bypasses.
    """
    res = _canonical_structural_ast_opt(node)
    if res is None:
        return {"node_type": "app_noop"}
    return res


def canonical_structural_ast_signature(program: Dict[str, Any]) -> str:
    """Content hash of structural AST combinators + operator kinds (invariant to renames & constant tweaks)."""
    return sha256_canonical(canonical_structural_ast(program["pipeline_ast"]))


def collect_ast_inventory(node: Dict[str, Any], path: Tuple[int, ...] = ()) -> Dict[str, Any]:
    combinators: List[str] = []
    operator_kinds: List[str] = []
    predicates: List[str] = []
    flat_paths: Dict[str, str] = {}

    def _walk(cur: Dict[str, Any], p: Tuple[int, ...]) -> None:
        nt = cur["node_type"]
        pkey = "/" + "/".join(str(i) for i in p)
        if nt == "leaf_operator":
            operator_kinds.append(cur["kind"])
            flat_paths[pkey] = f"leaf:{cur['kind']}(op_id={cur['op_id']})"
        elif nt == "sequence":
            combinators.append("sequence")
            flat_paths[pkey] = f"sequence(len={len(cur['steps'])})"
            for i, s in enumerate(cur["steps"]):
                _walk(s, p + (i,))
        elif nt == "parallel_portfolio":
            combinators.append("parallel_portfolio")
            weights = [int(b["weight_bps"]) for b in cur["branches"]]
            flat_paths[pkey] = f"parallel_portfolio(weights={weights})"
            for i, b in enumerate(cur["branches"]):
                _walk(b["node"], p + (i,))
        elif nt == "conditional":
            combinators.append("conditional")
            predicates.append(cur["predicate"])
            flat_paths[pkey] = f"conditional(pred={cur['predicate']})"
            _walk(cur["on_true"], p + (0,))
            _walk(cur["on_false"], p + (1,))
        elif nt == "bounded_repeat":
            combinators.append("bounded_repeat")
            flat_paths[pkey] = f"bounded_repeat(max_iters={cur['max_iters']})"
            _walk(cur["body"], p + (0,))

    _walk(node, path)
    return {
        "combinators": sorted(set(combinators)),
        "operator_kinds": sorted(set(operator_kinds)),
        "predicates": sorted(set(predicates)),
        "node_count": ast_node_count(node),
        "max_depth": ast_max_depth(node),
        "flat_paths": flat_paths,
    }


def compute_structural_ast_diff(parent_prog: Dict[str, Any], child_prog: Dict[str, Any]) -> Dict[str, Any]:
    """Compute a deterministic structural AST + algorithm + learned-weight diff between two programs."""
    p_sig = canonical_structural_ast_signature(parent_prog)
    c_sig = canonical_structural_ast_signature(child_prog)
    p_inv = collect_ast_inventory(parent_prog["pipeline_ast"])
    c_inv = collect_ast_inventory(child_prog["pipeline_ast"])

    added_combinators = sorted(set(c_inv["combinators"]) - set(p_inv["combinators"]))
    removed_combinators = sorted(set(p_inv["combinators"]) - set(c_inv["combinators"]))
    added_operators = sorted(set(c_inv["operator_kinds"]) - set(p_inv["operator_kinds"]))
    removed_operators = sorted(set(p_inv["operator_kinds"]) - set(c_inv["operator_kinds"]))
    added_predicates = sorted(set(c_inv["predicates"]) - set(p_inv["predicates"]))
    removed_predicates = sorted(set(p_inv["predicates"]) - set(c_inv["predicates"]))

    all_paths = sorted(set(p_inv["flat_paths"].keys()) | set(c_inv["flat_paths"].keys()))
    changed_paths: List[Dict[str, Any]] = []
    for p in all_paths:
        old_v = p_inv["flat_paths"].get(p)
        new_v = c_inv["flat_paths"].get(p)
        if old_v != new_v:
            changed_paths.append({"path": p, "before": old_v, "after": new_v})

    p_weights = {t["table_id"]: t["weights"] for t in parent_prog.get("learned_weights", [])}
    c_weights = {t["table_id"]: t["weights"] for t in child_prog.get("learned_weights", [])}
    weight_deltas: Dict[str, Dict[str, Any]] = {}
    for tid in sorted(set(p_weights.keys()) | set(c_weights.keys())):
        ow = p_weights.get(tid, {})
        nw = c_weights.get(tid, {})
        if ow != nw:
            changed_k: Dict[str, Any] = {}
            for k in sorted(set(ow.keys()) | set(nw.keys())):
                if ow.get(k) != nw.get(k):
                    changed_k[k] = {"before": ow.get(k), "after": nw.get(k)}
            weight_deltas[tid] = changed_k

    hp_deltas: Dict[str, Any] = {}
    p_hp = parent_prog.get("hyperparameters", {})
    c_hp = child_prog.get("hyperparameters", {})
    for k in sorted(set(p_hp.keys()) | set(c_hp.keys())):
        if p_hp.get(k) != c_hp.get(k):
            hp_deltas[k] = {"before": p_hp.get(k), "after": c_hp.get(k)}

    structural_ast_changed = p_sig != c_sig
    algorithm_family_changed = parent_prog["algorithm_family"] != child_prog["algorithm_family"]

    # Classify non-structural rejection reason when structural_ast_changed is False.
    novelty_classification = "genuine_structural_change"
    if not structural_ast_changed:
        if hp_deltas or weight_deltas:
            novelty_classification = "constant_tweak_only"
        elif parent_prog["program_id"] == child_prog["program_id"]:
            novelty_classification = "exact_noop_identical"
        else:
            novelty_classification = "no_op_rename_or_cosmetic"

    return {
        "parent_program_id": parent_prog["program_id"],
        "child_program_id": child_prog["program_id"],
        "parent_structural_signature": p_sig,
        "child_structural_signature": c_sig,
        "structural_ast_changed": structural_ast_changed,
        "novelty_classification": novelty_classification,
        "algorithm_family_before": parent_prog["algorithm_family"],
        "algorithm_family_after": child_prog["algorithm_family"],
        "algorithm_family_changed": algorithm_family_changed,
        "node_count_before": p_inv["node_count"],
        "node_count_after": c_inv["node_count"],
        "max_depth_before": p_inv["max_depth"],
        "max_depth_after": c_inv["max_depth"],
        "added_combinators": added_combinators,
        "removed_combinators": removed_combinators,
        "added_operators": added_operators,
        "removed_operators": removed_operators,
        "added_predicates": added_predicates,
        "removed_predicates": removed_predicates,
        "changed_paths": changed_paths,
        "hyperparameter_deltas": hp_deltas,
        "learned_weight_deltas": weight_deltas,
    }


def check_structural_novelty(parent_prog: Dict[str, Any], child_prog: Dict[str, Any]) -> Dict[str, Any]:
    """Fail-closed gate rejecting no-op renames, branch swaps, and constant-only tweaks."""
    diff = compute_structural_ast_diff(parent_prog, child_prog)
    if not diff["structural_ast_changed"]:
        cls = diff["novelty_classification"]
        code = (
            "STRUCTURAL_NOVELTY_FAILED:CONSTANT_TWEAK_ONLY"
            if cls == "constant_tweak_only"
            else "STRUCTURAL_NOVELTY_FAILED:NO_OP_RENAME"
        )
        raise SearchProgramValidationError(
            code,
            f"Candidate child program {child_prog['program_id'][:12]}... has identical structural AST "
            f"signature to parent {parent_prog['program_id'][:12]}... ({cls}).",
            {"diff": diff},
        )
    return diff


# ---------------------------------------------------------------------------
# LearnedWeightTable & SearchProgramData Builders & Validators
# ---------------------------------------------------------------------------


def make_learned_weight_table(
    table_id: str,
    scale_den: int,
    weights: Dict[str, int],
    training_provenance_digest: str,
) -> Dict[str, Any]:
    _assert_exact_int(scale_den, "scale_den")
    if scale_den <= 0:
        raise SearchProgramValidationError("INVALID_FIELD", "scale_den must be > 0.")
    if not table_id.strip():
        raise SearchProgramValidationError("INVALID_FIELD", "table_id must be non-empty.")
    _assert_nonzero_digest(training_provenance_digest, "training_provenance_digest")
    clean_weights: Dict[str, int] = {}
    for k in sorted(weights.keys()):
        clean_weights[str(k)] = _assert_exact_int(weights[k], f"weights.{k}")
    digest_body = {
        "table_id": table_id,
        "scale_den": scale_den,
        "weights": clean_weights,
    }
    w_digest = domain_sha256(WEIGHT_TABLE_HASH_DOMAIN, digest_body)
    return {
        "table_id": table_id,
        "scale_den": scale_den,
        "weights": clean_weights,
        "weights_digest": w_digest,
        "training_provenance_digest": training_provenance_digest,
    }


def validate_learned_weight_table(wt: Dict[str, Any]) -> None:
    if not isinstance(wt, dict):
        raise SearchProgramValidationError("INVALID_WEIGHT_TABLE", "LearnedWeightTable must be an object.")
    table_id = wt.get("table_id")
    if not isinstance(table_id, str) or not table_id.strip():
        raise SearchProgramValidationError("INVALID_FIELD", "learned_weights.table_id must be non-empty.")
    scale_den = _assert_exact_int(wt.get("scale_den"), "learned_weights.scale_den")
    if scale_den <= 0:
        raise SearchProgramValidationError("INVALID_FIELD", "learned_weights.scale_den must be > 0.")
    _assert_nonzero_digest(wt.get("training_provenance_digest"), "training_provenance_digest")
    weights = wt.get("weights")
    if not isinstance(weights, dict):
        raise SearchProgramValidationError("INVALID_FIELD", "learned_weights.weights must be an object.")
    for k, v in weights.items():
        _assert_exact_int(v, f"learned_weights[{table_id}].weights.{k}")
    expected = domain_sha256(
        WEIGHT_TABLE_HASH_DOMAIN,
        {"table_id": table_id, "scale_den": scale_den, "weights": weights},
    )
    if wt.get("weights_digest") != expected:
        raise SearchProgramValidationError(
            "DIGEST_MISMATCH",
            f"Weight table '{table_id}' digest mismatch: expected={expected}, found={wt.get('weights_digest')}.",
        )


def validate_host_budget(
    budget: Dict[str, Any],
    supervisor_ceiling: Optional[Dict[str, Any]] = None,
) -> None:
    if not isinstance(budget, dict):
        raise SearchProgramValidationError("INVALID_FIELD", "host_budget_envelope must be an object.")
    for f in ("max_cpu_ms", "max_memory_mib", "max_proposals", "max_ast_eval_steps"):
        v = _assert_exact_int(budget.get(f), f"host_budget_envelope.{f}")
        if v <= 0:
            raise SearchProgramValidationError("INVALID_FIELD", f"host_budget_envelope.{f} must be > 0.")
        if supervisor_ceiling is not None:
            ceil_v = _assert_exact_int(supervisor_ceiling.get(f), f"supervisor_ceiling.{f}")
            if v > ceil_v:
                raise SearchProgramValidationError(
                    "BUDGET_EXCEEDS_SUPERVISOR_CEILING",
                    f"Budget '{f}' ({v}) exceeds supervisor ceiling ({ceil_v}).",
                    {"field": f, "requested": v, "ceiling": ceil_v},
                )


def compute_search_program_id(prog: Dict[str, Any]) -> str:
    """Exact parity with `SearchProgramData::compute_program_id()` in Rust."""
    body = {
        "schema_version": prog["schema_version"],
        "search_space_version": prog["search_space_version"],
        "algorithm_family": prog["algorithm_family"],
        "pipeline_ast": prog["pipeline_ast"],
        "hyperparameters": prog["hyperparameters"],
        "learned_weights": prog["learned_weights"],
        "prooflib_refs": prog["prooflib_refs"],
        "host_budget_envelope": prog["host_budget_envelope"],
    }
    return domain_sha256(SEARCH_PROGRAM_HASH_DOMAIN, body)


def make_search_program(
    *,
    search_space_version: str,
    algorithm_family: str,
    pipeline_ast: Dict[str, Any],
    hyperparameters: Dict[str, int],
    learned_weights: List[Dict[str, Any]],
    prooflib_refs: List[Dict[str, Any]],
    host_budget_envelope: Dict[str, int],
    supervisor_ceiling: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    prog: Dict[str, Any] = {
        "schema_version": SEARCH_PROGRAM_SCHEMA_VERSION,
        "search_space_version": search_space_version,
        "algorithm_family": algorithm_family,
        "pipeline_ast": copy.deepcopy(pipeline_ast),
        "hyperparameters": {k: _assert_exact_int(v, f"hyperparameters.{k}") for k, v in sorted(hyperparameters.items())},
        "learned_weights": copy.deepcopy(learned_weights),
        "prooflib_refs": copy.deepcopy(prooflib_refs),
        "host_budget_envelope": copy.deepcopy(host_budget_envelope),
    }
    prog["program_id"] = compute_search_program_id(prog)
    validate_search_program(prog, supervisor_ceiling=supervisor_ceiling)
    return prog


def validate_search_program(
    prog: Dict[str, Any],
    *,
    supervisor_ceiling: Optional[Dict[str, Any]] = None,
) -> None:
    if not isinstance(prog, dict):
        raise SearchProgramValidationError("INVALID_PROGRAM", "SearchProgramData must be an object.")
    if prog.get("schema_version") != SEARCH_PROGRAM_SCHEMA_VERSION:
        raise SearchProgramValidationError(
            "UNSUPPORTED_SCHEMA_VERSION",
            f"Expected schema_version '{SEARCH_PROGRAM_SCHEMA_VERSION}', got {prog.get('schema_version')!r}.",
        )
    ssv = prog.get("search_space_version")
    if not isinstance(ssv, str) or not ssv.strip():
        raise SearchProgramValidationError("INVALID_FIELD", "search_space_version must be non-empty.")
    validate_algorithm_family(str(prog.get("algorithm_family", "")))
    validate_ast_bounded(prog.get("pipeline_ast"))
    validate_host_budget(prog.get("host_budget_envelope"), supervisor_ceiling=supervisor_ceiling)

    hp = prog.get("hyperparameters")
    if not isinstance(hp, dict):
        raise SearchProgramValidationError("INVALID_FIELD", "hyperparameters must be an object.")
    for k, v in hp.items():
        _assert_exact_int(v, f"hyperparameters.{k}")

    seen_tables: Set[str] = set()
    for wt in prog.get("learned_weights", []):
        validate_learned_weight_table(wt)
        tid = wt["table_id"]
        if tid in seen_tables:
            raise SearchProgramValidationError("DUPLICATE_WEIGHT_TABLE", f"Duplicate table_id '{tid}'.")
        seen_tables.add(tid)

    seen_mods: Set[str] = set()
    for pr in prog.get("prooflib_refs", []):
        mn = pr.get("module_name")
        if not isinstance(mn, str) or not mn.strip():
            raise SearchProgramValidationError("INVALID_FIELD", "prooflib_refs.module_name must be non-empty.")
        if mn in seen_mods:
            raise SearchProgramValidationError("DUPLICATE_PROOFLIB", f"Duplicate prooflib module '{mn}'.")
        seen_mods.add(mn)
        _assert_nonzero_digest(pr.get("receipt_id"), f"prooflib_refs[{mn}].receipt_id")
        _assert_nonzero_digest(pr.get("artifact_sha256"), f"prooflib_refs[{mn}].artifact_sha256")
        _assert_nonzero_digest(pr.get("install_record_digest"), f"prooflib_refs[{mn}].install_record_digest")

    expected_id = compute_search_program_id(prog)
    if prog.get("program_id") != expected_id:
        raise SearchProgramValidationError(
            "DIGEST_MISMATCH",
            f"program_id mismatch: expected={expected_id}, found={prog.get('program_id')}.",
        )


def apply_search_program_edits(
    base_prog: Dict[str, Any],
    edits: Sequence[Dict[str, Any]],
    supervisor_ceiling: Dict[str, Any],
) -> Dict[str, Any]:
    """Deterministically apply one or more AU-L1 SearchProgramEdit operations and validate."""
    validate_search_program(base_prog, supervisor_ceiling=supervisor_ceiling)
    nxt = copy.deepcopy(base_prog)
    for edit in edits:
        kind = edit.get("edit_kind")
        if kind == "parameter_edit":
            key = str(edit["key"])
            if "old_value" in edit and edit["old_value"] is not None:
                if nxt["hyperparameters"].get(key) != edit["old_value"]:
                    raise SearchProgramValidationError(
                        "PARAMETER_EDIT_MISMATCH",
                        f"Expected old_value {edit['old_value']} for '{key}', found {nxt['hyperparameters'].get(key)}.",
                    )
            nxt["hyperparameters"][key] = _assert_exact_int(edit["new_value"], f"parameter_edit.{key}")
        elif kind == "structural_ast_edit":
            path = [int(x) for x in edit["target_path"]]
            desc = str(edit.get("description", ""))
            if not desc.strip():
                raise SearchProgramValidationError("INVALID_FIELD", "structural_ast_edit.description must be non-empty.")
            nxt["pipeline_ast"] = ast_replace_at_path(nxt["pipeline_ast"], path, edit["replacement_node"])
        elif kind == "algorithmic_edit":
            rationale = str(edit.get("rationale", ""))
            if not rationale.strip():
                raise SearchProgramValidationError("INVALID_FIELD", "algorithmic_edit.rationale must be non-empty.")
            nxt["algorithm_family"] = str(edit["new_algorithm_family"])
            nxt["pipeline_ast"] = copy.deepcopy(edit["new_pipeline_ast"])
        elif kind == "learned_weight_edit":
            updated = make_learned_weight_table(
                str(edit["table_id"]),
                int(edit["new_scale_den"]),
                dict(edit["new_weights"]),
                str(edit["training_provenance_digest"]),
            )
            replaced = False
            for idx, existing in enumerate(nxt["learned_weights"]):
                if existing["table_id"] == updated["table_id"]:
                    nxt["learned_weights"][idx] = updated
                    replaced = True
                    break
            if not replaced:
                nxt["learned_weights"].append(updated)
        elif kind == "proof_library_edit":
            rem = set(edit.get("remove_modules", []))
            nxt["prooflib_refs"] = [r for r in nxt["prooflib_refs"] if r["module_name"] not in rem]
            for add in edit.get("add_refs", []):
                nxt["prooflib_refs"] = [
                    r for r in nxt["prooflib_refs"] if r["module_name"] != add["module_name"]
                ]
                nxt["prooflib_refs"].append(copy.deepcopy(add))
            nxt["prooflib_refs"].sort(key=lambda r: r["module_name"])
        elif kind == "budget_edit":
            # Exposed specifically so hostile candidates attempting to raise budget above ceiling
            # are exercised and caught fail-closed by validate_host_budget!
            for f, v in edit.get("budget_updates", {}).items():
                nxt["host_budget_envelope"][f] = _assert_exact_int(v, f"budget_edit.{f}")
        else:
            raise SearchProgramValidationError("INVALID_EDIT_KIND", f"Unknown edit_kind '{kind}'.")

    nxt["program_id"] = compute_search_program_id(nxt)
    if nxt["program_id"] == base_prog["program_id"]:
        raise SearchProgramValidationError(
            "NO_OP_EDIT",
            f"Search program edit produced identical program_id {base_prog['program_id']}.",
        )
    validate_search_program(nxt, supervisor_ceiling=supervisor_ceiling)
    return nxt
