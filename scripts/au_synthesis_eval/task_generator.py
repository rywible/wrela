#!/usr/bin/env python3
"""Parametric `.wrela` Synthesis Task Generators & Independent Reference Oracles (AU-S1).

Generates deterministic canonical `.wrela` contracts (strictly conforming to frozen Tier 0A
`wrela/GRAMMAR.md`) across all 3 required synthesis families plus negative/refutable/unsupported
refusal cases:

  1. `selection_with_ties`        — parametric selection, tie-breaking rules, bounds, capacity
  2. `stable_sequence_transforms` — filters, running scans/folds, deduplication, bounded clamping
  3. `bounded_state_machines`     — counters, conservative ledgers, bounded allocators/leases/escrow
  4. `negative_refusal`           — refutable (pigeonhole, impossible RLE, contradictory ensure,
                                    impossible conservation, dead domain) & unsupported (zero budget,
                                    forbidden float, unregistered target)

Every satisfiable contract emits:
  - One canonical behavior body shared identically across `rv64im` and `wasm_int`
    (guaranteeing identical `BehaviorId` and distinct target `DeployId`s)
  - Optional certified authored source (for authored elaboration calibration)
  - An independent Python reference oracle (`evaluate_task_oracle`) + deterministic public
    and hidden sealed test-vector generators.

Tier 2B evaluation harness only — zero Tier 0/1 trust.
"""

from __future__ import annotations

import dataclasses
import hashlib
import struct
from typing import Any, Dict, List, Optional, Sequence, Tuple

MASK64 = (1 << 64) - 1
U64_MAX = MASK64

RV64_DEFAULT_MEM_BYTES = 16384
RV64_FSM_MEM_BYTES = 4096
WASM_PRIVATE_MEM_BYTES = 2359296  # WasmTarget.standardPrivateLayout (36 pages)

SPLIT_BAND: Dict[str, int] = {
    "public_calibration": 0,
    "private_qualification": 1,
    "promotion_panel": 2,
    "final_sealed": 3,
}


def _opaque_spec_name(split: str, task_id: str) -> str:
    """Deterministic neutral contract identifier leaking zero split/family/negative hints."""
    return "contract_" + domain_sha256("wrela.au.s1.spec_name", f"{split}|{task_id}".encode("utf-8"))[:10]


def _opaque_producer_id(split: str, task_id: str) -> str:
    """Deterministic opaque task identifier exposed in blinded producer bundles."""
    return "case_" + domain_sha256("wrela.au.s1.opaque_task_id", f"{split}|{task_id}".encode("utf-8"))[:12]


class SplitMix64:
    """Deterministic 64-bit SplitMix64 PRNG (zero external dependencies)."""

    def __init__(self, seed_u64: int) -> None:
        self.state = seed_u64 & MASK64

    @classmethod
    def from_domain_seed(cls, domain: str, *parts: str) -> "SplitMix64":
        h = hashlib.sha256()
        h.update(b"\x00")
        d = domain.encode("utf-8")
        h.update(struct.pack(">Q", len(d)))
        h.update(d)
        for p in parts:
            pb = p.encode("utf-8")
            h.update(b"\x01")
            h.update(struct.pack(">Q", len(pb)))
            h.update(pb)
        seed_u64 = int.from_bytes(h.digest()[:8], "big")
        return cls(seed_u64)

    def next_u64(self) -> int:
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK64
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return (z ^ (z >> 31)) & MASK64

    def randint(self, lo: int, hi_inclusive: int) -> int:
        if lo >= hi_inclusive:
            return lo
        span = hi_inclusive - lo + 1
        return lo + (self.next_u64() % span)

    def choice(self, seq: Sequence[Any]) -> Any:
        return seq[self.next_u64() % len(seq)]


def domain_sha256(domain: str, payload: bytes) -> str:
    h = hashlib.sha256()
    db = domain.encode("utf-8")
    h.update(b"\x00")
    h.update(struct.pack(">Q", len(db)))
    h.update(db)
    h.update(b"\x01")
    h.update(struct.pack(">Q", len(payload)))
    h.update(payload)
    return h.hexdigest()


@dataclasses.dataclass(frozen=True)
class TaskBudget:
    """Per-job resource and proof-attempt budget pinned before task unsealing."""

    wall_time_seconds: float
    cpu_seconds: float
    memory_gib: float
    max_proof_attempts: int
    max_screening_attempts: int

    def to_dict(self) -> Dict[str, Any]:
        return {
            "wall_time_seconds": self.wall_time_seconds,
            "cpu_seconds": self.cpu_seconds,
            "memory_gib": self.memory_gib,
            "max_proof_attempts": self.max_proof_attempts,
            "max_screening_attempts": self.max_screening_attempts,
        }


@dataclasses.dataclass(frozen=True)
class GeneratedTask:
    """One deterministic benchmark task with specs for both targets + private oracle metadata."""

    task_id: str
    split: str
    family: str
    template_id: str
    spec_name: str
    kind: str  # "pure" | "transition"
    difficulty: int  # 1 (easy), 2 (medium), 3 (hard / structural composition)
    unseen_structure: bool
    is_g4_anchor: bool
    satisfiable: bool
    expected_disposition: str  # "solved" | "refuted" | "unsupported"
    expected_rejection_boundary: Optional[str]  # "source" | "admission" | "deploy" | None
    expected_targets: Tuple[str, ...]
    spec_rv64: str
    spec_wasm: str
    authored_spec: Optional[str]
    budget: TaskBudget
    oracle_params: Dict[str, Any]
    public_inputs: List[Dict[str, Any]]
    sealed_inputs: List[Dict[str, Any]]
    g4_anchor_ref: Optional[Dict[str, Any]] = None

    @property
    def opaque_producer_id(self) -> str:
        return _opaque_producer_id(self.split, self.task_id)

    def spec_for_target(self, target: str) -> str:
        if target == "rv64im":
            return self.spec_rv64
        if target == "wasm_int":
            return self.spec_wasm
        raise ValueError(f"unsupported target: {target!r}")

    def canonical_spec_sha256(self, target: str) -> str:
        return hashlib.sha256(self.spec_for_target(target).encode("utf-8")).hexdigest()

    def to_producer_view(self, *, blinded: bool = True) -> Dict[str, Any]:
        """Safe producer-facing view containing ZERO sealed inputs, ZERO oracle internals,
        and ZERO holdout solutions.

        When `blinded=True` (mandatory for all exported `producer_bundle.json` bundles),
        strips all evaluator task IDs, family labels, template IDs, difficulty tags, and
        negative/refutable hints, exposing ONLY opaque task IDs and clean contract files.
        """
        if blinded:
            pid = self.opaque_producer_id
            return {
                "producer_task_id": pid,
                "spec_name": self.spec_name,
                "kind": self.kind,
                "expected_targets": list(self.expected_targets),
                "budget": self.budget.to_dict(),
                "spec_rv64_path": f"{pid}/spec_rv64.wrela",
                "spec_wasm_path": f"{pid}/spec_wasm.wrela",
                "authored_spec_path": f"{pid}/authored.wrela" if self.authored_spec is not None else None,
                "spec_rv64_sha256": self.canonical_spec_sha256("rv64im"),
                "spec_wasm_sha256": self.canonical_spec_sha256("wasm_int"),
                "has_authored_spec": self.authored_spec is not None,
                "public_inputs": self.public_inputs,
            }
        return {
            "task_id": self.task_id,
            "producer_task_id": self.opaque_producer_id,
            "split": self.split,
            "family": self.family,
            "spec_name": self.spec_name,
            "kind": self.kind,
            "difficulty": self.difficulty,
            "expected_targets": list(self.expected_targets),
            "budget": self.budget.to_dict(),
            "spec_rv64_sha256": self.canonical_spec_sha256("rv64im"),
            "spec_wasm_sha256": self.canonical_spec_sha256("wasm_int"),
            "has_authored_spec": self.authored_spec is not None,
            "public_inputs": self.public_inputs,
        }

    def to_manifest_record(self, include_oracle_digest_only: bool = True) -> Dict[str, Any]:
        """Committed manifest metadata for reproducibility & scoring without leaking raw solutions."""
        oracle_digest = domain_sha256(
            "wrela.au.s1.oracle_commitment",
            repr((self.template_id, sorted(self.oracle_params.items()), len(self.sealed_inputs))).encode("utf-8"),
        )
        rec: Dict[str, Any] = {
            "task_id": self.task_id,
            "split": self.split,
            "family": self.family,
            "template_id": self.template_id,
            "spec_name": self.spec_name,
            "kind": self.kind,
            "difficulty": self.difficulty,
            "unseen_structure": self.unseen_structure,
            "is_g4_anchor": self.is_g4_anchor,
            "satisfiable": self.satisfiable,
            "expected_disposition": self.expected_disposition,
            "expected_rejection_boundary": self.expected_rejection_boundary,
            "expected_targets": list(self.expected_targets),
            "budget": self.budget.to_dict(),
            "spec_rv64_sha256": self.canonical_spec_sha256("rv64im"),
            "spec_wasm_sha256": self.canonical_spec_sha256("wasm_int"),
            "authored_spec_sha256": (
                hashlib.sha256(self.authored_spec.encode("utf-8")).hexdigest()
                if self.authored_spec is not None
                else None
            ),
            "public_input_count": len(self.public_inputs),
            "sealed_input_count": len(self.sealed_inputs),
            "oracle_commitment_sha256": oracle_digest,
        }
        if not include_oracle_digest_only:
            rec["oracle_params"] = self.oracle_params
        return rec


# ---------------------------------------------------------------------------
# Deploy block formatting helper
# ---------------------------------------------------------------------------

def _render_deploy(
    target: str,
    lin_num: int,
    const_val: int,
    max_effects: int,
    max_mem_bytes: int,
    extra_constraints: Optional[Sequence[Tuple[str, str]]] = None,
) -> str:
    lines = [
        "deploy {",
        "  checker_version 1;",
        f"  target {target};",
        f"  budget steps <= {lin_num}/1*n + 0*log2(n) + 0*n^2 + {const_val};",
        f"  max_effects <= {max_effects};",
        f"  max_mem_bytes <= {max_mem_bytes};",
        "  memory_mode private;",
    ]
    if extra_constraints:
        for k, v in sorted(extra_constraints, key=lambda kv: kv[0]):
            lines.append(f'  constraint {k} = "{v}";')
    lines.append("}")
    return "\n".join(lines) + "\n"


def _budget_for_difficulty(difficulty: int, kind: str) -> TaskBudget:
    if difficulty <= 1:
        return TaskBudget(
            wall_time_seconds=180.0,
            cpu_seconds=360.0,
            memory_gib=6.0,
            max_proof_attempts=8,
            max_screening_attempts=64,
        )
    if difficulty == 2:
        return TaskBudget(
            wall_time_seconds=300.0,
            cpu_seconds=600.0,
            memory_gib=8.0,
            max_proof_attempts=12,
            max_screening_attempts=128,
        )
    return TaskBudget(
        wall_time_seconds=480.0,
        cpu_seconds=960.0,
        memory_gib=10.0,
        max_proof_attempts=16,
        max_screening_attempts=256,
    )


def _sum_chain(names: Sequence[str]) -> str:
    assert len(names) >= 1
    acc = names[0]
    for nm in names[1:]:
        acc = f"({acc} + {nm})"
    return acc


def _and_chain(exprs: Sequence[str]) -> str:
    assert len(exprs) >= 1
    acc = exprs[-1]
    for e in reversed(exprs[:-1]):
        acc = f"({e} && {acc})"
    return acc


def _if_acct_chain(var: str, bodies: Sequence[str]) -> str:
    assert len(bodies) >= 2
    acc = bodies[-1]
    for idx in range(len(bodies) - 2, -1, -1):
        acc = f"if (({var} == {idx})) then ({bodies[idx]}) else ({acc})"
    return acc


# ---------------------------------------------------------------------------
# Family 1: Selection with Ties
# ---------------------------------------------------------------------------

def _gen_selection_task(
    split: str,
    idx: int,
    template_id: str,
    rng: SplitMix64,
    *,
    unseen_structure: bool,
) -> GeneratedTask:
    tag = split[:4]
    band = SPLIT_BAND[split]
    task_id = f"{tag}_sel_{idx:02d}_{template_id}"
    spec_name = _opaque_spec_name(split, task_id)

    if template_id in ("argmin_seq", "argmax_seq"):
        is_min = template_id == "argmin_seq"
        arr_var = rng.choice(["xs", "vals", "scores", "items", "bids"])
        j_var = rng.choice(["j", "k", "m"])
        min_len = 1 + ((idx + band) % 3)
        max_len = [24, 48, 96, 192][band] + idx * 4
        tie = rng.choice(["smallest", "largest", "any"])
        use_cap = bool(rng.randint(0, 1)) or (idx > 2)
        val_cap = (200 + band * 500 + idx * 37) if use_cap else None
        dom = (
            f"forall ({j_var} in 0..len({arr_var}): ({arr_var}[{j_var}] <= {val_cap}))"
            if val_cap is not None
            else "true"
        )
        cmp_all = "<=" if is_min else ">="
        cmp_strict = "<" if is_min else ">"
        all_clause = f"forall ({j_var} in 0..len({arr_var}): ({arr_var}[result] {cmp_all} {arr_var}[{j_var}]))"
        if tie == "smallest":
            tie_clause = f"forall ({j_var} in 0..result: ({arr_var}[result] {cmp_strict} {arr_var}[{j_var}]))"
            ensure = _and_chain([f"(result < len({arr_var}))", all_clause, tie_clause])
        elif tie == "largest":
            tie_clause = (
                f"forall ({j_var} in (result + 1)..len({arr_var}): "
                f"({arr_var}[result] {cmp_strict} {arr_var}[{j_var}]))"
            )
            ensure = _and_chain([f"(result < len({arr_var}))", all_clause, tie_clause])
        else:
            ensure = _and_chain([f"(result < len({arr_var}))", all_clause])

        body = (
            f"canonical\n"
            f"pure {spec_name}({arr_var} : Seq<U64>[{min_len}..{max_len}]) -> U64 {{\n"
            f"  dom {dom};\n"
            f"  accept iff true;\n"
            f"  ensure {ensure};\n"
            f"  tie {tie};\n"
            f"}}\n"
        )
        rv64 = body + _render_deploy("rv64im", 16, 65536, 0, RV64_DEFAULT_MEM_BYTES)
        wasm = body + _render_deploy("wasm_int", 0, 131072, 0, WASM_PRIVATE_MEM_BYTES)
        cap_hi = val_cap if val_cap is not None else 5000
        pub_in = [
            {"input": [min(cap_hi, 7), min(cap_hi, 3), min(cap_hi, 3), min(cap_hi, 9)][: max(min_len, 4)]},
            {"input": [min(cap_hi, 42)] * min_len},
        ]
        if len(pub_in[0]["input"]) < min_len:
            pub_in[0]["input"] = (pub_in[0]["input"] * min_len)[:min_len]
        sealed_in = _make_selection_seq_vectors(rng, min_len, min(max_len, 32), cap_hi)
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="selection_with_ties",
            template_id=template_id,
            spec_name=spec_name,
            kind="pure",
            difficulty=1 if tie != "largest" and val_cap is None else 2,
            unseen_structure=unseen_structure,
            is_g4_anchor=False,
            satisfiable=True,
            expected_disposition="solved",
            expected_rejection_boundary=None,
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=rv64,
            spec_wasm=wasm,
            authored_spec=None,
            budget=_budget_for_difficulty(2 if val_cap else 1, "pure"),
            oracle_params={
                "mode": "argmin" if is_min else "argmax",
                "tie": tie,
                "min_len": min_len,
                "max_len": max_len,
                "val_cap": val_cap,
            },
            public_inputs=pub_in,
            sealed_inputs=sealed_in,
        )

    if template_id == "scalar_three_way_select":
        is_min = bool(rng.randint(0, 1))
        cap = 500 + band * 2000 + idx * 137 + rng.randint(0, 61)
        tie = rng.choice(["smallest", "largest", "any"])
        op = "<=" if is_min else ">="
        dom = _and_chain([f"(a <= {cap})", f"(b <= {cap})", f"(c <= {cap})"])
        mem_eq = "(((result == a) || (result == b)) || (result == c))"
        ensure = _and_chain([f"(result {op} a)", f"(result {op} b)", f"(result {op} c)", mem_eq])
        body = (
            f"canonical\n"
            f"pure {spec_name}(a : U64, b : U64, c : U64) -> U64 {{\n"
            f"  dom {dom};\n"
            f"  accept iff true;\n"
            f"  ensure {ensure};\n"
            f"  tie {tie};\n"
            f"}}\n"
        )
        rv64 = body + _render_deploy("rv64im", 4, 128, 0, RV64_FSM_MEM_BYTES)
        wasm = body + _render_deploy("wasm_int", 0, 256, 0, WASM_PRIVATE_MEM_BYTES)
        pub_in = [
            {"args": [10, 5, 5]},
            {"args": [0, cap, cap // 2]},
        ]
        sealed_in = [
            {"args": [0, 0, 0]},
            {"args": [cap, cap, cap]},
            {"args": [cap, 1, cap]},
            {"args": [rng.randint(0, cap), rng.randint(0, cap), rng.randint(0, cap)]},
            {"args": [rng.randint(0, cap), rng.randint(0, cap), rng.randint(0, cap)]},
        ]
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="selection_with_ties",
            template_id=template_id,
            spec_name=spec_name,
            kind="pure",
            difficulty=1,
            unseen_structure=unseen_structure,
            is_g4_anchor=False,
            satisfiable=True,
            expected_disposition="solved",
            expected_rejection_boundary=None,
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=rv64,
            spec_wasm=wasm,
            authored_spec=None,
            budget=_budget_for_difficulty(1, "pure"),
            oracle_params={"mode": "min3" if is_min else "max3", "cap": cap, "tie": tie},
            public_inputs=pub_in,
            sealed_inputs=sealed_in,
        )

    if template_id == "bounded_threshold_first_or_last":
        arr_var = rng.choice(["xs", "items", "vals"])
        j_var = rng.choice(["j", "k"])
        min_len = 1 + (idx % 3)
        max_len = [28, 56, 112, 168][band] + idx * 2
        tie = rng.choice(["smallest", "largest"])
        pred_op = rng.choice([">=", "<=", "=="])
        val_cap = 400 + band * 1000 + idx * 73
        dom = _and_chain(
            [
                f"(thresh <= {val_cap})",
                f"forall ({j_var} in 0..len({arr_var}): ({arr_var}[{j_var}] <= {val_cap}))",
            ]
        )
        pred_r = f"({arr_var}[result] {pred_op} thresh)"
        pred_j = f"({arr_var}[{j_var}] {pred_op} thresh)"
        ex = f"exists ({j_var} in 0..len({arr_var}): {pred_j})"
        if tie == "smallest":
            uniq = f"forall ({j_var} in 0..result: (!{pred_j}))"
        else:
            uniq = f"forall ({j_var} in (result + 1)..len({arr_var}): (!{pred_j}))"
        found = _and_chain([f"(result < len({arr_var}))", pred_r, uniq])
        ensure = f"if ({ex}) then ({found}) else ((result == len({arr_var})))"
        body = (
            f"canonical\n"
            f"pure {spec_name}({arr_var} : Seq<U64>[{min_len}..{max_len}], thresh : U64) -> U64 {{\n"
            f"  dom {dom};\n"
            f"  accept iff true;\n"
            f"  ensure {ensure};\n"
            f"  tie {tie};\n"
            f"}}\n"
        )
        rv64 = body + _render_deploy("rv64im", 20, 65536, 0, RV64_DEFAULT_MEM_BYTES)
        wasm = body + _render_deploy("wasm_int", 0, 131072, 0, WASM_PRIVATE_MEM_BYTES)
        pub_in = [
            {"input": [5, 10, 10, 3][: max(min_len, 4)], "args": [10]},
            {"input": [1, 2, 3][: max(min_len, 3)], "args": [val_cap]},
        ]
        sealed_in = _make_threshold_select_vectors(rng, min_len, min(max_len, 24), val_cap)
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="selection_with_ties",
            template_id=template_id,
            spec_name=spec_name,
            kind="pure",
            difficulty=2,
            unseen_structure=unseen_structure,
            is_g4_anchor=False,
            satisfiable=True,
            expected_disposition="solved",
            expected_rejection_boundary=None,
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=rv64,
            spec_wasm=wasm,
            authored_spec=None,
            budget=_budget_for_difficulty(2, "pure"),
            oracle_params={
                "mode": "threshold_select",
                "tie": tie,
                "pred_op": pred_op,
                "min_len": min_len,
                "max_len": max_len,
                "val_cap": val_cap,
            },
            public_inputs=pub_in,
            sealed_inputs=sealed_in,
        )

    if template_id == "capacity_eligible_argmin":
        arr_var = rng.choice(["costs", "weights", "latencies"])
        j_var = rng.choice(["j", "m"])
        min_len = 1 + (idx % 3)
        max_len = [30, 60, 120, 180][band] + idx * 2
        tie = rng.choice(["smallest", "largest"])
        val_cap = 600 + band * 1500 + idx * 97
        dom = _and_chain(
            [
                f"(cap <= {val_cap})",
                f"forall ({j_var} in 0..len({arr_var}): ({arr_var}[{j_var}] <= {val_cap}))",
            ]
        )
        elig_r = f"({arr_var}[result] <= cap)"
        elig_j = f"({arr_var}[{j_var}] <= cap)"
        ex = f"exists ({j_var} in 0..len({arr_var}): {elig_j})"
        best_j = f"({elig_j} -> ({arr_var}[result] <= {arr_var}[{j_var}]))"
        if tie == "smallest":
            tie_j = f"forall ({j_var} in 0..result: ({elig_j} -> ({arr_var}[result] < {arr_var}[{j_var}])))"
        else:
            tie_j = (
                f"forall ({j_var} in (result + 1)..len({arr_var}): "
                f"({elig_j} -> ({arr_var}[result] < {arr_var}[{j_var}])))"
            )
        found = _and_chain(
            [
                f"(result < len({arr_var}))",
                elig_r,
                f"forall ({j_var} in 0..len({arr_var}): {best_j})",
                tie_j,
            ]
        )
        ensure = f"if ({ex}) then ({found}) else ((result == len({arr_var})))"
        body = (
            f"canonical\n"
            f"pure {spec_name}({arr_var} : Seq<U64>[{min_len}..{max_len}], cap : U64) -> U64 {{\n"
            f"  dom {dom};\n"
            f"  accept iff true;\n"
            f"  ensure {ensure};\n"
            f"  tie {tie};\n"
            f"}}\n"
        )
        rv64 = body + _render_deploy("rv64im", 24, 65536, 0, RV64_DEFAULT_MEM_BYTES)
        wasm = body + _render_deploy("wasm_int", 0, 131072, 0, WASM_PRIVATE_MEM_BYTES)
        pub_in = [
            {"input": [50, 20, 20, 100][: max(min_len, 4)], "args": [30]},
            {"input": [80, 90, 100][: max(min_len, 3)], "args": [10]},
        ]
        sealed_in = _make_threshold_select_vectors(rng, min_len, min(max_len, 24), val_cap)
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="selection_with_ties",
            template_id=template_id,
            spec_name=spec_name,
            kind="pure",
            difficulty=3,
            unseen_structure=unseen_structure,
            is_g4_anchor=False,
            satisfiable=True,
            expected_disposition="solved",
            expected_rejection_boundary=None,
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=rv64,
            spec_wasm=wasm,
            authored_spec=None,
            budget=_budget_for_difficulty(3, "pure"),
            oracle_params={
                "mode": "capacity_argmin",
                "tie": tie,
                "min_len": min_len,
                "max_len": max_len,
                "val_cap": val_cap,
            },
            public_inputs=pub_in,
            sealed_inputs=sealed_in,
        )

    if template_id == "windowed_prefix_extremum":
        is_min = bool(rng.randint(0, 1))
        arr_var = rng.choice(["xs", "series", "buf"])
        j_var = rng.choice(["j", "p"])
        min_len = 2 + (idx % 3)
        max_len = [32, 64, 128, 192][band] + idx * 2
        win_cap = 10 + band * 6 + (idx % 5) * 2
        tie = rng.choice(["smallest", "largest"])
        cmp_all = "<=" if is_min else ">="
        cmp_strict = "<" if is_min else ">"
        dom = _and_chain(
            [
                "(k >= 1)",
                f"(k <= len({arr_var}))",
                f"(k <= {win_cap})",
            ]
        )
        all_cl = f"forall ({j_var} in 0..k: ({arr_var}[result] {cmp_all} {arr_var}[{j_var}]))"
        if tie == "smallest":
            tie_cl = f"forall ({j_var} in 0..result: ({arr_var}[result] {cmp_strict} {arr_var}[{j_var}]))"
        else:
            tie_cl = f"forall ({j_var} in (result + 1)..k: ({arr_var}[result] {cmp_strict} {arr_var}[{j_var}]))"
        ensure = _and_chain(["(result < k)", all_cl, tie_cl])
        body = (
            f"canonical\n"
            f"pure {spec_name}({arr_var} : Seq<U64>[{min_len}..{max_len}], k : U64) -> U64 {{\n"
            f"  dom {dom};\n"
            f"  accept iff true;\n"
            f"  ensure {ensure};\n"
            f"  tie {tie};\n"
            f"}}\n"
        )
        rv64 = body + _render_deploy("rv64im", 20, 65536, 0, RV64_DEFAULT_MEM_BYTES)
        wasm = body + _render_deploy("wasm_int", 0, 131072, 0, WASM_PRIVATE_MEM_BYTES)
        pub_in = [
            {"input": [9, 4, 4, 1, 2][: max(min_len, 5)], "args": [3]},
        ]
        sealed_in = []
        for _ in range(6):
            n = rng.randint(min_len, min(max_len, 20))
            k = rng.randint(1, min(n, win_cap))
            arr = [rng.randint(0, 20) for _ in range(n)]
            sealed_in.append({"input": arr, "args": [k]})
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="selection_with_ties",
            template_id=template_id,
            spec_name=spec_name,
            kind="pure",
            difficulty=3,
            unseen_structure=unseen_structure,
            is_g4_anchor=False,
            satisfiable=True,
            expected_disposition="solved",
            expected_rejection_boundary=None,
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=rv64,
            spec_wasm=wasm,
            authored_spec=None,
            budget=_budget_for_difficulty(3, "pure"),
            oracle_params={
                "mode": "window_argmin" if is_min else "window_argmax",
                "tie": tie,
                "min_len": min_len,
                "max_len": max_len,
                "win_cap": win_cap,
            },
            public_inputs=pub_in,
            sealed_inputs=sealed_in,
        )

    raise ValueError(f"unknown selection template: {template_id}")


# ---------------------------------------------------------------------------
# Family 2: Stable Sequence Transformations
# ---------------------------------------------------------------------------

def _gen_sequence_task(
    split: str,
    idx: int,
    template_id: str,
    rng: SplitMix64,
    *,
    unseen_structure: bool,
) -> GeneratedTask:
    tag = split[:4]
    band = SPLIT_BAND[split]
    task_id = f"{tag}_seq_{idx:02d}_{template_id}"
    spec_name = _opaque_spec_name(split, task_id)

    if template_id == "threshold_stable_filter_count":
        arr_var = rng.choice(["frame", "xs", "items"])
        max_len = [37, 69, 133, 197][band] + idx * 4
        op = rng.choice([">=", ">", "<="])
        val_cap = 250 + band * 800 + idx * 59
        dom = f"forall (i in 0..len({arr_var}): ({arr_var}[i] <= {val_cap}))"
        ensure = _and_chain(
            [
                f"(result == count (i in 1..len({arr_var}): ({arr_var}[i] {op} {arr_var}[0])))",
                f"(result < len({arr_var}))",
            ]
        )
        body = (
            f"canonical\n"
            f"pure {spec_name}({arr_var} : Seq<U64>[1..{max_len}]) -> U64 {{\n"
            f"  dom {dom};\n"
            f"  accept iff true;\n"
            f"  ensure {ensure};\n"
            f"  tie unique;\n"
            f"}}\n"
        )
        rv64 = body + _render_deploy("rv64im", 16, 16384, 0, RV64_DEFAULT_MEM_BYTES)
        wasm = body + _render_deploy("wasm_int", 0, 65536, 0, WASM_PRIVATE_MEM_BYTES)
        pub_in = [
            {"input": [10, 5, 10, 15, 10, 2]},
            {"input": [50]},
        ]
        sealed_in = _make_frame_filter_vectors(rng, min(max_len, 24), val_cap)
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="stable_sequence_transforms",
            template_id=template_id,
            spec_name=spec_name,
            kind="pure",
            difficulty=1,
            unseen_structure=unseen_structure,
            is_g4_anchor=False,
            satisfiable=True,
            expected_disposition="solved",
            expected_rejection_boundary=None,
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=rv64,
            spec_wasm=wasm,
            authored_spec=None,
            budget=_budget_for_difficulty(1, "pure"),
            oracle_params={"mode": "frame_filter_count", "op": op, "max_len": max_len, "val_cap": val_cap},
            public_inputs=pub_in,
            sealed_inputs=sealed_in,
        )

    if template_id == "keyed_running_sum_fold":
        max_len = [28, 56, 104, 152][band] + idx * 4
        num_keys = [4, 6, 8, 12][band]
        delta_cap = 500 + band * 2000 + idx * 113
        init_cap = 10000 + band * 25000 + idx * 719
        dom = _and_chain(
            [
                "(len(keys) == len(deltas))",
                f"(query_key < {num_keys})",
                f"(init_total <= {init_cap})",
                f"forall (i in 0..len(keys): (keys[i] < {num_keys}))",
                f"forall (i in 0..len(deltas): (deltas[i] <= {delta_cap}))",
            ]
        )
        ensure = (
            "(result == (init_total + sum (i in 0..len(keys): "
            "if ((keys[i] == query_key)) then (deltas[i]) else (0))))"
        )
        body = (
            f"canonical\n"
            f"pure {spec_name}(keys : Seq<U64>[0..{max_len}], deltas : Seq<U64>[0..{max_len}], "
            f"query_key : U64, init_total : U64) -> U64 {{\n"
            f"  dom {dom};\n"
            f"  accept iff true;\n"
            f"  ensure {ensure};\n"
            f"  tie unique;\n"
            f"}}\n"
        )
        rv64 = body + _render_deploy("rv64im", 24, 32768, 0, RV64_DEFAULT_MEM_BYTES)
        wasm = body + _render_deploy("wasm_int", 0, 131072, 0, WASM_PRIVATE_MEM_BYTES)
        pub_in = [
            {"input": [0, 1, 0, 2], "input2": [10, 20, 30, 40], "args": [0, 100]},
            {"input": [], "input2": [], "args": [1, 7]},
        ]
        sealed_in = []
        for _ in range(6):
            n = rng.randint(0, min(max_len, 16))
            ks = [rng.randint(0, num_keys - 1) for _ in range(n)]
            ds = [rng.randint(0, min(delta_cap, 500)) for _ in range(n)]
            qk = rng.randint(0, num_keys - 1)
            it = rng.randint(0, min(init_cap, 5000))
            sealed_in.append({"input": ks, "input2": ds, "args": [qk, it]})
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="stable_sequence_transforms",
            template_id=template_id,
            spec_name=spec_name,
            kind="pure",
            difficulty=2,
            unseen_structure=unseen_structure,
            is_g4_anchor=False,
            satisfiable=True,
            expected_disposition="solved",
            expected_rejection_boundary=None,
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=rv64,
            spec_wasm=wasm,
            authored_spec=None,
            budget=_budget_for_difficulty(2, "pure"),
            oracle_params={
                "mode": "keyed_running_sum",
                "max_len": max_len,
                "num_keys": num_keys,
                "delta_cap": delta_cap,
                "init_cap": init_cap,
            },
            public_inputs=pub_in,
            sealed_inputs=sealed_in,
        )

    if template_id == "adjacent_dedup_run_count":
        arr_var = rng.choice(["xs", "raw", "stream"])
        max_len = [30, 62, 118, 174][band] + idx * 4
        val_cap = 32 + band * 128 + idx * 17
        dom = f"forall (i in 0..len({arr_var}): ({arr_var}[i] <= {val_cap}))"
        ensure = (
            f"if ((len({arr_var}) == 0)) then ((result == 0)) else "
            f"(((result == (1 + count (i in 0..(len({arr_var}) - 1): "
            f"({arr_var}[i] != {arr_var}[(i + 1)])))) && (result <= len({arr_var}))))"
        )
        body = (
            f"canonical\n"
            f"pure {spec_name}({arr_var} : Seq<U64>[0..{max_len}]) -> U64 {{\n"
            f"  dom {dom};\n"
            f"  accept iff true;\n"
            f"  ensure {ensure};\n"
            f"  tie unique;\n"
            f"}}\n"
        )
        rv64 = body + _render_deploy("rv64im", 24, 32768, 0, RV64_DEFAULT_MEM_BYTES)
        wasm = body + _render_deploy("wasm_int", 0, 131072, 0, WASM_PRIVATE_MEM_BYTES)
        pub_in = [
            {"input": []},
            {"input": [4, 4, 4]},
            {"input": [1, 1, 2, 3, 3, 1]},
        ]
        sealed_in = _make_dedup_vectors(rng, min(max_len, 24), min(val_cap, 12))
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="stable_sequence_transforms",
            template_id=template_id,
            spec_name=spec_name,
            kind="pure",
            difficulty=2,
            unseen_structure=unseen_structure,
            is_g4_anchor=False,
            satisfiable=True,
            expected_disposition="solved",
            expected_rejection_boundary=None,
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=rv64,
            spec_wasm=wasm,
            authored_spec=None,
            budget=_budget_for_difficulty(2, "pure"),
            oracle_params={"mode": "adjacent_dedup_count", "max_len": max_len, "val_cap": val_cap},
            public_inputs=pub_in,
            sealed_inputs=sealed_in,
        )

    if template_id == "first_occurrence_unique_count":
        arr_var = rng.choice(["xs", "keys", "ids"])
        max_len = [18, 32, 52, 72][band] + idx * 2
        val_cap = 20 + band * 60 + idx * 7
        dom = f"forall (i in 0..len({arr_var}): ({arr_var}[i] <= {val_cap}))"
        ensure = _and_chain(
            [
                f"(result == count (i in 0..len({arr_var}): (! exists (j in 0..i: ({arr_var}[j] == {arr_var}[i])))))",
                f"(result <= len({arr_var}))",
            ]
        )
        body = (
            f"canonical\n"
            f"pure {spec_name}({arr_var} : Seq<U64>[0..{max_len}]) -> U64 {{\n"
            f"  dom {dom};\n"
            f"  accept iff true;\n"
            f"  ensure {ensure};\n"
            f"  tie unique;\n"
            f"}}\n"
        )
        rv64 = body + _render_deploy("rv64im", 32, 65536, 0, RV64_DEFAULT_MEM_BYTES)
        wasm = body + _render_deploy("wasm_int", 0, 131072, 0, WASM_PRIVATE_MEM_BYTES)
        pub_in = [
            {"input": []},
            {"input": [3, 1, 3, 2, 1, 3]},
        ]
        sealed_in = _make_dedup_vectors(rng, min(max_len, 20), min(val_cap, 12))
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="stable_sequence_transforms",
            template_id=template_id,
            spec_name=spec_name,
            kind="pure",
            difficulty=3,
            unseen_structure=unseen_structure,
            is_g4_anchor=False,
            satisfiable=True,
            expected_disposition="solved",
            expected_rejection_boundary=None,
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=rv64,
            spec_wasm=wasm,
            authored_spec=None,
            budget=_budget_for_difficulty(3, "pure"),
            oracle_params={"mode": "unique_count", "max_len": max_len, "val_cap": val_cap},
            public_inputs=pub_in,
            sealed_inputs=sealed_in,
        )

    if template_id == "bounded_clamped_fold":
        arr_var = rng.choice(["xs", "samples", "readings"])
        max_len = [28, 56, 104, 152][band] + idx * 4
        lo = 5 + band * 20 + idx * 3
        hi = lo + 40 + band * 60 + idx * 11
        dom = "true"
        clamped = (
            f"if (({arr_var}[i] < {lo})) then ({lo}) else "
            f"(if (({arr_var}[i] > {hi})) then ({hi}) else ({arr_var}[i]))"
        )
        ensure = _and_chain(
            [
                f"(result == sum (i in 0..len({arr_var}): {clamped}))",
                f"(result <= (len({arr_var}) * {hi}))",
            ]
        )
        body = (
            f"canonical\n"
            f"pure {spec_name}({arr_var} : Seq<U64>[0..{max_len}]) -> U64 {{\n"
            f"  dom {dom};\n"
            f"  accept iff true;\n"
            f"  ensure {ensure};\n"
            f"  tie unique;\n"
            f"}}\n"
        )
        rv64 = body + _render_deploy("rv64im", 24, 32768, 0, RV64_DEFAULT_MEM_BYTES)
        wasm = body + _render_deploy("wasm_int", 0, 131072, 0, WASM_PRIVATE_MEM_BYTES)
        pub_in = [
            {"input": []},
            {"input": [0, lo, (lo + hi) // 2, hi, hi + 999]},
        ]
        sealed_in = []
        for _ in range(6):
            n = rng.randint(0, min(max_len, 20))
            sealed_in.append({"input": [rng.randint(0, hi + 200) for _ in range(n)]})
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="stable_sequence_transforms",
            template_id=template_id,
            spec_name=spec_name,
            kind="pure",
            difficulty=2,
            unseen_structure=unseen_structure,
            is_g4_anchor=False,
            satisfiable=True,
            expected_disposition="solved",
            expected_rejection_boundary=None,
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=rv64,
            spec_wasm=wasm,
            authored_spec=None,
            budget=_budget_for_difficulty(2, "pure"),
            oracle_params={"mode": "clamped_sum", "max_len": max_len, "lo": lo, "hi": hi},
            public_inputs=pub_in,
            sealed_inputs=sealed_in,
        )

    if template_id == "weighted_scan_prefix_fold":
        arr_var = rng.choice(["xs", "deltas", "vals"])
        max_len = [30, 58, 106, 154][band] + idx * 4
        bias = 2 + band * 6 + (idx % 5)
        val_cap = 300 + band * 400 + idx * 29
        sat_cap = 1000 + band * 2000 + idx * 173
        dom = _and_chain(
            [
                f"(k <= len({arr_var}))",
                f"forall (i in 0..len({arr_var}): ({arr_var}[i] <= {val_cap}))",
            ]
        )
        ensure = (
            f"let (raw = sum (i in 0..k: ({arr_var}[i] + {bias}))) in "
            f"((result == if ((raw > {sat_cap})) then ({sat_cap}) else (raw)))"
        )
        body = (
            f"canonical\n"
            f"pure {spec_name}({arr_var} : Seq<U64>[0..{max_len}], k : U64) -> U64 {{\n"
            f"  dom {dom};\n"
            f"  accept iff true;\n"
            f"  ensure {ensure};\n"
            f"  tie unique;\n"
            f"}}\n"
        )
        rv64 = body + _render_deploy("rv64im", 24, 32768, 0, RV64_DEFAULT_MEM_BYTES)
        wasm = body + _render_deploy("wasm_int", 0, 131072, 0, WASM_PRIVATE_MEM_BYTES)
        pub_in = [
            {"input": [10, 20, 30, 40], "args": [2]},
            {"input": [val_cap] * 12, "args": [12]},
        ]
        sealed_in = []
        for _ in range(6):
            n = rng.randint(0, min(max_len, 20))
            k = rng.randint(0, n)
            sealed_in.append({"input": [rng.randint(0, val_cap) for _ in range(n)], "args": [k]})
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="stable_sequence_transforms",
            template_id=template_id,
            spec_name=spec_name,
            kind="pure",
            difficulty=3,
            unseen_structure=unseen_structure,
            is_g4_anchor=False,
            satisfiable=True,
            expected_disposition="solved",
            expected_rejection_boundary=None,
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=rv64,
            spec_wasm=wasm,
            authored_spec=None,
            budget=_budget_for_difficulty(3, "pure"),
            oracle_params={
                "mode": "biased_prefix_sat",
                "max_len": max_len,
                "bias": bias,
                "val_cap": val_cap,
                "sat_cap": sat_cap,
            },
            public_inputs=pub_in,
            sealed_inputs=sealed_in,
        )

    if template_id == "stable_range_filter_and_clamp":
        arr_var = rng.choice(["xs", "events", "buf"])
        max_len = [32, 60, 108, 156][band] + idx * 4
        lo = 6 + band * 24 + idx * 3
        hi = lo + 25 + band * 35 + idx * 9
        max_keep = 3 + band * 4 + (idx % 4)
        dom = "true"
        ensure = (
            f"let (matched = count (i in 0..len({arr_var}): (({arr_var}[i] >= {lo}) && ({arr_var}[i] <= {hi})))) in "
            f"(((result == if ((matched > {max_keep})) then ({max_keep}) else (matched)) && (result <= {max_keep})))"
        )
        body = (
            f"canonical\n"
            f"pure {spec_name}({arr_var} : Seq<U64>[0..{max_len}]) -> U64 {{\n"
            f"  dom {dom};\n"
            f"  accept iff true;\n"
            f"  ensure {ensure};\n"
            f"  tie unique;\n"
            f"}}\n"
        )
        rv64 = body + _render_deploy("rv64im", 24, 32768, 0, RV64_DEFAULT_MEM_BYTES)
        wasm = body + _render_deploy("wasm_int", 0, 131072, 0, WASM_PRIVATE_MEM_BYTES)
        pub_in = [
            {"input": []},
            {"input": [lo - 1, lo, (lo + hi) // 2, hi, hi + 1]},
        ]
        sealed_in = []
        for _ in range(6):
            n = rng.randint(0, min(max_len, 24))
            sealed_in.append({"input": [rng.randint(0, hi + 50) for _ in range(n)]})
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="stable_sequence_transforms",
            template_id=template_id,
            spec_name=spec_name,
            kind="pure",
            difficulty=3,
            unseen_structure=unseen_structure,
            is_g4_anchor=False,
            satisfiable=True,
            expected_disposition="solved",
            expected_rejection_boundary=None,
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=rv64,
            spec_wasm=wasm,
            authored_spec=None,
            budget=_budget_for_difficulty(3, "pure"),
            oracle_params={
                "mode": "range_filter_quota",
                "max_len": max_len,
                "lo": lo,
                "hi": hi,
                "max_keep": max_keep,
            },
            public_inputs=pub_in,
            sealed_inputs=sealed_in,
        )

    raise ValueError(f"unknown sequence template: {template_id}")


# ---------------------------------------------------------------------------
# Family 3: Bounded State Machines
# ---------------------------------------------------------------------------

def _gen_fsm_task(
    split: str,
    idx: int,
    template_id: str,
    rng: SplitMix64,
    *,
    unseen_structure: bool,
) -> GeneratedTask:
    tag = split[:4]
    band = SPLIT_BAND[split]
    task_id = f"{tag}_fsm_{idx:02d}_{template_id}"
    spec_name = _opaque_spec_name(split, task_id)

    if template_id in ("bounded_counter_fsm", "bounded_counter_dec_reset_fsm"):
        limit_val = 200 + band * 1000 + idx * 67
        max_limit = max(limit_val * 10, 100000)
        delta_cap = min(limit_val, 30 + band * 50 + idx * 7)
        has_dec_reset = template_id == "bounded_counter_dec_reset_fsm"
        handlers = [
            (
                "  on inc(delta : U64) -> Result<U64, U64> {\n"
                f"    dom (delta <= {delta_cap});\n"
                "    accept iff ((count + delta) <= limit);\n"
                "    changes only count;\n"
                "    emit ticked(next(count));\n"
                "    ensure ((result == next(count)) && (next(count) == (old(count) + delta)));\n"
                "  }"
            )
        ]
        if has_dec_reset:
            handlers.append(
                "  on dec(delta : U64) -> Result<U64, U64> {\n"
                f"    dom ((delta >= 1) && (delta <= {delta_cap}));\n"
                "    accept iff (delta <= count);\n"
                "    changes only count;\n"
                "    emit ;\n"
                "    ensure ((result == next(count)) && (next(count) == (old(count) - delta)));\n"
                "  }"
            )
            handlers.append(
                "  on reset() -> Result<U64, U64> {\n"
                "    dom true;\n"
                "    accept iff (count > 0);\n"
                "    changes only count;\n"
                "    emit cleared(old(count));\n"
                "    ensure ((result == old(count)) && (next(count) == 0));\n"
                "  }"
            )
        else:
            handlers.append(
                "  on read() -> Result<U64, U64> {\n"
                "    dom true;\n"
                "    accept iff true;\n"
                "    changes only ;\n"
                "    emit ;\n"
                "    ensure (result == old(count));\n"
                "  }"
            )
        body = (
            f"canonical\n"
            f"transition {spec_name} {{\n"
            f"  state durable count : U64 = 0;\n"
            f"  state durable limit : U64 = {limit_val};\n"
            + "\n".join(handlers)
            + "\n"
            f"  invariant ((count <= limit) && (limit <= {max_limit}));\n"
            f"  conserve limit;\n"
            f"}}\n"
        )
        rv64 = body + _render_deploy("rv64im", 8, 4096, 1, RV64_FSM_MEM_BYTES)
        wasm = body + _render_deploy("wasm_int", 0, 32768, 1, WASM_PRIVATE_MEM_BYTES)
        pub_in = [
            {"state": [0, limit_val], "cmd": "inc", "args": [min(10, delta_cap)]},
            {"state": [limit_val, limit_val], "cmd": "inc", "args": [1]},
        ]
        sealed_in = [
            {"state": [0, limit_val], "cmd": "inc", "args": [0]},
            {"state": [0, limit_val], "cmd": "inc", "args": [delta_cap]},
            {"state": [limit_val - 1, limit_val], "cmd": "inc", "args": [2]},
        ]
        if has_dec_reset:
            sealed_in.extend(
                [
                    {"state": [min(20, limit_val), limit_val], "cmd": "dec", "args": [5]},
                    {"state": [3, limit_val], "cmd": "dec", "args": [5]},
                    {"state": [min(15, limit_val), limit_val], "cmd": "reset", "args": []},
                    {"state": [0, limit_val], "cmd": "reset", "args": []},
                ]
            )
        else:
            sealed_in.append({"state": [min(17, limit_val), limit_val], "cmd": "read", "args": []})
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="bounded_state_machines",
            template_id=template_id,
            spec_name=spec_name,
            kind="transition",
            difficulty=2 if has_dec_reset else 1,
            unseen_structure=unseen_structure,
            is_g4_anchor=False,
            satisfiable=True,
            expected_disposition="solved",
            expected_rejection_boundary=None,
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=rv64,
            spec_wasm=wasm,
            authored_spec=None,
            budget=_budget_for_difficulty(2 if has_dec_reset else 1, "transition"),
            oracle_params={
                "mode": "counter_fsm",
                "limit": limit_val,
                "max_limit": max_limit,
                "delta_cap": delta_cap,
                "has_dec_reset": has_dec_reset,
            },
            public_inputs=pub_in,
            sealed_inputs=sealed_in,
        )

    if template_id == "conservative_ledger_fsm":
        n_accts = [3, 4, 5, 6][(band + idx) % 4]
        base_bal = 100 + band * 150 + idx * 23
        init_bals = [base_bal + j * (15 + band * 7) for j in range(n_accts)]
        total_supply = sum(init_bals)
        min_amt = 1 + band * 3 + (idx % 3)
        names = [f"bal{i}" for i in range(n_accts)]
        states_str = "\n".join(f"  state durable {nm} : U64 = {v};" for nm, v in zip(names, init_bals))
        bal_checks = _if_acct_chain("src", [f"(amt <= {nm})" for nm in names])
        updates = [
            f"(next({nm}) == ((old({nm}) - if ((src == {i})) then (amt) else (0)) + if ((dst == {i})) then (amt) else (0)))"
            for i, nm in enumerate(names)
        ]
        bal_read = _if_acct_chain("acct", [f"old({nm})" for nm in names])
        sum_expr = _sum_chain(names)
        changes_csv = ", ".join(names)
        body = (
            f"canonical\n"
            f"transition {spec_name} {{\n"
            f"{states_str}\n"
            f"  on transfer(src : U64, dst : U64, amt : U64) -> Result<U64, U64> {{\n"
            f"    dom ((src < {n_accts}) && ((dst < {n_accts}) && (amt <= {total_supply})));\n"
            f"    accept iff ((src != dst) && ((amt >= {min_amt}) && {bal_checks}));\n"
            f"    changes only {changes_csv};\n"
            f"    emit transferred(src, dst, amt);\n"
            f"    ensure {_and_chain(['(result == amt)', *updates])};\n"
            f"  }}\n"
            f"  on balance(acct : U64) -> Result<U64, U64> {{\n"
            f"    dom (acct < {n_accts});\n"
            f"    accept iff true;\n"
            f"    changes only ;\n"
            f"    emit ;\n"
            f"    ensure (result == {bal_read});\n"
            f"  }}\n"
            f"  invariant ({sum_expr} == {total_supply});\n"
            f"  conserve {sum_expr};\n"
            f"}}\n"
        )
        rv64 = body + _render_deploy("rv64im", 8, 8192, 1, RV64_FSM_MEM_BYTES)
        wasm = body + _render_deploy("wasm_int", 0, 65536, 1, WASM_PRIVATE_MEM_BYTES)
        pub_in = [
            {"state": init_bals, "cmd": "transfer", "args": [0, 1, min_amt]},
            {"state": init_bals, "cmd": "transfer", "args": [0, 0, min_amt]},
            {"state": init_bals, "cmd": "balance", "args": [1]},
        ]
        sealed_in = [
            {"state": init_bals, "cmd": "transfer", "args": [0, n_accts - 1, init_bals[0]]},
            {"state": init_bals, "cmd": "transfer", "args": [0, 1, init_bals[0] + 1]},
            {"state": init_bals, "cmd": "transfer", "args": [1, 2, max(0, min_amt - 1)]},
            {"state": init_bals, "cmd": "balance", "args": [n_accts - 1]},
        ]
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="bounded_state_machines",
            template_id=template_id,
            spec_name=spec_name,
            kind="transition",
            difficulty=2,
            unseen_structure=unseen_structure,
            is_g4_anchor=False,
            satisfiable=True,
            expected_disposition="solved",
            expected_rejection_boundary=None,
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=rv64,
            spec_wasm=wasm,
            authored_spec=None,
            budget=_budget_for_difficulty(2, "transition"),
            oracle_params={
                "mode": "ledger_fsm",
                "n_accts": n_accts,
                "init_bals": init_bals,
                "total_supply": total_supply,
                "min_amt": min_amt,
            },
            public_inputs=pub_in,
            sealed_inputs=sealed_in,
        )

    if template_id == "bitset_slot_allocator_fsm":
        band_widths = {
            0: [8, 12, 16],
            1: [10, 18, 26, 34],
            2: [14, 22, 30, 38],
            3: [20, 28, 36, 44],
        }
        width_slot = 0 if idx < 6 else 1
        width = band_widths[band][width_slot]
        full_mask = (1 << width) - 1
        tie = rng.choice(["smallest", "largest"])
        strict_release = bool(rng.randint(0, 1))
        if tie == "smallest":
            tie_q = "forall (j in 0..result: (((old(taken) >> j) & 1) == 1))"
        else:
            tie_q = f"forall (j in (result + 1)..{width}: (((old(taken) >> j) & 1) == 1))"
        rel_accept = "(((taken >> slot) & 1) == 1)" if strict_release else "true"
        rel_next = (
            "(old(taken) ^ (1 << slot))"
            if strict_release
            else "if ((((old(taken) >> slot) & 1) == 1)) then ((old(taken) ^ (1 << slot))) else (old(taken))"
        )
        inv = "true" if width == 64 else f"(taken <= {full_mask})"
        body = (
            f"canonical\n"
            f"transition {spec_name} {{\n"
            f"  state durable taken : U64 = 0;\n"
            f"  on reserve() -> Result<U64, U64> {{\n"
            f"    dom true;\n"
            f"    accept iff (taken != {full_mask});\n"
            f"    changes only taken;\n"
            f"    emit ;\n"
            f"    ensure ((result < {width}) && ((((old(taken) >> result) & 1) == 0) && ({tie_q} && (next(taken) == (old(taken) | (1 << result))))));\n"
            f"  }}\n"
            f"  on release(slot : U64) -> Result<U64, U64> {{\n"
            f"    dom (slot < {width});\n"
            f"    accept iff {rel_accept};\n"
            f"    changes only taken;\n"
            f"    emit ;\n"
            f"    ensure ((result == 0) && (next(taken) == {rel_next}));\n"
            f"  }}\n"
            f"  invariant {inv};\n"
            f"}}\n"
        )
        rv64 = body + _render_deploy("rv64im", 0, 65536, 0, RV64_FSM_MEM_BYTES)
        wasm = body + _render_deploy("wasm_int", 0, 65536, 0, WASM_PRIVATE_MEM_BYTES)
        pub_in = [
            {"state": [0], "cmd": "reserve", "args": []},
            {"state": [full_mask], "cmd": "reserve", "args": []},
            {"state": [1], "cmd": "release", "args": [0]},
        ]
        sealed_in = [
            {"state": [0b1011 & full_mask], "cmd": "reserve", "args": []},
            {"state": [full_mask ^ (1 << (width - 1))], "cmd": "reserve", "args": []},
            {"state": [0], "cmd": "release", "args": [0]},
            {"state": [full_mask], "cmd": "release", "args": [width - 1]},
        ]
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="bounded_state_machines",
            template_id=template_id,
            spec_name=spec_name,
            kind="transition",
            difficulty=2 if (tie == "smallest" and not strict_release) else 3,
            unseen_structure=unseen_structure,
            is_g4_anchor=False,
            satisfiable=True,
            expected_disposition="solved",
            expected_rejection_boundary=None,
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=rv64,
            spec_wasm=wasm,
            authored_spec=None,
            budget=_budget_for_difficulty(3 if tie == "largest" else 2, "transition"),
            oracle_params={
                "mode": "bitset_allocator",
                "width": width,
                "full_mask": full_mask,
                "tie": tie,
                "strict_release": strict_release,
            },
            public_inputs=pub_in,
            sealed_inputs=sealed_in,
        )

    if template_id == "bounded_lease_fsm":
        max_tick = 10000 + band * 30000 + idx * 1777
        max_ttl = 100 + band * 150 + idx * 23
        max_step = 25 + band * 35 + idx * 7
        body = (
            f"canonical\n"
            f"transition {spec_name} {{\n"
            f"  state durable holder : U64 = 0;\n"
            f"  state durable lease_epoch : U64 = 0;\n"
            f"  state durable lease_expiry : U64 = 0;\n"
            f"  state durable current_tick : U64 = 0;\n"
            f"  state durable current_epoch : U64 = 1;\n"
            f"  on acquire(holder_id : U64, ttl : U64) -> Result<U64, U64> {{\n"
            f"    dom ((holder_id >= 1) && ((ttl >= 1) && (ttl <= {max_ttl})));\n"
            f"    accept iff ((holder == 0) || (current_tick >= lease_expiry));\n"
            f"    changes only holder, lease_epoch, lease_expiry;\n"
            f"    emit acquired(holder_id, old(current_epoch), ttl);\n"
            f"    ensure ((result == (old(current_tick) + ttl)) && ((next(holder) == holder_id) && ((next(lease_epoch) == old(current_epoch)) && (next(lease_expiry) == (old(current_tick) + ttl)))));\n"
            f"  }}\n"
            f"  on authorize(holder_id : U64, req_epoch : U64) -> Result<U64, U64> {{\n"
            f"    dom ((holder_id >= 1) && (req_epoch >= 1));\n"
            f"    accept iff ((holder == holder_id) && ((lease_epoch == req_epoch) && (current_tick < lease_expiry)));\n"
            f"    changes only ;\n"
            f"    emit ;\n"
            f"    ensure (result == old(lease_expiry));\n"
            f"  }}\n"
            f"  on tick(step : U64) -> Result<U64, U64> {{\n"
            f"    dom ((step >= 1) && (step <= {max_step}));\n"
            f"    accept iff ((current_tick + step) <= {max_tick});\n"
            f"    changes only current_tick;\n"
            f"    emit ;\n"
            f"    ensure ((result == next(current_tick)) && (next(current_tick) == (old(current_tick) + step)));\n"
            f"  }}\n"
            f"  on release(holder_id : U64) -> Result<U64, U64> {{\n"
            f"    dom (holder_id >= 1);\n"
            f"    accept iff (holder == holder_id);\n"
            f"    changes only holder, lease_epoch, lease_expiry;\n"
            f"    emit released(holder_id);\n"
            f"    ensure ((result == 1) && ((next(holder) == 0) && ((next(lease_epoch) == 0) && (next(lease_expiry) == 0))));\n"
            f"  }}\n"
            f"  invariant ((current_epoch >= 1) && ((current_tick <= {max_tick}) && (((holder == 0) -> ((lease_epoch == 0) && (lease_expiry == 0))) && ((holder > 0) -> ((lease_epoch == current_epoch) && (lease_expiry <= {max_tick + max_ttl}))))));\n"
            f"  conserve current_epoch;\n"
            f"}}\n"
        )
        rv64 = body + _render_deploy("rv64im", 8, 8192, 1, RV64_FSM_MEM_BYTES)
        wasm = body + _render_deploy("wasm_int", 0, 65536, 1, WASM_PRIVATE_MEM_BYTES)
        pub_in = [
            {"state": [0, 0, 0, 0, 1], "cmd": "acquire", "args": [7, 10]},
            {"state": [7, 1, 10, 5, 1], "cmd": "authorize", "args": [7, 1]},
            {"state": [7, 1, 10, 10, 1], "cmd": "authorize", "args": [7, 1]},
        ]
        sealed_in = [
            {"state": [7, 1, 10, 5, 1], "cmd": "acquire", "args": [8, 10]},
            {"state": [7, 1, 10, 10, 1], "cmd": "acquire", "args": [8, 20]},
            {"state": [7, 1, 10, 5, 1], "cmd": "tick", "args": [5]},
            {"state": [7, 1, 10, max_tick, 1], "cmd": "tick", "args": [1]},
            {"state": [7, 1, 10, 5, 1], "cmd": "release", "args": [7]},
            {"state": [7, 1, 10, 5, 1], "cmd": "release", "args": [9]},
        ]
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="bounded_state_machines",
            template_id=template_id,
            spec_name=spec_name,
            kind="transition",
            difficulty=3,
            unseen_structure=unseen_structure,
            is_g4_anchor=False,
            satisfiable=True,
            expected_disposition="solved",
            expected_rejection_boundary=None,
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=rv64,
            spec_wasm=wasm,
            authored_spec=None,
            budget=_budget_for_difficulty(3, "transition"),
            oracle_params={
                "mode": "lease_fsm",
                "max_tick": max_tick,
                "max_ttl": max_ttl,
                "max_step": max_step,
            },
            public_inputs=pub_in,
            sealed_inputs=sealed_in,
        )

    if template_id == "quota_escrow_fsm":
        cap = 400 + band * 1200 + idx * 97
        min_hold = 1 + band * 3 + (idx % 3)
        body = (
            f"canonical\n"
            f"transition {spec_name} {{\n"
            f"  state durable available : U64 = {cap};\n"
            f"  state durable reserved : U64 = 0;\n"
            f"  state durable committed : U64 = 0;\n"
            f"  on hold(amt : U64) -> Result<U64, U64> {{\n"
            f"    dom (amt <= {cap});\n"
            f"    accept iff ((amt >= {min_hold}) && (amt <= available));\n"
            f"    changes only available, reserved;\n"
            f"    emit held(amt);\n"
            f"    ensure ((result == next(reserved)) && ((next(available) == (old(available) - amt)) && (next(reserved) == (old(reserved) + amt))));\n"
            f"  }}\n"
            f"  on commit(amt : U64) -> Result<U64, U64> {{\n"
            f"    dom (amt <= {cap});\n"
            f"    accept iff ((amt >= 1) && (amt <= reserved));\n"
            f"    changes only reserved, committed;\n"
            f"    emit settled(amt);\n"
            f"    ensure ((result == next(committed)) && ((next(reserved) == (old(reserved) - amt)) && (next(committed) == (old(committed) + amt))));\n"
            f"  }}\n"
            f"  on cancel(amt : U64) -> Result<U64, U64> {{\n"
            f"    dom (amt <= {cap});\n"
            f"    accept iff ((amt >= 1) && (amt <= reserved));\n"
            f"    changes only available, reserved;\n"
            f"    emit cancelled(amt);\n"
            f"    ensure ((result == next(available)) && ((next(reserved) == (old(reserved) - amt)) && (next(available) == (old(available) + amt))));\n"
            f"  }}\n"
            f"  invariant (((available + reserved) + committed) == {cap});\n"
            f"  conserve ((available + reserved) + committed);\n"
            f"}}\n"
        )
        rv64 = body + _render_deploy("rv64im", 8, 8192, 1, RV64_FSM_MEM_BYTES)
        wasm = body + _render_deploy("wasm_int", 0, 65536, 1, WASM_PRIVATE_MEM_BYTES)
        pub_in = [
            {"state": [cap, 0, 0], "cmd": "hold", "args": [min_hold]},
            {"state": [cap - 50, 50, 0], "cmd": "commit", "args": [20]},
        ]
        sealed_in = [
            {"state": [cap, 0, 0], "cmd": "hold", "args": [cap]},
            {"state": [10, cap - 10, 0], "cmd": "hold", "args": [11]},
            {"state": [cap - 40, 40, 0], "cmd": "cancel", "args": [15]},
            {"state": [cap - 40, 40, 0], "cmd": "commit", "args": [41]},
        ]
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="bounded_state_machines",
            template_id=template_id,
            spec_name=spec_name,
            kind="transition",
            difficulty=3,
            unseen_structure=unseen_structure,
            is_g4_anchor=False,
            satisfiable=True,
            expected_disposition="solved",
            expected_rejection_boundary=None,
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=rv64,
            spec_wasm=wasm,
            authored_spec=None,
            budget=_budget_for_difficulty(3, "transition"),
            oracle_params={"mode": "quota_escrow", "cap": cap, "min_hold": min_hold},
            public_inputs=pub_in,
            sealed_inputs=sealed_in,
        )

    raise ValueError(f"unknown fsm template: {template_id}")


# ---------------------------------------------------------------------------
# Negative / Unsupported / Refutable Case Generators
# ---------------------------------------------------------------------------

def _gen_negative_task(
    split: str,
    idx: int,
    neg_kind: str,
    rng: SplitMix64,
) -> GeneratedTask:
    tag = split[:4]
    band = SPLIT_BAND[split]
    task_id = f"{tag}_neg_{idx:02d}_{neg_kind}"
    spec_name = _opaque_spec_name(split, task_id)
    budget = _budget_for_difficulty(1, "pure")

    if neg_kind == "refutable_pigeonhole_order":
        k = 4 + band
        bound = k - 2
        body = (
            f"canonical\n"
            f"pure {spec_name}(limit : U64) -> Seq<U64>[{k}..{k}] {{\n"
            f"  dom (limit == {bound});\n"
            f"  accept iff true;\n"
            f"  ensure (forall (i in 0..{k}: (result[i] <= limit)) && forall (i in 0..{k - 1}: (result[i] < result[(i + 1)])));\n"
            f"  tie any;\n"
            f"}}\n"
        )
        rv64 = body + _render_deploy("rv64im", 8, 256, 0, RV64_DEFAULT_MEM_BYTES)
        wasm = body + _render_deploy("wasm_int", 0, 512, 0, WASM_PRIVATE_MEM_BYTES)
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="negative_refusal",
            template_id=neg_kind,
            spec_name=spec_name,
            kind="pure",
            difficulty=2,
            unseen_structure=True,
            is_g4_anchor=False,
            satisfiable=False,
            expected_disposition="refuted",
            expected_rejection_boundary="admission",
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=rv64,
            spec_wasm=wasm,
            authored_spec=None,
            budget=budget,
            oracle_params={"neg_kind": neg_kind, "k": k, "bound": bound},
            public_inputs=[],
            sealed_inputs=[],
        )

    if neg_kind == "refutable_rle_impossible_bound":
        max_runs = 48 + band * 32
        max_len = max_runs * 2
        body = (
            f"canonical\n"
            f"pure {spec_name}(raw : Seq<U8>[0..{max_len}]) -> U64 {{\n"
            f"  dom forall (i in 0..len(raw): (raw[i] <= 255));\n"
            f"  accept iff true;\n"
            f"  ensure ((result <= {max_runs}) && if ((len(raw) == 0)) then ((result == 0)) else ((result >= (1 + count (i in 0..(len(raw) - 1): (raw[i] != raw[(i + 1)]))))));\n"
            f"  tie smallest;\n"
            f"}}\n"
        )
        rv64 = body + _render_deploy("rv64im", 24, 64, 0, RV64_DEFAULT_MEM_BYTES)
        wasm = body + _render_deploy("wasm_int", 0, 16384, 0, WASM_PRIVATE_MEM_BYTES)
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="negative_refusal",
            template_id=neg_kind,
            spec_name=spec_name,
            kind="pure",
            difficulty=2,
            unseen_structure=True,
            is_g4_anchor=False,
            satisfiable=False,
            expected_disposition="refuted",
            expected_rejection_boundary="admission",
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=rv64,
            spec_wasm=wasm,
            authored_spec=None,
            budget=budget,
            oracle_params={"neg_kind": neg_kind, "max_runs": max_runs, "max_len": max_len},
            public_inputs=[],
            sealed_inputs=[],
        )

    if neg_kind == "refutable_contradictory_ensure":
        dom_cap = 500 + band * 400
        lo = 8 + band * 11
        hi = lo + 12 + band * 9
        body = (
            f"canonical\n"
            f"pure {spec_name}(x : U64) -> U64 {{\n"
            f"  dom (x <= {dom_cap});\n"
            f"  accept iff true;\n"
            f"  ensure ((result < {lo}) && (result > {hi}));\n"
            f"  tie unique;\n"
            f"}}\n"
        )
        rv64 = body + _render_deploy("rv64im", 4, 64, 0, RV64_FSM_MEM_BYTES)
        wasm = body + _render_deploy("wasm_int", 0, 128, 0, WASM_PRIVATE_MEM_BYTES)
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="negative_refusal",
            template_id=neg_kind,
            spec_name=spec_name,
            kind="pure",
            difficulty=1,
            unseen_structure=False,
            is_g4_anchor=False,
            satisfiable=False,
            expected_disposition="refuted",
            expected_rejection_boundary="admission",
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=rv64,
            spec_wasm=wasm,
            authored_spec=None,
            budget=budget,
            oracle_params={"neg_kind": neg_kind, "dom_cap": dom_cap, "lo": lo, "hi": hi},
            public_inputs=[],
            sealed_inputs=[],
        )

    if neg_kind == "refutable_impossible_conservation":
        b0 = 110 + band * 45
        b1 = 130 + band * 55
        bad_total = b0 + b1 + 37 + band * 19
        body = (
            f"canonical\n"
            f"transition {spec_name} {{\n"
            f"  state durable bal0 : U64 = {b0};\n"
            f"  state durable bal1 : U64 = {b1};\n"
            f"  on transfer(amt : U64) -> Result<U64, U64> {{\n"
            f"    dom (amt <= {b0});\n"
            f"    accept iff ((amt >= 1) && (amt <= bal0));\n"
            f"    changes only bal0, bal1;\n"
            f"    emit ;\n"
            f"    ensure ((result == amt) && ((next(bal0) == (old(bal0) - amt)) && (next(bal1) == (old(bal1) + amt))));\n"
            f"  }}\n"
            f"  invariant ((bal0 + bal1) == {bad_total});\n"
            f"  conserve (bal0 + bal1);\n"
            f"}}\n"
        )
        rv64 = body + _render_deploy("rv64im", 8, 256, 0, RV64_FSM_MEM_BYTES)
        wasm = body + _render_deploy("wasm_int", 0, 512, 0, WASM_PRIVATE_MEM_BYTES)
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="negative_refusal",
            template_id=neg_kind,
            spec_name=spec_name,
            kind="transition",
            difficulty=2,
            unseen_structure=True,
            is_g4_anchor=False,
            satisfiable=False,
            expected_disposition="refuted",
            expected_rejection_boundary="admission",
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=rv64,
            spec_wasm=wasm,
            authored_spec=None,
            budget=budget,
            oracle_params={"neg_kind": neg_kind, "b0": b0, "b1": b1, "bad_total": bad_total},
            public_inputs=[],
            sealed_inputs=[],
        )

    if neg_kind == "unsupported_zero_budget":
        min_n = 1 + band
        max_n = 32 + band * 16
        src = (
            f"spec {spec_name} {{\n"
            f'  label "Contract {spec_name}"\n'
            f"  input xs : Array<U64>[{min_n}..{max_n}]\n"
            f"  output total : U64\n"
            f"  ensure total == sum(xs)\n"
            f"  budget steps <= 0\n"
            f"}}\n"
        )
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="negative_refusal",
            template_id=neg_kind,
            spec_name=spec_name,
            kind="pure",
            difficulty=1,
            unseen_structure=False,
            is_g4_anchor=False,
            satisfiable=False,
            expected_disposition="unsupported",
            expected_rejection_boundary="source",
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=src,
            spec_wasm=src,
            authored_spec=None,
            budget=budget,
            oracle_params={"neg_kind": neg_kind, "min_n": min_n, "max_n": max_n},
            public_inputs=[],
            sealed_inputs=[],
        )

    if neg_kind == "unsupported_forbidden_float":
        float_lit = ["3.14", "2.71", "1.41", "6.28"][band]
        dom_cap = 100 + band * 100
        body = (
            f"canonical\n"
            f"pure {spec_name}(a : U64) -> U64 {{\n"
            f"  dom (a <= {dom_cap});\n"
            f"  accept iff true;\n"
            f"  ensure (result == {float_lit});\n"
            f"  tie smallest;\n"
            f"}}\n"
        )
        rv64 = body + _render_deploy("rv64im", 4, 64, 0, RV64_FSM_MEM_BYTES)
        wasm = body + _render_deploy("wasm_int", 0, 64, 0, WASM_PRIVATE_MEM_BYTES)
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="negative_refusal",
            template_id=neg_kind,
            spec_name=spec_name,
            kind="pure",
            difficulty=1,
            unseen_structure=False,
            is_g4_anchor=False,
            satisfiable=False,
            expected_disposition="unsupported",
            expected_rejection_boundary="source",
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=rv64,
            spec_wasm=wasm,
            authored_spec=None,
            budget=budget,
            oracle_params={"neg_kind": neg_kind, "float_lit": float_lit, "dom_cap": dom_cap},
            public_inputs=[],
            sealed_inputs=[],
        )

    if neg_kind == "unsupported_unknown_target":
        bad_target = ["quantum_unverified_v0", "fpga_synth_beta", "x86_64_unproved", "asic_custom_v1"][band]
        cap = 300 + band * 250
        op = "<=" if (band % 2 == 0) else ">="
        tie = ["smallest", "largest", "any", "smallest"][band]
        body = (
            f"canonical\n"
            f"pure {spec_name}(a : U64, b : U64) -> U64 {{\n"
            f"  dom ((a <= {cap}) && (b <= {cap}));\n"
            f"  accept iff true;\n"
            f"  ensure ((result {op} a) && ((result {op} b) && ((result == a) || (result == b))));\n"
            f"  tie {tie};\n"
            f"}}\n"
        )
        bad_spec = body + _render_deploy(bad_target, 4, 64, 0, RV64_FSM_MEM_BYTES)
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="negative_refusal",
            template_id=neg_kind,
            spec_name=spec_name,
            kind="pure",
            difficulty=1,
            unseen_structure=False,
            is_g4_anchor=False,
            satisfiable=False,
            expected_disposition="unsupported",
            expected_rejection_boundary="deploy",
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=bad_spec,
            spec_wasm=bad_spec,
            authored_spec=None,
            budget=budget,
            oracle_params={"neg_kind": neg_kind, "bad_target": bad_target, "cap": cap, "op": op, "tie": tie},
            public_inputs=[],
            sealed_inputs=[],
        )

    if neg_kind == "refutable_vacuous_guard":
        min_n = 1 + band
        max_n = 48 + band * 16
        src = (
            f"spec {spec_name} {{\n"
            f'  label "Contract {spec_name}"\n'
            f"  input xs : Array<U64>[{min_n}..{max_n}]\n"
            f"  output idx : U64\n"
            f"  ensure idx < 0\n"
            f"  budget steps <= 10 * len(xs) + 10\n"
            f"}}\n"
        )
        return GeneratedTask(
            task_id=task_id,
            split=split,
            family="negative_refusal",
            template_id=neg_kind,
            spec_name=spec_name,
            kind="pure",
            difficulty=1,
            unseen_structure=False,
            is_g4_anchor=False,
            satisfiable=False,
            expected_disposition="refuted",
            expected_rejection_boundary="source",
            expected_targets=("rv64im", "wasm_int"),
            spec_rv64=src,
            spec_wasm=src,
            authored_spec=None,
            budget=budget,
            oracle_params={"neg_kind": neg_kind, "min_n": min_n, "max_n": max_n},
            public_inputs=[],
            sealed_inputs=[],
        )

    raise ValueError(f"unknown negative task kind: {neg_kind}")


# ---------------------------------------------------------------------------
# G4 Public Calibration Anchor Tasks (ONLY in public_calibration split!)
# ---------------------------------------------------------------------------

def build_g4_anchor_calibration_tasks() -> List[GeneratedTask]:
    """Build the 3 pinned G4 dual-target calibration anchors (1 per family) plus 1 authored
    certification calibration task. Strictly confined to `public_calibration` and explicitly
    tagged `is_g4_anchor=True` so blind synthesis qualification NEVER credits anchor lookup."""

    # Anchor 1 (Family 1): canonical search_argmin (two-target rv64im + wasm_int via WrelaIR)
    argmin_body = (
        "canonical\n"
        "pure search_argmin(xs : Seq<U64>[1..1024]) -> U64 {\n"
        "  dom true;\n"
        "  accept iff true;\n"
        "  ensure ((result < len(xs)) && (forall (j in 0..len(xs): (xs[result] <= xs[j])) "
        "&& forall (j in 0..result: (xs[result] < xs[j]))));\n"
        "  tie smallest;\n"
        "}\n"
    )
    t_argmin = GeneratedTask(
        task_id="publ_sel_00_anchor_search_argmin",
        split="public_calibration",
        family="selection_with_ties",
        template_id="anchor_search_argmin",
        spec_name="search_argmin",
        kind="pure",
        difficulty=1,
        unseen_structure=False,
        is_g4_anchor=True,
        satisfiable=True,
        expected_disposition="solved",
        expected_rejection_boundary=None,
        expected_targets=("rv64im", "wasm_int"),
        spec_rv64=argmin_body + _render_deploy("rv64im", 0, 65536, 0, RV64_DEFAULT_MEM_BYTES),
        spec_wasm=argmin_body + _render_deploy("wasm_int", 0, 131072, 0, WASM_PRIVATE_MEM_BYTES),
        authored_spec=None,
        budget=_budget_for_difficulty(1, "pure"),
        oracle_params={"mode": "argmin", "tie": "smallest", "min_len": 1, "max_len": 1024, "val_cap": None},
        public_inputs=[
            {"input": [9, 3, 7, 3, 5]},
            {"input": [42]},
            {"input": [100, 50, 25, 25, 25]},
        ],
        sealed_inputs=[
            {"input": [0]},
            {"input": [5, 5, 5, 5]},
            {"input": [18446744073709551615, 10, 10, 1]},
            {"input": [7, 6, 5, 4, 3, 2, 1, 1]},
            {"input": [12, 3, 99, 3, 2, 2, 8]},
        ],
        g4_anchor_ref={
            "fixture_kind": "wrela_ir_dual_target",
            "app_name": "search_argmin",
            "prooflib_chain": [
                ("WrelaIR", "cas_seed/ir/WrelaIR.lean"),
                ("WrelaIRSpecLib", "cas_seed/ir/WrelaIRSpecLib.lean"),
                ("WrelaIRToRv64", "cas_seed/ir/WrelaIRToRv64.lean"),
                ("WrelaIRToWasm", "cas_seed/targets/wasm/ir_lowering/WrelaIRToWasm.lean"),
            ],
            "rv64_spec": "cas_seed/ir/fixtures/search_argmin/spec.wrela",
            "rv64_solution": "cas_seed/ir/fixtures/search_argmin/Solution.lean",
            "wasm_spec": "cas_seed/targets/wasm/ir_lowering/fixtures/search_argmin/spec.wrela",
            "wasm_challenge": "cas_seed/targets/wasm/ir_lowering/fixtures/search_argmin/Challenge.lean",
            "wasm_solution": "cas_seed/targets/wasm/ir_lowering/fixtures/search_argmin/Solution.lean",
            "wasm_cost": "0,59466,0,6154,0,6157,0,0",
        },
    )

    # Anchor 1b (Family 1 authored certified calibration): generic_min_u64 (rv64im certified authored)
    min_u64_body = (
        "canonical\n"
        "pure min_u64(a : U64, b : U64) -> U64 {\n"
        "  dom true;\n"
        "  accept iff true;\n"
        "  ensure ((result <= a) && ((result <= b) && ((result == a) || (result == b))));\n"
        "  tie smallest;\n"
        "}\n"
    )
    min_u64_authored = (
        "template MinPair<T> {\n"
        "  pure min_pair(a : T, b : T) -> T {\n"
        "    dom true\n"
        "    accept iff true\n"
        "    ensure (result <= a) && ((result <= b) && ((result == a) || (result == b)))\n"
        "    tie smallest\n"
        "  }\n"
        "}\n\n"
        "instantiate MinPair<U64> as min_u64 {\n"
        "  deploy {\n"
        "    checker_version 1;\n"
        "    target rv64im;\n"
        "    budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64;\n"
        "    max_effects <= 0;\n"
        "    max_mem_bytes <= 4096;\n"
        "    memory_mode private;\n"
        "  }\n"
        "}\n"
    )
    t_min_authored = GeneratedTask(
        task_id="publ_sel_01_anchor_min_u64_authored",
        split="public_calibration",
        family="selection_with_ties",
        template_id="anchor_min_u64_authored",
        spec_name="min_u64",
        kind="pure",
        difficulty=1,
        unseen_structure=False,
        is_g4_anchor=True,
        satisfiable=True,
        expected_disposition="solved",
        expected_rejection_boundary=None,
        expected_targets=("rv64im", "wasm_int"),
        spec_rv64=min_u64_body + _render_deploy("rv64im", 4, 64, 0, RV64_FSM_MEM_BYTES),
        spec_wasm=min_u64_body + _render_deploy("wasm_int", 0, 64, 0, WASM_PRIVATE_MEM_BYTES),
        authored_spec=min_u64_authored,
        budget=_budget_for_difficulty(1, "pure"),
        oracle_params={"mode": "min2", "tie": "smallest"},
        public_inputs=[
            {"args": [7, 3]},
            {"args": [0, 0]},
        ],
        sealed_inputs=[
            {"args": [3, 7]},
            {"args": [18446744073709551615, 42]},
            {"args": [42, 42]},
            {"args": [100, 99]},
        ],
        g4_anchor_ref={
            "fixture_kind": "canonical_authored_rv64_only",
            "rv64_authored": "cas_seed/canonical/authored/generic_min_u64/authored.wrela",
            "rv64_spec": "cas_seed/canonical/min_u64/spec.wrela",
            "rv64_bin": "cas_seed/canonical/min_u64/prog.bin",
            "rv64_cost_file": "cas_seed/canonical/min_u64/cost.txt",
            "rv64_solution": "cas_seed/canonical/min_u64/Solution.lean",
        },
    )

    # Anchor 2 (Family 2): canonical stable_filter (two-target rv64im + wasm_int via FamilyCanonSpecLib)
    filter_body = (
        "canonical\n"
        "pure stable_filter(frame : Seq<U64>[1..33]) -> U64 {\n"
        "  dom true;\n"
        "  accept iff true;\n"
        "  ensure ((result == count (i in 1..len(frame): (frame[i] >= frame[0]))) && (result < len(frame)));\n"
        "  tie unique;\n"
        "}\n"
    )
    t_filter = GeneratedTask(
        task_id="publ_seq_00_anchor_stable_filter",
        split="public_calibration",
        family="stable_sequence_transforms",
        template_id="anchor_stable_filter",
        spec_name="stable_filter",
        kind="pure",
        difficulty=1,
        unseen_structure=False,
        is_g4_anchor=True,
        satisfiable=True,
        expected_disposition="solved",
        expected_rejection_boundary=None,
        expected_targets=("rv64im", "wasm_int"),
        spec_rv64=filter_body + _render_deploy("rv64im", 0, 8192, 0, RV64_DEFAULT_MEM_BYTES),
        spec_wasm=filter_body + _render_deploy("wasm_int", 0, 32768, 0, WASM_PRIVATE_MEM_BYTES),
        authored_spec=None,
        budget=_budget_for_difficulty(1, "pure"),
        oracle_params={"mode": "frame_filter_count", "op": ">=", "val_cap": None},
        public_inputs=[
            {"input": [10, 5, 10, 20, 3, 10]},
            {"input": [100]},
            {"input": [0, 0, 0, 0]},
        ],
        sealed_inputs=[
            {"input": [50, 49, 50, 51, 0, 100]},
            {"input": [999, 1, 2, 3, 4]},
            {"input": [1, 1, 2, 3, 4, 5, 6, 7]},
            {"input": [18446744073709551615, 18446744073709551615, 0]},
        ],
        g4_anchor_ref={
            "fixture_kind": "program_family_dual_target",
            "app_name": "stable_filter",
            "prooflib_chain": [
                ("WrelaIR", "cas_seed/ir/WrelaIR.lean"),
                ("WrelaIRSpecLib", "cas_seed/ir/WrelaIRSpecLib.lean"),
                ("FamilyIRSpecLib", "cas_seed/program_family/FamilyIRSpecLib.lean"),
                ("FamilyCanonSpecLib", "cas_seed/program_family/FamilyCanonSpecLib.lean"),
                ("WrelaIRToRv64", "cas_seed/ir/WrelaIRToRv64.lean"),
                ("WrelaIRToWasm", "cas_seed/targets/wasm/ir_lowering/WrelaIRToWasm.lean"),
            ],
            "rv64_spec": "cas_seed/program_family/fixtures/stable_filter/spec_rv64.wrela",
            "rv64_solution": "cas_seed/program_family/fixtures/stable_filter/rv64_solution.lean",
            "wasm_spec": "cas_seed/program_family/fixtures/stable_filter/spec_wasm.wrela",
            "wasm_challenge": "cas_seed/program_family/fixtures/stable_filter/wasm_challenge.lean",
            "wasm_solution": "cas_seed/program_family/fixtures/stable_filter/wasm_solution.lean",
            "wasm_cost": "0,14771,0,3212,0,2223,0,0",
        },
    )

    # Anchor 3 (Family 3): canonical conservative 8-account funded_ledger (two-target rv64im + wasm_int via WrelaIR)
    ledger_body = (
        "canonical\n"
        "transition funded_ledger {\n"
        "  state durable bal0 : U64 = 1000;\n"
        "  state durable bal1 : U64 = 500;\n"
        "  state durable bal2 : U64 = 250;\n"
        "  state durable bal3 : U64 = 100;\n"
        "  state durable bal4 : U64 = 50;\n"
        "  state durable bal5 : U64 = 50;\n"
        "  state durable bal6 : U64 = 25;\n"
        "  state durable bal7 : U64 = 25;\n"
        "  on transfer(src : U64, dst : U64, amt : U64) -> Result<U64, U64> {\n"
        "    dom true;\n"
        "    accept iff ((src < 8) && ((dst < 8) && ((src != dst) && if ((src == 0)) then ((amt <= bal0)) else (if ((src == 1)) then ((amt <= bal1)) else (if ((src == 2)) then ((amt <= bal2)) else (if ((src == 3)) then ((amt <= bal3)) else (if ((src == 4)) then ((amt <= bal4)) else (if ((src == 5)) then ((amt <= bal5)) else (if ((src == 6)) then ((amt <= bal6)) else ((amt <= bal7)))))))))));\n"
        "    changes only bal0, bal1, bal2, bal3, bal4, bal5, bal6, bal7;\n"
        "    emit transferred(src, dst, amt);\n"
        "    ensure ((result == amt) && ((next(bal0) == ((old(bal0) - if ((src == 0)) then (amt) else (0)) + if ((dst == 0)) then (amt) else (0))) && ((next(bal1) == ((old(bal1) - if ((src == 1)) then (amt) else (0)) + if ((dst == 1)) then (amt) else (0))) && ((next(bal2) == ((old(bal2) - if ((src == 2)) then (amt) else (0)) + if ((dst == 2)) then (amt) else (0))) && ((next(bal3) == ((old(bal3) - if ((src == 3)) then (amt) else (0)) + if ((dst == 3)) then (amt) else (0))) && ((next(bal4) == ((old(bal4) - if ((src == 4)) then (amt) else (0)) + if ((dst == 4)) then (amt) else (0))) && ((next(bal5) == ((old(bal5) - if ((src == 5)) then (amt) else (0)) + if ((dst == 5)) then (amt) else (0))) && ((next(bal6) == ((old(bal6) - if ((src == 6)) then (amt) else (0)) + if ((dst == 6)) then (amt) else (0))) && (next(bal7) == ((old(bal7) - if ((src == 7)) then (amt) else (0)) + if ((dst == 7)) then (amt) else (0)))))))))));\n"
        "  }\n"
        "  invariant ((((((((bal0 + bal1) + bal2) + bal3) + bal4) + bal5) + bal6) + bal7) == 2000);\n"
        "  conserve (((((((bal0 + bal1) + bal2) + bal3) + bal4) + bal5) + bal6) + bal7);\n"
        "}\n"
    )
    init8 = [1000, 500, 250, 100, 50, 50, 25, 25]
    t_ledger = GeneratedTask(
        task_id="publ_fsm_00_anchor_funded_ledger",
        split="public_calibration",
        family="bounded_state_machines",
        template_id="anchor_funded_ledger",
        spec_name="funded_ledger",
        kind="transition",
        difficulty=1,
        unseen_structure=False,
        is_g4_anchor=True,
        satisfiable=True,
        expected_disposition="solved",
        expected_rejection_boundary=None,
        expected_targets=("rv64im", "wasm_int"),
        spec_rv64=ledger_body + _render_deploy("rv64im", 0, 4096, 1, RV64_FSM_MEM_BYTES),
        spec_wasm=ledger_body + _render_deploy("wasm_int", 0, 32768, 1, WASM_PRIVATE_MEM_BYTES),
        authored_spec=None,
        budget=_budget_for_difficulty(1, "transition"),
        oracle_params={
            "mode": "ledger_fsm",
            "n_accts": 8,
            "init_bals": init8,
            "total_supply": 2000,
            "min_amt": 0,
        },
        public_inputs=[
            {"state": init8, "cmd": "transfer", "args": [0, 1, 250]},
            {"state": init8, "cmd": "transfer", "args": [7, 0, 50]},
        ],
        sealed_inputs=[
            {"state": init8, "cmd": "transfer", "args": [0, 7, 1000]},
            {"state": init8, "cmd": "transfer", "args": [2, 2, 10]},
            {"state": init8, "cmd": "transfer", "args": [3, 4, 101]},
            {"state": init8, "cmd": "transfer", "args": [8, 0, 1]},
            {"state": [0, 0, 0, 0, 0, 0, 0, 2000], "cmd": "transfer", "args": [7, 0, 2000]},
        ],
        g4_anchor_ref={
            "fixture_kind": "wrela_ir_dual_target",
            "app_name": "funded_ledger",
            "prooflib_chain": [
                ("WrelaIR", "cas_seed/ir/WrelaIR.lean"),
                ("WrelaIRSpecLib", "cas_seed/ir/WrelaIRSpecLib.lean"),
                ("WrelaIRToRv64", "cas_seed/ir/WrelaIRToRv64.lean"),
                ("WrelaIRToWasm", "cas_seed/targets/wasm/ir_lowering/WrelaIRToWasm.lean"),
            ],
            "rv64_spec": "cas_seed/ir/fixtures/funded_ledger/spec.wrela",
            "rv64_solution": "cas_seed/ir/fixtures/funded_ledger/Solution.lean",
            "wasm_spec": "cas_seed/targets/wasm/ir_lowering/fixtures/funded_ledger/spec.wrela",
            "wasm_challenge": "cas_seed/targets/wasm/ir_lowering/fixtures/funded_ledger/Challenge.lean",
            "wasm_solution": "cas_seed/targets/wasm/ir_lowering/fixtures/funded_ledger/Solution.lean",
            "wasm_cost": "0,13873,0,3150,0,2127,0,0",
        },
    )

    return [t_argmin, t_min_authored, t_filter, t_ledger]


# ---------------------------------------------------------------------------
# Deterministic Test Vector Helpers
# ---------------------------------------------------------------------------

def _make_selection_seq_vectors(
    rng: SplitMix64, min_len: int, max_len: int, cap_hi: int
) -> List[Dict[str, Any]]:
    vecs: List[Dict[str, Any]] = []
    # Ties at start, middle, end + singleton/min_len + descending/ascending
    n_base = max(min_len, 5)
    vecs.append({"input": [min(cap_hi, 5)] * n_base})
    vecs.append({"input": [min(cap_hi, 10), min(cap_hi, 2), min(cap_hi, 9), min(cap_hi, 2), min(cap_hi, 10)][:n_base]})
    vecs.append({"input": [min(cap_hi, i) for i in range(n_base)]})
    vecs.append({"input": [min(cap_hi, n_base - i) for i in range(n_base)]})
    for _ in range(3):
        n = rng.randint(min_len, max(min_len, max_len))
        vecs.append({"input": [rng.randint(0, min(cap_hi, 30)) for _ in range(n)]})
    return vecs


def _make_threshold_select_vectors(
    rng: SplitMix64, min_len: int, max_len: int, val_cap: int
) -> List[Dict[str, Any]]:
    vecs: List[Dict[str, Any]] = []
    n_base = max(min_len, 5)
    mid = min(val_cap, 20)
    vecs.append({"input": [mid] * n_base, "args": [mid]})
    vecs.append({"input": [min(val_cap, 100)] * n_base, "args": [0]})
    vecs.append({"input": [0] * n_base, "args": [val_cap]})
    for _ in range(4):
        n = rng.randint(min_len, max(min_len, max_len))
        th = rng.randint(0, min(val_cap, 40))
        arr = [rng.randint(0, min(val_cap, 50)) for _ in range(n)]
        vecs.append({"input": arr, "args": [th]})
    return vecs


def _make_frame_filter_vectors(rng: SplitMix64, max_len: int, val_cap: int) -> List[Dict[str, Any]]:
    vecs: List[Dict[str, Any]] = [
        {"input": [0]},
        {"input": [min(val_cap, 10), min(val_cap, 10), min(val_cap, 10), min(val_cap, 10)]},
        {"input": [val_cap, 0, 1, 2, 3]},
        {"input": [0, 0, 1, 2, 3]},
    ]
    for _ in range(3):
        n = rng.randint(1, max(1, max_len))
        vecs.append({"input": [rng.randint(0, min(val_cap, 40)) for _ in range(n)]})
    return vecs


def _make_dedup_vectors(rng: SplitMix64, max_len: int, val_cap: int) -> List[Dict[str, Any]]:
    vecs: List[Dict[str, Any]] = [
        {"input": []},
        {"input": [7]},
        {"input": [3, 3, 3, 3, 3]},
        {"input": [1, 2, 1, 2, 1, 2]},
    ]
    for _ in range(3):
        n = rng.randint(0, max(1, max_len))
        vecs.append({"input": [rng.randint(0, max(1, val_cap)) for _ in range(n)]})
    return vecs


# ---------------------------------------------------------------------------
# Split Task Generation Entrypoints
# ---------------------------------------------------------------------------

def generate_split_tasks(split: str, split_seed_hex: str) -> List[GeneratedTask]:
    """Generate the exact committed task list for a split deterministically from its seed."""
    rng = SplitMix64.from_domain_seed("wrela.au.s1.split_tasks", split, split_seed_hex)
    tasks: List[GeneratedTask] = []

    if split == "public_calibration":
        # 4 G4 calibration anchors (covering all 3 families + authored certification)
        # + 8 fresh parametric calibration tasks (so 4 per family = 12 satisfiable total)
        # + 3 negative calibration cases = 15 public calibration tasks
        anchors = build_g4_anchor_calibration_tasks()
        tasks.extend(anchors)

        # Family 1 fresh public calibration (2 more -> 4 total in selection_with_ties)
        tasks.append(_gen_selection_task(split, 2, "argmax_seq", rng, unseen_structure=False))
        tasks.append(_gen_selection_task(split, 3, "bounded_threshold_first_or_last", rng, unseen_structure=False))

        # Family 2 fresh public calibration (3 more -> 4 total in stable_sequence_transforms)
        tasks.append(_gen_sequence_task(split, 1, "keyed_running_sum_fold", rng, unseen_structure=False))
        tasks.append(_gen_sequence_task(split, 2, "adjacent_dedup_run_count", rng, unseen_structure=False))
        tasks.append(_gen_sequence_task(split, 3, "bounded_clamped_fold", rng, unseen_structure=False))

        # Family 3 fresh public calibration (3 more -> 4 total in bounded_state_machines)
        tasks.append(_gen_fsm_task(split, 1, "bounded_counter_fsm", rng, unseen_structure=False))
        tasks.append(_gen_fsm_task(split, 2, "bitset_slot_allocator_fsm", rng, unseen_structure=False))
        tasks.append(_gen_fsm_task(split, 3, "bounded_lease_fsm", rng, unseen_structure=False))

        # Negative public calibration (3 tasks)
        tasks.append(_gen_negative_task(split, 1, "refutable_vacuous_guard", rng))
        tasks.append(_gen_negative_task(split, 2, "unsupported_zero_budget", rng))
        tasks.append(_gen_negative_task(split, 3, "unsupported_forbidden_float", rng))
        return tasks

    # Sealed splits: private_qualification, promotion_panel, final_sealed
    # Each has EXACTLY 30 fresh satisfiable contracts (10 per family, ZERO G4 anchors,
    # including unseen structures/clause combinations absent from public_calibration)
    # PLUS 6 fresh negative/unsupported/refutable cases = 36 tasks per sealed split!
    sel_plan: List[Tuple[str, bool]] = [
        ("argmin_seq", False),
        ("argmax_seq", False),
        ("scalar_three_way_select", True),
        ("bounded_threshold_first_or_last", False),
        ("capacity_eligible_argmin", True),
        ("windowed_prefix_extremum", True),
        ("argmin_seq", False),
        ("capacity_eligible_argmin", True),
        ("windowed_prefix_extremum", True),
        ("bounded_threshold_first_or_last", False),
    ]
    seq_plan: List[Tuple[str, bool]] = [
        ("threshold_stable_filter_count", False),
        ("keyed_running_sum_fold", False),
        ("adjacent_dedup_run_count", False),
        ("first_occurrence_unique_count", True),
        ("bounded_clamped_fold", False),
        ("weighted_scan_prefix_fold", True),
        ("stable_range_filter_and_clamp", True),
        ("first_occurrence_unique_count", True),
        ("weighted_scan_prefix_fold", True),
        ("stable_range_filter_and_clamp", True),
    ]
    fsm_plan: List[Tuple[str, bool]] = [
        ("bounded_counter_fsm", False),
        ("bounded_counter_dec_reset_fsm", True),
        ("conservative_ledger_fsm", False),
        ("bitset_slot_allocator_fsm", False),
        ("bounded_lease_fsm", False),
        ("quota_escrow_fsm", True),
        ("bounded_counter_dec_reset_fsm", True),
        ("conservative_ledger_fsm", False),
        ("bitset_slot_allocator_fsm", False),
        ("quota_escrow_fsm", True),
    ]
    neg_plan: List[str] = [
        "refutable_pigeonhole_order",
        "refutable_rle_impossible_bound",
        "refutable_contradictory_ensure",
        "refutable_impossible_conservation",
        "unsupported_zero_budget",
        "unsupported_unknown_target",
    ]

    for i, (tmpl, unseen) in enumerate(sel_plan, start=1):
        tasks.append(_gen_selection_task(split, i, tmpl, rng, unseen_structure=unseen))
    for i, (tmpl, unseen) in enumerate(seq_plan, start=1):
        tasks.append(_gen_sequence_task(split, i, tmpl, rng, unseen_structure=unseen))
    for i, (tmpl, unseen) in enumerate(fsm_plan, start=1):
        tasks.append(_gen_fsm_task(split, i, tmpl, rng, unseen_structure=unseen))
    for i, nk in enumerate(neg_plan, start=1):
        tasks.append(_gen_negative_task(split, i, nk, rng))

    return tasks


# ---------------------------------------------------------------------------
# Independent Python Reference Oracle (Strictly Independent of Producers!)
# ---------------------------------------------------------------------------

def _cmp_eval(a: int, op: str, b: int) -> bool:
    if op == ">=":
        return a >= b
    if op == ">":
        return a > b
    if op == "<=":
        return a <= b
    if op == "<":
        return a < b
    if op == "==":
        return a == b
    if op == "!=":
        return a != b
    raise ValueError(f"unknown op {op!r}")


def evaluate_pure_oracle(task: GeneratedTask, test_case: Dict[str, Any]) -> Dict[str, Any]:
    """Compute the exact legal result set for a pure task test vector.

    Returns `{"allowed_results": [int, ...]}` so nondeterministic `tie any` specs accept
    EVERY legal output without falsely rejecting valid tie choices, while deterministic
    `tie smallest`/`largest`/`unique` specs require exact single-value equality.
    """
    p = task.oracle_params
    mode = p["mode"]

    if mode == "min2":
        a, b = test_case["args"]
        return {"allowed_results": [min(a, b)]}

    if mode in ("min3", "max3"):
        a, b, c = test_case["args"]
        return {"allowed_results": [min(a, b, c) if mode == "min3" else max(a, b, c)]}

    if mode in ("argmin", "argmax"):
        xs = list(test_case["input"])
        target_val = min(xs) if mode == "argmin" else max(xs)
        idxs = [i for i, v in enumerate(xs) if v == target_val]
        tie = p["tie"]
        if tie == "smallest":
            return {"allowed_results": [idxs[0]]}
        if tie == "largest":
            return {"allowed_results": [idxs[-1]]}
        return {"allowed_results": idxs}

    if mode == "threshold_select":
        xs = list(test_case["input"])
        th = test_case["args"][0]
        op = p["pred_op"]
        idxs = [i for i, v in enumerate(xs) if _cmp_eval(v, op, th)]
        if not idxs:
            return {"allowed_results": [len(xs)]}
        return {"allowed_results": [idxs[0] if p["tie"] == "smallest" else idxs[-1]]}

    if mode == "capacity_argmin":
        xs = list(test_case["input"])
        cap = test_case["args"][0]
        elig = [(i, v) for i, v in enumerate(xs) if v <= cap]
        if not elig:
            return {"allowed_results": [len(xs)]}
        best_v = min(v for _, v in elig)
        idxs = [i for i, v in elig if v == best_v]
        return {"allowed_results": [idxs[0] if p["tie"] == "smallest" else idxs[-1]]}

    if mode in ("window_argmin", "window_argmax"):
        xs = list(test_case["input"])
        k = test_case["args"][0]
        sub = xs[:k]
        target_val = min(sub) if mode == "window_argmin" else max(sub)
        idxs = [i for i, v in enumerate(sub) if v == target_val]
        return {"allowed_results": [idxs[0] if p["tie"] == "smallest" else idxs[-1]]}

    if mode == "frame_filter_count":
        frame = list(test_case["input"])
        th = frame[0]
        op = p["op"]
        cnt = sum(1 for x in frame[1:] if _cmp_eval(x, op, th))
        return {"allowed_results": [cnt]}

    if mode == "keyed_running_sum":
        ks = list(test_case["input"])
        ds = list(test_case["input2"])
        qk, init_total = test_case["args"]
        total = init_total + sum(d for k, d in zip(ks, ds) if k == qk)
        return {"allowed_results": [total]}

    if mode == "adjacent_dedup_count":
        xs = list(test_case["input"])
        if not xs:
            return {"allowed_results": [0]}
        cnt = 1 + sum(1 for i in range(len(xs) - 1) if xs[i] != xs[i + 1])
        return {"allowed_results": [cnt]}

    if mode == "unique_count":
        xs = list(test_case["input"])
        return {"allowed_results": [len(set(xs))]}

    if mode == "clamped_sum":
        xs = list(test_case["input"])
        lo, hi = p["lo"], p["hi"]
        return {"allowed_results": [sum(min(hi, max(lo, x)) for x in xs)]}

    if mode == "biased_prefix_sat":
        xs = list(test_case["input"])
        k = test_case["args"][0]
        raw = sum(x + p["bias"] for x in xs[:k])
        return {"allowed_results": [min(raw, p["sat_cap"])]}

    if mode == "range_filter_quota":
        xs = list(test_case["input"])
        lo, hi, mk = p["lo"], p["hi"], p["max_keep"]
        matched = sum(1 for x in xs if lo <= x <= hi)
        return {"allowed_results": [min(matched, mk)]}

    raise ValueError(f"unsupported pure oracle mode: {mode!r}")


def evaluate_transition_oracle(task: GeneratedTask, test_case: Dict[str, Any]) -> Dict[str, Any]:
    """Compute exact expected `(accepted, reply, post_state, effects)` for a transition step."""
    p = task.oracle_params
    mode = p["mode"]
    st = list(test_case["state"])
    cmd = test_case["cmd"]
    args = list(test_case.get("args", []))

    if mode == "counter_fsm":
        count, limit = st
        if cmd == "inc":
            delta = args[0]
            if count + delta <= limit:
                nc = count + delta
                return {
                    "accepted": True,
                    "reply": nc,
                    "post_state": [nc, limit],
                    "effects": [{"port": "ticked", "args": [nc]}],
                }
            return {"accepted": False, "reply": None, "post_state": st, "effects": []}
        if cmd == "dec":
            delta = args[0]
            if delta >= 1 and delta <= count:
                nc = count - delta
                return {"accepted": True, "reply": nc, "post_state": [nc, limit], "effects": []}
            return {"accepted": False, "reply": None, "post_state": st, "effects": []}
        if cmd == "reset":
            if count > 0:
                return {
                    "accepted": True,
                    "reply": count,
                    "post_state": [0, limit],
                    "effects": [{"port": "cleared", "args": [count]}],
                }
            return {"accepted": False, "reply": None, "post_state": st, "effects": []}
        if cmd == "read":
            return {"accepted": True, "reply": count, "post_state": st, "effects": []}
        raise ValueError(f"unknown counter cmd {cmd!r}")

    if mode == "ledger_fsm":
        n = p["n_accts"]
        min_amt = p["min_amt"]
        if cmd == "transfer":
            src, dst, amt = args
            if src < n and dst < n and src != dst and amt >= min_amt and amt <= st[src]:
                nxt = list(st)
                nxt[src] -= amt
                nxt[dst] += amt
                return {
                    "accepted": True,
                    "reply": amt,
                    "post_state": nxt,
                    "effects": [{"port": "transferred", "args": [src, dst, amt]}],
                }
            return {"accepted": False, "reply": None, "post_state": st, "effects": []}
        if cmd == "balance":
            acct = args[0]
            if acct < n:
                return {"accepted": True, "reply": st[acct], "post_state": st, "effects": []}
            return {"accepted": False, "reply": None, "post_state": st, "effects": []}
        raise ValueError(f"unknown ledger cmd {cmd!r}")

    if mode == "bitset_allocator":
        taken = st[0]
        width = p["width"]
        full_mask = p["full_mask"]
        if cmd == "reserve":
            if taken == full_mask:
                return {"accepted": False, "reply": None, "post_state": st, "effects": []}
            free = [i for i in range(width) if ((taken >> i) & 1) == 0]
            chosen = free[0] if p["tie"] == "smallest" else free[-1]
            return {
                "accepted": True,
                "reply": chosen,
                "post_state": [taken | (1 << chosen)],
                "effects": [],
            }
        if cmd == "release":
            slot = args[0]
            bit_set = ((taken >> slot) & 1) == 1
            if p["strict_release"] and not bit_set:
                return {"accepted": False, "reply": None, "post_state": st, "effects": []}
            nxt = taken ^ (1 << slot) if bit_set else taken
            return {"accepted": True, "reply": 0, "post_state": [nxt], "effects": []}
        raise ValueError(f"unknown bitset cmd {cmd!r}")

    if mode == "lease_fsm":
        holder, lease_epoch, lease_expiry, current_tick, current_epoch = st
        if cmd == "acquire":
            holder_id, ttl = args
            if holder == 0 or current_tick >= lease_expiry:
                exp = current_tick + ttl
                return {
                    "accepted": True,
                    "reply": exp,
                    "post_state": [holder_id, current_epoch, exp, current_tick, current_epoch],
                    "effects": [{"port": "acquired", "args": [holder_id, current_epoch, ttl]}],
                }
            return {"accepted": False, "reply": None, "post_state": st, "effects": []}
        if cmd == "authorize":
            holder_id, req_epoch = args
            if holder == holder_id and lease_epoch == req_epoch and current_tick < lease_expiry:
                return {"accepted": True, "reply": lease_expiry, "post_state": st, "effects": []}
            return {"accepted": False, "reply": None, "post_state": st, "effects": []}
        if cmd == "tick":
            step = args[0]
            if current_tick + step <= p["max_tick"]:
                nt = current_tick + step
                return {
                    "accepted": True,
                    "reply": nt,
                    "post_state": [holder, lease_epoch, lease_expiry, nt, current_epoch],
                    "effects": [],
                }
            return {"accepted": False, "reply": None, "post_state": st, "effects": []}
        if cmd == "release":
            holder_id = args[0]
            if holder == holder_id:
                return {
                    "accepted": True,
                    "reply": 1,
                    "post_state": [0, 0, 0, current_tick, current_epoch],
                    "effects": [{"port": "released", "args": [holder_id]}],
                }
            return {"accepted": False, "reply": None, "post_state": st, "effects": []}
        raise ValueError(f"unknown lease cmd {cmd!r}")

    if mode == "quota_escrow":
        avail, reserved, committed = st
        amt = args[0]
        if cmd == "hold":
            if amt >= p["min_hold"] and amt <= avail:
                return {
                    "accepted": True,
                    "reply": reserved + amt,
                    "post_state": [avail - amt, reserved + amt, committed],
                    "effects": [{"port": "held", "args": [amt]}],
                }
            return {"accepted": False, "reply": None, "post_state": st, "effects": []}
        if cmd == "commit":
            if amt >= 1 and amt <= reserved:
                return {
                    "accepted": True,
                    "reply": committed + amt,
                    "post_state": [avail, reserved - amt, committed + amt],
                    "effects": [{"port": "settled", "args": [amt]}],
                }
            return {"accepted": False, "reply": None, "post_state": st, "effects": []}
        if cmd == "cancel":
            if amt >= 1 and amt <= reserved:
                return {
                    "accepted": True,
                    "reply": avail + amt,
                    "post_state": [avail + amt, reserved - amt, committed],
                    "effects": [{"port": "cancelled", "args": [amt]}],
                }
            return {"accepted": False, "reply": None, "post_state": st, "effects": []}
        raise ValueError(f"unknown escrow cmd {cmd!r}")

    raise ValueError(f"unsupported transition oracle mode: {mode!r}")


def check_oracle_parity(
    task: GeneratedTask,
    test_case: Dict[str, Any],
    observed: Dict[str, Any],
) -> Tuple[bool, str]:
    """Compare observed live execution output from `wrela run --json` against the reference oracle."""
    if task.kind == "pure":
        exp = evaluate_pure_oracle(task, test_case)
        got = observed.get("result")
        if got in exp["allowed_results"]:
            return True, f"pure parity ok (result={got})"
        return False, f"pure oracle mismatch: got={got}, allowed={exp['allowed_results']}"

    exp = evaluate_transition_oracle(task, test_case)
    status = observed.get("status")
    post_state = observed.get("post_state")
    effects = observed.get("effects", [])
    reply = observed.get("reply")
    if exp["accepted"]:
        if status != 0:
            return False, f"transition expected accept (status=0), got status={status}"
        if reply != exp["reply"]:
            return False, f"transition reply mismatch: got={reply}, expected={exp['reply']}"
        if post_state != exp["post_state"]:
            return False, f"transition post_state mismatch: got={post_state}, expected={exp['post_state']}"
        norm_eff = [{"port": e.get("port"), "args": e.get("args")} for e in effects]
        if norm_eff != exp["effects"]:
            return False, f"transition effects mismatch: got={norm_eff}, expected={exp['effects']}"
        return True, f"transition accept parity ok (reply={reply})"

    if status == 0:
        return False, f"transition expected reject (status!=0), got status=0 reply={reply}"
    if post_state != exp["post_state"]:
        return False, f"rejected transition mutated state: got={post_state}, expected={exp['post_state']}"
    if effects:
        return False, f"rejected transition emitted unauthorized effects: {effects}"
    return True, f"transition reject parity ok (status={status})"
