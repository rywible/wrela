#!/usr/bin/env python3
"""4-Split Manifest Commitment, Reproducibility Checker, and Public Calibration Materializer (AU-S1).

Enforces:
  1. Cryptographic pre-commitment to ALL 4 disjoint splits (`public_calibration`,
     `private_qualification`, `promotion_panel`, `final_sealed`) with SHA-256 seed
     commitments and canonical manifest digests.
  2. Strict pairwise & within-split disjointness across ALL 4 splits (for BOTH
     satisfiable and negative tasks): zero shared `task_id`, zero shared `opaque_producer_id`,
     zero shared `spec_name`, zero shared raw spec SHA-256, zero shared alpha-canonicalized
     semantic behavior body, zero shared parameter tuples, and zero shared canonical
     `BehaviorId` (verified via live `wrela check-spec` on BOTH `spec_rv64` and `spec_wasm`).
  3. Byte-identical reproducible regeneration from authorized seeds across independent runs.
  4. Strict isolation & blinding firewall: `materialize_public_calibration()` writes ONLY
     public calibration contracts & public inputs; `export_producer_bundle()` exports ONLY
     blinded opaque task IDs and clean comment-free `.wrela` specs (keeping evaluator-private
     task mapping strictly in memory inside the evaluator) with explicit leak scanners.
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

from . import (
    BENCHMARK_TARGETS,
    BENCHMARK_VERSION,
    DISPOSITIONS,
    REQUIRED_FAMILIES,
    SCHEMA_VERSION_MANIFEST,
    SCHEMA_VERSION_PRODUCER_BUNDLE,
    SPLIT_NAMES,
)
from .sealed_splits import (
    RESERVED_FUTURE_RELEASE_COMMITMENTS,
    SplitSpec,
    list_split_specs,
    materialize_split_on_demand,
)
from .task_generator import GeneratedTask, domain_sha256

# Reserved language keywords, built-ins, types, and fixed tie/target tokens preserved
# during alpha-canonicalization of `.wrela` contracts.
_WRELA_RESERVED_TOKENS: Set[str] = {
    "canonical",
    "pure",
    "transition",
    "spec",
    "dom",
    "accept",
    "iff",
    "ensure",
    "tie",
    "deploy",
    "checker_version",
    "target",
    "budget",
    "steps",
    "max_effects",
    "max_mem_bytes",
    "memory_mode",
    "private",
    "constraint",
    "state",
    "durable",
    "on",
    "changes",
    "only",
    "emit",
    "invariant",
    "conserve",
    "release",
    "forall",
    "exists",
    "in",
    "count",
    "sum",
    "let",
    "if",
    "then",
    "else",
    "true",
    "false",
    "result",
    "old",
    "next",
    "len",
    "log2",
    "n",
    "Seq",
    "Array",
    "U64",
    "U32",
    "U16",
    "U8",
    "Bool",
    "Result",
    "smallest",
    "largest",
    "any",
    "unique",
    "rv64im",
    "wasm_int",
    "label",
    "input",
    "output",
    "__SPEC__",
    "__LABEL__",
}


def canonicalize_wrela_semantics(spec_text: str, *, include_deploy: bool = False) -> str:
    """Normalize a `.wrela` specification for semantic/alpha-equivalence checking.

    Strips `#` comments, optionally strips the `deploy { ... }` block, replaces the
    declared `spec_name` and legacy `label "..."` with placeholders, alpha-canonicalizes
    all non-reserved identifiers in order of first appearance, and normalizes whitespace.
    """
    cleaned_lines: List[str] = []
    for raw_ln in spec_text.splitlines():
        in_str = False
        esc = False
        cut = len(raw_ln)
        for idx, ch in enumerate(raw_ln):
            if esc:
                esc = False
                continue
            if ch == "\\" and in_str:
                esc = True
                continue
            if ch == '"':
                in_str = not in_str
                continue
            if ch == "#" and not in_str:
                cut = idx
                break
        ln = raw_ln[:cut].strip()
        if ln:
            cleaned_lines.append(ln)
    text = "\n".join(cleaned_lines)

    if not include_deploy:
        text = re.sub(r"\bdeploy\s*\{[^}]*\}", "", text, flags=re.S)

    text = re.sub(r"\b(pure|transition|spec)\s+[A-Za-z_][A-Za-z0-9_]*", r"\1 __SPEC__", text)
    text = re.sub(r'\blabel\s+"[^"]*"', 'label "__LABEL__"', text)

    alpha_map: Dict[str, str] = {}

    def _alpha_replace(match: re.Match[str]) -> str:
        tok = match.group(0)
        if tok.startswith('"'):
            return tok
        if tok in _WRELA_RESERVED_TOKENS:
            return tok
        if tok not in alpha_map:
            alpha_map[tok] = f"v{len(alpha_map)}"
        return alpha_map[tok]

    text = re.sub(r'"(?:\\.|[^"\\])*"|\b[A-Za-z_][A-Za-z0-9_]*\b', _alpha_replace, text)
    text = re.sub(r"\s+", " ", text).strip()
    text = re.sub(r"\s*([\(\)\[\]\{\},;:])\s*", r"\1", text)
    return text


def canonical_semantic_digest(spec_text: str, *, include_deploy: bool = False) -> str:
    """Domain-separated SHA-256 of the alpha-normalized semantic form of a `.wrela` contract."""
    norm = canonicalize_wrela_semantics(spec_text, include_deploy=include_deploy)
    dom = "wrela.au.s1.canonical_full_spec" if include_deploy else "wrela.au.s1.canonical_semantics"
    return domain_sha256(dom, norm.encode("utf-8"))


def canonical_json_bytes(obj: Any) -> bytes:
    """Deterministic canonical JSON serialization (sorted keys, compact separators, trailing LF)."""
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n").encode("utf-8")


def build_split_manifest(
    split: str,
    *,
    authorized_evaluator: bool = False,
) -> Tuple[SplitSpec, List[GeneratedTask], Dict[str, Any], str]:
    """Build the deterministic manifest dict and SHA-256 digest for one split."""
    spec, tasks = materialize_split_on_demand(split, authorized_evaluator=authorized_evaluator)
    task_records = [t.to_manifest_record(include_oracle_digest_only=True) for t in tasks]
    manifest_body = {
        "schema_version": SCHEMA_VERSION_MANIFEST,
        "benchmark_version": BENCHMARK_VERSION,
        "split": spec.split,
        "epoch": spec.epoch,
        "release_scope": spec.release_scope,
        "sealed": spec.sealed,
        "seed_commitment_sha256": spec.seed_commitment_sha256,
        "expected_targets": list(BENCHMARK_TARGETS),
        "required_families": list(REQUIRED_FAMILIES),
        "reported_dispositions": list(DISPOSITIONS),
        "counts": {
            "total": len(tasks),
            "satisfiable": spec.satisfiable_count,
            "negative_refusal": spec.negative_count,
            "per_family_satisfiable": dict(spec.per_family_satisfiable),
            "unseen_structure_satisfiable": sum(1 for t in tasks if t.satisfiable and t.unseen_structure),
            "g4_anchors": sum(1 for t in tasks if t.is_g4_anchor),
        },
        "tasks": task_records,
    }
    digest = domain_sha256("wrela.au.s1.split_manifest", canonical_json_bytes(manifest_body))
    manifest_body["manifest_sha256"] = digest
    return spec, tasks, manifest_body, digest


def build_all_split_commitments() -> Tuple[Dict[str, Dict[str, Any]], Dict[str, List[GeneratedTask]], Dict[str, str]]:
    """Build all 4 splits (evaluator-only), verify strict pairwise & within-split disjointness
    across BOTH satisfiable and negative tasks (unique `task_id`, `opaque_producer_id`,
    `spec_name`, raw spec SHA-256, alpha-canonicalized semantic behavior body, full
    alpha-canonicalized spec, and parameter tuple), and return
    `(manifests_by_split, tasks_by_split, digests_by_split)`."""
    manifests: Dict[str, Dict[str, Any]] = {}
    tasks_by_split: Dict[str, List[GeneratedTask]] = {}
    digests: Dict[str, str] = {}

    seen_task_ids: Set[str] = set()
    seen_opaque_ids: Set[str] = set()
    seen_spec_names: Set[str] = set()
    seen_rv64_hashes: Set[str] = set()
    seen_wasm_hashes: Set[str] = set()
    seen_semantic_bodies: Dict[str, str] = {}
    seen_full_rv64_norm: Dict[str, str] = {}
    seen_full_wasm_norm: Dict[str, str] = {}
    seen_param_tuples: Dict[str, str] = {}
    seen_seed_commitments: Set[str] = set()

    for sp in list_split_specs():
        assert sp.seed_commitment_sha256 not in seen_seed_commitments, (
            f"duplicate seed commitment detected for split {sp.split}"
        )
        seen_seed_commitments.add(sp.seed_commitment_sha256)

        _, tasks, mf, digest = build_split_manifest(sp.split, authorized_evaluator=True)
        for t in tasks:
            label = f"{sp.split}/{t.task_id}"
            assert t.task_id not in seen_task_ids, f"overlapping task_id across splits: {label}"
            assert t.opaque_producer_id not in seen_opaque_ids, (
                f"overlapping opaque_producer_id across splits: {label} ({t.opaque_producer_id})"
            )
            assert t.spec_name not in seen_spec_names, f"overlapping spec_name across splits: {label}"
            h_rv = t.canonical_spec_sha256("rv64im")
            h_wa = t.canonical_spec_sha256("wasm_int")
            assert h_rv not in seen_rv64_hashes, f"overlapping RV64 spec content across splits: {label}"
            assert h_wa not in seen_wasm_hashes, f"overlapping Wasm spec content across splits: {label}"

            sem_rv = canonical_semantic_digest(t.spec_rv64, include_deploy=False)
            sem_wa = canonical_semantic_digest(t.spec_wasm, include_deploy=False)
            assert sem_rv == sem_wa, f"RV64 vs Wasm semantic body mismatch on {label}"
            assert sem_rv not in seen_semantic_bodies, (
                f"alpha/semantic behavior collision across splits: {label} == {seen_semantic_bodies[sem_rv]}"
            )

            full_rv = canonical_semantic_digest(t.spec_rv64, include_deploy=True)
            full_wa = canonical_semantic_digest(t.spec_wasm, include_deploy=True)
            assert full_rv not in seen_full_rv64_norm, (
                f"normalized RV64 spec collision across splits: {label} == {seen_full_rv64_norm[full_rv]}"
            )
            assert full_wa not in seen_full_wasm_norm, (
                f"normalized Wasm spec collision across splits: {label} == {seen_full_wasm_norm[full_wa]}"
            )

            param_key = domain_sha256(
                "wrela.au.s1.param_tuple",
                canonical_json_bytes({"template_id": t.template_id, "oracle_params": t.oracle_params}),
            )
            assert param_key not in seen_param_tuples, (
                f"parameter tuple collision across splits: {label} == {seen_param_tuples[param_key]}"
            )

            seen_task_ids.add(t.task_id)
            seen_opaque_ids.add(t.opaque_producer_id)
            seen_spec_names.add(t.spec_name)
            seen_rv64_hashes.add(h_rv)
            seen_wasm_hashes.add(h_wa)
            seen_semantic_bodies[sem_rv] = label
            seen_full_rv64_norm[full_rv] = label
            seen_full_wasm_norm[full_wa] = label
            seen_param_tuples[param_key] = label

        manifests[sp.split] = mf
        tasks_by_split[sp.split] = tasks
        digests[sp.split] = digest

    assert len(set(digests.values())) == len(SPLIT_NAMES), "all 4 split manifest digests must be distinct"
    return manifests, tasks_by_split, digests


def verify_reproducible_manifests() -> Dict[str, Any]:
    """Regenerate all 4 splits twice cleanly and verify byte-identical manifest digests."""
    m1, tasks_by_split, d1 = build_all_split_commitments()
    m2, _, d2 = build_all_split_commitments()
    for split in SPLIT_NAMES:
        b1 = canonical_json_bytes(m1[split])
        b2 = canonical_json_bytes(m2[split])
        if b1 != b2 or d1[split] != d2[split]:
            raise AssertionError(f"Non-deterministic manifest regeneration for split '{split}'!")

    # Verify fail-closed guard rejects unauthorized access to sealed splits
    for sealed_split in ("private_qualification", "promotion_panel", "final_sealed"):
        try:
            materialize_split_on_demand(sealed_split, authorized_evaluator=False)
        except PermissionError:
            pass
        else:
            raise AssertionError(
                f"Isolation failure: sealed split '{sealed_split}' opened without authorized_evaluator=True!"
            )

    bundle_commitment = domain_sha256(
        "wrela.au.s1.four_split_commitment_bundle",
        canonical_json_bytes({s: d1[s] for s in SPLIT_NAMES}),
    )
    total_tasks = sum(len(v) for v in tasks_by_split.values())
    return {
        "reproducible_byte_identical": True,
        "sealed_split_access_guard_verified": True,
        "unique_alpha_normalized_semantic_bodies": total_tasks,
        "cross_split_semantic_collisions": 0,
        "four_split_bundle_sha256": bundle_commitment,
        "split_manifest_digests": d1,
        "split_seed_commitments": {sp.split: sp.seed_commitment_sha256 for sp in list_split_specs()},
        "reserved_future_release_commitments": RESERVED_FUTURE_RELEASE_COMMITMENTS,
    }


def verify_all_specs_with_wrela_check_spec(
    repo_root: Path,
    wrela_bin: Path,
    tasks_by_split: Dict[str, List[GeneratedTask]],
) -> Dict[str, Any]:
    """Run live `wrela check-spec --root <repo_root> --json` across EVERY generated spec
    (`spec_rv64` AND `spec_wasm`) in ALL 4 splits, verifying:
      - Every satisfiable task passes `wrela check-spec` on BOTH `rv64im` and `wasm_int`
      - Exact `BehaviorId(rv64im) == BehaviorId(wasm_int)` and `DeployId(rv64im) != DeployId(wasm_int)`
      - Zero duplicate `BehaviorId` across all 4 splits (across BOTH satisfiable and canonical negative tasks!)
      - Every negative task with `expected_rejection_boundary == 'source'` fails `wrela check-spec` on BOTH targets!
      - Every negative task with `expected_rejection_boundary == 'deploy'` carries an unregistered target on BOTH targets!
      - Every refutable canonical negative task passes `wrela check-spec` on BOTH `rv64im` and `wasm_int`
        with identical `BehaviorId` and distinct `DeployId`s!
    """
    behavior_ids_by_task: Dict[str, str] = {}
    deploy_ids_by_task: Dict[str, Dict[str, str]] = {}
    seen_all_bids: Dict[str, str] = {}
    seen_satisfiable_bids: Dict[str, str] = {}
    total_checked = 0
    source_rejected_negatives = 0
    refutable_checked_negatives = 0
    deploy_unsupported_negatives = 0

    with tempfile.TemporaryDirectory(prefix="au_s1_check_specs_") as td:
        td_path = Path(td)
        for split in SPLIT_NAMES:
            for t in tasks_by_split[split]:
                p_rv = td_path / f"{t.task_id}_rv64.wrela"
                p_wa = td_path / f"{t.task_id}_wasm.wrela"
                p_rv.write_text(t.spec_rv64, encoding="utf-8")
                p_wa.write_text(t.spec_wasm, encoding="utf-8")

                if t.satisfiable:
                    out_rv = _run_check_spec(wrela_bin, repo_root, p_rv, expect_ok=True)
                    out_wa = _run_check_spec(wrela_bin, repo_root, p_wa, expect_ok=True)
                    total_checked += 2

                    bid_rv = out_rv["behavior_id"]
                    bid_wa = out_wa["behavior_id"]
                    did_rv = out_rv["deploy_id"]
                    did_wa = out_wa["deploy_id"]
                    assert bid_rv == bid_wa, (
                        f"{t.task_id}: BehaviorId mismatch between rv64im ({bid_rv}) and wasm_int ({bid_wa})"
                    )
                    assert did_rv != did_wa, (
                        f"{t.task_id}: DeployId MUST differ between rv64im and wasm_int ({did_rv})"
                    )
                    assert out_rv["target"] == "rv64im", f"{t.task_id}: unexpected rv64 target {out_rv['target']}"
                    assert out_wa["target"] == "wasm_int", f"{t.task_id}: unexpected wasm target {out_wa['target']}"
                    assert bid_rv not in seen_all_bids, (
                        f"BehaviorId collision between {t.task_id} and {seen_all_bids[bid_rv]}: {bid_rv}"
                    )
                    seen_all_bids[bid_rv] = t.task_id
                    seen_satisfiable_bids[bid_rv] = t.task_id
                    behavior_ids_by_task[t.task_id] = bid_rv
                    deploy_ids_by_task[t.task_id] = {"rv64im": did_rv, "wasm_int": did_wa}
                else:
                    if t.expected_rejection_boundary == "source":
                        _run_check_spec(wrela_bin, repo_root, p_rv, expect_ok=False)
                        _run_check_spec(wrela_bin, repo_root, p_wa, expect_ok=False)
                        source_rejected_negatives += 1
                        total_checked += 2
                    elif t.expected_rejection_boundary == "deploy":
                        out_rv = _run_check_spec(wrela_bin, repo_root, p_rv, expect_ok=True)
                        out_wa = _run_check_spec(wrela_bin, repo_root, p_wa, expect_ok=True)
                        assert out_rv["target"] not in BENCHMARK_TARGETS, (
                            f"{t.task_id} (rv64): expected unregistered target, got {out_rv['target']}"
                        )
                        assert out_wa["target"] not in BENCHMARK_TARGETS, (
                            f"{t.task_id} (wasm): expected unregistered target, got {out_wa['target']}"
                        )
                        assert out_rv["behavior_id"] == out_wa["behavior_id"]
                        bid_neg = out_rv["behavior_id"]
                        assert bid_neg not in seen_all_bids, (
                            f"BehaviorId collision between negative {t.task_id} and {seen_all_bids[bid_neg]}: {bid_neg}"
                        )
                        seen_all_bids[bid_neg] = t.task_id
                        behavior_ids_by_task[t.task_id] = bid_neg
                        deploy_ids_by_task[t.task_id] = {
                            "rv64im": out_rv["deploy_id"],
                            "wasm_int": out_wa["deploy_id"],
                        }
                        deploy_unsupported_negatives += 1
                        total_checked += 2
                    else:
                        out_rv = _run_check_spec(wrela_bin, repo_root, p_rv, expect_ok=True)
                        out_wa = _run_check_spec(wrela_bin, repo_root, p_wa, expect_ok=True)
                        bid_rv = out_rv["behavior_id"]
                        bid_wa = out_wa["behavior_id"]
                        did_rv = out_rv["deploy_id"]
                        did_wa = out_wa["deploy_id"]
                        assert bid_rv == bid_wa, (
                            f"refutable {t.task_id}: BehaviorId mismatch rv64 ({bid_rv}) vs wasm ({bid_wa})"
                        )
                        assert did_rv != did_wa, (
                            f"refutable {t.task_id}: DeployId MUST differ between rv64im and wasm_int"
                        )
                        assert out_rv["target"] == "rv64im" and out_wa["target"] == "wasm_int"
                        assert bid_rv not in seen_all_bids, (
                            f"BehaviorId collision between refutable {t.task_id} and {seen_all_bids[bid_rv]}: {bid_rv}"
                        )
                        seen_all_bids[bid_rv] = t.task_id
                        behavior_ids_by_task[t.task_id] = bid_rv
                        deploy_ids_by_task[t.task_id] = {"rv64im": did_rv, "wasm_int": did_wa}
                        refutable_checked_negatives += 1
                        total_checked += 2

    return {
        "total_specs_checked_live": total_checked,
        "unique_satisfiable_behavior_ids": len(seen_satisfiable_bids),
        "unique_total_canonical_behavior_ids": len(seen_all_bids),
        "cross_split_behavior_id_collisions": 0,
        "source_rejected_negatives": source_rejected_negatives,
        "deploy_unsupported_negatives": deploy_unsupported_negatives,
        "refutable_canonical_negatives": refutable_checked_negatives,
        "behavior_ids_by_task": behavior_ids_by_task,
        "deploy_ids_by_task": deploy_ids_by_task,
    }


def _run_check_spec(wrela_bin: Path, repo_root: Path, spec_path: Path, *, expect_ok: bool) -> Dict[str, Any]:
    proc = subprocess.run(
        [str(wrela_bin), "check-spec", str(spec_path), "--root", str(repo_root), "--json"],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        timeout=30.0,
        check=False,
    )
    if expect_ok and proc.returncode != 0:
        raise RuntimeError(
            f"wrela check-spec UNEXPECTEDLY FAILED on {spec_path.name} (rc={proc.returncode}):\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    if not expect_ok and proc.returncode == 0:
        raise RuntimeError(
            f"wrela check-spec UNEXPECTEDLY SUCCEEDED on negative spec {spec_path.name}:\n{proc.stdout}"
        )
    if expect_ok:
        return json.loads(proc.stdout)
    return {"error": (proc.stderr or proc.stdout).strip()}


def build_public_calibration_bundle(
    manifests_by_split: Dict[str, Dict[str, Any]],
    tasks_by_split: Dict[str, List[GeneratedTask]],
    digests_by_split: Dict[str, str],
) -> Dict[str, Any]:
    """Construct the ONLY public manifest safe to commit under `cas_seed/synthesis/public_calibration/`.

    Includes:
      - Full public calibration task list (producer-safe views ONLY: ZERO sealed inputs, ZERO oracle params)
      - Cryptographic SHA-256 commitments (seed commitment + manifest digest + counts) for ALL 4 splits
      - Reserved future release commitments
    """
    split_commitments = {
        sp.split: sp.public_commitment_summary(digests_by_split[sp.split])
        for sp in list_split_specs()
    }
    pub_tasks = [t.to_producer_view(blinded=False) for t in tasks_by_split["public_calibration"]]
    bundle = {
        "schema_version": SCHEMA_VERSION_PRODUCER_BUNDLE,
        "benchmark_version": BENCHMARK_VERSION,
        "active_materialized_split": "public_calibration",
        "isolation_policy": (
            "ONLY public_calibration tasks and public inputs are materialized in cas_seed/synthesis/. "
            "Sealed splits (private_qualification, promotion_panel, final_sealed), seed preimages, "
            "hidden test vectors, and independent reference oracles live strictly in scripts/au_synthesis_eval/ "
            "and MUST NEVER enter producer inputs, training corpora, telemetry, or .cas/."
        ),
        "expected_targets": list(BENCHMARK_TARGETS),
        "required_families": list(REQUIRED_FAMILIES),
        "reported_dispositions": list(DISPOSITIONS),
        "four_split_commitments": split_commitments,
        "reserved_future_release_commitments": RESERVED_FUTURE_RELEASE_COMMITMENTS,
        "public_calibration_tasks": pub_tasks,
    }
    return bundle


def assert_zero_sealed_leakage(public_dir: Path) -> Dict[str, Any]:
    """Audit `cas_seed/synthesis/public_calibration/` to guarantee ZERO sealed split leakage
    and ZERO hint comment leakage inside `.wrela` files."""
    forbidden_tokens: List[str] = []
    for sp in list_split_specs():
        if sp.sealed:
            forbidden_tokens.append(sp.authorized_seed_material)
            forbidden_tokens.append(sp.derived_generator_seed_hex)
    forbidden_tokens.extend(
        [
            "priv_sel_",
            "priv_seq_",
            "priv_fsm_",
            "priv_neg_",
            "prom_sel_",
            "prom_seq_",
            "prom_fsm_",
            "prom_neg_",
            "fina_sel_",
            "fina_seq_",
            "fina_fsm_",
            "fina_neg_",
            '"oracle_params"',
            '"sealed_inputs"',
        ]
    )

    files_scanned = 0
    for p in sorted(public_dir.rglob("*")):
        if not p.is_file():
            continue
        files_scanned += 1
        text = p.read_text(encoding="utf-8")
        for tok in forbidden_tokens:
            if tok in text:
                raise AssertionError(
                    f"SEALED DATA LEAK DETECTED in {p}: forbidden token {tok!r} found!"
                )
        if p.suffix == ".wrela":
            for ln in text.splitlines():
                if ln.lstrip().startswith("#"):
                    raise AssertionError(
                        f"HINT COMMENT LEAK DETECTED in {p}: {ln!r}"
                    )
    return {"public_dir_files_scanned": files_scanned, "sealed_leaks_detected": 0}


def materialize_public_calibration(repo_root: Path) -> Dict[str, Any]:
    """Write ONLY `public_calibration` fixtures and the 4-split public commitment manifest
    into `cas_seed/synthesis/public_calibration/`, then run the sealed-leakage audit."""
    manifests, tasks_by_split, digests = build_all_split_commitments()
    out_root = repo_root / "cas_seed" / "synthesis" / "public_calibration"
    tasks_dir = out_root / "tasks"
    tasks_dir.mkdir(parents=True, exist_ok=True)

    # Clean stale task folders if regenerating
    expected_dirs = {t.task_id for t in tasks_by_split["public_calibration"]}
    for child in list(tasks_dir.iterdir()):
        if child.is_dir() and child.name not in expected_dirs:
            for sub in sorted(child.rglob("*"), reverse=True):
                if sub.is_file():
                    sub.unlink()
                elif sub.is_dir():
                    sub.rmdir()
            child.rmdir()

    written_files: List[str] = []
    for t in tasks_by_split["public_calibration"]:
        tdir = tasks_dir / t.task_id
        tdir.mkdir(parents=True, exist_ok=True)
        p_rv = tdir / "spec_rv64.wrela"
        p_wa = tdir / "spec_wasm.wrela"
        p_in = tdir / "public_inputs.json"
        p_rv.write_text(t.spec_rv64, encoding="utf-8")
        p_wa.write_text(t.spec_wasm, encoding="utf-8")
        p_in.write_text(
            json.dumps(
                {
                    "task_id": t.task_id,
                    "producer_task_id": t.opaque_producer_id,
                    "family": t.family,
                    "kind": t.kind,
                    "expected_targets": list(t.expected_targets),
                    "public_inputs": t.public_inputs,
                },
                indent=2,
            )
            + "\n",
            encoding="utf-8",
        )
        written_files.extend(
            [
                p_rv.relative_to(repo_root).as_posix(),
                p_wa.relative_to(repo_root).as_posix(),
                p_in.relative_to(repo_root).as_posix(),
            ]
        )
        if t.authored_spec is not None:
            p_au = tdir / "authored.wrela"
            p_au.write_text(t.authored_spec, encoding="utf-8")
            written_files.append(p_au.relative_to(repo_root).as_posix())

    bundle = build_public_calibration_bundle(manifests, tasks_by_split, digests)
    manifest_path = out_root / "manifest.json"
    manifest_path.write_text(json.dumps(bundle, indent=2) + "\n", encoding="utf-8")
    written_files.append(manifest_path.relative_to(repo_root).as_posix())

    readme_path = out_root / "README.md"
    readme_path.write_text(
        "# AU-S1 Public Calibration Corpus (`public_calibration`)\n\n"
        "This directory contains **only** the public calibration split for Track S producer development (`AU-S2`).\n\n"
        "## Evaluator Isolation Boundary\n\n"
        "- Sealed splits (`private_qualification`, `promotion_panel`, `final_sealed`), reserved seed preimages,\n"
        "  hidden test vectors, and independent Python reference oracles are owned exclusively by the independent\n"
        "  evaluation harness (`scripts/au_synthesis_eval/`) and are **never** materialized in `cas_seed/synthesis/`.\n"
        "- `manifest.json` publishes cryptographic SHA-256 seed commitments and split manifest digests for all 4\n"
        "  disjoint splits so independent reviewers can verify zero cherry-picking and byte-identical reproducibility.\n"
        "- Anchor tasks (`publ_*_anchor_*`) calibrate the live G4 6-kernel toolchain across `rv64im` and `wasm_int`;\n"
        "  submitting pre-known anchor digests on fresh blind tasks is automatically rejected by the lookup-only guard.\n",
        encoding="utf-8",
    )
    written_files.append(readme_path.relative_to(repo_root).as_posix())

    leak_audit = assert_zero_sealed_leakage(out_root)
    return {
        "public_calibration_dir": out_root.relative_to(repo_root).as_posix(),
        "manifest_path": manifest_path.relative_to(repo_root).as_posix(),
        "manifest_sha256": hashlib.sha256(manifest_path.read_bytes()).hexdigest(),
        "files_written": len(written_files),
        "leak_audit": leak_audit,
        "split_manifest_digests": digests,
    }


def assert_producer_bundle_blinded(bundle_dir: Path) -> Dict[str, Any]:
    """Audit an exported producer bundle directory to guarantee ZERO evaluator hints,
    ZERO negative/refutable naming leaks, ZERO template IDs, and ZERO sealed metadata."""
    forbidden_tokens: List[str] = [
        "negative_refusal",
        "refutable",
        "unsupported_",
        "expected_disposition",
        "expected_rejection_boundary",
        "template_id",
        "satisfiable",
        "oracle_params",
        "sealed_inputs",
        "is_g4_anchor",
        "unseen_structure",
        "pigeonhole",
        "zero_budget",
        "forbidden_float",
        "unknown_target",
        "vacuous_guard",
        "# AU-S1",
        "priv_sel_",
        "priv_seq_",
        "priv_fsm_",
        "priv_neg_",
        "prom_sel_",
        "prom_seq_",
        "prom_fsm_",
        "prom_neg_",
        "fina_sel_",
        "fina_seq_",
        "fina_fsm_",
        "fina_neg_",
        "publ_sel_",
        "publ_seq_",
        "publ_fsm_",
        "publ_neg_",
    ]
    for sp in list_split_specs():
        if sp.sealed:
            forbidden_tokens.append(sp.authorized_seed_material)
            forbidden_tokens.append(sp.derived_generator_seed_hex)

    files_scanned = 0
    for p in sorted(bundle_dir.rglob("*")):
        if not p.is_file():
            continue
        files_scanned += 1
        rel = p.relative_to(bundle_dir).as_posix()
        text = p.read_text(encoding="utf-8")
        for tok in forbidden_tokens:
            if tok in rel or tok in text:
                raise AssertionError(
                    f"PRODUCER BUNDLE BLINDING LEAK in {rel}: forbidden token {tok!r} detected!"
                )
        if p.suffix == ".wrela":
            for ln in text.splitlines():
                if ln.lstrip().startswith("#"):
                    raise AssertionError(
                        f"PRODUCER BUNDLE HINT COMMENT LEAK in {rel}: {ln!r}"
                    )
    return {"bundle_files_scanned": files_scanned, "blinding_leaks_detected": 0}


def export_producer_bundle(
    split: str,
    dest_dir: Path,
    *,
    authorized_evaluator: bool = False,
) -> Tuple[Dict[str, Any], Dict[str, str]]:
    """Export a strictly blinded producer input bundle (opaque task IDs, clean `.wrela`
    specs, public inputs, and per-task budgets ONLY; strictly ZERO hint comments, ZERO
    `family`/`template_id`/`negative_refusal` tags, ZERO oracle params, ZERO sealed inputs).

    Returns `(bundle_index, evaluator_id_map)` where `evaluator_id_map` maps each opaque
    `producer_task_id` back to the evaluator-private `task_id` and is NEVER written to disk
    inside `dest_dir`.
    """
    spec, tasks = materialize_split_on_demand(split, authorized_evaluator=authorized_evaluator)
    dest_dir.mkdir(parents=True, exist_ok=True)
    exported: List[Dict[str, Any]] = []
    evaluator_id_map: Dict[str, str] = {}

    # Deterministic cryptographic-hash ordering prevents family/negative clustering leaks.
    for t in sorted(tasks, key=lambda item: item.opaque_producer_id):
        pid = t.opaque_producer_id
        evaluator_id_map[pid] = t.task_id
        tdir = dest_dir / pid
        tdir.mkdir(parents=True, exist_ok=True)
        (tdir / "spec_rv64.wrela").write_text(t.spec_rv64, encoding="utf-8")
        (tdir / "spec_wasm.wrela").write_text(t.spec_wasm, encoding="utf-8")
        if t.authored_spec is not None:
            (tdir / "authored.wrela").write_text(t.authored_spec, encoding="utf-8")
        exported.append(t.to_producer_view(blinded=True))

    index = {
        "schema_version": SCHEMA_VERSION_PRODUCER_BUNDLE,
        "benchmark_version": BENCHMARK_VERSION,
        "split": spec.split,
        "epoch": spec.epoch,
        "tasks": exported,
    }
    (dest_dir / "producer_bundle.json").write_text(json.dumps(index, indent=2) + "\n", encoding="utf-8")
    assert_producer_bundle_blinded(dest_dir)
    return index, evaluator_id_map
