#!/usr/bin/env python3
"""4-Split Manifest Commitment, Reproducibility Checker, and Public Calibration Materializer (AU-S1).

Enforces:
  1. Cryptographic pre-commitment to ALL 4 disjoint splits (`public_calibration`,
     `private_qualification`, `promotion_panel`, `final_sealed`) with SHA-256 seed
     commitments and canonical manifest digests.
  2. Strict pairwise disjointness across ALL 4 splits: zero shared `task_id`, zero
     shared `spec_name`, zero shared `spec_rv64_sha256` / `spec_wasm_sha256`, and
     zero shared canonical `BehaviorId` (verified via live `wrela check-spec`).
  3. Byte-identical reproducible regeneration from authorized seeds across independent runs.
  4. Strict isolation firewall: `materialize_public_calibration()` and
     `export_producer_bundle()` write ONLY public calibration contracts & public inputs,
     with an explicit leak scanner confirming ZERO sealed seeds, ZERO private tasks,
     ZERO sealed test vectors, and ZERO reference oracle parameters leak out.
"""

from __future__ import annotations

import hashlib
import json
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
    """Build all 4 splits (evaluator-only), verify strict pairwise disjointness, and return
    `(manifests_by_split, tasks_by_split, digests_by_split)`."""
    manifests: Dict[str, Dict[str, Any]] = {}
    tasks_by_split: Dict[str, List[GeneratedTask]] = {}
    digests: Dict[str, str] = {}

    seen_task_ids: Set[str] = set()
    seen_spec_names: Set[str] = set()
    seen_rv64_hashes: Set[str] = set()
    seen_wasm_hashes: Set[str] = set()
    seen_seed_commitments: Set[str] = set()

    for sp in list_split_specs():
        assert sp.seed_commitment_sha256 not in seen_seed_commitments, (
            f"duplicate seed commitment detected for split {sp.split}"
        )
        seen_seed_commitments.add(sp.seed_commitment_sha256)

        _, tasks, mf, digest = build_split_manifest(sp.split, authorized_evaluator=True)
        for t in tasks:
            assert t.task_id not in seen_task_ids, f"overlapping task_id across splits: {t.task_id}"
            assert t.spec_name not in seen_spec_names, f"overlapping spec_name across splits: {t.spec_name}"
            h_rv = t.canonical_spec_sha256("rv64im")
            h_wa = t.canonical_spec_sha256("wasm_int")
            assert h_rv not in seen_rv64_hashes, f"overlapping RV64 spec content across splits: {t.task_id}"
            assert h_wa not in seen_wasm_hashes, f"overlapping Wasm spec content across splits: {t.task_id}"
            seen_task_ids.add(t.task_id)
            seen_spec_names.add(t.spec_name)
            seen_rv64_hashes.add(h_rv)
            seen_wasm_hashes.add(h_wa)

        manifests[sp.split] = mf
        tasks_by_split[sp.split] = tasks
        digests[sp.split] = digest

    assert len(set(digests.values())) == len(SPLIT_NAMES), "all 4 split manifest digests must be distinct"
    return manifests, tasks_by_split, digests


def verify_reproducible_manifests() -> Dict[str, Any]:
    """Regenerate all 4 splits twice cleanly and verify byte-identical manifest digests."""
    m1, _, d1 = build_all_split_commitments()
    m2, _, d2 = build_all_split_commitments()
    for split in SPLIT_NAMES:
        b1 = canonical_json_bytes(m1[split])
        b2 = canonical_json_bytes(m2[split])
        if b1 != b2 or d1[split] != d2[split]:
            raise AssertionError(f"Non-deterministic manifest regeneration for split '{split}'!")

    # Also verify fail-closed guard rejects unauthorized access to sealed splits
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
    return {
        "reproducible_byte_identical": True,
        "sealed_split_access_guard_verified": True,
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
    """Run live `wrela check-spec --root <repo_root> --json` across EVERY generated spec in ALL 4
    splits, verifying:
      - Every satisfiable task passes `wrela check-spec` on BOTH `rv64im` and `wasm_int`
      - Exact `BehaviorId(rv64im) == BehaviorId(wasm_int)` and `DeployId(rv64im) != DeployId(wasm_int)`
      - Zero duplicate `BehaviorId` across all 4 splits (100% behavioral disjointness!)
      - Every negative task with `expected_rejection_boundary == 'source'` fails `wrela check-spec`!
      - Every negative task with `expected_rejection_boundary == 'deploy'` carries an unregistered target!
    """
    behavior_ids_by_task: Dict[str, str] = {}
    deploy_ids_by_task: Dict[str, Dict[str, str]] = {}
    seen_satisfiable_bids: Dict[str, str] = {}
    total_checked = 0
    source_rejected_negatives = 0
    refutable_checked_negatives = 0
    deploy_unsupported_negatives = 0

    with tempfile.TemporaryDirectory(prefix="au_s1_check_specs_") as td:
        td_path = Path(td)
        for split in SPLIT_NAMES:
            for t in tasks_by_split[split]:
                if t.satisfiable:
                    p_rv = td_path / f"{t.task_id}_rv64.wrela"
                    p_wa = td_path / f"{t.task_id}_wasm.wrela"
                    p_rv.write_text(t.spec_rv64, encoding="utf-8")
                    p_wa.write_text(t.spec_wasm, encoding="utf-8")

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
                    assert bid_rv not in seen_satisfiable_bids, (
                        f"BehaviorId collision between {t.task_id} and {seen_satisfiable_bids[bid_rv]}: {bid_rv}"
                    )
                    seen_satisfiable_bids[bid_rv] = t.task_id
                    behavior_ids_by_task[t.task_id] = bid_rv
                    deploy_ids_by_task[t.task_id] = {"rv64im": did_rv, "wasm_int": did_wa}
                else:
                    p_neg = td_path / f"{t.task_id}.wrela"
                    p_neg.write_text(t.spec_rv64, encoding="utf-8")
                    if t.expected_rejection_boundary == "source":
                        _run_check_spec(wrela_bin, repo_root, p_neg, expect_ok=False)
                        source_rejected_negatives += 1
                        total_checked += 1
                    elif t.expected_rejection_boundary == "deploy":
                        out_neg = _run_check_spec(wrela_bin, repo_root, p_neg, expect_ok=True)
                        assert out_neg["target"] not in BENCHMARK_TARGETS, (
                            f"{t.task_id}: expected unregistered target, got {out_neg['target']}"
                        )
                        behavior_ids_by_task[t.task_id] = out_neg["behavior_id"]
                        deploy_unsupported_negatives += 1
                        total_checked += 1
                    else:
                        # Mathematically refutable canonical specs parse cleanly at syntax layer
                        # and must be refuted (cannot have a valid 6-kernel proof/implementation)
                        out_neg = _run_check_spec(wrela_bin, repo_root, p_neg, expect_ok=True)
                        behavior_ids_by_task[t.task_id] = out_neg["behavior_id"]
                        refutable_checked_negatives += 1
                        total_checked += 1

    return {
        "total_specs_checked_live": total_checked,
        "unique_satisfiable_behavior_ids": len(seen_satisfiable_bids),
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
    pub_tasks = [t.to_producer_view() for t in tasks_by_split["public_calibration"]]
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
    """Audit `cas_seed/synthesis/public_calibration/` to guarantee ZERO sealed split leakage."""
    forbidden_tokens: List[str] = []
    for sp in list_split_specs():
        if sp.sealed:
            forbidden_tokens.append(sp.authorized_seed_material)
            forbidden_tokens.append(sp.derived_generator_seed_hex)
    # Also forbid any private split task IDs or oracle_params keys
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


def export_producer_bundle(split: str, dest_dir: Path, *, authorized_evaluator: bool = False) -> Dict[str, Any]:
    """Export an isolated producer input bundle (specs + public inputs + budgets ONLY;
    strictly ZERO oracle params, ZERO sealed inputs, ZERO seed preimages)."""
    spec, tasks = materialize_split_on_demand(split, authorized_evaluator=authorized_evaluator)
    dest_dir.mkdir(parents=True, exist_ok=True)
    exported: List[Dict[str, Any]] = []
    for t in tasks:
        tdir = dest_dir / t.task_id
        tdir.mkdir(parents=True, exist_ok=True)
        (tdir / "spec_rv64.wrela").write_text(t.spec_rv64, encoding="utf-8")
        (tdir / "spec_wasm.wrela").write_text(t.spec_wasm, encoding="utf-8")
        if t.authored_spec is not None:
            (tdir / "authored.wrela").write_text(t.authored_spec, encoding="utf-8")
        exported.append(t.to_producer_view())
    index = {
        "schema_version": SCHEMA_VERSION_PRODUCER_BUNDLE,
        "benchmark_version": BENCHMARK_VERSION,
        "split": spec.split,
        "epoch": spec.epoch,
        "tasks": exported,
    }
    (dest_dir / "producer_bundle.json").write_text(json.dumps(index, indent=2) + "\n", encoding="utf-8")
    return index
