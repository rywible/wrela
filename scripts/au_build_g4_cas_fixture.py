#!/usr/bin/env python3
"""Reproducible Clean-Store G4 `.cas/` Fixture Builder & Crash/Corruption Recovery Test (AU-00).

Materializes a genuine, diverse, populated clean-store G4 `.cas/` fixture on demand
using real G4 `wrela` and `wrela-admit` binaries to exercise clean-store admission,
multi-target selection, GC, and crash/corruption recovery WITHOUT ever committing `.cas/`
to Git (under clean-break steering `f24b24e`, `AU-E4` was dropped and no legacy G4-to-F2/F5
store migration shims are required).

Populated G4 `ReceiptKind` records included (5 of 7):
  1. `spec_stdlib_admission`  — Curated 6-package `stdlib/` (`wrela stdlib install` + `resolve`)
  2. `prooflib_admission`     — 6/6 sandboxed `WrelaIR` module (`wrela-admit install-prooflib`)
  3. `app_admission` (RV64)   — `min_u64` (`cas_seed/canonical/min_u64/`, promoted)
  4. `app_admission` (RV64)   — `seats_bitset` (`specs/machines/seats_bitset.wrela`, promoted)
  5. `app_admission` (dual)   — `add_u64` on BOTH `rv64im` AND `wasm_int` sharing one `BehaviorId`
  6. `adapter_admission`      — `frame_adapter.wasm` (`wasm_frame_adapter`)
  7. `refutation_admission`   — `rle_impossible_1024_512` (`wrela-admit refute` + live binary admit rejection)

Stage-2 bootstrap `ReceiptKind` records (`checker_admission`, `compiler_admission`) are
tracked separately under `AU-T3` (Stage-2 bootstrap provenance chain).

Modes:
  --out-cas <dir>             Materialize the populated clean-store `.cas/` fixture into `<dir>`.
  --write-manifest            Write deterministic manifest to `docs/unification/g4_cas_fixture_manifest.json`.
  --verify                    Materialize into an isolated temp directory, check all records,
                              `wrela ls`/`select`/`gc`, pure-verified layout, and compare deterministic
                              digests against `docs/unification/g4_cas_fixture_manifest.json`.
  --test-interrupted-restore  Simulate crash/interruption faults on the clean `.cas/` store:
                              (1) corrupted/truncated object -> fail-closed `CorruptObject` + clean atomic recovery
                              (2) truncated/corrupted `ChecksummedHead` -> fail-closed `CorruptHead` + clean atomic recovery
                              (3) missing head (orphan verified receipt) -> fail-closed `RecoveryRequired` + `wrela recover`
                              (4) interrupted write leaving truncated `.cas/receipts/<id>.json` AND stray `.tmp`
                                  files inside `.cas/` -> fail-closed `wrela gc`/`wrela select`/layout audit + clean atomic recovery
"""

from __future__ import annotations

import argparse
import glob
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

sys.dont_write_bytecode = True

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
DEFAULT_MANIFEST_PATH = REPO_ROOT / "docs" / "unification" / "g4_cas_fixture_manifest.json"
DEFAULT_PUB_KEY_BYTES = b"au00-g4-fixture-deterministic-official-publisher-key"


def _run_json(cmd: Sequence[str], cwd: Path, label: str, timeout: float = 300.0) -> Tuple[Dict[str, Any], float]:
    t0 = time.monotonic()
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout, check=False)
    dt = round(time.monotonic() - t0, 3)
    if p.returncode != 0:
        raise RuntimeError(
            f"{label} failed (rc={p.returncode})\nCMD: {' '.join(cmd)}\n"
            f"STDOUT:\n{p.stdout[-1500:]}\nSTDERR:\n{p.stderr[-1500:]}"
        )
    try:
        return json.loads(p.stdout), dt
    except json.JSONDecodeError as exc:
        raise RuntimeError(f"{label} returned non-JSON stdout:\n{p.stdout[:1000]}") from exc


def _run_expect_fail(cmd: Sequence[str], cwd: Path, label: str, match_tokens: Sequence[str], timeout: float = 120.0) -> str:
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout, check=False)
    combined = (p.stdout + "\n" + p.stderr).strip()
    if p.returncode == 0:
        raise AssertionError(f"FAIL [{label}]: expected non-zero exit, got 0!\nSTDOUT:\n{p.stdout[:800]}")
    if match_tokens and not any(tok.lower() in combined.lower() for tok in match_tokens):
        raise AssertionError(
            f"FAIL [{label}]: error did not match any of {match_tokens}:\n{combined[:1000]}"
        )
    return combined.splitlines()[0] if combined else f"rc={p.returncode}"


def audit_pure_verified_cas_layout(cas_dir: Path) -> Dict[str, Any]:
    """Assert `.cas/` contains strictly `{heads, lock, objects, receipts}` with zstd exports and honest sandbox flags."""
    top = sorted(os.listdir(cas_dir))
    extra = sorted(set(top) - {"heads", "lock", "objects", "receipts"})
    if extra:
        raise AssertionError(f"unexpected stray entries in pure-verified .cas/: {extra}")
    if (cas_dir / "unverified").exists():
        raise AssertionError("forbidden .cas/unverified directory exists")

    receipt_paths = sorted(glob.glob(str(cas_dir / "receipts" / "*.json")))
    if not receipt_paths:
        raise AssertionError("populated .cas/ contains zero receipts")

    kinds_count: Dict[str, int] = {}
    zstd_exports = 0
    receipt_summaries: List[Dict[str, Any]] = []
    for rp in receipt_paths:
        data = json.loads(Path(rp).read_text(encoding="utf-8"))
        body = data["canonical_body"]
        kind = body["kind"]
        kinds_count[kind] = kinds_count.get(kind, 0) + 1
        if kind == "spec_stdlib_admission":
            if body["sandboxed"] is not False:
                raise AssertionError(f"spec_stdlib_admission must honestly record sandboxed=false: {rp}")
        else:
            if body["sandboxed"] is not True:
                raise AssertionError(f"non-stdlib receipt must record sandboxed=true: {rp}")
            if body["kernels_ok"] != 6 or body["kernels_total"] != 6:
                raise AssertionError(f"non-stdlib receipt must have 6/6 kernels: {rp}")
        for k in ("challenge_export_digest", "proof_export_digest"):
            dig = body.get(k)
            if dig:
                magic = (cas_dir / "objects" / dig).read_bytes()[:4]
                if magic != b"\x28\xb5\x2f\xfd":
                    raise AssertionError(f"export object {dig} is not zstd-compressed")
                zstd_exports += 1
        receipt_summaries.append(
            {
                "receipt_id": Path(rp).stem,
                "kind": kind,
                "behavior_id": body.get("behavior_id"),
                "deploy_id": body.get("deploy_id"),
                "isa_profile": body.get("isa_profile"),
                "memory_mode": body.get("memory_mode"),
                "artifact_sha256": body.get("artifact_sha256"),
                "core_kernel_id": body.get("core_kernel_id"),
                "target_cone_id": body.get("target_cone_id"),
                "sandboxed": body.get("sandboxed"),
                "kernels_ok": body.get("kernels_ok"),
                "kernels_total": body.get("kernels_total"),
            }
        )

    receipt_summaries.sort(
        key=lambda r: (
            r["kind"],
            r["isa_profile"] or "",
            r["behavior_id"] or "",
            r["artifact_sha256"] or "",
        )
    )
    object_files = sorted(os.listdir(cas_dir / "objects"))
    head_files = sorted(
        p.relative_to(cas_dir / "heads").as_posix()
        for p in (cas_dir / "heads").rglob("*")
        if p.is_file()
    )
    return {
        "top_level_entries": top,
        "receipt_count": len(receipt_summaries),
        "receipt_kinds_count": dict(sorted(kinds_count.items())),
        "object_count": len(object_files),
        "zstd_export_count": zstd_exports,
        "head_slots": head_files,
        "receipts": receipt_summaries,
    }


def build_populated_g4_cas(
    repo_root: Path,
    cas_dir: Path,
    staging_dir: Path,
) -> Dict[str, Any]:
    """Build the complete populated G4 `.cas/` fixture using real G4 tools."""
    wrela = repo_root / "target/release/wrela"
    admit = repo_root / "target/release/wrela-admit"
    if not wrela.is_file() or not admit.is_file():
        raise RuntimeError("target/release/{wrela,wrela-admit} must be built first")

    cas_dir.mkdir(parents=True, exist_ok=True)
    staging_dir.mkdir(parents=True, exist_ok=True)
    records: Dict[str, Any] = {}
    timings: Dict[str, float] = {}

    # 1. Curated 6-package stdlib install + resolve
    pub_key = staging_dir / "pub.key"
    pub_policy = staging_dir / "pub_policy.json"
    pub_key.write_bytes(DEFAULT_PUB_KEY_BYTES)
    key_sha = hashlib.sha256(DEFAULT_PUB_KEY_BYTES).hexdigest()
    pub_policy.write_text(
        json.dumps(
            {
                "record_type": "official_publisher_policy",
                "schema_version": 1,
                "publisher_id": "wrela-au00-g4-fixture-official",
                "authorized_key_sha256s": [key_sha],
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )
    std_j, dt = _run_json(
        [
            str(wrela),
            "stdlib",
            "install",
            "--from-dir",
            str(repo_root / "stdlib"),
            "--official-policy",
            str(pub_policy),
            "--official-publisher-key",
            str(pub_key),
            "--cas",
            str(cas_dir),
            "--root",
            str(repo_root),
            "--json",
        ],
        repo_root,
        "stdlib install",
    )
    timings["stdlib_install_s"] = dt
    res_j, _ = _run_json(
        [
            str(wrela),
            "stdlib",
            "resolve",
            "--package",
            "std.postgres",
            "--package",
            "std.rabbitmq",
            "--cas",
            str(cas_dir),
            "--root",
            str(repo_root),
            "--json",
        ],
        repo_root,
        "stdlib resolve",
    )
    records["spec_stdlib"] = {
        "receipt_id": std_j["receipt_id"],
        "package_count": std_j["package_count"],
        "resolved_closure_count": res_j["package_count"],
        "closure_semantic_digest": res_j["closure_semantic_digest"],
    }

    # 2. 6/6 sandboxed Prooflib admission (`WrelaIR`)
    pl_j, dt = _run_json(
        [
            str(admit),
            "install-prooflib",
            "--root",
            str(repo_root),
            "--cas",
            str(cas_dir),
            "--name",
            "WrelaIR",
            "--source",
            str(repo_root / "cas_seed/ir/WrelaIR.lean"),
            "--json",
        ],
        repo_root,
        "install-prooflib WrelaIR",
    )
    timings["prooflib_wrelair_s"] = dt
    records["prooflib_wrelair"] = {
        "receipt_id": pl_j["receipt_id"],
        "install_record_digest": pl_j["install_record_digest"],
        "module": "WrelaIR",
        "kernels": f"{pl_j['verdict']['kernels_ok']}/{pl_j['verdict']['kernels_total']}",
        "sandboxed": pl_j["verdict"]["sandboxed"],
    }

    # 3. RV64 `min_u64` canonical admission (promoted)
    min_cost = (repo_root / "cas_seed/canonical/min_u64/cost.txt").read_text(encoding="utf-8").strip()
    min_j, dt = _run_json(
        [
            str(wrela),
            "admit",
            "--spec",
            "cas_seed/canonical/min_u64/spec.wrela",
            "--bin",
            "cas_seed/canonical/min_u64/prog.bin",
            "--cost",
            min_cost,
            "--solution-lean",
            "cas_seed/canonical/min_u64/Solution.lean",
            "--promote",
            "--cas",
            str(cas_dir),
            "--root",
            str(repo_root),
            "--json",
        ],
        repo_root,
        "admit rv64 min_u64",
    )
    timings["admit_rv64_min_u64_s"] = dt
    records["rv64_min_u64"] = {
        "behavior_id": min_j["behavior_id"],
        "deploy_id": min_j.get("deploy_id"),
        "receipt_id": min_j["receipt_id"],
        "artifact_sha256": min_j["artifact_sha256"],
        "isa_profile": min_j["isa_profile"],
    }

    # 4. RV64 `seats_bitset` stateful machine admission (promoted)
    seats_cost = (repo_root / "cas_seed/corpus_core/bins/seats.cost.txt").read_text(encoding="utf-8").strip()
    seats_j, dt = _run_json(
        [
            str(wrela),
            "admit",
            "--spec",
            "specs/machines/seats_bitset.wrela",
            "--bin",
            "cas_seed/corpus_core/bins/seats.bin",
            "--cost",
            seats_cost,
            "--solution-lean",
            "cas_seed/corpus_core/SeatsProof.lean",
            "--promote",
            "--cas",
            str(cas_dir),
            "--root",
            str(repo_root),
            "--json",
        ],
        repo_root,
        "admit rv64 seats_bitset",
    )
    timings["admit_rv64_seats_s"] = dt
    records["rv64_seats_bitset"] = {
        "behavior_id": seats_j["behavior_id"],
        "deploy_id": seats_j.get("deploy_id"),
        "receipt_id": seats_j["receipt_id"],
        "artifact_sha256": seats_j["artifact_sha256"],
        "isa_profile": seats_j["isa_profile"],
    }

    # 5a. Dual-target `add_u64` on `wasm_int`
    wasm_j, dt = _run_json(
        [
            str(wrela),
            "admit",
            "--spec",
            "cas_seed/targets/wasm/smoke/smoke_add_u64.wrela",
            "--bin",
            "cas_seed/targets/wasm/smoke/smoke_add_u64.wasm",
            "--target",
            "wasm_int",
            "--cost",
            "0,11,0,3,0,2,0,0",
            "--challenge-lean",
            "cas_seed/targets/wasm/smoke/smoke_add_u64_challenge.lean",
            "--solution-lean",
            "cas_seed/targets/wasm/smoke/smoke_add_u64_solution.lean",
            "--cas",
            str(cas_dir),
            "--root",
            str(repo_root),
            "--json",
        ],
        repo_root,
        "admit wasm_int smoke_add_u64",
    )
    timings["admit_wasm_add_u64_s"] = dt

    # 5b. Dual-target `add_u64` on `rv64im` sharing identical BehaviorId
    rv_add_j, dt = _run_json(
        [
            str(wrela),
            "admit",
            "--spec",
            "cas_seed/targets/wasm/smoke/smoke_add_u64_rv64.wrela",
            "--bin",
            "cas_seed/targets/wasm/smoke/smoke_add_u64_rv64.bin",
            "--cost",
            "0,2,0,0,0,1,0,0",
            "--solution-lean",
            "cas_seed/targets/wasm/smoke/smoke_add_u64_rv64_solution.lean",
            "--cas",
            str(cas_dir),
            "--root",
            str(repo_root),
            "--json",
        ],
        repo_root,
        "admit rv64im smoke_add_u64",
    )
    timings["admit_rv64_add_u64_s"] = dt
    if wasm_j["behavior_id"] != rv_add_j["behavior_id"]:
        raise AssertionError("dual-target add_u64 BehaviorId mismatch between wasm_int and rv64im")
    records["dual_target_add_u64"] = {
        "shared_behavior_id": wasm_j["behavior_id"],
        "wasm_int": {
            "deploy_id": wasm_j.get("deploy_id"),
            "receipt_id": wasm_j["receipt_id"],
            "artifact_sha256": wasm_j["artifact_sha256"],
            "target_cone_id": wasm_j["target_cone_id"],
            "target_modules": wasm_j["target_modules"],
        },
        "rv64im": {
            "deploy_id": rv_add_j.get("deploy_id"),
            "receipt_id": rv_add_j["receipt_id"],
            "artifact_sha256": rv_add_j["artifact_sha256"],
            "target_cone_id": rv_add_j["target_cone_id"],
            "target_modules": rv_add_j["target_modules"],
        },
    }

    # 6. `wasm_frame_adapter` admission
    adp_j, dt = _run_json(
        [
            str(wrela),
            "admit-adapter",
            "--bin",
            "cas_seed/targets/wasm/adapter/frame_adapter.wasm",
            "--solution-lean",
            "cas_seed/targets/wasm/adapter/frame_adapter_solution.lean",
            "--cas",
            str(cas_dir),
            "--root",
            str(repo_root),
            "--json",
        ],
        repo_root,
        "admit-adapter frame_adapter.wasm",
    )
    timings["admit_wasm_adapter_s"] = dt
    records["wasm_frame_adapter"] = {
        "receipt_id": adp_j["receipt_id"],
        "adapter_sha256": adp_j["adapter_sha256"],
        "slot": adp_j["slot"],
        "target_cone_id": adp_j["target_cone_id"],
    }

    # 7. Refutation receipt (`rle_impossible_1024_512`)
    ref_exp_dir = staging_dir / "rle_impossible_expand"
    ref_exp_j, _ = _run_json(
        [
            str(wrela),
            "expand",
            "specs/algorithms/rle_impossible_1024_512.wrela",
            "--out-dir",
            str(ref_exp_dir),
            "--root",
            str(repo_root),
            "--json",
        ],
        repo_root,
        "expand rle_impossible_1024_512",
    )
    ref_j, dt = _run_json(
        [
            str(admit),
            "refute",
            "--spec",
            "specs/algorithms/rle_impossible_1024_512.wrela",
            "--behavior-tlv",
            str(ref_exp_dir / "behavior.tlv"),
            "--deploy-tlv",
            str(ref_exp_dir / "deploy.tlv"),
            "--behavior-id",
            ref_exp_j["behavior_id"],
            "--challenge-lean",
            "cas_seed/corpus_data/rle_impossible_1024_512/Challenge.lean",
            "--solution-lean",
            "cas_seed/corpus_data/rle_impossible_1024_512/Solution.lean",
            "--cas",
            str(cas_dir),
            "--root",
            str(repo_root),
            "--json",
        ],
        repo_root,
        "refute rle_impossible_1024_512",
    )
    timings["refute_rle_impossible_s"] = dt
    # Verify live binary admission for refuted rle_impossible_1024_512 is rejected fail-closed!
    ref_reject_diag = _run_expect_fail(
        [
            str(wrela),
            "admit",
            "--spec",
            "specs/algorithms/rle_impossible_1024_512.wrela",
            "--bin",
            "cas_seed/canonical/min_u64/prog.bin",
            "--cost",
            min_cost,
            "--solution-lean",
            "cas_seed/corpus_data/rle_impossible_1024_512/Solution.lean",
            "--cas",
            str(cas_dir),
            "--root",
            str(repo_root),
            "--json",
        ],
        repo_root,
        "refuted_rle_binary_admit_rejected",
        ["refut", "reject", "fail", "error", "mismatch", "cannot"],
    )
    records["refutation_rle_impossible_1024_512"] = {
        "behavior_id": ref_exp_j["behavior_id"],
        "receipt_id": ref_j["receipt_id"],
        "record_digest": ref_j["record_digest"],
        "kernels": f"{ref_j['verdict']['kernels_ok']}/{ref_j['verdict']['kernels_total']}",
        "sandboxed": ref_j["verdict"]["sandboxed"],
        "binary_admission_rejected": True,
        "binary_admission_rejection_diagnostic": ref_reject_diag,
    }

    # Verify live CLI selection & GC across populated store
    sel_w, _ = _run_json(
        [
            str(wrela),
            "select",
            "--behavior",
            wasm_j["behavior_id"],
            "--target",
            "wasm_int",
            "--cas",
            str(cas_dir),
            "--root",
            str(repo_root),
            "--json",
        ],
        repo_root,
        "select wasm_int",
    )
    if sel_w["selected"]["receipt_id"] != wasm_j["receipt_id"]:
        raise AssertionError("wrela select wasm_int returned wrong receipt")

    sel_r, _ = _run_json(
        [
            str(wrela),
            "select",
            "--behavior",
            wasm_j["behavior_id"],
            "--target",
            "rv64im",
            "--cas",
            str(cas_dir),
            "--root",
            str(repo_root),
            "--json",
        ],
        repo_root,
        "select rv64im",
    )
    if sel_r["selected"]["receipt_id"] != rv_add_j["receipt_id"]:
        raise AssertionError("wrela select rv64im returned wrong receipt")

    _run_json([str(wrela), "ls", "--cas", str(cas_dir), "--root", str(repo_root), "--json"], repo_root, "wrela ls")
    _run_json([str(wrela), "gc", "--cas", str(cas_dir), "--root", str(repo_root), "--json"], repo_root, "wrela gc")

    layout = audit_pure_verified_cas_layout(cas_dir)
    return {
        "schema_version": "wrela.au.g4_cas_fixture_manifest.v1",
        "release_gate": "G4",
        "builder_script": "scripts/au_build_g4_cas_fixture.py",
        "fixture_purpose": "Reproducible clean-store admission, selection, GC, and crash/corruption recovery fixture (clean-break steering f24b24e; no legacy G4-to-F2/F5 store migration required).",
        "receipt_kind_coverage": {
            "populated_in_fixture": [
                "adapter_admission",
                "app_admission",
                "prooflib_admission",
                "refutation_admission",
                "spec_stdlib_admission",
            ],
            "tracked_separately": {
                "checker_admission": "Tracked separately under AU-T3 (Stage-2 bootstrap checker K1.bin provenance chain).",
                "compiler_admission": "Tracked separately under AU-T3 (Stage-2 bootstrap self-hosted compiler C.bin provenance chain).",
            },
        },
        "core_kernel_id": min_j["core_kernel_id"],
        "records": records,
        "layout": layout,
        "timings_seconds": timings,
    }


def run_interrupted_restore_tests(repo_root: Path, golden_cas: Path, manifest: Dict[str, Any]) -> Dict[str, Any]:
    """Simulate real crash/interruption faults during G4 `.cas/` restore and verify fail-closed recovery."""
    wrela = repo_root / "target/release/wrela"
    min_rec = manifest["records"]["rv64_min_u64"]
    min_bid = min_rec["behavior_id"]
    min_rid = min_rec["receipt_id"]
    min_art = min_rec["artifact_sha256"]
    cases: List[Dict[str, Any]] = []

    with tempfile.TemporaryDirectory(prefix="au00_interrupted_restore_") as td:
        td_p = Path(td)

        # Case 1: Truncated/corrupted verified object during interrupted copy -> fail-closed CorruptObject + clean recovery
        cas1 = td_p / "cas_corrupt_obj"
        shutil.copytree(golden_cas, cas1)
        obj_p = cas1 / "objects" / min_art
        orig_bytes = obj_p.read_bytes()
        # Simulate truncated copy (half written)
        obj_p.write_bytes(orig_bytes[: max(1, len(orig_bytes) // 2)])
        diag_gc = _run_expect_fail(
            [str(wrela), "gc", "--cas", str(cas1), "--root", str(repo_root)],
            repo_root,
            "interrupted_obj_copy_gc",
            ["corrupt", "digest", "mismatch", "CorruptObject"],
        )
        diag_insp = _run_expect_fail(
            [str(wrela), "inspect", min_art, "--cas", str(cas1), "--root", str(repo_root)],
            repo_root,
            "interrupted_obj_copy_inspect",
            ["corrupt", "digest", "mismatch", "CorruptObject"],
        )
        # Clean atomic recovery from intact source object
        tmp_obj = td_p / "stage_obj.tmp"
        tmp_obj.write_bytes(orig_bytes)
        os.replace(tmp_obj, obj_p)
        _run_json([str(wrela), "gc", "--cas", str(cas1), "--root", str(repo_root), "--json"], repo_root, "cas1 gc after recovery")
        audit_pure_verified_cas_layout(cas1)
        cases.append(
            {
                "case": "truncated_object_during_restore",
                "fail_closed_gc": diag_gc,
                "fail_closed_inspect": diag_insp,
                "clean_recovery_verified": True,
            }
        )

        # Case 2: Interrupted head write (truncated ChecksummedHead JSON) -> fail-closed CorruptHead + clean recovery
        cas2 = td_p / "cas_corrupt_head"
        shutil.copytree(golden_cas, cas2)
        head_p = cas2 / "heads" / "candidates" / min_bid
        orig_head = head_p.read_bytes()
        head_p.write_bytes(orig_head[:16])  # truncated mid-write
        diag_head_ls = _run_expect_fail(
            [str(wrela), "ls", "--cas", str(cas2), "--root", str(repo_root)],
            repo_root,
            "interrupted_head_write_ls",
            ["corrupt", "head", "malformed", "parse", "json", "mismatch"],
        )
        diag_head_gc = _run_expect_fail(
            [str(wrela), "gc", "--cas", str(cas2), "--root", str(repo_root)],
            repo_root,
            "interrupted_head_write_gc",
            ["corrupt", "head", "malformed", "parse", "json", "mismatch"],
        )
        tmp_head = td_p / "stage_head.tmp"
        tmp_head.write_bytes(orig_head)
        os.replace(tmp_head, head_p)
        _run_json([str(wrela), "gc", "--cas", str(cas2), "--root", str(repo_root), "--json"], repo_root, "cas2 gc after recovery")
        audit_pure_verified_cas_layout(cas2)
        cases.append(
            {
                "case": "truncated_checksummed_head_during_restore",
                "fail_closed_ls": diag_head_ls,
                "fail_closed_gc": diag_head_gc,
                "clean_recovery_verified": True,
            }
        )

        # Case 3: Missing head after interrupted restore (orphan verified receipt) -> RecoveryRequired -> wrela recover
        cas3 = td_p / "cas_missing_head"
        shutil.copytree(golden_cas, cas3)
        (cas3 / "heads" / "candidates" / min_bid).unlink()
        diag_missing = _run_expect_fail(
            [str(wrela), "gc", "--cas", str(cas3), "--root", str(repo_root)],
            repo_root,
            "missing_head_recovery_required",
            ["RecoveryRequired", "recovery", "missing", "head", "orphan"],
        )
        _run_json(
            [
                str(wrela),
                "recover",
                "--spec",
                "cas_seed/canonical/min_u64/spec.wrela",
                "--receipt",
                min_rid,
                "--reason",
                "AU-00 interrupted restore head recovery",
                "--cas",
                str(cas3),
                "--root",
                str(repo_root),
                "--json",
            ],
            repo_root,
            "cas3 wrela recover",
        )
        _run_json([str(wrela), "gc", "--cas", str(cas3), "--root", str(repo_root), "--json"], repo_root, "cas3 gc after recover")
        audit_pure_verified_cas_layout(cas3)
        cases.append(
            {
                "case": "missing_head_recovery_required_and_wrela_recover",
                "fail_closed_gc": diag_missing,
                "clean_recovery_verified": True,
            }
        )

        # Case 4: Real interrupted-write corruption boundary inside `.cas/`:
        #         Inject a truncated `.cas/receipts/<id>.json` AND stray `.tmp` files inside `.cas/`,
        #         verify `wrela gc`, `wrela select`, and pure-verified layout audit fail closed
        #         (detecting corrupt receipt & stray `.tmp` artifact; refusing selection),
        #         then verify clean atomic restore recovers the verified store with zero partial roots!
        cas4 = td_p / "cas_interrupted_write_receipt_and_tmp"
        shutil.copytree(golden_cas, cas4)
        rec_p = cas4 / "receipts" / f"{min_rid}.json"
        orig_rec = rec_p.read_bytes()
        rec_p.write_bytes(orig_rec[:24])  # truncated mid-JSON receipt write
        stray_top_tmp = cas4 / "interrupted_write.tmp"
        stray_top_tmp.write_bytes(b"incomplete-interrupted-cas-write")
        stray_rec_tmp = cas4 / "receipts" / f"{min_rid}.json.9999.tmp"
        stray_rec_tmp.write_bytes(orig_rec[:32])

        diag_rec_gc = _run_expect_fail(
            [str(wrela), "gc", "--cas", str(cas4), "--root", str(repo_root)],
            repo_root,
            "interrupted_write_corrupt_receipt_gc",
            ["corrupt", "receipt", "json", "unterminated", "malformed", "parse", "mismatch"],
        )
        diag_rec_sel = _run_expect_fail(
            [str(wrela), "select", "--behavior", min_bid, "--target", "rv64im", "--cas", str(cas4), "--root", str(repo_root)],
            repo_root,
            "interrupted_write_corrupt_receipt_select",
            ["corrupt", "receipt", "json", "unterminated", "malformed", "parse", "mismatch"],
        )
        stray_layout_diag = None
        try:
            audit_pure_verified_cas_layout(cas4)
        except AssertionError as exc:
            stray_layout_diag = str(exc)
        if stray_layout_diag is None or "interrupted_write.tmp" not in stray_layout_diag:
            raise AssertionError(
                f"pure-verified CAS layout audit failed to reject stray .tmp file: {stray_layout_diag}"
            )

        # Clean atomic restore from intact verified receipt + remove stray interrupted `.tmp` artifacts
        tmp_rec_stage = td_p / "stage_receipt_restore.tmp"
        tmp_rec_stage.write_bytes(orig_rec)
        os.replace(tmp_rec_stage, rec_p)
        stray_top_tmp.unlink()
        stray_rec_tmp.unlink()

        sel_rec = _run_json(
            [str(wrela), "select", "--behavior", min_bid, "--target", "rv64im", "--cas", str(cas4), "--root", str(repo_root), "--json"],
            repo_root,
            "cas4 select after recovery",
        )[0]
        if sel_rec["selected"]["receipt_id"] != min_rid:
            raise AssertionError(f"cas4 select after recovery returned wrong receipt: {sel_rec}")
        _run_json([str(wrela), "ls", "--cas", str(cas4), "--root", str(repo_root), "--json"], repo_root, "cas4 ls after recovery")
        _run_json([str(wrela), "gc", "--cas", str(cas4), "--root", str(repo_root), "--json"], repo_root, "cas4 gc after recovery")
        layout4 = audit_pure_verified_cas_layout(cas4)
        stray_tmps_left = [p.name for p in cas4.rglob("*.tmp")]
        if stray_tmps_left:
            raise AssertionError(f"stray .tmp files remained after recovery: {stray_tmps_left}")
        cases.append(
            {
                "case": "truncated_receipt_and_stray_tmp_during_interrupted_write",
                "fail_closed_gc": diag_rec_gc.replace(str(td_p), "<tmp>"),
                "fail_closed_select": diag_rec_sel.replace(str(td_p), "<tmp>"),
                "stray_tmp_detected": stray_layout_diag,
                "cas_top_level_after_recovery": layout4["top_level_entries"],
                "zero_partial_roots_verified": True,
                "clean_recovery_verified": True,
            }
        )

    # Normalize temp paths in all case diagnostics so callers never leak /tmp/... random suffixes
    for c in cases:
        for k in ("fail_closed_gc", "fail_closed_inspect", "fail_closed_ls", "fail_closed_select"):
            if k in c and isinstance(c[k], str):
                c[k] = c[k].replace(str(td_p), "<tmp>")

    return {
        "ok": True,
        "interrupted_restore_cases_passed": len(cases),
        "cases": cases,
    }


def _is_sha256_hex(val: Any) -> bool:
    return isinstance(val, str) and len(val) == 64 and all(c in "0123456789abcdef" for c in val)


def _strip_non_deterministic(manifest: Dict[str, Any]) -> Dict[str, Any]:
    """Normalize run-varying fields while keeping every semantic/content digest strictly pinned.

    Two non-semantic G4 fields vary across fresh admissions:
      1. `lean4export` NDJSON ordering varies across fresh Lean elaborations, which shifts
         `challenge_export_digest` / `proof_export_digest` and therefore Lean-exported
         `receipt_id` / `install_record_digest` / `record_digest`.
      2. `SpecStdlibManifest` embeds `installed_at_unix = now_unix_secs()` (in `cas_write.rs`),
         which shifts `spec_stdlib_admission`'s manifest `artifact_sha256` and `receipt_id`
         while keeping `closure_semantic_digest` strictly deterministic.

    Every semantic and content digest (`core_kernel_id`, `behavior_id`, `deploy_id`,
    `closure_semantic_digest`, all binary/source `artifact_sha256`, `adapter_sha256`,
    `target_cone_id`, `target_modules`, `head_slots`, `object_count`, `zstd_export_count`,
    `receipt_kinds_count`, `kernels_ok/total`, `sandboxed`) remains verified bit-for-bit.
    """
    m = json.loads(json.dumps(manifest))
    m.pop("timings_seconds", None)

    recs = m.get("records", {})
    if "spec_stdlib" in recs and "receipt_id" in recs["spec_stdlib"]:
        assert _is_sha256_hex(recs["spec_stdlib"]["receipt_id"]), "invalid spec_stdlib.receipt_id"
        recs["spec_stdlib"]["receipt_id"] = "<timestamped_spec_stdlib_receipt_sha256>"
    for key in ("prooflib_wrelair", "rv64_min_u64", "rv64_seats_bitset", "wasm_frame_adapter", "refutation_rle_impossible_1024_512"):
        if key in recs:
            for dig_field in ("receipt_id", "install_record_digest", "record_digest"):
                if dig_field in recs[key]:
                    assert _is_sha256_hex(recs[key][dig_field]), f"invalid sha256 at records.{key}.{dig_field}"
                    recs[key][dig_field] = "<lean4export_derived_sha256>"
    if "dual_target_add_u64" in recs:
        for tgt in ("wasm_int", "rv64im"):
            if tgt in recs["dual_target_add_u64"] and "receipt_id" in recs["dual_target_add_u64"][tgt]:
                assert _is_sha256_hex(recs["dual_target_add_u64"][tgt]["receipt_id"])
                recs["dual_target_add_u64"][tgt]["receipt_id"] = "<lean4export_derived_sha256>"

    layout = m.get("layout", {})
    for r in layout.get("receipts", []):
        assert _is_sha256_hex(r.get("receipt_id")), f"invalid receipt_id in layout: {r}"
        if r.get("kind") == "spec_stdlib_admission":
            assert _is_sha256_hex(r.get("artifact_sha256")), f"invalid spec_stdlib artifact_sha256: {r}"
            r["receipt_id"] = "<timestamped_spec_stdlib_receipt_sha256>"
            r["artifact_sha256"] = "<timestamped_spec_stdlib_manifest_sha256>"
        else:
            r["receipt_id"] = "<lean4export_derived_sha256>"
    layout["receipts"] = sorted(
        layout.get("receipts", []),
        key=lambda r: (
            r["kind"],
            r["isa_profile"] or "",
            r["behavior_id"] or "",
            r["artifact_sha256"] or "",
        ),
    )
    return m


def _first_diff(a: Any, b: Any, path: str = "$") -> Optional[str]:
    if type(a) is not type(b):
        return f"{path}: type {type(a).__name__} != {type(b).__name__} ({a!r} vs {b!r})"
    if isinstance(a, dict):
        if set(a.keys()) != set(b.keys()):
            return f"{path}: keys {sorted(a.keys())} != {sorted(b.keys())}"
        for k in sorted(a.keys()):
            d = _first_diff(a[k], b[k], f"{path}.{k}")
            if d:
                return d
        return None
    if isinstance(a, list):
        if len(a) != len(b):
            return f"{path}: len {len(a)} != {len(b)}"
        for i, (x, y) in enumerate(zip(a, b)):
            d = _first_diff(x, y, f"{path}[{i}]")
            if d:
                return d
        return None
    if a != b:
        return f"{path}: {a!r} != {b!r}"
    return None


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description="Populated G4 .cas/ Fixture Builder & Interrupted-Restore Test (AU-00).")
    p.add_argument("--repo-root", type=Path, default=REPO_ROOT)
    p.add_argument("--out-cas", type=Path, help="Destination directory for populated G4 .cas/ fixture (never commit .cas/!)")
    p.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST_PATH)
    p.add_argument("--write-manifest", action="store_true", help="Write deterministic manifest JSON to --manifest")
    p.add_argument("--verify", action="store_true", help="Build into isolated temp dir and verify deterministic match against --manifest")
    p.add_argument("--test-interrupted-restore", action="store_true", help="Run interrupted restore crash/recovery tests")
    p.add_argument("--json", action="store_true", dest="as_json")
    return p


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = build_parser().parse_args(argv)
    repo_root = args.repo_root.resolve()

    with tempfile.TemporaryDirectory(prefix="au00_g4_cas_work_") as td:
        td_p = Path(td)
        cas_dir = args.out_cas.resolve() if args.out_cas else (td_p / "cas")
        staging_dir = td_p / "staging"

        manifest = build_populated_g4_cas(repo_root, cas_dir, staging_dir)

        if args.write_manifest:
            args.manifest.parent.mkdir(parents=True, exist_ok=True)
            args.manifest.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

        verify_info: Optional[Dict[str, Any]] = None
        if args.verify:
            expected = json.loads(args.manifest.read_text(encoding="utf-8"))
            norm_obs = _strip_non_deterministic(manifest)
            norm_exp = _strip_non_deterministic(expected)
            if norm_obs != norm_exp:
                diff_msg = _first_diff(norm_exp, norm_obs)
                raise AssertionError(
                    "G4 CAS fixture deterministic manifest mismatch!\n"
                    f"first_diff (expected vs observed): {diff_msg}\n"
                    f"expected keys/counts: {expected['layout']['receipt_kinds_count']}\n"
                    f"observed keys/counts: {manifest['layout']['receipt_kinds_count']}"
                )
            verify_info = {
                "deterministic_manifest_match": True,
                "receipt_count": manifest["layout"]["receipt_count"],
                "receipt_kinds_count": manifest["layout"]["receipt_kinds_count"],
                "head_slots": manifest["layout"]["head_slots"],
            }

        restore_info: Optional[Dict[str, Any]] = None
        if args.test_interrupted_restore:
            restore_info = run_interrupted_restore_tests(repo_root, cas_dir, manifest)

        out = {
            "ok": True,
            "core_kernel_id": manifest["core_kernel_id"],
            "receipt_count": manifest["layout"]["receipt_count"],
            "receipt_kinds_count": manifest["layout"]["receipt_kinds_count"],
            "object_count": manifest["layout"]["object_count"],
            "zstd_export_count": manifest["layout"]["zstd_export_count"],
            "verify": verify_info,
            "interrupted_restore": restore_info,
        }
        if args.as_json:
            print(json.dumps(out, indent=2))
        else:
            print(
                f"au_build_g4_cas_fixture: PASS | receipts={out['receipt_count']} "
                f"kinds={out['receipt_kinds_count']} objects={out['object_count']} "
                f"zstd_exports={out['zstd_export_count']}"
            )
            if verify_info:
                print("  OK  deterministic manifest verified bit-for-bit")
            if restore_info:
                print(f"  OK  interrupted-restore tests passed ({restore_info['interrupted_restore_cases_passed']} cases)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
