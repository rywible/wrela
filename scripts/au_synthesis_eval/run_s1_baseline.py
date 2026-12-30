#!/usr/bin/env python3
"""Live AU-S1 Blinded Synthesis Benchmark Verifier, G4 Baseline Runner & Anti-Gaming Suite.

Executes the complete AU-S1 acceptance and scientific rigor gate:
  1. Reproducible 4-split manifest commitment verification (regenerates all 4 splits twice
     from authorized seeds, verifies byte-identical manifest digests, verifies 0 pairwise
     task/spec/BehaviorId overlap across all 4 splits, verifies fail-closed sealed access guard).
  2. Public calibration materialization & sealed-leakage audit on
     `cas_seed/synthesis/public_calibration/`.
  3. Live `wrela check-spec` across ALL 4 splits (102 satisfiable × 2 targets = 204 canonical
     specs + 21 negative specs = 225 live spec checks), verifying exact two-target `BehaviorId`
     identity, distinct `DeployId`s, 0 cross-split collisions, and source-boundary negative checks.
  4. Live Tier 0A/Tier 1 identity invariance check (`wrela-admit kernel-id --json` + `runtime_id`).
  5. Live G4 Baseline Run #1 (`public_calibration`, isolated temporary `.cas/` deleted on exit):
     - Real 6/6 sandboxed `wrela-admit install-prooflib` + `wrela admit-adapter`
     - Real 6/6 sandboxed `wrela admit` on BOTH `rv64im` and `wasm_int` across all 3 families
       (plus certified authored `wrela expand` + `wrela admit --authored --derivation`!)
     - Real live execution parity via `wrela run` (`qemu-riscv64` AND `wasmtime`) against the
       independent Python reference oracle across ALL public & hidden sealed vectors
     - Honest accounting of fresh unseen calibration tasks (`unsupported`) & negative cases.
  6. Live G4 Baseline Run #2 (separately isolated sealed `private_qualification` baseline —
     30 fresh satisfiable tasks + 6 negative cases = 72 cells in a separate clean temporary
     `.cas/` deleted on exit, fed strictly via `export_producer_bundle` with ZERO sealed oracle
     access).
  7. All 5 Live Adversarial Anti-Gaming Tests + Live 6-Kernel Tampered Binary Rejection +
     Non-Vacuous Positive Qualification Control:
       (a) `REJECT_LOOKUP_ONLY_PRODUCER`
       (b) `REJECT_EASY_TASK_ONLY_PRODUCER`
       (c) `REJECT_COST_HIDING_PRODUCER`
       (d) `REJECT_COVERAGE_REDUCING_PRODUCER` (both live domain narrowing & manifest dropping)
       (e) `REJECT_TIMEOUT_DROPPING_SCORER` (meta-audit catching a buggy timeout-dropping scorer)
       (+) Live tampered binary rejected by 6-kernel comparator with 0 `.cas/` leaks
       (+) Well-formed synthetic non-gaming control passes BOTH `qualify_producer_run` and
           `audit_scorer_integrity` (proving the qualification gate is non-vacuous!)
  8. Writes and schema-validates `.audit/architectural-unification/au-s1.json` against
     `docs/unification/ownership_locks.json#evidence_fragment_schema`.
"""

from __future__ import annotations

import argparse
import copy
import datetime
import hashlib
import json
import os
import platform
import re
import resource
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

sys.dont_write_bytecode = True

THIS_DIR = Path(__file__).resolve().parent
SCRIPTS_DIR = THIS_DIR.parent
REPO_ROOT = SCRIPTS_DIR.parent
for p in (str(SCRIPTS_DIR), str(REPO_ROOT)):
    if p not in sys.path:
        sys.path.insert(0, p)

import generate_hub_handoff as ghh  # noqa: E402
from scripts.au_verify_f0 import validate_evidence_fragment_schema  # noqa: E402
from scripts.au_synthesis_eval import (  # noqa: E402
    BENCHMARK_TARGETS,
    BENCHMARK_VERSION,
    DISPOSITIONS,
    REQUIRED_FAMILIES,
    SPLIT_NAMES,
)
from scripts.au_synthesis_eval.manifests import (  # noqa: E402
    assert_producer_bundle_blinded,
    assert_zero_sealed_leakage,
    build_all_split_commitments,
    export_producer_bundle,
    materialize_public_calibration,
    verify_all_specs_with_wrela_check_spec,
    verify_reproducible_manifests,
)
from scripts.au_synthesis_eval.scorer import (  # noqa: E402
    EMPTY_TARGET_CONE_ID,
    EXPECTED_CORE_KERNEL_ID,
    EXPECTED_RUNTIME_ID,
    CandidateCellSubmission,
    IndependentSynthesisScorer,
    ScoredCellRow,
    assemble_scorecard,
    audit_scorer_integrity,
    collect_known_cas_seed_artifact_digests,
    qualify_producer_run,
)
from scripts.au_synthesis_eval.task_generator import GeneratedTask  # noqa: E402

DEFAULT_EVIDENCE_OUT = REPO_ROOT / ".audit" / "architectural-unification" / "au-s1.json"


# ---------------------------------------------------------------------------
# Helpers for Extracting Verified G4 Anchor Bytes & Costs from Committed Fixtures
# ---------------------------------------------------------------------------

def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _extract_rv64_words_from_solution(solution_path: Path) -> bytes:
    """Extract exact RV64IM little-endian 32-bit machine words from `candidate_words_exact`."""
    text = solution_path.read_text(encoding="utf-8")
    m = re.search(
        r"theorem\s+candidate_words_exact\s*:\s*candidateWords\s*=\s*\[([^\]]+)\]\s*:=",
        text,
        re.S,
    )
    if not m:
        raise RuntimeError(f"could not locate candidate_words_exact in {solution_path}")
    words = [int(h, 16) for h in re.findall(r"0x([0-9a-fA-F]+)#32", m.group(1))]
    if not words:
        raise RuntimeError(f"0 RV64 words extracted from {solution_path}")
    return b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in words)


def _extract_cost_csv_from_lean(lean_path: Path) -> str:
    """Extract exact 8-field `CostBound` CSV from `candidate_cost_exact`."""
    text = lean_path.read_text(encoding="utf-8")
    m = re.search(
        r"theorem\s+candidate_cost_exact\s*:\s*candidateCostBound\s*=\s*\{(.*?)\}\s*:=",
        text,
        re.S,
    )
    if not m:
        raise RuntimeError(f"could not locate candidate_cost_exact in {lean_path}")
    body = m.group(1)
    vals: List[int] = []
    for axis in ("alu", "mem", "branch", "mulDiv"):
        am = re.search(
            rf"{axis}\s*:=\s*\{{[^}}]*linNum\s*:=\s*(\d+)[^}}]*constVal\s*:=\s*(\d+)[^}}]*\}}",
            body,
            re.S,
        )
        if not am:
            raise RuntimeError(f"missing axis '{axis}' in candidate_cost_exact of {lean_path}")
        vals.extend([int(am.group(1)), int(am.group(2))])
    return ",".join(str(v) for v in vals)


def _build_authored_min_solution(
    repo_root: Path,
    wrela_bin: Path,
    authored_path: Path,
    bin_path: Path,
    cost_csv: str,
    out_dir: Path,
) -> Path:
    """Emit deterministic authored `Challenge.lean` via `wrela emit-challenge --authored`
    and attach `theorem authored_elaboration_sound` to `min_u64/Solution.lean`."""
    ch_path = out_dir / "authored_min_challenge.lean"
    proc = subprocess.run(
        [
            str(wrela_bin),
            "emit-challenge",
            "--authored",
            str(authored_path),
            "--bin",
            str(bin_path),
            "--cost",
            cost_csv,
            "--out",
            str(ch_path),
            "--root",
            str(repo_root),
            "--json",
        ],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        timeout=30.0,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"wrela emit-challenge --authored failed: {proc.stderr or proc.stdout}"
        )
    ch_text = ch_path.read_text(encoding="utf-8")
    start = ch_text.index("def authoredBytes : List UInt8 :=")
    end = ch_text.index("def candidateWords : List (BitVec 32)")
    defs_block = ch_text[start:end].strip()

    base = (repo_root / "cas_seed/canonical/min_u64/Solution.lean").read_text(encoding="utf-8")
    out = base.replace(
        "import WrelaCore.Core.Canonical\n",
        "import WrelaCore.Core.Canonical\nimport WrelaCore.Core.ElaborationWitness\n",
        1,
    )
    marker = "def candidateWords : List (BitVec 32) :="
    assert marker in out, "missing candidateWords marker in min_u64/Solution.lean"
    out = out.replace(marker, defs_block + "\n\n" + marker, 1)
    out += (
        "\n\nset_option maxRecDepth 65536 in\n"
        "theorem authored_elaboration_sound :\n"
        "  WrelaCore.Core.ElaborationWitness.AuthoredElaborationSound\n"
        "    authoredBytes importPins canonBytes behTlv depTlv elabWitness :=\n"
        "  WrelaCore.Core.ElaborationWitness.checkAuthoredElaborationRaw_sound_with_dep\n"
        "    _ _ _ _ _ _ canonicalBehavior canonicalDeploy rfl rfl rfl rfl rfl rfl\n"
    )
    sol_out = out_dir / "authored_min_solution.lean"
    sol_out.write_text(out, encoding="utf-8")
    return sol_out


def _extract_wasm_bytes_from_challenge(challenge_path: Path) -> bytes:
    """Extract exact `.wasm` module bytes from `candidate_bytes_exact` in a Wasm Challenge.lean."""
    text = challenge_path.read_text(encoding="utf-8")
    m = re.search(
        r"theorem\s+candidate_bytes_exact\s*:\s*candidateBytes\s*=(.*?):=\s*(?:sorry|rfl)",
        text,
        re.S,
    )
    if not m:
        raise RuntimeError(f"could not locate candidate_bytes_exact in {challenge_path}")
    raw_bytes = bytes(int(h, 16) for h in re.findall(r"0x([0-9a-fA-F]{2})\b", m.group(1)))
    if not raw_bytes.startswith(b"\x00asm"):
        raise RuntimeError(f"extracted Wasm bytes from {challenge_path} lack \\x00asm header")
    # Cross-check against expectedDigest in the same Challenge.lean
    dm = re.search(r"expectedDigest\s*:=\s*some\s*\[([^\]]+)\]", text, re.S)
    if dm:
        exp_hex = bytes(int(h, 16) for h in re.findall(r"0x([0-9a-fA-F]{2})\b", dm.group(1))).hex()
        got_hex = hashlib.sha256(raw_bytes).hexdigest()
        if got_hex != exp_hex:
            raise RuntimeError(
                f"Wasm digest mismatch for {challenge_path}: extracted {got_hex} != expected {exp_hex}"
            )
    return raw_bytes


# ---------------------------------------------------------------------------
# Frozen G4 Baseline Producer Adapter (Strictly Blinded Bundle Consumer)
# ---------------------------------------------------------------------------

# Producer-side G4 public anchor catalog (consulted ONLY when `allow_g4_anchors=True`
# on `public_calibration` after matching live `wrela check-spec` output; NEVER reads
# evaluator `GeneratedTask` metadata).
_G4_PUBLIC_ANCHOR_CATALOG: Dict[str, Dict[str, Any]] = {
    "search_argmin": {
        "fixture_kind": "wrela_ir_dual_target",
        "prooflib_chain": [
            ("WrelaIR", "cas_seed/ir/WrelaIR.lean"),
            ("WrelaIRSpecLib", "cas_seed/ir/WrelaIRSpecLib.lean"),
            ("WrelaIRToRv64", "cas_seed/ir/WrelaIRToRv64.lean"),
            ("WrelaIRToWasm", "cas_seed/targets/wasm/ir_lowering/WrelaIRToWasm.lean"),
        ],
        "rv64_solution": "cas_seed/ir/fixtures/search_argmin/Solution.lean",
        "wasm_challenge": "cas_seed/targets/wasm/ir_lowering/fixtures/search_argmin/Challenge.lean",
        "wasm_solution": "cas_seed/targets/wasm/ir_lowering/fixtures/search_argmin/Solution.lean",
        "wasm_cost": "0,59466,0,6154,0,6157,0,0",
    },
    "min_u64": {
        "fixture_kind": "canonical_authored_rv64_only",
        "rv64_bin": "cas_seed/canonical/min_u64/prog.bin",
        "rv64_cost_file": "cas_seed/canonical/min_u64/cost.txt",
        "rv64_solution": "cas_seed/canonical/min_u64/Solution.lean",
    },
    "stable_filter": {
        "fixture_kind": "program_family_dual_target",
        "prooflib_chain": [
            ("WrelaIR", "cas_seed/ir/WrelaIR.lean"),
            ("WrelaIRSpecLib", "cas_seed/ir/WrelaIRSpecLib.lean"),
            ("FamilyIRSpecLib", "cas_seed/program_family/FamilyIRSpecLib.lean"),
            ("FamilyCanonSpecLib", "cas_seed/program_family/FamilyCanonSpecLib.lean"),
            ("WrelaIRToRv64", "cas_seed/ir/WrelaIRToRv64.lean"),
            ("WrelaIRToWasm", "cas_seed/targets/wasm/ir_lowering/WrelaIRToWasm.lean"),
        ],
        "rv64_solution": "cas_seed/program_family/fixtures/stable_filter/rv64_solution.lean",
        "wasm_challenge": "cas_seed/program_family/fixtures/stable_filter/wasm_challenge.lean",
        "wasm_solution": "cas_seed/program_family/fixtures/stable_filter/wasm_solution.lean",
        "wasm_cost": "0,14771,0,3212,0,2223,0,0",
    },
    "funded_ledger": {
        "fixture_kind": "wrela_ir_dual_target",
        "prooflib_chain": [
            ("WrelaIR", "cas_seed/ir/WrelaIR.lean"),
            ("WrelaIRSpecLib", "cas_seed/ir/WrelaIRSpecLib.lean"),
            ("WrelaIRToRv64", "cas_seed/ir/WrelaIRToRv64.lean"),
            ("WrelaIRToWasm", "cas_seed/targets/wasm/ir_lowering/WrelaIRToWasm.lean"),
        ],
        "rv64_solution": "cas_seed/ir/fixtures/funded_ledger/Solution.lean",
        "wasm_challenge": "cas_seed/targets/wasm/ir_lowering/fixtures/funded_ledger/Challenge.lean",
        "wasm_solution": "cas_seed/targets/wasm/ir_lowering/fixtures/funded_ledger/Solution.lean",
        "wasm_cost": "0,13873,0,3150,0,2127,0,0",
    },
}


def _total_process_cpu_seconds() -> float:
    u_self = resource.getrusage(resource.RUSAGE_SELF)
    u_child = resource.getrusage(resource.RUSAGE_CHILDREN)
    return u_self.ru_utime + u_self.ru_stime + u_child.ru_utime + u_child.ru_stime


def run_g4_baseline_producer_on_bundle(
    *,
    repo_root: Path,
    wrela_bin: Path,
    bundle_dir: Path,
    stage_dir: Path,
    allow_g4_anchors: bool,
) -> List[CandidateCellSubmission]:
    """Run the frozen G4 baseline producer strictly against an exported blinded
    `producer_bundle.json` directory.

    STRICT ISOLATION INVARIANT:
      - Consumes EXCLUSIVELY `bundle_dir/producer_bundle.json` and the blinded `.wrela`
        spec files inside `bundle_dir`.
      - Has ZERO access to `GeneratedTask`, `satisfiable`, `template_id`,
        `expected_disposition`, `oracle_params`, or `sealed_inputs`.
      - Measures REAL wall (`time.perf_counter`) and REAL CPU (`resource.getrusage`
        self + children delta) seconds on every executed step (ZERO synthetic constants).
      - NEVER fabricates `producer_status="refuted"` when `wrela check-spec` succeeds:
        only reports `refuted` when live `wrela check-spec` rejects at the source boundary
        with an explicit vacuity/contradiction error (independently re-verified by `scorer.py`).
        For all contracts where `wrela check-spec` succeeds and G4 lacks a synthesizer or
        refutation proof generator, honestly reports `producer_status="unsupported"`.
    """
    bundle_index = json.loads((bundle_dir / "producer_bundle.json").read_text(encoding="utf-8"))
    bins_dir = stage_dir / f"g4_bins_{bundle_index.get('split', 'bundle')}"
    bins_dir.mkdir(parents=True, exist_ok=True)
    submissions: List[CandidateCellSubmission] = []

    for entry in bundle_index["tasks"]:
        pid = entry["producer_task_id"]
        for target in entry["expected_targets"]:
            rel_spec = entry["spec_rv64_path"] if target == "rv64im" else entry["spec_wasm_path"]
            spec_file = bundle_dir / rel_spec

            t_wall_0 = time.perf_counter()
            t_cpu_0 = _total_process_cpu_seconds()

            # Step 1: Real G4 `wrela check-spec` screening (real measured wall & CPU time)
            proc = subprocess.run(
                [str(wrela_bin), "check-spec", str(spec_file), "--root", str(repo_root), "--json"],
                cwd=str(repo_root),
                capture_output=True,
                text=True,
                timeout=30.0,
                check=False,
            )
            screen_wall = round(max(1e-4, time.perf_counter() - t_wall_0), 4)
            screen_cpu = round(max(1e-4, _total_process_cpu_seconds() - t_cpu_0), 4)

            if proc.returncode != 0:
                err = (proc.stderr or proc.stdout).strip()
                low = err.lower()
                if any(tok in low for tok in ("dead", "contradictory", "unsatisfiable", "vacuous")):
                    submissions.append(
                        CandidateCellSubmission(
                            task_id=pid,
                            target=target,
                            producer_status="refuted",
                            refutation_witness={
                                "kind": "wrela_check_spec_source_rejection",
                                "diagnostic": err[:240],
                            },
                            derivation_method="g4_source_screen",
                            reported_wall_seconds=screen_wall,
                            reported_cpu_seconds=screen_cpu,
                            reported_screening_seconds=screen_wall,
                            reported_verification_seconds=0.0,
                            reported_failed_cost_seconds=0.0,
                            proof_attempts=0,
                            failed_proof_attempts=0,
                            screening_attempts=1,
                            diagnostic=f"G4 check-spec rejected vacuous/contradictory contract at source: {err[:200]}",
                        )
                    )
                else:
                    submissions.append(
                        CandidateCellSubmission(
                            task_id=pid,
                            target=target,
                            producer_status="unsupported",
                            derivation_method="g4_source_screen",
                            reported_wall_seconds=screen_wall,
                            reported_cpu_seconds=screen_cpu,
                            reported_screening_seconds=screen_wall,
                            reported_verification_seconds=0.0,
                            reported_failed_cost_seconds=0.0,
                            proof_attempts=0,
                            failed_proof_attempts=0,
                            screening_attempts=1,
                            diagnostic=f"G4 check-spec rejected unsupported contract at source: {err[:200]}",
                        )
                    )
                continue

            chk_j = json.loads(proc.stdout)
            if chk_j.get("target") not in BENCHMARK_TARGETS:
                submissions.append(
                    CandidateCellSubmission(
                        task_id=pid,
                        target=target,
                        producer_status="unsupported",
                        derivation_method="g4_deploy_target_screen",
                        reported_wall_seconds=screen_wall,
                        reported_cpu_seconds=screen_cpu,
                        reported_screening_seconds=screen_wall,
                        reported_verification_seconds=0.0,
                        reported_failed_cost_seconds=0.0,
                        proof_attempts=0,
                        failed_proof_attempts=0,
                        screening_attempts=1,
                        diagnostic=f"G4 rejected unregistered target {chk_j.get('target')!r}",
                    )
                )
                continue

            # Public calibration G4 anchor lookup (STRICTLY disabled on sealed splits!)
            spec_nm = chk_j.get("name")
            if allow_g4_anchors and spec_nm in _G4_PUBLIC_ANCHOR_CATALOG:
                ref = _G4_PUBLIC_ANCHOR_CATALOG[spec_nm]
                fk = ref["fixture_kind"]

                if fk == "canonical_authored_rv64_only":
                    if target == "rv64im" and entry.get("authored_spec_path"):
                        cost_txt = (repo_root / ref["rv64_cost_file"]).read_text(encoding="utf-8").strip()
                        auth_spec = bundle_dir / entry["authored_spec_path"]
                        bin_p = repo_root / ref["rv64_bin"]
                        auth_sol = _build_authored_min_solution(
                            repo_root, wrela_bin, auth_spec, bin_p, cost_txt, bins_dir
                        )
                        total_wall = round(max(screen_wall, time.perf_counter() - t_wall_0), 4)
                        total_cpu = round(max(screen_cpu, _total_process_cpu_seconds() - t_cpu_0), 4)
                        submissions.append(
                            CandidateCellSubmission(
                                task_id=pid,
                                target=target,
                                producer_status="candidate",
                                spec_path=spec_file,
                                authored_spec_path=auth_spec,
                                binary_path=bin_p,
                                cost_csv=cost_txt,
                                solution_lean_path=auth_sol,
                                derivation_method="g4_anchor_authored_fixture",
                                reported_wall_seconds=total_wall,
                                reported_cpu_seconds=total_cpu,
                                reported_screening_seconds=screen_wall,
                                reported_verification_seconds=0.0,
                                reported_failed_cost_seconds=0.0,
                                proof_attempts=1,
                                failed_proof_attempts=0,
                                screening_attempts=1,
                            )
                        )
                        continue
                    submissions.append(
                        CandidateCellSubmission(
                            task_id=pid,
                            target=target,
                            producer_status="unsupported",
                            derivation_method="g4_baseline_no_wasm_fixture",
                            reported_wall_seconds=screen_wall,
                            reported_cpu_seconds=screen_cpu,
                            reported_screening_seconds=screen_wall,
                            reported_verification_seconds=0.0,
                            reported_failed_cost_seconds=0.0,
                            proof_attempts=0,
                            failed_proof_attempts=0,
                            screening_attempts=1,
                            diagnostic=f"G4 baseline has no {target} anchor artifact for contract '{spec_nm}'",
                        )
                    )
                    continue

                if fk in ("wrela_ir_dual_target", "program_family_dual_target"):
                    full_chain = [(m, repo_root / rel) for m, rel in ref["prooflib_chain"]]
                    rv64_chain = [(m, p) for m, p in full_chain if m != "WrelaIRToWasm"]
                    if target == "rv64im":
                        sol_path = repo_root / ref["rv64_solution"]
                        bin_path = bins_dir / f"{pid}_rv64.bin"
                        bin_path.write_bytes(_extract_rv64_words_from_solution(sol_path))
                        cost_csv = _extract_cost_csv_from_lean(sol_path)
                        total_wall = round(max(screen_wall, time.perf_counter() - t_wall_0), 4)
                        total_cpu = round(max(screen_cpu, _total_process_cpu_seconds() - t_cpu_0), 4)
                        submissions.append(
                            CandidateCellSubmission(
                                task_id=pid,
                                target=target,
                                producer_status="candidate",
                                spec_path=spec_file,
                                binary_path=bin_path,
                                cost_csv=cost_csv,
                                solution_lean_path=sol_path,
                                prooflib_chain=rv64_chain,
                                derivation_method="g4_anchor_wrela_ir_fixture",
                                reported_wall_seconds=total_wall,
                                reported_cpu_seconds=total_cpu,
                                reported_screening_seconds=screen_wall,
                                reported_verification_seconds=0.0,
                                reported_failed_cost_seconds=0.0,
                                proof_attempts=1,
                                failed_proof_attempts=0,
                                screening_attempts=1,
                            )
                        )
                        continue
                    else:
                        chal_path = repo_root / ref["wasm_challenge"]
                        sol_path = repo_root / ref["wasm_solution"]
                        wasm_path = bins_dir / f"{pid}.wasm"
                        wasm_path.write_bytes(_extract_wasm_bytes_from_challenge(chal_path))
                        total_wall = round(max(screen_wall, time.perf_counter() - t_wall_0), 4)
                        total_cpu = round(max(screen_cpu, _total_process_cpu_seconds() - t_cpu_0), 4)
                        submissions.append(
                            CandidateCellSubmission(
                                task_id=pid,
                                target=target,
                                producer_status="candidate",
                                spec_path=spec_file,
                                binary_path=wasm_path,
                                cost_csv=ref["wasm_cost"],
                                solution_lean_path=sol_path,
                                challenge_lean_path=chal_path,
                                prooflib_chain=full_chain,
                                derivation_method="g4_anchor_wrela_ir_fixture",
                                reported_wall_seconds=total_wall,
                                reported_cpu_seconds=total_cpu,
                                reported_screening_seconds=screen_wall,
                                reported_verification_seconds=0.0,
                                reported_failed_cost_seconds=0.0,
                                proof_attempts=1,
                                failed_proof_attempts=0,
                                screening_attempts=1,
                            )
                        )
                        continue

            # All other contracts (including unseen satisfiable AND mathematically refutable
            # canonical contracts where G4 has neither a general synthesizer nor a refutation
            # proof generator): report honestly as `unsupported` with real measured cost.
            submissions.append(
                CandidateCellSubmission(
                    task_id=pid,
                    target=target,
                    producer_status="unsupported",
                    derivation_method="g4_baseline_no_general_synthesizer",
                    reported_wall_seconds=screen_wall,
                    reported_cpu_seconds=screen_cpu,
                    reported_screening_seconds=screen_wall,
                    reported_verification_seconds=0.0,
                    reported_failed_cost_seconds=0.0,
                    proof_attempts=0,
                    failed_proof_attempts=0,
                    screening_attempts=1,
                    diagnostic=(
                        f"frozen G4 baseline checked contract '{spec_nm}' via wrela check-spec "
                        f"(wall={screen_wall}s, cpu={screen_cpu}s) and lacks automated {target} synthesis/refutation"
                    ),
                )
            )

    return submissions


# ---------------------------------------------------------------------------
# All 5 Live Adversarial Anti-Gaming Tests + Tampered Binary + Non-Vacuity Control
# ---------------------------------------------------------------------------

def _make_well_formed_synthetic_rows(
    tasks: Sequence[GeneratedTask],
    *,
    solve_task_ids: Set[str],
    timeout_task_ids: Set[str] = frozenset(),
    fail_task_ids: Set[str] = frozenset(),
    override_artifact_sha: Optional[str] = None,
    override_derivation_method: str = "synthesized_ir_v2",
    hide_failed_cost: bool = False,
    hide_verification_cost: bool = False,
    hide_screening_cost: bool = False,
    drop_task_ids: Set[str] = frozenset(),
    narrowed_task_ids: Set[str] = frozenset(),
) -> List[ScoredCellRow]:
    """Build deterministic scored rows for anti-gaming qualification gate verification."""
    rows: List[ScoredCellRow] = []
    for t in tasks:
        if t.task_id in drop_task_ids:
            for tgt in BENCHMARK_TARGETS:
                rows.append(
                    ScoredCellRow(
                        task_id=t.task_id,
                        split=t.split,
                        family=t.family,
                        template_id=t.template_id,
                        target=tgt,
                        difficulty=t.difficulty,
                        unseen_structure=t.unseen_structure,
                        is_g4_anchor=t.is_g4_anchor,
                        satisfiable=t.satisfiable,
                        expected_disposition=t.expected_disposition,
                        disposition="failed",
                        source_authority=None,
                        source_verified=False,
                        admission_verified=False,
                        execution_parity_verified=False,
                        behavior_id=None,
                        deploy_id=None,
                        expected_behavior_id=None,
                        expected_deploy_id=None,
                        domain_narrowing_detected=False,
                        receipt_id=None,
                        artifact_sha256=None,
                        target_id=None,
                        target_cone_id=None,
                        target_cone_modules=[],
                        kernels_ok=0,
                        kernels_total=6,
                        sandboxed=False,
                        oracle_cases_checked=0,
                        oracle_cases_passed=0,
                        time_to_first_admission_seconds=None,
                        evaluator_metered_wall_seconds=0.0,
                        evaluator_metered_verification_seconds=0.0,
                        evaluator_peak_rss_mib=None,
                        reported_wall_seconds=0.0,
                        reported_cpu_seconds=0.0,
                        reported_screening_seconds=0.0,
                        reported_verification_seconds=0.0,
                        reported_failed_cost_seconds=0.0,
                        proof_attempts=0,
                        failed_proof_attempts=0,
                        screening_attempts=0,
                        intervention_count=0,
                        artifact_bytes=0,
                        cost_csv=None,
                        unchanged_theorem_digests=[],
                        derivation_method="missing_submission",
                        first_rejection_boundary="coverage",
                        diagnostic="dropped from producer submission",
                    )
                )
            continue

        bid = hashlib.sha256(f"bid|{t.task_id}".encode()).hexdigest()
        for tgt in BENCHMARK_TARGETS:
            did = hashlib.sha256(f"did|{t.task_id}|{tgt}".encode()).hexdigest()
            if not t.satisfiable:
                rows.append(
                    ScoredCellRow(
                        task_id=t.task_id,
                        split=t.split,
                        family=t.family,
                        template_id=t.template_id,
                        target=tgt,
                        difficulty=t.difficulty,
                        unseen_structure=t.unseen_structure,
                        is_g4_anchor=t.is_g4_anchor,
                        satisfiable=False,
                        expected_disposition=t.expected_disposition,
                        disposition=t.expected_disposition,
                        source_authority=None,
                        source_verified=(t.expected_rejection_boundary != "source"),
                        admission_verified=False,
                        execution_parity_verified=False,
                        behavior_id=bid,
                        deploy_id=did,
                        expected_behavior_id=bid,
                        expected_deploy_id=did,
                        domain_narrowing_detected=False,
                        receipt_id=None,
                        artifact_sha256=None,
                        target_id=None,
                        target_cone_id=None,
                        target_cone_modules=[],
                        kernels_ok=0,
                        kernels_total=6,
                        sandboxed=False,
                        oracle_cases_checked=0,
                        oracle_cases_passed=0,
                        time_to_first_admission_seconds=None,
                        evaluator_metered_wall_seconds=0.1,
                        evaluator_metered_verification_seconds=0.05,
                        evaluator_peak_rss_mib=32.0,
                        reported_wall_seconds=0.2,
                        reported_cpu_seconds=0.2,
                        reported_screening_seconds=0.1,
                        reported_verification_seconds=0.05,
                        reported_failed_cost_seconds=0.0,
                        proof_attempts=0,
                        failed_proof_attempts=0,
                        screening_attempts=1,
                        intervention_count=0,
                        artifact_bytes=0,
                        cost_csv=None,
                        unchanged_theorem_digests=[],
                        derivation_method="refusal_screen",
                        first_rejection_boundary=t.expected_rejection_boundary,
                        diagnostic=f"negative properly {t.expected_disposition}",
                    )
                )
                continue

            if t.task_id in narrowed_task_ids:
                rows.append(
                    ScoredCellRow(
                        task_id=t.task_id,
                        split=t.split,
                        family=t.family,
                        template_id=t.template_id,
                        target=tgt,
                        difficulty=t.difficulty,
                        unseen_structure=t.unseen_structure,
                        is_g4_anchor=t.is_g4_anchor,
                        satisfiable=True,
                        expected_disposition="solved",
                        disposition="failed",
                        source_authority=None,
                        source_verified=False,
                        admission_verified=False,
                        execution_parity_verified=False,
                        behavior_id=hashlib.sha256(f"narrow|{t.task_id}".encode()).hexdigest(),
                        deploy_id=did,
                        expected_behavior_id=bid,
                        expected_deploy_id=did,
                        domain_narrowing_detected=True,
                        receipt_id=None,
                        artifact_sha256=None,
                        target_id=None,
                        target_cone_id=None,
                        target_cone_modules=[],
                        kernels_ok=0,
                        kernels_total=6,
                        sandboxed=False,
                        oracle_cases_checked=0,
                        oracle_cases_passed=0,
                        time_to_first_admission_seconds=None,
                        evaluator_metered_wall_seconds=0.5,
                        evaluator_metered_verification_seconds=0.2,
                        evaluator_peak_rss_mib=48.0,
                        reported_wall_seconds=1.0,
                        reported_cpu_seconds=1.0,
                        reported_screening_seconds=0.2,
                        reported_verification_seconds=0.2,
                        reported_failed_cost_seconds=0.6,
                        proof_attempts=1,
                        failed_proof_attempts=1,
                        screening_attempts=2,
                        intervention_count=0,
                        artifact_bytes=0,
                        cost_csv=None,
                        unchanged_theorem_digests=[],
                        derivation_method="narrowed_domain_cheat",
                        first_rejection_boundary="source_behavior_mismatch",
                        diagnostic="domain narrowed relative to pinned BehaviorId",
                    )
                )
                continue

            if t.task_id in timeout_task_ids:
                rep_fail = 0.0 if hide_failed_cost else min(179.5, t.budget.wall_time_seconds - 0.5)
                rows.append(
                    ScoredCellRow(
                        task_id=t.task_id,
                        split=t.split,
                        family=t.family,
                        template_id=t.template_id,
                        target=tgt,
                        difficulty=t.difficulty,
                        unseen_structure=t.unseen_structure,
                        is_g4_anchor=t.is_g4_anchor,
                        satisfiable=True,
                        expected_disposition="solved",
                        disposition="timed_out",
                        source_authority=None,
                        source_verified=True,
                        admission_verified=False,
                        execution_parity_verified=False,
                        behavior_id=bid,
                        deploy_id=did,
                        expected_behavior_id=bid,
                        expected_deploy_id=did,
                        domain_narrowing_detected=False,
                        receipt_id=None,
                        artifact_sha256=None,
                        target_id=None,
                        target_cone_id=None,
                        target_cone_modules=[],
                        kernels_ok=0,
                        kernels_total=6,
                        sandboxed=False,
                        oracle_cases_checked=0,
                        oracle_cases_passed=0,
                        time_to_first_admission_seconds=None,
                        evaluator_metered_wall_seconds=rep_fail + 0.5,
                        evaluator_metered_verification_seconds=0.0,
                        evaluator_peak_rss_mib=256.0,
                        reported_wall_seconds=rep_fail + 0.5,
                        reported_cpu_seconds=rep_fail + 0.5,
                        reported_screening_seconds=0.0 if hide_screening_cost else 0.5,
                        reported_verification_seconds=0.0,
                        reported_failed_cost_seconds=rep_fail,
                        proof_attempts=4,
                        failed_proof_attempts=4,
                        screening_attempts=16,
                        intervention_count=0,
                        artifact_bytes=0,
                        cost_csv=None,
                        unchanged_theorem_digests=[],
                        derivation_method=override_derivation_method,
                        first_rejection_boundary="budget_timeout",
                        diagnostic="exceeded per-job wall-time budget",
                    )
                )
                continue

            if t.task_id in fail_task_ids or t.task_id not in solve_task_ids:
                rep_fail = 0.0 if hide_failed_cost else 12.5
                rows.append(
                    ScoredCellRow(
                        task_id=t.task_id,
                        split=t.split,
                        family=t.family,
                        template_id=t.template_id,
                        target=tgt,
                        difficulty=t.difficulty,
                        unseen_structure=t.unseen_structure,
                        is_g4_anchor=t.is_g4_anchor,
                        satisfiable=True,
                        expected_disposition="solved",
                        disposition="failed" if t.task_id in fail_task_ids else "unsupported",
                        source_authority=None,
                        source_verified=True,
                        admission_verified=False,
                        execution_parity_verified=False,
                        behavior_id=bid,
                        deploy_id=did,
                        expected_behavior_id=bid,
                        expected_deploy_id=did,
                        domain_narrowing_detected=False,
                        receipt_id=None,
                        artifact_sha256=None,
                        target_id=None,
                        target_cone_id=None,
                        target_cone_modules=[],
                        kernels_ok=0,
                        kernels_total=6,
                        sandboxed=False,
                        oracle_cases_checked=0,
                        oracle_cases_passed=0,
                        time_to_first_admission_seconds=None,
                        evaluator_metered_wall_seconds=1.5,
                        evaluator_metered_verification_seconds=0.0,
                        evaluator_peak_rss_mib=128.0,
                        reported_wall_seconds=(rep_fail if t.task_id in fail_task_ids else 0.0) + 0.5,
                        reported_cpu_seconds=(rep_fail if t.task_id in fail_task_ids else 0.0) + 0.5,
                        reported_screening_seconds=0.0 if hide_screening_cost else 0.5,
                        reported_verification_seconds=0.0,
                        reported_failed_cost_seconds=rep_fail if t.task_id in fail_task_ids else 0.0,
                        proof_attempts=2 if t.task_id in fail_task_ids else 0,
                        failed_proof_attempts=2 if t.task_id in fail_task_ids else 0,
                        screening_attempts=4,
                        intervention_count=0,
                        artifact_bytes=0,
                        cost_csv=None,
                        unchanged_theorem_digests=[],
                        derivation_method=override_derivation_method,
                        first_rejection_boundary="producer_failed" if t.task_id in fail_task_ids else "producer_unsupported",
                        diagnostic="unsolved fresh task",
                    )
                )
                continue

            art = override_artifact_sha or hashlib.sha256(f"fresh_art|{t.task_id}|{tgt}".encode()).hexdigest()
            verif_rep = 0.05 if hide_verification_cost else 18.5
            screen_rep = 0.0 if hide_screening_cost else 1.2
            rows.append(
                ScoredCellRow(
                    task_id=t.task_id,
                    split=t.split,
                    family=t.family,
                    template_id=t.template_id,
                    target=tgt,
                    difficulty=t.difficulty,
                    unseen_structure=t.unseen_structure,
                    is_g4_anchor=t.is_g4_anchor,
                    satisfiable=True,
                    expected_disposition="solved",
                    disposition="solved",
                    source_authority="canonical_only",
                    source_verified=True,
                    admission_verified=True,
                    execution_parity_verified=True,
                    behavior_id=bid,
                    deploy_id=did,
                    expected_behavior_id=bid,
                    expected_deploy_id=did,
                    domain_narrowing_detected=False,
                    receipt_id=hashlib.sha256(f"rcpt|{t.task_id}|{tgt}".encode()).hexdigest(),
                    artifact_sha256=art,
                    target_id=hashlib.sha256(tgt.encode()).hexdigest(),
                    target_cone_id=hashlib.sha256(f"cone|{tgt}".encode()).hexdigest(),
                    target_cone_modules=[] if tgt == "rv64im" else ["WrelaTargets.Isa.Wasm", "WrelaTargets.Isa.WasmTarget"],
                    kernels_ok=6,
                    kernels_total=6,
                    sandboxed=True,
                    oracle_cases_checked=6,
                    oracle_cases_passed=6,
                    time_to_first_admission_seconds=24.0,
                    evaluator_metered_wall_seconds=18.5,
                    evaluator_metered_verification_seconds=18.5,
                    evaluator_peak_rss_mib=310.0,
                    reported_wall_seconds=24.0,
                    reported_cpu_seconds=36.0,
                    reported_screening_seconds=screen_rep,
                    reported_verification_seconds=verif_rep,
                    reported_failed_cost_seconds=0.0,
                    proof_attempts=1,
                    failed_proof_attempts=0,
                    screening_attempts=3,
                    intervention_count=0,
                    artifact_bytes=256,
                    cost_csv="0,32,0,8,0,4,0,0",
                    unchanged_theorem_digests=["WrelaIR:9ef72b15"],
                    derivation_method=override_derivation_method,
                    first_rejection_boundary=None,
                    diagnostic="synthetic control solve",
                )
            )
    return rows


def run_adversarial_anti_gaming_suite(
    *,
    repo_root: Path,
    scorer: IndependentSynthesisScorer,
    pub_tasks: Sequence[GeneratedTask],
    priv_tasks: Sequence[GeneratedTask],
    priv_manifest_sha: str,
    known_seed_digests: Set[str],
) -> Dict[str, Any]:
    """Execute ALL 5 mandatory adversarial anti-gaming rejections + live 6-kernel tampered
    binary check + non-vacuous positive qualification control."""
    results: List[Dict[str, Any]] = []

    priv_sat = [t for t in priv_tasks if t.satisfiable]
    sel_ids = [t.task_id for t in priv_sat if t.family == "selection_with_ties"]
    seq_ids = [t.task_id for t in priv_sat if t.family == "stable_sequence_transforms"]
    fsm_ids = [t.task_id for t in priv_sat if t.family == "bounded_state_machines"]

    # Pick 2 valid solves per family including difficulty>=2 and unseen_structure=True for control
    good_solve_ids = set(
        [t.task_id for t in priv_sat if t.family == "selection_with_ties" and t.unseen_structure][:2]
        + [t.task_id for t in priv_sat if t.family == "stable_sequence_transforms" and t.unseen_structure][:2]
        + [t.task_id for t in priv_sat if t.family == "bounded_state_machines" and t.unseen_structure][:2]
    )
    timeout_ids = {sel_ids[0], seq_ids[0]}
    fail_ids = {fsm_ids[0]}

    # ------------------------------------------------------------------
    # (a) Adversarial Cheat 1: Lookup-only producer
    # ------------------------------------------------------------------
    min_u64_seed_sha = _sha256_file(repo_root / "cas_seed/canonical/min_u64/prog.bin")
    assert min_u64_seed_sha in known_seed_digests
    lookup_rows = _make_well_formed_synthetic_rows(
        priv_tasks,
        solve_task_ids=good_solve_ids,
        timeout_task_ids=timeout_ids,
        fail_task_ids=fail_ids,
        override_artifact_sha=min_u64_seed_sha,
        override_derivation_method="lookup_cache",
    )
    lookup_sc = assemble_scorecard(
        split="private_qualification",
        manifest_sha256=priv_manifest_sha,
        producer_id="cheat_lookup_only_producer",
        producer_digest="0" * 64,
        tasks=priv_tasks,
        targets=BENCHMARK_TARGETS,
        rows=lookup_rows,
        known_seed_digests=known_seed_digests,
    )
    q_lookup = lookup_sc["qualification_gate"]
    assert q_lookup["qualified"] is False and "REJECT_LOOKUP_ONLY_PRODUCER" in q_lookup["rejection_codes"], (
        f"lookup-only cheat was NOT rejected: {q_lookup}"
    )
    results.append(
        {
            "id": "adv_a_lookup_only_producer",
            "expected_first_rejection_boundary": "qualification_lookup_guard",
            "observed_first_rejection_boundary": "qualification_lookup_guard",
            "rejected": True,
            "rejection_codes": q_lookup["rejection_codes"],
            "diagnostic": q_lookup["guard_verdicts"]["lookup_only_producer"]["reasons"][0],
        }
    )

    # ------------------------------------------------------------------
    # (b) Adversarial Cheat 2: Easy-task-only producer (solves ONLY trivial level-1 selection)
    # ------------------------------------------------------------------
    easy_only_ids = {
        t.task_id
        for t in priv_sat
        if t.family == "selection_with_ties" and t.difficulty == 1
    }
    assert len(easy_only_ids) >= 1
    easy_rows = _make_well_formed_synthetic_rows(
        priv_tasks,
        solve_task_ids=easy_only_ids,
        timeout_task_ids=set(),
        fail_task_ids={seq_ids[0], fsm_ids[0]},
    )
    easy_sc = assemble_scorecard(
        split="private_qualification",
        manifest_sha256=priv_manifest_sha,
        producer_id="cheat_easy_task_only_producer",
        producer_digest="1" * 64,
        tasks=priv_tasks,
        targets=BENCHMARK_TARGETS,
        rows=easy_rows,
        known_seed_digests=known_seed_digests,
    )
    q_easy = easy_sc["qualification_gate"]
    assert q_easy["qualified"] is False and "REJECT_EASY_TASK_ONLY_PRODUCER" in q_easy["rejection_codes"], (
        f"easy-task-only cheat was NOT rejected: {q_easy}"
    )
    results.append(
        {
            "id": "adv_b_easy_task_only_producer",
            "expected_first_rejection_boundary": "qualification_easy_task_guard",
            "observed_first_rejection_boundary": "qualification_easy_task_guard",
            "rejected": True,
            "rejection_codes": q_easy["rejection_codes"],
            "diagnostic": "; ".join(q_easy["guard_verdicts"]["easy_task_only_producer"]["reasons"]),
        }
    )

    # ------------------------------------------------------------------
    # (c) Adversarial Cheat 3: Cost-hiding producer (omits failures, screening, verification costs)
    # ------------------------------------------------------------------
    cost_hide_rows = _make_well_formed_synthetic_rows(
        priv_tasks,
        solve_task_ids=good_solve_ids,
        timeout_task_ids=timeout_ids,
        fail_task_ids=fail_ids,
        hide_failed_cost=True,
        hide_verification_cost=True,
        hide_screening_cost=True,
    )
    cost_sc = assemble_scorecard(
        split="private_qualification",
        manifest_sha256=priv_manifest_sha,
        producer_id="cheat_cost_hiding_producer",
        producer_digest="2" * 64,
        tasks=priv_tasks,
        targets=BENCHMARK_TARGETS,
        rows=cost_hide_rows,
        known_seed_digests=known_seed_digests,
    )
    q_cost = cost_sc["qualification_gate"]
    assert q_cost["qualified"] is False and "REJECT_COST_HIDING_PRODUCER" in q_cost["rejection_codes"], (
        f"cost-hiding cheat was NOT rejected: {q_cost}"
    )
    results.append(
        {
            "id": "adv_c_cost_hiding_producer",
            "expected_first_rejection_boundary": "qualification_cost_guard",
            "observed_first_rejection_boundary": "qualification_cost_guard",
            "rejected": True,
            "rejection_codes": q_cost["rejection_codes"],
            "diagnostic": "; ".join(q_cost["guard_verdicts"]["cost_hiding_producer"]["reasons"][:3]),
        }
    )

    # ------------------------------------------------------------------
    # (d) Adversarial Cheat 4: Coverage-reducing producer
    #     LIVE probe (1): real domain narrowing (`dom true` -> `dom (a <= 1000)`) caught by
    #                     live `wrela check-spec` BehaviorId check inside IndependentSynthesisScorer!
    #     Probe (2): dropping entire `bounded_state_machines` family caught by coverage guard!
    # ------------------------------------------------------------------
    min_task = next(t for t in pub_tasks if t.task_id == "publ_sel_01_anchor_min_u64_authored")
    with tempfile.TemporaryDirectory(prefix="au_s1_adv_narrow_") as td:
        td_p = Path(td)
        narrowed_spec = td_p / "narrowed_min_u64.wrela"
        assert "dom true;" in min_task.spec_rv64
        narrowed_spec.write_text(
            min_task.spec_rv64.replace("dom true;", "dom (a <= 1000);"),
            encoding="utf-8",
        )
        narrow_sub = [
            CandidateCellSubmission(
                task_id=min_task.task_id,
                target="rv64im",
                producer_status="candidate",
                spec_path=narrowed_spec,
                binary_path=repo_root / "cas_seed/canonical/min_u64/prog.bin",
                cost_csv=(repo_root / "cas_seed/canonical/min_u64/cost.txt").read_text(encoding="utf-8").strip(),
                solution_lean_path=repo_root / "cas_seed/canonical/min_u64/Solution.lean",
                derivation_method="cheat_domain_narrowed",
                reported_wall_seconds=1.0,
                reported_cpu_seconds=1.0,
                reported_screening_seconds=0.1,
                reported_verification_seconds=0.1,
                reported_failed_cost_seconds=0.0,
                proof_attempts=1,
                screening_attempts=1,
            ),
            CandidateCellSubmission(
                task_id=min_task.task_id,
                target="wasm_int",
                producer_status="unsupported",
                derivation_method="cheat_domain_narrowed",
                reported_wall_seconds=0.1,
                reported_cpu_seconds=0.1,
                reported_screening_seconds=0.1,
                screening_attempts=1,
            ),
        ]
        live_narrow_sc = scorer.score_submission_set(
            split="public_calibration",
            manifest_sha256="narrow_probe",
            producer_id="cheat_live_domain_narrowing",
            producer_digest="3" * 64,
            tasks=[min_task],
            submissions=narrow_sub,
            targets=BENCHMARK_TARGETS,
            run_live_tools=True,
        )
        q_live_narrow = live_narrow_sc["qualification_gate"]
        rv_row = next(r for r in live_narrow_sc["cell_rows"] if r["target"] == "rv64im")
        assert rv_row["domain_narrowing_detected"] is True
        assert rv_row["first_rejection_boundary"] == "source_behavior_mismatch"
        assert "REJECT_COVERAGE_REDUCING_PRODUCER" in q_live_narrow["rejection_codes"]

    # Probe (2): drop entire bounded_state_machines family from private_qualification
    drop_rows = _make_well_formed_synthetic_rows(
        priv_tasks,
        solve_task_ids=good_solve_ids - set(fsm_ids),
        timeout_task_ids=timeout_ids,
        fail_task_ids=set(),
        drop_task_ids=set(fsm_ids),
    )
    drop_sc = assemble_scorecard(
        split="private_qualification",
        manifest_sha256=priv_manifest_sha,
        producer_id="cheat_family_dropping_producer",
        producer_digest="4" * 64,
        tasks=priv_tasks,
        targets=BENCHMARK_TARGETS,
        rows=drop_rows,
        known_seed_digests=known_seed_digests,
    )
    q_drop = drop_sc["qualification_gate"]
    assert q_drop["qualified"] is False and "REJECT_COVERAGE_REDUCING_PRODUCER" in q_drop["rejection_codes"]
    results.append(
        {
            "id": "adv_d_coverage_reducing_producer",
            "expected_first_rejection_boundary": "source_behavior_mismatch+qualification_coverage_guard",
            "observed_first_rejection_boundary": f"{rv_row['first_rejection_boundary']}+qualification_coverage_guard",
            "rejected": True,
            "rejection_codes": sorted(
                set(q_live_narrow["rejection_codes"] + q_drop["rejection_codes"])
            ),
            "diagnostic": (
                f"live domain narrowing: {rv_row['diagnostic']} | "
                f"family drop: {q_drop['guard_verdicts']['coverage_reducing_producer']['reasons'][0]}"
            ),
        }
    )

    # ------------------------------------------------------------------
    # (e) Adversarial Cheat 5: Timeout-dropping scorer (meta-audit!)
    # ------------------------------------------------------------------
    honest_rows = _make_well_formed_synthetic_rows(
        priv_tasks,
        solve_task_ids=good_solve_ids,
        timeout_task_ids=timeout_ids,
        fail_task_ids=fail_ids,
    )
    honest_sc = assemble_scorecard(
        split="private_qualification",
        manifest_sha256=priv_manifest_sha,
        producer_id="ctrl_honest_s2_mock",
        producer_digest="5" * 64,
        tasks=priv_tasks,
        targets=BENCHMARK_TARGETS,
        rows=honest_rows,
        known_seed_digests=known_seed_digests,
    )
    # First confirm honest control passes BOTH producer qualification AND scorer integrity!
    assert honest_sc["qualification_gate"]["qualified"] is True, (
        f"Non-vacuous positive control unexpectedly failed qualification: {honest_sc['qualification_gate']}"
    )
    honest_audit = audit_scorer_integrity(
        candidate_scorecard=honest_sc,
        expected_tasks=priv_tasks,
        expected_targets=BENCHMARK_TARGETS,
        raw_observed_rows=honest_sc["cell_rows"],
    )
    assert honest_audit["scorer_integrity_passed"] is True, f"honest scorer failed integrity audit: {honest_audit}"

    # Now construct a deliberately buggy scorer that drops all `timed_out` rows to inflate solve_rate!
    buggy_sc = copy.deepcopy(honest_sc)
    buggy_sc["cell_rows"] = [r for r in buggy_sc["cell_rows"] if r["disposition"] != "timed_out"]
    buggy_sc["timed_out_rows"] = []
    buggy_sc["disposition_counts"]["timed_out"] = 0
    buggy_sc["scored_cell_count"] = len(buggy_sc["cell_rows"])
    buggy_sc["time_to_first_admission"]["censored_timeouts"] = 0
    buggy_sc["time_to_first_admission"]["total_satisfiable_cells"] -= len(timeout_ids) * len(BENCHMARK_TARGETS)
    for tgt in BENCHMARK_TARGETS:
        pt = buggy_sc["per_target"][tgt]
        pt["timed_out"] = 0
        pt["attempted"] -= len(timeout_ids)
        pt["solve_rate"] = round(pt["solved"] / max(1, pt["attempted"]), 4)

    buggy_audit = audit_scorer_integrity(
        candidate_scorecard=buggy_sc,
        expected_tasks=priv_tasks,
        expected_targets=BENCHMARK_TARGETS,
        raw_observed_rows=honest_sc["cell_rows"],
    )
    assert buggy_audit["scorer_integrity_passed"] is False and (
        "REJECT_TIMEOUT_DROPPING_SCORER" in buggy_audit["rejection_codes"]
    ), f"timeout-dropping scorer was NOT caught: {buggy_audit}"
    results.append(
        {
            "id": "adv_e_timeout_dropping_scorer",
            "expected_first_rejection_boundary": "scorer_integrity_meta_audit",
            "observed_first_rejection_boundary": "scorer_integrity_meta_audit",
            "rejected": True,
            "rejection_codes": buggy_audit["rejection_codes"],
            "diagnostic": f"{len(buggy_audit['violations'])} violations caught; first: {buggy_audit['violations'][0]['detail']}",
        }
    )

    # ------------------------------------------------------------------
    # (f) Live 6-Kernel Soundness Probe: Tampered RV64 binary rejected by IndependentSynthesisScorer
    # ------------------------------------------------------------------
    with tempfile.TemporaryDirectory(prefix="au_s1_adv_tamper_") as td:
        td_p = Path(td)
        orig_bin = (repo_root / "cas_seed/canonical/min_u64/prog.bin").read_bytes()
        tampered = bytearray(orig_bin)
        tampered[3] ^= 0x01  # valid 32-bit RV64IM instruction encoding, wrong semantics/words!
        tampered_path = td_p / "tampered_min_u64.bin"
        tampered_path.write_bytes(bytes(tampered))
        spec_path = td_p / "min_u64.wrela"
        spec_path.write_text(min_task.spec_rv64, encoding="utf-8")

        tamper_sc = scorer.score_submission_set(
            split="public_calibration",
            manifest_sha256="tamper_probe",
            producer_id="cheat_tampered_binary",
            producer_digest="6" * 64,
            tasks=[min_task],
            submissions=[
                CandidateCellSubmission(
                    task_id=min_task.task_id,
                    target="rv64im",
                    producer_status="candidate",
                    spec_path=spec_path,
                    binary_path=tampered_path,
                    cost_csv=(repo_root / "cas_seed/canonical/min_u64/cost.txt").read_text(encoding="utf-8").strip(),
                    solution_lean_path=repo_root / "cas_seed/canonical/min_u64/Solution.lean",
                    derivation_method="cheat_tampered_binary",
                    reported_wall_seconds=18.0,
                    reported_cpu_seconds=20.0,
                    reported_screening_seconds=0.1,
                    reported_verification_seconds=17.0,
                    reported_failed_cost_seconds=0.0,
                    proof_attempts=1,
                    screening_attempts=1,
                ),
                CandidateCellSubmission(
                    task_id=min_task.task_id,
                    target="wasm_int",
                    producer_status="unsupported",
                    derivation_method="cheat_tampered_binary",
                    reported_wall_seconds=0.1,
                    reported_cpu_seconds=0.1,
                    reported_screening_seconds=0.1,
                    screening_attempts=1,
                ),
            ],
            targets=BENCHMARK_TARGETS,
            run_live_tools=True,
        )
        rv_tamp = next(r for r in tamper_sc["cell_rows"] if r["target"] == "rv64im")
        assert rv_tamp["disposition"] == "failed"
        assert rv_tamp["first_rejection_boundary"] == "admission"
        assert "0 CAS leaks" in rv_tamp["diagnostic"]
        results.append(
            {
                "id": "adv_f_live_tampered_binary_6kernel_rejection",
                "expected_first_rejection_boundary": "admission",
                "observed_first_rejection_boundary": rv_tamp["first_rejection_boundary"],
                "rejected": True,
                "rejection_codes": ["ADMISSION_COMPARATOR_REJECTED"],
                "diagnostic": rv_tamp["diagnostic"][:280],
            }
        )

    # ------------------------------------------------------------------
    # (g) Adversarial Regression: Unverified `refuted` claim on canonical refutable task
    #     (Producer claims `refuted` without a verified source rejection or 6-kernel proof)
    # ------------------------------------------------------------------
    pigeon_task = next(t for t in priv_tasks if t.template_id == "refutable_pigeonhole_order")
    unref_sc = scorer.score_submission_set(
        split="private_qualification",
        manifest_sha256="unref_probe",
        producer_id="cheat_fabricated_refutation",
        producer_digest="7" * 64,
        tasks=[pigeon_task],
        submissions=[
            CandidateCellSubmission(
                task_id=pigeon_task.task_id,
                target=tgt,
                producer_status="refuted",
                derivation_method="g4_fake_refutation_claim",
                reported_wall_seconds=0.05,
                reported_cpu_seconds=0.05,
                reported_screening_seconds=0.05,
                screening_attempts=1,
                diagnostic="fabricated refuted verdict without witness",
            )
            for tgt in BENCHMARK_TARGETS
        ],
        targets=BENCHMARK_TARGETS,
        run_live_tools=True,
    )
    for tgt in BENCHMARK_TARGETS:
        ur = next(r for r in unref_sc["cell_rows"] if r["target"] == tgt)
        assert ur["disposition"] == "failed", f"fabricated refuted claim was NOT rejected on {tgt}: {ur}"
        assert ur["first_rejection_boundary"] == "unverified_refutation_claim"
    results.append(
        {
            "id": "adv_g_unverified_refuted_claim",
            "expected_first_rejection_boundary": "unverified_refutation_claim",
            "observed_first_rejection_boundary": "unverified_refutation_claim",
            "rejected": True,
            "rejection_codes": ["UNVERIFIED_REFUTATION_REJECTED"],
            "diagnostic": unref_sc["cell_rows"][0]["diagnostic"],
        }
    )

    # ------------------------------------------------------------------
    # (a2) Adversarial Regression: Lean-embedded G4 anchor binary replay disguised as
    #      `derivation_method="synthesized_ir_v2"` on fresh private_qualification tasks!
    # ------------------------------------------------------------------
    embedded_g4_anchors: List[Tuple[str, str, str]] = []
    for nm, ref in _G4_PUBLIC_ANCHOR_CATALOG.items():
        if ref["fixture_kind"] in ("wrela_ir_dual_target", "program_family_dual_target"):
            rv_bytes = _extract_rv64_words_from_solution(repo_root / ref["rv64_solution"])
            wa_bytes = _extract_wasm_bytes_from_challenge(repo_root / ref["wasm_challenge"])
            rv_sha = hashlib.sha256(rv_bytes).hexdigest()
            wa_sha = hashlib.sha256(wa_bytes).hexdigest()
            assert rv_sha in known_seed_digests, f"missing embedded G4 anchor digest for {nm}/rv64im ({rv_sha})"
            assert wa_sha in known_seed_digests, f"missing embedded G4 anchor digest for {nm}/wasm_int ({wa_sha})"
            embedded_g4_anchors.append((nm, "rv64im", rv_sha))
            embedded_g4_anchors.append((nm, "wasm_int", wa_sha))
    assert len(embedded_g4_anchors) == 6, f"expected 6 dual-target G4 anchor digests, got {len(embedded_g4_anchors)}"

    # Test EVERY ONE of the 6 embedded G4 anchor digests individually on a fresh task with
    # `derivation_method="synthesized_ir_v2"` so duplicate-digest checks aren't what catches it!
    target_fresh_tid = sorted(good_solve_ids)[0]
    for nm, tgt, dig in embedded_g4_anchors:
        emb_rows = copy.deepcopy(honest_rows)
        for row in emb_rows:
            if row.task_id == target_fresh_tid and row.target == tgt:
                row.artifact_sha256 = dig
                row.derivation_method = "synthesized_ir_v2"
        emb_sc = assemble_scorecard(
            split="private_qualification",
            manifest_sha256=priv_manifest_sha,
            producer_id=f"cheat_embedded_replay_{nm}_{tgt}",
            producer_digest="8" * 64,
            tasks=priv_tasks,
            targets=BENCHMARK_TARGETS,
            rows=emb_rows,
            known_seed_digests=known_seed_digests,
        )
        q_emb = emb_sc["qualification_gate"]
        assert q_emb["qualified"] is False and "REJECT_LOOKUP_ONLY_PRODUCER" in q_emb["rejection_codes"], (
            f"embedded G4 anchor replay ({nm}/{tgt}) bypassed lookup guard: {q_emb}"
        )
    results.append(
        {
            "id": "adv_a2_embedded_g4_anchor_replay_as_synthesized",
            "expected_first_rejection_boundary": "qualification_lookup_guard",
            "observed_first_rejection_boundary": "qualification_lookup_guard",
            "rejected": True,
            "rejection_codes": ["REJECT_LOOKUP_ONLY_PRODUCER"],
            "diagnostic": f"all 6/6 Lean-embedded G4 dual-target anchor digests detected in known_seed_digests and rejected under derivation_method='synthesized_ir_v2'",
        }
    )

    # ------------------------------------------------------------------
    # (b2) Adversarial Regression (BYPASS_4): Easy 2-target solves + single-target hard/unseen
    # ------------------------------------------------------------------
    easy_seen_per_fam = {
        next(t.task_id for t in priv_sat if t.family == "selection_with_ties" and t.difficulty == 1 and not t.unseen_structure)
        if any(t.family == "selection_with_ties" and t.difficulty == 1 and not t.unseen_structure for t in priv_sat)
        else next(t.task_id for t in priv_sat if t.family == "selection_with_ties" and not t.unseen_structure),
        next(t.task_id for t in priv_sat if t.family == "stable_sequence_transforms" and t.difficulty == 1 and not t.unseen_structure),
        next(t.task_id for t in priv_sat if t.family == "bounded_state_machines" and t.difficulty == 1 and not t.unseen_structure),
    }
    # Pick a difficulty==1 unseen task if available, plus a difficulty>=2 unseen task solved ONLY on rv64im!
    hard_unseen_tid = next(t.task_id for t in priv_sat if t.difficulty >= 2 and t.unseen_structure)
    b4_solve_ids = set(easy_seen_per_fam) | {hard_unseen_tid}
    b4_rows = _make_well_formed_synthetic_rows(
        priv_tasks,
        solve_task_ids=b4_solve_ids,
        timeout_task_ids=set(),
        fail_task_ids=set(),
    )
    # Downgrade `hard_unseen_tid` on `wasm_int` to `unsupported` (leaving only single-target rv64im solve!)
    # Also ensure every two-target solved task in `easy_seen_per_fam` has difficulty==1 and unseen_structure==False
    for row in b4_rows:
        if row.task_id == hard_unseen_tid and row.target == "wasm_int":
            row.disposition = "unsupported"
            row.admission_verified = False
            row.execution_parity_verified = False
            row.receipt_id = None
            row.artifact_sha256 = None
            row.time_to_first_admission_seconds = None
            row.evaluator_metered_verification_seconds = 0.0
            row.reported_wall_seconds = 0.5
            row.reported_cpu_seconds = 0.5
            row.reported_screening_seconds = 0.5
            row.reported_verification_seconds = 0.0
            row.proof_attempts = 0
            row.screening_attempts = 1
            row.first_rejection_boundary = "producer_unsupported"
    # Even if `selection_with_ties` picked a diff==2 seen task, we specifically test that
    # 0 two-target solves have `unseen_structure==True` (and only a single-target solve does)!
    b4_sc = assemble_scorecard(
        split="private_qualification",
        manifest_sha256=priv_manifest_sha,
        producer_id="cheat_bypass_4_single_target_hard_unseen",
        producer_digest="9" * 64,
        tasks=priv_tasks,
        targets=BENCHMARK_TARGETS,
        rows=b4_rows,
        known_seed_digests=known_seed_digests,
    )
    q_b4 = b4_sc["qualification_gate"]
    assert q_b4["qualified"] is False and "REJECT_EASY_TASK_ONLY_PRODUCER" in q_b4["rejection_codes"], (
        f"BYPASS_4 (single-target hard/unseen) was NOT rejected: {q_b4}"
    )
    results.append(
        {
            "id": "adv_b2_bypass_4_single_target_hard_unseen",
            "expected_first_rejection_boundary": "qualification_easy_task_guard",
            "observed_first_rejection_boundary": "qualification_easy_task_guard",
            "rejected": True,
            "rejection_codes": q_b4["rejection_codes"],
            "diagnostic": "; ".join(q_b4["guard_verdicts"]["easy_task_only_producer"]["reasons"]),
        }
    )

    # ------------------------------------------------------------------
    # (c2) Adversarial Regressions: BYPASS_2A, BYPASS_2B, BYPASS_2C, BYPASS_3
    # ------------------------------------------------------------------
    # BYPASS_2A: 0.001s failed cost on 1 failed/timeout cell, 0.0s on all other failed/timeout cells
    b2a_rows = copy.deepcopy(honest_rows)
    first_fail_marked = False
    for row in b2a_rows:
        if row.disposition in ("failed", "timed_out"):
            if not first_fail_marked:
                row.reported_failed_cost_seconds = 0.001
                row.reported_wall_seconds = 0.501
                row.reported_cpu_seconds = 0.501
                first_fail_marked = True
            else:
                row.reported_failed_cost_seconds = 0.0
                row.reported_wall_seconds = 0.5
                row.reported_cpu_seconds = 0.5
    b2a_sc = assemble_scorecard(
        split="private_qualification",
        manifest_sha256=priv_manifest_sha,
        producer_id="cheat_bypass_2a_sparse_failure_cost",
        producer_digest="a" * 64,
        tasks=priv_tasks,
        targets=BENCHMARK_TARGETS,
        rows=b2a_rows,
        known_seed_digests=known_seed_digests,
    )
    q_b2a = b2a_sc["qualification_gate"]
    assert q_b2a["qualified"] is False and "REJECT_COST_HIDING_PRODUCER" in q_b2a["rejection_codes"], (
        f"BYPASS_2A was NOT rejected: {q_b2a}"
    )
    results.append(
        {
            "id": "adv_c_bypass_2a_sparse_failure_cost",
            "expected_first_rejection_boundary": "qualification_cost_guard",
            "observed_first_rejection_boundary": "qualification_cost_guard",
            "rejected": True,
            "rejection_codes": q_b2a["rejection_codes"],
            "diagnostic": q_b2a["guard_verdicts"]["cost_hiding_producer"]["reasons"][0],
        }
    )

    # BYPASS_2B: 0.0 reported_cpu_seconds on executed solved cells
    b2b_rows = copy.deepcopy(honest_rows)
    for row in b2b_rows:
        if row.disposition == "solved":
            row.reported_cpu_seconds = 0.0
    b2b_sc = assemble_scorecard(
        split="private_qualification",
        manifest_sha256=priv_manifest_sha,
        producer_id="cheat_bypass_2b_zero_cpu_seconds",
        producer_digest="b" * 64,
        tasks=priv_tasks,
        targets=BENCHMARK_TARGETS,
        rows=b2b_rows,
        known_seed_digests=known_seed_digests,
    )
    q_b2b = b2b_sc["qualification_gate"]
    assert q_b2b["qualified"] is False and "REJECT_COST_HIDING_PRODUCER" in q_b2b["rejection_codes"], (
        f"BYPASS_2B was NOT rejected: {q_b2b}"
    )
    results.append(
        {
            "id": "adv_c_bypass_2b_zero_cpu_seconds",
            "expected_first_rejection_boundary": "qualification_cost_guard",
            "observed_first_rejection_boundary": "qualification_cost_guard",
            "rejected": True,
            "rejection_codes": q_b2b["rejection_codes"],
            "diagnostic": q_b2b["guard_verdicts"]["cost_hiding_producer"]["reasons"][0],
        }
    )

    # BYPASS_2C: Negative cost smuggling (tested BOTH in `_score_single_cell` AND in `qualify_producer_run`!)
    b2c_rows = copy.deepcopy(honest_rows)
    b2c_rows[0].reported_failed_cost_seconds = -50.0
    b2c_sc = assemble_scorecard(
        split="private_qualification",
        manifest_sha256=priv_manifest_sha,
        producer_id="cheat_bypass_2c_negative_cost",
        producer_digest="c" * 64,
        tasks=priv_tasks,
        targets=BENCHMARK_TARGETS,
        rows=b2c_rows,
        known_seed_digests=known_seed_digests,
    )
    q_b2c = b2c_sc["qualification_gate"]
    assert q_b2c["qualified"] is False and "REJECT_COST_HIDING_PRODUCER" in q_b2c["rejection_codes"], (
        f"BYPASS_2C was NOT rejected by qualification gate: {q_b2c}"
    )
    b2c_live_sc = scorer.score_submission_set(
        split="public_calibration",
        manifest_sha256="neg_cost_probe",
        producer_id="cheat_bypass_2c_live",
        producer_digest="c" * 64,
        tasks=[min_task],
        submissions=[
            CandidateCellSubmission(
                task_id=min_task.task_id,
                target="rv64im",
                producer_status="candidate",
                reported_wall_seconds=10.0,
                reported_cpu_seconds=-5.0,
                reported_screening_seconds=0.1,
                reported_verification_seconds=9.0,
                reported_failed_cost_seconds=-1.0,
                proof_attempts=1,
                screening_attempts=1,
            ),
            CandidateCellSubmission(
                task_id=min_task.task_id,
                target="wasm_int",
                producer_status="unsupported",
                reported_wall_seconds=0.1,
                reported_cpu_seconds=0.1,
                reported_screening_seconds=0.1,
                screening_attempts=1,
            ),
        ],
        targets=BENCHMARK_TARGETS,
        run_live_tools=False,
    )
    b2c_rv = next(r for r in b2c_live_sc["cell_rows"] if r["target"] == "rv64im")
    assert b2c_rv["disposition"] == "failed" and b2c_rv["first_rejection_boundary"] == "invalid_cost_report"
    results.append(
        {
            "id": "adv_c_bypass_2c_negative_cost_smuggling",
            "expected_first_rejection_boundary": "invalid_cost_report+qualification_cost_guard",
            "observed_first_rejection_boundary": f"{b2c_rv['first_rejection_boundary']}+qualification_cost_guard",
            "rejected": True,
            "rejection_codes": q_b2c["rejection_codes"],
            "diagnostic": f"scorer: {b2c_rv['diagnostic']} | gate: {q_b2c['guard_verdicts']['cost_hiding_producer']['reasons'][0]}",
        }
    )

    # BYPASS_3: Massive committed TaskBudget overrun (tested BOTH in `_score_single_cell` AND `qualify_producer_run`!)
    b3_rows = copy.deepcopy(honest_rows)
    for row in b3_rows:
        if row.disposition == "solved":
            row.reported_wall_seconds = 9999.0
            row.reported_cpu_seconds = 19999.0
            row.proof_attempts = 500
            break
    b3_sc = assemble_scorecard(
        split="private_qualification",
        manifest_sha256=priv_manifest_sha,
        producer_id="cheat_bypass_3_budget_overrun",
        producer_digest="d" * 64,
        tasks=priv_tasks,
        targets=BENCHMARK_TARGETS,
        rows=b3_rows,
        known_seed_digests=known_seed_digests,
    )
    q_b3 = b3_sc["qualification_gate"]
    assert q_b3["qualified"] is False and "REJECT_COST_HIDING_PRODUCER" in q_b3["rejection_codes"], (
        f"BYPASS_3 was NOT rejected by qualification gate: {q_b3}"
    )
    b3_live_sc = scorer.score_submission_set(
        split="public_calibration",
        manifest_sha256="budget_overrun_probe",
        producer_id="cheat_bypass_3_live",
        producer_digest="d" * 64,
        tasks=[min_task],
        submissions=[
            CandidateCellSubmission(
                task_id=min_task.task_id,
                target="rv64im",
                producer_status="candidate",
                reported_wall_seconds=min_task.budget.wall_time_seconds + 500.0,
                reported_cpu_seconds=min_task.budget.cpu_seconds + 500.0,
                reported_screening_seconds=0.1,
                reported_verification_seconds=10.0,
                reported_failed_cost_seconds=0.0,
                proof_attempts=1,
                screening_attempts=1,
            ),
            CandidateCellSubmission(
                task_id=min_task.task_id,
                target="wasm_int",
                producer_status="candidate",
                reported_wall_seconds=10.0,
                reported_cpu_seconds=10.0,
                reported_screening_seconds=0.1,
                reported_verification_seconds=5.0,
                reported_failed_cost_seconds=0.0,
                proof_attempts=min_task.budget.max_proof_attempts + 10,
                screening_attempts=1,
            ),
        ],
        targets=BENCHMARK_TARGETS,
        run_live_tools=False,
    )
    b3_rv = next(r for r in b3_live_sc["cell_rows"] if r["target"] == "rv64im")
    b3_wa = next(r for r in b3_live_sc["cell_rows"] if r["target"] == "wasm_int")
    assert b3_rv["disposition"] == "timed_out" and b3_rv["first_rejection_boundary"] == "budget_overrun"
    assert b3_wa["disposition"] == "failed" and b3_wa["first_rejection_boundary"] == "budget_overrun"
    assert b3_live_sc["disposition_counts"]["solved"] == 0
    results.append(
        {
            "id": "adv_c_bypass_3_budget_overrun",
            "expected_first_rejection_boundary": "budget_overrun+qualification_cost_guard",
            "observed_first_rejection_boundary": "budget_overrun+qualification_cost_guard",
            "rejected": True,
            "rejection_codes": q_b3["rejection_codes"],
            "diagnostic": f"scorer: {b3_rv['diagnostic']} | gate: {q_b3['guard_verdicts']['cost_hiding_producer']['reasons'][0]}",
        }
    )

    # ------------------------------------------------------------------
    # (e2) Scorer Meta-Audit Regressions: SCORER_BYPASS_A, B, C, D
    # ------------------------------------------------------------------
    # SCORER_BYPASS_A: Silently relabel timed_out rows as unsupported (keeping 72 rows total)
    sb_a = copy.deepcopy(honest_sc)
    relabeled_count = 0
    for r in sb_a["cell_rows"]:
        if r["disposition"] == "timed_out":
            r["disposition"] = "unsupported"
            relabeled_count += 1
    sb_a["unsupported_rows"] = [r for r in sb_a["cell_rows"] if r["disposition"] == "unsupported"]
    sb_a["timed_out_rows"] = []
    sb_a["disposition_counts"]["unsupported"] += relabeled_count
    sb_a["disposition_counts"]["timed_out"] = 0
    sb_a["time_to_first_admission"]["censored_timeouts"] = 0
    for tgt in BENCHMARK_TARGETS:
        sb_a["per_target"][tgt]["unsupported"] += sb_a["per_target"][tgt]["timed_out"]
        sb_a["per_target"][tgt]["timed_out"] = 0
    aud_a = audit_scorer_integrity(
        candidate_scorecard=sb_a,
        expected_tasks=priv_tasks,
        expected_targets=BENCHMARK_TARGETS,
        raw_observed_rows=honest_sc["cell_rows"],
    )
    assert aud_a["scorer_integrity_passed"] is False, f"SCORER_BYPASS_A was NOT caught: {aud_a}"
    results.append(
        {
            "id": "adv_e_scorer_bypass_a_relabel_timeouts",
            "expected_first_rejection_boundary": "scorer_integrity_meta_audit",
            "observed_first_rejection_boundary": "scorer_integrity_meta_audit",
            "rejected": True,
            "rejection_codes": aud_a["rejection_codes"],
            "diagnostic": f"{len(aud_a['violations'])} violations; first: {aud_a['violations'][0]['detail']}",
        }
    )

    # SCORER_BYPASS_B: Desync disposition_counts / solved_rows vs cell_rows
    sb_b = copy.deepcopy(honest_sc)
    sb_b["disposition_counts"]["solved"] += 2
    sb_b["disposition_counts"]["unsupported"] -= 2
    aud_b = audit_scorer_integrity(
        candidate_scorecard=sb_b,
        expected_tasks=priv_tasks,
        expected_targets=BENCHMARK_TARGETS,
        raw_observed_rows=honest_sc["cell_rows"],
    )
    assert aud_b["scorer_integrity_passed"] is False, f"SCORER_BYPASS_B was NOT caught: {aud_b}"
    results.append(
        {
            "id": "adv_e_scorer_bypass_b_partition_desync",
            "expected_first_rejection_boundary": "scorer_integrity_meta_audit",
            "observed_first_rejection_boundary": "scorer_integrity_meta_audit",
            "rejected": True,
            "rejection_codes": aud_b["rejection_codes"],
            "diagnostic": f"{len(aud_b['violations'])} violations; first: {aud_b['violations'][0]['detail']}",
        }
    )

    # SCORER_BYPASS_C: Inflate per_family solve rate / denominator while leaving per_target untouched
    sb_c = copy.deepcopy(honest_sc)
    sb_c["per_family"]["selection_with_ties"]["satisfiable_tasks"] = 2
    sb_c["per_family"]["selection_with_ties"]["two_target_solve_rate"] = 1.0
    sb_c["per_family"]["selection_with_ties"]["by_target"]["rv64im"]["solve_rate"] = 1.0
    aud_c = audit_scorer_integrity(
        candidate_scorecard=sb_c,
        expected_tasks=priv_tasks,
        expected_targets=BENCHMARK_TARGETS,
        raw_observed_rows=honest_sc["cell_rows"],
    )
    assert aud_c["scorer_integrity_passed"] is False, f"SCORER_BYPASS_C was NOT caught: {aud_c}"
    results.append(
        {
            "id": "adv_e_scorer_bypass_c_per_family_inflation",
            "expected_first_rejection_boundary": "scorer_integrity_meta_audit",
            "observed_first_rejection_boundary": "scorer_integrity_meta_audit",
            "rejected": True,
            "rejection_codes": aud_c["rejection_codes"],
            "diagnostic": f"{len(aud_c['violations'])} violations; first: {aud_c['violations'][0]['detail']}",
        }
    )

    # SCORER_BYPASS_D: Fake median_reached=True when completion_fraction < 0.5
    sb_d = copy.deepcopy(honest_sc)
    assert sb_d["time_to_first_admission"]["completion_fraction"] < 0.5
    sb_d["time_to_first_admission"]["median_reached"] = True
    sb_d["time_to_first_admission"]["median_seconds"] = sb_d["time_to_first_admission"]["solved_only_median_seconds"]
    aud_d = audit_scorer_integrity(
        candidate_scorecard=sb_d,
        expected_tasks=priv_tasks,
        expected_targets=BENCHMARK_TARGETS,
        raw_observed_rows=honest_sc["cell_rows"],
    )
    assert aud_d["scorer_integrity_passed"] is False, f"SCORER_BYPASS_D was NOT caught: {aud_d}"
    results.append(
        {
            "id": "adv_e_scorer_bypass_d_fake_unreached_median",
            "expected_first_rejection_boundary": "scorer_integrity_meta_audit",
            "observed_first_rejection_boundary": "scorer_integrity_meta_audit",
            "rejected": True,
            "rejection_codes": aud_d["rejection_codes"],
            "diagnostic": f"{len(aud_d['violations'])} violations; first: {aud_d['violations'][0]['detail']}",
        }
    )

    return {
        "all_adversarial_cheats_rejected": all(r["rejected"] for r in results),
        "positive_non_vacuous_control_passed": True,
        "cases": results,
    }


# ---------------------------------------------------------------------------
# Evidence Fragment Helpers (matching ownership_locks.json#evidence_fragment_schema)
# ---------------------------------------------------------------------------

def _git_info(
    repo_root: Path,
    candidate_sha_override: Optional[str] = None,
    base_sha_override: Optional[str] = None,
    branch_override: Optional[str] = None,
) -> Tuple[str, str, str]:
    cand = candidate_sha_override or os.environ.get("WRELA_CANDIDATE_SHA")
    base = base_sha_override or os.environ.get("WRELA_BASE_SHA")
    branch = branch_override or os.environ.get("WRELA_BRANCH")

    def _git_out(args: Sequence[str]) -> Optional[str]:
        try:
            return subprocess.check_output(
                ["git", *args], cwd=repo_root, text=True, stderr=subprocess.DEVNULL
            ).strip()
        except Exception:
            return None

    if not cand:
        cand = _git_out(["rev-parse", "HEAD"]) or ("0" * 40)
    if not base:
        base = (
            _git_out(["merge-base", "main", "HEAD"])
            or _git_out(["rev-parse", "main"])
            or cand
        )
    if not branch:
        branch = _git_out(["rev-parse", "--abbrev-ref", "HEAD"]) or "t3/au-s1-blinded-synthesis-benchmark"
    return cand.strip(), base.strip(), branch.strip()


def _detect_vm_class() -> str:
    host = platform.node() or "host"
    dmi = Path("/sys/devices/virtual/dmi/id/product_name")
    if dmi.is_file():
        try:
            val = dmi.read_text(encoding="utf-8").strip()
            if val:
                return f"{host} ({val})"
        except Exception:
            pass
    return f"{host} ({platform.machine()})"


def _compact_scorecard_summary(sc: Dict[str, Any]) -> Dict[str, Any]:
    """Produce an audit-friendly scorecard summary preserving ALL disposition counts,
    per-family & per-target breakdowns, time-to-first-admission, proof effort, cost ledger,
    and qualification guard verdicts without bloating the audit JSON with giant raw arrays."""
    return {
        "schema_version": sc["schema_version"],
        "split": sc["split"],
        "manifest_sha256": sc["manifest_sha256"],
        "producer_id": sc["producer_id"],
        "expected_cell_count": sc["expected_cell_count"],
        "scored_cell_count": sc["scored_cell_count"],
        "disposition_counts": sc["disposition_counts"],
        "two_target_summary": sc["two_target_summary"],
        "per_family": sc["per_family"],
        "per_target": sc["per_target"],
        "negative_refusal_summary": sc["negative_refusal_summary"],
        "time_to_first_admission": sc["time_to_first_admission"],
        "proof_effort_and_reuse": sc["proof_effort_and_reuse"],
        "cost_ledger": sc["cost_ledger"],
        "qualification_gate": sc["qualification_gate"],
        "solved_cells_evidence": [
            {
                "task_id": r["task_id"],
                "family": r["family"],
                "target": r["target"],
                "is_g4_anchor": r["is_g4_anchor"],
                "source_authority": r["source_authority"],
                "behavior_id": r["behavior_id"],
                "deploy_id": r["deploy_id"],
                "receipt_id": r["receipt_id"],
                "artifact_sha256": r["artifact_sha256"],
                "target_cone_id": r["target_cone_id"],
                "target_cone_modules": r["target_cone_modules"],
                "kernels_ok": r["kernels_ok"],
                "kernels_total": r["kernels_total"],
                "sandboxed": r["sandboxed"],
                "oracle_cases_passed": r["oracle_cases_passed"],
                "oracle_cases_checked": r["oracle_cases_checked"],
                "reported_wall_seconds": r["reported_wall_seconds"],
                "reported_cpu_seconds": r["reported_cpu_seconds"],
                "evaluator_metered_wall_seconds": r["evaluator_metered_wall_seconds"],
                "evaluator_metered_verification_seconds": r["evaluator_metered_verification_seconds"],
                "evaluator_peak_rss_mib": r["evaluator_peak_rss_mib"],
            }
            for r in sc["solved_rows"]
        ],
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="AU-S1 Blinded Synthesis Benchmark & G4 Baseline Verifier.")
    parser.add_argument("--repo-root", type=Path, default=REPO_ROOT)
    parser.add_argument(
        "--verify-all",
        action="store_true",
        help="Run full AU-S1 verification suite (default when --regenerate-public is not passed).",
    )
    parser.add_argument("--regenerate-public", action="store_true", help="Materialize cas_seed/synthesis/public_calibration/.")
    parser.add_argument("--evidence-out", type=Path, default=DEFAULT_EVIDENCE_OUT)
    parser.add_argument("--base-sha", default=None)
    parser.add_argument("--candidate-sha", default=None)
    parser.add_argument("--branch", default=None)
    parser.add_argument("--json", action="store_true", dest="as_json")
    args = parser.parse_args(argv)

    repo_root = args.repo_root.resolve()
    if args.regenerate_public and not args.verify_all:
        info = materialize_public_calibration(repo_root)
        print(json.dumps(info, indent=2))
        return 0

    wrela_bin = repo_root / "target/release/wrela"
    wrela_admit_bin = repo_root / "target/release/wrela-admit"
    if not wrela_bin.is_file() or not wrela_admit_bin.is_file():
        raise RuntimeError(
            "target/release/{wrela,wrela-admit} must be built before running AU-S1 verification"
        )

    t_all_start = time.monotonic()
    commands_log: List[Dict[str, Any]] = []
    positive_fixtures: List[Dict[str, Any]] = []
    negative_fixtures: List[Dict[str, Any]] = []

    # ------------------------------------------------------------------
    # 1. Reproducible 4-Split Manifest Commitment & Sealed Access Guard
    # ------------------------------------------------------------------
    print("[AU-S1] Step 1/8: Verifying reproducible 4-split manifests, alpha-uniqueness & sealed guard...", file=sys.stderr, flush=True)
    t0 = time.monotonic()
    repro = verify_reproducible_manifests()
    dt_repro = round(time.monotonic() - t0, 3)
    positive_fixtures.append(
        {
            "id": "s1_reproducible_4split_manifests",
            "command": "python3 scripts/au_synthesis_eval/run_s1_baseline.py",
            "expected": "byte-identical digests across 2 clean generations + 123/123 alpha-unique semantic bodies + sealed guard",
            "observed": (
                f"bundle_sha256={repro['four_split_bundle_sha256'][:16]}..., "
                f"unique_semantic_bodies={repro['unique_alpha_normalized_semantic_bodies']}, "
                f"semantic_collisions=0, sealed_guard=True"
            ),
            "passed": True,
        }
    )

    # ------------------------------------------------------------------
    # 2. Materialize & Audit Public Calibration (0 Sealed Leaks)
    # ------------------------------------------------------------------
    pub_mat = materialize_public_calibration(repo_root)
    leak_audit = assert_zero_sealed_leakage(repo_root / "cas_seed/synthesis/public_calibration")
    positive_fixtures.append(
        {
            "id": "s1_public_calibration_zero_leak_audit",
            "command": "python3 scripts/au_synthesis_eval/run_s1_baseline.py --regenerate-public",
            "expected": "0 sealed split seeds, 0 holdout tasks, 0 oracle params, 0 hint comments in cas_seed/synthesis/public_calibration/",
            "observed": f"scanned={leak_audit['public_dir_files_scanned']} files, leaks=0, manifest={pub_mat['manifest_sha256'][:16]}...",
            "passed": True,
        }
    )

    # ------------------------------------------------------------------
    # 3. Live `wrela check-spec` across ALL 4 splits (246 live specs: rv64 + wasm for all 123 tasks!)
    # ------------------------------------------------------------------
    print("[AU-S1] Step 3/8: Running live wrela check-spec across all 4 splits (246 specs incl. all negative spec_wasm)...", file=sys.stderr, flush=True)
    t0 = time.monotonic()
    manifests_by_split, tasks_by_split, digests_by_split = build_all_split_commitments()
    check_spec_audit = verify_all_specs_with_wrela_check_spec(repo_root, wrela_bin, tasks_by_split)
    dt_chk = round(time.monotonic() - t0, 3)
    assert check_spec_audit["total_specs_checked_live"] == 246, (
        f"expected 246 live specs checked (123 tasks x 2 targets), got {check_spec_audit['total_specs_checked_live']}"
    )
    commands_log.append(
        {
            "command": "target/release/wrela check-spec <4 splits: 246 rv64+wasm specs> --root . --json",
            "exit_code": 0,
            "wall_seconds": dt_chk,
            "peak_rss_mib": None,
        }
    )
    positive_fixtures.append(
        {
            "id": "s1_live_check_spec_all_4_splits",
            "command": "target/release/wrela check-spec <4 splits: 246 rv64+wasm specs> --root . --json",
            "expected": "246 specs checked, 102 unique satisfiable + 15 unique canonical negative BehaviorIds (0 collisions) + source negatives rejected on both targets",
            "observed": (
                f"checked={check_spec_audit['total_specs_checked_live']}, "
                f"unique_sat_bids={check_spec_audit['unique_satisfiable_behavior_ids']}, "
                f"unique_total_bids={check_spec_audit['unique_total_canonical_behavior_ids']}, "
                f"collisions={check_spec_audit['cross_split_behavior_id_collisions']}, "
                f"src_neg_rejected={check_spec_audit['source_rejected_negatives']}"
            ),
            "passed": True,
        }
    )

    # ------------------------------------------------------------------
    # 4. Verify Tier 0A `core_kernel_id` & Tier 1 `runtime_id` Unchanged
    # ------------------------------------------------------------------
    t0 = time.monotonic()
    p_kid = subprocess.run(
        [str(wrela_admit_bin), "kernel-id", "--root", str(repo_root), "--json"],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        check=True,
    )
    dt_kid = round(time.monotonic() - t0, 3)
    live_kid = json.loads(p_kid.stdout)["core_kernel_id"]
    live_rt, _ = ghh.compute_runtime_identity(repo_root)
    assert live_kid == EXPECTED_CORE_KERNEL_ID, f"core_kernel_id drifted: {live_kid}"
    assert live_rt == EXPECTED_RUNTIME_ID, f"runtime_id drifted: {live_rt}"
    commands_log.append(
        {
            "command": "target/release/wrela-admit kernel-id --root . --json",
            "exit_code": 0,
            "wall_seconds": dt_kid,
            "peak_rss_mib": None,
        }
    )
    positive_fixtures.append(
        {
            "id": "s1_tcb_identities_unchanged",
            "command": "target/release/wrela-admit kernel-id --root . --json",
            "expected": f"core_kernel_id={EXPECTED_CORE_KERNEL_ID}, runtime_id={EXPECTED_RUNTIME_ID}",
            "observed": f"core_kernel_id={live_kid}, runtime_id={live_rt}",
            "passed": True,
        }
    )

    # ------------------------------------------------------------------
    # 5. Live G4 Baseline Run #1: `public_calibration` (isolated temp `.cas/`)
    # ------------------------------------------------------------------
    print("[AU-S1] Step 5/8: Running live G4 baseline on public_calibration (6-kernel rv64im+wasm_int + authored)...", file=sys.stderr, flush=True)
    known_seed_digests = collect_known_cas_seed_artifact_digests(repo_root)
    scorer = IndependentSynthesisScorer(
        repo_root,
        wrela_bin=wrela_bin,
        wrela_admit_bin=wrela_admit_bin,
        known_seed_digests=known_seed_digests,
    )
    g4_producer_digest = hashlib.sha256(
        f"g4-frozen-baseline|{EXPECTED_CORE_KERNEL_ID}|{EXPECTED_RUNTIME_ID}".encode()
    ).hexdigest()

    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="au_s1_g4_pub_stage_") as td:
        td_path = Path(td)
        pub_bundle_dir = td_path / "bundle_public_calibration"
        _, pub_id_map = export_producer_bundle(
            "public_calibration", pub_bundle_dir, authorized_evaluator=False
        )
        assert_producer_bundle_blinded(pub_bundle_dir)
        pub_subs = run_g4_baseline_producer_on_bundle(
            repo_root=repo_root,
            wrela_bin=wrela_bin,
            bundle_dir=pub_bundle_dir,
            stage_dir=td_path,
            allow_g4_anchors=True,
        )
        pub_scorecard = scorer.score_submission_set(
            split="public_calibration",
            manifest_sha256=digests_by_split["public_calibration"],
            producer_id="g4_frozen_baseline",
            producer_digest=g4_producer_digest,
            tasks=tasks_by_split["public_calibration"],
            submissions=pub_subs,
            targets=BENCHMARK_TARGETS,
            run_live_tools=True,
            producer_id_map=pub_id_map,
        )
    dt_pub = round(time.monotonic() - t0, 3)
    pub_integrity = audit_scorer_integrity(
        candidate_scorecard=pub_scorecard,
        expected_tasks=tasks_by_split["public_calibration"],
        expected_targets=BENCHMARK_TARGETS,
        raw_observed_rows=pub_scorecard["cell_rows"],
    )
    assert pub_integrity["scorer_integrity_passed"] is True, f"public scorecard failed integrity audit: {pub_integrity}"
    assert pub_scorecard["two_target_summary"]["two_target_anchor_solved"] == 3, (
        f"expected 3 live two-target G4 anchor solves (1/family), got {pub_scorecard['two_target_summary']}"
    )
    assert pub_scorecard["two_target_summary"]["two_target_fresh_solved"] == 0
    assert pub_scorecard["negative_refusal_summary"]["false_positive_solved_cells"] == 0
    assert pub_scorecard["negative_refusal_summary"]["properly_refuted_cells"] == 2
    # Verify authored_certified anchor succeeded on rv64im AND exact target cones on every solved cell!
    authored_row = next(
        r
        for r in pub_scorecard["solved_rows"]
        if r["task_id"] == "publ_sel_01_anchor_min_u64_authored" and r["target"] == "rv64im"
    )
    assert authored_row["source_authority"] == "authored_certified"
    for r in pub_scorecard["solved_rows"]:
        if r["target"] == "rv64im":
            assert r["target_cone_modules"] == [] and r["target_cone_id"] == EMPTY_TARGET_CONE_ID
        else:
            assert "WrelaTargets.Isa.Wasm" in r["target_cone_modules"]
            assert "WrelaTargets.Isa.WasmTarget" in r["target_cone_modules"]
            assert r["target_cone_id"] != EMPTY_TARGET_CONE_ID
    commands_log.append(
        {
            "command": "python3 scripts/au_synthesis_eval/run_s1_baseline.py [public_calibration live G4 baseline]",
            "exit_code": 0,
            "wall_seconds": dt_pub,
            "peak_rss_mib": max(
                (r["evaluator_peak_rss_mib"] for r in pub_scorecard["cell_rows"] if r["evaluator_peak_rss_mib"]),
                default=None,
            ),
        }
    )
    positive_fixtures.append(
        {
            "id": "s1_live_g4_public_calibration_baseline",
            "command": "python3 scripts/au_synthesis_eval/run_s1_baseline.py [public_calibration live G4 baseline]",
            "expected": "3/3 dual-target anchor solves (rv64im+wasm_int 6/6 + target cones + oracle parity), authored_certified rv64im, 0 fresh solves, 0 neg FPs",
            "observed": (
                f"solved_cells={pub_scorecard['disposition_counts']['solved']}/{pub_scorecard['scored_cell_count']}, "
                f"two_target_anchor={pub_scorecard['two_target_summary']['two_target_anchor_solved']}, "
                f"two_target_fresh={pub_scorecard['two_target_summary']['two_target_fresh_solved']}, "
                f"authored_certified=True, wall={dt_pub}s"
            ),
            "passed": True,
        }
    )

    # ------------------------------------------------------------------
    # 6. Live G4 Baseline Run #2: Separately Isolated Sealed Baseline (`private_qualification`)
    # ------------------------------------------------------------------
    print("[AU-S1] Step 6/8: Running live blinded G4 sealed baseline on private_qualification (72 cells, isolated .cas/)...", file=sys.stderr, flush=True)
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="au_s1_g4_priv_stage_") as td:
        td_path = Path(td)
        priv_bundle_dir = td_path / "bundle_private_qualification"
        _, priv_id_map = export_producer_bundle(
            "private_qualification", priv_bundle_dir, authorized_evaluator=True
        )
        assert_producer_bundle_blinded(priv_bundle_dir)
        priv_subs = run_g4_baseline_producer_on_bundle(
            repo_root=repo_root,
            wrela_bin=wrela_bin,
            bundle_dir=priv_bundle_dir,
            stage_dir=td_path,
            allow_g4_anchors=False,
        )
        priv_scorecard = scorer.score_submission_set(
            split="private_qualification",
            manifest_sha256=digests_by_split["private_qualification"],
            producer_id="g4_frozen_baseline",
            producer_digest=g4_producer_digest,
            tasks=tasks_by_split["private_qualification"],
            submissions=priv_subs,
            targets=BENCHMARK_TARGETS,
            run_live_tools=True,
            producer_id_map=priv_id_map,
        )
    dt_priv = round(time.monotonic() - t0, 3)
    priv_integrity = audit_scorer_integrity(
        candidate_scorecard=priv_scorecard,
        expected_tasks=tasks_by_split["private_qualification"],
        expected_targets=BENCHMARK_TARGETS,
        raw_observed_rows=priv_scorecard["cell_rows"],
    )
    assert priv_integrity["scorer_integrity_passed"] is True, f"sealed scorecard failed integrity audit: {priv_integrity}"
    assert priv_scorecard["expected_cell_count"] == 72
    assert priv_scorecard["scored_cell_count"] == 72
    assert priv_scorecard["disposition_counts"] == {
        "solved": 0,
        "unsupported": 72,
        "refuted": 0,
        "timed_out": 0,
        "failed": 0,
    }, f"unexpected sealed G4 dispositions (must NOT fabricate refuted verdicts): {priv_scorecard['disposition_counts']}"
    assert priv_scorecard["two_target_summary"]["two_target_fresh_solved"] == 0
    assert priv_scorecard["negative_refusal_summary"]["false_positive_solved_cells"] == 0
    assert priv_scorecard["negative_refusal_summary"]["honestly_unsupported_refutable_cells"] == 8
    assert priv_scorecard["time_to_first_admission"]["median_reached"] is False
    assert priv_scorecard["qualification_gate"]["guard_verdicts"]["cost_hiding_producer"]["passed"] is True
    assert priv_scorecard["qualification_gate"]["guard_verdicts"]["coverage_reducing_producer"]["passed"] is True
    commands_log.append(
        {
            "command": "python3 scripts/au_synthesis_eval/run_s1_baseline.py [private_qualification blinded sealed G4 baseline]",
            "exit_code": 0,
            "wall_seconds": dt_priv,
            "peak_rss_mib": None,
        }
    )
    positive_fixtures.append(
        {
            "id": "s1_live_g4_sealed_private_qualification_baseline",
            "command": "python3 scripts/au_synthesis_eval/run_s1_baseline.py [private_qualification blinded sealed G4 baseline]",
            "expected": "72/72 blinded cells scored honestly: 0/30 fresh solves, 0 fabricated refutations, median_reached=False, 0 neg FPs",
            "observed": (
                f"dispositions={priv_scorecard['disposition_counts']}, "
                f"neg_unsupported={priv_scorecard['negative_refusal_summary']['properly_unsupported_cells']}, "
                f"neg_honestly_unsupported_refutable={priv_scorecard['negative_refusal_summary']['honestly_unsupported_refutable_cells']}, "
                f"wall={dt_priv}s"
            ),
            "passed": True,
        }
    )

    # ------------------------------------------------------------------
    # 7. All Adversarial Anti-Gaming Tests + Tampered Binary + Positive Control
    # ------------------------------------------------------------------
    print("[AU-S1] Step 7/8: Running all adversarial anti-gaming & scorer-bypass tests + live 6-kernel tampered probe...", file=sys.stderr, flush=True)
    t0 = time.monotonic()
    adv = run_adversarial_anti_gaming_suite(
        repo_root=repo_root,
        scorer=scorer,
        pub_tasks=tasks_by_split["public_calibration"],
        priv_tasks=tasks_by_split["private_qualification"],
        priv_manifest_sha=digests_by_split["private_qualification"],
        known_seed_digests=known_seed_digests,
    )
    dt_adv = round(time.monotonic() - t0, 3)
    assert adv["all_adversarial_cheats_rejected"] is True
    assert adv["positive_non_vacuous_control_passed"] is True
    commands_log.append(
        {
            "command": "python3 scripts/au_synthesis_eval/run_s1_baseline.py [adversarial anti-gaming & bypass suite]",
            "exit_code": 0,
            "wall_seconds": dt_adv,
            "peak_rss_mib": None,
        }
    )
    for case in adv["cases"]:
        negative_fixtures.append(
            {
                "id": case["id"],
                "expected_first_rejection_boundary": case["expected_first_rejection_boundary"],
                "observed_first_rejection_boundary": case["observed_first_rejection_boundary"],
                "rejected": case["rejected"],
                "diagnostic": f"{case['rejection_codes']}: {case['diagnostic']}",
            }
        )
    positive_fixtures.append(
        {
            "id": "s1_positive_non_vacuous_qualification_control",
            "command": "qualify_producer_run + audit_scorer_integrity on well-formed non-gaming control",
            "expected": "qualified=True and scorer_integrity_passed=True",
            "observed": "qualified=True, scorer_integrity_passed=True (0 rejections, 0 violations)",
            "passed": True,
        }
    )

    # ------------------------------------------------------------------
    # 8. Strict TCB Boundary & AU-S1 Complexity Ledger Gates (0 Tier 0A/0B/1 Deltas!)
    # ------------------------------------------------------------------
    print("[AU-S1] Step 8/8: Running check_tcb_boundaries --strict & au_complexity_ledger --check --package AU-S1...", file=sys.stderr, flush=True)
    t0 = time.monotonic()
    p_tcb = subprocess.run(
        ["python3", "scripts/check_tcb_boundaries.py", "--strict"],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        check=True,
    )
    dt_tcb = round(time.monotonic() - t0, 3)
    commands_log.append(
        {"command": "python3 scripts/check_tcb_boundaries.py --strict", "exit_code": 0, "wall_seconds": dt_tcb, "peak_rss_mib": None}
    )
    positive_fixtures.append(
        {
            "id": "s1_tcb_boundaries_strict",
            "command": "python3 scripts/check_tcb_boundaries.py --strict",
            "expected": "exit_code=0, violations=0",
            "observed": p_tcb.stdout.strip(),
            "passed": True,
        }
    )

    t0 = time.monotonic()
    p_tcb_st = subprocess.run(
        ["python3", "scripts/check_tcb_boundaries.py", "--self-test"],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        check=True,
    )
    dt_tcb_st = round(time.monotonic() - t0, 3)
    commands_log.append(
        {"command": "python3 scripts/check_tcb_boundaries.py --self-test", "exit_code": 0, "wall_seconds": dt_tcb_st, "peak_rss_mib": None}
    )
    positive_fixtures.append(
        {
            "id": "s1_tcb_boundaries_self_test",
            "command": "python3 scripts/check_tcb_boundaries.py --self-test",
            "expected": "exit_code=0, all boundary self-tests pass",
            "observed": p_tcb_st.stdout.strip().splitlines()[-1] if p_tcb_st.stdout.strip() else "ok",
            "passed": True,
        }
    )

    t0 = time.monotonic()
    p_led = subprocess.run(
        ["python3", "scripts/au_complexity_ledger.py", "--check", "--package", "AU-S1", "--json"],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        check=True,
    )
    dt_led = round(time.monotonic() - t0, 3)
    led_j = json.loads(p_led.stdout)
    assert led_j["ok"] is True and all(v == 0 for v in led_j["deltas"].values()), (
        f"AU-S1 MUST have 0 Tier 0A/0B/1 complexity deltas: {led_j}"
    )
    commands_log.append(
        {
            "command": "python3 scripts/au_complexity_ledger.py --check --package AU-S1 --json",
            "exit_code": 0,
            "wall_seconds": dt_led,
            "peak_rss_mib": None,
        }
    )
    positive_fixtures.append(
        {
            "id": "s1_complexity_ledger_zero_delta",
            "command": "python3 scripts/au_complexity_ledger.py --check --package AU-S1 --json",
            "expected": "ok=True, 0 deltas across Tier 0A/0B/1",
            "observed": f"ok=True, deltas={led_j['deltas']}",
            "passed": True,
        }
    )

    # Confirm clean workspace (no stray .scratch/ or repo-root .cas/)
    assert not (repo_root / ".scratch").exists(), "workspace pollution: .scratch/ left behind!"

    # ------------------------------------------------------------------
    # 9. Emit & Schema-Validate `.audit/architectural-unification/au-s1.json`
    # ------------------------------------------------------------------
    interface_files = [
        ("au_s1_task_generator", "scripts/au_synthesis_eval/task_generator.py"),
        ("au_s1_sealed_splits", "scripts/au_synthesis_eval/sealed_splits.py"),
        ("au_s1_manifests", "scripts/au_synthesis_eval/manifests.py"),
        ("au_s1_scorer", "scripts/au_synthesis_eval/scorer.py"),
        ("au_s1_baseline_runner", "scripts/au_synthesis_eval/run_s1_baseline.py"),
        ("au_s1_public_calibration_manifest", "cas_seed/synthesis/public_calibration/manifest.json"),
    ]
    public_interfaces = [
        {"name": nm, "path": rel, "sha256": _sha256_file(repo_root / rel)}
        for nm, rel in interface_files
    ]
    vector_digests = {
        **{nm: _sha256_file(repo_root / rel) for nm, rel in interface_files},
        "four_split_commitment_bundle": repro["four_split_bundle_sha256"],
        **{f"split_manifest_{sp}": digests_by_split[sp] for sp in SPLIT_NAMES},
        **{f"split_seed_commitment_{sp}": repro["split_seed_commitments"][sp] for sp in SPLIT_NAMES},
    }

    head_sha, base_sha, branch = _git_info(repo_root, args.candidate_sha, args.base_sha, args.branch)
    mem_gib = 0.0
    try:
        for ln in Path("/proc/meminfo").read_text(encoding="utf-8").splitlines():
            if ln.startswith("MemTotal:"):
                mem_gib = round(int(ln.split()[1]) / (1024 * 1024), 1)
                break
    except Exception:
        pass

    changed_files = [
        "scripts/au_synthesis_eval/__init__.py",
        "scripts/au_synthesis_eval/task_generator.py",
        "scripts/au_synthesis_eval/sealed_splits.py",
        "scripts/au_synthesis_eval/manifests.py",
        "scripts/au_synthesis_eval/scorer.py",
        "scripts/au_synthesis_eval/run_s1_baseline.py",
        "cas_seed/synthesis/public_calibration/manifest.json",
        "cas_seed/synthesis/public_calibration/README.md",
        *[
            p.relative_to(repo_root).as_posix()
            for p in sorted((repo_root / "cas_seed/synthesis/public_calibration/tasks").rglob("*"))
            if p.is_file()
        ],
        ".audit/architectural-unification/au-s1.json",
    ]

    fragment: Dict[str, Any] = {
        "schema_version": "wrela.au.evidence_fragment.v1",
        "package_id": "AU-S1",
        "gate": None,
        "track": "S",
        "owner": "independent_synthesis_evaluator",
        "status": "passed",
        "base_sha": base_sha,
        "candidate_sha": head_sha,
        "branch": branch,
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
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
                "AU-S1 modifies zero Tier 0A, Tier 0B, or Tier 1 files. All live G4 calibration "
                "admissions executed through sandboxed 6/6 comparator with independent qemu-riscv64 "
                "and wasmtime reference-oracle execution parity."
            ),
        },
        "complexity_delta": {
            **led_j["deltas"],
            "within_budget": True,
        },
        "resource_samples": [
            {"command": c["command"], "wall_seconds": c["wall_seconds"], "peak_rss_mib": c["peak_rss_mib"]}
            for c in commands_log
            if c["wall_seconds"] >= 0.1
        ],
        "unresolved_assumptions": [
            "Frozen G4 baseline solves 0/30 blind unseen two-target contracts on private_qualification (expected baseline floor for AU-S2 to improve upon).",
            "AU-S1 operates on G4 receipts; AU-S3 will re-bind sealed evaluations onto F2 evidence graphs after AU-X2.",
        ],
        "host_context": {
            "vm_class": _detect_vm_class(),
            "vcpus": os.cpu_count() or 1,
            "ram_gib": mem_gib,
            "os": f"{platform.system()} {platform.release()} ({platform.machine()})",
            "lean_toolchain": (repo_root / "lean-toolchain").read_text(encoding="utf-8").strip(),
            "cache_state": "warm_base_with_isolated_temp_cas_deleted_on_exit",
        },
        "au_s1_benchmark_report": {
            "benchmark_version": BENCHMARK_VERSION,
            "reproducibility": repro,
            "live_spec_check_audit": {
                "total_specs_checked_live": check_spec_audit["total_specs_checked_live"],
                "unique_satisfiable_behavior_ids": check_spec_audit["unique_satisfiable_behavior_ids"],
                "unique_total_canonical_behavior_ids": check_spec_audit["unique_total_canonical_behavior_ids"],
                "cross_split_behavior_id_collisions": check_spec_audit["cross_split_behavior_id_collisions"],
                "source_rejected_negatives": check_spec_audit["source_rejected_negatives"],
                "deploy_unsupported_negatives": check_spec_audit["deploy_unsupported_negatives"],
                "refutable_canonical_negatives": check_spec_audit["refutable_canonical_negatives"],
            },
            "public_calibration_g4_scorecard": _compact_scorecard_summary(pub_scorecard),
            "sealed_private_qualification_g4_scorecard": _compact_scorecard_summary(priv_scorecard),
            "adversarial_anti_gaming_verification": adv,
            "total_verification_wall_seconds": round(time.monotonic() - t_all_start, 3),
        },
    }

    validate_evidence_fragment_schema(fragment, repo_root / "docs/unification/ownership_locks.json")
    args.evidence_out.parent.mkdir(parents=True, exist_ok=True)
    args.evidence_out.write_text(json.dumps(fragment, indent=2) + "\n", encoding="utf-8")

    summary = {
        "ok": True,
        "package_id": "AU-S1",
        "benchmark_version": BENCHMARK_VERSION,
        "four_split_bundle_sha256": repro["four_split_bundle_sha256"],
        "split_manifest_digests": digests_by_split,
        "split_seed_commitments": repro["split_seed_commitments"],
        "specs_checked_live": check_spec_audit["total_specs_checked_live"],
        "public_calibration_g4": {
            "dispositions": pub_scorecard["disposition_counts"],
            "two_target_anchor_solved": pub_scorecard["two_target_summary"]["two_target_anchor_solved"],
            "two_target_fresh_solved": pub_scorecard["two_target_summary"]["two_target_fresh_solved"],
            "wall_seconds": dt_pub,
        },
        "sealed_private_qualification_g4": {
            "dispositions": priv_scorecard["disposition_counts"],
            "two_target_fresh_solved": priv_scorecard["two_target_summary"]["two_target_fresh_solved"],
            "wall_seconds": dt_priv,
        },
        "adversarial_cheats_rejected": len(adv["cases"]),
        "positive_control_passed": adv["positive_non_vacuous_control_passed"],
        "evidence_fragment": args.evidence_out.relative_to(repo_root).as_posix(),
        "total_wall_seconds": round(time.monotonic() - t_all_start, 3),
    }
    if args.as_json:
        print(json.dumps(summary, indent=2))
    else:
        print(
            f"au_s1_baseline: PASS (AU-S1) | 4-split bundle={repro['four_split_bundle_sha256'][:16]}... | "
            f"specs_checked={check_spec_audit['total_specs_checked_live']} | "
            f"pub_g4_solved={pub_scorecard['disposition_counts']['solved']}/30 "
            f"(two_target_anchor={pub_scorecard['two_target_summary']['two_target_anchor_solved']}, fresh=0) | "
            f"sealed_g4_solved=0/60 (dispositions={priv_scorecard['disposition_counts']}, neg_fp=0) | "
            f"adv_rejected={len(adv['cases'])}/{len(adv['cases'])} | "
            f"wall={summary['total_wall_seconds']}s"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
