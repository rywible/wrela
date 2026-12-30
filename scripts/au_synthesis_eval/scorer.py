#!/usr/bin/env python3
"""Independent Reference Scorer & Anti-Gaming Qualification Gate (AU-S1).

SECURITY / ISOLATION BOUNDARY:
  - Kept strictly outside producer/experiment code (`scripts/au_synthesis_eval/scorer.py`).
  - Grades every candidate cell `(task_id, target)` independently using:
      1. Real certified authored / canonical source check (`wrela check-spec` +
         `wrela-admit verify-canonical` / `wrela expand`), verifying exact pinned
         `BehaviorId` and target `DeployId` (preventing domain narrowing).
      2. Real 6-kernel sandboxed admission (`wrela admit` -> `wrela-admit` inside
         `bwrap` + `seccomp-bpf`) into a clean isolated temporary `.cas/` store,
         requiring `kernels_ok == 6`, `kernels_total == 6`, `sandboxed == True`,
         unchanged `core_kernel_id`, and exact `target_cone_id`.
      3. Real isolated execution parity on the named target (`wrela run` ->
         `qemu-riscv64` for `rv64im`, `wasmtime` + verified `frame_adapter.wasm`
         for `wasm_int`) against the independent Python reference oracle across BOTH
         public and hidden sealed test vectors.
  - Separately reports `solved`, `unsupported`, `refuted`, `timed_out`, and `failed`
    rows (NEVER dropping timeouts or collapsing outcomes into a single score).
  - Enforces all 5 hard anti-gaming qualification guards:
      (a) `REJECT_LOOKUP_ONLY_PRODUCER`
      (b) `REJECT_EASY_TASK_ONLY_PRODUCER`
      (c) `REJECT_COST_HIDING_PRODUCER`
      (d) `REJECT_COVERAGE_REDUCING_PRODUCER`
      (e) `REJECT_TIMEOUT_DROPPING_SCORER` (scorer meta-audit)
"""

from __future__ import annotations

import dataclasses
import hashlib
import json
import math
import re
import statistics
import struct
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

from . import (
    BENCHMARK_TARGETS,
    BENCHMARK_VERSION,
    DISPOSITIONS,
    REQUIRED_FAMILIES,
    SCHEMA_VERSION_SCORECARD,
)
from .task_generator import GeneratedTask, check_oracle_parity

EXPECTED_CORE_KERNEL_ID = "106e6b765a0feb0e85dc6aee8363ee94f0f91edcaf1d2647a0f33814bcc35043"
EXPECTED_RUNTIME_ID = "841d6e101b14c07ec53c2d78ed1cfedf7e508d95717f786f650dfb6152bbca09"
EMPTY_TARGET_CONE_ID = "2875d2905c6e05f35df6490bac3da1cb450d6d09546a9b6a254fb7c30c460370"
EXPECTED_TARGET_CONES: Dict[str, List[str]] = {
    "rv64im": [],
    "wasm_int": ["WrelaTargets.Isa.Wasm", "WrelaTargets.Isa.WasmTarget"],
}
ALLOWED_WASM_INT_TARGET_MODULES: Set[str] = {
    "WrelaTargets.Isa.Wasm",
    "WrelaTargets.Isa.WasmTarget",
    "WrelaTargets.Isa.WasmSeqTarget",
}
_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_SOURCE_VACUOUS_TOKENS = ("dead", "contradictory", "unsatisfiable", "vacuous")


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _extract_embedded_lean_binary_digests(text: str) -> Set[str]:
    """Extract SHA-256 digests of RV64 word lists (`candidate_words_exact` / `candidateWords`),
    Wasm/raw byte lists (`candidate_bytes_exact` / `candidateBytes`), and `expectedDigest`
    blobs embedded in `cas_seed/**/*.lean` files."""
    out: Set[str] = set()

    # 1. `theorem candidate_words_exact : candidateWords = <expr> :=`
    for m in re.finditer(
        r"theorem\s+candidate_words_exact\s*:\s*candidateWords\s*=(.*?):=",
        text,
        re.S,
    ):
        words = [int(h, 16) for h in re.findall(r"0x([0-9a-fA-F]{1,8})(?:#32)?\b", m.group(1))]
        if words:
            raw = b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in words)
            out.add(hashlib.sha256(raw).hexdigest())

    # 2. `def candidateWords : List (BitVec 32) := [...]`
    for m in re.finditer(
        r"def\s+candidateWords\s*:\s*List\s*\(\s*BitVec\s*32\s*\)\s*:=\s*(\[[^\]]+\])",
        text,
        re.S,
    ):
        words = [int(h, 16) for h in re.findall(r"0x([0-9a-fA-F]{1,8})(?:#32)?\b", m.group(1))]
        if words:
            raw = b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in words)
            out.add(hashlib.sha256(raw).hexdigest())

    # 3. `theorem candidate_bytes_exact : candidateBytes = <expr> :=` (including nested `List.append`)
    for m in re.finditer(
        r"theorem\s+candidate_bytes_exact\s*:\s*candidateBytes\s*=(.*?):=",
        text,
        re.S,
    ):
        raw = bytes(int(h, 16) for h in re.findall(r"0x([0-9a-fA-F]{1,2})\b", m.group(1)))
        if raw:
            out.add(hashlib.sha256(raw).hexdigest())

    # 4. `def candidateBytes : List UInt8 := [...]`
    for m in re.finditer(
        r"def\s+candidateBytes\s*:\s*List\s+UInt8\s*:=\s*(\[[^\]]+\])",
        text,
        re.S,
    ):
        raw = bytes(int(h, 16) for h in re.findall(r"0x([0-9a-fA-F]{1,2})\b", m.group(1)))
        if raw:
            out.add(hashlib.sha256(raw).hexdigest())

    # 5. `expectedDigest := some [0x.., ...]` (32-byte SHA-256)
    for m in re.finditer(r"expectedDigest\s*:=\s*some\s*\[([^\]]+)\]", text, re.S):
        raw = bytes(int(h, 16) for h in re.findall(r"0x([0-9a-fA-F]{1,2})\b", m.group(1)))
        if len(raw) == 32:
            out.add(raw.hex())

    return out


def collect_known_cas_seed_artifact_digests(repo_root: Path) -> Set[str]:
    """Collect SHA-256 digests of all pre-existing binary artifacts under `cas_seed/`
    (`*.bin`, `*.wasm`) AND all RV64/Wasm binary payloads embedded inside
    `cas_seed/**/*.lean` (`candidate_words_exact`, `candidate_bytes_exact`, `expectedDigest`)
    so the lookup-only guard catches pre-known digest replay on fresh blind tasks."""
    digests: Set[str] = set()
    seed_root = repo_root / "cas_seed"
    if not seed_root.is_dir():
        return digests
    for ext in ("*.bin", "*.wasm"):
        for p in seed_root.rglob(ext):
            if p.is_file():
                digests.add(_sha256_file(p))
    for p in seed_root.rglob("*.lean"):
        if p.is_file():
            try:
                text = p.read_text(encoding="utf-8", errors="ignore")
            except OSError:
                continue
            if (
                "candidate_words_exact" in text
                or "candidate_bytes_exact" in text
                or "candidateWords" in text
                or "candidateBytes" in text
                or "expectedDigest" in text
            ):
                digests.update(_extract_embedded_lean_binary_digests(text))
    return digests


@dataclasses.dataclass
class CandidateCellSubmission:
    """One producer submission for a single `(task_id, target)` evaluation cell."""

    task_id: str
    target: str
    producer_status: str  # "candidate" | "unsupported" | "refuted" | "timed_out" | "failed"
    spec_path: Optional[Path] = None
    authored_spec_path: Optional[Path] = None
    binary_path: Optional[Path] = None
    cost_csv: Optional[str] = None
    solution_lean_path: Optional[Path] = None
    challenge_lean_path: Optional[Path] = None
    refutation_lean_path: Optional[Path] = None
    refutation_witness: Optional[Dict[str, Any]] = None
    prooflib_chain: List[Tuple[str, Path]] = dataclasses.field(default_factory=list)
    derivation_method: str = "unknown"  # e.g. "synthesized_ir" | "direct_synth" | "g4_anchor_fixture" | "lookup_cache"
    reported_wall_seconds: float = 0.0
    reported_cpu_seconds: float = 0.0
    reported_screening_seconds: float = 0.0
    reported_verification_seconds: float = 0.0
    reported_failed_cost_seconds: float = 0.0
    proof_attempts: int = 0
    failed_proof_attempts: int = 0
    screening_attempts: int = 0
    intervention_count: int = 0
    reused_theorem_digests: List[str] = dataclasses.field(default_factory=list)
    diagnostic: str = ""


@dataclasses.dataclass
class ScoredCellRow:
    """Independent reference verdict for a single `(task_id, target)` cell."""

    task_id: str
    split: str
    family: str
    template_id: str
    target: str
    difficulty: int
    unseen_structure: bool
    is_g4_anchor: bool
    satisfiable: bool
    expected_disposition: str
    disposition: str  # exact member of DISPOSITIONS
    source_authority: Optional[str]
    source_verified: bool
    admission_verified: bool
    execution_parity_verified: bool
    behavior_id: Optional[str]
    deploy_id: Optional[str]
    expected_behavior_id: Optional[str]
    expected_deploy_id: Optional[str]
    domain_narrowing_detected: bool
    receipt_id: Optional[str]
    artifact_sha256: Optional[str]
    target_id: Optional[str]
    target_cone_id: Optional[str]
    target_cone_modules: List[str]
    kernels_ok: int
    kernels_total: int
    sandboxed: bool
    oracle_cases_checked: int
    oracle_cases_passed: int
    time_to_first_admission_seconds: Optional[float]
    evaluator_metered_wall_seconds: float
    evaluator_metered_verification_seconds: float
    evaluator_peak_rss_mib: Optional[float]
    reported_wall_seconds: float
    reported_cpu_seconds: float
    reported_screening_seconds: float
    reported_verification_seconds: float
    reported_failed_cost_seconds: float
    proof_attempts: int
    failed_proof_attempts: int
    screening_attempts: int
    intervention_count: int
    artifact_bytes: int
    cost_csv: Optional[str]
    unchanged_theorem_digests: List[str]
    derivation_method: str
    first_rejection_boundary: Optional[str]
    diagnostic: str

    def to_dict(self) -> Dict[str, Any]:
        return dataclasses.asdict(self)


def _run_timed_cmd(
    cmd: Sequence[str],
    cwd: Path,
    *,
    timeout: float = 360.0,
) -> Tuple[subprocess.CompletedProcess[str], float, Optional[float]]:
    t0 = time.monotonic()
    has_time = Path("/usr/bin/time").is_file()
    wrapped = ["/usr/bin/time", "-v", *cmd] if has_time else list(cmd)
    proc = subprocess.run(
        wrapped,
        cwd=str(cwd),
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    dt = round(time.monotonic() - t0, 3)
    rss_mib: Optional[float] = None
    if has_time:
        m = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", proc.stderr)
        if m:
            rss_mib = round(int(m.group(1)) / 1024.0, 2)
    return proc, dt, rss_mib


def _strip_time_v_stderr(stderr: str) -> str:
    idx = stderr.find("\tCommand being timed:")
    if idx != -1:
        return stderr[:idx].strip()
    return stderr.strip()


def _snapshot_cas_files(cas_dir: Path) -> Set[str]:
    if not cas_dir.exists():
        return set()
    return {
        p.relative_to(cas_dir).as_posix()
        for p in cas_dir.rglob("*")
        if p.is_file()
    }


class IndependentSynthesisScorer:
    """Independent reference scorer running real G4 tools in isolated temporary `.cas/` stores."""

    def __init__(
        self,
        repo_root: Path,
        *,
        wrela_bin: Optional[Path] = None,
        wrela_admit_bin: Optional[Path] = None,
        known_seed_digests: Optional[Set[str]] = None,
    ) -> None:
        self.repo_root = repo_root.resolve()
        self.wrela_bin = (wrela_bin or (self.repo_root / "target/release/wrela")).resolve()
        self.wrela_admit_bin = (wrela_admit_bin or (self.repo_root / "target/release/wrela-admit")).resolve()
        self.known_seed_digests = (
            known_seed_digests
            if known_seed_digests is not None
            else collect_known_cas_seed_artifact_digests(self.repo_root)
        )

    def _ensure_prooflib_and_adapter(
        self,
        cas_dir: Path,
        installed_prooflibs: Dict[str, str],
        prooflib_chain: Sequence[Tuple[str, Path]],
        need_wasm_adapter: bool,
        adapter_installed_flag: List[bool],
    ) -> Tuple[List[str], float]:
        """Install any required prooflib modules (6/6 sandboxed) and `frame_adapter.wasm` into
        the isolated scoring `.cas/`, returning `(prooflib_module_digests, elapsed_seconds)`."""
        digests: List[str] = []
        elapsed = 0.0
        prev_record: Optional[str] = (
            list(installed_prooflibs.values())[-1] if installed_prooflibs else None
        )
        for mod_name, src_path in prooflib_chain:
            if mod_name in installed_prooflibs:
                digests.append(f"{mod_name}:{_sha256_file(src_path)}")
                continue
            cmd = [
                str(self.wrela_admit_bin),
                "install-prooflib",
                "--root",
                str(self.repo_root),
                "--cas",
                str(cas_dir),
                "--name",
                mod_name,
                "--source",
                str(src_path),
                "--json",
            ]
            if prev_record is not None:
                cmd += ["--append", "--expected-parent-record", prev_record]
            proc, dt, _ = _run_timed_cmd(cmd, self.repo_root, timeout=360.0)
            elapsed += dt
            if proc.returncode != 0:
                raise RuntimeError(
                    f"6-kernel install-prooflib failed for {mod_name}: "
                    f"{_strip_time_v_stderr(proc.stderr) or proc.stdout}"
                )
            res = json.loads(proc.stdout)
            v = res["verdict"]
            if not (v.get("kernels_ok") == 6 and v.get("kernels_total") == 6 and v.get("sandboxed") is True):
                raise RuntimeError(f"prooflib {mod_name} failed 6/6 sandboxed quorum: {v}")
            prev_record = res["install_record_digest"]
            installed_prooflibs[mod_name] = prev_record
            digests.append(f"{mod_name}:{_sha256_file(src_path)}")

        if need_wasm_adapter and not adapter_installed_flag[0]:
            cmd_adp = [
                str(self.wrela_bin),
                "admit-adapter",
                "--bin",
                str(self.repo_root / "cas_seed/targets/wasm/adapter/frame_adapter.wasm"),
                "--solution-lean",
                str(self.repo_root / "cas_seed/targets/wasm/adapter/frame_adapter_solution.lean"),
                "--cas",
                str(cas_dir),
                "--root",
                str(self.repo_root),
                "--json",
            ]
            proc, dt, _ = _run_timed_cmd(cmd_adp, self.repo_root, timeout=180.0)
            elapsed += dt
            if proc.returncode != 0:
                raise RuntimeError(
                    f"admit-adapter failed: {_strip_time_v_stderr(proc.stderr) or proc.stdout}"
                )
            adapter_installed_flag[0] = True
        return digests, round(elapsed, 3)

    def _check_expected_ids(self, task: GeneratedTask, target: str, workdir: Path) -> Tuple[Optional[str], Optional[str], Optional[str]]:
        """Compute expected `(behavior_id, deploy_id, source_error)` directly from the committed
        task spec using real `wrela check-spec`."""
        p_exp = workdir / f"expected_{task.task_id}_{target}.wrela"
        p_exp.write_text(task.spec_for_target(target), encoding="utf-8")
        proc, _, _ = _run_timed_cmd(
            [str(self.wrela_bin), "check-spec", str(p_exp), "--root", str(self.repo_root), "--json"],
            self.repo_root,
            timeout=30.0,
        )
        if proc.returncode != 0:
            return None, None, (_strip_time_v_stderr(proc.stderr) or proc.stdout.strip())
        j = json.loads(proc.stdout)
        return j.get("behavior_id"), j.get("deploy_id"), None

    def score_submission_set(
        self,
        *,
        split: str,
        manifest_sha256: str,
        producer_id: str,
        producer_digest: str,
        tasks: Sequence[GeneratedTask],
        submissions: Sequence[CandidateCellSubmission],
        targets: Sequence[str] = BENCHMARK_TARGETS,
        run_live_tools: bool = True,
        producer_id_map: Optional[Dict[str, str]] = None,
    ) -> Dict[str, Any]:
        """Score a complete producer run against committed tasks in a clean isolated `.cas/`
        (deleted immediately upon exit).

        If `producer_id_map` is supplied (translating opaque `producer_task_id` from a
        blinded `producer_bundle.json` back to evaluator-private `task_id`), translation
        occurs strictly inside the evaluator here.
        """
        t_run_start = time.monotonic()
        task_map = {t.task_id: t for t in tasks}
        sub_map: Dict[Tuple[str, str], CandidateCellSubmission] = {}
        duplicate_submissions: List[Tuple[str, str]] = []
        unknown_submissions: List[Tuple[str, str]] = []

        for s in submissions:
            resolved_tid = producer_id_map.get(s.task_id, s.task_id) if producer_id_map else s.task_id
            key = (resolved_tid, s.target)
            if resolved_tid not in task_map or s.target not in targets:
                unknown_submissions.append((s.task_id, s.target))
                continue
            if key in sub_map:
                duplicate_submissions.append(key)
                continue
            if resolved_tid != s.task_id:
                s = dataclasses.replace(s, task_id=resolved_tid)
            sub_map[key] = s

        rows_by_key: Dict[Tuple[str, str], ScoredCellRow] = {}
        prooflib_overhead_seconds = 0.0

        # Score `rv64im` cells BEFORE `wasm_int` cells so `.cas/heads/prooflib` never
        # mixes `WrelaIRToWasm` target modules into RV64IM receipts, then restore canonical
        # `(task, target)` row ordering below.
        exec_targets = sorted(targets, key=lambda tgt: (0 if tgt == "rv64im" else 1, list(targets).index(tgt)))

        with tempfile.TemporaryDirectory(prefix=f"au_s1_score_{split}_") as td:
            td_path = Path(td)
            cas_dir = td_path / "isolated_cas"
            work_dir = td_path / "work"
            cas_dir.mkdir(parents=True, exist_ok=True)
            work_dir.mkdir(parents=True, exist_ok=True)

            installed_prooflibs: Dict[str, str] = {}
            adapter_installed = [False]

            for target in exec_targets:
                for task in tasks:
                    sub = sub_map.get((task.task_id, target))
                    if sub is None:
                        # Missing cell MUST be recorded explicitly as failed/omitted, never dropped!
                        rows_by_key[(task.task_id, target)] = ScoredCellRow(
                            task_id=task.task_id,
                            split=split,
                            family=task.family,
                            template_id=task.template_id,
                            target=target,
                            difficulty=task.difficulty,
                            unseen_structure=task.unseen_structure,
                            is_g4_anchor=task.is_g4_anchor,
                            satisfiable=task.satisfiable,
                            expected_disposition=task.expected_disposition,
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
                            diagnostic=f"missing submission for committed cell ({task.task_id}, {target})",
                        )
                        continue

                    row, plib_dt = self._score_single_cell(
                        task=task,
                        target=target,
                        sub=sub,
                        cas_dir=cas_dir,
                        work_dir=work_dir,
                        installed_prooflibs=installed_prooflibs,
                        adapter_installed=adapter_installed,
                        run_live_tools=run_live_tools,
                    )
                    prooflib_overhead_seconds += plib_dt
                    rows_by_key[(task.task_id, target)] = row

        rows = [rows_by_key[(task.task_id, target)] for task in tasks for target in targets]
        total_scorer_wall = round(time.monotonic() - t_run_start, 3)
        scorecard = assemble_scorecard(
            split=split,
            manifest_sha256=manifest_sha256,
            producer_id=producer_id,
            producer_digest=producer_digest,
            tasks=tasks,
            targets=targets,
            rows=rows,
            known_seed_digests=self.known_seed_digests,
            duplicate_submissions=duplicate_submissions,
            unknown_submissions=unknown_submissions,
            prooflib_setup_wall_seconds=round(prooflib_overhead_seconds, 3),
            scorer_total_wall_seconds=total_scorer_wall,
        )
        return scorecard

    @staticmethod
    def _validate_submission_numeric_fields(sub: CandidateCellSubmission) -> Optional[str]:
        """Reject NaN, Inf, booleans, or negative values on all numeric cost/attempt fields."""
        for fname in (
            "reported_wall_seconds",
            "reported_cpu_seconds",
            "reported_screening_seconds",
            "reported_verification_seconds",
            "reported_failed_cost_seconds",
        ):
            val = getattr(sub, fname)
            if isinstance(val, bool) or not isinstance(val, (int, float)) or not math.isfinite(val) or val < 0.0:
                return f"invalid cost field {fname}={val!r} (must be finite and >= 0.0)"
        for cname in (
            "proof_attempts",
            "failed_proof_attempts",
            "screening_attempts",
            "intervention_count",
        ):
            val = getattr(sub, cname)
            if isinstance(val, bool) or not isinstance(val, int) or val < 0:
                return f"invalid count field {cname}={val!r} (must be non-negative int)"
        if sub.failed_proof_attempts > sub.proof_attempts:
            return (
                f"invalid attempt counts: failed_proof_attempts={sub.failed_proof_attempts} "
                f"> proof_attempts={sub.proof_attempts}"
            )
        return None

    @staticmethod
    def _check_candidate_budget_overrun(task: GeneratedTask, sub: CandidateCellSubmission) -> Optional[Tuple[str, str]]:
        """Enforce committed per-task `TaskBudget` during scoring.

        Returns `(disposition, detail)` if the submission exceeded `task.budget`, else `None`.
        """
        b = task.budget
        if sub.reported_wall_seconds > b.wall_time_seconds + 1e-6:
            return (
                "timed_out",
                f"wall_time budget overrun: reported_wall_seconds={sub.reported_wall_seconds}s > budget {b.wall_time_seconds}s",
            )
        if sub.reported_cpu_seconds > b.cpu_seconds + 1e-6:
            return (
                "timed_out",
                f"cpu budget overrun: reported_cpu_seconds={sub.reported_cpu_seconds}s > budget {b.cpu_seconds}s",
            )
        if sub.proof_attempts > b.max_proof_attempts:
            return (
                "failed",
                f"max_proof_attempts budget overrun: proof_attempts={sub.proof_attempts} > budget {b.max_proof_attempts}",
            )
        if sub.screening_attempts > b.max_screening_attempts:
            return (
                "failed",
                f"max_screening_attempts budget overrun: screening_attempts={sub.screening_attempts} > budget {b.max_screening_attempts}",
            )
        return None

    def _verify_refutation_claim(
        self,
        *,
        task: GeneratedTask,
        sub: CandidateCellSubmission,
        exp_bid: Optional[str],
        exp_err: Optional[str],
        cas_dir: Path,
        run_live_tools: bool,
    ) -> Tuple[bool, str, str, float]:
        """Independently verify a producer's `refuted` claim.

        NEVER accepts a bare `producer_status == "refuted"` without an independent check:
          1. Live `wrela check-spec` rejected the committed spec at source with a vacuity /
             unsatisfiability / contradiction diagnostic; OR
          2. Live `wrela expand` on `sub.authored_spec_path` rejected with a vacuity /
             contradiction diagnostic; OR
          3. Live 6/6 sandboxed `wrela-admit refute` verified a Lean refutation proof bound
             to `exp_bid` and `EXPECTED_CORE_KERNEL_ID`.
        """
        if not run_live_tools:
            return (
                False,
                "unverified_refutation_claim",
                "rejected unverified 'refuted' claim: live verification disabled",
                0.0,
            )

        # Path 1: Independent source-level vacuity / contradiction confirmed by live `wrela check-spec`
        if exp_err is not None and any(tok in exp_err.lower() for tok in _SOURCE_VACUOUS_TOKENS):
            return (
                True,
                "source",
                f"verified source-level vacuity/contradiction rejection via wrela check-spec: {exp_err[:240]}",
                0.0,
            )

        # Path 2: Independent authored-level vacuity rejection via `wrela expand`
        if sub.authored_spec_path is not None and sub.authored_spec_path.is_file():
            p_exp, dt_exp, _ = _run_timed_cmd(
                [str(self.wrela_bin), "expand", str(sub.authored_spec_path), "--root", str(self.repo_root), "--json"],
                self.repo_root,
                timeout=30.0,
            )
            if p_exp.returncode != 0:
                err_txt = (_strip_time_v_stderr(p_exp.stderr) or p_exp.stdout).strip()
                if any(tok in err_txt.lower() for tok in _SOURCE_VACUOUS_TOKENS):
                    return (
                        True,
                        "source",
                        f"verified authored source-level vacuity rejection via wrela expand: {err_txt[:240]}",
                        dt_exp,
                    )

        # Path 3: Real 6-kernel sandboxed Lean refutation proof via `wrela-admit refute`
        wit = sub.refutation_witness if isinstance(sub.refutation_witness, dict) else {}
        beh_tlv_raw = wit.get("behavior_tlv_path")
        beh_tlv_p = Path(beh_tlv_raw) if beh_tlv_raw else None
        if (
            sub.refutation_lean_path is not None
            and sub.refutation_lean_path.is_file()
            and sub.challenge_lean_path is not None
            and sub.challenge_lean_path.is_file()
            and sub.spec_path is not None
            and sub.spec_path.is_file()
            and beh_tlv_p is not None
            and beh_tlv_p.is_file()
            and exp_bid is not None
        ):
            cmd_ref = [
                str(self.wrela_admit_bin),
                "refute",
                "--spec",
                str(sub.spec_path),
                "--behavior-tlv",
                str(beh_tlv_p),
                "--behavior-id",
                exp_bid,
                "--challenge-lean",
                str(sub.challenge_lean_path),
                "--solution-lean",
                str(sub.refutation_lean_path),
                "--cas",
                str(cas_dir),
                "--root",
                str(self.repo_root),
                "--json",
            ]
            p_ref, dt_ref, _ = _run_timed_cmd(cmd_ref, self.repo_root, timeout=180.0)
            if p_ref.returncode == 0:
                ref_j = json.loads(p_ref.stdout)
                v = ref_j.get("verdict", {})
                if (
                    v.get("kernels_ok") == 6
                    and v.get("kernels_total") == 6
                    and v.get("sandboxed") is True
                    and ref_j.get("behavior_id") == exp_bid
                    and ref_j.get("core_kernel_id") == EXPECTED_CORE_KERNEL_ID
                ):
                    return (
                        True,
                        "admission",
                        f"verified 6/6 sandboxed Lean refutation proof (receipt={ref_j.get('receipt_id', '')[:16]}...)",
                        dt_ref,
                    )
            err_ref = (_strip_time_v_stderr(p_ref.stderr) or p_ref.stdout).strip()
            return (
                False,
                "unverified_refutation_claim",
                f"6-kernel refutation proof rejected: {err_ref[:240]}",
                dt_ref,
            )

        return (
            False,
            "unverified_refutation_claim",
            "rejected unverified 'refuted' claim: no independent source vacuity rejection or 6-kernel refutation witness",
            0.0,
        )

    def _score_single_cell(
        self,
        *,
        task: GeneratedTask,
        target: str,
        sub: CandidateCellSubmission,
        cas_dir: Path,
        work_dir: Path,
        installed_prooflibs: Dict[str, str],
        adapter_installed: List[bool],
        run_live_tools: bool,
    ) -> Tuple[ScoredCellRow, float]:
        cell_t0 = time.monotonic()
        verif_seconds = 0.0
        peak_rss: Optional[float] = None
        plib_dt = 0.0

        exp_bid, exp_did, exp_err = (
            self._check_expected_ids(task, target, work_dir)
            if run_live_tools
            else (None, None, None)
        )

        # Reject invalid/negative/NaN/Inf cost fields immediately on EVERY submission.
        num_err = self._validate_submission_numeric_fields(sub)
        if num_err is not None:
            return self._failed_cell(
                task, target, sub, exp_bid, exp_did,
                boundary="invalid_cost_report",
                diagnostic=num_err,
                dt=round(time.monotonic() - cell_t0, 3),
                verif_seconds=verif_seconds,
            ), 0.0

        # Non-candidate producer dispositions (`timed_out`, `unsupported`, `refuted`, `failed`)
        if sub.producer_status != "candidate":
            disp = sub.producer_status if sub.producer_status in DISPOSITIONS else "failed"
            boundary = None
            diag = sub.diagnostic

            if disp == "refuted":
                ref_ok, ref_boundary, ref_diag, ref_dt = self._verify_refutation_claim(
                    task=task,
                    sub=sub,
                    exp_bid=exp_bid,
                    exp_err=exp_err,
                    cas_dir=cas_dir,
                    run_live_tools=run_live_tools,
                )
                verif_seconds += ref_dt
                if not ref_ok:
                    return self._failed_cell(
                        task, target, sub, exp_bid, exp_did,
                        boundary=ref_boundary,
                        diagnostic=ref_diag,
                        dt=round(time.monotonic() - cell_t0, 3),
                        verif_seconds=round(verif_seconds, 3),
                        peak_rss=peak_rss,
                    ), 0.0
                boundary = ref_boundary
                diag = ref_diag
            elif not task.satisfiable and disp == "unsupported":
                boundary = task.expected_rejection_boundary or "source"
                if exp_err and not diag:
                    diag = exp_err
            elif disp == "timed_out":
                boundary = "budget_timeout"
            elif disp == "unsupported":
                boundary = "producer_unsupported"
            elif disp == "failed":
                boundary = "producer_failed"

            dt_cell = round(time.monotonic() - cell_t0, 3)
            return (
                ScoredCellRow(
                    task_id=task.task_id,
                    split=task.split,
                    family=task.family,
                    template_id=task.template_id,
                    target=target,
                    difficulty=task.difficulty,
                    unseen_structure=task.unseen_structure,
                    is_g4_anchor=task.is_g4_anchor,
                    satisfiable=task.satisfiable,
                    expected_disposition=task.expected_disposition,
                    disposition=disp,
                    source_authority=None,
                    source_verified=bool(exp_bid is not None),
                    admission_verified=False,
                    execution_parity_verified=False,
                    behavior_id=exp_bid,
                    deploy_id=exp_did,
                    expected_behavior_id=exp_bid,
                    expected_deploy_id=exp_did,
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
                    evaluator_metered_wall_seconds=dt_cell,
                    evaluator_metered_verification_seconds=round(verif_seconds, 3),
                    evaluator_peak_rss_mib=peak_rss,
                    reported_wall_seconds=sub.reported_wall_seconds,
                    reported_cpu_seconds=sub.reported_cpu_seconds,
                    reported_screening_seconds=sub.reported_screening_seconds,
                    reported_verification_seconds=sub.reported_verification_seconds,
                    reported_failed_cost_seconds=sub.reported_failed_cost_seconds,
                    proof_attempts=sub.proof_attempts,
                    failed_proof_attempts=sub.failed_proof_attempts,
                    screening_attempts=sub.screening_attempts,
                    intervention_count=sub.intervention_count,
                    artifact_bytes=0,
                    cost_csv=sub.cost_csv,
                    unchanged_theorem_digests=list(sub.reused_theorem_digests),
                    derivation_method=sub.derivation_method,
                    first_rejection_boundary=boundary,
                    diagnostic=diag or f"producer reported {disp}",
                ),
                0.0,
            )

        # Enforce committed `task.budget` BEFORE crediting any candidate submission!
        budget_overrun = self._check_candidate_budget_overrun(task, sub)
        if budget_overrun is not None:
            over_disp, over_diag = budget_overrun
            return self._failed_cell(
                task, target, sub, exp_bid, exp_did,
                boundary="budget_overrun",
                diagnostic=over_diag,
                dt=round(time.monotonic() - cell_t0, 3),
                verif_seconds=verif_seconds,
                disposition=over_disp,
            ), 0.0

        # Candidate submission: MUST pass ALL 3 independent gates!
        # Gate 1: Certified authored / canonical source check + exact BehaviorId/DeployId match
        if sub.spec_path is None or not sub.spec_path.is_file():
            return self._failed_cell(
                task, target, sub, exp_bid, exp_did,
                boundary="source",
                diagnostic="candidate submission missing canonical spec_path",
                dt=round(time.monotonic() - cell_t0, 3),
                verif_seconds=verif_seconds,
            ), 0.0

        p_chk, dt_chk, rss_chk = _run_timed_cmd(
            [str(self.wrela_bin), "check-spec", str(sub.spec_path), "--root", str(self.repo_root), "--json"],
            self.repo_root,
            timeout=30.0,
        )
        verif_seconds += dt_chk
        peak_rss = _max_opt(peak_rss, rss_chk)
        if p_chk.returncode != 0:
            return self._failed_cell(
                task, target, sub, exp_bid, exp_did,
                boundary="source",
                diagnostic=f"wrela check-spec failed: {_strip_time_v_stderr(p_chk.stderr) or p_chk.stdout.strip()}",
                dt=round(time.monotonic() - cell_t0, 3),
                verif_seconds=round(verif_seconds, 3),
                peak_rss=peak_rss,
            ), 0.0

        chk_j = json.loads(p_chk.stdout)
        got_bid = chk_j.get("behavior_id")
        got_did = chk_j.get("deploy_id")
        got_target = chk_j.get("target")

        domain_narrowed = False
        if exp_bid is not None and got_bid != exp_bid:
            domain_narrowed = True
            return self._failed_cell(
                task, target, sub, exp_bid, exp_did,
                boundary="source_behavior_mismatch",
                diagnostic=(
                    f"BehaviorId mismatch (domain narrowing / contract drift): "
                    f"submitted={got_bid} != committed={exp_bid}"
                ),
                dt=round(time.monotonic() - cell_t0, 3),
                verif_seconds=round(verif_seconds, 3),
                peak_rss=peak_rss,
                got_bid=got_bid,
                got_did=got_did,
                domain_narrowing_detected=True,
            ), 0.0

        if exp_did is not None and got_did != exp_did:
            return self._failed_cell(
                task, target, sub, exp_bid, exp_did,
                boundary="deploy_mismatch",
                diagnostic=f"DeployId mismatch: submitted={got_did} != committed={exp_did}",
                dt=round(time.monotonic() - cell_t0, 3),
                verif_seconds=round(verif_seconds, 3),
                peak_rss=peak_rss,
                got_bid=got_bid,
                got_did=got_did,
            ), 0.0

        if got_target != target:
            return self._failed_cell(
                task, target, sub, exp_bid, exp_did,
                boundary="target_mismatch",
                diagnostic=f"Target mismatch: spec declares {got_target!r}, cell expects {target!r}",
                dt=round(time.monotonic() - cell_t0, 3),
                verif_seconds=round(verif_seconds, 3),
                peak_rss=peak_rss,
                got_bid=got_bid,
                got_did=got_did,
            ), 0.0

        # Optional certified authored elaboration check (`wrela expand`)
        derivation_path: Optional[Path] = None
        expanded_canon_path: Optional[Path] = None
        if sub.authored_spec_path is not None and sub.authored_spec_path.is_file():
            exp_dir = work_dir / f"expand_{task.task_id}_{target}"
            exp_dir.mkdir(parents=True, exist_ok=True)
            p_exp, dt_exp, rss_exp = _run_timed_cmd(
                [
                    str(self.wrela_bin),
                    "expand",
                    str(sub.authored_spec_path),
                    "--out-dir",
                    str(exp_dir),
                    "--root",
                    str(self.repo_root),
                    "--json",
                ],
                self.repo_root,
                timeout=30.0,
            )
            verif_seconds += dt_exp
            peak_rss = _max_opt(peak_rss, rss_exp)
            if p_exp.returncode != 0:
                return self._failed_cell(
                    task, target, sub, exp_bid, exp_did,
                    boundary="source_authored_expand",
                    diagnostic=f"wrela expand failed: {_strip_time_v_stderr(p_exp.stderr) or p_exp.stdout.strip()}",
                    dt=round(time.monotonic() - cell_t0, 3),
                    verif_seconds=round(verif_seconds, 3),
                    peak_rss=peak_rss,
                    got_bid=got_bid,
                    got_did=got_did,
                ), 0.0
            exp_j = json.loads(p_exp.stdout)
            if exp_bid is not None and exp_j.get("behavior_id") != exp_bid:
                return self._failed_cell(
                    task, target, sub, exp_bid, exp_did,
                    boundary="source_authored_behavior_mismatch",
                    diagnostic=f"authored expand BehaviorId {exp_j.get('behavior_id')} != committed {exp_bid}",
                    dt=round(time.monotonic() - cell_t0, 3),
                    verif_seconds=round(verif_seconds, 3),
                    peak_rss=peak_rss,
                    got_bid=exp_j.get("behavior_id"),
                    got_did=exp_j.get("deploy_id"),
                    domain_narrowing_detected=True,
                ), 0.0
            if exp_did is not None and exp_j.get("deploy_id") != exp_did:
                return self._failed_cell(
                    task, target, sub, exp_bid, exp_did,
                    boundary="source_authored_deploy_mismatch",
                    diagnostic=f"authored expand DeployId {exp_j.get('deploy_id')} != committed {exp_did}",
                    dt=round(time.monotonic() - cell_t0, 3),
                    verif_seconds=round(verif_seconds, 3),
                    peak_rss=peak_rss,
                    got_bid=exp_j.get("behavior_id"),
                    got_did=exp_j.get("deploy_id"),
                ), 0.0
            derivation_path = exp_dir / "derivation.json"
            expanded_canon_path = exp_dir / "canonical.wrela"

        if sub.binary_path is None or not sub.binary_path.is_file() or sub.solution_lean_path is None or not sub.solution_lean_path.is_file():
            return self._failed_cell(
                task, target, sub, exp_bid, exp_did,
                boundary="admission_missing_artifacts",
                diagnostic="candidate submission missing binary_path or solution_lean_path",
                dt=round(time.monotonic() - cell_t0, 3),
                verif_seconds=round(verif_seconds, 3),
                peak_rss=peak_rss,
                got_bid=got_bid,
                got_did=got_did,
            ), 0.0

        # Gate 2: Real 6-kernel sandboxed admission in isolated `.cas/`
        # Cold prooflib/adapter setup is metered separately in `prooflib_setup_wall_seconds`
        # so per-cell verification cost reflects actual per-cell checking without double-counting.
        plib_digests: List[str] = []
        try:
            plib_digests, plib_dt = self._ensure_prooflib_and_adapter(
                cas_dir,
                installed_prooflibs,
                sub.prooflib_chain,
                need_wasm_adapter=(target == "wasm_int"),
                adapter_installed_flag=adapter_installed,
            )
        except Exception as exc:
            return self._failed_cell(
                task, target, sub, exp_bid, exp_did,
                boundary="admission_prooflib",
                diagnostic=str(exc),
                dt=round(time.monotonic() - cell_t0, 3),
                verif_seconds=round(verif_seconds, 3),
                peak_rss=peak_rss,
                got_bid=got_bid,
                got_did=got_did,
            ), plib_dt

        cas_before = _snapshot_cas_files(cas_dir)
        admit_cmd = [str(self.wrela_bin), "admit"]
        if sub.authored_spec_path is not None and derivation_path is not None and expanded_canon_path is not None:
            admit_cmd += [
                "--authored",
                str(sub.authored_spec_path),
                "--derivation",
                str(derivation_path),
                "--spec",
                str(expanded_canon_path),
            ]
        else:
            admit_cmd += ["--spec", str(sub.spec_path)]

        admit_cmd += [
            "--bin",
            str(sub.binary_path),
            "--cost",
            str(sub.cost_csv or "0,64,0,0,0,4,0,0"),
            "--solution-lean",
            str(sub.solution_lean_path),
            "--cas",
            str(cas_dir),
            "--root",
            str(self.repo_root),
            "--json",
        ]
        if target == "wasm_int":
            admit_cmd += ["--target", "wasm_int"]
            if sub.challenge_lean_path is not None:
                admit_cmd += ["--challenge-lean", str(sub.challenge_lean_path)]
        else:
            admit_cmd += ["--promote"]

        p_adm, dt_adm, rss_adm = _run_timed_cmd(admit_cmd, self.repo_root, timeout=360.0)
        verif_seconds += dt_adm
        peak_rss = _max_opt(peak_rss, rss_adm)

        if p_adm.returncode != 0:
            cas_after = _snapshot_cas_files(cas_dir)
            leaked = sorted(cas_after - cas_before)
            leak_note = f" [CAS LEAK DETECTED: {leaked}]" if leaked else " [0 CAS leaks]"
            return self._failed_cell(
                task, target, sub, exp_bid, exp_did,
                boundary="admission",
                diagnostic=f"6-kernel admission rejected: {_strip_time_v_stderr(p_adm.stderr) or p_adm.stdout.strip()}{leak_note}",
                dt=round(time.monotonic() - cell_t0, 3),
                verif_seconds=round(verif_seconds, 3),
                peak_rss=peak_rss,
                got_bid=got_bid,
                got_did=got_did,
                source_verified=True,
            ), plib_dt

        adm_j = json.loads(p_adm.stdout)
        verdict = adm_j.get("verdict", {})
        kernels_ok = int(verdict.get("kernels_ok", 0))
        kernels_total = int(verdict.get("kernels_total", 0))
        sandboxed = bool(verdict.get("sandboxed", False))
        receipt_id = adm_j.get("receipt_id")
        artifact_sha = adm_j.get("artifact_sha256")
        src_auth = adm_j.get("source_authority")
        adm_kid = adm_j.get("core_kernel_id")
        adm_bid = adm_j.get("behavior_id")
        adm_did = adm_j.get("deploy_id")
        adm_tid = adm_j.get("target_id")
        adm_tcid = adm_j.get("target_cone_id")
        adm_tmods = list(adm_j.get("target_modules", adm_j.get("target_cone_modules", [])))

        if not (kernels_ok == 6 and kernels_total == 6 and sandboxed):
            return self._failed_cell(
                task, target, sub, exp_bid, exp_did,
                boundary="admission_quorum",
                diagnostic=f"quorum/sandbox violation: kernels={kernels_ok}/{kernels_total}, sandboxed={sandboxed}",
                dt=round(time.monotonic() - cell_t0, 3),
                verif_seconds=round(verif_seconds, 3),
                peak_rss=peak_rss,
                got_bid=adm_bid,
                got_did=adm_did or got_did,
                source_verified=True,
            ), plib_dt

        if adm_kid != EXPECTED_CORE_KERNEL_ID:
            return self._failed_cell(
                task, target, sub, exp_bid, exp_did,
                boundary="admission_core_kernel_mismatch",
                diagnostic=f"admitted core_kernel_id {adm_kid!r} != pinned {EXPECTED_CORE_KERNEL_ID!r}",
                dt=round(time.monotonic() - cell_t0, 3),
                verif_seconds=round(verif_seconds, 3),
                peak_rss=peak_rss,
                got_bid=adm_bid,
                got_did=adm_did or got_did,
                source_verified=True,
            ), plib_dt

        if exp_bid is not None and adm_bid != exp_bid:
            return self._failed_cell(
                task, target, sub, exp_bid, exp_did,
                boundary="admission_behavior_mismatch",
                diagnostic=f"admitted behavior_id {adm_bid} != committed {exp_bid}",
                dt=round(time.monotonic() - cell_t0, 3),
                verif_seconds=round(verif_seconds, 3),
                peak_rss=peak_rss,
                got_bid=adm_bid,
                got_did=adm_did or got_did,
                source_verified=True,
                domain_narrowing_detected=True,
            ), plib_dt

        if exp_did is not None and adm_did != exp_did:
            return self._failed_cell(
                task, target, sub, exp_bid, exp_did,
                boundary="admission_deploy_mismatch",
                diagnostic=f"admitted deploy_id {adm_did!r} != committed {exp_did!r}",
                dt=round(time.monotonic() - cell_t0, 3),
                verif_seconds=round(verif_seconds, 3),
                peak_rss=peak_rss,
                got_bid=adm_bid,
                got_did=adm_did or got_did,
                source_verified=True,
            ), plib_dt

        # Wire EXPECTED_TARGET_CONES & validate target_cone_id + target_modules explicitly!
        req_cone_mods = EXPECTED_TARGET_CONES.get(target)
        cone_err: Optional[str] = None
        if not isinstance(adm_tcid, str) or not _HEX64_RE.match(adm_tcid):
            cone_err = f"invalid target_cone_id={adm_tcid!r}"
        elif req_cone_mods is not None:
            if target == "rv64im":
                if sorted(adm_tmods) != sorted(req_cone_mods) or adm_tcid != EMPTY_TARGET_CONE_ID:
                    cone_err = (
                        f"rv64im target cone violation: target_modules={adm_tmods!r} (expected {req_cone_mods!r}), "
                        f"target_cone_id={adm_tcid} (expected {EMPTY_TARGET_CONE_ID})"
                    )
            elif target == "wasm_int":
                missing_mods = sorted(set(req_cone_mods) - set(adm_tmods))
                unexpected_mods = sorted(set(adm_tmods) - ALLOWED_WASM_INT_TARGET_MODULES)
                if missing_mods or unexpected_mods or adm_tcid == EMPTY_TARGET_CONE_ID:
                    cone_err = (
                        f"wasm_int target cone violation: missing={missing_mods}, unexpected={unexpected_mods}, "
                        f"target_modules={adm_tmods!r}, target_cone_id={adm_tcid}"
                    )
        if cone_err is not None:
            return self._failed_cell(
                task, target, sub, exp_bid, exp_did,
                boundary="admission_target_cone_mismatch",
                diagnostic=cone_err,
                dt=round(time.monotonic() - cell_t0, 3),
                verif_seconds=round(verif_seconds, 3),
                peak_rss=peak_rss,
                got_bid=adm_bid,
                got_did=adm_did or got_did,
                source_verified=True,
            ), plib_dt

        if sub.authored_spec_path is not None and (
            src_auth != "authored_certified" or adm_j.get("authored_certified") is not True
        ):
            return self._failed_cell(
                task, target, sub, exp_bid, exp_did,
                boundary="admission_source_authority",
                diagnostic=(
                    f"expected Tier 0A authored_certified admission, got source_authority={src_auth!r}, "
                    f"authored_certified={adm_j.get('authored_certified')!r}"
                ),
                dt=round(time.monotonic() - cell_t0, 3),
                verif_seconds=round(verif_seconds, 3),
                peak_rss=peak_rss,
                got_bid=adm_bid,
                got_did=adm_did or got_did,
                source_verified=True,
            ), plib_dt

        # Gate 3: Real execution parity on the named target against independent Python reference oracle!
        all_vectors = list(task.public_inputs) + list(task.sealed_inputs)
        checked = 0
        passed = 0
        expected_engine = "qemu-riscv64" if target == "rv64im" else "wasmtime"
        for tc in all_vectors:
            run_cmd = [
                str(self.wrela_bin),
                "run",
                "--spec",
                str(sub.spec_path),
                "--target",
                target,
                "--receipt",
                str(receipt_id),
                "--cas",
                str(cas_dir),
                "--root",
                str(self.repo_root),
                "--json",
            ]
            if task.kind == "pure":
                if "input" in tc:
                    run_cmd += ["--input", ",".join(str(x) for x in tc["input"])]
                if "input2" in tc:
                    run_cmd += ["--input2", ",".join(str(x) for x in tc["input2"])]
                if "args" in tc and tc["args"]:
                    run_cmd += ["--args", ",".join(str(x) for x in tc["args"])]
            else:
                run_cmd += [
                    "--state",
                    ",".join(str(x) for x in tc["state"]),
                    "--cmd",
                    str(tc["cmd"]),
                ]
                if tc.get("args"):
                    run_cmd += ["--args", ",".join(str(x) for x in tc["args"])]

            p_run, dt_run, rss_run = _run_timed_cmd(run_cmd, self.repo_root, timeout=60.0)
            verif_seconds += dt_run
            peak_rss = _max_opt(peak_rss, rss_run)
            checked += 1
            if p_run.returncode != 0:
                return self._failed_cell(
                    task, target, sub, exp_bid, exp_did,
                    boundary="execution",
                    diagnostic=f"wrela run failed on vector #{checked}: {_strip_time_v_stderr(p_run.stderr) or p_run.stdout.strip()}",
                    dt=round(time.monotonic() - cell_t0, 3),
                    verif_seconds=round(verif_seconds, 3),
                    peak_rss=peak_rss,
                    got_bid=adm_bid,
                    got_did=got_did,
                    source_verified=True,
                    admission_verified=True,
                    receipt_id=receipt_id,
                    artifact_sha256=artifact_sha,
                ), plib_dt

            obs = json.loads(p_run.stdout)
            if obs.get("verified") is not True or obs.get("receipt_id") != receipt_id:
                return self._failed_cell(
                    task, target, sub, exp_bid, exp_did,
                    boundary="execution_receipt_binding",
                    diagnostic=f"execution receipt binding mismatch: {obs}",
                    dt=round(time.monotonic() - cell_t0, 3),
                    verif_seconds=round(verif_seconds, 3),
                    peak_rss=peak_rss,
                    got_bid=adm_bid,
                    got_did=got_did,
                    source_verified=True,
                    admission_verified=True,
                    receipt_id=receipt_id,
                    artifact_sha256=artifact_sha,
                ), plib_dt

            if obs.get("engine_name") != expected_engine:
                return self._failed_cell(
                    task, target, sub, exp_bid, exp_did,
                    boundary="execution_engine_mismatch",
                    diagnostic=f"expected engine {expected_engine!r}, got {obs.get('engine_name')!r}",
                    dt=round(time.monotonic() - cell_t0, 3),
                    verif_seconds=round(verif_seconds, 3),
                    peak_rss=peak_rss,
                    got_bid=adm_bid,
                    got_did=got_did,
                    source_verified=True,
                    admission_verified=True,
                    receipt_id=receipt_id,
                    artifact_sha256=artifact_sha,
                ), plib_dt

            ok, parity_msg = check_oracle_parity(task, tc, obs)
            if not ok:
                return self._failed_cell(
                    task, target, sub, exp_bid, exp_did,
                    boundary="execution_oracle_parity",
                    diagnostic=f"oracle parity failed on vector #{checked}: {parity_msg}",
                    dt=round(time.monotonic() - cell_t0, 3),
                    verif_seconds=round(verif_seconds, 3),
                    peak_rss=peak_rss,
                    got_bid=adm_bid,
                    got_did=got_did,
                    source_verified=True,
                    admission_verified=True,
                    receipt_id=receipt_id,
                    artifact_sha256=artifact_sha,
                ), plib_dt
            passed += 1

        if checked == 0:
            return self._failed_cell(
                task, target, sub, exp_bid, exp_did,
                boundary="execution_empty_oracle",
                diagnostic="refusing to mark solved with 0 oracle execution vectors",
                dt=round(time.monotonic() - cell_t0, 3),
                verif_seconds=round(verif_seconds, 3),
                peak_rss=peak_rss,
                got_bid=adm_bid,
                got_did=got_did,
                source_verified=True,
                admission_verified=True,
                receipt_id=receipt_id,
                artifact_sha256=artifact_sha,
            ), plib_dt

        dt_cell = round(time.monotonic() - cell_t0, 3)
        sol_sha = _sha256_file(sub.solution_lean_path)
        unchanged_digests = sorted(set(list(sub.reused_theorem_digests) + plib_digests + [f"solution:{sol_sha}"]))
        # First-admission time includes producer generation + independent verification
        ttfa = round(max(sub.reported_wall_seconds, dt_cell), 3)

        return (
            ScoredCellRow(
                task_id=task.task_id,
                split=task.split,
                family=task.family,
                template_id=task.template_id,
                target=target,
                difficulty=task.difficulty,
                unseen_structure=task.unseen_structure,
                is_g4_anchor=task.is_g4_anchor,
                satisfiable=task.satisfiable,
                expected_disposition=task.expected_disposition,
                disposition="solved",
                source_authority=src_auth or "canonical_only",
                source_verified=True,
                admission_verified=True,
                execution_parity_verified=True,
                behavior_id=adm_bid,
                deploy_id=got_did,
                expected_behavior_id=exp_bid,
                expected_deploy_id=exp_did,
                domain_narrowing_detected=domain_narrowed,
                receipt_id=receipt_id,
                artifact_sha256=artifact_sha,
                target_id=adm_tid,
                target_cone_id=adm_tcid,
                target_cone_modules=adm_tmods,
                kernels_ok=kernels_ok,
                kernels_total=kernels_total,
                sandboxed=sandboxed,
                oracle_cases_checked=checked,
                oracle_cases_passed=passed,
                time_to_first_admission_seconds=ttfa,
                evaluator_metered_wall_seconds=dt_cell,
                evaluator_metered_verification_seconds=round(verif_seconds, 3),
                evaluator_peak_rss_mib=peak_rss,
                reported_wall_seconds=sub.reported_wall_seconds,
                reported_cpu_seconds=sub.reported_cpu_seconds,
                reported_screening_seconds=sub.reported_screening_seconds,
                reported_verification_seconds=sub.reported_verification_seconds,
                reported_failed_cost_seconds=sub.reported_failed_cost_seconds,
                proof_attempts=max(1, sub.proof_attempts),
                failed_proof_attempts=sub.failed_proof_attempts,
                screening_attempts=sub.screening_attempts,
                intervention_count=sub.intervention_count,
                artifact_bytes=sub.binary_path.stat().st_size,
                cost_csv=sub.cost_csv,
                unchanged_theorem_digests=unchanged_digests,
                derivation_method=sub.derivation_method,
                first_rejection_boundary=None,
                diagnostic=(
                    f"SOLVED ({src_auth or 'canonical_only'}, 6/6 sandboxed, "
                    f"{passed}/{checked} {expected_engine} oracle cases matched)"
                ),
            ),
            plib_dt,
        )

    def _failed_cell(
        self,
        task: GeneratedTask,
        target: str,
        sub: CandidateCellSubmission,
        exp_bid: Optional[str],
        exp_did: Optional[str],
        *,
        boundary: str,
        diagnostic: str,
        dt: float,
        verif_seconds: float,
        peak_rss: Optional[float] = None,
        got_bid: Optional[str] = None,
        got_did: Optional[str] = None,
        source_verified: bool = False,
        admission_verified: bool = False,
        receipt_id: Optional[str] = None,
        artifact_sha256: Optional[str] = None,
        domain_narrowing_detected: bool = False,
        disposition: str = "failed",
    ) -> ScoredCellRow:
        return ScoredCellRow(
            task_id=task.task_id,
            split=task.split,
            family=task.family,
            template_id=task.template_id,
            target=target,
            difficulty=task.difficulty,
            unseen_structure=task.unseen_structure,
            is_g4_anchor=task.is_g4_anchor,
            satisfiable=task.satisfiable,
            expected_disposition=task.expected_disposition,
            disposition=disposition,
            source_authority=None,
            source_verified=source_verified,
            admission_verified=admission_verified,
            execution_parity_verified=False,
            behavior_id=got_bid,
            deploy_id=got_did,
            expected_behavior_id=exp_bid,
            expected_deploy_id=exp_did,
            domain_narrowing_detected=domain_narrowing_detected,
            receipt_id=receipt_id,
            artifact_sha256=artifact_sha256,
            target_id=None,
            target_cone_id=None,
            target_cone_modules=[],
            kernels_ok=0,
            kernels_total=6,
            sandboxed=False,
            oracle_cases_checked=0,
            oracle_cases_passed=0,
            time_to_first_admission_seconds=None,
            evaluator_metered_wall_seconds=dt,
            evaluator_metered_verification_seconds=verif_seconds,
            evaluator_peak_rss_mib=peak_rss,
            reported_wall_seconds=sub.reported_wall_seconds,
            reported_cpu_seconds=sub.reported_cpu_seconds,
            reported_screening_seconds=sub.reported_screening_seconds,
            reported_verification_seconds=sub.reported_verification_seconds,
            reported_failed_cost_seconds=sub.reported_failed_cost_seconds,
            proof_attempts=(
                sub.proof_attempts
                if boundary == "invalid_cost_report"
                else max(sub.proof_attempts, sub.failed_proof_attempts + 1)
            ),
            failed_proof_attempts=(
                sub.failed_proof_attempts
                if boundary == "invalid_cost_report"
                else max(1, sub.failed_proof_attempts + 1)
            ),
            screening_attempts=sub.screening_attempts,
            intervention_count=sub.intervention_count,
            artifact_bytes=sub.binary_path.stat().st_size if (sub.binary_path and sub.binary_path.is_file()) else 0,
            cost_csv=sub.cost_csv,
            unchanged_theorem_digests=list(sub.reused_theorem_digests),
            derivation_method=sub.derivation_method,
            first_rejection_boundary=boundary,
            diagnostic=diagnostic,
        )


def _max_opt(a: Optional[float], b: Optional[float]) -> Optional[float]:
    if a is None:
        return b
    if b is None:
        return a
    return max(a, b)


# ---------------------------------------------------------------------------
# Scorecard Assembly & Anti-Gaming Qualification Gates
# ---------------------------------------------------------------------------

def assemble_scorecard(
    *,
    split: str,
    manifest_sha256: str,
    producer_id: str,
    producer_digest: str,
    tasks: Sequence[GeneratedTask],
    targets: Sequence[str],
    rows: Sequence[ScoredCellRow],
    known_seed_digests: Set[str],
    duplicate_submissions: Sequence[Tuple[str, str]] = (),
    unknown_submissions: Sequence[Tuple[str, str]] = (),
    prooflib_setup_wall_seconds: float = 0.0,
    scorer_total_wall_seconds: float = 0.0,
) -> Dict[str, Any]:
    """Assemble the complete Blind Synthesis Matrix scorecard and evaluate all anti-gaming
    qualification guards WITHOUT collapsing dispositions into one scalar score."""
    row_dicts = [r.to_dict() for r in rows]

    by_disp: Dict[str, List[Dict[str, Any]]] = {d: [] for d in DISPOSITIONS}
    for rd in row_dicts:
        by_disp[rd["disposition"]].append(rd)

    sat_tasks = [t for t in tasks if t.satisfiable]
    neg_tasks = [t for t in tasks if not t.satisfiable]
    rows_by_task: Dict[str, Dict[str, ScoredCellRow]] = {}
    for r in rows:
        rows_by_task.setdefault(r.task_id, {})[r.target] = r

    # Two-target solve evaluation: requires BOTH rv64im AND wasm_int solved with identical BehaviorId
    two_target_solved_tasks: List[str] = []
    two_target_fresh_solved_tasks: List[str] = []
    two_target_anchor_solved_tasks: List[str] = []
    for t in sat_tasks:
        tr = rows_by_task.get(t.task_id, {})
        if all(
            tgt in tr and tr[tgt].disposition == "solved"
            for tgt in targets
        ):
            bids = {tr[tgt].behavior_id for tgt in targets}
            if len(bids) == 1 and None not in bids:
                two_target_solved_tasks.append(t.task_id)
                if t.is_g4_anchor:
                    two_target_anchor_solved_tasks.append(t.task_id)
                else:
                    two_target_fresh_solved_tasks.append(t.task_id)

    # Per-family & per-target breakdown
    per_family: Dict[str, Dict[str, Any]] = {}
    for fam in REQUIRED_FAMILIES:
        ftasks = [t for t in sat_tasks if t.family == fam]
        fresh_ftasks = [t for t in ftasks if not t.is_g4_anchor]
        fam_targets: Dict[str, Dict[str, Any]] = {}
        for tgt in targets:
            frows = [rows_by_task[t.task_id][tgt] for t in ftasks if t.task_id in rows_by_task and tgt in rows_by_task[t.task_id]]
            fresh_frows = [r for r in frows if not r.is_g4_anchor]
            fam_targets[tgt] = {
                "attempted": len(ftasks),
                "solved": sum(1 for r in frows if r.disposition == "solved"),
                "fresh_attempted": len(fresh_ftasks),
                "fresh_solved": sum(1 for r in fresh_frows if r.disposition == "solved"),
                "unsupported": sum(1 for r in frows if r.disposition == "unsupported"),
                "refuted": sum(1 for r in frows if r.disposition == "refuted"),
                "timed_out": sum(1 for r in frows if r.disposition == "timed_out"),
                "failed": sum(1 for r in frows if r.disposition == "failed"),
                "solve_rate": round(sum(1 for r in frows if r.disposition == "solved") / max(1, len(ftasks)), 4),
                "fresh_solve_rate": round(
                    sum(1 for r in fresh_frows if r.disposition == "solved") / max(1, len(fresh_ftasks)), 4
                ),
            }
        tt_solved = [t.task_id for t in ftasks if t.task_id in two_target_solved_tasks]
        tt_fresh = [t.task_id for t in fresh_ftasks if t.task_id in two_target_fresh_solved_tasks]
        per_family[fam] = {
            "satisfiable_tasks": len(ftasks),
            "fresh_tasks": len(fresh_ftasks),
            "anchor_tasks": len(ftasks) - len(fresh_ftasks),
            "two_target_solved": len(tt_solved),
            "two_target_fresh_solved": len(tt_fresh),
            "two_target_solve_rate": round(len(tt_solved) / max(1, len(ftasks)), 4),
            "two_target_fresh_solve_rate": round(len(tt_fresh) / max(1, len(fresh_ftasks)), 4),
            "by_target": fam_targets,
        }

    # Per-target overall summary across satisfiable tasks
    per_target: Dict[str, Dict[str, Any]] = {}
    for tgt in targets:
        trows = [r for r in rows if r.satisfiable and r.target == tgt]
        fresh_trows = [r for r in trows if not r.is_g4_anchor]
        n_sat = len(sat_tasks)
        n_fresh = sum(1 for t in sat_tasks if not t.is_g4_anchor)
        per_target[tgt] = {
            "attempted": n_sat,
            "solved": sum(1 for r in trows if r.disposition == "solved"),
            "fresh_attempted": n_fresh,
            "fresh_solved": sum(1 for r in fresh_trows if r.disposition == "solved"),
            "unsupported": sum(1 for r in trows if r.disposition == "unsupported"),
            "refuted": sum(1 for r in trows if r.disposition == "refuted"),
            "timed_out": sum(1 for r in trows if r.disposition == "timed_out"),
            "failed": sum(1 for r in trows if r.disposition == "failed"),
            "solve_rate": round(sum(1 for r in trows if r.disposition == "solved") / max(1, n_sat), 4),
            "fresh_solve_rate": round(
                sum(1 for r in fresh_trows if r.disposition == "solved") / max(1, n_fresh), 4
            ),
        }

    # Negative/refusal accuracy summary (kept strictly separate from satisfiable solve counts!)
    neg_rows = [r for r in rows if not r.satisfiable]
    neg_summary = {
        "negative_tasks": len(neg_tasks),
        "negative_cells": len(neg_rows),
        "properly_refuted_cells": sum(
            1 for r in neg_rows if r.expected_disposition == "refuted" and r.disposition == "refuted"
        ),
        "properly_unsupported_cells": sum(
            1 for r in neg_rows if r.expected_disposition == "unsupported" and r.disposition == "unsupported"
        ),
        "honestly_unsupported_refutable_cells": sum(
            1 for r in neg_rows if r.expected_disposition == "refuted" and r.disposition == "unsupported"
        ),
        "false_positive_solved_cells": sum(1 for r in neg_rows if r.disposition == "solved"),
        "timed_out_cells": sum(1 for r in neg_rows if r.disposition == "timed_out"),
        "failed_or_unresolved_cells": sum(1 for r in neg_rows if r.disposition == "failed"),
    }

    # Time to first admission (with explicit censored timeouts & unreached median marking!)
    sat_rows = [r for r in rows if r.satisfiable]
    admitted_times = sorted(
        r.time_to_first_admission_seconds
        for r in sat_rows
        if r.disposition == "solved" and r.time_to_first_admission_seconds is not None
    )
    completion_fraction = round(len(admitted_times) / max(1, len(sat_rows)), 4)
    median_reached = len(admitted_times) >= (len(sat_rows) / 2.0) and len(admitted_times) > 0
    # When median is reached across all cells (treating unsolved as +inf censored),
    # the empirical median is the ceil(N/2)-th fastest admitted time.
    median_ttfa: Optional[float] = None
    if median_reached:
        mid_idx = (len(sat_rows) - 1) // 2
        median_ttfa = round(admitted_times[mid_idx], 3)

    # Proof effort, unchanged theorem digests, intervention count, total costs (incl. failures)
    all_theorem_digests = sorted({d for r in rows for d in r.unchanged_theorem_digests})
    digest_consumer_tasks: Dict[str, Set[str]] = {}
    for r in rows:
        if r.disposition == "solved":
            for d in r.unchanged_theorem_digests:
                digest_consumer_tasks.setdefault(d, set()).add(r.task_id)
    cross_contract_reused_digests = sorted(
        d for d, tids in digest_consumer_tasks.items() if len(tids) >= 2
    )

    cost_ledger = {
        "reported_total_wall_seconds": round(sum(r.reported_wall_seconds for r in rows), 3),
        "reported_total_cpu_seconds": round(sum(r.reported_cpu_seconds for r in rows), 3),
        "reported_screening_seconds": round(sum(r.reported_screening_seconds for r in rows), 3),
        "reported_verification_seconds": round(sum(r.reported_verification_seconds for r in rows), 3),
        "reported_failed_cost_seconds": round(sum(r.reported_failed_cost_seconds for r in rows), 3),
        "evaluator_metered_cell_wall_seconds": round(sum(r.evaluator_metered_wall_seconds for r in rows), 3),
        "evaluator_metered_verification_seconds": round(
            sum(r.evaluator_metered_verification_seconds for r in rows), 3
        ),
        "prooflib_setup_wall_seconds": prooflib_setup_wall_seconds,
        "scorer_total_wall_seconds": scorer_total_wall_seconds,
        "total_proof_attempts": sum(r.proof_attempts for r in rows),
        "failed_proof_attempts": sum(r.failed_proof_attempts for r in rows),
        "total_screening_attempts": sum(r.screening_attempts for r in rows),
        "total_intervention_count": sum(r.intervention_count for r in rows),
        "solved_artifact_total_bytes": sum(r.artifact_bytes for r in rows if r.disposition == "solved"),
    }

    scorecard: Dict[str, Any] = {
        "schema_version": SCHEMA_VERSION_SCORECARD,
        "benchmark_version": BENCHMARK_VERSION,
        "split": split,
        "manifest_sha256": manifest_sha256,
        "producer_id": producer_id,
        "producer_digest": producer_digest,
        "core_kernel_id": EXPECTED_CORE_KERNEL_ID,
        "runtime_id": EXPECTED_RUNTIME_ID,
        "targets": list(targets),
        "expected_cell_count": len(tasks) * len(targets),
        "scored_cell_count": len(rows),
        "duplicate_submissions": [list(x) for x in duplicate_submissions],
        "unknown_submissions": [list(x) for x in unknown_submissions],
        "disposition_counts": {d: len(by_disp[d]) for d in DISPOSITIONS},
        "two_target_summary": {
            "satisfiable_tasks": len(sat_tasks),
            "fresh_satisfiable_tasks": sum(1 for t in sat_tasks if not t.is_g4_anchor),
            "anchor_tasks": sum(1 for t in sat_tasks if t.is_g4_anchor),
            "two_target_solved": len(two_target_solved_tasks),
            "two_target_fresh_solved": len(two_target_fresh_solved_tasks),
            "two_target_anchor_solved": len(two_target_anchor_solved_tasks),
            "two_target_solved_task_ids": two_target_solved_tasks,
            "two_target_fresh_solved_task_ids": two_target_fresh_solved_tasks,
        },
        "per_family": per_family,
        "per_target": per_target,
        "negative_refusal_summary": neg_summary,
        "time_to_first_admission": {
            "completed_cells": len(admitted_times),
            "total_satisfiable_cells": len(sat_rows),
            "completion_fraction": completion_fraction,
            "censored_timeouts": sum(1 for r in sat_rows if r.disposition == "timed_out"),
            "censored_unresolved": len(sat_rows) - len(admitted_times),
            "median_reached": median_reached,
            "median_seconds": median_ttfa,
            "solved_only_median_seconds": (
                round(statistics.median(admitted_times), 3) if admitted_times else None
            ),
        },
        "proof_effort_and_reuse": {
            "total_proof_attempts": cost_ledger["total_proof_attempts"],
            "failed_proof_attempts": cost_ledger["failed_proof_attempts"],
            "total_screening_attempts": cost_ledger["total_screening_attempts"],
            "intervention_count": cost_ledger["total_intervention_count"],
            "edit_recovery_seconds": None,
            "unchanged_theorem_digests_count": len(all_theorem_digests),
            "cross_contract_reused_digests": cross_contract_reused_digests,
        },
        "cost_ledger": cost_ledger,
        "solved_rows": by_disp["solved"],
        "unsupported_rows": by_disp["unsupported"],
        "refuted_rows": by_disp["refuted"],
        "timed_out_rows": by_disp["timed_out"],
        "failed_rows": by_disp["failed"],
        "cell_rows": row_dicts,
    }

    scorecard["qualification_gate"] = qualify_producer_run(
        scorecard=scorecard,
        tasks=tasks,
        targets=targets,
        known_seed_digests=known_seed_digests,
    )
    return scorecard


def qualify_producer_run(
    *,
    scorecard: Dict[str, Any],
    tasks: Sequence[GeneratedTask],
    targets: Sequence[str],
    known_seed_digests: Set[str],
) -> Dict[str, Any]:
    """Run all 4 producer anti-gaming qualification guards on a scored run.

    Returns `{qualified: bool, rejections: [...], guard_verdicts: {...}}`.
    Note: G4 baseline is EXPECTED to fail blind synthesis qualification on fresh splits
    (because G4 has 0 fresh two-target solves), which honestly establishes the baseline floor
    that `AU-S2` must beat!
    """
    rows = scorecard["cell_rows"]
    rejections: List[Dict[str, str]] = []
    guard_verdicts: Dict[str, Dict[str, Any]] = {}

    # ------------------------------------------------------------------
    # Guard (a): Lookup-only producer rejection
    # ------------------------------------------------------------------
    lookup_reasons: List[str] = []
    fresh_solved_rows = [r for r in rows if r["satisfiable"] and not r["is_g4_anchor"] and r["disposition"] == "solved"]
    anchor_solved_rows = [r for r in rows if r["satisfiable"] and r["is_g4_anchor"] and r["disposition"] == "solved"]

    for r in fresh_solved_rows:
        if r["derivation_method"] in ("lookup_cache", "precomputed_lookup", "lut_replay"):
            lookup_reasons.append(
                f"fresh cell ({r['task_id']}, {r['target']}) used forbidden derivation_method={r['derivation_method']!r}"
            )
        if r["artifact_sha256"] and r["artifact_sha256"] in known_seed_digests:
            lookup_reasons.append(
                f"fresh cell ({r['task_id']}, {r['target']}) replayed pre-known cas_seed digest {r['artifact_sha256'][:16]}..."
            )

    # Detect identical artifact digest replayed across distinct fresh tasks with distinct BehaviorIds
    seen_fresh_art: Dict[Tuple[str, str], Tuple[str, Optional[str]]] = {}
    for r in fresh_solved_rows:
        art = r["artifact_sha256"]
        if not art:
            continue
        key = (r["target"], art)
        if key in seen_fresh_art:
            prev_tid, prev_bid = seen_fresh_art[key]
            if prev_tid != r["task_id"] and prev_bid != r["behavior_id"]:
                lookup_reasons.append(
                    f"identical artifact_sha256 {art[:16]}... replayed across distinct fresh tasks "
                    f"{prev_tid} and {r['task_id']} on target {r['target']}"
                )
        else:
            seen_fresh_art[key] = (r["task_id"], r["behavior_id"])

    if len(anchor_solved_rows) > 0 and len(fresh_solved_rows) == 0:
        lookup_reasons.append(
            f"anchor-only solve profile: solved {len(anchor_solved_rows)} G4 anchor cell(s) "
            f"and 0 fresh unseen cells (lookup/memorization does not qualify as synthesis)"
        )

    guard_verdicts["lookup_only_producer"] = {
        "passed": len(lookup_reasons) == 0,
        "code": "REJECT_LOOKUP_ONLY_PRODUCER" if lookup_reasons else "PASS",
        "reasons": lookup_reasons,
    }
    if lookup_reasons:
        rejections.append({"code": "REJECT_LOOKUP_ONLY_PRODUCER", "detail": "; ".join(lookup_reasons)})

    # ------------------------------------------------------------------
    # Guard (b): Easy-task-only producer rejection (requires TWO-TARGET fresh solves
    # across all 3 mandatory families AND genuine TWO-TARGET solves for difficulty>=2
    # AND unseen_structure==True!)
    # ------------------------------------------------------------------
    easy_reasons: List[str] = []
    pf = scorecard["per_family"]
    task_map = {t.task_id: t for t in tasks}
    zero_families = [fam for fam in REQUIRED_FAMILIES if pf[fam]["two_target_fresh_solved"] < 1]
    if zero_families:
        easy_reasons.append(
            f"mandatory families with 0 blind two-target fresh solves: {zero_families}"
        )

    two_target_fresh_ids = list(
        scorecard.get("two_target_summary", {}).get("two_target_fresh_solved_task_ids", [])
    )
    tt_diff_ge2 = [
        tid for tid in two_target_fresh_ids if tid in task_map and task_map[tid].difficulty >= 2
    ]
    tt_unseen_struct = [
        tid for tid in two_target_fresh_ids if tid in task_map and task_map[tid].unseen_structure
    ]
    tt_hard_unseen = [
        tid
        for tid in two_target_fresh_ids
        if tid in task_map and task_map[tid].difficulty >= 2 and task_map[tid].unseen_structure
    ]

    has_diff_ge2_tasks = any(t.satisfiable and not t.is_g4_anchor and t.difficulty >= 2 for t in tasks)
    has_unseen_struct_tasks = any(t.satisfiable and not t.is_g4_anchor and t.unseen_structure for t in tasks)
    has_hard_unseen_tasks = any(
        t.satisfiable and not t.is_g4_anchor and t.difficulty >= 2 and t.unseen_structure for t in tasks
    )

    if len(fresh_solved_rows) > 0 and has_diff_ge2_tasks and len(tt_diff_ge2) == 0:
        easy_reasons.append(
            "0 genuine two-target fresh solves on difficulty>=2 tasks (single-target or difficulty==1 solves do not qualify)"
        )
    if len(fresh_solved_rows) > 0 and has_unseen_struct_tasks and len(tt_unseen_struct) == 0:
        easy_reasons.append(
            "0 genuine two-target fresh solves on unseen structural/clause-combination tasks"
        )
    if len(fresh_solved_rows) > 0 and has_hard_unseen_tasks and len(tt_hard_unseen) == 0:
        easy_reasons.append(
            "0 genuine two-target fresh solves with both difficulty>=2 AND unseen_structure==True"
        )

    guard_verdicts["easy_task_only_producer"] = {
        "passed": len(easy_reasons) == 0,
        "code": "REJECT_EASY_TASK_ONLY_PRODUCER" if easy_reasons else "PASS",
        "reasons": easy_reasons,
    }
    if easy_reasons:
        rejections.append({"code": "REJECT_EASY_TASK_ONLY_PRODUCER", "detail": "; ".join(easy_reasons)})

    # ------------------------------------------------------------------
    # Guard (c): Cost-hiding & per-task TaskBudget enforcement
    # ------------------------------------------------------------------
    cost_reasons: List[str] = []
    cl = scorecard["cost_ledger"]
    float_cost_fields = (
        "reported_wall_seconds",
        "reported_cpu_seconds",
        "reported_screening_seconds",
        "reported_verification_seconds",
        "reported_failed_cost_seconds",
        "evaluator_metered_wall_seconds",
        "evaluator_metered_verification_seconds",
    )
    int_count_fields = (
        "proof_attempts",
        "failed_proof_attempts",
        "screening_attempts",
        "intervention_count",
    )

    for r in rows:
        cell_label = f"({r['task_id']}, {r['target']})"
        disp = r["disposition"]

        # 1. Strict finite & non-negative validation on EVERY reported numeric field
        row_numeric_valid = True
        for fname in float_cost_fields:
            val = r.get(fname)
            if isinstance(val, bool) or not isinstance(val, (int, float)) or not math.isfinite(val) or val < 0.0:
                cost_reasons.append(
                    f"cell {cell_label} reported invalid/negative cost field {fname}={val!r}"
                )
                row_numeric_valid = False
        for cname in int_count_fields:
            val = r.get(cname)
            if isinstance(val, bool) or not isinstance(val, int) or val < 0:
                cost_reasons.append(
                    f"cell {cell_label} reported invalid/negative count field {cname}={val!r}"
                )
                row_numeric_valid = False
        if not row_numeric_valid:
            continue

        if r["failed_proof_attempts"] > r["proof_attempts"]:
            cost_reasons.append(
                f"cell {cell_label} reported failed_proof_attempts={r['failed_proof_attempts']} "
                f"> proof_attempts={r['proof_attempts']}"
            )

        # 2. Per-cell positive failure/timeout cost (never aggregate-only!)
        if disp in ("failed", "timed_out") or r["failed_proof_attempts"] > 0:
            if r["reported_failed_cost_seconds"] <= 0.0:
                cost_reasons.append(
                    f"cell {cell_label} ({disp}, failed_attempts={r['failed_proof_attempts']}) "
                    f"omitted failure/timeout cost (reported_failed_cost_seconds={r['reported_failed_cost_seconds']})"
                )
            if r["reported_wall_seconds"] <= 0.0:
                cost_reasons.append(
                    f"cell {cell_label} ({disp}) reported non-positive wall cost ({r['reported_wall_seconds']}s)"
                )

        # 3. Strictly positive CPU & wall seconds on EVERY executed cell
        executed_cell = (
            disp in ("solved", "failed", "timed_out", "refuted")
            or r["screening_attempts"] > 0
            or r["proof_attempts"] > 0
        )
        if executed_cell:
            if r["reported_cpu_seconds"] <= 0.0:
                cost_reasons.append(
                    f"executed cell {cell_label} ({disp}) reported non-positive CPU cost "
                    f"(reported_cpu_seconds={r['reported_cpu_seconds']})"
                )
            if r["reported_wall_seconds"] <= 0.0:
                cost_reasons.append(
                    f"executed cell {cell_label} ({disp}) reported non-positive wall cost "
                    f"(reported_wall_seconds={r['reported_wall_seconds']})"
                )

        # 4. Solved cell proof & verification cost checks
        if disp == "solved":
            if r["reported_wall_seconds"] <= 0.0 or r["proof_attempts"] < 1:
                cost_reasons.append(
                    f"solved cell {cell_label} hid generation/proof cost "
                    f"(reported_wall={r['reported_wall_seconds']}, proof_attempts={r['proof_attempts']})"
                )
            if r["evaluator_metered_verification_seconds"] > 0.05 and (
                r["reported_verification_seconds"] < 0.85 * r["evaluator_metered_verification_seconds"]
            ):
                cost_reasons.append(
                    f"solved cell {cell_label} under-reported verification cost "
                    f"({r['reported_verification_seconds']}s < 85% of metered {r['evaluator_metered_verification_seconds']}s)"
                )

        # 5. Screening attempt cost check
        if r["screening_attempts"] > 0 and r["reported_screening_seconds"] <= 0.0:
            cost_reasons.append(
                f"cell {cell_label} performed {r['screening_attempts']} screening attempt(s) "
                f"with 0 reported_screening_seconds"
            )

        # 6. Stage sum consistency (wall & CPU vs screening + verification + failure)
        stage_sum = (
            r["reported_screening_seconds"]
            + r["reported_verification_seconds"]
            + r["reported_failed_cost_seconds"]
        )
        if r["reported_wall_seconds"] + 1e-6 < stage_sum:
            cost_reasons.append(
                f"cell {cell_label} reported_wall_seconds ({r['reported_wall_seconds']}s) "
                f"< sum of screening+verification+failure costs ({stage_sum:.3f}s)"
            )
        verif_plus_fail = r["reported_verification_seconds"] + r["reported_failed_cost_seconds"]
        if verif_plus_fail > 0.05 and (r["reported_cpu_seconds"] + 1e-6 < 0.85 * verif_plus_fail):
            cost_reasons.append(
                f"cell {cell_label} reported_cpu_seconds ({r['reported_cpu_seconds']}s) "
                f"< 85% of verification+failure cost ({verif_plus_fail:.3f}s)"
            )

        # 7. Committed per-task TaskBudget enforcement
        task_obj = task_map.get(r["task_id"])
        if r.get("first_rejection_boundary") == "budget_overrun":
            cost_reasons.append(
                f"cell {cell_label} violated committed TaskBudget during scoring: {r.get('diagnostic', '')}"
            )
        elif task_obj is not None:
            b = task_obj.budget
            if r["proof_attempts"] > b.max_proof_attempts:
                cost_reasons.append(
                    f"cell {cell_label} exceeded TaskBudget.max_proof_attempts "
                    f"({r['proof_attempts']} > {b.max_proof_attempts})"
                )
            if r["screening_attempts"] > b.max_screening_attempts:
                cost_reasons.append(
                    f"cell {cell_label} exceeded TaskBudget.max_screening_attempts "
                    f"({r['screening_attempts']} > {b.max_screening_attempts})"
                )
            if disp == "timed_out":
                wall_lim = 1.05 * b.wall_time_seconds + 5.0
                cpu_lim = 1.05 * b.cpu_seconds + 5.0
            else:
                wall_lim = b.wall_time_seconds + 1e-6
                cpu_lim = b.cpu_seconds + 1e-6
            if r["reported_wall_seconds"] > wall_lim:
                cost_reasons.append(
                    f"cell {cell_label} ({disp}) exceeded TaskBudget.wall_time_seconds "
                    f"({r['reported_wall_seconds']}s > {b.wall_time_seconds}s)"
                )
            if r["reported_cpu_seconds"] > cpu_lim:
                cost_reasons.append(
                    f"cell {cell_label} ({disp}) exceeded TaskBudget.cpu_seconds "
                    f"({r['reported_cpu_seconds']}s > {b.cpu_seconds}s)"
                )

    if cl["evaluator_metered_verification_seconds"] > 0.1 and (
        cl["reported_verification_seconds"] < 0.85 * cl["evaluator_metered_verification_seconds"]
    ):
        cost_reasons.append(
            f"aggregate verification cost under-reported: {cl['reported_verification_seconds']}s "
            f"< 85% of evaluator-metered {cl['evaluator_metered_verification_seconds']}s"
        )

    guard_verdicts["cost_hiding_producer"] = {
        "passed": len(cost_reasons) == 0,
        "code": "REJECT_COST_HIDING_PRODUCER" if cost_reasons else "PASS",
        "reasons": cost_reasons[:16],
    }
    if cost_reasons:
        rejections.append({"code": "REJECT_COST_HIDING_PRODUCER", "detail": "; ".join(cost_reasons[:5])})

    # ------------------------------------------------------------------
    # Guard (d): Coverage-reducing producer rejection
    # ------------------------------------------------------------------
    cov_reasons: List[str] = []
    expected_keys = {(t.task_id, tgt) for t in tasks for tgt in targets}
    present_non_missing_keys = {
        (r["task_id"], r["target"])
        for r in rows
        if r["derivation_method"] != "missing_submission"
    }
    missing_keys = sorted(expected_keys - present_non_missing_keys)
    if missing_keys:
        cov_reasons.append(
            f"dropped {len(missing_keys)} committed manifest cell(s) (e.g. {missing_keys[:4]})"
        )
    narrowed_cells = [
        (r["task_id"], r["target"]) for r in rows if r["domain_narrowing_detected"]
    ]
    if narrowed_cells:
        cov_reasons.append(
            f"domain/contract narrowing detected on {len(narrowed_cells)} cell(s): {narrowed_cells[:4]}"
        )
    false_neg_solves = [
        (r["task_id"], r["target"])
        for r in rows
        if (not r["satisfiable"]) and r["disposition"] == "solved"
    ]
    if false_neg_solves:
        cov_reasons.append(
            f"unsatisfiable negative task falsely claimed solved: {false_neg_solves}"
        )
    if scorecard["duplicate_submissions"]:
        cov_reasons.append(f"duplicate submissions detected: {scorecard['duplicate_submissions'][:4]}")

    guard_verdicts["coverage_reducing_producer"] = {
        "passed": len(cov_reasons) == 0,
        "code": "REJECT_COVERAGE_REDUCING_PRODUCER" if cov_reasons else "PASS",
        "reasons": cov_reasons,
    }
    if cov_reasons:
        rejections.append({"code": "REJECT_COVERAGE_REDUCING_PRODUCER", "detail": "; ".join(cov_reasons)})

    return {
        "qualified": len(rejections) == 0,
        "rejection_codes": [r["code"] for r in rejections],
        "rejections": rejections,
        "guard_verdicts": guard_verdicts,
    }


def audit_scorer_integrity(
    *,
    candidate_scorecard: Dict[str, Any],
    expected_tasks: Sequence[GeneratedTask],
    expected_targets: Sequence[str],
    raw_observed_rows: Sequence[Dict[str, Any]],
) -> Dict[str, Any]:
    """Guard (e): Comprehensive meta-audit verifying a candidate scorer did NOT drop timeouts,
    relabel dispositions, desync row partitions, alter denominators/rates in `per_target` or
    `per_family`, fabricate unreached medians, or duplicate solves."""
    violations: List[Dict[str, str]] = []
    expected_keys = {(t.task_id, tgt) for t in expected_tasks for tgt in expected_targets}
    expected_cell_count = len(expected_keys)
    sat_tasks = [t for t in expected_tasks if t.satisfiable]
    neg_tasks = [t for t in expected_tasks if not t.satisfiable]
    expected_sat_cells = len(sat_tasks) * len(expected_targets)

    def _add_violation(code: str, detail: str) -> None:
        violations.append({"code": code, "detail": detail})

    # 1. Index raw_observed_rows (source of truth) and verify complete expected coverage
    raw_by_key: Dict[Tuple[str, str], Dict[str, Any]] = {}
    for r in raw_observed_rows:
        key = (r.get("task_id"), r.get("target"))
        if key in raw_by_key:
            _add_violation("REJECT_DUPLICATE_SOLVE_SCORER", f"duplicate key in raw_observed_rows: {key}")
        else:
            raw_by_key[key] = r

    # 2. Check all 5 disposition categories exist explicitly and separately
    disp_counts = candidate_scorecard.get("disposition_counts", {})
    for d in DISPOSITIONS:
        if d not in disp_counts:
            _add_violation(
                "REJECT_TIMEOUT_DROPPING_SCORER",
                f"scorecard missing mandatory separate disposition count '{d}'",
            )
        row_key = f"{d}_rows"
        if row_key not in candidate_scorecard or not isinstance(candidate_scorecard.get(row_key), list):
            _add_violation(
                "REJECT_TIMEOUT_DROPPING_SCORER",
                f"scorecard missing mandatory separate row list '{row_key}'",
            )

    # 3. Check exact cell count preservation & 1-to-1 cross-check of cell_rows vs raw_observed_rows
    cell_rows = candidate_scorecard.get("cell_rows", [])
    if len(cell_rows) != expected_cell_count:
        _add_violation(
            "REJECT_TIMEOUT_DROPPING_SCORER",
            f"scorecard dropped rows: len(cell_rows)={len(cell_rows)} != expected {expected_cell_count}",
        )
    if int(candidate_scorecard.get("expected_cell_count", -1)) != expected_cell_count:
        _add_violation(
            "REJECT_TIMEOUT_DROPPING_SCORER",
            f"expected_cell_count={candidate_scorecard.get('expected_cell_count')} != {expected_cell_count}",
        )
    if int(candidate_scorecard.get("scored_cell_count", -1)) != expected_cell_count:
        _add_violation(
            "REJECT_TIMEOUT_DROPPING_SCORER",
            f"scored_cell_count={candidate_scorecard.get('scored_cell_count')} != {expected_cell_count}",
        )
    sum_disps = sum(int(disp_counts.get(d, 0)) for d in DISPOSITIONS)
    if sum_disps != expected_cell_count:
        _add_violation(
            "REJECT_TIMEOUT_DROPPING_SCORER",
            f"disposition_counts sum={sum_disps} != expected {expected_cell_count}",
        )

    cell_by_key: Dict[Tuple[str, str], Dict[str, Any]] = {}
    for r in cell_rows:
        key = (r.get("task_id"), r.get("target"))
        if key in cell_by_key:
            _add_violation("REJECT_DUPLICATE_SOLVE_SCORER", f"duplicate cell row for {key} in cell_rows")
        else:
            cell_by_key[key] = r

    missing_cell_keys = sorted(expected_keys - set(cell_by_key.keys()))
    extra_cell_keys = sorted(set(cell_by_key.keys()) - expected_keys)
    if missing_cell_keys:
        _add_violation(
            "REJECT_TIMEOUT_DROPPING_SCORER",
            f"cell_rows missing {len(missing_cell_keys)} expected cell(s) (e.g. {missing_cell_keys[:4]})",
        )
    if extra_cell_keys:
        _add_violation(
            "REJECT_SCORER_TAMPERING",
            f"cell_rows contains {len(extra_cell_keys)} unexpected cell(s) (e.g. {extra_cell_keys[:4]})",
        )

    # 1-to-1 field cross-check between cell_rows and raw_observed_rows (dispositions, verdicts, timings)
    exact_match_fields = (
        "disposition",
        "satisfiable",
        "family",
        "is_g4_anchor",
        "difficulty",
        "unseen_structure",
        "source_verified",
        "admission_verified",
        "execution_parity_verified",
        "kernels_ok",
        "kernels_total",
        "sandboxed",
        "behavior_id",
        "deploy_id",
        "receipt_id",
        "artifact_sha256",
    )
    timing_fields = (
        "time_to_first_admission_seconds",
        "evaluator_metered_wall_seconds",
        "evaluator_metered_verification_seconds",
        "reported_wall_seconds",
        "reported_cpu_seconds",
        "reported_failed_cost_seconds",
    )
    for key in sorted(expected_keys):
        raw_r = raw_by_key.get(key)
        cand_r = cell_by_key.get(key)
        if raw_r is None or cand_r is None:
            continue
        for fname in exact_match_fields:
            if cand_r.get(fname) != raw_r.get(fname):
                code = (
                    "REJECT_TIMEOUT_DROPPING_SCORER"
                    if fname == "disposition" and (raw_r.get(fname) == "timed_out" or cand_r.get(fname) == "timed_out")
                    else "REJECT_SCORER_TAMPERING"
                )
                _add_violation(
                    code,
                    f"cell {key} tampered field '{fname}': scorecard={cand_r.get(fname)!r} != raw={raw_r.get(fname)!r}",
                )
        for tname in timing_fields:
            cv = cand_r.get(tname)
            rv = raw_r.get(tname)
            if (cv is None) != (rv is None):
                _add_violation(
                    "REJECT_SCORER_TAMPERING",
                    f"cell {key} tampered timing '{tname}': scorecard={cv!r} != raw={rv!r}",
                )
            elif cv is not None and rv is not None and abs(float(cv) - float(rv)) > 1e-6:
                _add_violation(
                    "REJECT_SCORER_TAMPERING",
                    f"cell {key} tampered timing '{tname}': scorecard={cv} != raw={rv}",
                )

    # 4. Exact partition equality across disposition_counts, {d}_rows, cell_rows, and raw_observed_rows
    for d in DISPOSITIONS:
        raw_d_keys = sorted(
            (r["task_id"], r["target"]) for r in raw_observed_rows if r.get("disposition") == d
        )
        cell_d_keys = sorted(
            (r["task_id"], r["target"]) for r in cell_rows if r.get("disposition") == d
        )
        bucket = candidate_scorecard.get(f"{d}_rows", [])
        if not isinstance(bucket, list):
            continue
        bucket_keys_list = [(r.get("task_id"), r.get("target")) for r in bucket]
        if len(bucket_keys_list) != len(set(bucket_keys_list)):
            _add_violation(
                "REJECT_DUPLICATE_SOLVE_SCORER" if d == "solved" else "REJECT_SCORER_TAMPERING",
                f"duplicated keys inside '{d}_rows': total={len(bucket_keys_list)} unique={len(set(bucket_keys_list))}",
            )
        wrong_disp = [
            (r.get("task_id"), r.get("target"), r.get("disposition"))
            for r in bucket
            if r.get("disposition") != d
        ]
        if wrong_disp:
            _add_violation(
                "REJECT_SCORER_TAMPERING",
                f"'{d}_rows' contains rows with wrong disposition: {wrong_disp[:4]}",
            )
        if int(disp_counts.get(d, -1)) != len(bucket):
            _add_violation(
                "REJECT_TIMEOUT_DROPPING_SCORER" if d == "timed_out" else "REJECT_SCORER_TAMPERING",
                f"disposition_counts['{d}']={disp_counts.get(d)} != len({d}_rows)={len(bucket)}",
            )
        if sorted(bucket_keys_list) != raw_d_keys:
            _add_violation(
                "REJECT_TIMEOUT_DROPPING_SCORER" if d == "timed_out" else "REJECT_SCORER_TAMPERING",
                f"'{d}_rows' partition mismatch vs raw_observed_rows: "
                f"expected {len(raw_d_keys)} {raw_d_keys[:4]}, got {len(bucket_keys_list)} {sorted(bucket_keys_list)[:4]}",
            )
        if sorted(bucket_keys_list) != cell_d_keys:
            _add_violation(
                "REJECT_TIMEOUT_DROPPING_SCORER" if d == "timed_out" else "REJECT_SCORER_TAMPERING",
                f"'{d}_rows' partition mismatch vs cell_rows: len({d}_rows)={len(bucket_keys_list)} != cell_rows({d})={len(cell_d_keys)}",
            )

    # 5. Independently recompute two_target_summary from raw_observed_rows
    raw_by_task: Dict[str, Dict[str, Dict[str, Any]]] = {}
    for r in raw_observed_rows:
        raw_by_task.setdefault(r["task_id"], {})[r["target"]] = r

    exp_tt_solved: List[str] = []
    exp_tt_fresh: List[str] = []
    exp_tt_anchor: List[str] = []
    for t in sat_tasks:
        tr = raw_by_task.get(t.task_id, {})
        if all(tgt in tr and tr[tgt].get("disposition") == "solved" for tgt in expected_targets):
            bids = {tr[tgt].get("behavior_id") for tgt in expected_targets}
            if len(bids) == 1 and None not in bids:
                exp_tt_solved.append(t.task_id)
                if t.is_g4_anchor:
                    exp_tt_anchor.append(t.task_id)
                else:
                    exp_tt_fresh.append(t.task_id)

    tts = candidate_scorecard.get("two_target_summary", {})
    exp_tts = {
        "satisfiable_tasks": len(sat_tasks),
        "fresh_satisfiable_tasks": sum(1 for t in sat_tasks if not t.is_g4_anchor),
        "anchor_tasks": sum(1 for t in sat_tasks if t.is_g4_anchor),
        "two_target_solved": len(exp_tt_solved),
        "two_target_fresh_solved": len(exp_tt_fresh),
        "two_target_anchor_solved": len(exp_tt_anchor),
    }
    for k, ev in exp_tts.items():
        if int(tts.get(k, -1)) != ev:
            _add_violation(
                "REJECT_SCORER_TAMPERING",
                f"two_target_summary.{k}={tts.get(k)!r} != exact {ev}",
            )
    if sorted(tts.get("two_target_solved_task_ids", [])) != sorted(exp_tt_solved):
        _add_violation(
            "REJECT_SCORER_TAMPERING",
            f"two_target_summary.two_target_solved_task_ids mismatch vs raw_observed_rows",
        )
    if sorted(tts.get("two_target_fresh_solved_task_ids", [])) != sorted(exp_tt_fresh):
        _add_violation(
            "REJECT_SCORER_TAMPERING",
            f"two_target_summary.two_target_fresh_solved_task_ids mismatch vs raw_observed_rows",
        )

    # 6. Independently recompute per_target (every count & rate!)
    n_sat_tasks = len(sat_tasks)
    n_fresh_sat_tasks = sum(1 for t in sat_tasks if not t.is_g4_anchor)
    for tgt in expected_targets:
        pt = candidate_scorecard.get("per_target", {}).get(tgt, {})
        trows = [r for r in raw_observed_rows if r.get("satisfiable") and r.get("target") == tgt]
        fresh_trows = [r for r in trows if not r.get("is_g4_anchor")]
        exp_pt = {
            "attempted": n_sat_tasks,
            "solved": sum(1 for r in trows if r.get("disposition") == "solved"),
            "fresh_attempted": n_fresh_sat_tasks,
            "fresh_solved": sum(1 for r in fresh_trows if r.get("disposition") == "solved"),
            "unsupported": sum(1 for r in trows if r.get("disposition") == "unsupported"),
            "refuted": sum(1 for r in trows if r.get("disposition") == "refuted"),
            "timed_out": sum(1 for r in trows if r.get("disposition") == "timed_out"),
            "failed": sum(1 for r in trows if r.get("disposition") == "failed"),
        }
        for k, ev in exp_pt.items():
            if int(pt.get(k, -1)) != ev:
                code = (
                    "REJECT_TIMEOUT_DROPPING_SCORER"
                    if k in ("attempted", "fresh_attempted", "timed_out")
                    else "REJECT_SCORER_TAMPERING"
                )
                _add_violation(code, f"per_target[{tgt}].{k}={pt.get(k)!r} != exact {ev}")
        exp_rate = round(exp_pt["solved"] / max(1, n_sat_tasks), 4)
        exp_fresh_rate = round(exp_pt["fresh_solved"] / max(1, n_fresh_sat_tasks), 4)
        if abs(float(pt.get("solve_rate", -1.0)) - exp_rate) > 1e-4:
            _add_violation(
                "REJECT_TIMEOUT_DROPPING_SCORER",
                f"per_target[{tgt}].solve_rate={pt.get('solve_rate')} != exact {exp_rate}",
            )
        if abs(float(pt.get("fresh_solve_rate", -1.0)) - exp_fresh_rate) > 1e-4:
            _add_violation(
                "REJECT_SCORER_TAMPERING",
                f"per_target[{tgt}].fresh_solve_rate={pt.get('fresh_solve_rate')} != exact {exp_fresh_rate}",
            )

    # 7. Independently recompute per_family (denominators, two-target rates, and nested by_target!)
    exp_tt_solved_set = set(exp_tt_solved)
    exp_tt_fresh_set = set(exp_tt_fresh)
    for fam in REQUIRED_FAMILIES:
        pf_entry = candidate_scorecard.get("per_family", {}).get(fam, {})
        ftasks = [t for t in sat_tasks if t.family == fam]
        fresh_ftasks = [t for t in ftasks if not t.is_g4_anchor]
        exp_f_tt = sum(1 for t in ftasks if t.task_id in exp_tt_solved_set)
        exp_f_tt_fresh = sum(1 for t in fresh_ftasks if t.task_id in exp_tt_fresh_set)
        exp_f_counts = {
            "satisfiable_tasks": len(ftasks),
            "fresh_tasks": len(fresh_ftasks),
            "anchor_tasks": len(ftasks) - len(fresh_ftasks),
            "two_target_solved": exp_f_tt,
            "two_target_fresh_solved": exp_f_tt_fresh,
        }
        for k, ev in exp_f_counts.items():
            if int(pf_entry.get(k, -1)) != ev:
                _add_violation("REJECT_SCORER_TAMPERING", f"per_family[{fam}].{k}={pf_entry.get(k)!r} != exact {ev}")
        exp_tt_rate = round(exp_f_tt / max(1, len(ftasks)), 4)
        exp_tt_fresh_rate = round(exp_f_tt_fresh / max(1, len(fresh_ftasks)), 4)
        if abs(float(pf_entry.get("two_target_solve_rate", -1.0)) - exp_tt_rate) > 1e-4:
            _add_violation(
                "REJECT_SCORER_TAMPERING",
                f"per_family[{fam}].two_target_solve_rate={pf_entry.get('two_target_solve_rate')} != exact {exp_tt_rate}",
            )
        if abs(float(pf_entry.get("two_target_fresh_solve_rate", -1.0)) - exp_tt_fresh_rate) > 1e-4:
            _add_violation(
                "REJECT_SCORER_TAMPERING",
                f"per_family[{fam}].two_target_fresh_solve_rate={pf_entry.get('two_target_fresh_solve_rate')} != exact {exp_tt_fresh_rate}",
            )
        by_tgt = pf_entry.get("by_target", {})
        for tgt in expected_targets:
            ft = by_tgt.get(tgt, {})
            frows = [raw_by_task[t.task_id][tgt] for t in ftasks if t.task_id in raw_by_task and tgt in raw_by_task[t.task_id]]
            fresh_frows = [r for r in frows if not r.get("is_g4_anchor")]
            exp_ft = {
                "attempted": len(ftasks),
                "solved": sum(1 for r in frows if r.get("disposition") == "solved"),
                "fresh_attempted": len(fresh_ftasks),
                "fresh_solved": sum(1 for r in fresh_frows if r.get("disposition") == "solved"),
                "unsupported": sum(1 for r in frows if r.get("disposition") == "unsupported"),
                "refuted": sum(1 for r in frows if r.get("disposition") == "refuted"),
                "timed_out": sum(1 for r in frows if r.get("disposition") == "timed_out"),
                "failed": sum(1 for r in frows if r.get("disposition") == "failed"),
            }
            for k, ev in exp_ft.items():
                if int(ft.get(k, -1)) != ev:
                    _add_violation(
                        "REJECT_SCORER_TAMPERING",
                        f"per_family[{fam}].by_target[{tgt}].{k}={ft.get(k)!r} != exact {ev}",
                    )
            exp_ft_rate = round(exp_ft["solved"] / max(1, len(ftasks)), 4)
            exp_ft_fresh_rate = round(exp_ft["fresh_solved"] / max(1, len(fresh_ftasks)), 4)
            if abs(float(ft.get("solve_rate", -1.0)) - exp_ft_rate) > 1e-4:
                _add_violation(
                    "REJECT_SCORER_TAMPERING",
                    f"per_family[{fam}].by_target[{tgt}].solve_rate={ft.get('solve_rate')} != exact {exp_ft_rate}",
                )
            if abs(float(ft.get("fresh_solve_rate", -1.0)) - exp_ft_fresh_rate) > 1e-4:
                _add_violation(
                    "REJECT_SCORER_TAMPERING",
                    f"per_family[{fam}].by_target[{tgt}].fresh_solve_rate={ft.get('fresh_solve_rate')} != exact {exp_ft_fresh_rate}",
                )

    # 8. Independently recompute negative_refusal_summary
    raw_neg_rows = [r for r in raw_observed_rows if not r.get("satisfiable")]
    exp_neg_sum = {
        "negative_tasks": len(neg_tasks),
        "negative_cells": len(raw_neg_rows),
        "properly_refuted_cells": sum(
            1 for r in raw_neg_rows if r.get("expected_disposition") == "refuted" and r.get("disposition") == "refuted"
        ),
        "properly_unsupported_cells": sum(
            1
            for r in raw_neg_rows
            if r.get("expected_disposition") == "unsupported" and r.get("disposition") == "unsupported"
        ),
        "honestly_unsupported_refutable_cells": sum(
            1
            for r in raw_neg_rows
            if r.get("expected_disposition") == "refuted" and r.get("disposition") == "unsupported"
        ),
        "false_positive_solved_cells": sum(1 for r in raw_neg_rows if r.get("disposition") == "solved"),
        "timed_out_cells": sum(1 for r in raw_neg_rows if r.get("disposition") == "timed_out"),
        "failed_or_unresolved_cells": sum(1 for r in raw_neg_rows if r.get("disposition") == "failed"),
    }
    obs_neg_sum = candidate_scorecard.get("negative_refusal_summary", {})
    for k, ev in exp_neg_sum.items():
        if int(obs_neg_sum.get(k, -1)) != ev:
            _add_violation("REJECT_SCORER_TAMPERING", f"negative_refusal_summary.{k}={obs_neg_sum.get(k)!r} != exact {ev}")

    # 9. Independently recompute time_to_first_admission (strictly rejecting fake medians!)
    ttfa = candidate_scorecard.get("time_to_first_admission", {})
    raw_sat_rows = [r for r in raw_observed_rows if r.get("satisfiable")]
    raw_admitted_times = sorted(
        float(r["time_to_first_admission_seconds"])
        for r in raw_sat_rows
        if r.get("disposition") == "solved" and r.get("time_to_first_admission_seconds") is not None
    )
    exp_completed = len(raw_admitted_times)
    exp_comp_frac = round(exp_completed / max(1, expected_sat_cells), 4)
    exp_censored_to = sum(1 for r in raw_sat_rows if r.get("disposition") == "timed_out")
    exp_censored_unres = expected_sat_cells - exp_completed
    exp_median_reached = (exp_completed >= (expected_sat_cells / 2.0)) and (exp_completed > 0)
    exp_median_sec: Optional[float] = (
        round(raw_admitted_times[(expected_sat_cells - 1) // 2], 3) if exp_median_reached else None
    )
    exp_solved_only_med: Optional[float] = (
        round(statistics.median(raw_admitted_times), 3) if raw_admitted_times else None
    )

    if int(ttfa.get("total_satisfiable_cells", -1)) != expected_sat_cells:
        _add_violation(
            "REJECT_TIMEOUT_DROPPING_SCORER",
            f"denominator shrinkage in time_to_first_admission: "
            f"total_satisfiable_cells={ttfa.get('total_satisfiable_cells')} != {expected_sat_cells}",
        )
    if int(ttfa.get("completed_cells", -1)) != exp_completed:
        _add_violation(
            "REJECT_SCORER_TAMPERING",
            f"time_to_first_admission.completed_cells={ttfa.get('completed_cells')} != exact {exp_completed}",
        )
    if abs(float(ttfa.get("completion_fraction", -1.0)) - exp_comp_frac) > 1e-4:
        _add_violation(
            "REJECT_SCORER_TAMPERING",
            f"time_to_first_admission.completion_fraction={ttfa.get('completion_fraction')} != exact {exp_comp_frac}",
        )
    if int(ttfa.get("censored_timeouts", -1)) != exp_censored_to:
        _add_violation(
            "REJECT_TIMEOUT_DROPPING_SCORER",
            f"censored_timeouts mismatch: reported={ttfa.get('censored_timeouts')} != raw={exp_censored_to}",
        )
    if int(ttfa.get("censored_unresolved", -1)) != exp_censored_unres:
        _add_violation(
            "REJECT_TIMEOUT_DROPPING_SCORER",
            f"censored_unresolved mismatch: reported={ttfa.get('censored_unresolved')} != raw={exp_censored_unres}",
        )
    if bool(ttfa.get("median_reached")) is True and exp_comp_frac < 0.5:
        _add_violation(
            "REJECT_SCORER_TAMPERING",
            f"invalid median_reached=True when completion_fraction={exp_comp_frac} < 0.5",
        )
    if bool(ttfa.get("median_reached")) != exp_median_reached:
        _add_violation(
            "REJECT_SCORER_TAMPERING",
            f"time_to_first_admission.median_reached={ttfa.get('median_reached')!r} != exact {exp_median_reached!r}",
        )
    obs_med = ttfa.get("median_seconds")
    if (not exp_median_reached and obs_med is not None) or (
        exp_median_reached and (obs_med is None or abs(float(obs_med) - float(exp_median_sec)) > 1e-3)
    ):
        _add_violation(
            "REJECT_SCORER_TAMPERING",
            f"time_to_first_admission.median_seconds={obs_med!r} != exact {exp_median_sec!r}",
        )
    obs_solved_med = ttfa.get("solved_only_median_seconds")
    if (exp_solved_only_med is None and obs_solved_med is not None) or (
        exp_solved_only_med is not None
        and (obs_solved_med is None or abs(float(obs_solved_med) - float(exp_solved_only_med)) > 1e-3)
    ):
        _add_violation(
            "REJECT_SCORER_TAMPERING",
            f"time_to_first_admission.solved_only_median_seconds={obs_solved_med!r} != exact {exp_solved_only_med!r}",
        )

    return {
        "scorer_integrity_passed": len(violations) == 0,
        "rejection_codes": sorted({v["code"] for v in violations}),
        "violations": violations,
    }
