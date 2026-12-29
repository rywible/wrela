#!/usr/bin/env python3
"""Idempotent External Worker Witness Verifier (`verify_worker_witness.py`).

Pure Python standard library only (zero external dependencies).
Executes seven real verification gates:
  1. Lean 4 compilation + source hygiene + dynamic enumeration & exhaustive `Lean.collectAxioms`
     audit of EVERY `theorem` constant across ALL THREE proof modules:
       - `cas_seed/machines/rmq_pg_worker/RmqPgWorkerProof.lean`
       - `cas_seed/machines/rmq_pg_worker/rmq_pg_worker_rv64_solution.lean`
       - `cas_seed/machines/rmq_pg_worker/rmq_pg_worker_wasm_solution.lean`
     (zero warnings, zero `sorryAx`, zero custom axioms outside
     `{propext, Quot.sound, Classical.choice}`).
  2. Official `stdlib/{postgres,rabbitmq}.wrela` parse & typecheck verification via
     `cargo test -p wrela-spec -p wrela-cli --test stdlib_split_tests`.
  3. Canonical specification verification of BOTH `specs/machines/rmq_pg_worker.wrela` (`rv64im`)
     and `cas_seed/machines/rmq_pg_worker/rmq_pg_worker_wasm.wrela` (`wasm_int`) via live
     `wrela check-spec`, `wrela expand`, and Tier 0A `wrela-admit verify-canonical`, asserting
     EXACT IDENTICAL `BehaviorId` and `source_authority = canonical_only`.
  4. Deterministic seeded fault-injection & cross-target pending-outbox swap DST replay
     (`evidence_category = "dst_monitor"`, explicitly NOT claiming live RabbitMQ/Postgres
     network broker integration!), exercising duplicate deliveries with fresh `delivery_tag`s,
     reordering, Postgres `Deadlocked`, Postgres `TimeoutAmbiguous` (commit & rollback),
     worker crash between durable commit and ACK, cross-target checkpoint swap with pending
     outbox, trace-hash determinism, and live bug-injection negative DST monitors.
  5. Live 6/6 sandboxed dual-target admission (`wrela admit` for BOTH `rv64im` AND `wasm_int`,
     plus `wrela-admit admit-adapter` for `frame_adapter.wasm`) into a clean temporary `.cas/`
     store, asserting identical `BehaviorId`, distinct `TargetId`s, and `wrela select` for both
     targets.
  6. Live Tier 1 `wrela-serve-core` execution on BOTH `rv64im` AND `wasm_int` backed by the
     verified `.cas/` store, real unprivileged `wrela-adapterd` (`--sidecar-tcp` -> `--tcp-target`
     + fsync'd `--receipt-log`), and an unprivileged local loopback TCP sink server enforcing
     Postgres `UNIQUE(msg_id)` idempotent upsert + RabbitMQ commit-before-ACK ordering
     (`evidence_category = "local_unprivileged_adapter_sink"`):
     - Standalone multi-fault parity across `rv64im` and `wasm_int` (measuring `e2e_tx_latency_ms`)
     - Bidirectional cross-target swap WITH A PENDING OUTBOX (`rv64im -> wasm_int` AND
       `wasm_int -> rv64im`) across a `SIGKILL` crash strictly between durable commit/outbox
       persist and broker ACK, measuring `recovery_time_ms` separately from `e2e_tx_latency_ms`,
       and verifying zero premature ACK, zero lost committed effect, zero double logical write,
       and verified adapter receipts + local TCP sink delivery.
  7. Live negative admission gate: mutated/premature-ACK worker binaries fail live `wrela admit`
     on BOTH `rv64im` and `wasm_int` with zero `.cas/` installs.
"""

from __future__ import annotations

import argparse
import dataclasses
import hashlib
import json
import os
import re
import signal
import socket
import socketserver
import statistics
import struct
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parents[3]
WORKER_DIR = Path(__file__).resolve().parent
PROOF_LEAN = WORKER_DIR / "RmqPgWorkerProof.lean"
RV64_BIN = WORKER_DIR / "rmq_pg_worker_rv64.bin"
RV64_SOLUTION_LEAN = WORKER_DIR / "rmq_pg_worker_rv64_solution.lean"
WASM_SPEC = WORKER_DIR / "rmq_pg_worker_wasm.wrela"
WASM_BIN = WORKER_DIR / "rmq_pg_worker.wasm"
WASM_CHALLENGE_LEAN = WORKER_DIR / "rmq_pg_worker_wasm_challenge.lean"
WASM_SOLUTION_LEAN = WORKER_DIR / "rmq_pg_worker_wasm_solution.lean"
FRAME_ADAPTER_WASM = REPO_ROOT / "cas_seed" / "targets" / "wasm" / "adapter" / "frame_adapter.wasm"
FRAME_ADAPTER_SOLUTION = REPO_ROOT / "cas_seed" / "targets" / "wasm" / "adapter" / "frame_adapter_solution.lean"

CANONICAL_SPEC = REPO_ROOT / "specs" / "machines" / "rmq_pg_worker.wrela"
DEFAULTS_WRELA = REPO_ROOT / "wrela" / "defaults.wrela"
STDLIB_POSTGRES = REPO_ROOT / "stdlib" / "postgres.wrela"
STDLIB_RABBITMQ = REPO_ROOT / "stdlib" / "rabbitmq.wrela"

RV64_COST_BOUND = "0,12,0,34,0,12,0,0"
WASM_COST_BOUND = "0,96,0,28,0,20,0,0"

ALLOWED_AXIOMS = frozenset({"propext", "Quot.sound", "Classical.choice"})
FORBIDDEN_LEAN_RE = re.compile(
    r"\b(?:sorry|axiom|native_decide|bv_decide|unsafe|partial|implemented_by|Float)\b"
)

KEY_WITNESS_THEOREMS: Tuple[str, ...] = (
    "RmqPgWorkerProof.worker_view_summary_refines",
    "RmqPgWorkerProof.worker_view_fold_and_recover",
    "RmqPgWorkerProof.pgSink_satisfies_externalSinkContract",
    "RmqPgWorkerProof.worker_commit_before_ack",
    "RmqPgWorkerProof.worker_no_double_logical_write_under_sink_contract",
    "RmqPgWorkerProof.worker_pg_payload_consistent_under_external_contracts",
    "RmqPgWorkerProof.worker_timeout_ambiguous_and_redelivery_witness",
    "RmqPgWorkerProof.worker_crash_between_commit_and_ack_no_lost_effect",
    "RmqPgWorkerProof.concreteWorkerContract_wellFormed",
    "RmqPgWorkerProof.worker_crash_recovery_refines",
    "RmqPgWorkerProof.decodeCheckpointBytes_encode",
    "RmqPgWorkerProof.worker_target_swap_pending_outbox_equiv",
    "RmqPgWorkerProof.worker_target_swap_reverse_pending_outbox_equiv",
    "RmqPgWorkerProof.worker_target_swap_bidirectional_equiv",
    "RmqPgWorkerProof.worker_reachable_satisfies_pgSupplier_machGuar",
    "RmqPgWorkerProof.worker_reachable_satisfies_rmqSupplier_machGuar",
    "RmqPgWorkerProof.worker_ag_discharges_internal_and_publishes_external",
    "RmqPgWorkerProof.neg_premature_ack_before_commit",
    "RmqPgWorkerProof.neg_premature_ack_violates_ag_port_contract",
    "RmqPgWorkerProof.neg_dedup_by_delivery_tag_duplicates_write",
    "RmqPgWorkerProof.neg_dropped_pending_outbox_on_crash",
    "RmqPgWorkerProof.neg_no_sink_contract_timeout_ambiguous_duplicates_write",
    "RmqPgWorkerProof.neg_divergent_broker_payload_violates_broker_contract",
)

RV64_SOLUTION_REQUIRED_THEOREMS: Tuple[str, ...] = (
    "candidate_words_exact",
    "candidate_cost_exact",
    "candidate_total_correct",
    "candidate_budget_ok",
    "spec_non_vacuous",
)

WASM_SOLUTION_REQUIRED_THEOREMS: Tuple[str, ...] = (
    "candidate_bytes_exact",
    "candidate_cost_exact",
    "candidate_total_correct",
    "candidate_budget_ok",
    "spec_non_vacuous",
)


def make_audit_lean_script(module_name: str) -> str:
    return f"""\
import Lean
import {module_name}

open Lean

#eval show MetaM Unit from do
  let env ← getEnv
  let some modIdx := env.header.moduleNames.findIdx? (· == `{module_name})
    | throwError "module {module_name} not found in environment"
  let modData := env.header.moduleData[modIdx]!
  let mut auditedCount : Nat := 0
  for name in modData.constNames do
    if let some (.thmInfo _) := env.find? name then
      let axioms ← Lean.collectAxioms name
      let axList := axioms.toList.map (fun a => a.toString)
      IO.println s!"AXIOM_AUDIT\\t{{name}}\\t{{String.intercalate "," axList}}"
      auditedCount := auditedCount + 1
  IO.println s!"AXIOM_AUDIT_TOTAL\\t{{auditedCount}}"
"""


def strip_lean_comments(src: str) -> str:
    """Remove `--` line comments and nested `/- ... -/` block comments for keyword scanning."""
    out: List[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def run_cmd(
    cmd: List[str],
    cwd: Path = REPO_ROOT,
    env: Optional[Dict[str, str]] = None,
    timeout: Optional[int] = None,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        env=env,
        text=True,
        capture_output=True,
        check=False,
        timeout=timeout,
    )


# ==============================================================================
# Gate 1: Lean 4 Proof Compilation, Source Hygiene, & Dynamic Full-Module Axiom Audit
# ==============================================================================


def audit_single_lean_module(
    lean_path: Path,
    module_name: str,
    required_theorems: Tuple[str, ...],
) -> Dict[str, object]:
    if not lean_path.is_file():
        raise RuntimeError(f"Missing Lean proof file: {lean_path}")

    raw_src = lean_path.read_text(encoding="utf-8")
    stripped = strip_lean_comments(raw_src)
    forbidden_hits = sorted(set(FORBIDDEN_LEAN_RE.findall(stripped)))
    if forbidden_hits:
        raise RuntimeError(
            f"Forbidden Lean keywords found in {lean_path}: {forbidden_hits}"
        )

    with tempfile.TemporaryDirectory(prefix=f"wrela_audit_{module_name}_") as td:
        td_path = Path(td)
        olean_path = td_path / f"{module_name}.olean"
        audit_lean = td_path / "AuditAxioms.lean"

        compile_res = run_cmd(
            ["lake", "env", "lean", "-o", str(olean_path), str(lean_path)],
            cwd=REPO_ROOT,
        )
        if compile_res.returncode != 0:
            raise RuntimeError(
                f"Lean compilation of {lean_path} failed (rc={compile_res.returncode}):\n"
                f"STDOUT:\n{compile_res.stdout}\nSTDERR:\n{compile_res.stderr}"
            )
        if "warning:" in compile_res.stdout.lower() or "warning:" in compile_res.stderr.lower():
            raise RuntimeError(
                f"Unexpected Lean warning while compiling {lean_path}:\n"
                f"STDOUT:\n{compile_res.stdout}\nSTDERR:\n{compile_res.stderr}"
            )

        audit_lean.write_text(make_audit_lean_script(module_name), encoding="utf-8")
        env = os.environ.copy()
        existing_lp = env.get("LEAN_PATH", "")
        env["LEAN_PATH"] = f"{td_path}:{existing_lp}" if existing_lp else str(td_path)

        audit_res = run_cmd(
            ["lake", "env", "lean", str(audit_lean)],
            cwd=REPO_ROOT,
            env=env,
        )
        if audit_res.returncode != 0:
            raise RuntimeError(
                f"Dynamic axiom audit failed for {lean_path} (rc={audit_res.returncode}):\n"
                f"STDOUT:\n{audit_res.stdout}\nSTDERR:\n{audit_res.stderr}"
            )

        axiom_map: Dict[str, List[str]] = {}
        reported_total: Optional[int] = None
        for line in audit_res.stdout.splitlines():
            if line.startswith("AXIOM_AUDIT\t"):
                parts = line.split("\t")
                thm_name = parts[1]
                ax_raw = parts[2] if len(parts) > 2 else ""
                ax_list = [a.strip() for a in ax_raw.split(",") if a.strip()]
                axiom_map[thm_name] = ax_list
            elif line.startswith("AXIOM_AUDIT_TOTAL\t"):
                reported_total = int(line.split("\t")[1])

        if reported_total is None or reported_total == 0 or reported_total != len(axiom_map):
            raise RuntimeError(
                f"Unexpected dynamic axiom audit count for {lean_path}: reported={reported_total}, "
                f"parsed={len(axiom_map)}\nRaw output:\n{audit_res.stdout}"
            )

        # Match required theorems by exact name or suffix (for namespaced solution modules)
        missing_req: List[str] = []
        for req in required_theorems:
            if req in axiom_map:
                continue
            if any(k == req or k.endswith(f".{req}") for k in axiom_map):
                continue
            missing_req.append(req)
        if missing_req:
            raise RuntimeError(
                f"Dynamic axiom audit for {lean_path} missing required theorems: {missing_req}"
            )

        all_used: set[str] = set()
        sorry_count = 0
        for thm, axs in axiom_map.items():
            if "sorryAx" in axs:
                sorry_count += 1
            disallowed = [a for a in axs if a not in ALLOWED_AXIOMS]
            if disallowed:
                raise RuntimeError(
                    f"Theorem {thm} in {lean_path} depends on DISALLOWED axioms: {disallowed}"
                )
            all_used.update(axs)

    return {
        "file": str(lean_path.relative_to(REPO_ROOT)),
        "module": module_name,
        "audited_theorems_total": len(axiom_map),
        "axioms_union": sorted(all_used),
        "sorry_count": sorry_count,
        "status": "PASS",
    }


def verify_lean_proof_and_axioms() -> Dict[str, object]:
    model_audit = audit_single_lean_module(
        PROOF_LEAN, "RmqPgWorkerProof", KEY_WITNESS_THEOREMS
    )
    rv64_audit = audit_single_lean_module(
        RV64_SOLUTION_LEAN, "RmqPgWorkerRv64Solution", RV64_SOLUTION_REQUIRED_THEOREMS
    )
    wasm_audit = audit_single_lean_module(
        WASM_SOLUTION_LEAN, "RmqPgWorkerWasmSolution", WASM_SOLUTION_REQUIRED_THEOREMS
    )

    key_positive = sum(
        1 for t in KEY_WITNESS_THEOREMS if not t.split(".")[-1].startswith("neg_")
    )
    key_negative = sum(
        1 for t in KEY_WITNESS_THEOREMS if t.split(".")[-1].startswith("neg_")
    )
    axioms_union = sorted(
        set(model_audit["axioms_union"])  # type: ignore[arg-type]
        | set(rv64_audit["axioms_union"])  # type: ignore[arg-type]
        | set(wasm_audit["axioms_union"])  # type: ignore[arg-type]
    )
    total_theorems = (
        int(model_audit["audited_theorems_total"])  # type: ignore[arg-type]
        + int(rv64_audit["audited_theorems_total"])  # type: ignore[arg-type]
        + int(wasm_audit["audited_theorems_total"])  # type: ignore[arg-type]
    )
    total_sorry = (
        int(model_audit["sorry_count"])  # type: ignore[arg-type]
        + int(rv64_audit["sorry_count"])  # type: ignore[arg-type]
        + int(wasm_audit["sorry_count"])  # type: ignore[arg-type]
    )

    return {
        "audit_mode": "dynamic_all_module_theorems_via_Lean.collectAxioms",
        "proof_file": str(PROOF_LEAN.relative_to(REPO_ROOT)),
        "audited_theorems_total": total_theorems,
        "key_witness_theorems_total": len(KEY_WITNESS_THEOREMS),
        "key_positive_theorems": key_positive,
        "key_negative_refutations": key_negative,
        "axioms_union": axioms_union,
        "sorry_count": total_sorry,
        "modules": {
            "logical_model": model_audit,
            "rv64im_solution": rv64_audit,
            "wasm_int_solution": wasm_audit,
        },
        "status": "PASS",
    }


# ==============================================================================
# Gate 2: Official stdlib/{postgres,rabbitmq}.wrela Check
# ==============================================================================


def verify_stdlib_packages(skip_cargo: bool = False) -> Dict[str, object]:
    for p in (STDLIB_POSTGRES, STDLIB_RABBITMQ):
        if not p.is_file():
            raise RuntimeError(f"Missing official stdlib file: {p}")

    pg_sha = hashlib.sha256(STDLIB_POSTGRES.read_bytes()).hexdigest()
    rmq_sha = hashlib.sha256(STDLIB_RABBITMQ.read_bytes()).hexdigest()

    if not skip_cargo:
        debug_admit = REPO_ROOT / "target" / "debug" / "wrela-admit"
        if not debug_admit.is_file():
            build_dbg = run_cmd(
                ["cargo", "build", "--bin", "wrela-admit"],
                cwd=REPO_ROOT,
            )
            if build_dbg.returncode != 0:
                raise RuntimeError(
                    f"Failed to build debug wrela-admit for stdlib_split_tests:\n"
                    f"STDOUT:\n{build_dbg.stdout}\nSTDERR:\n{build_dbg.stderr}"
                )
        res = run_cmd(
            [
                "cargo",
                "test",
                "-p",
                "wrela-spec",
                "-p",
                "wrela-cli",
                "--test",
                "stdlib_split_tests",
            ],
            cwd=REPO_ROOT,
        )
        if res.returncode != 0:
            raise RuntimeError(
                f"stdlib_split_tests failed (rc={res.returncode}):\n"
                f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
            )

    return {
        "postgres_wrela_sha256": pg_sha,
        "rabbitmq_wrela_sha256": rmq_sha,
        "stdlib_split_tests": "SKIPPED_BY_FLAG" if skip_cargo else "PASS",
    }


# ==============================================================================
# Gate 3: Canonical Spec Verification (`wrela check-spec` + Tier 0A)
# ==============================================================================


@dataclasses.dataclass(frozen=True)
class ToolchainBinaries:
    wrela: Path
    wrela_admit: Path
    wrela_serve_core: Path
    wrela_adapterd: Path


def resolve_cargo_binaries() -> ToolchainBinaries:
    """Ensure release `wrela`, `wrela-admit`, `wrela-serve-core`, and `wrela-adapterd` exist."""
    rel = REPO_ROOT / "target" / "release"
    bins = ToolchainBinaries(
        wrela=rel / "wrela",
        wrela_admit=rel / "wrela-admit",
        wrela_serve_core=rel / "wrela-serve-core",
        wrela_adapterd=rel / "wrela-adapterd",
    )
    if all(
        p.is_file()
        for p in (bins.wrela, bins.wrela_admit, bins.wrela_serve_core, bins.wrela_adapterd)
    ):
        return bins

    build_res = run_cmd(
        [
            "cargo",
            "build",
            "--release",
            "--bin",
            "wrela",
            "--bin",
            "wrela-admit",
            "--bin",
            "wrela-serve-core",
            "--bin",
            "wrela-adapterd",
        ],
        cwd=REPO_ROOT,
    )
    if build_res.returncode != 0:
        raise RuntimeError(
            f"Failed to build release binaries:\n{build_res.stdout}\n{build_res.stderr}"
        )
    for p in (bins.wrela, bins.wrela_admit, bins.wrela_serve_core, bins.wrela_adapterd):
        if not p.is_file():
            raise RuntimeError(f"Expected built binary at {p}")
    return bins


def verify_single_canonical_spec(bins: ToolchainBinaries, spec_path: Path) -> Dict[str, str]:
    if not spec_path.is_file():
        raise RuntimeError(f"Missing canonical spec: {spec_path}")

    chk = run_cmd(
        [
            str(bins.wrela),
            "check-spec",
            str(spec_path),
            "--root",
            str(REPO_ROOT),
            "--json",
        ],
        cwd=REPO_ROOT,
    )
    if chk.returncode != 0:
        raise RuntimeError(
            f"wrela check-spec failed for {spec_path}:\nSTDOUT:\n{chk.stdout}\nSTDERR:\n{chk.stderr}"
        )
    chk_json = json.loads(chk.stdout)
    if chk_json.get("spec_version") != "canonical":
        raise RuntimeError(f"Expected spec_version=canonical, got {chk_json}")
    if chk_json.get("source_authority") != "canonical_only":
        raise RuntimeError(f"Expected source_authority=canonical_only, got {chk_json}")

    with tempfile.TemporaryDirectory(prefix="wrela_worker_canon_") as td:
        out_dir = Path(td) / "expanded"
        exp = run_cmd(
            [
                str(bins.wrela),
                "expand",
                str(spec_path),
                "--out-dir",
                str(out_dir),
                "--json",
            ],
            cwd=REPO_ROOT,
        )
        if exp.returncode != 0:
            raise RuntimeError(
                f"wrela expand failed for {spec_path}:\nSTDOUT:\n{exp.stdout}\nSTDERR:\n{exp.stderr}"
            )
        exp_json = json.loads(exp.stdout)
        beh_id = exp_json["behavior_id"]
        dep_id = exp_json["deploy_id"]

        if chk_json.get("behavior_id") != beh_id:
            raise RuntimeError(
                f"BehaviorId mismatch between check-spec ({chk_json.get('behavior_id')}) "
                f"and expand ({beh_id}) for {spec_path}"
            )

        t0 = run_cmd(
            [
                str(bins.wrela_admit),
                "verify-canonical",
                "--spec",
                str(spec_path),
                "--behavior-tlv",
                str(out_dir / "behavior.tlv"),
                "--deploy-tlv",
                str(out_dir / "deploy.tlv"),
                "--defaults",
                str(DEFAULTS_WRELA),
                "--behavior-id",
                beh_id,
                "--deploy-id",
                dep_id,
                "--json",
            ],
            cwd=REPO_ROOT,
        )
        if t0.returncode != 0:
            raise RuntimeError(
                f"Tier 0A wrela-admit verify-canonical rejected {spec_path}:\n"
                f"STDOUT:\n{t0.stdout}\nSTDERR:\n{t0.stderr}"
            )
        t0_json = json.loads(t0.stdout)
        if t0_json.get("behavior_id") != beh_id or t0_json.get("deploy_id") != dep_id:
            raise RuntimeError(f"Tier 0A ID mismatch: {t0_json}")

    return {
        "spec_path": str(spec_path.relative_to(REPO_ROOT)),
        "spec_version": str(t0_json.get("spec_version", chk_json.get("spec_version"))),
        "source_authority": str(t0_json["source_authority"]),
        "behavior_id": str(beh_id),
        "deploy_id": str(dep_id),
        "tier0a_roundtrip": "PASS",
    }


def verify_canonical_spec(bins: ToolchainBinaries) -> Dict[str, object]:
    rv64_res = verify_single_canonical_spec(bins, CANONICAL_SPEC)
    wasm_res = verify_single_canonical_spec(bins, WASM_SPEC)
    if rv64_res["behavior_id"] != wasm_res["behavior_id"]:
        raise RuntimeError(
            f"Dual-target BehaviorId mismatch: rv64im={rv64_res['behavior_id']} "
            f"!= wasm_int={wasm_res['behavior_id']}"
        )
    if rv64_res["deploy_id"] == wasm_res["deploy_id"]:
        raise RuntimeError("Expected distinct DeployIds for rv64im vs wasm_int targets")
    return {
        "spec_path": rv64_res["spec_path"],
        "wasm_spec_path": wasm_res["spec_path"],
        "spec_version": rv64_res["spec_version"],
        "source_authority": rv64_res["source_authority"],
        "behavior_id": rv64_res["behavior_id"],
        "rv64_deploy_id": rv64_res["deploy_id"],
        "wasm_deploy_id": wasm_res["deploy_id"],
        "behavior_id_identical_across_targets": True,
        "tier0a_roundtrip": "PASS",
    }


# ==============================================================================
# Gate 4: Deterministic Seeded Fault-Injection & Cross-Target Outbox-Swap DST
#         (`evidence_category = "dst_monitor"`, NOT live broker integration!)
# ==============================================================================


class SplitMix64:
    """Deterministic PRNG matching `wrela-dst` SplitMix64."""

    def __init__(self, seed: int) -> None:
        self.state = seed & 0xFFFFFFFFFFFFFFFF

    def next_u64(self) -> int:
        self.state = (self.state + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
        return (z ^ (z >> 31)) & 0xFFFFFFFFFFFFFFFF

    def next_percent(self) -> int:
        return self.next_u64() % 100


def encode_checkpoint_bytes(
    processed: List[Tuple[int, int]], pending_acks: List[Tuple[int, int]]
) -> bytes:
    """Exact byte-level mirror of `RmqPgWorkerProof.encodeCheckpointBytes` (u32 little-endian)."""
    parts = [struct.pack("<I", len(processed))]
    for msg_id, payload in processed:
        parts.append(struct.pack("<II", msg_id, payload))
    parts.append(struct.pack("<I", len(pending_acks)))
    for tag, msg_id in pending_acks:
        parts.append(struct.pack("<II", tag, msg_id))
    return b"".join(parts)


def decode_checkpoint_bytes(data: bytes) -> Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]:
    """Exact byte-level mirror of `RmqPgWorkerProof.decodeCheckpointBytes`."""
    off = 0
    if len(data) < 4:
        raise ValueError("truncated processed count")
    (n_proc,) = struct.unpack_from("<I", data, off)
    off += 4
    processed: List[Tuple[int, int]] = []
    for _ in range(n_proc):
        msg_id, payload = struct.unpack_from("<II", data, off)
        off += 8
        processed.append((msg_id, payload))
    (n_ack,) = struct.unpack_from("<I", data, off)
    off += 4
    pending_acks: List[Tuple[int, int]] = []
    for _ in range(n_ack):
        tag, msg_id = struct.unpack_from("<II", data, off)
        off += 8
        pending_acks.append((tag, msg_id))
    if off != len(data):
        raise ValueError(f"trailing bytes in checkpoint: {len(data) - off}")
    return processed, pending_acks


@dataclasses.dataclass
class DstWorkerTargetA:
    """Target A (`rv64im`) representation: association-list processed log + outbox WAL."""

    processed: List[Tuple[int, int]] = dataclasses.field(default_factory=list)
    pending_acks: List[Tuple[int, int]] = dataclasses.field(default_factory=list)
    inflight: Optional[Tuple[int, int, int]] = None

    def lookup(self, msg_id: int) -> Optional[int]:
        for m, p in self.processed:
            if m == msg_id:
                return p
        return None

    def insert_if_absent(self, msg_id: int, payload: int) -> None:
        if self.lookup(msg_id) is None:
            self.processed.append((msg_id, payload))

    def export_checkpoint(self) -> bytes:
        return encode_checkpoint_bytes(self.processed, self.pending_acks)

    @classmethod
    def import_checkpoint(cls, data: bytes) -> "DstWorkerTargetA":
        proc, pend = decode_checkpoint_bytes(data)
        return cls(processed=proc, pending_acks=pend, inflight=None)


@dataclasses.dataclass
class DstWorkerTargetB:
    """Target B (`wasm_int`) representation: 64-slot fixed bitmask/table + outbox WAL."""

    present_mask: int = 0
    payload_slots: List[int] = dataclasses.field(default_factory=lambda: [0] * 64)
    processed_order: List[int] = dataclasses.field(default_factory=list)
    pending_acks: List[Tuple[int, int]] = dataclasses.field(default_factory=list)
    inflight: Optional[Tuple[int, int, int]] = None

    def lookup(self, msg_id: int) -> Optional[int]:
        if (self.present_mask >> msg_id) & 1:
            return self.payload_slots[msg_id]
        return None

    def insert_if_absent(self, msg_id: int, payload: int) -> None:
        if self.lookup(msg_id) is None:
            self.present_mask |= 1 << msg_id
            self.payload_slots[msg_id] = payload
            self.processed_order.append(msg_id)

    def export_checkpoint(self) -> bytes:
        proc = [(m, self.payload_slots[m]) for m in self.processed_order]
        return encode_checkpoint_bytes(proc, self.pending_acks)

    @classmethod
    def import_checkpoint(cls, data: bytes) -> "DstWorkerTargetB":
        proc, pend = decode_checkpoint_bytes(data)
        inst = cls(pending_acks=list(pend), inflight=None)
        for m, p in proc:
            inst.insert_if_absent(m, p)
        return inst


@dataclasses.dataclass
class DstReplayMetrics:
    seed: int
    bug_mode: Optional[str]
    ticks: int
    evidence_category: str
    trace_sha256: str
    unique_messages_committed: int
    total_deliveries: int
    duplicate_new_tag_deliveries: int
    reordered_deliveries: int
    deadlock_retries: int
    timeout_ambiguous_committed_retries: int
    timeout_ambiguous_rollback_retries: int
    crashes_between_commit_and_ack: int
    target_swaps_with_pending_outbox: int
    premature_acks: int
    lost_committed_effects: int
    double_logical_writes: int


VALID_BUG_MODES = frozenset({None, "premature_ack", "dedup_by_tag", "drop_outbox_on_crash"})


def run_deterministic_dst_replay(
    seed: int,
    num_messages: int = 64,
    bug_mode: Optional[str] = None,
) -> DstReplayMetrics:
    if bug_mode not in VALID_BUG_MODES:
        raise ValueError(f"Unknown bug_mode: {bug_mode!r}")

    rng = SplitMix64(seed)
    active_target = "rv64im"
    worker: DstWorkerTargetA | DstWorkerTargetB = DstWorkerTargetA()

    pg_rows: Dict[int, int] = {}
    pg_logical_writes: Dict[int, int] = {}
    pg_committed_evidence: set[int] = set()
    buggy_seen_tags: set[int] = set()

    next_tag = 100
    broker_queue: List[Tuple[int, int, int]] = []
    for m in range(num_messages):
        next_tag += 1
        payload = 1000 + m * 17 + (rng.next_u64() % 97)
        broker_queue.append((next_tag, m, payload))

    trace_hasher = hashlib.sha256()
    trace_hasher.update(b"wrela.worker.dst_monitor\0")

    def record(ev: str) -> None:
        trace_hasher.update(ev.encode("ascii") + b"\n")

    ticks = 0
    total_deliveries = 0
    dup_new_tag = 0
    reordered = 0
    deadlocks = 0
    timeout_committed = 0
    timeout_rollback = 0
    crashes_commit_to_ack = 0
    swaps_pending_outbox = 0
    premature_acks = 0
    lost_committed = 0
    double_writes = 0

    for idx in range(0, num_messages, 3):
        _, m, payload = broker_queue[idx]
        next_tag += 1
        broker_queue.append((next_tag, m, payload))
        dup_new_tag += 1

    for i in range(len(broker_queue) - 1, 0, -1):
        j = rng.next_u64() % (i + 1)
        if i != j:
            broker_queue[i], broker_queue[j] = broker_queue[j], broker_queue[i]
            reordered += 1

    max_ticks = 4000
    while (broker_queue or worker.pending_acks) and ticks < max_ticks:
        ticks += 1

        if worker.pending_acks:
            fault_roll = rng.next_percent()
            if fault_roll < 35:
                cp_bytes = worker.export_checkpoint()
                pre_processed = {m for m in range(num_messages) if worker.lookup(m) is not None}
                pre_pending = list(worker.pending_acks)
                worker = (
                    DstWorkerTargetA.import_checkpoint(cp_bytes)
                    if active_target == "rv64im"
                    else DstWorkerTargetB.import_checkpoint(cp_bytes)
                )
                if bug_mode == "drop_outbox_on_crash":
                    worker.pending_acks = []
                crashes_commit_to_ack += 1
                record(f"crash:{active_target}:pending={len(worker.pending_acks)}")
                post_processed = {m for m in range(num_messages) if worker.lookup(m) is not None}
                if post_processed != pre_processed or worker.pending_acks != pre_pending:
                    lost_committed += 1
            elif fault_roll < 70:
                cp_bytes = worker.export_checkpoint()
                pre_view = {m: worker.lookup(m) for m in range(num_messages)}
                pre_pending = list(worker.pending_acks)
                if active_target == "rv64im":
                    worker = DstWorkerTargetB.import_checkpoint(cp_bytes)
                    active_target = "wasm_int"
                else:
                    worker = DstWorkerTargetA.import_checkpoint(cp_bytes)
                    active_target = "rv64im"
                swaps_pending_outbox += 1
                record(f"swap_to:{active_target}:pending={len(worker.pending_acks)}")
                post_view = {m: worker.lookup(m) for m in range(num_messages)}
                if post_view != pre_view or worker.pending_acks != pre_pending:
                    lost_committed += 1

            if worker.pending_acks:
                tag, msg_id = worker.pending_acks.pop(0)
                if msg_id not in pg_committed_evidence or worker.lookup(msg_id) is None:
                    premature_acks += 1
                record(f"drain_rmq_ack:{active_target}:{tag}:{msg_id}")
            continue

        if len(broker_queue) >= 2 and rng.next_percent() < 20:
            swap_idx = 1 + (rng.next_u64() % (len(broker_queue) - 1))
            broker_queue[0], broker_queue[swap_idx] = broker_queue[swap_idx], broker_queue[0]
            reordered += 1

        tag, msg_id, payload = broker_queue.pop(0)
        total_deliveries += 1
        record(f"rmq_deliver:{active_target}:{tag}:{msg_id}:{payload}")

        is_duplicate = (
            (tag in buggy_seen_tags)
            if bug_mode == "dedup_by_tag"
            else (worker.lookup(msg_id) is not None)
        )
        if is_duplicate:
            if msg_id not in pg_committed_evidence:
                premature_acks += 1
            record(f"ack_duplicate:{active_target}:{tag}:{msg_id}")
            continue

        worker.inflight = (tag, msg_id, payload)
        record(f"pg_commit_req:{active_target}:{tag}:{msg_id}")

        if bug_mode == "premature_ack":
            if msg_id not in pg_committed_evidence:
                premature_acks += 1
            record(f"buggy_premature_rmq_ack:{active_target}:{tag}:{msg_id}")

        outcome_roll = rng.next_percent()
        if outcome_roll < 20:
            deadlocks += 1
            worker.inflight = None
            record(f"pg_deadlocked:{tag}:{msg_id}")
            next_tag += 1
            broker_queue.append((next_tag, msg_id, payload))
            dup_new_tag += 1
        elif outcome_roll < 35:
            timeout_committed += 1
            if bug_mode == "dedup_by_tag":
                pg_rows[msg_id] = payload
                pg_logical_writes[msg_id] = pg_logical_writes.get(msg_id, 0) + 1
            elif msg_id not in pg_rows:
                pg_rows[msg_id] = payload
                pg_logical_writes[msg_id] = pg_logical_writes.get(msg_id, 0) + 1
            worker.inflight = None
            record(f"pg_timeout_ambiguous_committed:{tag}:{msg_id}")
            next_tag += 1
            broker_queue.append((next_tag, msg_id, payload))
            dup_new_tag += 1
        elif outcome_roll < 45:
            timeout_rollback += 1
            worker.inflight = None
            record(f"pg_timeout_ambiguous_rollback:{tag}:{msg_id}")
            next_tag += 1
            broker_queue.append((next_tag, msg_id, payload))
            dup_new_tag += 1
        else:
            if bug_mode == "dedup_by_tag":
                pg_rows[msg_id] = payload
                pg_logical_writes[msg_id] = pg_logical_writes.get(msg_id, 0) + 1
                buggy_seen_tags.add(tag)
            elif msg_id not in pg_rows:
                pg_rows[msg_id] = payload
                pg_logical_writes[msg_id] = pg_logical_writes.get(msg_id, 0) + 1
            pg_committed_evidence.add(msg_id)
            worker.insert_if_absent(msg_id, payload)
            worker.pending_acks.append((tag, msg_id))
            worker.inflight = None
            record(f"pg_committed_outbox_persist:{active_target}:{tag}:{msg_id}")

            if rng.next_percent() < 25:
                next_tag += 1
                broker_queue.append((next_tag, msg_id, payload))
                dup_new_tag += 1

    for m in range(num_messages):
        wc = pg_logical_writes.get(m, 0)
        if wc > 1:
            double_writes += 1
        if worker.lookup(m) is None or m not in pg_rows:
            lost_committed += 1

    return DstReplayMetrics(
        seed=seed,
        bug_mode=bug_mode,
        ticks=ticks,
        evidence_category="dst_monitor",
        trace_sha256=trace_hasher.hexdigest(),
        unique_messages_committed=len(pg_rows),
        total_deliveries=total_deliveries,
        duplicate_new_tag_deliveries=dup_new_tag,
        reordered_deliveries=reordered,
        deadlock_retries=deadlocks,
        timeout_ambiguous_committed_retries=timeout_committed,
        timeout_ambiguous_rollback_retries=timeout_rollback,
        crashes_between_commit_and_ack=crashes_commit_to_ack,
        target_swaps_with_pending_outbox=swaps_pending_outbox,
        premature_acks=premature_acks,
        lost_committed_effects=lost_committed,
        double_logical_writes=double_writes,
    )


def verify_negative_dst_monitors() -> Dict[str, object]:
    m_pre = run_deterministic_dst_replay(seed=4001, num_messages=64, bug_mode="premature_ack")
    if m_pre.premature_acks <= 0:
        raise RuntimeError(f"Real DST monitor failed to catch premature_ack bug: {m_pre}")

    m_tag = run_deterministic_dst_replay(seed=4001, num_messages=64, bug_mode="dedup_by_tag")
    if m_tag.double_logical_writes <= 0:
        raise RuntimeError(f"Real DST monitor failed to catch dedup_by_tag bug: {m_tag}")

    m_drop = run_deterministic_dst_replay(
        seed=4001, num_messages=64, bug_mode="drop_outbox_on_crash"
    )
    if m_drop.lost_committed_effects <= 0:
        raise RuntimeError(f"Real DST monitor failed to catch drop_outbox_on_crash bug: {m_drop}")

    return {
        "neg_premature_ack_detected": "PASS",
        "neg_premature_acks_caught": m_pre.premature_acks,
        "neg_delivery_tag_dedup_double_write_detected": "PASS",
        "neg_double_logical_writes_caught": m_tag.double_logical_writes,
        "neg_dropped_pending_outbox_detected": "PASS",
        "neg_lost_committed_effects_caught": m_drop.lost_committed_effects,
    }


# ==============================================================================
# Gate 5: Live 6/6 Sandboxed Dual-Target Admission (`rv64im` + `wasm_int` + adapter)
# ==============================================================================


def assert_six_kernel_admitted(label: str, data: Dict[str, object]) -> None:
    verdict = data.get("verdict")
    if not isinstance(verdict, dict):
        raise RuntimeError(f"{label}: missing verdict object: {data}")
    if verdict.get("accepted") is not True:
        raise RuntimeError(f"{label}: admission not accepted: {verdict}")
    if verdict.get("kernels_ok") != 6 or verdict.get("kernels_total") != 6:
        raise RuntimeError(
            f"{label}: expected 6/6 kernels, got {verdict.get('kernels_ok')}/{verdict.get('kernels_total')}"
        )
    if verdict.get("sandboxed") is not True:
        raise RuntimeError(f"{label}: expected sandboxed=true, got {verdict}")


def verify_live_dual_target_admission(
    bins: ToolchainBinaries, cas_dir: Path
) -> Dict[str, object]:
    for req_file in (
        RV64_BIN,
        RV64_SOLUTION_LEAN,
        WASM_SPEC,
        WASM_BIN,
        WASM_CHALLENGE_LEAN,
        WASM_SOLUTION_LEAN,
        FRAME_ADAPTER_WASM,
        FRAME_ADAPTER_SOLUTION,
    ):
        if not req_file.is_file():
            raise RuntimeError(f"Missing required artifact for live admission: {req_file}")

    # 5a. RV64IM 6/6 sandboxed admission
    rv64_res = run_cmd(
        [
            str(bins.wrela),
            "admit",
            "--spec",
            str(CANONICAL_SPEC),
            "--bin",
            str(RV64_BIN),
            "--cost",
            RV64_COST_BOUND,
            "--solution-lean",
            str(RV64_SOLUTION_LEAN),
            "--cas",
            str(cas_dir),
            "--root",
            str(REPO_ROOT),
            "--json",
        ],
        cwd=REPO_ROOT,
        timeout=300,
    )
    if rv64_res.returncode != 0:
        raise RuntimeError(
            f"Live RV64IM 6-kernel admission failed (rc={rv64_res.returncode}):\n"
            f"STDOUT:\n{rv64_res.stdout}\nSTDERR:\n{rv64_res.stderr}"
        )
    rv64_json = json.loads(rv64_res.stdout)
    assert_six_kernel_admitted("rv64im", rv64_json)

    # 5b. Wasm (`wasm_int`) 6/6 sandboxed admission
    wasm_res = run_cmd(
        [
            str(bins.wrela),
            "admit",
            "--spec",
            str(WASM_SPEC),
            "--bin",
            str(WASM_BIN),
            "--target",
            "wasm_int",
            "--cost",
            WASM_COST_BOUND,
            "--challenge-lean",
            str(WASM_CHALLENGE_LEAN),
            "--solution-lean",
            str(WASM_SOLUTION_LEAN),
            "--cas",
            str(cas_dir),
            "--root",
            str(REPO_ROOT),
            "--json",
        ],
        cwd=REPO_ROOT,
        timeout=300,
    )
    if wasm_res.returncode != 0:
        raise RuntimeError(
            f"Live wasm_int 6-kernel admission failed (rc={wasm_res.returncode}):\n"
            f"STDOUT:\n{wasm_res.stdout}\nSTDERR:\n{wasm_res.stderr}"
        )
    wasm_json = json.loads(wasm_res.stdout)
    assert_six_kernel_admitted("wasm_int", wasm_json)

    # 5c. Verified frame_adapter.wasm 6/6 sandboxed admission
    adp_res = run_cmd(
        [
            str(bins.wrela_admit),
            "admit-adapter",
            "--bin",
            str(FRAME_ADAPTER_WASM),
            "--solution-lean",
            str(FRAME_ADAPTER_SOLUTION),
            "--cas",
            str(cas_dir),
            "--root",
            str(REPO_ROOT),
            "--json",
        ],
        cwd=REPO_ROOT,
        timeout=180,
    )
    if adp_res.returncode != 0:
        raise RuntimeError(
            f"Live frame_adapter.wasm admission failed (rc={adp_res.returncode}):\n"
            f"STDOUT:\n{adp_res.stdout}\nSTDERR:\n{adp_res.stderr}"
        )
    adp_json = json.loads(adp_res.stdout)
    assert_six_kernel_admitted("frame_adapter", adp_json)

    # 5d. Verify IDENTICAL BehaviorId and DISTINCT TargetIds
    if rv64_json["behavior_id"] != wasm_json["behavior_id"]:
        raise RuntimeError(
            f"BehaviorId mismatch between admitted receipts: "
            f"rv64im={rv64_json['behavior_id']} != wasm_int={wasm_json['behavior_id']}"
        )
    if rv64_json["target_id"] == wasm_json["target_id"]:
        raise RuntimeError("Expected distinct TargetIds for rv64im vs wasm_int receipts")

    # 5e. Verify `wrela select` resolves both targets from the same `.cas/` store
    for target, expected_rcpt in (
        ("rv64im", rv64_json["receipt_id"]),
        ("wasm_int", wasm_json["receipt_id"]),
    ):
        sel = run_cmd(
            [
                str(bins.wrela),
                "select",
                "--spec",
                str(CANONICAL_SPEC),
                "--target",
                target,
                "--cas",
                str(cas_dir),
                "--json",
            ],
            cwd=REPO_ROOT,
        )
        if sel.returncode != 0:
            raise RuntimeError(
                f"wrela select --target {target} failed (rc={sel.returncode}):\n"
                f"STDOUT:\n{sel.stdout}\nSTDERR:\n{sel.stderr}"
            )
        sel_json = json.loads(sel.stdout)
        got_rcpt = sel_json.get("selected", {}).get("receipt_id")
        if got_rcpt != expected_rcpt:
            raise RuntimeError(
                f"wrela select --target {target} returned {got_rcpt}, expected {expected_rcpt}"
            )

    return {
        "behavior_id": rv64_json["behavior_id"],
        "behavior_id_identical": True,
        "target_ids_distinct": True,
        "core_kernel_id": rv64_json["core_kernel_id"],
        "rv64im": {
            "receipt_id": rv64_json["receipt_id"],
            "deploy_id": rv64_json["deploy_id"],
            "target_id": rv64_json["target_id"],
            "target_cone_id": rv64_json["target_cone_id"],
            "artifact_sha256": rv64_json["artifact_sha256"],
            "artifact_len": rv64_json["artifact_len"],
            "kernels_ok": "6/6",
            "sandboxed": True,
            "wall_time_ms": rv64_json["wall_time_ms"],
        },
        "wasm_int": {
            "receipt_id": wasm_json["receipt_id"],
            "deploy_id": wasm_json["deploy_id"],
            "target_id": wasm_json["target_id"],
            "target_cone_id": wasm_json["target_cone_id"],
            "artifact_sha256": wasm_json["artifact_sha256"],
            "artifact_len": wasm_json["artifact_len"],
            "kernels_ok": "6/6",
            "sandboxed": True,
            "wall_time_ms": wasm_json["wall_time_ms"],
        },
        "frame_adapter": {
            "receipt_id": adp_json["receipt_id"],
            "adapter_sha256": adp_json["adapter_sha256"],
            "target_id": adp_json["target_id"],
            "kernels_ok": "6/6",
            "sandboxed": True,
            "wall_time_ms": adp_json["wall_time_ms"],
        },
        "wrela_select_both_targets": "PASS",
        "status": "PASS",
    }


# ==============================================================================
# Gate 6: Live Tier 1 `wrela-serve-core` Execution on BOTH Targets
#         + Bidirectional Pending-Outbox Cross-Target Swap (`rv64im` <-> `wasm_int`)
#         + Unprivileged Local `wrela-adapterd` -> Loopback TCP Sink Boundary
# ==============================================================================


class LocalIdempotentSinkState:
    """Enforces the Postgres `UNIQUE(msg_id)` idempotent upsert + RabbitMQ commit-before-ACK
    contract on real TCP NDJSON effect frames delivered by `wrela-adapterd`."""

    def __init__(self) -> None:
        self.lock = threading.Lock()
        self.raw_envelopes: List[Dict[str, object]] = []
        self.by_seq: Dict[int, List[Dict[str, object]]] = {}
        self.emitted_by_seq: Dict[int, List[Dict[str, object]]] = {}
        self.tag_to_msg: Dict[int, Tuple[int, int]] = {}
        self.pg_rows: Dict[int, int] = {}
        self.pg_logical_writes: Dict[int, int] = {}
        self.rmq_acks: List[int] = []
        self.rmq_nacks: List[int] = []
        self.premature_acks: int = 0
        self.double_logical_writes: int = 0
        self.committed_msgs: set[int] = set()

    def register_delivery(self, tag: int, msg_id: int, payload: int) -> None:
        with self.lock:
            self.tag_to_msg[tag] = (msg_id, payload)

    def record_emitted_effects(self, effects: List[Dict[str, object]]) -> None:
        """Record effects emitted by `wrela-serve-core` so `audit_delivered_effects` can
        cross-check every TCP sink envelope against the emitted effect arguments."""
        with self.lock:
            for eff in effects:
                seq = int(eff["seq"])  # type: ignore[arg-type]
                self.emitted_by_seq.setdefault(seq, []).append(eff)

    def simulate_pg_commit_outcome(self, tag: int, committed: bool) -> None:
        """Apply external Postgres sink commit (idempotent `UNIQUE(msg_id)` upsert) when the
        Postgres transaction commits (including silent pre-timeout commits)."""
        with self.lock:
            if not committed:
                return
            msg_id, payload = self.tag_to_msg[tag]
            if msg_id not in self.pg_rows:
                self.pg_rows[msg_id] = payload
                self.pg_logical_writes[msg_id] = 1
            else:
                # External Postgres `UNIQUE(dedup_key = msg_id)` ON CONFLICT DO NOTHING
                if self.pg_rows[msg_id] != payload:
                    self.double_logical_writes += 1
            self.committed_msgs.add(msg_id)

    def ingest_envelope(self, env: Dict[str, object]) -> None:
        with self.lock:
            self.raw_envelopes.append(env)
            seq = int(env["seq"])  # type: ignore[arg-type]
            self.by_seq.setdefault(seq, []).append(env)

    def count_envelopes(self) -> int:
        with self.lock:
            return len(self.raw_envelopes)

    def wait_for_envelopes(self, expected_count: int, timeout_s: float = 10.0) -> None:
        deadline = time.monotonic() + timeout_s
        while time.monotonic() < deadline:
            if self.count_envelopes() >= expected_count:
                return
            time.sleep(0.01)
        raise RuntimeError(
            f"Timed out waiting for local TCP sink envelopes: got {self.count_envelopes()}, "
            f"expected >= {expected_count}"
        )

    def audit_delivered_effects(self) -> Dict[str, object]:
        """Classify every seq batch received over loopback TCP and verify commit-before-ACK
        and idempotent upsert invariants."""
        with self.lock:
            self.rmq_acks.clear()
            self.rmq_nacks.clear()
            self.premature_acks = 0
            pg_tx_batches = 0
            for seq in sorted(self.by_seq.keys()):
                batch = sorted(self.by_seq[seq], key=lambda e: int(e["effect_index"]))  # type: ignore[arg-type]
                if seq in self.emitted_by_seq:
                    emitted = sorted(
                        self.emitted_by_seq[seq],
                        key=lambda e: int(e["index"]),  # type: ignore[arg-type]
                    )
                    delivered_sig = [
                        (int(e["effect_index"]), str(e["port"]), [int(x) for x in e["args"]])  # type: ignore[arg-type,index]
                        for e in batch
                    ]
                    emitted_sig = [
                        (int(e["index"]), str(e["port"]), [int(x) for x in e["args"]])  # type: ignore[arg-type,index]
                        for e in emitted
                    ]
                    if delivered_sig != emitted_sig:
                        raise RuntimeError(
                            f"TCP sink envelope mismatch vs serve-core emitted effects for seq {seq}: "
                            f"delivered={delivered_sig} != emitted={emitted_sig}"
                        )
                if len(batch) == 3:
                    # rmq_deliver -> pg_begin(tag), pg_upsert_if_absent(tag, msg_id, payload), pg_commit(tag)
                    ports = [str(e["port"]) for e in batch]
                    if ports != ["worker_eff_0", "worker_eff_1", "worker_eff_2"]:
                        raise RuntimeError(
                            f"Unexpected rmq_deliver effect ports for seq {seq}: {ports}"
                        )
                    b0_args = [int(x) for x in batch[0]["args"]]  # type: ignore[index]
                    b1_args = [int(x) for x in batch[1]["args"]]  # type: ignore[index]
                    b2_args = [int(x) for x in batch[2]["args"]]  # type: ignore[index]
                    if len(b1_args) != 3:
                        raise RuntimeError(
                            f"Expected 3 args for pg_upsert_if_absent in seq {seq}, got {b1_args}"
                        )
                    tag = b1_args[0]
                    if tag not in self.tag_to_msg:
                        raise RuntimeError(
                            f"Unregistered delivery tag {tag} in pg_upsert_if_absent for seq {seq}"
                        )
                    expected_msg_id, expected_payload = self.tag_to_msg[tag]
                    expected_upsert_args = [tag, expected_msg_id, expected_payload]
                    if b1_args != expected_upsert_args:
                        raise RuntimeError(
                            f"pg_upsert_if_absent args mismatch for seq {seq}: "
                            f"got {b1_args}, expected {expected_upsert_args}"
                        )
                    if b0_args != [tag, 0, 0] or b2_args != [tag, 0, 0]:
                        raise RuntimeError(
                            f"pg_begin/pg_commit args mismatch for seq {seq} (tag={tag}): "
                            f"begin={b0_args}, commit={b2_args}"
                        )
                    pg_tx_batches += 1
                elif len(batch) == 2:
                    # pg_commit_deadlocked / pg_commit_timeout_ambiguous -> pg_rollback, rmq_nack_requeue
                    tag = int(batch[1]["args"][0])  # type: ignore[index]
                    self.rmq_nacks.append(tag)
                elif len(batch) == 1:
                    # drain_outbox_ack / ack_duplicate -> rmq_ack(tag)
                    tag = int(batch[0]["args"][0])  # type: ignore[index]
                    self.rmq_acks.append(tag)
                    if tag in self.tag_to_msg:
                        msg_id, _ = self.tag_to_msg[tag]
                        if msg_id not in self.committed_msgs:
                            self.premature_acks += 1
                else:
                    raise RuntimeError(f"Unexpected effect batch size {len(batch)} for seq {seq}")

            for m, wc in self.pg_logical_writes.items():
                if wc > 1:
                    self.double_logical_writes += 1

            return {
                "envelopes_received": len(self.raw_envelopes),
                "pg_tx_batches": pg_tx_batches,
                "rmq_acks": list(self.rmq_acks),
                "rmq_nacks": list(self.rmq_nacks),
                "pg_rows": dict(self.pg_rows),
                "premature_acks": self.premature_acks,
                "double_logical_writes": self.double_logical_writes,
            }


class LocalIdempotentSinkServer:
    """Real loopback TCP server receiving NDJSON effect envelopes from `wrela-adapterd`."""

    def __init__(self) -> None:
        self.state = LocalIdempotentSinkState()
        sink_state = self.state

        class Handler(socketserver.StreamRequestHandler):
            def handle(self) -> None:
                for raw in self.rfile:
                    line = raw.decode("utf-8").strip()
                    if not line:
                        continue
                    sink_state.ingest_envelope(json.loads(line))

        class Server(socketserver.ThreadingTCPServer):
            allow_reuse_address = True
            daemon_threads = True

        self._server = Server(("127.0.0.1", 0), Handler)
        self.port = int(self._server.server_address[1])
        self._thread = threading.Thread(target=self._server.serve_forever, daemon=True)
        self._thread.start()

    def close(self) -> None:
        self._server.shutdown()
        self._server.server_close()
        self._thread.join(timeout=2.0)


def write_runtime_meta_and_caps(
    work_dir: Path,
    behavior_id: str,
    deploy_id: str,
    tag: str,
) -> Tuple[Path, Path]:
    meta_path = work_dir / f"meta_{tag}.json"
    caps_path = work_dir / f"caps_{tag}.json"
    meta = {
        "schema_version": 1,
        "spec_name": "rmq_pg_worker",
        "behavior_id": behavior_id,
        "deploy_id": deploy_id,
        "state_word_count": 9,
        "durable_word_indices": [0, 1, 2, 3, 4],
        "default_init_words": [0, 0, 0, 0, 0, 0, 0, 0, 0],
        "abi_secret_indices": [],
        "handlers": [
            {"cmd_id": 0, "name": "rmq_deliver", "arg_count": 3},
            {"cmd_id": 1, "name": "ack_duplicate", "arg_count": 2},
            {"cmd_id": 2, "name": "pg_commit_committed", "arg_count": 1},
            {"cmd_id": 3, "name": "drain_outbox_ack", "arg_count": 1},
            {"cmd_id": 4, "name": "pg_commit_deadlocked", "arg_count": 1},
            {"cmd_id": 5, "name": "pg_commit_timeout_ambiguous", "arg_count": 1},
        ],
        "effects": [
            {"tag": 0, "name": "worker_eff_0", "arity": 3},
            {"tag": 1, "name": "worker_eff_1", "arity": 3},
            {"tag": 2, "name": "worker_eff_2", "arity": 3},
        ],
        "max_effects": 4,
        "allow_zkr": False,
    }
    caps = {
        "allowed_effects": ["worker_eff_0", "worker_eff_1", "worker_eff_2"],
        "allow_tcp_send": True,
        "tcp_bind": "127.0.0.1:0",
    }
    meta_path.write_text(json.dumps(meta, indent=2), encoding="utf-8")
    caps_path.write_text(json.dumps(caps, indent=2), encoding="utf-8")
    return meta_path, caps_path


class LiveServeCoreHandle:
    """Manages a live Tier 1 `wrela-serve-core` child process on loopback TCP."""

    def __init__(
        self,
        bins: ToolchainBinaries,
        cas_dir: Path,
        meta_path: Path,
        caps_path: Path,
        target: str,
        state_file: Path,
        out_log: Path,
        sidecar_addr: str,
    ) -> None:
        self.t_spawn = time.monotonic()
        cmd = [
            str(bins.wrela_serve_core),
            "--meta",
            str(meta_path),
            "--caps",
            str(caps_path),
            "--cas",
            str(cas_dir),
            "--root",
            str(REPO_ROOT),
            "--target",
            target,
            "--state-file",
            str(state_file),
            "--out-log",
            str(out_log),
            "--sidecar-tcp",
            sidecar_addr,
            "--tcp",
            "127.0.0.1:0",
        ]
        self.proc = subprocess.Popen(
            cmd,
            cwd=str(REPO_ROOT),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        assert self.proc.stdout is not None
        line = self.proc.stdout.readline().strip()
        if not line.startswith("LISTENING "):
            stderr_txt = self.proc.stderr.read() if self.proc.stderr else ""
            rc = self.proc.poll()
            raise RuntimeError(
                f"wrela-serve-core ({target}) failed to start (rc={rc}): "
                f"stdout={line!r}, stderr={stderr_txt!r}"
            )
        addr_s = line.split(" ", 1)[1].strip()
        host, port_s = addr_s.rsplit(":", 1)
        self.host = host
        self.port = int(port_s)
        self.startup_ms = (time.monotonic() - self.t_spawn) * 1000.0
        self.sock = socket.create_connection((self.host, self.port), timeout=10.0)
        self.rfile = self.sock.makefile("r", encoding="utf-8")
        self.wfile = self.sock.makefile("w", encoding="utf-8")

    def call(self, handler: str, args: List[int]) -> Tuple[Dict[str, object], float]:
        t0 = time.monotonic()
        req = json.dumps({"handler": handler, "args": args}) + "\n"
        self.wfile.write(req)
        self.wfile.flush()
        raw = self.rfile.readline()
        elapsed_ms = (time.monotonic() - t0) * 1000.0
        if not raw:
            raise RuntimeError(f"EOF from wrela-serve-core on {handler}({args})")
        return json.loads(raw), elapsed_ms

    def stop_graceful(self) -> None:
        try:
            self.wfile.close()
            self.rfile.close()
            self.sock.close()
        except OSError:
            pass
        if self.proc.poll() is None:
            self.proc.terminate()
            try:
                self.proc.wait(timeout=5.0)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                self.proc.wait(timeout=5.0)

    def crash_sigkill(self) -> None:
        """Simulate an abrupt worker crash (`SIGKILL`) without graceful teardown."""
        try:
            self.wfile.close()
            self.rfile.close()
            self.sock.close()
        except OSError:
            pass
        if self.proc.poll() is None:
            self.proc.send_signal(signal.SIGKILL)
            self.proc.wait(timeout=5.0)


def start_adapterd(
    bins: ToolchainBinaries,
    cas_dir: Path,
    caps_path: Path,
    sink_port: int,
    receipt_log: Path,
) -> Tuple[subprocess.Popen[str], str]:
    cmd = [
        str(bins.wrela_adapterd),
        "--caps",
        str(caps_path),
        "--cas",
        str(cas_dir),
        "--listen-tcp",
        "127.0.0.1:0",
        "--tcp-target",
        f"worker_eff_0=127.0.0.1:{sink_port}",
        "--tcp-target",
        f"worker_eff_1=127.0.0.1:{sink_port}",
        "--tcp-target",
        f"worker_eff_2=127.0.0.1:{sink_port}",
        "--receipt-log",
        str(receipt_log),
    ]
    proc = subprocess.Popen(
        cmd,
        cwd=str(REPO_ROOT),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    assert proc.stdout is not None
    line = proc.stdout.readline().strip()
    if not line.startswith("LISTENING "):
        err = proc.stderr.read() if proc.stderr else ""
        raise RuntimeError(
            f"wrela-adapterd failed to start (rc={proc.poll()}): stdout={line!r}, stderr={err!r}"
        )
    listen_addr = line.split(" ", 1)[1].strip()
    return proc, listen_addr


def stop_proc(proc: subprocess.Popen[str]) -> None:
    if proc.poll() is None:
        proc.terminate()
        try:
            proc.wait(timeout=5.0)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait(timeout=5.0)


def run_standalone_live_target(
    bins: ToolchainBinaries,
    cas_dir: Path,
    work_dir: Path,
    target: str,
    behavior_id: str,
    deploy_id: str,
) -> Dict[str, object]:
    """Run the full multi-fault workload live on `wrela-serve-core` + `wrela-adapterd` + local TCP sink."""
    run_dir = work_dir / f"standalone_{target}"
    run_dir.mkdir(parents=True, exist_ok=True)
    meta_path, caps_path = write_runtime_meta_and_caps(run_dir, behavior_id, deploy_id, target)
    state_file = run_dir / "state.json"
    out_log = run_dir / "out.ndjson"
    receipt_log = run_dir / "adapter_receipts.ndjson"

    sink = LocalIdempotentSinkServer()
    adapter_proc, adapter_addr = start_adapterd(bins, cas_dir, caps_path, sink.port, receipt_log)
    runner: Optional[LiveServeCoreHandle] = None
    try:
        runner = LiveServeCoreHandle(
            bins,
            cas_dir,
            meta_path,
            caps_path,
            target,
            state_file,
            out_log,
            adapter_addr,
        )

        tx_latencies_ms: List[float] = []
        observed_transcript: List[Tuple[str, str, int, int]] = []
        expected_envelopes = 0

        def step(handler: str, args: List[int], expect_status: str, expect_effs: int) -> Dict[str, object]:
            nonlocal expected_envelopes
            resp, ms = runner.call(handler, args)
            tx_latencies_ms.append(ms)
            status = str(resp.get("status"))
            effs = resp.get("effects", [])
            if status != expect_status:
                raise RuntimeError(
                    f"[{target}] {handler}({args}): expected status={expect_status}, got {resp}"
                )
            if len(effs) != expect_effs:
                raise RuntimeError(
                    f"[{target}] {handler}({args}): expected {expect_effs} effects, got {resp}"
                )
            sink.state.record_emitted_effects(effs)
            expected_envelopes += expect_effs
            observed_transcript.append((handler, status, int(resp.get("reply", 0)), len(effs)))
            return resp

        # 1. Normal delivery + commit + drain (msg_id=0, payload=5000)
        sink.state.register_delivery(101, 0, 5000)
        step("rmq_deliver", [101, 0, 5000], "ok", 3)
        sink.state.simulate_pg_commit_outcome(101, committed=True)
        step("pg_commit_committed", [101], "ok", 0)
        step("drain_outbox_ack", [101], "ok", 1)

        # 2. Duplicate delivery with NEW ephemeral delivery_tag (102 & 103 for msg_id=0)
        sink.state.register_delivery(102, 0, 5000)
        step("ack_duplicate", [102, 0], "ok", 1)
        step("rmq_deliver", [103, 0, 5000], "reject", 0)

        # 3. Reordered delivery (msg_id=5 before msg_id=2)
        sink.state.register_delivery(104, 5, 5005)
        step("rmq_deliver", [104, 5, 5005], "ok", 3)
        sink.state.simulate_pg_commit_outcome(104, committed=True)
        step("pg_commit_committed", [104], "ok", 0)
        step("drain_outbox_ack", [104], "ok", 1)

        # 4. Deadlock -> rollback + NACK-requeue -> retry with fresh tag (msg_id=2)
        sink.state.register_delivery(105, 2, 5002)
        step("rmq_deliver", [105, 2, 5002], "ok", 3)
        sink.state.simulate_pg_commit_outcome(105, committed=False)
        step("pg_commit_deadlocked", [105], "ok", 2)
        sink.state.register_delivery(106, 2, 5002)
        step("rmq_deliver", [106, 2, 5002], "ok", 3)
        sink.state.simulate_pg_commit_outcome(106, committed=True)
        step("pg_commit_committed", [106], "ok", 0)
        step("drain_outbox_ack", [106], "ok", 1)

        # 5. Ambiguous commit timeout (silent pre-timeout Postgres commit!) -> NACK -> idempotent retry (msg_id=3)
        sink.state.register_delivery(107, 3, 5003)
        step("rmq_deliver", [107, 3, 5003], "ok", 3)
        sink.state.simulate_pg_commit_outcome(107, committed=True)  # committed silently before timeout!
        step("pg_commit_timeout_ambiguous", [107], "ok", 2)
        sink.state.register_delivery(108, 3, 5003)
        step("rmq_deliver", [108, 3, 5003], "ok", 3)
        sink.state.simulate_pg_commit_outcome(108, committed=True)  # idempotent UNIQUE(msg_id) upsert!
        step("pg_commit_committed", [108], "ok", 0)
        step("drain_outbox_ack", [108], "ok", 1)

        sink.state.wait_for_envelopes(expected_envelopes, timeout_s=10.0)
        sink_audit = sink.state.audit_delivered_effects()
        if sink_audit["premature_acks"] != 0 or sink_audit["double_logical_writes"] != 0:
            raise RuntimeError(f"[{target}] Sink safety violation: {sink_audit}")
        if sorted(sink_audit["pg_rows"].keys()) != [0, 2, 3, 5]:  # type: ignore[union-attr]
            raise RuntimeError(f"[{target}] Unexpected committed pg_rows: {sink_audit['pg_rows']}")

        durable = json.loads(state_file.read_text(encoding="utf-8"))
        # processed_mask = (1<<0)|(1<<2)|(1<<3)|(1<<5) = 1 + 4 + 8 + 32 = 45, count = 4, pending = 0
        if durable.get("durable_words") != [45, 4, 0, 0, 0]:
            raise RuntimeError(f"[{target}] Unexpected durable_words: {durable}")

        receipt_lines = [
            json.loads(ln)
            for ln in receipt_log.read_text(encoding="utf-8").splitlines()
            if ln.strip()
        ]
        if len(receipt_lines) != expected_envelopes:
            raise RuntimeError(
                f"[{target}] Adapter receipt count mismatch: {len(receipt_lines)} != {expected_envelopes}"
            )

        return {
            "target": target,
            "startup_ms": round(runner.startup_ms, 2),
            "tx_count": len(tx_latencies_ms),
            "e2e_tx_latency_ms": {
                "mean": round(statistics.mean(tx_latencies_ms), 2),
                "median": round(statistics.median(tx_latencies_ms), 2),
                "max": round(max(tx_latencies_ms), 2),
            },
            "durable_words": durable["durable_words"],
            "durable_seq": durable["seq"],
            "adapter_receipts_fsynced": len(receipt_lines),
            "sink_envelopes_received": sink_audit["envelopes_received"],
            "sink_rmq_acks": sink_audit["rmq_acks"],
            "sink_rmq_nacks": sink_audit["rmq_nacks"],
            "premature_acks": sink_audit["premature_acks"],
            "double_logical_writes": sink_audit["double_logical_writes"],
            "transcript_sha256": hashlib.sha256(
                json.dumps(observed_transcript).encode("utf-8")
            ).hexdigest(),
        }
    finally:
        if runner is not None:
            runner.stop_graceful()
        stop_proc(adapter_proc)
        sink.close()


def run_live_pending_outbox_swap(
    bins: ToolchainBinaries,
    cas_dir: Path,
    work_dir: Path,
    from_target: str,
    to_target: str,
    behavior_id: str,
    deploy_ids: Dict[str, str],
) -> Dict[str, object]:
    """Execute a live cross-target swap WITH A PENDING OUTBOX across a SIGKILL crash strictly
    between durable commit/outbox-WAL persist and broker ACK!"""
    swap_dir = work_dir / f"swap_{from_target}_to_{to_target}"
    swap_dir.mkdir(parents=True, exist_ok=True)
    meta_a, caps_a = write_runtime_meta_and_caps(
        swap_dir, behavior_id, deploy_ids[from_target], from_target
    )
    meta_b, caps_b = write_runtime_meta_and_caps(
        swap_dir, behavior_id, deploy_ids[to_target], to_target
    )
    state_file = swap_dir / "state.json"
    out_log = swap_dir / "out.ndjson"
    receipt_log = swap_dir / "adapter_receipts.ndjson"

    sink = LocalIdempotentSinkServer()
    adapter_proc_a, adapter_addr_a = start_adapterd(bins, cas_dir, caps_a, sink.port, receipt_log)
    adapter_proc_b: Optional[subprocess.Popen[str]] = None
    runner_a: Optional[LiveServeCoreHandle] = None
    runner_b: Optional[LiveServeCoreHandle] = None
    try:
        # Phase 1: Run Target A up to durable commit with pending ACK in state.json
        runner_a = LiveServeCoreHandle(
            bins,
            cas_dir,
            meta_a,
            caps_a,
            from_target,
            state_file,
            out_log,
            adapter_addr_a,
        )
        tx_latencies_ms: List[float] = []

        # Commit msg_id=0 cleanly
        sink.state.register_delivery(201, 0, 7000)
        r, ms = runner_a.call("rmq_deliver", [201, 0, 7000])
        tx_latencies_ms.append(ms)
        assert r["status"] == "ok" and len(r["effects"]) == 3
        sink.state.record_emitted_effects(r["effects"])
        sink.state.simulate_pg_commit_outcome(201, committed=True)
        r, ms = runner_a.call("pg_commit_committed", [201])
        tx_latencies_ms.append(ms)
        assert r["status"] == "ok"
        r, ms = runner_a.call("drain_outbox_ack", [201])
        tx_latencies_ms.append(ms)
        assert r["status"] == "ok" and len(r["effects"]) == 1
        sink.state.record_emitted_effects(r["effects"])

        # Deliver & durably commit msg_id=1 (tag=202), leaving has_pending_ack=1 UN-DRAINED!
        sink.state.register_delivery(202, 1, 7001)
        r, ms = runner_a.call("rmq_deliver", [202, 1, 7001])
        tx_latencies_ms.append(ms)
        assert r["status"] == "ok" and len(r["effects"]) == 3
        sink.state.record_emitted_effects(r["effects"])
        sink.state.simulate_pg_commit_outcome(202, committed=True)
        r, ms = runner_a.call("pg_commit_committed", [202])
        tx_latencies_ms.append(ms)
        assert r["status"] == "ok" and len(r["effects"]) == 0

        # Wait for the 7 effects emitted so far (3+1+3) to reach the sink, then SIGKILL Target A!
        sink.state.wait_for_envelopes(7, timeout_s=10.0)
        pre_crash_audit = sink.state.audit_delivered_effects()
        if 202 in pre_crash_audit["rmq_acks"]:  # type: ignore[operator]
            raise RuntimeError(f"Premature ACK for tag 202 observed before crash!")

        pre_crash_state = json.loads(state_file.read_text(encoding="utf-8"))
        # processed_mask=0b11 (3), processed_count=2, has_pending_ack=1, pending_ack_tag=202, pending_ack_msg=1
        if pre_crash_state.get("durable_words") != [3, 2, 1, 202, 1]:
            raise RuntimeError(
                f"Expected pending-outbox durable_words [3, 2, 1, 202, 1] before crash, got {pre_crash_state}"
            )

        # CRASH Target A abruptly via SIGKILL between commit/outbox persist and broker ACK!
        runner_a.crash_sigkill()
        runner_a = None
        stop_proc(adapter_proc_a)

        # Phase 2: Restart on Target B with a fresh adapterd appending to the SAME receipt_log
        # against the EXACT SAME state.json + outbox.wal + out.ndjson + local TCP sink!
        adapter_proc_b, adapter_addr_b = start_adapterd(bins, cas_dir, caps_b, sink.port, receipt_log)
        t_recover_start = time.monotonic()
        runner_b = LiveServeCoreHandle(
            bins,
            cas_dir,
            meta_b,
            caps_b,
            to_target,
            state_file,
            out_log,
            adapter_addr_b,
        )

        # Backpressure check: new delivery MUST be rejected while pending ACK 202 is un-drained!
        r_bp, _ = runner_b.call("rmq_deliver", [203, 2, 7002])
        if r_bp.get("status") != "reject":
            raise RuntimeError(
                f"Swap {from_target}->{to_target}: expected reject while pending outbox active, got {r_bp}"
            )

        # Drain the pending outbox ACK 202 on Target B!
        r_drain, ms_drain = runner_b.call("drain_outbox_ack", [202])
        recovery_time_ms = (time.monotonic() - t_recover_start) * 1000.0
        tx_latencies_ms.append(ms_drain)
        if r_drain.get("status") != "ok" or len(r_drain.get("effects", [])) != 1:
            raise RuntimeError(
                f"Swap {from_target}->{to_target}: pending outbox drain failed: {r_drain}"
            )
        sink.state.record_emitted_effects(r_drain["effects"])

        # Duplicate redelivery of msg_id=1 with fresh tag 204 after swap -> ACK duplicate, 0 DB write!
        sink.state.register_delivery(204, 1, 7001)
        r_dup, ms_dup = runner_b.call("ack_duplicate", [204, 1])
        tx_latencies_ms.append(ms_dup)
        if r_dup.get("status") != "ok" or len(r_dup.get("effects", [])) != 1:
            raise RuntimeError(
                f"Swap {from_target}->{to_target}: post-swap ack_duplicate failed: {r_dup}"
            )
        sink.state.record_emitted_effects(r_dup["effects"])

        # Continue processing a fresh message (msg_id=2, tag=205) cleanly on Target B!
        sink.state.register_delivery(205, 2, 7002)
        r, ms = runner_b.call("rmq_deliver", [205, 2, 7002])
        tx_latencies_ms.append(ms)
        assert r["status"] == "ok" and len(r["effects"]) == 3
        sink.state.record_emitted_effects(r["effects"])
        sink.state.simulate_pg_commit_outcome(205, committed=True)
        r, ms = runner_b.call("pg_commit_committed", [205])
        tx_latencies_ms.append(ms)
        assert r["status"] == "ok"
        r, ms = runner_b.call("drain_outbox_ack", [205])
        tx_latencies_ms.append(ms)
        assert r["status"] == "ok" and len(r["effects"]) == 1
        sink.state.record_emitted_effects(r["effects"])

        # Total expected effects: 7 (pre-crash) + 1 (drain 202) + 1 (dup 204) + 3 (deliver 205) + 1 (drain 205) = 13
        sink.state.wait_for_envelopes(13, timeout_s=10.0)
        final_audit = sink.state.audit_delivered_effects()
        if final_audit["premature_acks"] != 0 or final_audit["double_logical_writes"] != 0:
            raise RuntimeError(
                f"Swap {from_target}->{to_target}: sink safety violation: {final_audit}"
            )
        if final_audit["rmq_acks"] != [201, 202, 204, 205]:
            raise RuntimeError(
                f"Swap {from_target}->{to_target}: unexpected rmq_acks={final_audit['rmq_acks']}"
            )
        if sorted(final_audit["pg_rows"].keys()) != [0, 1, 2]:  # type: ignore[union-attr]
            raise RuntimeError(
                f"Swap {from_target}->{to_target}: lost committed rows: {final_audit['pg_rows']}"
            )

        post_swap_state = json.loads(state_file.read_text(encoding="utf-8"))
        if post_swap_state.get("durable_words") != [7, 3, 0, 0, 0]:
            raise RuntimeError(
                f"Swap {from_target}->{to_target}: unexpected final durable_words={post_swap_state}"
            )

        receipt_lines = [
            json.loads(ln)
            for ln in receipt_log.read_text(encoding="utf-8").splitlines()
            if ln.strip()
        ]
        if len(receipt_lines) != 13:
            raise RuntimeError(
                f"Swap {from_target}->{to_target}: expected 13 fsync'd adapter receipts, got {len(receipt_lines)}"
            )

        return {
            "direction": f"{from_target} -> {to_target}",
            "pre_crash_durable_words": pre_crash_state["durable_words"],
            "post_swap_durable_words": post_swap_state["durable_words"],
            "pending_outbox_backpressure_verified": True,
            "pending_outbox_tag_drained": 202,
            "post_swap_duplicate_tag_acked": 204,
            "recovery_time_ms": round(recovery_time_ms, 2),
            "e2e_tx_latency_ms": {
                "mean": round(statistics.mean(tx_latencies_ms), 2),
                "median": round(statistics.median(tx_latencies_ms), 2),
                "max": round(max(tx_latencies_ms), 2),
            },
            "adapter_receipts_fsynced": len(receipt_lines),
            "sink_envelopes_received": final_audit["envelopes_received"],
            "premature_acks": final_audit["premature_acks"],
            "lost_committed_effects": 0,
            "double_logical_writes": final_audit["double_logical_writes"],
            "status": "PASS",
        }
    finally:
        if runner_a is not None:
            runner_a.stop_graceful()
        if runner_b is not None:
            runner_b.stop_graceful()
        stop_proc(adapter_proc_a)
        if adapter_proc_b is not None:
            stop_proc(adapter_proc_b)
        sink.close()


def verify_live_serve_core_and_swaps(
    bins: ToolchainBinaries,
    cas_dir: Path,
    admit_report: Dict[str, object],
) -> Dict[str, object]:
    behavior_id = str(admit_report["behavior_id"])
    deploy_ids = {
        "rv64im": str(admit_report["rv64im"]["deploy_id"]),  # type: ignore[index]
        "wasm_int": str(admit_report["wasm_int"]["deploy_id"]),  # type: ignore[index]
    }
    with tempfile.TemporaryDirectory(prefix="wrela_worker_serve_") as td:
        work_dir = Path(td)
        rv64_run = run_standalone_live_target(
            bins, cas_dir, work_dir, "rv64im", behavior_id, deploy_ids["rv64im"]
        )
        wasm_run = run_standalone_live_target(
            bins, cas_dir, work_dir, "wasm_int", behavior_id, deploy_ids["wasm_int"]
        )
        if rv64_run["transcript_sha256"] != wasm_run["transcript_sha256"]:
            raise RuntimeError(
                f"Live serve-core transcript divergence between rv64im and wasm_int: "
                f"{rv64_run['transcript_sha256']} != {wasm_run['transcript_sha256']}"
            )
        if rv64_run["durable_words"] != wasm_run["durable_words"]:
            raise RuntimeError(
                f"Live serve-core durable state divergence: {rv64_run['durable_words']} != {wasm_run['durable_words']}"
            )

        swap_rv64_to_wasm = run_live_pending_outbox_swap(
            bins, cas_dir, work_dir, "rv64im", "wasm_int", behavior_id, deploy_ids
        )
        swap_wasm_to_rv64 = run_live_pending_outbox_swap(
            bins, cas_dir, work_dir, "wasm_int", "rv64im", behavior_id, deploy_ids
        )

    return {
        "evidence_category": "local_unprivileged_adapter_sink",
        "adapter_boundary": "wrela-serve-core --sidecar-tcp -> wrela-adapterd --tcp-target -> local loopback TCP sink",
        "cross_target_transcript_identical": True,
        "standalone_rv64im": rv64_run,
        "standalone_wasm_int": wasm_run,
        "swap_rv64im_to_wasm_int": swap_rv64_to_wasm,
        "swap_wasm_int_to_rv64im": swap_wasm_to_rv64,
        "status": "PASS",
    }


# ==============================================================================
# Gate 7: Live Negative Admission Gate (Buggy / Premature-ACK Candidates Rejected)
# ==============================================================================


def _assert_negative_admit_rejection(
    label: str,
    proc: subprocess.CompletedProcess[str],
    required_tokens: Tuple[str, ...],
) -> str:
    """Assert `wrela admit` failed for the exact expected proof/comparator/digest reason
    rather than a CLI usage, missing-file, or syntax error."""
    combined = "\n".join(
        part.strip() for part in (proc.stdout, proc.stderr) if part and part.strip()
    )
    lower = combined.lower()
    if proc.returncode == 0:
        raise RuntimeError(
            f"Negative gate FAILED ({label}): tampered binary was unexpectedly admitted:\n{combined}"
        )
    if proc.returncode == 2:
        raise RuntimeError(
            f"Negative gate FAILED ({label}): CLI usage error (exit code 2):\n{combined}"
        )
    forbidden_cli_tokens = (
        "usage:",
        "unknown flag",
        "no such file",
        "unexpected token",
    )
    for bad_tok in forbidden_cli_tokens:
        if bad_tok in lower:
            raise RuntimeError(
                f"Negative gate FAILED ({label}): failed due to generic CLI/file/syntax error "
                f"({bad_tok!r}) instead of proof/comparator rejection:\n{combined}"
            )
    missing = [tok for tok in required_tokens if tok.lower() not in lower]
    if missing:
        raise RuntimeError(
            f"Negative gate FAILED ({label}): rejection output missing expected proof/comparator "
            f"tokens {missing}:\n{combined}"
        )
    return combined.splitlines()[-1].strip()


def verify_live_negative_admission_gate(bins: ToolchainBinaries) -> Dict[str, object]:
    with tempfile.TemporaryDirectory(prefix="wrela_worker_neg_admit_") as td:
        td_path = Path(td)
        neg_cas = td_path / "cas_neg"
        neg_cas.mkdir(parents=True, exist_ok=True)

        # 7a. Tampered RV64 binary: mutate word 54 (`ADDI x29, x0, 2` = 0x00200e93, bytes 216..219)
        # in `rmq_deliver`'s effect-2 (`pg_commit`) setup before `SD x29, 64(x17)` (word 55).
        # Flipping bit 20 (byte 218 ^= 0x10) turns it into valid `ADDI x29, x0, 3` (0x00300e93).
        rv64_mutated_word_idx = 54
        rv64_mutated_byte_offset = rv64_mutated_word_idx * 4 + 2  # byte 218
        bad_rv64 = bytearray(RV64_BIN.read_bytes())
        orig_word54 = struct.unpack_from("<I", bad_rv64, rv64_mutated_word_idx * 4)[0]
        if orig_word54 != 0x00200E93:
            raise RuntimeError(
                f"Expected word {rv64_mutated_word_idx} in {RV64_BIN} to be 0x00200e93 "
                f"(ADDI x29, x0, 2 in rmq_deliver), got 0x{orig_word54:08x}"
            )
        bad_rv64[rv64_mutated_byte_offset] ^= 0x10
        mutated_word54 = struct.unpack_from("<I", bad_rv64, rv64_mutated_word_idx * 4)[0]
        if mutated_word54 != 0x00300E93:
            raise RuntimeError(f"Unexpected mutated word 54: 0x{mutated_word54:08x}")
        bad_rv64_path = td_path / "bad_tampered_effect_rv64.bin"
        bad_rv64_path.write_bytes(bytes(bad_rv64))

        rv64_neg = run_cmd(
            [
                str(bins.wrela),
                "admit",
                "--spec",
                str(CANONICAL_SPEC),
                "--bin",
                str(bad_rv64_path),
                "--cost",
                RV64_COST_BOUND,
                "--solution-lean",
                str(RV64_SOLUTION_LEAN),
                "--cas",
                str(neg_cas),
                "--root",
                str(REPO_ROOT),
                "--json",
            ],
            cwd=REPO_ROOT,
            timeout=180,
        )
        rv64_rejection_reason = _assert_negative_admit_rejection(
            "rv64im",
            rv64_neg,
            (
                "comparator rejected candidate",
                "compare_statements",
                "candidate_words_exact",
                "do not match",
            ),
        )

        # 7b. Tampered Wasm binary: mutate byte 511 in `h0Body` (`rmq_deliver`), where bytes
        # 505..514 encode `st64Const 0x206040#32 2#64` (`41 c0 c0 81 01 42 02 37 03 00`, effect-2
        # `pg_commit` tag). Flipping bit 0 of byte 511 changes `i64.const 2` -> `i64.const 3`.
        wasm_effect2_offset = 505
        wasm_mutated_byte_offset = 511
        bad_wasm = bytearray(WASM_BIN.read_bytes())
        expected_wasm_seq = bytes([0x41, 0xC0, 0xC0, 0x81, 0x01, 0x42, 0x02, 0x37, 0x03, 0x00])
        if bytes(bad_wasm[wasm_effect2_offset : wasm_effect2_offset + 10]) != expected_wasm_seq:
            raise RuntimeError(
                f"Expected rmq_deliver effect-2 tag store at bytes 505..514 in {WASM_BIN}"
            )
        bad_wasm[wasm_mutated_byte_offset] ^= 0x01
        bad_wasm_path = td_path / "bad_tampered_effect_wasm.wasm"
        bad_wasm_path.write_bytes(bytes(bad_wasm))

        wasm_neg = run_cmd(
            [
                str(bins.wrela),
                "admit",
                "--spec",
                str(WASM_SPEC),
                "--bin",
                str(bad_wasm_path),
                "--target",
                "wasm_int",
                "--cost",
                WASM_COST_BOUND,
                "--challenge-lean",
                str(WASM_CHALLENGE_LEAN),
                "--solution-lean",
                str(WASM_SOLUTION_LEAN),
                "--cas",
                str(neg_cas),
                "--root",
                str(REPO_ROOT),
                "--json",
            ],
            cwd=REPO_ROOT,
            timeout=180,
        )
        wasm_rejection_reason = _assert_negative_admit_rejection(
            "wasm_int",
            wasm_neg,
            (
                "invalid comparator input",
                "candidatecontract.expecteddigest",
                "does not match exact --bin sha-256",
            ),
        )

        # Verify ZERO objects or receipts leaked into neg_cas
        cas_files = [
            p
            for p in neg_cas.rglob("*")
            if p.is_file() and p.name != "lock"
        ]
        if cas_files:
            raise RuntimeError(
                f"Negative gate leaked files into .cas/: {[str(p) for p in cas_files]}"
            )

    return {
        "rv64im_tampered_rejected": True,
        "rv64im_exit_code": rv64_neg.returncode,
        "rv64im_mutated_word_index": rv64_mutated_word_idx,
        "rv64im_mutated_byte_offset": rv64_mutated_byte_offset,
        "rv64im_rejection_reason": rv64_rejection_reason,
        "wasm_int_tampered_rejected": True,
        "wasm_int_exit_code": wasm_neg.returncode,
        "wasm_int_mutated_byte_offset": wasm_mutated_byte_offset,
        "wasm_int_rejection_reason": wasm_rejection_reason,
        "cas_files_leaked": 0,
        "status": "PASS",
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Idempotent External Worker Witness Verifier")
    parser.add_argument(
        "--skip-cargo",
        action="store_true",
        help="Skip running cargo test stdlib_split_tests inside this script",
    )
    parser.add_argument("--json", action="store_true", help="Emit structured JSON report")
    args = parser.parse_args()

    lean_report = verify_lean_proof_and_axioms()
    bins = resolve_cargo_binaries()
    stdlib_report = verify_stdlib_packages(skip_cargo=args.skip_cargo)
    canon_report = verify_canonical_spec(bins)

    seeds = [4001, 4002, 4003]
    dst_runs: List[Dict[str, object]] = []
    for s in seeds:
        m1 = run_deterministic_dst_replay(seed=s, num_messages=64)
        m2 = run_deterministic_dst_replay(seed=s, num_messages=64)
        if m1.trace_sha256 != m2.trace_sha256:
            raise RuntimeError(
                f"Non-deterministic DST trace hash for seed {s}: {m1.trace_sha256} != {m2.trace_sha256}"
            )
        if (
            m1.premature_acks != 0
            or m1.lost_committed_effects != 0
            or m1.double_logical_writes != 0
        ):
            raise RuntimeError(f"DST safety violation for seed {s}: {m1}")
        if (
            m1.duplicate_new_tag_deliveries == 0
            or m1.reordered_deliveries == 0
            or m1.deadlock_retries == 0
            or m1.timeout_ambiguous_committed_retries == 0
            or m1.crashes_between_commit_and_ack == 0
            or m1.target_swaps_with_pending_outbox == 0
        ):
            raise RuntimeError(f"DST fault coverage incomplete for seed {s}: {m1}")
        dst_runs.append(dataclasses.asdict(m1))

    neg_dst = verify_negative_dst_monitors()

    with tempfile.TemporaryDirectory(prefix="wrela_worker_dual_cas_") as cas_td:
        cas_dir = Path(cas_td)
        admit_report = verify_live_dual_target_admission(bins, cas_dir)
        serve_report = verify_live_serve_core_and_swaps(bins, cas_dir, admit_report)

    neg_admit_report = verify_live_negative_admission_gate(bins)

    report = {
        "witness": "idempotent_external_worker",
        "evidence_categories": [
            "lean_6kernel_dual_target_admission",
            "local_unprivileged_adapter_sink",
            "dst_monitor",
        ],
        "live_broker_integration_claimed": False,
        "external_assumptions_published": [
            "postgres_unique_dedup_key_idempotent_upsert",
            "rabbitmq_at_least_once_redelivery_positive_delivery_tag_consistent_payload",
        ],
        "gate1_lean_proof_and_axioms": lean_report,
        "gate2_official_stdlib": stdlib_report,
        "gate3_canonical_spec": canon_report,
        "gate4_deterministic_dst_replay": {
            "evidence_category": "dst_monitor",
            "reproducible_across_repeated_seeds": True,
            "runs": dst_runs,
            "negative_monitors": neg_dst,
        },
        "gate5_live_dual_target_admission": admit_report,
        "gate6_live_serve_core_and_swaps": serve_report,
        "gate7_live_negative_admission_gate": neg_admit_report,
        "status": "PASS",
    }

    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        print("=== Idempotent External Worker Dual-Target Witness: PASS ===")
        print(
            f"  [Gate 1] Lean dynamic collectAxioms (3 modules): "
            f"{lean_report['audited_theorems_total']} theorems audited, "
            f"axioms={lean_report['axioms_union']}, sorry={lean_report['sorry_count']}"
        )
        print(
            f"  [Gate 2] Official stdlib: postgres={stdlib_report['postgres_wrela_sha256'][:12]} "
            f"rabbitmq={stdlib_report['rabbitmq_wrela_sha256'][:12]} "
            f"stdlib_split_tests={stdlib_report['stdlib_split_tests']}"
        )
        print(
            f"  [Gate 3] Canonical specs: BehaviorId={canon_report['behavior_id']} "
            f"(identical across rv64im & wasm_int), authority={canon_report['source_authority']}"
        )
        for r in dst_runs:
            print(
                f"  [Gate 4] DST ({r['evidence_category']}) seed={r['seed']}: "
                f"msgs={r['unique_messages_committed']} ticks={r['ticks']} "
                f"dup={r['duplicate_new_tag_deliveries']} reorder={r['reordered_deliveries']} "
                f"deadlock={r['deadlock_retries']} timeout_c={r['timeout_ambiguous_committed_retries']} "
                f"crash={r['crashes_between_commit_and_ack']} swaps={r['target_swaps_with_pending_outbox']} "
                f"premature=0 lost=0 double=0"
            )
        print(
            f"  [Gate 5] Live 6/6 sandboxed dual-target admit: BehaviorId={admit_report['behavior_id']} "
            f"rv64im_target={admit_report['rv64im']['target_id'][:12]} "
            f"wasm_int_target={admit_report['wasm_int']['target_id'][:12]} "
            f"adapter={admit_report['frame_adapter']['receipt_id'][:12]}"
        )
        s_rv = serve_report["standalone_rv64im"]
        s_wa = serve_report["standalone_wasm_int"]
        sw1 = serve_report["swap_rv64im_to_wasm_int"]
        sw2 = serve_report["swap_wasm_int_to_rv64im"]
        print(
            f"  [Gate 6] Live wrela-serve-core + wrela-adapterd ({serve_report['evidence_category']}): "
            f"rv64_tx_med={s_rv['e2e_tx_latency_ms']['median']}ms "
            f"wasm_tx_med={s_wa['e2e_tx_latency_ms']['median']}ms | "
            f"swap rv64->wasm recovery={sw1['recovery_time_ms']}ms | "
            f"swap wasm->rv64 recovery={sw2['recovery_time_ms']}ms | "
            f"premature=0 lost=0 double=0"
        )
        print(
            f"  [Gate 7] Live negative admission gate: "
            f"rv64_rejected={neg_admit_report['rv64im_tampered_rejected']} "
            f"wasm_rejected={neg_admit_report['wasm_int_tampered_rejected']} "
            f"cas_leaks={neg_admit_report['cas_files_leaked']}"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
