#!/usr/bin/env python3
"""Dual-Target Authoritative Lease Service Temporal Witness Verification Harness.

Verifies end-to-end with zero mocks:
  Gate 1: Source hygiene (zero sorry/axiom/native_decide/bv_decide/unsafe/partial/
          implemented_by/Float) + zero-warning Lean 4 compilation + dynamic
          `Lean.collectAxioms` across ALL three proof modules:
            - `LeaseTimerProof.lean` (16-key model, AG progress separation, standalone gate)
            - `lease_timer_rv64_solution.lean` (`TotalCorrectRv64`, `WithinBudgetRv64`, `NonVacuous`)
            - `lease_timer_wasm_solution.lean` (`TotalCorrectWasmCanon`, `WithinBudgetWasmCanon`, `NonVacuous`)
  Gate 2: Tier 2A (`wrela check-spec` + `wrela expand`) + Tier 0A (`wrela-admit verify-canonical`)
          on BOTH `specs/machines/lease_timer.wrela` (`rv64im`) and `lease_timer_wasm.wrela`
          (`wasm_int`), asserting IDENTICAL `BehaviorId` & DISTINCT `DeployId`s, plus
          `bwrap + seccomp-bpf` differential parity on standalone `lease_auth.{wat,wasm,_rv64.bin}`.
  Gate 3: Live 6/6 sandboxed `wrela admit` for BOTH targets (`rv64im` + `wasm_int`) and
          `wrela-admit admit-adapter` for `frame_adapter.wasm` into a clean `.cas/`, asserting
          EXACT IDENTICAL `BehaviorId`, DISTINCT `TargetId`s, and `wrela select` resolving both.
  Gate 4: Live negative admission rejections mutating the exact expiry-boundary comparison
          instruction in BOTH `lease_timer_rv64.bin` (`bgeu` -> `bltu`) and `lease_timer.wasm`
          (`i64.ge_u` -> `i64.gt_u`), asserting `rc != 0 && rc != 2`, rejecting generic CLI/file/
          syntax errors, matching the exact Tier 0A rejection reason, and confirming 0 files leaked
          into `.cas/`.
  Gate 5: Live Tier 1 `wrela-serve-core` + `ClockMonitor` execution on BOTH admitted `.cas/`
          targets (`rv64im` & `wasm_int`), verifying:
            - exact expiration at the boundary (`tick == expiry - 1` ok, `tick == expiry` reject,
              `tick == expiry + 1` reject) and exclusivity,
            - request reuse / duplicate correlation IDs,
            - stalled tick delivery (safety holds unconditionally; stall classified as
              `failed_environment_assumption`, NOT a safety violation),
            - `pending_response` at trace end NEVER reported as proved/satisfied,
            - `SIGKILL` crash recovery preserving durable lease state & active monitor deadlines,
            - live bidirectional cross-target host migration (`rv64im <-> wasm_int` via
              `wrela checkpoint export` / `import`), proving epoch invalidation refuses stale
              holders & epoch rollback until monotonic revalidation (`proof_flags = 7`).
  Gate 6: Deterministic 1,000-tick clock-fault replays executing the REAL admitted `.cas/`
          binaries on BOTH `rv64im` and `wasm_int` via live `wrela-serve-core`, asserting
          bit-identical public projection & monitor verdicts, 100% reproducibility across
          repeated runs, 0 stale-holder authorizations, explicit safety-vs-progress & single-
          authoritative-service scope separation, O(active) deadline-monitor memory vs trace
          length (ticks 100 / 500 / 1,000), and service transaction latency (`p50`/`p95`/`p99`).
"""

from __future__ import annotations

import dataclasses
import hashlib
import json
import os
import platform
import random
import re
import shutil
import signal
import socket
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

sys.dont_write_bytecode = True

SUITE_DIR = Path(__file__).resolve().parent
REPO_ROOT = SUITE_DIR.parent.parent.parent

RV64_SPEC_PATH = REPO_ROOT / "specs" / "machines" / "lease_timer.wrela"
WASM_SPEC_PATH = SUITE_DIR / "lease_timer_wasm.wrela"
DEFAULTS_WRELA = REPO_ROOT / "wrela" / "defaults.wrela"

MODEL_PROOF_PATH = SUITE_DIR / "LeaseTimerProof.lean"
RV64_BIN_PATH = SUITE_DIR / "lease_timer_rv64.bin"
RV64_SOLUTION_PATH = SUITE_DIR / "lease_timer_rv64_solution.lean"
WASM_BIN_PATH = SUITE_DIR / "lease_timer.wasm"
WASM_CHALLENGE_PATH = SUITE_DIR / "lease_timer_wasm_challenge.lean"
WASM_SOLUTION_PATH = SUITE_DIR / "lease_timer_wasm_solution.lean"

FRAME_ADAPTER_WASM = REPO_ROOT / "cas_seed" / "targets" / "wasm" / "adapter" / "frame_adapter.wasm"
FRAME_ADAPTER_SOLUTION = REPO_ROOT / "cas_seed" / "targets" / "wasm" / "adapter" / "frame_adapter_solution.lean"

AUTH_WAT_PATH = SUITE_DIR / "lease_auth.wat"
AUTH_WASM_PATH = SUITE_DIR / "lease_auth.wasm"
AUTH_RV64_BIN_PATH = SUITE_DIR / "lease_auth_rv64.bin"

RV64_COST_BOUND = "0,20,0,34,0,24,0,0"
WASM_COST_BOUND = "0,128,0,36,0,32,0,0"

if str(REPO_ROOT / "cas_seed" / "domain_target_proofs") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "cas_seed" / "domain_target_proofs"))

import rv64_bins  # noqa: E402

STANDARD_AXIOMS: Set[str] = {"propext", "Quot.sound", "Classical.choice"}
FORBIDDEN_LEAN_RE = re.compile(
    r"\b(?:sorry|axiom|native_decide|bv_decide|unsafe|partial|implemented_by|Float)\b"
)

REQUIRED_MODEL_THEOREMS: Set[str] = {
    "WrelaLeaseWitness.leaseContract_wellFormed",
    "WrelaLeaseWitness.leaseContract_deterministic",
    "WrelaLeaseWitness.leaseContract_frame_other_keys",
    "WrelaLeaseWitness.leaseConcrete_refines_abstract",
    "WrelaLeaseWitness.deserializeLeaseState_serializeLeaseState",
    "WrelaLeaseWitness.lease_exclusivity_safety",
    "WrelaLeaseWitness.lease_no_stale_holder_after_expiry",
    "WrelaLeaseWitness.lease_no_stale_holder_after_epoch_invalidation",
    "WrelaLeaseWitness.lease_bounded_response_under_tick_progress",
    "WrelaLeaseWitness.lease_stalled_clock_pending_not_proved",
    "WrelaLeaseWitness.lease_restart_and_migration_recovery",
    "WrelaLeaseWitness.neg_authorize_at_exact_expiry_rejected",
    "WrelaLeaseWitness.neg_stale_holder_after_reboot_rejected",
    "WrelaLeaseWitness.neg_same_epoch_regression_rejected",
    "WrelaLeaseWitness.neg_pending_progress_not_proved_by_finite_prefix",
    "WrelaLeaseWitness.neg_epoch_rollback_resurrection_rejected",
    "WrelaLeaseWitness.leaseAccept_authorize_iff_leaseAuthSpecOk",
    "WrelaLeaseWitness.lease_auth_rv64_exact",
    "WrelaLeaseWitness.lease_auth_rv64_rejects_exact_expiry",
    "WrelaLeaseWitness.lease_auth_rv64_rejects_suspended_authority",
    "WrelaLeaseWitness.lease_auth_rv64_rejects_epoch_zero",
}

RV64_SOLUTION_REQUIRED: Tuple[str, ...] = (
    "candidate_words_exact",
    "candidate_cost_exact",
    "candidate_total_correct",
    "candidate_budget_ok",
    "spec_non_vacuous",
)

WASM_SOLUTION_REQUIRED: Tuple[str, ...] = (
    "candidate_bytes_exact",
    "candidate_cost_exact",
    "candidate_total_correct",
    "candidate_budget_ok",
    "spec_non_vacuous",
)

REPLAY_SEED = 0x5752454C4141
REPLAY_TICKS = 1000

# ---------------------------------------------------------------------------
# Subprocess & Sandbox Helpers
# ---------------------------------------------------------------------------

BPF_LD_W_ABS = 0x20
BPF_JMP_JEQ_K = 0x15
BPF_JMP_JSET_K = 0x45
BPF_RET_K = 0x06
SECCOMP_RET_KILL_PROCESS = 0x8000_0000
SECCOMP_RET_ERRNO_EPERM = 0x0005_0001
SECCOMP_RET_ALLOW = 0x7FFF_0000
IO_URING_SETUP_NR = 425
OPENAT_FORBIDDEN_WRITE_FLAGS = 0x0040_0643

QEMU_SECCOMP_ARCH: Dict[str, Tuple[int, int, Tuple[int, ...]]] = {
    "x86_64": (
        0xC000_003E,
        257,
        (
            0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 24, 28,
            35, 39, 59, 60, 61, 63, 89, 99, 102, 104, 107, 108, 131, 158, 186,
            202, 218, 228, 230, 231, 234, 262, 267, 273, 302, 318, 334, 435,
        ),
    ),
    "aarch64": (
        0xC000_00B7,
        56,
        (
            48, 57, 62, 63, 64, 66, 67, 78, 79, 80, 93, 94, 96, 98, 99, 101,
            113, 115, 124, 131, 132, 134, 135, 139, 160, 172, 174, 175, 176,
            177, 178, 179, 214, 215, 221, 222, 226, 233, 260, 261, 278, 293, 435,
        ),
    ),
}

WASM_RUNTIME_SECCOMP_ARCH: Dict[str, Tuple[int, int, Tuple[int, ...]]] = {
    "x86_64": (
        0xC000_003E,
        257,
        (
            0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
            20, 21, 22, 24, 25, 28, 32, 33, 35, 39, 53, 56, 59, 60, 61, 63, 72,
            78, 79, 89, 96, 97, 98, 99, 102, 104, 107, 108, 110, 111, 125, 130,
            131, 137, 138, 140, 141, 157, 158, 186, 200, 201, 202, 203, 204,
            217, 218, 221, 228, 229, 230, 231, 232, 233, 234, 262, 267, 269,
            270, 271, 273, 274, 281, 283, 286, 287, 290, 291, 292, 293, 302,
            318, 319, 324, 329, 330, 331, 332, 334, 435, 439,
        ),
    ),
    "aarch64": (
        0xC000_00B7,
        56,
        (
            17, 19, 20, 21, 22, 23, 24, 25, 29, 43, 44, 48, 57, 59, 61, 62, 63,
            64, 65, 66, 67, 68, 72, 73, 78, 79, 80, 85, 86, 87, 90, 93, 94, 96,
            98, 99, 101, 113, 114, 115, 122, 123, 124, 131, 132, 133, 134, 135,
            139, 160, 165, 167, 169, 172, 174, 175, 176, 177, 178, 179, 214,
            215, 216, 220, 221, 222, 226, 227, 233, 260, 261, 278, 279, 280,
            291, 293, 435, 439,
        ),
    ),
}


def run_cmd(
    argv: Sequence[str],
    cwd: Path = REPO_ROOT,
    env: Optional[Dict[str, str]] = None,
    timeout: float = 300.0,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        list(argv),
        cwd=str(cwd),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        timeout=timeout,
        check=False,
    )


def _bpf_insn(code: int, jt: int, jf: int, k: int) -> bytes:
    return struct.pack("<HBBI", code, jt, jf, k & 0xFFFFFFFF)


def _build_seccomp_bpf(profile: str) -> bytes:
    mach = platform.machine()
    table = QEMU_SECCOMP_ARCH if profile == "qemu" else WASM_RUNTIME_SECCOMP_ARCH
    if mach not in table:
        raise RuntimeError(f"Unsupported host architecture for seccomp profile '{profile}': {mach}")
    audit_arch, openat_nr, allow_nrs = table[mach]
    insns: List[bytes] = []
    insns.append(_bpf_insn(BPF_LD_W_ABS, 0, 0, 4))
    insns.append(_bpf_insn(BPF_JMP_JEQ_K, 1, 0, audit_arch))
    insns.append(_bpf_insn(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS))
    insns.append(_bpf_insn(BPF_LD_W_ABS, 0, 0, 0))
    insns.append(_bpf_insn(BPF_JMP_JEQ_K, 0, 1, IO_URING_SETUP_NR))
    insns.append(_bpf_insn(BPF_RET_K, 0, 0, SECCOMP_RET_ERRNO_EPERM))
    insns.append(_bpf_insn(BPF_JMP_JEQ_K, 0, 3, openat_nr))
    insns.append(_bpf_insn(BPF_LD_W_ABS, 0, 0, 32))
    insns.append(_bpf_insn(BPF_JMP_JSET_K, 0, 1, OPENAT_FORBIDDEN_WRITE_FLAGS))
    insns.append(_bpf_insn(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS))
    insns.append(_bpf_insn(BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW))
    for nr in allow_nrs:
        if nr == openat_nr:
            continue
        insns.append(_bpf_insn(BPF_JMP_JEQ_K, 0, 1, nr))
        insns.append(_bpf_insn(BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW))
    insns.append(_bpf_insn(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS))
    return b"".join(insns)


def _run_in_seccomp_bwrap(
    profile: str,
    exe_path: str,
    exe_args: Sequence[str],
    ro_binds: Sequence[Tuple[Path, str]] = (),
    stdin_bytes: Optional[bytes] = None,
    timeout_s: float = 15.0,
) -> subprocess.CompletedProcess[bytes]:
    bwrap_bin = shutil.which("bwrap")
    if not bwrap_bin:
        raise RuntimeError("bwrap not found on PATH; cannot execute untrusted artifact safely")
    bpf_bytes = _build_seccomp_bpf(profile)
    with tempfile.NamedTemporaryFile(prefix="wrela_lease_seccomp_", suffix=".bpf", delete=True) as bpf_f:
        bpf_f.write(bpf_bytes)
        bpf_f.flush()
        os.lseek(bpf_f.fileno(), 0, os.SEEK_SET)
        bpf_fd = bpf_f.fileno()
        bargs: List[str] = [bwrap_bin, "--clearenv", "--setenv", "HOME", "/tmp"]
        for std_ro in ("/usr", "/lib", "/lib64", "/bin", "/etc/ld.so.cache"):
            if Path(std_ro).exists():
                bargs.extend(["--ro-bind", std_ro, std_ro])
        bargs.extend(["--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp", "--chdir", "/tmp"])
        extra_dirs: Set[Path] = set()
        for candidate in (Path(exe_path), Path(exe_path).resolve()):
            parent = candidate.parent
            if not any(
                str(candidate).startswith(p + "/") or str(candidate) == p
                for p in ("/usr", "/lib", "/lib64", "/bin")
            ):
                extra_dirs.add(parent)
        for d in sorted(extra_dirs):
            bargs.extend(["--ro-bind", str(d), str(d)])
        for host_src, guest_dst in ro_binds:
            bargs.extend(["--ro-bind", str(host_src), guest_dst])
        bargs.extend([
            "--unshare-all", "--cap-drop", "ALL", "--hostname", "wrela-sandbox",
            "--new-session", "--die-with-parent", "--seccomp", str(bpf_fd),
            "--", exe_path, *exe_args,
        ])
        return subprocess.run(
            bargs, input=stdin_bytes, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            pass_fds=(bpf_fd,), timeout=timeout_s, check=False,
        )


def run_pure_qemu_seccomp(words: Sequence[int], input_words: Sequence[int]) -> int:
    qemu_bin = shutil.which("qemu-riscv64")
    if not qemu_bin:
        raise RuntimeError("qemu-riscv64 not found on PATH")
    elf = rv64_bins.build_static_elf64(
        words, input_words, mode="pure", meta_args=[len(input_words)], out_words=0, out_is_array=False,
    )
    with tempfile.NamedTemporaryFile(prefix="wrela_lease_", suffix=".elf", delete=False) as tf:
        tf.write(elf)
        tmp_path = Path(tf.name)
    try:
        os.chmod(tmp_path, 0o700)
        proc = _run_in_seccomp_bwrap(
            "qemu", qemu_bin, ["/tmp/prog.elf"], ro_binds=[(tmp_path, "/tmp/prog.elf")], timeout_s=10.0,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"qemu-riscv64 failed (rc={proc.returncode}): {proc.stderr.decode(errors='replace')}")
        if len(proc.stdout) != 8:
            raise RuntimeError(f"QEMU output size mismatch: expected 8, got {len(proc.stdout)}")
        return struct.unpack_from("<Q", proc.stdout, 0)[0]
    finally:
        try:
            tmp_path.unlink()
        except OSError:
            pass


def _strip_lean_comments(src: str) -> str:
    out: List[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def build_lease_auth_rv64_words() -> List[int]:
    LD, BEQ, BNE, BGEU, ADDI, JALR = (
        rv64_bins.LD, rv64_bins.BEQ, rv64_bins.BNE, rv64_bins.BGEU, rv64_bins.ADDI, rv64_bins.JALR,
    )
    words = [
        LD(5, 10, 0), LD(6, 10, 8), LD(7, 10, 16), LD(8, 10, 24),
        LD(28, 10, 32), LD(29, 10, 40), LD(30, 10, 48), LD(31, 10, 56),
        BEQ(5, 0, 36), BEQ(6, 0, 32), BEQ(30, 0, 28),
        BNE(6, 28, 24), BNE(7, 29, 20), BNE(29, 30, 16), BGEU(31, 8, 12),
        ADDI(10, 0, 0), JALR(0, 1, 0),
        ADDI(10, 0, 1), JALR(0, 1, 0),
    ]
    for idx, w in enumerate(words):
        if (w & 0x7F) == 0x73:
            raise RuntimeError(f"Forbidden SYSTEM opcode 0x73 at inst {idx}")
    return [w & 0xFFFFFFFF for w in words]


# ---------------------------------------------------------------------------
# Toolchain Binaries
# ---------------------------------------------------------------------------


@dataclasses.dataclass(frozen=True)
class ToolchainBinaries:
    wrela: Path
    wrela_admit: Path
    wrela_serve_core: Path


def resolve_cargo_binaries() -> ToolchainBinaries:
    rel = REPO_ROOT / "target" / "release"
    bins = ToolchainBinaries(
        wrela=rel / "wrela",
        wrela_admit=rel / "wrela-admit",
        wrela_serve_core=rel / "wrela-serve-core",
    )
    if all(p.is_file() for p in (bins.wrela, bins.wrela_admit, bins.wrela_serve_core)):
        return bins
    build_res = run_cmd(
        ["cargo", "build", "--release", "--bin", "wrela", "--bin", "wrela-admit", "--bin", "wrela-serve-core"],
        cwd=REPO_ROOT,
    )
    if build_res.returncode != 0:
        raise RuntimeError(f"Failed to build release binaries:\n{build_res.stdout}\n{build_res.stderr}")
    return bins


# ---------------------------------------------------------------------------
# Gate 1: Source Hygiene + Zero-Warning Lean Compilation + Dynamic Axioms
# ---------------------------------------------------------------------------


def audit_lean_module(
    lean_path: Path,
    module_name: str,
    required_theorems: Sequence[str],
    extra_check_decl: str = "",
    namespace_filter: Optional[str] = None,
) -> Dict[str, Any]:
    if not lean_path.is_file():
        raise RuntimeError(f"Missing Lean proof file: {lean_path}")
    code_only = _strip_lean_comments(lean_path.read_text(encoding="utf-8"))
    hits = sorted(set(FORBIDDEN_LEAN_RE.findall(code_only)))
    if hits:
        raise RuntimeError(f"Forbidden Lean keyword(s) in {lean_path}: {hits}")

    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix=f"wrela_lease_audit_{module_name}_") as td:
        td_path = Path(td)
        olean_path = td_path / f"{module_name}.olean"
        comp = run_cmd(["lake", "env", "lean", "-o", str(olean_path), str(lean_path)], cwd=REPO_ROOT)
        if comp.returncode != 0:
            raise RuntimeError(f"Lean compile failed for {lean_path}:\n{comp.stdout}\n{comp.stderr}")
        if "warning:" in comp.stdout.lower() or "warning:" in comp.stderr.lower():
            raise RuntimeError(f"Lean warnings in {lean_path}:\n{comp.stdout}\n{comp.stderr}")

        if namespace_filter:
            pred = (
                f'let s := name.toString; '
                f's.startsWith "{namespace_filter}." || '
                f'(s.splitOn ".{namespace_filter}.").length > 1 || '
                f'name == `rv64_words_match_python'
            )
        else:
            pred = f'env.getModuleIdxFor? name == some modIdx'

        audit_src = f"""import Lean
import {module_name}

open Lean

{extra_check_decl}

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  let some modIdx := env.getModuleIdx? `{module_name}
    | throwError "module `{module_name}` not loaded"
  let stdAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]
  let thms := env.constants.fold (init := ([] : List Name)) fun acc name cinfo =>
    match cinfo with
    | .thmInfo _ =>
      if ({pred}) then name :: acc else acc
    | _ => acc
  if thms.isEmpty then
    throwError "Dynamic axiom audit discovered 0 theorems in {module_name}"
  let mut records : List (String × List String) := []
  for name in thms do
    let axsArr ← Lean.collectAxioms name
    let axs := axsArr.toList
    for ax in axs do
      if !stdAxioms.contains ax then
        throwError s!"FORBIDDEN AXIOM {{ax}} on theorem {{name}}"
    records := (name.toString, (axs.map Name.toString).mergeSort (· < ·)) :: records
  for (n, axs) in records.mergeSort (fun a b => a.1 < b.1) do
    IO.println s!"AXIOM_AUDIT\\t{{n}}\\t{{String.intercalate "," axs}}"
  IO.println s!"AXIOM_AUDIT_TOTAL\\t{{records.length}}"
"""
        audit_file = td_path / "Audit.lean"
        audit_file.write_text(audit_src, encoding="utf-8")
        env = os.environ.copy()
        lp = env.get("LEAN_PATH", "")
        env["LEAN_PATH"] = f"{td_path}:{lp}" if lp else str(td_path)
        aud = run_cmd(["lake", "env", "lean", str(audit_file)], cwd=REPO_ROOT, env=env)
        if aud.returncode != 0:
            raise RuntimeError(f"Dynamic axiom audit failed for {lean_path}:\n{aud.stdout}\n{aud.stderr}")

        axiom_map: Dict[str, List[str]] = {}
        reported_total: Optional[int] = None
        for line in aud.stdout.splitlines():
            if line.startswith("AXIOM_AUDIT\t"):
                parts = line.split("\t")
                thm = parts[1]
                axs = [a.strip() for a in (parts[2] if len(parts) > 2 else "").split(",") if a.strip()]
                axiom_map[thm] = axs
            elif line.startswith("AXIOM_AUDIT_TOTAL\t"):
                reported_total = int(line.split("\t")[1])

        if reported_total is None or reported_total == 0 or reported_total != len(axiom_map):
            raise RuntimeError(f"Unexpected axiom audit count for {module_name}: {reported_total} vs {len(axiom_map)}")

        missing = [
            req for req in required_theorems
            if req not in axiom_map and not any(k == req or k.endswith(f".{req}") for k in axiom_map)
        ]
        if missing:
            raise RuntimeError(f"Missing required theorems in {module_name}: {missing}")

        all_axioms: Set[str] = set()
        sorry_count = 0
        for thm, axs in axiom_map.items():
            if "sorryAx" in axs:
                sorry_count += 1
            bad = [a for a in axs if a not in STANDARD_AXIOMS]
            if bad:
                raise RuntimeError(f"Disallowed axioms on {thm}: {bad}")
            all_axioms.update(axs)

    return {
        "file": str(lean_path.relative_to(REPO_ROOT)),
        "module": module_name,
        "audited_theorems_total": len(axiom_map),
        "axioms_union": sorted(all_axioms),
        "sorry_count": sorry_count,
        "wall_s": round(time.perf_counter() - t0, 2),
        "status": "PASS",
    }


def gate1_lean_and_axioms() -> Dict[str, Any]:
    expected_auth_words = build_lease_auth_rv64_words()
    word_lits = ", ".join(f"0x{w:08x}#32" for w in expected_auth_words)
    extra_model = f"theorem rv64_words_match_python : WrelaLeaseWitness.leaseAuthRv64Words = [{word_lits}] := rfl"

    model_audit = audit_lean_module(
        MODEL_PROOF_PATH, "LeaseTimerProof", sorted(REQUIRED_MODEL_THEOREMS),
        extra_check_decl=extra_model, namespace_filter="WrelaLeaseWitness",
    )
    rv64_audit = audit_lean_module(
        RV64_SOLUTION_PATH, "LeaseTimerRv64Solution", RV64_SOLUTION_REQUIRED,
    )
    wasm_audit = audit_lean_module(
        WASM_SOLUTION_PATH, "LeaseTimerWasmSolution", WASM_SOLUTION_REQUIRED,
    )
    axioms_union = sorted(
        set(model_audit["axioms_union"]) | set(rv64_audit["axioms_union"]) | set(wasm_audit["axioms_union"])
    )
    total_theorems = (
        int(model_audit["audited_theorems_total"])
        + int(rv64_audit["audited_theorems_total"])
        + int(wasm_audit["audited_theorems_total"])
    )
    total_sorry = int(model_audit["sorry_count"]) + int(rv64_audit["sorry_count"]) + int(wasm_audit["sorry_count"])
    return {
        "audit_mode": "dynamic_all_module_theorems_via_Lean.collectAxioms",
        "audited_theorems_total": total_theorems,
        "axioms_union": axioms_union,
        "sorry_count": total_sorry,
        "modules": {
            "logical_model": model_audit,
            "rv64im_solution": rv64_audit,
            "wasm_int_solution": wasm_audit,
        },
        "status": "PASS",
    }


# ---------------------------------------------------------------------------
# Gate 2: Canonical Dual-Target Spec Check + Standalone `lease_auth` Parity
# ---------------------------------------------------------------------------


def verify_single_canonical_spec(bins: ToolchainBinaries, spec_path: Path) -> Dict[str, str]:
    chk = run_cmd([str(bins.wrela), "check-spec", str(spec_path), "--root", str(REPO_ROOT), "--json"])
    if chk.returncode != 0:
        raise RuntimeError(f"wrela check-spec failed for {spec_path}:\n{chk.stdout}\n{chk.stderr}")
    chk_json = json.loads(chk.stdout)
    if chk_json.get("spec_version") != "canonical" or chk_json.get("source_authority") != "canonical_only":
        raise RuntimeError(f"Unexpected canonical metadata for {spec_path}: {chk_json}")

    with tempfile.TemporaryDirectory(prefix="wrela_lease_canon_") as td:
        out_dir = Path(td) / "expanded"
        exp = run_cmd([str(bins.wrela), "expand", str(spec_path), "--out-dir", str(out_dir), "--json"])
        if exp.returncode != 0:
            raise RuntimeError(f"wrela expand failed for {spec_path}:\n{exp.stdout}\n{exp.stderr}")
        exp_json = json.loads(exp.stdout)
        beh_id = str(exp_json["behavior_id"])
        dep_id = str(exp_json["deploy_id"])
        if chk_json.get("behavior_id") != beh_id:
            raise RuntimeError(f"BehaviorId mismatch check-spec vs expand for {spec_path}")

        t0 = run_cmd([
            str(bins.wrela_admit), "verify-canonical",
            "--spec", str(spec_path),
            "--behavior-tlv", str(out_dir / "behavior.tlv"),
            "--deploy-tlv", str(out_dir / "deploy.tlv"),
            "--defaults", str(DEFAULTS_WRELA),
            "--behavior-id", beh_id,
            "--deploy-id", dep_id,
            "--json",
        ])
        if t0.returncode != 0:
            raise RuntimeError(f"Tier 0A verify-canonical failed for {spec_path}:\n{t0.stdout}\n{t0.stderr}")
        t0_json = json.loads(t0.stdout)
        if t0_json.get("behavior_id") != beh_id or t0_json.get("deploy_id") != dep_id:
            raise RuntimeError(f"Tier 0A ID mismatch: {t0_json}")

    return {
        "spec_path": str(spec_path.relative_to(REPO_ROOT)),
        "behavior_id": beh_id,
        "deploy_id": dep_id,
        "tier0a_roundtrip": "PASS",
    }


def _eval_lease_auth_wasm_batch(vectors: Sequence[Tuple[int, ...]]) -> Tuple[List[int], List[str]]:
    engines_checked: List[str] = []
    expected_out: Optional[List[int]] = None
    wasmtime_bin = shutil.which("wasmtime")
    if wasmtime_bin:
        wt_out: List[int] = []
        for vec in vectors:
            proc = _run_in_seccomp_bwrap(
                "wasm", wasmtime_bin,
                ["run", "-C", "cache=n", "-C", "parallel-compilation=n", "--invoke", "lease_authorize", "/tmp/lease_auth.wasm", *(str(v) for v in vec)],
                ro_binds=[(AUTH_WASM_PATH, "/tmp/lease_auth.wasm")],
                timeout_s=10.0,
            )
            if proc.returncode != 0:
                raise RuntimeError(f"wasmtime lease_authorize failed (rc={proc.returncode}): {proc.stderr.decode(errors='replace')}")
            lines = [ln.strip() for ln in proc.stdout.decode().splitlines() if ln.strip()]
            wt_out.append(int(lines[-1]))
        engines_checked.append("wasmtime (bwrap+seccomp)")
        expected_out = wt_out

    node_bin = shutil.which("node")
    if node_bin:
        js = (
            "const fs = require('fs');\n"
            "const bytes = fs.readFileSync('/tmp/lease_auth.wasm');\n"
            "const vecs = JSON.parse(fs.readFileSync(0, 'utf8'));\n"
            "(async () => {\n"
            "  const { instance } = await WebAssembly.instantiate(bytes, {});\n"
            "  const fn = instance.exports.lease_authorize;\n"
            "  const res = vecs.map(v => Number(fn(...v.map(BigInt))));\n"
            "  process.stdout.write(JSON.stringify(res));\n"
            "})().catch(e => { console.error(e); process.exit(1); });\n"
        )
        proc = _run_in_seccomp_bwrap(
            "wasm", node_bin, ["-e", js],
            ro_binds=[(AUTH_WASM_PATH, "/tmp/lease_auth.wasm")],
            stdin_bytes=json.dumps([list(v) for v in vectors]).encode("utf-8"),
            timeout_s=15.0,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"node lease_authorize failed (rc={proc.returncode}): {proc.stderr.decode(errors='replace')}")
        node_out = [int(x) for x in json.loads(proc.stdout.decode())]
        if expected_out is not None and node_out != expected_out:
            raise RuntimeError(f"wasmtime vs node mismatch on lease_authorize: {expected_out} != {node_out}")
        expected_out = node_out
        engines_checked.append("node (bwrap+seccomp)")

    if expected_out is None:
        raise RuntimeError("Neither wasmtime nor node found for standalone lease_auth Wasm check")
    return expected_out, engines_checked


def gate2_specs_and_standalone_auth(bins: ToolchainBinaries) -> Dict[str, Any]:
    rv64_spec = verify_single_canonical_spec(bins, RV64_SPEC_PATH)
    wasm_spec = verify_single_canonical_spec(bins, WASM_SPEC_PATH)
    if rv64_spec["behavior_id"] != wasm_spec["behavior_id"]:
        raise RuntimeError(
            f"Dual-target BehaviorId mismatch: rv64={rv64_spec['behavior_id']} != wasm={wasm_spec['behavior_id']}"
        )
    if rv64_spec["deploy_id"] == wasm_spec["deploy_id"]:
        raise RuntimeError("Expected distinct DeployIds for rv64im vs wasm_int")

    # Standalone 76-byte RV64 + 215-byte Wasm `lease_auth` differential parity in bwrap+seccomp
    expected_words = build_lease_auth_rv64_words()
    expected_bytes = b"".join(struct.pack("<I", w) for w in expected_words)
    actual_bytes = AUTH_RV64_BIN_PATH.read_bytes()
    if actual_bytes != expected_bytes:
        raise RuntimeError("lease_auth_rv64.bin bytes do not match assembled words")

    wat2wasm = shutil.which("wat2wasm")
    if wat2wasm:
        with tempfile.TemporaryDirectory(prefix="wrela_lease_wat_") as td:
            out_wasm = Path(td) / "lease_auth.wasm"
            r = run_cmd([wat2wasm, str(AUTH_WAT_PATH), "-o", str(out_wasm)])
            if r.returncode != 0:
                raise RuntimeError(f"wat2wasm failed: {r.stderr}")
            if out_wasm.read_bytes() != AUTH_WASM_PATH.read_bytes():
                raise RuntimeError("lease_auth.wasm out of sync with lease_auth.wat")

    vectors: List[Tuple[int, ...]] = [
        (1, 7, 1, 100, 7, 1, 1, 99),   # ok: 99 < 100
        (1, 7, 1, 100, 7, 1, 1, 100),  # reject: exact expiry boundary 100 == 100
        (1, 7, 1, 100, 7, 1, 1, 101),  # reject: past expiry
        (0, 7, 1, 100, 7, 1, 1, 50),   # reject: suspended authority
        (1, 0, 1, 100, 0, 1, 1, 50),   # reject: no holder
        (1, 7, 1, 100, 8, 1, 1, 50),   # reject: wrong holder (exclusivity)
        (1, 7, 1, 100, 7, 1, 2, 50),   # reject: stale epoch after reboot
        (1, 7, 0, 100, 7, 0, 0, 50),   # reject: epoch 0 fail-closed
    ]
    expected_results = [0, 1, 1, 1, 1, 1, 1, 1]
    wasm_out, wasm_engines = _eval_lease_auth_wasm_batch(vectors)
    rv64_out = [run_pure_qemu_seccomp(expected_words, v) for v in vectors]
    if wasm_out != expected_results or rv64_out != expected_results:
        raise RuntimeError(f"Standalone lease_auth parity mismatch: expected={expected_results}, wasm={wasm_out}, rv64={rv64_out}")

    return {
        "behavior_id": rv64_spec["behavior_id"],
        "behavior_id_identical_across_targets": True,
        "rv64_deploy_id": rv64_spec["deploy_id"],
        "wasm_deploy_id": wasm_spec["deploy_id"],
        "standalone_auth_vectors": len(vectors),
        "standalone_auth_engines": ["qemu-riscv64 (bwrap+seccomp)", *wasm_engines],
        "status": "PASS",
    }


# ---------------------------------------------------------------------------
# Gate 3: Live 6/6 Sandboxed Dual-Target Admission (`rv64im` + `wasm_int` + adapter)
# ---------------------------------------------------------------------------


def assert_six_kernel_admitted(label: str, data: Dict[str, Any]) -> None:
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


def gate3_live_dual_target_admission(bins: ToolchainBinaries, cas_dir: Path) -> Dict[str, Any]:
    rv64_res = run_cmd([
        str(bins.wrela), "admit",
        "--spec", str(RV64_SPEC_PATH),
        "--bin", str(RV64_BIN_PATH),
        "--cost", RV64_COST_BOUND,
        "--solution-lean", str(RV64_SOLUTION_PATH),
        "--cas", str(cas_dir),
        "--root", str(REPO_ROOT),
        "--json",
    ])
    if rv64_res.returncode != 0:
        raise RuntimeError(f"Live RV64IM admission failed (rc={rv64_res.returncode}):\n{rv64_res.stdout}\n{rv64_res.stderr}")
    rv64_json = json.loads(rv64_res.stdout)
    assert_six_kernel_admitted("rv64im", rv64_json)

    wasm_res = run_cmd([
        str(bins.wrela), "admit",
        "--spec", str(WASM_SPEC_PATH),
        "--bin", str(WASM_BIN_PATH),
        "--target", "wasm_int",
        "--cost", WASM_COST_BOUND,
        "--challenge-lean", str(WASM_CHALLENGE_PATH),
        "--solution-lean", str(WASM_SOLUTION_PATH),
        "--cas", str(cas_dir),
        "--root", str(REPO_ROOT),
        "--json",
    ])
    if wasm_res.returncode != 0:
        raise RuntimeError(f"Live wasm_int admission failed (rc={wasm_res.returncode}):\n{wasm_res.stdout}\n{wasm_res.stderr}")
    wasm_json = json.loads(wasm_res.stdout)
    assert_six_kernel_admitted("wasm_int", wasm_json)

    adp_res = run_cmd([
        str(bins.wrela_admit), "admit-adapter",
        "--bin", str(FRAME_ADAPTER_WASM),
        "--solution-lean", str(FRAME_ADAPTER_SOLUTION),
        "--cas", str(cas_dir),
        "--root", str(REPO_ROOT),
        "--json",
    ])
    if adp_res.returncode != 0:
        raise RuntimeError(f"Live frame_adapter admission failed (rc={adp_res.returncode}):\n{adp_res.stdout}\n{adp_res.stderr}")
    adp_json = json.loads(adp_res.stdout)
    assert_six_kernel_admitted("frame_adapter", adp_json)

    if rv64_json["behavior_id"] != wasm_json["behavior_id"]:
        raise RuntimeError(f"BehaviorId mismatch: rv64={rv64_json['behavior_id']} != wasm={wasm_json['behavior_id']}")
    if rv64_json["target_id"] == wasm_json["target_id"]:
        raise RuntimeError("Expected distinct TargetIds for rv64im vs wasm_int")

    for target, expected_rcpt in (("rv64im", rv64_json["receipt_id"]), ("wasm_int", wasm_json["receipt_id"])):
        sel = run_cmd([
            str(bins.wrela), "select",
            "--spec", str(RV64_SPEC_PATH),
            "--target", target,
            "--cas", str(cas_dir),
            "--json",
        ])
        if sel.returncode != 0:
            raise RuntimeError(f"wrela select --target {target} failed:\n{sel.stdout}\n{sel.stderr}")
        sel_json = json.loads(sel.stdout)
        got_rcpt = sel_json.get("selected", {}).get("receipt_id")
        if got_rcpt != expected_rcpt:
            raise RuntimeError(f"wrela select --target {target} got {got_rcpt}, expected {expected_rcpt}")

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


# ---------------------------------------------------------------------------
# Gate 4: Live Negative Admission Rejections (Mutated RV64 + Mutated Wasm)
# ---------------------------------------------------------------------------


def _count_files_recursive(root: Path) -> int:
    if not root.exists():
        return 0
    return sum(1 for p in root.rglob("*") if p.is_file())


def _extract_rejection_reason(proc: subprocess.CompletedProcess[str]) -> str:
    combined = (proc.stdout + "\n" + proc.stderr).strip()
    try:
        obj = json.loads(proc.stdout)
        verdict = obj.get("verdict")
        if isinstance(verdict, dict) and verdict.get("failure_reason"):
            return str(verdict["failure_reason"])
        if obj.get("error"):
            return str(obj["error"])
    except Exception:
        pass
    for line in combined.splitlines():
        s = line.strip()
        if s:
            return s
    return combined


def _assert_live_negative_rejection(
    label: str,
    proc: subprocess.CompletedProcess[str],
    empty_cas: Path,
    expected_substrings: Sequence[str],
) -> Dict[str, Any]:
    if proc.returncode == 0 or proc.returncode == 2:
        raise RuntimeError(
            f"[{label}] expected non-zero, non-2 rejection rc, got rc={proc.returncode}\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    combined = (proc.stdout + "\n" + proc.stderr).strip()
    generic_bad = ("No such file or directory", "unknown flag", "Usage:", "invalid argument", "parse error")
    for g in generic_bad:
        if g.lower() in combined.lower():
            raise RuntimeError(f"[{label}] rejected with generic CLI/file/syntax error ({g!r}): {combined}")

    reason = _extract_rejection_reason(proc)
    if not any(sub.lower() in combined.lower() for sub in expected_substrings):
        raise RuntimeError(
            f"[{label}] rejection did not match expected comparator/digest reason {expected_substrings}: "
            f"got reason={reason!r}\nFULL:\n{combined}"
        )
    leaked = _count_files_recursive(empty_cas)
    if leaked != 0:
        raise RuntimeError(f"[{label}] leaked {leaked} files into empty .cas/ directory!")
    return {
        "returncode": proc.returncode,
        "rejection_reason": reason,
        "cas_files_leaked": leaked,
        "status": "PASS",
    }


def gate4_live_negative_admissions(bins: ToolchainBinaries) -> Dict[str, Any]:
    with tempfile.TemporaryDirectory(prefix="wrela_lease_neg_") as td:
        td_path = Path(td)

        # 4a. RV64 expiry-boundary mutation: word[71] bgeu (0xf747f2e3) -> bltu (0xf747e2e3)
        rv_raw = bytearray(RV64_BIN_PATH.read_bytes())
        orig_w71 = struct.unpack_from("<I", rv_raw, 71 * 4)[0]
        if orig_w71 != 0xF747F2E3:
            raise RuntimeError(f"Expected RV64 word[71]=0xf747f2e3 (bgeu expiry guard), got 0x{orig_w71:08x}")
        struct.pack_into("<I", rv_raw, 71 * 4, 0xF747E2E3)
        mut_rv_bin = td_path / "mutated_lease_rv64.bin"
        mut_rv_bin.write_bytes(bytes(rv_raw))
        neg_rv_cas = td_path / "neg_rv_cas"
        neg_rv_cas.mkdir()

        rv_neg_proc = run_cmd([
            str(bins.wrela), "admit",
            "--spec", str(RV64_SPEC_PATH),
            "--bin", str(mut_rv_bin),
            "--cost", RV64_COST_BOUND,
            "--solution-lean", str(RV64_SOLUTION_PATH),
            "--cas", str(neg_rv_cas),
            "--root", str(REPO_ROOT),
            "--json",
        ])
        rv_neg = _assert_live_negative_rejection(
            "neg_rv64_expiry_guard_mutated",
            rv_neg_proc,
            neg_rv_cas,
            ("does not match Challenge", "candidate_words_exact", "type mismatch", "comparator"),
        )
        rv_neg["mutation"] = "word[71] bgeu (0xf747f2e3) -> bltu (0xf747e2e3) in authorize expiry check"

        # 4b. Wasm expiry-boundary mutation: byte[767] i64.ge_u (0x5a) -> i64.gt_u (0x56)
        wasm_raw = bytearray(WASM_BIN_PATH.read_bytes())
        if wasm_raw[767] != 0x5A:
            raise RuntimeError(f"Expected Wasm byte[767]=0x5a (i64.ge_u expiry guard), got 0x{wasm_raw[767]:02x}")
        wasm_raw[767] = 0x56  # i64.gt_u weakens tick >= expiry to tick > expiry (admits stale holder at tick == expiry!)
        mut_wasm_bin = td_path / "mutated_lease.wasm"
        mut_wasm_bin.write_bytes(bytes(wasm_raw))
        neg_wasm_cas = td_path / "neg_wasm_cas"
        neg_wasm_cas.mkdir()

        wasm_neg_proc = run_cmd([
            str(bins.wrela), "admit",
            "--spec", str(WASM_SPEC_PATH),
            "--bin", str(mut_wasm_bin),
            "--target", "wasm_int",
            "--cost", WASM_COST_BOUND,
            "--challenge-lean", str(WASM_CHALLENGE_PATH),
            "--solution-lean", str(WASM_SOLUTION_PATH),
            "--cas", str(neg_wasm_cas),
            "--root", str(REPO_ROOT),
            "--json",
        ])
        wasm_neg = _assert_live_negative_rejection(
            "neg_wasm_expiry_boundary_weakened",
            wasm_neg_proc,
            neg_wasm_cas,
            ("do not match exact --bin file", "expectedDigest", "candidate_bytes_exact", "does not match"),
        )
        wasm_neg["mutation"] = "byte[767] i64.ge_u (0x5a) -> i64.gt_u (0x56) weakening authorize tick == expiry boundary"

    return {
        "rv64im_mutated_expiry_guard": rv_neg,
        "wasm_int_weakened_expiry_boundary": wasm_neg,
        "status": "PASS",
    }


# ---------------------------------------------------------------------------
# Live Tier 1 `wrela-serve-core` Handle + Meta/Caps Builder
# ---------------------------------------------------------------------------


def write_lease_meta_and_caps(
    work_dir: Path,
    behavior_id: str,
    deploy_id: str,
    tag: str,
) -> Tuple[Path, Path]:
    meta_path = work_dir / f"meta_{tag}.json"
    caps_path = work_dir / f"caps_{tag}.json"
    meta = {
        "schema_version": 1,
        "spec_name": "lease_timer",
        "behavior_id": behavior_id,
        "deploy_id": deploy_id,
        "state_word_count": 9,
        "durable_word_indices": [0, 1, 2, 3, 4, 5, 6, 7, 8],
        "default_init_words": [0, 0, 0, 1, 1, 1, 0, 1, 0],
        "abi_secret_indices": [],
        "handlers": [
            {"cmd_id": 0, "name": "acquire", "arg_count": 3},
            {"cmd_id": 1, "name": "authorize", "arg_count": 3},
            {"cmd_id": 2, "name": "release", "arg_count": 2},
            {"cmd_id": 3, "name": "tick_clock", "arg_count": 2},
            {"cmd_id": 4, "name": "revalidate_epoch", "arg_count": 3},
        ],
        "effects": [
            {"tag": 0, "name": "lease_event_0", "arity": 3},
        ],
        "max_effects": 1,
        "allow_zkr": False,
    }
    caps = {
        "allowed_effects": ["lease_event_0"],
        "allow_tcp_send": True,
        "tcp_bind": "127.0.0.1:0",
    }
    meta_path.write_text(json.dumps(meta, indent=2), encoding="utf-8")
    caps_path.write_text(json.dumps(caps, indent=2), encoding="utf-8")
    return meta_path, caps_path


def clock_monitor_companion_path(state_file: Path) -> Path:
    return state_file.with_name(state_file.name + ".clock_monitor.json")


class LiveServeCoreHandle:
    """Manages a live Tier 1 `wrela-serve-core` TCP process with attached ClockMonitor."""

    def __init__(
        self,
        bins: ToolchainBinaries,
        cas_dir: Path,
        meta_path: Path,
        caps_path: Path,
        target: str,
        state_file: Path,
        out_log: Path,
        clock_epoch: int = 1,
        clock_tick: int = 0,
        max_step: int = 50,
        max_stall: int = 4,
        max_skew: int = 4,
        max_pending: int = 16,
        default_deadline: int = 10,
        host_id: str = "lease-host-a",
    ) -> None:
        self.t_spawn = time.monotonic()
        cmd = [
            str(bins.wrela_serve_core),
            "--meta", str(meta_path),
            "--caps", str(caps_path),
            "--cas", str(cas_dir),
            "--root", str(REPO_ROOT),
            "--target", target,
            "--state-file", str(state_file),
            "--out-log", str(out_log),
            "--clock-policy", "authoritative_epoch_clock",
            "--clock-epoch", str(clock_epoch),
            "--clock-tick", str(clock_tick),
            "--clock-max-step", str(max_step),
            "--clock-max-stall", str(max_stall),
            "--clock-max-skew", str(max_skew),
            "--clock-max-pending", str(max_pending),
            "--clock-default-deadline", str(default_deadline),
            "--clock-host-id", host_id,
            "--require-clock",
            "--tcp", "127.0.0.1:0",
        ]
        self.proc = subprocess.Popen(
            cmd, cwd=str(REPO_ROOT), stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        )
        assert self.proc.stdout is not None
        line = self.proc.stdout.readline().strip()
        if not line.startswith("LISTENING "):
            stderr_txt = self.proc.stderr.read() if self.proc.stderr else ""
            rc = self.proc.poll()
            raise RuntimeError(
                f"wrela-serve-core ({target}) failed to start (rc={rc}): stdout={line!r}, stderr={stderr_txt!r}"
            )
        addr_s = line.split(" ", 1)[1].strip()
        host, port_s = addr_s.rsplit(":", 1)
        self.startup_ms = (time.monotonic() - self.t_spawn) * 1000.0
        self.sock = socket.create_connection((host, int(port_s)), timeout=10.0)
        self.rfile = self.sock.makefile("r", encoding="utf-8")
        self.wfile = self.sock.makefile("w", encoding="utf-8")

    def call(
        self,
        handler: str,
        args: List[int],
        clock: Optional[Tuple[int, int]] = None,
        clock_action: Optional[str] = None,
        correlation_id: Optional[int] = None,
        deadline_ticks: Optional[int] = None,
    ) -> Tuple[Dict[str, Any], float]:
        payload: Dict[str, Any] = {"handler": handler, "args": args}
        if clock is not None:
            payload["clock"] = {"epoch": clock[0], "tick": clock[1]}
        if clock_action is not None:
            payload["clock_action"] = clock_action
        if correlation_id is not None:
            payload["correlation_id"] = correlation_id
        if deadline_ticks is not None:
            payload["deadline_ticks"] = deadline_ticks
        t0 = time.perf_counter()
        self.wfile.write(json.dumps(payload) + "\n")
        self.wfile.flush()
        raw = self.rfile.readline()
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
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
        try:
            self.wfile.close()
            self.rfile.close()
            self.sock.close()
        except OSError:
            pass
        if self.proc.poll() is None:
            self.proc.send_signal(signal.SIGKILL)
            self.proc.wait(timeout=5.0)


def run_events_batch(
    bins: ToolchainBinaries,
    cas_dir: Path,
    meta_path: Path,
    caps_path: Path,
    target: str,
    state_file: Path,
    out_log: Path,
    events: Sequence[Dict[str, Any]],
    clock_epoch: int = 1,
    clock_tick: int = 0,
    max_step: int = 50,
    max_stall: int = 2,
    max_pending: int = 16,
    default_deadline: int = 10,
) -> Dict[str, Any]:
    ev_file = state_file.parent / f"events_{target}_{int(time.time() * 1000) % 100000}.ndjson"
    ev_file.write_text("\n".join(json.dumps(e) for e in events) + "\n", encoding="utf-8")
    res = run_cmd([
        str(bins.wrela_serve_core),
        "--meta", str(meta_path),
        "--caps", str(caps_path),
        "--cas", str(cas_dir),
        "--root", str(REPO_ROOT),
        "--target", target,
        "--state-file", str(state_file),
        "--out-log", str(out_log),
        "--events", str(ev_file),
        "--clock-policy", "authoritative_epoch_clock",
        "--clock-epoch", str(clock_epoch),
        "--clock-tick", str(clock_tick),
        "--clock-max-step", str(max_step),
        "--clock-max-stall", str(max_stall),
        "--clock-max-skew", "4",
        "--clock-max-pending", str(max_pending),
        "--clock-default-deadline", str(default_deadline),
        "--require-clock",
        "--json",
    ])
    if res.returncode != 0:
        raise RuntimeError(f"wrela-serve-core --events ({target}) failed:\n{res.stdout}\n{res.stderr}")
    return json.loads(res.stdout)


# ---------------------------------------------------------------------------
# Gate 5: Live Tier 1 Execution + ClockMonitor + SIGKILL + Bidirectional Swap
# ---------------------------------------------------------------------------


def run_live_target_scenarios(
    bins: ToolchainBinaries,
    cas_dir: Path,
    work_dir: Path,
    target: str,
    behavior_id: str,
    deploy_id: str,
) -> Dict[str, Any]:
    tdir = work_dir / f"live_{target}"
    tdir.mkdir(parents=True, exist_ok=True)
    meta, caps = write_lease_meta_and_caps(tdir, behavior_id, deploy_id, target)

    # 5a. Exact expiry boundary, exclusivity, and duplicate response handling
    state_a = tdir / "state_core.json"
    out_a = tdir / "out_core.ndjson"
    runner = LiveServeCoreHandle(bins, cas_dir, meta, caps, target, state_a, out_a, max_stall=8)
    try:
        # Acquire holder=101, ttl=10, epoch=1 at tick 0 (expiry=10), trigger deadline corr=1
        r, _ = runner.call("acquire", [101, 10, 1], clock=(1, 0), clock_action="trigger", correlation_id=1, deadline_ticks=10)
        assert r["status"] == "ok" and r["reply"] == 1 and len(r["effects"]) == 1, f"[{target}] acquire failed: {r}"

        # Exclusivity: contender 202 rejected while active
        r, _ = runner.call("acquire", [202, 5, 1], clock=(1, 5), clock_action="tick")
        assert r["status"] == "reject", f"[{target}] exclusivity failed: {r}"

        # Exact boundary: tick=9 ok, tick=10 REJECT, resolve corr=1 at tick=10, tick=11 REJECT
        r, _ = runner.call("authorize", [101, 1, 9], clock=(1, 9), clock_action="tick")
        assert r["status"] == "ok" and r["reply"] == 1, f"[{target}] authorize at tick=9 failed: {r}"

        r, _ = runner.call("authorize", [101, 1, 10], clock=(1, 10), clock_action="tick")
        assert r["status"] == "reject", f"[{target}] authorize at exact expiry tick=10 must reject: {r}"

        r, _ = runner.call("tick_clock", [1, 10], clock=(1, 10), clock_action="response", correlation_id=1)
        assert r["status"] == "ok" and r["reply"] == 10, f"[{target}] tick_clock at expiry failed: {r}"

        # Duplicate response for already-resolved correlation_id=1 ignored cleanly
        r, _ = runner.call("authorize", [101, 1, 11], clock=(1, 11), clock_action="response", correlation_id=1)
        assert r["status"] == "reject", f"[{target}] authorize at tick=11 must reject: {r}"

        # Re-acquire after expiry by holder=202 + clean release
        r, _ = runner.call("acquire", [202, 8, 1], clock=(1, 11), clock_action="trigger", correlation_id=2, deadline_ticks=8)
        assert r["status"] == "ok" and r["reply"] == 1, f"[{target}] post-expiry acquire failed: {r}"
        r, _ = runner.call("release", [202, 1], clock=(1, 12), clock_action="response", correlation_id=2)
        assert r["status"] == "ok" and r["reply"] == 1, f"[{target}] release failed: {r}"
    finally:
        runner.stop_graceful()

    st_a = json.loads(state_a.read_text(encoding="utf-8"))
    mon_a = json.loads(clock_monitor_companion_path(state_a).read_text(encoding="utf-8"))
    if st_a.get("durable_words") != [0, 0, 0, 1, 1, 1, 10, 1, 0]:
        raise RuntimeError(f"[{target}] unexpected durable_words after boundary+release: {st_a}")
    if mon_a.get("duplicate_replies_ignored", 0) < 1:
        raise RuntimeError(f"[{target}] expected duplicate_replies_ignored >= 1, got {mon_a}")

    # 5a-reuse. Active correlation_id reuse rejected as `operational_fault` by Tier 1 ClockMonitor
    reuse_dir = tdir / "reuse"
    reuse_dir.mkdir(exist_ok=True)
    reuse_summary = run_events_batch(
        bins, cas_dir, meta, caps, target,
        reuse_dir / "state.json", reuse_dir / "out.ndjson",
        events=[
            {"handler": "acquire", "args": [101, 10, 1], "clock": {"epoch": 1, "tick": 0}, "clock_action": "trigger", "correlation_id": 50, "deadline_ticks": 10},
            {"handler": "authorize", "args": [101, 1, 4], "clock": {"epoch": 1, "tick": 4}, "clock_action": "trigger", "correlation_id": 50, "deadline_ticks": 10},
        ],
        max_stall=4,
    )
    reuse_tm = reuse_summary.get("temporal_monitor", {})
    if reuse_tm.get("verdict") != "operational_fault" or reuse_tm.get("operational_fault") is not True:
        raise RuntimeError(f"[{target}] duplicate active correlation_id expected operational_fault, got {reuse_tm}")
    reuse_mon = json.loads(clock_monitor_companion_path(reuse_dir / "state.json").read_text(encoding="utf-8"))
    if "duplicate active correlation_id 50" not in str(reuse_mon.get("operational_fault_reason", "")):
        raise RuntimeError(f"[{target}] unexpected operational_fault_reason: {reuse_mon}")

    # 5b. Stalled tick delivery -> safety holds unconditionally; verdict is `failed_environment_assumption`, NOT `guarantee_violated`
    stall_dir = tdir / "stall"
    stall_dir.mkdir(exist_ok=True)
    stall_summary = run_events_batch(
        bins, cas_dir, meta, caps, target,
        stall_dir / "state.json", stall_dir / "out.ndjson",
        events=[
            {"handler": "acquire", "args": [101, 10, 1], "clock": {"epoch": 1, "tick": 0}, "clock_action": "trigger", "correlation_id": 77, "deadline_ticks": 10},
            {"handler": "authorize", "args": [101, 1, 5], "clock": {"epoch": 1, "tick": 5}, "clock_action": "tick"},
            {"handler": "authorize", "args": [202, 1, 5], "clock": {"epoch": 1, "tick": 5}, "clock_action": "tick"},
            {"handler": "authorize", "args": [202, 1, 5], "clock": {"epoch": 1, "tick": 5}, "clock_action": "tick"},
            {"handler": "authorize", "args": [101, 1, 10], "clock": {"epoch": 1, "tick": 5}, "clock_action": "tick"},
        ],
        max_stall=2,
    )
    stall_tm = stall_summary.get("temporal_monitor", {})
    if stall_tm.get("verdict") != "failed_environment_assumption":
        raise RuntimeError(f"[{target}] stalled clock expected verdict=failed_environment_assumption, got {stall_tm}")
    if stall_tm.get("failed_environment_assumption") is not True or stall_tm.get("guarantee_violated") is not False:
        raise RuntimeError(f"[{target}] stalled clock misclassified safety vs assumption: {stall_tm}")
    # Verify safety held unconditionally during stall (wrong holder 202 and expired tick 10 were all rejected!)
    if stall_summary.get("accepted_events") != 2 or stall_summary.get("rejected_events") != 3:
        raise RuntimeError(f"[{target}] unexpected stall safety counts: {stall_summary}")

    # 5c. Pending response at trace end NEVER reported as proved / satisfied
    pend_dir = tdir / "pending"
    pend_dir.mkdir(exist_ok=True)
    pend_summary = run_events_batch(
        bins, cas_dir, meta, caps, target,
        pend_dir / "state.json", pend_dir / "out.ndjson",
        events=[
            {"handler": "acquire", "args": [101, 20, 1], "clock": {"epoch": 1, "tick": 0}, "clock_action": "trigger", "correlation_id": 88, "deadline_ticks": 20},
            {"handler": "authorize", "args": [101, 1, 5], "clock": {"epoch": 1, "tick": 5}, "clock_action": "tick"},
        ],
        max_stall=4,
    )
    pend_tm = pend_summary.get("temporal_monitor", {})
    if pend_tm.get("verdict") != "pending_response" or pend_tm.get("pending_response") is not True:
        raise RuntimeError(f"[{target}] pending trace must report pending_response (NEVER satisfied): {pend_tm}")
    if pend_tm.get("verdict") == "satisfied":
        raise RuntimeError(f"[{target}] pending trace falsely reported satisfied!")

    # 5d. Crash recovery (SIGKILL + restart preserving lease & outstanding deadline state!)
    crash_dir = tdir / "crash_sigkill"
    crash_dir.mkdir(exist_ok=True)
    crash_state = crash_dir / "state.json"
    crash_out = crash_dir / "out.ndjson"
    r1 = LiveServeCoreHandle(bins, cas_dir, meta, caps, target, crash_state, crash_out, max_stall=8)
    try:
        resp, _ = r1.call("acquire", [404, 25, 1], clock=(1, 0), clock_action="trigger", correlation_id=91, deadline_ticks=25)
        assert resp["status"] == "ok", f"[{target}] pre-crash acquire failed: {resp}"
        resp, _ = r1.call("authorize", [404, 1, 10], clock=(1, 10), clock_action="tick")
        assert resp["status"] == "ok", f"[{target}] pre-crash authorize failed: {resp}"
        # Abrupt SIGKILL without graceful shutdown!
        r1.crash_sigkill()
    except Exception:
        r1.stop_graceful()
        raise

    pre_mon = json.loads(clock_monitor_companion_path(crash_state).read_text(encoding="utf-8"))
    if len(pre_mon.get("active_obligations", [])) != 1 or pre_mon["active_obligations"][0].get("correlation_id") != 91:
        raise RuntimeError(f"[{target}] expected pending deadline corr=91 on disk after SIGKILL, got {pre_mon}")

    # Restart on the exact same durable state + companion clock monitor!
    r2 = LiveServeCoreHandle(bins, cas_dir, meta, caps, target, crash_state, crash_out, max_stall=8)
    try:
        resp, _ = r2.call("authorize", [404, 1, 24], clock=(1, 24), clock_action="tick")
        assert resp["status"] == "ok", f"[{target}] post-crash authorize at expiry-1 failed: {resp}"
        resp, _ = r2.call("authorize", [404, 1, 25], clock=(1, 25), clock_action="tick")
        assert resp["status"] == "reject", f"[{target}] post-crash authorize at exact expiry must reject: {resp}"
        resp, _ = r2.call("tick_clock", [1, 25], clock=(1, 25), clock_action="response", correlation_id=91)
        assert resp["status"] == "ok" and resp["reply"] == 25, f"[{target}] post-crash deadline resolve failed: {resp}"
    finally:
        r2.stop_graceful()

    post_mon = json.loads(clock_monitor_companion_path(crash_state).read_text(encoding="utf-8"))
    if len(post_mon.get("active_obligations", [])) != 0 or post_mon.get("resolved_count", 0) != 1:
        raise RuntimeError(f"[{target}] recovered deadline corr=91 did not resolve cleanly: {post_mon}")

    return {
        "target": target,
        "exact_expiry_boundary_and_exclusivity": "PASS",
        "duplicate_correlation_id_rejected": "PASS",
        "duplicate_replies_ignored": mon_a["duplicate_replies_ignored"],
        "stalled_clock_verdict": stall_tm["verdict"],
        "stalled_clock_guarantee_violated": stall_tm["guarantee_violated"],
        "pending_trace_verdict": pend_tm["verdict"],
        "sigkill_crash_recovery": "PASS",
        "sigkill_recovered_deadline_resolved": True,
    }


def run_live_bidirectional_migration(
    bins: ToolchainBinaries,
    cas_dir: Path,
    work_dir: Path,
    from_target: str,
    to_target: str,
    behavior_id: str,
    deploy_ids: Dict[str, str],
    receipt_ids: Dict[str, str],
) -> Dict[str, Any]:
    mdir = work_dir / f"migrate_{from_target}_to_{to_target}"
    mdir.mkdir(parents=True, exist_ok=True)
    meta_a, caps_a = write_lease_meta_and_caps(mdir, behavior_id, deploy_ids[from_target], from_target)
    meta_b, caps_b = write_lease_meta_and_caps(mdir, behavior_id, deploy_ids[to_target], to_target)

    state_a = mdir / "state_a.json"
    out_a = mdir / "out_a.ndjson"
    state_b = mdir / "state_b.json"
    out_b = mdir / "out_b.ndjson"
    cp_path = mdir / "lease_migration.checkpoint.json"

    # Stage 1: Target A acquires epoch-1 lease for holder 505 (ttl=30, expiry=30)
    ra = LiveServeCoreHandle(bins, cas_dir, meta_a, caps_a, from_target, state_a, out_a, max_stall=8, host_id=f"host-{from_target}")
    try:
        resp, _ = ra.call("acquire", [505, 30, 1], clock=(1, 0), clock_action="trigger", correlation_id=501, deadline_ticks=30)
        assert resp["status"] == "ok", f"[{from_target}->{to_target}] pre-migration acquire failed: {resp}"
        resp, _ = ra.call("authorize", [505, 1, 5], clock=(1, 5), clock_action="tick")
        assert resp["status"] == "ok", f"[{from_target}->{to_target}] pre-migration authorize failed: {resp}"
    finally:
        ra.stop_graceful()

    # Stage 2: Export canonical checkpoint from Target A and import atomically to Target B
    exp_spec = RV64_SPEC_PATH if from_target == "rv64im" else WASM_SPEC_PATH
    imp_spec = RV64_SPEC_PATH if to_target == "rv64im" else WASM_SPEC_PATH

    exp_res = run_cmd([
        str(bins.wrela), "checkpoint", "export",
        "--spec", str(exp_spec),
        "--state-file", str(state_a),
        "--out", str(cp_path),
        "--receipt", receipt_ids[from_target],
        "--target", from_target,
        "--cas", str(cas_dir),
        "--root", str(REPO_ROOT),
        "--json",
    ])
    if exp_res.returncode != 0:
        raise RuntimeError(f"wrela checkpoint export ({from_target}) failed:\n{exp_res.stdout}\n{exp_res.stderr}")

    imp_res = run_cmd([
        str(bins.wrela), "checkpoint", "import",
        "--spec", str(imp_spec),
        "--checkpoint", str(cp_path),
        "--state-file", str(state_b),
        "--receipt", receipt_ids[to_target],
        "--target", to_target,
        "--cas", str(cas_dir),
        "--root", str(REPO_ROOT),
        "--json",
    ])
    if imp_res.returncode != 0:
        raise RuntimeError(f"wrela checkpoint import ({to_target}) failed:\n{imp_res.stdout}\n{imp_res.stderr}")

    # Stage 3: Target B resumes migrated state with new reboot epoch=2!
    rb = LiveServeCoreHandle(bins, cas_dir, meta_b, caps_b, to_target, state_b, out_b, max_stall=8, host_id=f"host-{to_target}")
    transcript: List[Tuple[str, str, int]] = []
    try:
        # Epoch jump 1 -> 2 suspends authority (authority_valid := 0)
        resp, _ = rb.call("tick_clock", [2, 5], clock=(2, 5), clock_action="tick")
        assert resp["status"] == "ok" and resp["reply"] == 5, f"[{from_target}->{to_target}] epoch jump tick failed: {resp}"
        transcript.append(("tick_clock_ep2", resp["status"], int(resp["reply"])))

        # Stale holder 505 in epoch 1 AND epoch 2 MUST BE REFUSED while suspended!
        r_s1, _ = rb.call("authorize", [505, 1, 5], clock=(2, 5), clock_action="tick")
        assert r_s1["status"] == "reject", f"[{from_target}->{to_target}] stale ep1 holder authorized while suspended: {r_s1}"
        transcript.append(("stale_ep1_suspended", r_s1["status"], 0))

        r_s2, _ = rb.call("authorize", [505, 2, 5], clock=(2, 5), clock_action="tick")
        assert r_s2["status"] == "reject", f"[{from_target}->{to_target}] stale ep2 holder authorized while suspended: {r_s2}"
        transcript.append(("stale_ep2_suspended", r_s2["status"], 0))

        # Epoch rollback (epoch 1 < max_observed_epoch 2) MUST BE REFUSED!
        r_rb, _ = rb.call("tick_clock", [1, 10], clock=(2, 6), clock_action="tick")
        assert r_rb["status"] == "reject", f"[{from_target}->{to_target}] epoch rollback not refused: {r_rb}"
        transcript.append(("epoch_rollback", r_rb["status"], 0))

        # Incomplete proof_flags=3 MUST BE REFUSED!
        r_bad_reval, _ = rb.call("revalidate_epoch", [2, 6, 3], clock=(2, 6), clock_action="tick")
        assert r_bad_reval["status"] == "reject", f"[{from_target}->{to_target}] incomplete revalidation accepted: {r_bad_reval}"
        transcript.append(("bad_reval", r_bad_reval["status"], 0))

        # Monotonic revalidation with proof_flags=7 succeeds and clears stale lease!
        r_reval, _ = rb.call("revalidate_epoch", [2, 6, 7], clock=(2, 6), clock_action="tick")
        assert r_reval["status"] == "ok" and r_reval["reply"] == 2, f"[{from_target}->{to_target}] monotonic revalidation failed: {r_reval}"
        transcript.append(("reval_ep2", r_reval["status"], int(r_reval["reply"])))

        # Stale epoch-1 holder 505 STILL REFUSED after revalidation!
        r_stale_post, _ = rb.call("authorize", [505, 1, 7], clock=(2, 7), clock_action="tick")
        assert r_stale_post["status"] == "reject", f"[{from_target}->{to_target}] stale holder authorized post-reval: {r_stale_post}"
        transcript.append(("stale_post_reval", r_stale_post["status"], 0))

        # Fresh epoch-2 acquire for holder 606 (ttl=20, expiry=26) + exact boundary check
        r_acq2, _ = rb.call("acquire", [606, 20, 2], clock=(2, 7), clock_action="trigger", correlation_id=601, deadline_ticks=20)
        assert r_acq2["status"] == "ok" and r_acq2["reply"] == 2, f"[{from_target}->{to_target}] post-reval acquire failed: {r_acq2}"
        transcript.append(("acq_ep2", r_acq2["status"], int(r_acq2["reply"])))

        # Note: acquire used last_tick=6 (from revalidate_epoch(2,6,7)), so expiry = 6 + 20 = 26!
        r_ok, _ = rb.call("authorize", [606, 2, 25], clock=(2, 25), clock_action="tick")
        assert r_ok["status"] == "ok" and r_ok["reply"] == 2, f"[{from_target}->{to_target}] post-reval authorize expiry-1 failed: {r_ok}"
        transcript.append(("auth_ep2_25", r_ok["status"], int(r_ok["reply"])))

        r_exp, _ = rb.call("authorize", [606, 2, 26], clock=(2, 26), clock_action="tick")
        assert r_exp["status"] == "reject", f"[{from_target}->{to_target}] post-reval authorize at exact expiry must reject: {r_exp}"
        transcript.append(("auth_ep2_26_reject", r_exp["status"], 0))

        r_fin, _ = rb.call("tick_clock", [2, 26], clock=(2, 26), clock_action="response", correlation_id=601)
        assert r_fin["status"] == "ok" and r_fin["reply"] == 26, f"[{from_target}->{to_target}] post-reval deadline resolve failed: {r_fin}"
        transcript.append(("resolve_601", r_fin["status"], int(r_fin["reply"])))
    finally:
        rb.stop_graceful()

    final_state_b = json.loads(state_b.read_text(encoding="utf-8"))
    return {
        "direction": f"{from_target}->{to_target}",
        "checkpoint_export_import": "PASS",
        "stale_holder_refused_during_suspension": True,
        "epoch_rollback_refused": True,
        "stale_holder_refused_after_revalidation": True,
        "final_durable_words": final_state_b["durable_words"],
        "transcript_sha256": hashlib.sha256(json.dumps(transcript).encode()).hexdigest(),
        "status": "PASS",
    }


def gate5_live_serve_core_and_migrations(
    bins: ToolchainBinaries,
    cas_dir: Path,
    work_dir: Path,
    admit_report: Dict[str, Any],
) -> Dict[str, Any]:
    bid = str(admit_report["behavior_id"])
    deploy_ids = {
        "rv64im": str(admit_report["rv64im"]["deploy_id"]),
        "wasm_int": str(admit_report["wasm_int"]["deploy_id"]),
    }
    receipt_ids = {
        "rv64im": str(admit_report["rv64im"]["receipt_id"]),
        "wasm_int": str(admit_report["wasm_int"]["receipt_id"]),
    }

    rv_live = run_live_target_scenarios(bins, cas_dir, work_dir, "rv64im", bid, deploy_ids["rv64im"])
    wasm_live = run_live_target_scenarios(bins, cas_dir, work_dir, "wasm_int", bid, deploy_ids["wasm_int"])
    mig_r2w = run_live_bidirectional_migration(bins, cas_dir, work_dir, "rv64im", "wasm_int", bid, deploy_ids, receipt_ids)
    mig_w2r = run_live_bidirectional_migration(bins, cas_dir, work_dir, "wasm_int", "rv64im", bid, deploy_ids, receipt_ids)

    if mig_r2w["transcript_sha256"] != mig_w2r["transcript_sha256"] or mig_r2w["final_durable_words"] != mig_w2r["final_durable_words"]:
        raise RuntimeError(f"Bidirectional migration divergence: {mig_r2w} vs {mig_w2r}")

    return {
        "rv64im": rv_live,
        "wasm_int": wasm_live,
        "migration_rv64im_to_wasm_int": mig_r2w,
        "migration_wasm_int_to_rv64im": mig_w2r,
        "bidirectional_migration_parity": "PASS",
        "status": "PASS",
    }


# ---------------------------------------------------------------------------
# Gate 6: 1,000-Tick Deterministic Clock-Fault Replays on BOTH Admitted Targets
# ---------------------------------------------------------------------------


def _percentile(sorted_vals: Sequence[float], pct: float) -> float:
    if not sorted_vals:
        return 0.0
    idx = min(len(sorted_vals) - 1, max(0, int(round((pct / 100.0) * (len(sorted_vals) - 1)))))
    return round(sorted_vals[idx], 3)


def generate_1000_tick_workload(seed: int = REPLAY_SEED, total_ticks: int = REPLAY_TICKS) -> List[Dict[str, Any]]:
    """Build a deterministic 1,000-tick clock-fault workload covering:
    - lease acquisition, exact expiry boundary checks, exclusivity contentions,
    - stale-holder authorization probes after expiry and after epoch invalidation,
    - same-epoch regression attempts (rejected by binary without clamping),
    - epoch rollback attempts (rejected),
    - reboot epoch jumps + suspended stale probes + monotonic revalidation,
    - bounded active deadline obligations tracked by Tier 1 ClockMonitor.
    """
    rng = random.Random(seed)
    ops: List[Dict[str, Any]] = []
    epoch = 1
    tick = 0
    service_last_tick = 0
    active_holder = 0
    active_epoch = 0
    active_expiry = 0
    next_corr = 1000
    open_corr: Optional[int] = None

    for step_idx in range(1, total_ticks + 1):
        # Periodic host reboot / migration epoch jump every 250 ticks!
        if step_idx in (250, 500, 750):
            epoch += 1
            tick = 0
            ops.append({
                "tick_idx": step_idx,
                "kind": "epoch_jump",
                "handler": "tick_clock",
                "args": [epoch, tick],
                "clock": (epoch, tick),
                "clock_action": "tick",
                "expect_status": "ok",
            })
            service_last_tick = tick
            # Stale holder probe while suspended MUST reject!
            ops.append({
                "tick_idx": step_idx,
                "kind": "stale_probe_suspended",
                "handler": "authorize",
                "args": [max(1, active_holder), max(1, active_epoch), tick],
                "clock": (epoch, tick),
                "clock_action": "tick",
                "expect_status": "reject",
            })
            # Epoch rollback probe MUST reject!
            ops.append({
                "tick_idx": step_idx,
                "kind": "epoch_rollback_probe",
                "handler": "tick_clock",
                "args": [epoch - 1, tick + 5],
                "clock": (epoch, tick),
                "clock_action": "tick",
                "expect_status": "reject",
            })
            # Monotonic revalidation restores authority and clears stale holder
            tick += 1
            ops.append({
                "tick_idx": step_idx,
                "kind": "revalidate_epoch",
                "handler": "revalidate_epoch",
                "args": [epoch, tick, 7],
                "clock": (epoch, tick),
                "clock_action": "tick",
                "expect_status": "ok",
            })
            service_last_tick = tick
            active_holder = 0
            active_epoch = 0
            active_expiry = 0
            open_corr = None
            continue

        # Advance logical clock by 1 tick
        tick += 1

        # If a lease expires at this exact tick, test exact boundary stale probe, then scan & resolve deadline!
        if active_holder != 0 and tick == active_expiry:
            ops.append({
                "tick_idx": step_idx,
                "kind": "exact_expiry_probe",
                "handler": "authorize",
                "args": [active_holder, active_epoch, tick],
                "clock": (epoch, tick),
                "clock_action": "tick",
                "expect_status": "reject",
            })
            if open_corr is not None:
                ops.append({
                    "tick_idx": step_idx,
                    "kind": "expiry_scan_resolve",
                    "handler": "tick_clock",
                    "args": [epoch, tick],
                    "clock": (epoch, tick),
                    "clock_action": "response",
                    "correlation_id": open_corr,
                    "expect_status": "ok",
                })
                open_corr = None
            else:
                ops.append({
                    "tick_idx": step_idx,
                    "kind": "expiry_scan",
                    "handler": "tick_clock",
                    "args": [epoch, tick],
                    "clock": (epoch, tick),
                    "clock_action": "tick",
                    "expect_status": "ok",
                })
            service_last_tick = tick
            active_holder = 0
            active_epoch = 0
            active_expiry = 0
            continue

        # If no active lease, acquire a new one (ttl 5..12) and trigger a ClockMonitor deadline
        if active_holder == 0:
            # First sync service `last_tick` with current clock tick so expiry = tick + ttl cleanly
            ops.append({
                "tick_idx": step_idx,
                "kind": "sync_tick",
                "handler": "tick_clock",
                "args": [epoch, tick],
                "clock": (epoch, tick),
                "clock_action": "tick",
                "expect_status": "ok",
            })
            service_last_tick = tick
            holder = rng.randint(10, 99)
            ttl = rng.randint(5, 12)
            corr = next_corr
            next_corr += 1
            ops.append({
                "tick_idx": step_idx,
                "kind": "acquire",
                "handler": "acquire",
                "args": [holder, ttl, epoch],
                "clock": (epoch, tick),
                "clock_action": "trigger",
                "correlation_id": corr,
                "deadline_ticks": ttl + 2,
                "expect_status": "ok",
            })
            active_holder = holder
            active_epoch = epoch
            active_expiry = tick + ttl
            open_corr = corr
            continue

        # Active lease exists (`tick < active_expiry`): mix valid authorize, exclusivity contention,
        # same-epoch regression probe, or early release
        roll = rng.randint(0, 99)
        if roll < 50:
            ops.append({
                "tick_idx": step_idx,
                "kind": "authorize_valid",
                "handler": "authorize",
                "args": [active_holder, active_epoch, tick],
                "clock": (epoch, tick),
                "clock_action": "tick",
                "expect_status": "ok",
            })
        elif roll < 70:
            contender = active_holder + 100
            ops.append({
                "tick_idx": step_idx,
                "kind": "exclusivity_probe",
                "handler": "acquire",
                "args": [contender, 5, epoch],
                "clock": (epoch, tick),
                "clock_action": "tick",
                "expect_status": "reject",
            })
        elif roll < 85 and service_last_tick > 0:
            # Same-epoch regression probe in handler args (service_last_tick - 1 < service_last_tick)
            # while keeping monitor clock monotonic
            ops.append({
                "tick_idx": step_idx,
                "kind": "same_epoch_regression_probe",
                "handler": "tick_clock",
                "args": [epoch, service_last_tick - 1],
                "clock": (epoch, tick),
                "clock_action": "tick",
                "expect_status": "reject",
            })
        else:
            # Early release + resolve deadline
            ops.append({
                "tick_idx": step_idx,
                "kind": "release",
                "handler": "release",
                "args": [active_holder, active_epoch],
                "clock": (epoch, tick),
                "clock_action": "response" if open_corr is not None else "tick",
                "correlation_id": open_corr,
                "expect_status": "ok",
            })
            active_holder = 0
            active_epoch = 0
            active_expiry = 0
            open_corr = None

    # Cleanly resolve any final open deadline before trace end so final replay verdict is deterministic
    if open_corr is not None:
        tick += 1
        ops.append({
            "tick_idx": total_ticks,
            "kind": "final_resolve",
            "handler": "release",
            "args": [active_holder, active_epoch],
            "clock": (epoch, tick),
            "clock_action": "response",
            "correlation_id": open_corr,
            "expect_status": "ok",
        })
    return ops


def _derive_monitor_verdict(mon_obj: Dict[str, Any]) -> str:
    if mon_obj.get("missing_clock_reason"):
        return "missing_clock"
    if mon_obj.get("violation_witness"):
        return "violated_guarantee"
    if mon_obj.get("operational_fault_reason"):
        return "operational_fault"
    if mon_obj.get("environment_fault"):
        return "failed_environment_assumption"
    if len(mon_obj.get("active_obligations", [])) > 0:
        return "pending_response"
    return "satisfied"


def run_1000_tick_live_replay(
    bins: ToolchainBinaries,
    cas_dir: Path,
    work_dir: Path,
    target: str,
    run_tag: str,
    behavior_id: str,
    deploy_id: str,
    workload: Sequence[Dict[str, Any]],
) -> Dict[str, Any]:
    rdir = work_dir / f"replay1000_{target}_{run_tag}"
    rdir.mkdir(parents=True, exist_ok=True)
    meta, caps = write_lease_meta_and_caps(rdir, behavior_id, deploy_id, f"{target}_{run_tag}")
    state_file = rdir / "state.json"
    out_log = rdir / "out.ndjson"
    mon_file = clock_monitor_companion_path(state_file)

    runner = LiveServeCoreHandle(
        bins, cas_dir, meta, caps, target, state_file, out_log,
        max_step=64, max_stall=16, max_skew=4, max_pending=16, default_deadline=16,
    )
    latencies_ms: List[float] = []
    trace_hasher = hashlib.sha256()
    memory_samples: Dict[str, Dict[str, Any]] = {}
    sample_ticks = {100, 500, 1000}

    counts = {
        "total_ops": 0,
        "accepted_ops": 0,
        "rejected_ops": 0,
        "exact_expiry_rejects": 0,
        "exclusivity_rejects": 0,
        "stale_epoch_rejects": 0,
        "epoch_rollback_rejects": 0,
        "same_epoch_regression_rejects": 0,
        "revalidations": 0,
        "stale_holder_authorizations": 0,
        "exclusivity_violations": 0,
    }

    try:
        for op in workload:
            resp, ms = runner.call(
                op["handler"],
                op["args"],
                clock=op["clock"],
                clock_action=op.get("clock_action"),
                correlation_id=op.get("correlation_id"),
                deadline_ticks=op.get("deadline_ticks"),
            )
            latencies_ms.append(ms)
            counts["total_ops"] += 1
            status = str(resp.get("status", ""))
            expect = str(op["expect_status"])
            kind = str(op["kind"])

            if status == "ok":
                counts["accepted_ops"] += 1
            elif status == "reject":
                counts["rejected_ops"] += 1

            if status != expect:
                if kind in ("exact_expiry_probe", "stale_probe_suspended"):
                    counts["stale_holder_authorizations"] += 1
                if kind == "exclusivity_probe":
                    counts["exclusivity_violations"] += 1
                raise RuntimeError(
                    f"[{target}:{run_tag}] op {kind} at tick {op['tick_idx']} "
                    f"expected {expect}, got {resp}"
                )

            if kind == "exact_expiry_probe":
                counts["exact_expiry_rejects"] += 1
            elif kind == "exclusivity_probe":
                counts["exclusivity_rejects"] += 1
            elif kind == "stale_probe_suspended":
                counts["stale_epoch_rejects"] += 1
            elif kind == "epoch_rollback_probe":
                counts["epoch_rollback_rejects"] += 1
            elif kind == "same_epoch_regression_probe":
                counts["same_epoch_regression_rejects"] += 1
            elif kind == "revalidate_epoch":
                counts["revalidations"] += 1

            # Hash public projection (handler, status, reply, effect count)
            proj = [op["tick_idx"], op["handler"], status, int(resp.get("reply", 0)) if status == "ok" else -1, len(resp.get("effects", []))]
            trace_hasher.update((json.dumps(proj) + "\n").encode("utf-8"))

            t_idx = int(op["tick_idx"])
            if t_idx in sample_ticks and str(t_idx) not in memory_samples and mon_file.is_file():
                mon_raw = mon_file.read_bytes()
                mon_obj = json.loads(mon_raw.decode("utf-8"))
                pending_len = len(mon_obj.get("active_obligations", []))
                memory_samples[str(t_idx)] = {
                    "tick": t_idx,
                    "active_obligations": pending_len,
                    "max_active_obligations_seen": int(mon_obj.get("max_active_obligations_seen", pending_len)),
                    "estimated_memory_bytes": int(mon_obj.get("estimated_memory_bytes", 128 + pending_len * 64)),
                    "monitor_snapshot_bytes": len(mon_raw),
                }
    finally:
        runner.stop_graceful()

    final_state = json.loads(state_file.read_text(encoding="utf-8"))
    final_mon_raw = mon_file.read_bytes()
    final_mon = json.loads(final_mon_raw.decode("utf-8"))
    final_verdict = _derive_monitor_verdict(final_mon)
    if final_verdict != "satisfied":
        raise RuntimeError(
            f"[{target}:{run_tag}] expected final monitor verdict 'satisfied', got {final_verdict!r}: {final_mon}"
        )
    for k in (
        "exact_expiry_rejects",
        "exclusivity_rejects",
        "stale_epoch_rejects",
        "epoch_rollback_rejects",
        "same_epoch_regression_rejects",
        "revalidations",
    ):
        if counts[k] <= 0:
            raise RuntimeError(f"[{target}:{run_tag}] expected non-zero fault coverage for {k}, got {counts}")
    # Ensure tick 1000 sample reflects final post-trace monitor state
    final_pending = len(final_mon.get("active_obligations", []))
    memory_samples["1000"] = {
        "tick": 1000,
        "active_obligations": final_pending,
        "max_active_obligations_seen": int(final_mon.get("max_active_obligations_seen", 0)),
        "estimated_memory_bytes": int(final_mon.get("estimated_memory_bytes", 128 + final_pending * 64)),
        "monitor_snapshot_bytes": len(final_mon_raw),
    }

    sorted_lat = sorted(latencies_ms)
    return {
        "target": target,
        "ticks": REPLAY_TICKS,
        "seed": REPLAY_SEED,
        "trace_sha256": trace_hasher.hexdigest(),
        "final_durable_words": final_state["durable_words"],
        "monitor_verdict": final_verdict,
        "monitor_resolved_count": int(final_mon.get("resolved_count", 0)),
        "monitor_aborted_by_epoch_change": int(final_mon.get("aborted_by_epoch_change", 0)),
        "monitor_max_active_obligations": int(final_mon.get("max_active_obligations_seen", 0)),
        "counts": counts,
        "deadline_monitor_memory_vs_trace_length": {
            "tick_100": memory_samples.get("100", {}),
            "tick_500": memory_samples.get("500", {}),
            "tick_1000": memory_samples.get("1000", {}),
        },
        "service_tx_latency_ms": {
            "p50": _percentile(sorted_lat, 50.0),
            "p95": _percentile(sorted_lat, 95.0),
            "p99": _percentile(sorted_lat, 99.0),
            "mean": round(statistics.mean(sorted_lat), 3),
            "max": round(max(sorted_lat), 3),
            "samples": len(sorted_lat),
        },
    }


def gate6_1000_tick_dual_target_replays(
    bins: ToolchainBinaries,
    cas_dir: Path,
    work_dir: Path,
    admit_report: Dict[str, Any],
) -> Dict[str, Any]:
    bid = str(admit_report["behavior_id"])
    rv_dep = str(admit_report["rv64im"]["deploy_id"])
    wasm_dep = str(admit_report["wasm_int"]["deploy_id"])
    workload = generate_1000_tick_workload(REPLAY_SEED, REPLAY_TICKS)

    rv_run1 = run_1000_tick_live_replay(bins, cas_dir, work_dir, "rv64im", "run1", bid, rv_dep, workload)
    rv_run2 = run_1000_tick_live_replay(bins, cas_dir, work_dir, "rv64im", "run2", bid, rv_dep, workload)
    wasm_run = run_1000_tick_live_replay(bins, cas_dir, work_dir, "wasm_int", "run1", bid, wasm_dep, workload)

    if rv_run1["trace_sha256"] != rv_run2["trace_sha256"]:
        raise RuntimeError(f"Non-deterministic RV64 replay: {rv_run1['trace_sha256']} != {rv_run2['trace_sha256']}")
    if rv_run1["trace_sha256"] != wasm_run["trace_sha256"]:
        raise RuntimeError(f"Cross-target 1,000-tick divergence: rv64={rv_run1['trace_sha256']} != wasm={wasm_run['trace_sha256']}")
    if rv_run1["final_durable_words"] != wasm_run["final_durable_words"]:
        raise RuntimeError(f"Cross-target final state divergence: {rv_run1['final_durable_words']} != {wasm_run['final_durable_words']}")
    if rv_run1["monitor_resolved_count"] != wasm_run["monitor_resolved_count"]:
        raise RuntimeError(f"Cross-target monitor resolved count divergence: {rv_run1['monitor_resolved_count']} != {wasm_run['monitor_resolved_count']}")
    if rv_run1["counts"]["stale_holder_authorizations"] != 0 or wasm_run["counts"]["stale_holder_authorizations"] != 0:
        raise RuntimeError("Stale holder authorization detected during 1,000-tick replay!")
    if rv_run1["counts"]["exclusivity_violations"] != 0 or wasm_run["counts"]["exclusivity_violations"] != 0:
        raise RuntimeError("Exclusivity violation detected during 1,000-tick replay!")

    # Assert O(active) bounded deadline-monitor memory across 100 / 500 / 1,000 ticks
    for label, rep in (("rv64im", rv_run1), ("wasm_int", wasm_run)):
        if rep["monitor_max_active_obligations"] > 16:
            raise RuntimeError(f"[{label}] unbounded monitor memory: max_active={rep['monitor_max_active_obligations']}")

    return {
        "scope": "single_authoritative_lease_service_not_distributed_consensus",
        "safety_proved_unconditionally_without_prompt_tick_delivery": True,
        "progress_assumptions_separated": True,
        "deterministic_reproducible": True,
        "dual_target_public_projection_bit_identical": True,
        "dual_target_monitor_verdict_identical": True,
        "trace_sha256": rv_run1["trace_sha256"],
        "final_durable_words": rv_run1["final_durable_words"],
        "rv64im": rv_run1,
        "wasm_int": wasm_run,
        "status": "PASS",
    }


# ---------------------------------------------------------------------------
# Entrypoint
# ---------------------------------------------------------------------------


def main() -> int:
    json_mode = "--json" in sys.argv[1:]
    t_start = time.perf_counter()
    bins = resolve_cargo_binaries()

    g1 = gate1_lean_and_axioms()
    g2 = gate2_specs_and_standalone_auth(bins)

    with tempfile.TemporaryDirectory(prefix="wrela_lease_witness_") as td:
        td_path = Path(td)
        cas_dir = td_path / "cas"
        cas_dir.mkdir()
        work_dir = td_path / "work"
        work_dir.mkdir()

        g3 = gate3_live_dual_target_admission(bins, cas_dir)
        g4 = gate4_live_negative_admissions(bins)
        g5 = gate5_live_serve_core_and_migrations(bins, cas_dir, work_dir, g3)
        g6 = gate6_1000_tick_dual_target_replays(bins, cas_dir, work_dir, g3)

    report = {
        "witness": "authoritative_lease_service_dual_target",
        "overall_status": "PASS",
        "wall_time_s": round(time.perf_counter() - t_start, 2),
        "gate1_lean_and_axioms": g1,
        "gate2_canonical_specs_and_standalone_auth": g2,
        "gate3_live_dual_target_admission": g3,
        "gate4_live_negative_admissions": g4,
        "gate5_live_serve_core_and_migrations": g5,
        "gate6_1000_tick_dual_target_replays": g6,
    }

    if json_mode:
        print(json.dumps(report, indent=2))
    else:
        print(
            f"[PASS] Authoritative Lease Service Dual-Target Witness "
            f"(theorems={g1['audited_theorems_total']}, axioms={g1['axioms_union']}, "
            f"behavior_id={g3['behavior_id'][:16]}..., "
            f"rv64_p50={g6['rv64im']['service_tx_latency_ms']['p50']}ms, "
            f"wasm_p50={g6['wasm_int']['service_tx_latency_ms']['p50']}ms, "
            f"wall={report['wall_time_s']}s)"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
