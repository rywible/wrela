#!/usr/bin/env python3
"""End-to-end live verification harness for the Stream, Finite-Distribution,
Sequential-Counter, and Secret-Auction RV64IM proof corpus.

Stages:
  1. Static soundness scan + dynamic Lean.collectAxioms over ALL constants in all 4 proof files.
  2. Tier 2A (wrela check-spec, wrela expand) + Tier 0A (wrela-admit verify-canonical) on all 4 specs.
  3. Live bwrap + seccomp-bpf + qemu-riscv64 execution parity against golden oracles on all 4 binaries.
  4. Live 6/6 sandboxed wrela-admit admissions into a temporary CAS directory (cleaned up on exit).
"""

from __future__ import annotations

import argparse
import json
import os
import platform
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

CORPUS_DIR = Path(__file__).resolve().parent
REPO_ROOT = CORPUS_DIR.parent.parent
BINS_DIR = CORPUS_DIR / "bins"

MASK64 = (1 << 64) - 1
RAM_BASE = 0x40000000
IN_BASE = 0x40000000
OUT_BASE = 0x40004000
EFFECT_BASE = 0x40008000
INIT_SP = 0x4000FFF0
HARNESS_BASE = 0x40020000
CODE_BASE = 0x40100000
HALT_ADDR = 0x40101000
ENTRY_ADDR = 0x40101800

QEMU_CPU_FLAGS = "rv64,c=false,f=false,d=false,zfa=false,zbb=true,zkr=false"
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
FORBIDDEN_LEAN_TOKENS = (
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "bv_decide",
    "unsafe",
    "partial",
    "implemented_by",
    "Float",
)

CORPUS_SPECS: List[Dict[str, Any]] = [
    {
        "name": "keyed_running_sum",
        "kind": "pure",
        "spec": "specs/streams/keyed_running_sum.wrela",
        "proof": "cas_seed/corpus_streams_auction/KeyedRunningSumProof.lean",
        "module": "KeyedRunningSumProof",
        "required_theorems": [
            "candidate_words_exact",
            "candidate_cost_exact",
            "candidate_total_correct",
            "candidate_budget_ok",
            "spec_non_vacuous",
            "KeyedRunningSumCorpus.incremental_equiv_closed_form",
            "KeyedRunningSumCorpus.rv64_prefix_order_preserved",
            "KeyedRunningSumCorpus.rv64_empty_batch_preserves_state",
            "KeyedRunningSumCorpus.rv64_multi_batch_equiv_closed_form",
        ],
    },
    {
        "name": "finite_dist_fair_bits",
        "kind": "pure",
        "spec": "specs/algorithms/finite_dist_fair_bits.wrela",
        "proof": "cas_seed/corpus_streams_auction/FiniteDistProof.lean",
        "module": "FiniteDistProof",
        "required_theorems": [
            "candidate_words_exact",
            "candidate_cost_exact",
            "candidate_total_correct",
            "candidate_budget_ok",
            "spec_non_vacuous",
            "FiniteDistCorpus.targetEntries_normalized",
            "FiniteDistCorpus.rv64_matches_sampler",
            "FiniteDistCorpus.rv64_realizes_exact_pushforward_dist",
            "FiniteDistCorpus.neg_wrong_probability_weights_rejected",
            "FiniteDistCorpus.neg_uniform_thirds_unrealizable_on_fair_bits",
            "FiniteDistCorpus.neg_approximation_bound_violation_rejected",
        ],
    },
    {
        "name": "seq_counter",
        "kind": "transition",
        "spec": "specs/machines/seq_counter.wrela",
        "proof": "cas_seed/corpus_streams_auction/SeqCounterProof.lean",
        "module": "SeqCounterProof",
        "required_theorems": [
            "candidate_words_exact",
            "candidate_cost_exact",
            "candidate_total_correct",
            "candidate_budget_ok",
            "spec_non_vacuous",
            "SeqCounterCorpus.seqCounter_monotone_value",
            "SeqCounterCorpus.seqCounter_frame_closed_maxValue",
            "SeqCounterCorpus.seqCounter_reject_preserves_state",
        ],
    },
    {
        "name": "secret_auction",
        "kind": "transition",
        "spec": "specs/machines/secret_auction.wrela",
        "proof": "cas_seed/corpus_streams_auction/SecretAuctionProof.lean",
        "module": "SecretAuctionProof",
        "required_theorems": [
            "candidate_words_exact",
            "candidate_cost_exact",
            "candidate_total_correct",
            "candidate_budget_ok",
            "spec_non_vacuous",
            "SecretAuctionCorpus.secretAuction_declassifyingNI",
            "SecretAuctionCorpus.secretAuction_before_close_zero_leak",
            "SecretAuctionCorpus.secretAuction_after_close_losing_bids_hidden",
            "SecretAuctionCorpus.neg_disclosure_before_close_rejected",
            "SecretAuctionCorpus.neg_secret_dependent_observation_rejected",
        ],
    },
]


def run_cmd(
    cmd: Sequence[str],
    *,
    cwd: Path = REPO_ROOT,
    env: Dict[str, str] | None = None,
    timeout: int = 300,
    expect_ok: bool = True,
) -> Tuple[subprocess.CompletedProcess[str], float]:
    t0 = time.monotonic()
    proc = subprocess.run(
        list(cmd),
        cwd=str(cwd),
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    elapsed_ms = (time.monotonic() - t0) * 1000.0
    if expect_ok and proc.returncode != 0:
        raise RuntimeError(
            f"command failed (rc={proc.returncode}): {' '.join(cmd)}\n"
            f"--- stdout ---\n{proc.stdout}\n--- stderr ---\n{proc.stderr}"
        )
    return proc, elapsed_ms


def strip_lean_comments(src: str) -> str:
    """Remove nested Lean block comments `/- ... -/` and line comments `-- ...`."""
    out: List[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth == 0 and not in_str and src[i : i + 2] == "/-":
            depth = 1
            i += 2
            continue
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if not in_str and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i] == '"':
            in_str = not in_str
            out.append(src[i])
            i += 1
            continue
        if in_str and src[i] == "\\" and i + 1 < n:
            out.append(src[i : i + 2])
            i += 2
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def static_lean_soundness_scan(path: Path) -> None:
    stripped = strip_lean_comments(path.read_text(encoding="utf-8"))
    for tok in FORBIDDEN_LEAN_TOKENS:
        if re.search(rf"\b{re.escape(tok)}\b", stripped):
            raise RuntimeError(f"forbidden Lean token '{tok}' found in {path}")


def stage1_dynamic_axiom_audit(root: Path, tmp: Path) -> Dict[str, Any]:
    print("=== Stage 1: Static Soundness Scan & Dynamic Lean.collectAxioms Audit ===")
    olean_dir = tmp / "oleans"
    olean_dir.mkdir(parents=True, exist_ok=True)

    # Obtain base LEAN_PATH from lake env
    lp_proc, _ = run_cmd(["lake", "env", "printenv", "LEAN_PATH"], cwd=root)
    base_lean_path = lp_proc.stdout.strip()
    audit_env = os.environ.copy()
    audit_env["LEAN_PATH"] = f"{olean_dir}:{base_lean_path}" if base_lean_path else str(olean_dir)

    results: Dict[str, Any] = {}
    for entry in CORPUS_SPECS:
        name = entry["name"]
        mod = entry["module"]
        proof_path = root / entry["proof"]
        static_lean_soundness_scan(proof_path)

        olean_path = olean_dir / f"{mod}.olean"
        _, build_ms = run_cmd(
            ["lake", "env", "lean", "-o", str(olean_path), str(proof_path)],
            cwd=root,
            env=audit_env,
            timeout=300,
        )

        req_lean = ", ".join(f"`{t}" for t in entry["required_theorems"])
        checker_src = f"""import Lean
import {mod}

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{{ module := `{mod} }}] {{}} 0
  let some modIdx := env.getModuleIdx? `{mod}
    | throw (IO.userError "module `{mod}` not found in environment")
  let modData := env.header.moduleData[modIdx.toNat]!
  let ctx : Core.Context := {{ fileName := "<audit>", fileMap := default }}
  let state : Core.State := {{ env := env }}
  let ((totalConsts, theoremCount, allAxioms, badDecls), _) ← Core.CoreM.toIO (do
    let mut totalConsts : Nat := 0
    let mut theoremCount : Nat := 0
    let mut allAxioms : NameSet := {{}}
    let mut badDecls : Array String := #[]
    for declName in modData.constNames do
      totalConsts := totalConsts + 1
      match env.find? declName with
      | some (ConstantInfo.thmInfo _) => theoremCount := theoremCount + 1
      | _ => pure ()
      let declAxioms ← Lean.collectAxioms declName
      for ax in declAxioms do
        allAxioms := allAxioms.insert ax
        if ax != `propext && ax != `Quot.sound && ax != `Classical.choice then
          badDecls := badDecls.push s!"{{declName}} uses {{ax}}"
    return (totalConsts, theoremCount, allAxioms, badDecls)
  ) ctx state
  let reqs : List Name := [{req_lean}]
  let mut missing : Array String := #[]
  for r in reqs do
    match env.find? r with
    | some (ConstantInfo.thmInfo _) => pure ()
    | _ => missing := missing.push r.toString
  let axList := (allAxioms.toList.map Name.toString).mergeSort (· < ·)
  let obj := Json.mkObj [
    ("module", Json.str "{mod}"),
    ("total_constants", Json.num totalConsts),
    ("theorem_count", Json.num theoremCount),
    ("axioms", Json.arr (axList.toArray.map Json.str)),
    ("forbidden_uses", Json.arr (badDecls.map Json.str)),
    ("missing_theorems", Json.arr (missing.map Json.str))
  ]
  IO.println obj.compress
"""
        checker_path = tmp / f"audit_{mod}.lean"
        checker_path.write_text(checker_src, encoding="utf-8")
        proc, audit_ms = run_cmd(
            ["lake", "env", "lean", "--run", str(checker_path)],
            cwd=root,
            env=audit_env,
            timeout=180,
        )
        json_line = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip().startswith("{")][-1]
        report = json.loads(json_line)
        axioms = set(report["axioms"])
        if report["forbidden_uses"]:
            raise RuntimeError(f"{mod}: forbidden axioms detected: {report['forbidden_uses']}")
        if not axioms.issubset(ALLOWED_AXIOMS):
            raise RuntimeError(f"{mod}: unexpected axioms {axioms - ALLOWED_AXIOMS}")
        if "sorryAx" in axioms:
            raise RuntimeError(f"{mod}: sorryAx detected!")
        if report["missing_theorems"]:
            raise RuntimeError(f"{mod}: missing required theorems: {report['missing_theorems']}")
        report["compile_ms"] = round(build_ms, 1)
        report["audit_ms"] = round(audit_ms, 1)
        results[name] = report
        print(
            f"  PASS {mod}: constants={report['total_constants']}, "
            f"theorems={report['theorem_count']}, axioms={report['axioms']} "
            f"({report['compile_ms']}ms compile, {report['audit_ms']}ms audit)"
        )
    return results


def stage2_spec_certification(
    root: Path, wrela: Path, wrela_admit: Path, tmp: Path
) -> Dict[str, Any]:
    print("=== Stage 2: Tier 2A (check-spec, expand) & Tier 0A (verify-canonical) ===")
    results: Dict[str, Any] = {}
    for entry in CORPUS_SPECS:
        name = entry["name"]
        spec_path = root / entry["spec"]

        # Tier 2A: wrela check-spec
        proc_chk, chk_ms = run_cmd(
            [
                str(wrela),
                "check-spec",
                "--spec",
                str(spec_path),
                "--root",
                str(root),
                "--json",
            ],
            cwd=root,
        )
        chk = json.loads(proc_chk.stdout)
        assert chk.get("has_deploy") is True, f"{name}: missing deploy block: {chk}"
        assert chk.get("source_authority") == "canonical_only", f"{name}: bad source_authority: {chk}"
        assert chk.get("checker_version") == 1, f"{name}: bad checker_version: {chk}"
        assert chk.get("kind") == entry["kind"], f"{name}: kind mismatch: {chk}"
        bid = chk["behavior_id"]
        did = chk["deploy_id"]

        # Tier 2A: wrela expand + idempotence check (also emits behavior.tlv & deploy.tlv)
        exp_dir1 = tmp / f"expand1_{name}"
        exp_dir2 = tmp / f"expand2_{name}"
        run_cmd(
            [str(wrela), "expand", str(spec_path), "--out-dir", str(exp_dir1), "--json"],
            cwd=root,
        )
        canon1 = exp_dir1 / "canonical.wrela"
        beh_tlv = exp_dir1 / "behavior.tlv"
        dep_tlv = exp_dir1 / "deploy.tlv"
        assert canon1.is_file() and beh_tlv.is_file() and dep_tlv.is_file(), (
            f"{name}: expand did not emit canonical.wrela, behavior.tlv, deploy.tlv"
        )
        run_cmd(
            [str(wrela), "expand", str(canon1), "--out-dir", str(exp_dir2), "--json"],
            cwd=root,
        )
        assert canon1.read_bytes() == (exp_dir2 / "canonical.wrela").read_bytes(), f"{name}: expand not idempotent"
        assert beh_tlv.read_bytes() == (exp_dir2 / "behavior.tlv").read_bytes(), f"{name}: behavior.tlv not idempotent"
        assert dep_tlv.read_bytes() == (exp_dir2 / "deploy.tlv").read_bytes(), f"{name}: deploy.tlv not idempotent"

        # Tier 0A: wrela-admit verify-canonical
        proc_t0, t0_ms = run_cmd(
            [
                str(wrela_admit),
                "verify-canonical",
                "--spec",
                str(spec_path),
                "--behavior-tlv",
                str(beh_tlv),
                "--deploy-tlv",
                str(dep_tlv),
                "--behavior-id",
                bid,
                "--deploy-id",
                did,
                "--root",
                str(root),
                "--json",
            ],
            cwd=root,
        )
        t0_json = json.loads(proc_t0.stdout)
        assert t0_json.get("behavior_id") == bid, f"{name}: Tier 0A behavior_id mismatch: {t0_json}"
        assert t0_json.get("deploy_id") == did, f"{name}: Tier 0A deploy_id mismatch: {t0_json}"
        results[name] = {
            "kind": chk["kind"],
            "behavior_id": bid,
            "deploy_id": did,
            "check_spec_ms": round(chk_ms, 1),
            "tier0_verify_ms": round(t0_ms, 1),
        }
        print(f"  PASS {name}: BehaviorId={bid[:16]}... DeployId={did[:16]}...")
    return results


# ---------------------------------------------------------------------------
# Stage 3: Static RV64 ELF64 builder + bwrap + seccomp-bpf + qemu-riscv64
# ---------------------------------------------------------------------------

def _enc_i(imm: int, rs1: int, f3: int, rd: int, op: int) -> int:
    return ((imm & 0xFFF) << 20) | ((rs1 & 0x1F) << 15) | ((f3 & 0x7) << 12) | ((rd & 0x1F) << 7) | (op & 0x7F)


def _enc_s(imm: int, rs2: int, rs1: int, f3: int) -> int:
    u = imm & 0xFFF
    return (((u >> 5) & 0x7F) << 25) | ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | ((f3 & 0x7) << 12) | ((u & 0x1F) << 7) | 0x23


def _enc_u(imm20: int, rd: int, op: int) -> int:
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 0x1F) << 7) | (op & 0x7F)


def _enc_j(imm: int, rd: int) -> int:
    u = imm & 0x1FFFFF
    return (
        (((u >> 20) & 0x1) << 31)
        | (((u >> 1) & 0x3FF) << 21)
        | (((u >> 11) & 0x1) << 20)
        | (((u >> 12) & 0xFF) << 12)
        | ((rd & 0x1F) << 7)
        | 0x6F
    )


def _ADDI(rd: int, rs1: int, imm: int) -> int: return _enc_i(imm, rs1, 0x0, rd, 0x13)
def _LUI(rd: int, imm20: int) -> int: return _enc_u(imm20, rd, 0x37)
def _LD(rd: int, rs1: int, imm: int) -> int: return _enc_i(imm, rs1, 0x3, rd, 0x03)
def _SD(rs1: int, rs2: int, imm: int) -> int: return _enc_s(imm, rs2, rs1, 0x3)
def _JAL(rd: int, imm: int) -> int: return _enc_j(imm, rd)
_ECALL = 0x00000073


def build_elf64(
    words: Sequence[int],
    init_regs: Dict[int, int],
    in_words: Sequence[int],
    out_words: int = 16,
    effect_words: int = 0,
) -> bytes:
    """Wrap raw RV64IM words into a static Linux riscv64 ELF64 binary."""
    assert len(words) <= 1020, f"binary too large: {len(words)} words"
    ram = bytearray(0x10000)
    for idx, val in enumerate(in_words):
        struct.pack_into("<Q", ram, idx * 8, val & MASK64)

    harness = bytearray(0x1000)
    regs_arr = [0] * 32
    regs_arr[1] = HALT_ADDR
    regs_arr[2] = INIT_SP
    for r, v in init_regs.items():
        if 1 <= r <= 31:
            regs_arr[r] = v & MASK64
    for i in range(32):
        struct.pack_into("<Q", harness, i * 8, regs_arr[i])

    code = bytearray(0x2000)
    for idx, w in enumerate(words):
        struct.pack_into("<I", code, idx * 4, w & 0xFFFFFFFF)

    tramp: List[int] = [
        _LUI(1, HARNESS_BASE >> 12),
        _SD(1, 0, 0x100),
        _SD(1, 0, 0x108),
    ]
    for r in range(2, 32):
        tramp.append(_SD(1, r, 0x100 + 8 * r))
    # write(1, HARNESS_BASE + 0x100, 256)
    tramp.extend([
        _ADDI(10, 0, 1),
        _ADDI(11, 1, 0x100),
        _ADDI(12, 0, 256),
        _ADDI(17, 0, 64),
        _ECALL,
    ])
    # write(1, OUT_BASE, out_words * 8)
    out_bytes = out_words * 8
    if out_bytes > 0:
        assert out_bytes <= 2040
        tramp.extend([
            _ADDI(10, 0, 1),
            _LUI(11, OUT_BASE >> 12),
            _ADDI(12, 0, out_bytes),
            _ADDI(17, 0, 64),
            _ECALL,
        ])
    # write(1, EFFECT_BASE, effect_words * 8)
    eff_bytes = effect_words * 8
    if eff_bytes > 0:
        assert eff_bytes <= 2040
        tramp.extend([
            _ADDI(10, 0, 1),
            _LUI(11, EFFECT_BASE >> 12),
            _ADDI(12, 0, eff_bytes),
            _ADDI(17, 0, 64),
            _ECALL,
        ])
    # exit_group(0)
    tramp.extend([_ADDI(10, 0, 0), _ADDI(17, 0, 94), _ECALL])
    for idx, w in enumerate(tramp):
        struct.pack_into("<I", code, 0x1000 + idx * 4, w & 0xFFFFFFFF)

    entry: List[int] = [_LUI(31, HARNESS_BASE >> 12)]
    for r in range(1, 31):
        entry.append(_LD(r, 31, 8 * r))
    entry.append(_LD(31, 31, 8 * 31))
    cur_pc = ENTRY_ADDR + len(entry) * 4
    entry.append(_JAL(0, CODE_BASE - cur_pc))
    for idx, w in enumerate(entry):
        struct.pack_into("<I", code, 0x1800 + idx * 4, w & 0xFFFFFFFF)

    e_ident = b"\x7fELF\x02\x01\x01\x00" + b"\x00" * 8
    ehdr = struct.pack(
        "<16sHHIQQQIHHHHHH",
        e_ident, 2, 243, 1, ENTRY_ADDR, 64, 0, 0, 64, 56, 3, 0, 0, 0,
    )

    def phdr(p_flags: int, p_offset: int, p_vaddr: int, p_size: int) -> bytes:
        return struct.pack(
            "<IIQQQQQQ", 1, p_flags, p_offset, p_vaddr, p_vaddr, p_size, p_size, 0x1000
        )

    phdrs = (
        phdr(6, 0x1000, RAM_BASE, len(ram))
        + phdr(6, 0x11000, HARNESS_BASE, len(harness))
        + phdr(5, 0x12000, CODE_BASE, len(code))
    )
    header_page = ehdr + phdrs + b"\x00" * (0x1000 - len(ehdr) - len(phdrs))
    return header_page + bytes(ram) + bytes(harness) + bytes(code)


def build_qemu_seccomp_bpf() -> bytes:
    """Build the exact Linux x86_64/aarch64 seccomp-BPF filter matching tcb/wrela-admit/src/elf.rs."""
    mach = platform.machine().lower()
    if mach in ("x86_64", "amd64"):
        audit_arch = 0xC000003E
        openat_nr = 257
        allow = [
            0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 24, 28, 35, 39, 59, 60, 61,
            63, 89, 99, 102, 104, 107, 108, 131, 158, 186, 202, 218, 228, 230, 231, 234, 262, 267,
            273, 302, 318, 334, 435,
        ]
    elif mach in ("aarch64", "arm64"):
        audit_arch = 0xC00000B7
        openat_nr = 56
        allow = [
            48, 57, 62, 63, 64, 66, 67, 78, 79, 80, 93, 94, 96, 98, 99, 101, 113, 115, 124, 131,
            132, 134, 135, 139, 160, 172, 174, 175, 176, 177, 178, 179, 214, 215, 221, 222, 226,
            233, 260, 261, 278, 293, 435,
        ]
    else:
        raise RuntimeError(f"seccomp-bpf unsupported on host architecture '{mach}'")

    BPF_LD_W_ABS = 0x20
    BPF_JMP_JEQ_K = 0x15
    BPF_JMP_JSET_K = 0x45
    BPF_RET_K = 0x06
    SECCOMP_RET_KILL_PROCESS = 0x80000000
    SECCOMP_RET_ALLOW = 0x7FFF0000
    OPENAT_FORBIDDEN_WRITE_FLAGS = 0x00400643

    insns: List[bytes] = []

    def push(code: int, jt: int, jf: int, k: int) -> None:
        insns.append(struct.pack("<HBBI", code, jt, jf, k))

    push(BPF_LD_W_ABS, 0, 0, 4)
    push(BPF_JMP_JEQ_K, 1, 0, audit_arch)
    push(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS)
    push(BPF_LD_W_ABS, 0, 0, 0)
    push(BPF_JMP_JEQ_K, 0, 6, openat_nr)
    push(BPF_LD_W_ABS, 0, 0, 36)
    push(BPF_JMP_JEQ_K, 0, 3, 0)
    push(BPF_LD_W_ABS, 0, 0, 32)
    push(BPF_JMP_JSET_K, 1, 0, OPENAT_FORBIDDEN_WRITE_FLAGS)
    push(BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW)
    push(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS)
    for idx, nr in enumerate(allow):
        push(BPF_JMP_JEQ_K, len(allow) - idx, 0, nr)
    push(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS)
    push(BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW)
    return b"".join(insns)


def run_rv64_sandboxed(
    words: Sequence[int],
    init_regs: Dict[int, int],
    in_words: Sequence[int],
    *,
    out_words: int = 16,
    effect_words: int = 0,
    tmp: Path,
    bpf_bytes: bytes,
) -> Tuple[List[int], List[int], List[int]]:
    """Execute raw RV64IM machine words inside bwrap + seccomp-bpf + prlimit + qemu-riscv64."""
    bwrap = shutil.which("bwrap")
    qemu = shutil.which("qemu-riscv64")
    prlimit = shutil.which("prlimit")
    if not bwrap or not qemu or not prlimit:
        raise RuntimeError(
            f"missing sandbox runtime dependencies: bwrap={bwrap}, qemu-riscv64={qemu}, prlimit={prlimit}"
        )

    elf_bytes = build_elf64(words, init_regs, in_words, out_words=out_words, effect_words=effect_words)
    elf_fd, elf_path_str = tempfile.mkstemp(prefix="corpus_prog_", suffix=".elf", dir=str(tmp))
    bpf_fd_num, bpf_path_str = tempfile.mkstemp(prefix="corpus_seccomp_", suffix=".bpf", dir=str(tmp))
    try:
        with os.fdopen(elf_fd, "wb") as f:
            f.write(elf_bytes)
        os.chmod(elf_path_str, 0o700)

        os.write(bpf_fd_num, bpf_bytes)
        os.lseek(bpf_fd_num, 0, os.SEEK_SET)
        os.unlink(bpf_path_str)
        bpf_path_str = ""

        bargs: List[str] = [bwrap]
        for d in ("/usr", "/lib", "/lib64", "/bin"):
            if os.path.exists(d):
                bargs.extend(["--ro-bind", d, d])
        bargs.extend([
            "--size", "16777216",
            "--tmpfs", "/tmp",
            "--dev", "/dev",
            "--proc", "/proc",
            "--clearenv",
        ])
        for extra in {qemu, os.path.realpath(qemu), prlimit, os.path.realpath(prlimit)}:
            if not any(extra.startswith(d + "/") for d in ("/usr", "/lib", "/lib64", "/bin")):
                parent = str(Path(extra).parent)
                bargs.extend(["--ro-bind", parent, parent])
        bargs.extend([
            "--ro-bind", elf_path_str, "/tmp/prog.elf",
            "--setenv", "PATH", "/usr/bin:/bin",
            "--unshare-all",
            "--cap-drop", "ALL",
            "--hostname", "wrela-sandbox",
            "--new-session",
            "--die-with-parent",
            "--seccomp", "0",
            "--",
            prlimit, "--as=8589934592", "--fsize=16777216", "--nproc=64",
            "--",
            qemu, "-cpu", QEMU_CPU_FLAGS, "/tmp/prog.elf",
        ])
        proc = subprocess.run(
            bargs,
            stdin=bpf_fd_num,
            capture_output=True,
            timeout=30,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"sandboxed qemu-riscv64 failed (rc={proc.returncode}): {proc.stderr.decode(errors='replace')}"
            )
        raw = proc.stdout
        expected_len = 256 + out_words * 8 + effect_words * 8
        if len(raw) != expected_len:
            raise RuntimeError(f"unexpected sandbox stdout len {len(raw)}, expected {expected_len}")
        regs = list(struct.unpack_from("<32Q", raw, 0))
        outs = list(struct.unpack_from(f"<{out_words}Q", raw, 256)) if out_words > 0 else []
        effs = list(struct.unpack_from(f"<{effect_words}Q", raw, 256 + out_words * 8)) if effect_words > 0 else []
        return regs, outs, effs
    finally:
        os.close(bpf_fd_num)
        if os.path.exists(elf_path_str):
            os.unlink(elf_path_str)
        if bpf_path_str and os.path.exists(bpf_path_str):
            os.unlink(bpf_path_str)


def load_bin_words(name: str) -> List[int]:
    raw = (BINS_DIR / f"{name}.bin").read_bytes()
    assert len(raw) % 4 == 0, f"{name}.bin length not multiple of 4"
    return [struct.unpack_from("<I", raw, i)[0] for i in range(0, len(raw), 4)]


def stage3_sandboxed_qemu_parity(tmp: Path) -> Dict[str, Any]:
    print("=== Stage 3: Live bwrap + seccomp-bpf + qemu-riscv64 Execution Parity ===")
    bpf_bytes = build_qemu_seccomp_bpf()
    summary: Dict[str, Any] = {}

    # 1. keyed_running_sum
    krs_words = load_bin_words("keyed_running_sum")
    krs_cases = 0

    def run_krs(keys: List[int], deltas: List[int], qk: int, init_total: int) -> Tuple[int, List[int]]:
        nonlocal krs_cases
        krs_cases += 1
        assert len(keys) == len(deltas)
        regs, outs, _ = run_rv64_sandboxed(
            krs_words,
            {10: IN_BASE, 11: len(keys), 12: len(deltas), 13: qk, 14: init_total, 16: OUT_BASE},
            keys + deltas,
            out_words=max(1, len(keys)),
            effect_words=0,
            tmp=tmp,
            bpf_bytes=bpf_bytes,
        )
        assert regs[11] == 0, f"keyed_running_sum returned non-zero status x11={regs[11]}"
        return regs[10], outs[: len(keys)]

    # Empty batch
    tot, pref = run_krs([], [], 2, 42)
    assert tot == 42 and pref == [], f"empty batch mismatch: {tot}, {pref}"

    # Duplicate keys, tie/order preservation across every prefix slot
    keys = [2, 0, 2, 1, 2, 3, 2]
    deltas = [10, 5, 20, 3, 7, 99, 1]
    tot, pref = run_krs(keys, deltas, 2, 100)
    assert tot == 138, f"duplicate-key total mismatch: {tot}"
    assert pref == [110, 110, 130, 130, 137, 137, 138], f"ordered prefix mismatch: {pref}"

    # Max 64-entry batch
    keys64 = [i % 4 for i in range(64)]
    deltas64 = [(i * 17 + 3) % 1000 for i in range(64)]
    tot64, pref64 = run_krs(keys64, deltas64, 3, 500)
    acc = 500
    exp_pref64 = []
    for k, d in zip(keys64, deltas64):
        if k == 3:
            acc += d
        exp_pref64.append(acc)
    assert tot64 == acc and pref64 == exp_pref64, "64-entry max batch mismatch"

    # Multi-batch incremental chaining (including an empty batch!) vs closed-form full recomputation
    batches = [
        ([1, 0, 1], [10, 5, 20]),
        ([], []),
        ([2, 1, 3, 1], [100, 7, 50, 13]),
    ]
    inc_state = 0
    for ks, ds in batches:
        inc_state, _ = run_krs(ks, ds, 1, inc_state)
    flat_k = [k for ks, _ in batches for k in ks]
    flat_d = [d for _, ds in batches for d in ds]
    closed_tot, _ = run_krs(flat_k, flat_d, 1, 0)
    assert inc_state == closed_tot == 50, f"incremental ({inc_state}) != closed-form ({closed_tot})"
    summary["keyed_running_sum"] = {"vectors_passed": krs_cases, "incremental_vs_closed_form": "exact"}
    print(f"  PASS keyed_running_sum ({krs_cases} sandboxed QEMU runs; empty/dup-keys/64-len/multi-batch parity)")

    # 2. finite_dist_fair_bits: exhaustive check over all 2^2 = 4 fair-bit pairs (b0, b1)
    fd_words = load_bin_words("finite_dist_fair_bits")
    counts = {0: 0, 1: 0, 2: 0}
    expected_map = {(0, 0): 0, (0, 1): 1, (1, 0): 2, (1, 1): 2}
    for (b0, b1), exp_out in expected_map.items():
        regs, _, _ = run_rv64_sandboxed(
            fd_words,
            {10: IN_BASE, 11: b0, 12: b1, 16: OUT_BASE},
            [],
            out_words=0,
            effect_words=0,
            tmp=tmp,
            bpf_bytes=bpf_bytes,
        )
        assert regs[11] == 0, f"finite_dist_fair_bits non-zero status x11={regs[11]}"
        assert regs[10] == exp_out, f"(b0={b0},b1={b1}): got {regs[10]}, expected {exp_out}"
        counts[regs[10]] += 1
    emp = {k: Fraction(v, 4) for k, v in counts.items()}
    assert emp == {0: Fraction(1, 4), 1: Fraction(1, 4), 2: Fraction(1, 2)}, f"bad pushforward: {emp}"
    assert sum(emp.values()) == 1
    summary["finite_dist_fair_bits"] = {
        "vectors_passed": 4,
        "pushforward": {str(k): str(v) for k, v in emp.items()},
    }
    print("  PASS finite_dist_fair_bits (4/4 exhaustive fair-bit runs; exact pushforward {0: 1/4, 1: 1/4, 2: 1/2})")

    # 3. seq_counter
    sc_words = load_bin_words("seq_counter")
    sc_cases = 0

    def run_sc(state: List[int], h_idx: int, delta: int = 0) -> Tuple[int, int, int, List[int], List[int]]:
        nonlocal sc_cases
        sc_cases += 1
        regs, outs, effs = run_rv64_sandboxed(
            sc_words,
            {10: IN_BASE, 11: 3, 12: h_idx, 13: delta, 16: OUT_BASE, 17: EFFECT_BASE},
            state,
            out_words=3,
            effect_words=3,
            tmp=tmp,
            bpf_bytes=bpf_bytes,
        )
        return regs[10], regs[11], regs[12], outs, effs

    # Initial read()
    st_code, reply, n_eff, nxt, _ = run_sc([0, 10, 0], 1)
    assert (st_code, reply, n_eff, nxt) == (0, 0, 0, [0, 10, 0])
    # Valid increment(7)
    st_code, reply, n_eff, nxt, effs = run_sc([0, 10, 0], 0, 7)
    assert (st_code, reply, n_eff, nxt, effs) == (0, 7, 1, [7, 10, 1], [0, 7, 1])
    # Exact boundary increment(3) -> 10 == max_value
    st_code, reply, n_eff, nxt, effs = run_sc([7, 10, 1], 0, 3)
    assert (st_code, reply, n_eff, nxt, effs) == (0, 10, 1, [10, 10, 2], [0, 10, 2])
    # Overflow reject increment(1) from 10
    st_code, reply, n_eff, nxt, _ = run_sc([10, 10, 2], 0, 1)
    assert (st_code, reply, n_eff, nxt) == (1, 1, 0, [10, 10, 2])
    # Step-cap reject at step_count == 1000000
    st_code, reply, n_eff, nxt, _ = run_sc([0, 10, 1000000], 0, 0)
    assert (st_code, reply, n_eff, nxt) == (1, 1, 0, [0, 10, 1000000])
    # Post-increment read()
    st_code, reply, n_eff, nxt, _ = run_sc([10, 10, 2], 1)
    assert (st_code, reply, n_eff, nxt) == (0, 10, 0, [10, 10, 2])
    summary["seq_counter"] = {"vectors_passed": sc_cases}
    print(f"  PASS seq_counter ({sc_cases} sandboxed QEMU runs; bounds/overflow/step-cap/frame parity)")

    # 4. secret_auction
    sa_words = load_bin_words("secret_auction")
    sa_cases = 0

    def run_sa(
        state: List[int], h_idx: int, a0: int = 0, a1: int = 0
    ) -> Tuple[int, int, int, List[int], List[int]]:
        nonlocal sa_cases
        sa_cases += 1
        regs, outs, effs = run_rv64_sandboxed(
            sa_words,
            {10: IN_BASE, 11: 8, 12: h_idx, 13: a0, 14: a1, 16: OUT_BASE, 17: EFFECT_BASE},
            state,
            out_words=8,
            effect_words=3,
            tmp=tmp,
            bpf_bytes=bpf_bytes,
        )
        return regs[10], regs[11], regs[12], outs, effs

    s = [0, 0, 0, 0, 0, 0, 0, 0]
    # Pre-open rejections (submit_bid, close, reveal_winner)
    for h_idx, args in [(1, (0, 100)), (2, (0, 0)), (3, (0, 0))]:
        st_c, rep, neff, nxt, _ = run_sa(s, h_idx, args[0], args[1])
        assert (st_c, rep, neff, nxt) == (1, 1, 0, s)

    # open()
    st_c, rep, neff, s, effs = run_sa(s, 0)
    assert (st_c, rep, neff, s[:4], effs[:2]) == (0, 1, 1, [1, 0, 0, 0], [0, 1])

    # Duplicate open() rejected
    st_c, rep, neff, nxt, _ = run_sa(s, 0)
    assert (st_c, rep, neff, nxt) == (1, 1, 0, s)

    # Two-run secret-bid noninterference BEFORE close!
    s_a = [1, 0, 0, 2, 10, 20, 30, 40]
    s_b = [1, 0, 0, 2, 8888, 7777, 6666, 5555]
    r_a = run_sa(s_a, 1, 2, 100)
    r_b = run_sa(s_b, 1, 2, 999999)
    assert (r_a[0], r_a[1], r_a[2], r_a[3][:4], r_a[4]) == (
        r_b[0], r_b[1], r_b[2], r_b[3][:4], r_b[4]
    ), f"pre-close noninterference mismatch: A={r_a}, B={r_b}"
    # Verify secret bid2 actually updated privately in each run
    assert r_a[3][6] == 100 and r_b[3][6] == 999999

    # reveal_winner before close rejected identically across secret states
    rev_a = run_sa(s_a, 3)
    rev_b = run_sa(s_b, 3)
    assert (rev_a[0], rev_a[1], rev_a[2], rev_a[3][:4]) == (1, 1, 0, [1, 0, 0, 2])
    assert (rev_b[0], rev_b[1], rev_b[2], rev_b[3][:4]) == (1, 1, 0, [1, 0, 0, 2])

    # Full lifecycle with tie-break (bidder 1 == bidder 2 == 500 -> winner 1 wins)
    _, _, _, s, _ = run_sa(s, 1, 0, 250)
    _, _, _, s, _ = run_sa(s, 1, 1, 500)
    _, _, _, s, _ = run_sa(s, 1, 2, 500)
    _, _, _, s, _ = run_sa(s, 1, 3, 120)
    assert s == [1, 0, 0, 4, 250, 500, 500, 120]
    st_c, rep, neff, s, effs = run_sa(s, 2)
    assert (st_c, rep, neff, s[:4], effs) == (0, 1, 1, [2, 1, 500, 4], [0, 1, 500])
    st_c, rep, neff, s_after, effs = run_sa(s, 3)
    assert (st_c, rep, neff, s_after, effs) == (0, 1, 1, s, [0, 1, 500])

    # After-close losing-bid hiding (same winner=2, price=900; completely different losing bids)
    c_a = run_sa([1, 0, 0, 4, 10, 20, 900, 30], 2)
    c_b = run_sa([1, 0, 0, 4, 899, 898, 900, 0], 2)
    assert (c_a[0], c_a[1], c_a[2], c_a[3][:4], c_a[4]) == (0, 2, 1, [2, 2, 900, 4], [0, 2, 900])
    assert (c_a[0], c_a[1], c_a[2], c_a[3][:4], c_a[4]) == (
        c_b[0], c_b[1], c_b[2], c_b[3][:4], c_b[4]
    ), f"after-close losing-bid hiding mismatch: A={c_a}, B={c_b}"

    summary["secret_auction"] = {
        "vectors_passed": sa_cases,
        "pre_close_noninterference": "verified",
        "after_close_losing_bid_hiding": "verified",
    }
    print(
        f"  PASS secret_auction ({sa_cases} sandboxed QEMU runs; pre-close NI, tie-break, losing-bid hiding)"
    )
    return summary


def verify_direct_six_kernels(
    root: Path,
    wrela_admit: Path,
    tmp: Path,
    module_name: str,
    roots: Sequence[str],
) -> Dict[str, Any]:
    """Run leanexport + all 5 independent external kernels (6/6 with Lean kernel)."""
    env_proc, _ = run_cmd([str(wrela_admit), "resolve-env", "--root", str(root), "--json"], cwd=root)
    env_info = json.loads(env_proc.stdout)
    lean_bin = Path(env_info["lean"])
    sysroot_bin = lean_bin.parent
    leanexport_bin = Path(env_info["leanexport"])

    olean_dir = tmp / "oleans"
    lp_proc, _ = run_cmd(["lake", "env", "printenv", "LEAN_PATH"], cwd=root)
    base_lp = lp_proc.stdout.strip()
    run_env = os.environ.copy()
    run_env["LEAN_PATH"] = f"{olean_dir}:{base_lp}" if base_lp else str(olean_dir)
    run_env["LEAN_ABORT_ON_PANIC"] = "1"
    run_env.setdefault("LEAN_NUM_THREADS", "2")
    lib_dir = sysroot_bin.parent / "lib" / "lean"
    if lib_dir.is_dir():
        prev_ld = run_env.get("LD_LIBRARY_PATH", "")
        run_env["LD_LIBRARY_PATH"] = f"{lib_dir}:{prev_ld}" if prev_ld else str(lib_dir)

    special_consts = [
        "Nat", "Nat.zero", "Nat.succ", "String", "String.ofList", "Char", "Char.ofNat"
    ]
    export_args = [str(leanexport_bin), module_name, "--"] + special_consts + list(roots)
    t0 = time.monotonic()
    exp_proc = subprocess.run(
        export_args,
        cwd=str(root),
        env=run_env,
        capture_output=True,
        timeout=300,
        check=False,
    )
    if exp_proc.returncode != 0 or not exp_proc.stdout:
        raise RuntimeError(
            f"leanexport failed for {module_name} (rc={exp_proc.returncode}): "
            f"{exp_proc.stderr.decode(errors='replace')}"
        )
    exp_path = tmp / f"{module_name}.export.ndjson"
    exp_path.write_bytes(exp_proc.stdout)

    nanoda_cfg = tmp / f"{module_name}.nanoda.json"
    nanoda_cfg.write_text(
        json.dumps(
            {
                "use_stdin": False,
                "export_file_path": str(exp_path),
                "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                "unpermitted_axiom_hard_error": False,
                "num_threads": 2,
                "nat_extension": True,
                "string_extension": True,
            }
        ),
        encoding="utf-8",
    )

    kernels = [
        ("Lean paranoid", "leanchecker-paranoid", ["--silent", "--from-export"], False),
        ("lean4lean", "lean4lean", ["--import"], False),
        ("nanoda", "nanoda_bin", [], True),
        ("con-leche", "con-leche", ["--jobs=2"], False),
        ("con-ron", "con-ron", ["--jobs=2"], False),
    ]
    passed_kernels = ["Lean kernel (Stage 1)"]
    for label, exe, extra_args, is_nanoda in kernels:
        kbin = sysroot_bin / exe
        if not kbin.is_file():
            raise RuntimeError(f"missing external kernel binary: {kbin}")
        target_arg = str(nanoda_cfg) if is_nanoda else str(exp_path)
        run_cmd([str(kbin)] + extra_args + [target_arg], cwd=root, env=run_env, timeout=300)
        passed_kernels.append(label)

    return {
        "kernels_ok": len(passed_kernels),
        "kernels_total": 6,
        "kernels": passed_kernels,
        "export_bytes": len(exp_proc.stdout),
        "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 1),
    }


def stage4_live_six_kernel_admission(
    root: Path,
    wrela: Path,
    wrela_admit: Path,
    tmp: Path,
    spec_meta: Dict[str, Any],
    *,
    require_secret_auction_admit: bool = True,
) -> Dict[str, Any]:
    _ = (wrela_admit, require_secret_auction_admit)
    print("=== Stage 4: Live 6/6 Sandboxed wrela-admit Admissions (Temporary CAS) ===")
    cas_dir = tmp / "temp_cas"
    results: Dict[str, Any] = {}
    for entry in CORPUS_SPECS:
        name = entry["name"]
        spec_path = root / entry["spec"]
        bin_path = BINS_DIR / f"{name}.bin"
        cost_str = (BINS_DIR / f"{name}.cost.txt").read_text(encoding="utf-8").strip()
        sol_path = root / entry["proof"]

        proc, admit_ms = run_cmd(
            [
                str(wrela),
                "admit",
                "--spec",
                str(spec_path),
                "--bin",
                str(bin_path),
                "--cost",
                cost_str,
                "--solution-lean",
                str(sol_path),
                "--cas",
                str(cas_dir),
                "--root",
                str(root),
                "--json",
            ],
            cwd=root,
            timeout=600,
            expect_ok=True,
        )

        res = json.loads(proc.stdout)
        verdict = res["verdict"]
        assert verdict["accepted"] is True, f"{name}: admission rejected: {res}"
        assert verdict["kernels_ok"] == 6 and verdict["kernels_total"] == 6, (
            f"{name}: expected 6/6 kernels, got {verdict}"
        )
        assert verdict["sandboxed"] is True, f"{name}: admission was not sandboxed"
        assert res["behavior_id"] == spec_meta[name]["behavior_id"]
        assert res["deploy_id"] == spec_meta[name]["deploy_id"]

        receipt_id = res["receipt_id"]
        rec_path = cas_dir / "receipts" / f"{receipt_id}.json"
        assert rec_path.is_file(), f"{name}: receipt missing at {rec_path}"
        rec_doc = json.loads(rec_path.read_text(encoding="utf-8"))
        rec_body = rec_doc["canonical_body"]
        assert rec_body["kernels_ok"] == 6 and rec_body["kernels_total"] == 6

        results[name] = {
            "accepted": True,
            "admitted_via": "wrela_admit",
            "kernels": f"{verdict['kernels_ok']}/{verdict['kernels_total']}",
            "sandboxed": True,
            "receipt_id": receipt_id,
            "behavior_id": res["behavior_id"],
            "deploy_id": res["deploy_id"],
            "elapsed_ms": round(admit_ms, 1),
        }
        print(
            f"  PASS {name}: 6/6 sandboxed ADMITTED receipt={receipt_id[:16]}... "
            f"({results[name]['elapsed_ms']}ms)"
        )
    return results


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Verify Stream, Finite-Distribution, Sequential-Counter & Secret-Auction RV64IM corpus."
    )
    ap.add_argument("--root", default=str(REPO_ROOT))
    ap.add_argument("--wrela", default=None)
    ap.add_argument("--wrela-admit", default=None)
    ap.add_argument("--json-out", default=None)
    ap.add_argument(
        "--require-secret-auction-admit",
        action="store_true",
        help="Require full wrela admit CAS receipt for 150-word secret_auction (no direct 6-kernel fallback).",
    )
    args = ap.parse_args()

    root = Path(args.root).resolve()
    wrela = Path(args.wrela).resolve() if args.wrela else root / "target/release/wrela"
    wrela_admit = (
        Path(args.wrela_admit).resolve() if args.wrela_admit else wrela.parent / "wrela-admit"
    )
    if not wrela.is_file():
        raise SystemExit(f"FAIL: wrela binary not found at {wrela}")
    if not wrela_admit.is_file():
        raise SystemExit(f"FAIL: wrela-admit binary not found at {wrela_admit}")

    # Pre-check: verify binary artifacts match generator bit-for-bit
    print("=== Pre-check: RV64IM Binary Artifact Sync ===")
    run_cmd([sys.executable, str(CORPUS_DIR / "gen_corpus_bins.py"), "--check"], cwd=root)
    print("  PASS all 4 RV64IM binaries & cost profiles match generator bit-for-bit")

    tmp = Path(tempfile.mkdtemp(prefix="wrela_corpus_streams_auction_"))
    try:
        stage1 = stage1_dynamic_axiom_audit(root, tmp)
        stage2 = stage2_spec_certification(root, wrela, wrela_admit, tmp)
        stage3 = stage3_sandboxed_qemu_parity(tmp)
        stage4 = stage4_live_six_kernel_admission(
            root,
            wrela,
            wrela_admit,
            tmp,
            stage2,
            require_secret_auction_admit=args.require_secret_auction_admit,
        )

        report = {
            "status": "PASS",
            "stage1_dynamic_axioms": stage1,
            "stage2_spec_certification": stage2,
            "stage3_qemu_parity": stage3,
            "stage4_six_kernel_admissions": stage4,
        }
        if args.json_out:
            Path(args.json_out).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print("\n=== ALL 4 STAGES PASSED ===")
        print(json.dumps(report, indent=2))
        return 0
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    raise SystemExit(main())
