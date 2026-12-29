#!/usr/bin/env python3
"""
WrelaIR -> Wasm End-to-End Formal, Live 6-Kernel Admission, and 4-Engine Differential Gate
(`cas_seed/targets/wasm/ir_lowering/verify_wasm_suite.py`).

Verifies the complete shared-IR to Wasm (`wasm_int`) pipeline:
  1. Unchanged Shared IR Digests & Hygiene: asserts byte-for-byte unchanged SHA-256 of
     `cas_seed/ir/WrelaIR.lean` and `cas_seed/ir/WrelaIRSpecLib.lean`, zero ISA imports,
     and zero forbidden Lean tokens (`sorry`, `admit`, custom `axiom`, `native_decide`,
     `bv_decide`, `unsafe`, `partial`, `implemented_by`, `Float`) across all IR modules
     and all 4 Wasm `Solution.lean` fixtures.
  2. Zero-Warning Compilation & Dynamic `Lean.collectAxioms`: compiles `WrelaIR`,
     `WrelaIRSpecLib`, `WrelaIRToWasm`, and all 4 Wasm `Solution.lean` fixtures cleanly
     into a temporary directory (deleted on exit) and audits EVERY constant across ALL 7
     modules, asserting axioms strictly subset of `{propext, Quot.sound, Classical.choice}`
     and ZERO `sorryAx`, plus verifying all generic, end-to-end, paired-run NI, dual-repr
     equivalence, and 4 negative checked theorems.
  3. Direct `.wasm` Binary Extraction from Lean (`candidateBytes` + div-guard modules).
  4. Live 6/6 Sandboxed Prooflib DAG + Live 6/6 `wasm_int` Admissions + Cross-ISA Coexistence:
     in a fresh temporary `.cas/` (deleted on exit), publishes `WrelaIR`, `WrelaIRSpecLib`,
     and `WrelaIRToRv64` to `.cas/heads/prooflib`, admits RV64 `seats_bitset`, publishes
     `WrelaIRToWasm` to `.cas/heads/prooflib`, and admits ALL 4 IR-compiled Wasm apps
     (`search_argmin`, `funded_ledger`, `seats_sorted_set`, `seats_bitset`) via real 6/6
     sandboxed `wrela admit --target wasm_int`. Asserts byte-for-byte identical `BehaviorId`s
     with RV64 receipts, distinct `target_id`, non-empty `target_cone_id` covering
     `["WrelaTargets.Isa.Wasm", "WrelaTargets.Isa.WasmTarget"]`, and coexistence in
     `.cas/heads/candidates/<seats_behavior_id>` (`wrela inspect` + `wrela select --target`).
  5. 4-Engine Differential Execution of the EXACT Admitted `.cas/objects/<artifact_sha256>`
     `.wasm` Bytes across:
       (1) Lean `wasm_diff_runner` (`WrelaTargets.Isa.Wasm`)
       (2) W3C `wasm 3.0.0` reference interpreter inside `bwrap`
       (3) `bwrap + seccomp-bpf + wasmtime` (`-W simd=n -W relaxed-simd=n ...`)
       (4) `bwrap + seccomp-bpf + node` (V8)
     covering `search_argmin`, `funded_ledger`, divisor-zero guards, unconditional secret-region
     preservation, AND 81-step cross-ISA `seats` parity against live `bwrap + seccomp-bpf + qemu-riscv64`!
  6. 4 Live Negative Rejections against `wrela admit --target wasm_int` (wrong tie, shifted
     frame, omitted divisor guard, unauthorized release) verifying comparator rejection
     reason and ZERO `.cas/` leaks across `objects/`, `receipts/`, and `heads/`.
  7. Reports honest proof-reuse metrics (unchanged shared digests & LOC vs Wasm lowering LOC
     & fixture LOC), `.wasm` binary sizes, 6-kernel admission timings, and 4-engine timings.
"""

from __future__ import annotations

import argparse
import hashlib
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
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

REPO_ROOT = Path(__file__).resolve().parents[4]
IR_DIR = REPO_ROOT / "cas_seed" / "ir"
WASM_DIR = Path(__file__).resolve().parent
FIXTURES_DIR = WASM_DIR / "fixtures"
DEFAULT_RUNNER = REPO_ROOT / ".lake" / "build" / "bin" / "wasm_diff_runner"
DEFAULT_WRELA = REPO_ROOT / "target" / "release" / "wrela"
DEFAULT_WRELA_ADMIT = REPO_ROOT / "target" / "release" / "wrela-admit"

sys.path.insert(0, str(IR_DIR))
import ir_compiler  # noqa: E402

# Pinned byte-for-byte unchanged shared IR digests (zero forks, zero target conditionals)
EXPECTED_WRELA_IR_SHA256 = (
    "9ef72b15405469029657acbebbbc05d7300f847185e20be44bb48802820eb239"
)
EXPECTED_WRELA_IR_SPECLIB_SHA256 = (
    "1abc20c2cb9539e00b2981494a113f80fa32d811ee5d6cab4feac3084da00a66"
)

# Pinned canonical BehaviorIds shared identically between RV64IM and wasm_int receipts
EXPECTED_BEHAVIOR_IDS: Dict[str, str] = {
    "search_argmin": "2ab94ddad48acd63c14923bcff3a39252ffd8ff1930431cae66cf5c63fea5673",
    "funded_ledger": "c4ab23d5fe0c6901e291c174a6d4e0d359aa93386c487682898887c3fa0701f9",
    "seats_bitset": "1948965dd4b0a5f1ce1928af629ba116e948de26fd7a5bfba7704dce8cc3a360",
    "seats_sorted_set": "1948965dd4b0a5f1ce1928af629ba116e948de26fd7a5bfba7704dce8cc3a360",
}

EXPECTED_WASM_TARGET_MODULES = [
    "WrelaTargets.Isa.Wasm",
    "WrelaTargets.Isa.WasmTarget",
]

ALLOWED_AXIOMS: Set[str] = {"propext", "Quot.sound", "Classical.choice"}

FORBIDDEN_ISA_IMPORT_TOKENS = [
    "Rv64",
    "Wasm",
    "WrelaTargets",
    "WrelaCI",
    "Constitution.Bridge",
]

FORBIDDEN_CODE_PATTERNS: List[Tuple[str, re.Pattern[str]]] = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\b", re.MULTILINE)),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("bv_decide", re.compile(r"\bbv_decide\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("partial", re.compile(r"^\s*(?:private\s+|protected\s+)?partial\b", re.MULTILINE)),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("Float", re.compile(r"\bFloat\b")),
]

REQUIRED_WASM_THEOREMS = [
    "WrelaIRToWasm.compileIRToWasm_encodable",
    "WrelaIRToWasm.compileIRToWasm_valid",
    "WrelaIRToWasm.compileIRToWasm_encodable_and_valid",
    "WrelaIRToWasm.compileSafeDivU_no_trap",
    "WrelaIRToWasm.compileSafeDivS_no_trap",
    "WrelaIRToWasm.compileStmt_simulates",
    "WrelaIRToWasm.compileIRToWasm_simulates",
    "WrelaIRToWasm.compileIRToWasm_simulates_unobs",
    "WrelaIRToWasm.compileIRToWasm_obs_eq_of_ir_obs_eq",
    "WrelaIRToWasm.wasmMachineContract_refines_ir",
    "WrelaIRToWasm.compileIRToWasm_paired_run_ni",
    "WrelaIRToWasm.compileIRToWasmCanonPureSeq_simulates",
    "WrelaIRToWasm.compileIRToWasmCanonPureSeq_secret_ni",
    "WrelaIRToWasm.compileIRToWasmCanonMachine_simulates",
    "WrelaIRToWasm.compileIRToWasmCanonMachine_secret_ni",
    "WrelaIRToWasm.wasm_search_argmin_correct",
    "WrelaIRToWasm.wasm_funded_ledger_correct",
    "WrelaIRToWasm.wasm_seats_bitset_correct",
    "WrelaIRToWasm.wasm_seats_sorted_set_correct",
    "WrelaIRToWasm.wasm_seats_dual_repr_equiv",
    "WrelaIRToWasm.neg_wasm_wrong_tie",
    "WrelaIRToWasm.neg_wasm_shifted_frame",
    "WrelaIRToWasm.neg_wasm_omitted_div_guard",
    "WrelaIRToWasm.neg_wasm_unauthorized_release",
]

WASM_APP_FIXTURES: List[Dict[str, Any]] = [
    {
        "name": "search_argmin",
        "kind": "pure_seq",
        "spec": "cas_seed/targets/wasm/ir_lowering/fixtures/search_argmin/spec.wrela",
        "challenge": "cas_seed/targets/wasm/ir_lowering/fixtures/search_argmin/Challenge.lean",
        "solution": "cas_seed/targets/wasm/ir_lowering/fixtures/search_argmin/Solution.lean",
        "cost": "0,59466,0,6154,0,6157,0,0",
        "fuel": 94332,
        "state_words": 0,
        "max_effects": 0,
    },
    {
        "name": "funded_ledger",
        "kind": "machine",
        "spec": "cas_seed/targets/wasm/ir_lowering/fixtures/funded_ledger/spec.wrela",
        "challenge": "cas_seed/targets/wasm/ir_lowering/fixtures/funded_ledger/Challenge.lean",
        "solution": "cas_seed/targets/wasm/ir_lowering/fixtures/funded_ledger/Solution.lean",
        "cost": "0,13873,0,3150,0,2127,0,0",
        "fuel": 19404,
        "state_words": 8,
        "max_effects": 1,
    },
    {
        "name": "seats_sorted_set",
        "kind": "machine",
        "spec": "cas_seed/targets/wasm/ir_lowering/fixtures/seats/spec.wrela",
        "challenge": "cas_seed/targets/wasm/ir_lowering/fixtures/seats_sorted_set/Challenge.lean",
        "solution": "cas_seed/targets/wasm/ir_lowering/fixtures/seats_sorted_set/Solution.lean",
        "cost": "0,22093,0,3482,0,2722,0,0",
        "fuel": 38462,
        "state_words": 1,
        "max_effects": 0,
    },
    {
        "name": "seats_bitset",
        "kind": "machine",
        "spec": "cas_seed/targets/wasm/ir_lowering/fixtures/seats/spec.wrela",
        "challenge": "cas_seed/targets/wasm/ir_lowering/fixtures/seats_bitset/Challenge.lean",
        "solution": "cas_seed/targets/wasm/ir_lowering/fixtures/seats_bitset/Solution.lean",
        "cost": "0,16529,0,3348,0,2330,0,0",
        "fuel": 25777,
        "state_words": 1,
        "max_effects": 0,
    },
]

# Canonical `WrelaTargets.Isa.WasmTarget.standardPrivateLayout` (36 pages = 2,359,296 bytes)
CANON_PAGES = 36
CANON_MEM_BYTES = CANON_PAGES * 65536
CANON_STATE_BASE = 0x001000
CANON_INPUT_BASE = 0x002000
CANON_OUTPUT_BASE = 0x104000
CANON_EFFECT_BASE = 0x206000
CANON_SECRET_BASE = 0x20E000
CANON_SECRET_LEN = 0x004000
SECRET_SENTINEL = bytes([(0xA5 ^ ((i * 37 + 13) & 0xFF)) for i in range(64)])
assert len(SECRET_SENTINEL) <= CANON_SECRET_LEN

MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1

# Seccomp-BPF x86_64 constants (read-only, zero network, zero writable openat)
BPF_LD_W_ABS = 0x20
BPF_JMP_JEQ_K = 0x15
BPF_JMP_JSET_K = 0x45
BPF_RET_K = 0x06
SECCOMP_RET_KILL_PROCESS = 0x8000_0000
SECCOMP_RET_ALLOW = 0x7FFF_0000
SECCOMP_RET_ERRNO = 0x0005_0000
ENOSYS = 38
AUDIT_ARCH_X86_64 = 0xC000_003E
OPENAT_FORBIDDEN_WRITE_FLAGS = 0x0040_0643

WASMTIME_X86_64_ALLOW = [
    0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21,
    24, 25, 28, 35, 39, 53, 56, 59, 60, 61, 63, 72, 79, 89, 99, 102, 104, 107,
    108, 131, 157, 158, 186, 202, 204, 218, 228, 230, 231, 232, 233, 234,
    262, 267, 270, 271, 273, 281, 290, 291, 292, 293, 302, 318, 332, 334, 435,
]

NODE_X86_64_ALLOW = sorted(
    set(WASMTIME_X86_64_ALLOW + [96, 125, 143, 145])
)

WASMTIME_FLAGS = [
    "-C", "cache=n",
    "-C", "parallel-compilation=n",
    "-W", "simd=n",
    "-W", "relaxed-simd=n",
    "-W", "threads=n",
    "-W", "shared-memory=n",
    "-W", "multi-memory=n",
    "-W", "memory64=n",
]


def to_u64(v: int) -> int:
    return v & MASK64


def to_s64(v: int) -> int:
    v &= MASK64
    return v - (1 << 64) if v >= (1 << 63) else v


def to_s32(v: int) -> int:
    v &= MASK32
    return v - (1 << 32) if v >= (1 << 31) else v


def pack_u64_words(words: Sequence[int]) -> bytes:
    if not words:
        return b""
    return struct.pack(f"<{len(words)}Q", *(to_u64(w) for w in words))


def unpack_u64_words(bs: bytes) -> Tuple[int, ...]:
    assert len(bs) % 8 == 0
    if not bs:
        return ()
    return struct.unpack(f"<{len(bs) // 8}Q", bs)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _bpf(code: int, jt: int, jf: int, k: int) -> bytes:
    return struct.pack("<HBBI", code, jt, jf, k)


def build_seccomp_bpf_x86_64(
    allow_nrs: Sequence[int], deny_enosys: Sequence[int] = ()
) -> bytes:
    assert platform.machine() == "x86_64", f"expected x86_64, got {platform.machine()}"
    allow = sorted(set(allow_nrs) - {257} - set(deny_enosys))
    prog = bytearray()
    prog += _bpf(BPF_LD_W_ABS, 0, 0, 4)
    prog += _bpf(BPF_JMP_JEQ_K, 1, 0, AUDIT_ARCH_X86_64)
    prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS)
    prog += _bpf(BPF_LD_W_ABS, 0, 0, 0)
    # openat (257): allow read-only only
    prog += _bpf(BPF_JMP_JEQ_K, 0, 6, 257)
    prog += _bpf(BPF_LD_W_ABS, 0, 0, 36)
    prog += _bpf(BPF_JMP_JEQ_K, 0, 3, 0)
    prog += _bpf(BPF_LD_W_ABS, 0, 0, 32)
    prog += _bpf(BPF_JMP_JSET_K, 1, 0, OPENAT_FORBIDDEN_WRITE_FLAGS)
    prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW)
    prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS)
    for nr in deny_enosys:
        prog += _bpf(BPF_JMP_JEQ_K, 0, 1, nr)
        prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_ERRNO | ENOSYS)
    n = len(allow)
    for j, nr in enumerate(allow):
        prog += _bpf(BPF_JMP_JEQ_K, n - j, 0, nr)
    prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS)
    prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW)
    return bytes(prog)


def run_bwrap_seccomp(
    inner_cmd: List[str],
    ro_binds: Sequence[Tuple[str, str]],
    allow_nrs: Optional[Sequence[int]],
    deny_enosys: Sequence[int] = (),
    extra_env: Optional[Dict[str, str]] = None,
    stdin_bytes: Optional[bytes] = None,
    timeout: float = 180.0,
    hostname: str = "wrela-wasm-sandbox",
) -> subprocess.CompletedProcess[bytes]:
    bwrap_bin = shutil.which("bwrap")
    if not bwrap_bin:
        raise RuntimeError("bwrap not found on PATH; refusing unsandboxed Wasm execution")
    cmd: List[str] = [bwrap_bin]
    seen_dsts: Set[str] = set()
    for d in ("/usr", "/lib", "/lib64", "/bin"):
        if os.path.exists(d):
            cmd += ["--ro-bind", d, d]
            seen_dsts.add(d)
    for src, dst in ro_binds:
        if dst not in seen_dsts:
            cmd += ["--ro-bind", src, dst]
            seen_dsts.add(dst)
    cmd += [
        "--size", "67108864",
        "--tmpfs", "/tmp",
        "--dev", "/dev",
        "--proc", "/proc",
        "--clearenv",
        "--setenv", "PATH", "/usr/bin:/bin",
    ]
    if extra_env:
        for k, v in extra_env.items():
            cmd += ["--setenv", k, v]
    cmd += [
        "--unshare-all",
        "--cap-drop", "ALL",
        "--hostname", hostname,
        "--new-session",
        "--die-with-parent",
    ]
    r_fd: Optional[int] = None
    try:
        if allow_nrs is not None:
            bpf = build_seccomp_bpf_x86_64(allow_nrs, deny_enosys=deny_enosys)
            r_fd, w_fd = os.pipe()
            os.write(w_fd, bpf)
            os.close(w_fd)
            os.set_inheritable(r_fd, True)
            cmd += ["--seccomp", str(r_fd)]
        cmd += ["--"] + inner_cmd
        return subprocess.run(
            cmd,
            input=stdin_bytes,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            pass_fds=(r_fd,) if r_fd is not None else (),
            timeout=timeout,
            check=False,
        )
    finally:
        if r_fd is not None:
            os.close(r_fd)


def ro_bind_for_binary(bin_path: str) -> List[Tuple[str, str]]:
    parent = str(Path(bin_path).parent)
    if any(parent == p or parent.startswith(p + "/") for p in ("/usr", "/bin", "/lib", "/lib64")):
        return []
    return [(parent, parent)]


def strip_lean_comments(src: str) -> str:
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
        elif in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            else:
                if ch == '"':
                    in_str = False
                i += 1
        else:
            if ch == '"':
                in_str = True
                out.append(ch)
                i += 1
            elif ch == "/" and nxt == "-":
                depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def check_target_independence(path: Path) -> None:
    stripped = strip_lean_comments(path.read_text(encoding="utf-8"))
    for line_no, line in enumerate(stripped.splitlines(), start=1):
        s = line.strip()
        if s.startswith("import "):
            for tok in FORBIDDEN_ISA_IMPORT_TOKENS:
                if tok in s:
                    raise AssertionError(
                        f"TARGET-INDEPENDENCE VIOLATION in {path.name}:{line_no}: "
                        f"forbidden token '{tok}' in `{s}`"
                    )


def check_formal_hygiene(path: Path) -> None:
    stripped = strip_lean_comments(path.read_text(encoding="utf-8"))
    for name, pat in FORBIDDEN_CODE_PATTERNS:
        m = pat.search(stripped)
        if m:
            line_no = stripped[: m.start()].count("\n") + 1
            raise AssertionError(
                f"FORMAL HYGIENE VIOLATION in {path}:{line_no}: forbidden construct `{name}`"
            )


def get_tool_version(cmd: List[str]) -> str:
    proc = subprocess.run(
        cmd,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=15.0,
        check=False,
    )
    txt = (
        proc.stdout.decode(errors="replace") + "\n" + proc.stderr.decode(errors="replace")
    ).strip()
    return txt.splitlines()[0] if txt else "unknown"


def _run_json_cmd(cmd: List[str], cwd: Path, label: str, timeout: float = 360.0) -> Tuple[Dict[str, Any], float]:
    t0 = time.monotonic()
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    dt = round(time.monotonic() - t0, 3)
    if proc.returncode != 0:
        raise RuntimeError(
            f"{label} FAILED (rc={proc.returncode}, {dt:.2f}s):\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return json.loads(proc.stdout), dt


def _snapshot_cas(cas_dir: Path) -> Dict[str, List[Tuple[str, str]]]:
    snap: Dict[str, List[Tuple[str, str]]] = {}
    for sub in ("objects", "receipts", "heads"):
        root = cas_dir / sub
        entries: List[Tuple[str, str]] = []
        if root.exists():
            for p in sorted(root.rglob("*")):
                if p.is_file():
                    entries.append((str(p.relative_to(cas_dir)), sha256_file(p)))
        snap[sub] = entries
    return snap


# ---------------------------------------------------------------------------
# Step 2 & 3: Zero-Warning Compilation, Dynamic Axiom Audit, & .wasm Extraction
# ---------------------------------------------------------------------------

def compile_lean_module(
    repo_root: Path,
    src_path: Path,
    out_olean: Path,
    lean_path_dirs: Sequence[Path],
    root_dir: Optional[Path] = None,
) -> float:
    t0 = time.monotonic()
    lp = ":".join(str(d) for d in lean_path_dirs)
    rflag = f'-R "{root_dir}" ' if root_dir is not None else ""
    cmd = [
        "lake",
        "env",
        "bash",
        "-c",
        f'LEAN_PATH="{lp}:$LEAN_PATH" lean {rflag}-o "{out_olean}" "{src_path}"',
    ]
    proc = subprocess.run(
        cmd,
        cwd=str(repo_root),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=False,
    )
    dt = round(time.monotonic() - t0, 3)
    if proc.returncode != 0:
        raise RuntimeError(
            f"Lean compilation FAILED for {src_path} (rc={proc.returncode}, {dt:.2f}s):\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    combined = (proc.stdout + "\n" + proc.stderr).strip()
    if combined:
        raise RuntimeError(
            f"Lean compilation emitted warnings/output for {src_path} (must be zero-warning):\n"
            f"{combined}"
        )
    return dt


def compile_audit_and_extract(
    repo_root: Path,
    tmpdir: Path,
) -> Tuple[Dict[str, float], Dict[str, Any], Dict[str, bytes]]:
    """Compile WrelaIR, WrelaIRSpecLib, WrelaIRToWasm, and all 4 Wasm Solution.lean fixtures
    with 0 warnings, run dynamic `Lean.collectAxioms` across EVERY constant in ALL 7 modules,
    and extract the exact compiled `.wasm` bytes directly from Lean."""
    olean_dir = tmpdir / "oleans"
    olean_dir.mkdir(parents=True, exist_ok=True)
    compile_timings: Dict[str, float] = {}

    for mod, src in [
        ("WrelaIR", IR_DIR / "WrelaIR.lean"),
        ("WrelaIRSpecLib", IR_DIR / "WrelaIRSpecLib.lean"),
        ("WrelaIRToWasm", WASM_DIR / "WrelaIRToWasm.lean"),
    ]:
        compile_timings[mod] = compile_lean_module(
            repo_root, src, olean_dir / f"{mod}.olean", [olean_dir]
        )

    sol_mod_names: Dict[str, str] = {}
    sol_dirs: List[Path] = []
    for fx in WASM_APP_FIXTURES:
        app = fx["name"]
        mod_name = f"WasmAppSol_{app}"
        sol_mod_names[app] = mod_name
        sdir = tmpdir / f"sol_{app}"
        sdir.mkdir(parents=True, exist_ok=True)
        sol_dirs.append(sdir)
        dst = sdir / f"{mod_name}.lean"
        shutil.copy2(repo_root / fx["solution"], dst)
        compile_timings[f"fixture_{app}"] = compile_lean_module(
            repo_root, dst, sdir / f"{mod_name}.olean", [sdir, olean_dir], root_dir=sdir
        )

    # Audit ALL 7 modules + extract exact `.wasm` bytes
    audit_modules: Dict[str, Dict[str, Any]] = {}
    wasm_bins: Dict[str, bytes] = {}

    # 1. Audit WrelaIR, WrelaIRSpecLib, WrelaIRToWasm + required theorems + extract div-guard mods
    audit_core = tmpdir / "AuditCoreAndDiv.lean"
    req_checks = "\n".join(
        f'  if (env.find? `{thm}).isNone then throwError "MISSING REQUIRED THEOREM: {thm}"'
        for thm in REQUIRED_WASM_THEOREMS
    )
    audit_core.write_text(
        f"""import Lean
import WrelaIR
import WrelaIRSpecLib
import WrelaIRToWasm
import WrelaTargets.Isa.Wasm

open WrelaTargets.Isa.Wasm WrelaIRToWasm

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def bytesToHex (bs : List UInt8) : String :=
  String.ofList <| bs.foldr (fun b acc =>
    hexDigit (b.toNat / 16) :: hexDigit (b.toNat % 16) :: acc) []

private def auditModule (modName : Lean.Name) : Lean.CoreM Unit := do
  let env ← Lean.getEnv
  let some modIdx := env.getModuleIdx? modName
    | throwError s!"DYNAMIC AXIOM AUDIT FAILED: module {{modName}} not found"
  let modData := env.header.moduleData[modIdx.toNat]!
  let allowed : List Lean.Name := [`propext, `Quot.sound, `Classical.choice]
  let mut totalConsts : Nat := 0
  let mut totalThms : Nat := 0
  let mut usedAxioms : List Lean.Name := []
  for c in modData.constNames do
    if let some info := env.find? c then
      totalConsts := totalConsts + 1
      match info with
      | .thmInfo _ => totalThms := totalThms + 1
      | _ => pure ()
      let axs ← Lean.collectAxioms c
      for ax in axs do
        if ax == `sorryAx then
          throwError s!"DYNAMIC AXIOM AUDIT FAILED: {{c}} depends on sorryAx"
        if !allowed.contains ax then
          throwError s!"DYNAMIC AXIOM AUDIT FAILED: {{c}} depends on forbidden axiom {{ax}}"
        if !usedAxioms.contains ax then
          usedAxioms := usedAxioms ++ [ax]
  IO.println s!"DYNAMIC_AUDIT|{{modName}}|{{totalConsts}}|{{totalThms}}|{{String.intercalate "," (usedAxioms.map toString)}}"

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
{req_checks}
  auditModule `WrelaIR
  auditModule `WrelaIRSpecLib
  auditModule `WrelaIRToWasm

#eval show IO Unit from do
  let gBytes := encodeModule guardedDivUMod
  let uBytes := encodeModule unguardedDivUMod
  IO.println s!"WASM_HEX|guarded_div_u|{{gBytes.length}}|{{bytesToHex gBytes}}"
  IO.println s!"WASM_HEX|unguarded_div_u|{{uBytes.length}}|{{bytesToHex uBytes}}"
""",
        encoding="utf-8",
    )
    proc = subprocess.run(
        ["lake", "env", "bash", "-c", f'LEAN_PATH="{olean_dir}:$LEAN_PATH" lean "{audit_core}"'],
        cwd=str(repo_root),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"Dynamic axiom audit + div extraction FAILED:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    for line in proc.stdout.splitlines():
        if line.startswith("DYNAMIC_AUDIT|"):
            _, mod, tc, tt, ax_csv = line.strip().split("|", 4)
            axs = sorted(a for a in ax_csv.split(",") if a)
            assert set(axs) <= ALLOWED_AXIOMS, f"forbidden axioms in {mod}: {axs}"
            audit_modules[mod] = {
                "constants": int(tc),
                "theorems": int(tt),
                "axioms": axs,
            }
        elif line.startswith("WASM_HEX|"):
            _, name, blen, hx = line.strip().split("|", 3)
            bs = bytes.fromhex(hx)
            assert len(bs) == int(blen)
            wasm_bins[name] = bs

    # 2. Audit EACH of the 4 Wasm Solution.lean fixtures + extract exact `candidateBytes`
    for fx in WASM_APP_FIXTURES:
        app = fx["name"]
        mod_name = sol_mod_names[app]
        sdir = tmpdir / f"sol_{app}"
        audit_sol = sdir / f"Audit_{mod_name}.lean"
        audit_sol.write_text(
            f"""import Lean
import {mod_name}

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def bytesToHex (bs : List UInt8) : String :=
  String.ofList <| bs.foldr (fun b acc =>
    hexDigit (b.toNat / 16) :: hexDigit (b.toNat % 16) :: acc) []

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let some modIdx := env.getModuleIdx? `{mod_name}
    | throwError "module {mod_name} not found"
  let modData := env.header.moduleData[modIdx.toNat]!
  let allowed : List Lean.Name := [`propext, `Quot.sound, `Classical.choice]
  let mut totalConsts : Nat := 0
  let mut totalThms : Nat := 0
  let mut usedAxioms : List Lean.Name := []
  for c in modData.constNames do
    if let some info := env.find? c then
      totalConsts := totalConsts + 1
      match info with
      | .thmInfo _ => totalThms := totalThms + 1
      | _ => pure ()
      let axs ← Lean.collectAxioms c
      for ax in axs do
        if ax == `sorryAx then
          throwError s!"DYNAMIC AXIOM AUDIT FAILED: {{c}} depends on sorryAx"
        if !allowed.contains ax then
          throwError s!"DYNAMIC AXIOM AUDIT FAILED: {{c}} depends on forbidden axiom {{ax}}"
        if !usedAxioms.contains ax then
          usedAxioms := usedAxioms ++ [ax]
  IO.println s!"DYNAMIC_AUDIT|fixture_{app}|{{totalConsts}}|{{totalThms}}|{{String.intercalate "," (usedAxioms.map toString)}}"

#eval show IO Unit from do
  let bs := candidateBytes
  IO.println s!"WASM_HEX|{app}|{{bs.length}}|{{bytesToHex bs}}"
""",
            encoding="utf-8",
        )
        p_sol = subprocess.run(
            [
                "lake",
                "env",
                "bash",
                "-c",
                f'LEAN_PATH="{sdir}:{olean_dir}:$LEAN_PATH" lean "{audit_sol}"',
            ],
            cwd=str(repo_root),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            check=False,
        )
        if p_sol.returncode != 0:
            raise RuntimeError(
                f"Dynamic axiom audit for fixture {app} FAILED:\nSTDOUT:\n{p_sol.stdout}\nSTDERR:\n{p_sol.stderr}"
            )
        for line in p_sol.stdout.splitlines():
            if line.startswith("DYNAMIC_AUDIT|"):
                _, mod, tc, tt, ax_csv = line.strip().split("|", 4)
                axs = sorted(a for a in ax_csv.split(",") if a)
                assert set(axs) <= ALLOWED_AXIOMS, f"forbidden axioms in {mod}: {axs}"
                audit_modules[mod] = {
                    "constants": int(tc),
                    "theorems": int(tt),
                    "axioms": axs,
                }
            elif line.startswith("WASM_HEX|"):
                _, name, blen, hx = line.strip().split("|", 3)
                bs = bytes.fromhex(hx)
                assert len(bs) == int(blen)
                wasm_bins[name] = bs

    assert set(wasm_bins.keys()) == {
        "search_argmin",
        "funded_ledger",
        "seats_bitset",
        "seats_sorted_set",
        "guarded_div_u",
        "unguarded_div_u",
    }
    return compile_timings, audit_modules, wasm_bins


# ---------------------------------------------------------------------------
# Step 5: 4-Engine Differential Execution of Exact Admitted `.wasm` Bytes
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class CanonCase:
    name: str
    prog: str
    kind: str  # "pure_seq" | "machine" | "div"
    mode: int
    state_words: Tuple[int, ...]
    input_words: Tuple[int, ...]
    raw_in_len: Optional[int] = None  # override byte length for invalid-frame checks
    div_args: Tuple[int, ...] = ()
    expect_trap: bool = False
    expected_ret_i32: Optional[int] = None
    expected_reply: Optional[int] = None
    expected_state: Optional[Tuple[int, ...]] = None
    expected_effects: Optional[Tuple[Tuple[int, int, int, int], ...]] = None
    expected_div_ret: Optional[int] = None

    @property
    def in_len(self) -> int:
        return self.raw_in_len if self.raw_in_len is not None else len(self.input_words) * 8


@dataclass(frozen=True)
class CanonExecResult:
    status: str  # "ok" | "trap"
    ret_i32: int = 0
    reply_u64: int = 0
    state_words: Tuple[int, ...] = ()
    effects: Tuple[Tuple[int, int, int, int], ...] = ()
    secret_preserved: bool = True
    div_ret_u64: int = 0
    trap_info: str = ""

    def normalized(self) -> Tuple[Any, ...]:
        if self.status == "trap":
            return ("trap",)
        return (
            "ok",
            self.ret_i32,
            self.reply_u64,
            self.state_words,
            self.effects,
            self.secret_preserved,
            self.div_ret_u64,
        )


def build_stateless_cases() -> List[CanonCase]:
    cases: List[CanonCase] = []

    # 1. search_argmin (pure_seq: mode=0, in_len = 8 * len)
    argmin_vectors: List[Tuple[str, List[int], int]] = [
        ("argmin_single", [42], 0),
        ("argmin_asc", [1, 2, 3, 4, 5], 0),
        ("argmin_desc", [50, 40, 30, 20, 10], 4),
        ("argmin_tie_earliest", [5, 2, 7, 2, 2], 1),
        ("argmin_all_eq", [9, 9, 9, 9], 0),
        ("argmin_zero_tail", [100, 50, 1, 0], 3),
        ("argmin_u64_highbit_zero", [MASK64, 1 << 63, (1 << 63) - 1, 0], 3),
        ("argmin_u64_highbit_tie", [MASK64, (1 << 63) + 5, 1 << 63, 1 << 63], 2),
        (
            "argmin_len16_ties",
            [100, 90, 80, 15, 70, 60, 15, 50, 40, 30, 20, 15, 25, 35, 45, 55],
            3,
        ),
        ("argmin_max64_tie", [MASK64, MASK64], 0),
    ]
    for name, arr, exp_idx in argmin_vectors:
        cases.append(
            CanonCase(
                name=name,
                prog="search_argmin",
                kind="pure_seq",
                mode=0,
                state_words=(),
                input_words=tuple(arr),
                expected_ret_i32=8,
                expected_reply=exp_idx,
                expected_state=(),
                expected_effects=(),
            )
        )
    # Invalid frame checks for search_argmin
    cases.append(
        CanonCase(
            name="argmin_reject_empty_seq",
            prog="search_argmin",
            kind="pure_seq",
            mode=0,
            state_words=(),
            input_words=(),
            raw_in_len=0,
            expected_ret_i32=-2,
            expected_reply=0,
            expected_state=(),
            expected_effects=(),
        )
    )
    cases.append(
        CanonCase(
            name="argmin_reject_bad_mode",
            prog="search_argmin",
            kind="pure_seq",
            mode=1,
            state_words=(),
            input_words=(42,),
            expected_ret_i32=-1,
            expected_reply=0,
            expected_state=(),
            expected_effects=(),
        )
    )

    # 2. funded_ledger (machine: mode=1 for transfer, input=[src, dst, amt], effect tag=0)
    base_state = (1000, 500, 250, 100, 50, 50, 25, 25)
    ov_state = (100, MASK64 - 10, 0, 0, 0, 0, 0, 0)
    ledger_vectors: List[
        Tuple[str, Tuple[int, ...], Tuple[int, int, int], bool, int, Tuple[int, ...], Tuple[Tuple[int, int, int, int], ...]]
    ] = [
        (
            "ledger_valid_0_to_3",
            base_state,
            (0, 3, 250),
            True,
            250,
            (750, 500, 250, 350, 50, 50, 25, 25),
            ((0, 0, 3, 250),),
        ),
        (
            "ledger_exact_drain_1_to_4",
            base_state,
            (1, 4, 500),
            True,
            500,
            (1000, 0, 250, 100, 550, 50, 25, 25),
            ((0, 1, 4, 500),),
        ),
        (
            "ledger_zero_amt_2_to_5",
            base_state,
            (2, 5, 0),
            True,
            0,
            base_state,
            ((0, 2, 5, 0),),
        ),
        ("ledger_reject_self", base_state, (2, 2, 10), False, 0, base_state, ()),
        ("ledger_reject_oob_src", base_state, (8, 1, 10), False, 0, base_state, ()),
        ("ledger_reject_oob_dst", base_state, (1, 9, 10), False, 0, base_state, ()),
        ("ledger_reject_insufficient", base_state, (1, 0, 501), False, 0, base_state, ()),
        ("ledger_reject_u64_overflow", ov_state, (0, 1, 20), False, 0, ov_state, ()),
        (
            "ledger_valid_7_to_0",
            (0, 0, 0, 0, 0, 0, 0, 2000),
            (7, 0, 77),
            True,
            77,
            (77, 0, 0, 0, 0, 0, 0, 1923),
            ((0, 7, 0, 77),),
        ),
    ]
    for name, st, args3, accepted, exp_rep, exp_st, exp_effs in ledger_vectors:
        assert sum(st) == sum(exp_st)
        exp_ret = ((len(exp_effs) * 32) << 24) | 8 if accepted else -1
        cases.append(
            CanonCase(
                name=name,
                prog="funded_ledger",
                kind="machine",
                mode=1,
                state_words=st,
                input_words=args3,
                expected_ret_i32=exp_ret,
                expected_reply=exp_rep,
                expected_state=exp_st,
                expected_effects=exp_effs,
            )
        )
    cases.append(
        CanonCase(
            name="ledger_reject_bad_mode",
            prog="funded_ledger",
            kind="machine",
            mode=2,
            state_words=base_state,
            input_words=(0, 1, 10),
            expected_ret_i32=-1,
            expected_reply=0,
            expected_state=base_state,
            expected_effects=(),
        )
    )

    # 3. Arithmetic divisor-zero guard tests
    cases += [
        CanonCase(
            name="guarded_div_u_by_zero",
            prog="guarded_div_u",
            kind="div",
            mode=0,
            state_words=(),
            input_words=(),
            div_args=(0, 10, 0, 0, 0),
            expect_trap=False,
            expected_div_ret=0,
        ),
        CanonCase(
            name="guarded_div_u_normal",
            prog="guarded_div_u",
            kind="div",
            mode=0,
            state_words=(),
            input_words=(),
            div_args=(0, 42, 6, 0, 0),
            expect_trap=False,
            expected_div_ret=7,
        ),
        CanonCase(
            name="unguarded_div_u_by_zero_traps",
            prog="unguarded_div_u",
            kind="div",
            mode=0,
            state_words=(),
            input_words=(),
            div_args=(0, 10, 0, 0, 0),
            expect_trap=True,
        ),
        CanonCase(
            name="unguarded_div_u_normal",
            prog="unguarded_div_u",
            kind="div",
            mode=0,
            state_words=(),
            input_words=(),
            div_args=(0, 42, 6, 0, 0),
            expect_trap=False,
            expected_div_ret=7,
        ),
    ]
    return cases


def build_seats_81_ops() -> List[Tuple[str, int]]:
    ops: List[Tuple[str, int]] = [("reserve", 0)] * 66
    ops += [
        ("release", 31),
        ("release", 0),
        ("release", 63),
        ("release", 7),
        ("release", 31),
        ("reserve", 0),
        ("reserve", 0),
        ("reserve", 0),
        ("reserve", 0),
        ("reserve", 0),
        ("release", 15),
        ("release", 2),
        ("reserve", 0),
        ("reserve", 0),
        ("reserve", 0),
    ]
    assert len(ops) == 81
    return ops


def build_seats_cases_for_prog(prog: str, ops: Sequence[Tuple[str, int]]) -> List[CanonCase]:
    ref_set: Set[int] = set()
    cases: List[CanonCase] = []
    for idx, (op, arg) in enumerate(ops):
        cur_mask = 0
        for s in ref_set:
            cur_mask |= 1 << s
        if op == "reserve":
            free = [s for s in range(64) if s not in ref_set]
            if free:
                pick = free[0]
                ref_set.add(pick)
                exp_ret, exp_rep = 8, pick
            else:
                exp_ret, exp_rep = -1, 0
            mode, in_words = 1, ()
        else:
            ref_set.discard(arg)
            exp_ret, exp_rep = 8, 0
            mode, in_words = 2, (arg,)
        next_mask = 0
        for s in ref_set:
            next_mask |= 1 << s
        cases.append(
            CanonCase(
                name=f"{prog}_step_{idx:02d}_{op}",
                prog=prog,
                kind="machine",
                mode=mode,
                state_words=(cur_mask,),
                input_words=in_words,
                expected_ret_i32=exp_ret,
                expected_reply=exp_rep,
                expected_state=(next_mask,),
                expected_effects=(),
            )
        )
    return cases


# --- Engine 1: Lean `wasm_diff_runner` (`WrelaTargets.Isa.Wasm`) ---

def run_lean_cases(
    runner_bin: Path,
    wasm_paths: Dict[str, Path],
    fuel_bounds: Dict[str, int],
    cases: Sequence[CanonCase],
    workers: int = 8,
) -> List[CanonExecResult]:
    """Execute EVERY vector ONCE in Lean `wasm_diff_runner` (`WrelaTargets.Isa.Wasm`),
    extracting output, state, effect, and secret slices in a single multi-slice query."""
    lines: List[str] = []
    secret_hex = SECRET_SENTINEL.hex()

    for tc in cases:
        p = wasm_paths[tc.prog]
        fuel = max(fuel_bounds.get(tc.prog, 10000), 1024)
        if tc.kind == "div":
            args_csv = ",".join(f"i64:{to_s64(a)}" for a in tc.div_args)
            lines.append(f"{p}\twrela_entry\t{args_csv}\t\t\t{fuel}")
        else:
            args_csv = f"i32:{tc.mode},i32:{tc.in_len}"
            inits: List[str] = [f"{CANON_SECRET_BASE}:{secret_hex}"]
            if tc.state_words:
                inits.append(f"{CANON_STATE_BASE}:{pack_u64_words(tc.state_words).hex()}")
            if tc.input_words:
                inits.append(f"{CANON_INPUT_BASE}:{pack_u64_words(tc.input_words).hex()}")
            init_csv = ",".join(inits)
            # Multi-slice: [0]=output(8B), [1]=state(8*k B), [2]=effects(32B), [3]=secret(64B)
            st_len = len(tc.state_words) * 8
            eff_len = 32 if tc.prog == "funded_ledger" else 0
            slices_spec = (
                f"{CANON_OUTPUT_BASE}:8;"
                f"{CANON_STATE_BASE}:{st_len};"
                f"{CANON_EFFECT_BASE}:{eff_len};"
                f"{CANON_SECRET_BASE}:64"
            )
            lines.append(f"{p}\thandle_frame\t{args_csv}\t{init_csv}\t{slices_spec}\t{fuel}")

    n_workers = max(1, min(workers, len(lines), os.cpu_count() or 4))

    def _run_shard(shard_lines: List[str]) -> List[str]:
        proc = subprocess.run(
            [str(runner_bin), "--batch"],
            input=("\n".join(shard_lines) + "\n").encode("utf-8"),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=600.0,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"Lean wasm_diff_runner failed (rc={proc.returncode}):\n"
                f"{proc.stderr.decode(errors='replace')}"
            )
        out = [ln for ln in proc.stdout.decode("utf-8").splitlines() if ln.strip()]
        assert len(out) == len(shard_lines), f"Lean shard count mismatch: {len(out)} vs {len(shard_lines)}"
        return out

    if n_workers == 1:
        out_lines = _run_shard(lines)
    else:
        shards: List[List[Tuple[int, str]]] = [[] for _ in range(n_workers)]
        for i, ln in enumerate(lines):
            shards[i % n_workers].append((i, ln))
        out_lines = [""] * len(lines)
        with ThreadPoolExecutor(max_workers=n_workers) as pool:
            futs = [
                (shard, pool.submit(_run_shard, [ln for _, ln in shard]))
                for shard in shards
                if shard
            ]
            for shard, fut in futs:
                res_shard = fut.result()
                for (orig_i, _), out_ln in zip(shard, res_shard):
                    out_lines[orig_i] = out_ln
    assert len(out_lines) == len(cases)

    results: List[CanonExecResult] = []
    for tc, raw in zip(cases, out_lines):
        obj = json.loads(raw)
        assert obj.get("roundtrip_ok", False), f"Lean roundtrip_ok=false on {tc.name}: {obj}"
        if tc.kind == "div":
            if obj["status"] == "trap":
                results.append(CanonExecResult(status="trap", trap_info=str(obj.get("trap_kind", ""))))
            else:
                assert obj["status"] == "ok", f"Lean unexpected status on {tc.name}: {obj}"
                rv = to_u64(int(obj["results"][0]["signed"]))
                results.append(CanonExecResult(status="ok", div_ret_u64=rv))
        else:
            assert obj["status"] == "ok", f"Lean unexpected status on {tc.name}: {obj}"
            ret_i32 = to_s32(int(obj["results"][0]["signed"]))
            parts = obj["mem_slice_hex"].split(";")
            assert len(parts) == 4, f"expected 4 slices on {tc.name}, got {len(parts)}"
            out_hex, st_hex, eff_hex, sec_hex = parts
            reply_u64 = 0
            if ret_i32 >= 0 and (ret_i32 & 0xFFFFFF) == 8:
                reply_u64 = struct.unpack("<Q", bytes.fromhex(out_hex))[0]
            st_words = unpack_u64_words(bytes.fromhex(st_hex)) if st_hex else ()
            effs: Tuple[Tuple[int, int, int, int], ...] = ()
            if ret_i32 >= 0:
                eff_len = (ret_i32 >> 24) & 0xFF
                if eff_len > 0:
                    eff_bs = bytes.fromhex(eff_hex)
                    effs = tuple(
                        struct.unpack_from("<QQQQ", eff_bs, 32 * i)
                        for i in range(eff_len // 32)
                    )
            sec_ok = bytes.fromhex(sec_hex) == SECRET_SENTINEL
            results.append(
                CanonExecResult(
                    status="ok",
                    ret_i32=ret_i32,
                    reply_u64=reply_u64,
                    state_words=st_words,
                    effects=effs,
                    secret_preserved=sec_ok,
                )
            )
    return results


# --- Engine 2: `bwrap + seccomp-bpf + node` (V8) ---

NODE_CANON_HARNESS_JS = r"""
const fs = require('node:fs');
const CANON_STATE_BASE = 0x001000;
const CANON_INPUT_BASE = 0x002000;
const CANON_OUTPUT_BASE = 0x104000;
const CANON_EFFECT_BASE = 0x206000;
const CANON_SECRET_BASE = 0x20E000;
const CANON_SECRET_LEN = 0x004000;

const payload = JSON.parse(fs.readFileSync(0, 'utf8'));
const secretBytes = Buffer.from(payload.secret_hex, 'hex');
if (secretBytes.length > CANON_SECRET_LEN) {
  throw new Error(`secret sentinel length ${secretBytes.length} exceeds CANON_SECRET_LEN ${CANON_SECRET_LEN}`);
}
const modCache = new Map();
function getMod(p) {
  let m = modCache.get(p);
  if (!m) {
    m = new WebAssembly.Module(fs.readFileSync(p));
    modCache.set(p, m);
  }
  return m;
}

const out = [];
for (const tc of payload.cases) {
  const mod = getMod(tc.path);
  const inst = new WebAssembly.Instance(mod, {});
  if (tc.kind === 'div') {
    const jsArgs = tc.div_args.map(a => BigInt.asIntN(64, BigInt(a)));
    try {
      const rv = inst.exports.wrela_entry(...jsArgs);
      out.push({ status: 'ok', div_ret_u64: BigInt.asUintN(64, rv).toString() });
    } catch (e) {
      out.push({ status: 'trap', error: String(e) });
    }
    continue;
  }
  const mem = new Uint8Array(inst.exports.memory.buffer);
  const dv = new DataView(inst.exports.memory.buffer);
  mem.set(secretBytes, CANON_SECRET_BASE);
  for (let i = 0; i < tc.state_words.length; i++) {
    dv.setBigUint64(CANON_STATE_BASE + 8 * i, BigInt(tc.state_words[i]), true);
  }
  for (let i = 0; i < tc.input_words.length; i++) {
    dv.setBigUint64(CANON_INPUT_BASE + 8 * i, BigInt(tc.input_words[i]), true);
  }
  const ret = inst.exports.handle_frame(tc.mode | 0, tc.in_len | 0) | 0;
  let reply = '0';
  if (ret >= 0 && (ret & 0xffffff) === 8) {
    reply = dv.getBigUint64(CANON_OUTPUT_BASE, true).toString();
  }
  const stOut = [];
  for (let i = 0; i < tc.state_words.length; i++) {
    stOut.push(dv.getBigUint64(CANON_STATE_BASE + 8 * i, true).toString());
  }
  const effOut = [];
  if (ret >= 0) {
    const effLen = (ret >>> 24) & 0xff;
    for (let i = 0; i < (effLen >>> 5); i++) {
      const base = CANON_EFFECT_BASE + 32 * i;
      effOut.push([
        dv.getBigUint64(base, true).toString(),
        dv.getBigUint64(base + 8, true).toString(),
        dv.getBigUint64(base + 16, true).toString(),
        dv.getBigUint64(base + 24, true).toString(),
      ]);
    }
  }
  const secAfter = Buffer.from(mem.subarray(CANON_SECRET_BASE, CANON_SECRET_BASE + secretBytes.length));
  out.push({
    status: 'ok',
    ret_i32: ret,
    reply_u64: reply,
    state_words: stOut,
    effects: effOut,
    secret_preserved: secAfter.equals(secretBytes),
  });
}
process.stdout.write(JSON.stringify(out));
"""


def run_node_sandboxed_cases(
    wasm_paths: Dict[str, Path],
    cases: Sequence[CanonCase],
    workdir: Path,
) -> List[CanonExecResult]:
    node_bin = shutil.which("node")
    if not node_bin:
        raise RuntimeError("node not found on PATH")
    node_resolved = str(Path(node_bin).resolve())

    # Bind every unique wasm parent directory read-only inside bwrap
    wasm_dir = workdir / "node_wasm"
    wasm_dir.mkdir(parents=True, exist_ok=True)
    sandbox_paths: Dict[str, str] = {}
    for prog, src_p in wasm_paths.items():
        dst = wasm_dir / f"{prog}.wasm"
        shutil.copy2(src_p, dst)
        sandbox_paths[prog] = f"/sandbox_wasm/{prog}.wasm"

    harness_path = wasm_dir / "harness.js"
    harness_path.write_text(NODE_CANON_HARNESS_JS, encoding="utf-8")

    payload = {
        "secret_hex": SECRET_SENTINEL.hex(),
        "cases": [
            {
                "path": sandbox_paths[tc.prog],
                "kind": tc.kind,
                "mode": tc.mode,
                "in_len": tc.in_len,
                "state_words": [str(to_u64(w)) for w in tc.state_words],
                "input_words": [str(to_u64(w)) for w in tc.input_words],
                "div_args": [str(to_u64(a)) for a in tc.div_args],
            }
            for tc in cases
        ],
    }

    binds = ro_bind_for_binary(node_resolved) + [(str(wasm_dir), "/sandbox_wasm")]
    proc = run_bwrap_seccomp(
        [node_resolved, "/sandbox_wasm/harness.js"],
        ro_binds=binds,
        allow_nrs=NODE_X86_64_ALLOW,
        deny_enosys=(425, 426),
        extra_env={"UV_USE_IO_URING": "0"},
        stdin_bytes=json.dumps(payload).encode("utf-8"),
        timeout=120.0,
        hostname="wrela-node-sandbox",
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"Sandboxed Node (bwrap+seccomp) failed (rc={proc.returncode}):\n"
            f"STDOUT:\n{proc.stdout.decode(errors='replace')}\n"
            f"STDERR:\n{proc.stderr.decode(errors='replace')}"
        )
    raw = json.loads(proc.stdout.decode("utf-8"))
    assert len(raw) == len(cases)
    results: List[CanonExecResult] = []
    for tc, obj in zip(cases, raw):
        if obj["status"] == "trap":
            results.append(CanonExecResult(status="trap", trap_info=obj.get("error", "")))
        elif tc.kind == "div":
            results.append(CanonExecResult(status="ok", div_ret_u64=int(obj["div_ret_u64"])))
        else:
            results.append(
                CanonExecResult(
                    status="ok",
                    ret_i32=int(obj["ret_i32"]),
                    reply_u64=int(obj["reply_u64"]),
                    state_words=tuple(int(x) for x in obj["state_words"]),
                    effects=tuple(tuple(int(y) for y in e) for e in obj["effects"]),
                    secret_preserved=bool(obj["secret_preserved"]),
                )
            )
    return results


# --- Engine 3: W3C `wasm 3.0.0` inside `bwrap` ---

def bytes_to_wast_hex(bs: bytes) -> str:
    return "".join(f"\\{b:02x}" for b in bs)


def run_w3c_sandboxed_for_program(
    prog: str,
    wasm_bytes: bytes,
    cases: Sequence[CanonCase],
    expected: Sequence[CanonExecResult],
    workdir: Path,
) -> int:
    is_div = prog in ("guarded_div_u", "unguarded_div_u")
    secret_u64s = unpack_u64_words(SECRET_SENTINEL)
    if is_div:
        lines: List[str] = [
            f'(module binary "{bytes_to_wast_hex(wasm_bytes)}")',
            '(register "app")',
            "(module",
            '  (import "app" "memory" (memory 36 36))',
            '  (import "app" "wrela_entry" (func $entry (param i64 i64 i64 i64 i64) (result i64)))',
            '  (func (export "call_entry") (param i64 i64 i64 i64 i64) (result i64)',
            "    (call $entry (local.get 0) (local.get 1) (local.get 2) (local.get 3) (local.get 4))",
            "  )",
            ")",
        ]
        checks = 0
        for tc, exp in zip(cases, expected):
            arg_str = " ".join(f"(i64.const {to_s64(a)})" for a in tc.div_args)
            inv = f'(invoke "call_entry" {arg_str})'
            if exp.status == "trap":
                lines.append(f'(assert_trap {inv} "integer divide by zero")')
            else:
                lines.append(f"(assert_return {inv} (i64.const {to_s64(exp.div_ret_u64)}))")
            checks += 1
    else:
        lines = [
            f'(module binary "{bytes_to_wast_hex(wasm_bytes)}")',
            '(register "app")',
            "(module",
            f'  (import "app" "memory" (memory {CANON_PAGES} {CANON_PAGES}))',
            '  (import "app" "handle_frame" (func $hf (param i32 i32) (result i32)))',
            '  (func (export "write_u64") (param $a i32) (param $v i64) (i64.store (local.get $a) (local.get $v)))',
            '  (func (export "read_u64") (param $a i32) (result i64) (i64.load (local.get $a)))',
            '  (func (export "call_hf") (param i32 i32) (result i32) (call $hf (local.get 0) (local.get 1)))',
            ")",
        ]
        # Seed secret region once and assert preservation across EVERY call!
        for j, sw in enumerate(secret_u64s):
            lines.append(f'(invoke "write_u64" (i32.const {CANON_SECRET_BASE + 8 * j}) (i64.const {to_s64(sw)}))')
        checks = 0
        for tc, exp in zip(cases, expected):
            for i, w in enumerate(tc.state_words):
                lines.append(f'(invoke "write_u64" (i32.const {CANON_STATE_BASE + 8 * i}) (i64.const {to_s64(w)}))')
            for i, w in enumerate(tc.input_words):
                lines.append(f'(invoke "write_u64" (i32.const {CANON_INPUT_BASE + 8 * i}) (i64.const {to_s64(w)}))')
            lines.append(
                f'(assert_return (invoke "call_hf" (i32.const {tc.mode}) (i32.const {tc.in_len})) '
                f"(i32.const {exp.ret_i32}))"
            )
            checks += 1
            if exp.ret_i32 >= 0 and (exp.ret_i32 & 0xFFFFFF) == 8:
                lines.append(
                    f'(assert_return (invoke "read_u64" (i32.const {CANON_OUTPUT_BASE})) '
                    f"(i64.const {to_s64(exp.reply_u64)}))"
                )
                checks += 1
            for i, w in enumerate(exp.state_words):
                lines.append(
                    f'(assert_return (invoke "read_u64" (i32.const {CANON_STATE_BASE + 8 * i})) '
                    f"(i64.const {to_s64(w)}))"
                )
                checks += 1
            for i, (t, a0, a1, a2) in enumerate(exp.effects):
                base = CANON_EFFECT_BASE + 32 * i
                for j, fv in enumerate((t, a0, a1, a2)):
                    lines.append(
                        f'(assert_return (invoke "read_u64" (i32.const {base + 8 * j})) '
                        f"(i64.const {to_s64(fv)}))"
                    )
                    checks += 1
        for j, sw in enumerate(secret_u64s):
            lines.append(
                f'(assert_return (invoke "read_u64" (i32.const {CANON_SECRET_BASE + 8 * j})) '
                f"(i64.const {to_s64(sw)}))"
            )
            checks += 1

    wast_dir = workdir / "w3c"
    wast_dir.mkdir(parents=True, exist_ok=True)
    wast_path = wast_dir / f"w3c_{prog}.wast"
    wast_path.write_text("\n".join(lines) + "\n", encoding="utf-8")

    wasm_bin = shutil.which("wasm")
    if not wasm_bin:
        raise RuntimeError("W3C `wasm` reference interpreter not found on PATH")
    wasm_resolved = str(Path(wasm_bin).resolve())
    binds = ro_bind_for_binary(wasm_resolved) + [(str(wast_dir), "/sandbox_w3c")]
    proc = run_bwrap_seccomp(
        [wasm_resolved, f"/sandbox_w3c/{wast_path.name}"],
        ro_binds=binds,
        allow_nrs=None,
        timeout=180.0,
        hostname="wrela-w3c-sandbox",
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"Sandboxed W3C wasm failed for {prog} (rc={proc.returncode}):\n"
            f"STDOUT:\n{proc.stdout.decode(errors='replace')}\n"
            f"STDERR:\n{proc.stderr.decode(errors='replace')}"
        )
    return checks


# --- Engine 4: `bwrap + seccomp-bpf + wasmtime` ---

def run_wasmtime_sandboxed_for_program(
    prog: str,
    wasm_path: Path,
    cases: Sequence[CanonCase],
    expected: Sequence[CanonExecResult],
    workdir: Path,
) -> int:
    wasmtime_bin = shutil.which("wasmtime")
    if not wasmtime_bin:
        raise RuntimeError("wasmtime not found on PATH")
    wt_resolved = str(Path(wasmtime_bin).resolve())

    wt_dir = workdir / f"wt_{prog}"
    wt_dir.mkdir(parents=True, exist_ok=True)
    local_wasm = wt_dir / f"{prog}.wasm"
    shutil.copy2(wasm_path, local_wasm)
    binds = ro_bind_for_binary(wt_resolved) + [(str(wt_dir), "/sandbox_wt")]

    checks = 0
    non_trap: List[Tuple[CanonCase, CanonExecResult]] = []
    for tc, exp in zip(cases, expected):
        if exp.status == "trap":
            cmd = (
                [wt_resolved, "run"]
                + WASMTIME_FLAGS
                + ["--invoke", "wrela_entry", f"/sandbox_wt/{prog}.wasm"]
                + [str(to_s64(a)) for a in tc.div_args]
            )
            proc = run_bwrap_seccomp(
                cmd, ro_binds=binds, allow_nrs=WASMTIME_X86_64_ALLOW, timeout=30.0
            )
            err = proc.stderr.decode(errors="replace")
            if proc.returncode == 0 or "divide by zero" not in err.lower():
                raise RuntimeError(
                    f"wasmtime expected integer divide-by-zero trap on {tc.name}, "
                    f"got rc={proc.returncode}, stderr={err}"
                )
            checks += 1
        else:
            non_trap.append((tc, exp))

    if not non_trap:
        return checks

    is_div = prog in ("guarded_div_u", "unguarded_div_u")
    secret_u64s = unpack_u64_words(SECRET_SENTINEL)
    if is_div:
        wat: List[str] = [
            "(module",
            f'  (import "app" "memory" (memory {CANON_PAGES} {CANON_PAGES}))',
            '  (import "app" "wrela_entry" (func $entry (param i64 i64 i64 i64 i64) (result i64)))',
            "  (func $assert_u64 (param i64 i64)",
            "    (if (i64.ne (local.get 0) (local.get 1)) (then (unreachable))))",
            '  (func (export "run_all") (result i64)',
        ]
        for tc, exp in non_trap:
            args_wat = " ".join(f"(i64.const {to_s64(a)})" for a in tc.div_args)
            wat.append(
                f"    (call $assert_u64 (call $entry {args_wat}) (i64.const {to_s64(exp.div_ret_u64)}))"
            )
            checks += 1
        wat += [f"    (i64.const {checks})", "  )", ")"]
    else:
        wat = [
            "(module",
            f'  (import "app" "memory" (memory {CANON_PAGES} {CANON_PAGES}))',
            '  (import "app" "handle_frame" (func $hf (param i32 i32) (result i32)))',
            "  (func $assert_i32 (param i32 i32)",
            "    (if (i32.ne (local.get 0) (local.get 1)) (then (unreachable))))",
            "  (func $assert_u64 (param i64 i64)",
            "    (if (i64.ne (local.get 0) (local.get 1)) (then (unreachable))))",
            '  (func (export "run_all") (result i64)',
        ]
        for j, sw in enumerate(secret_u64s):
            wat.append(f"    (i64.store (i32.const {CANON_SECRET_BASE + 8 * j}) (i64.const {to_s64(sw)}))")
        for tc, exp in non_trap:
            for i, w in enumerate(tc.state_words):
                wat.append(f"    (i64.store (i32.const {CANON_STATE_BASE + 8 * i}) (i64.const {to_s64(w)}))")
            for i, w in enumerate(tc.input_words):
                wat.append(f"    (i64.store (i32.const {CANON_INPUT_BASE + 8 * i}) (i64.const {to_s64(w)}))")
            wat.append(
                f"    (call $assert_i32 (call $hf (i32.const {tc.mode}) (i32.const {tc.in_len})) "
                f"(i32.const {exp.ret_i32}))"
            )
            checks += 1
            if exp.ret_i32 >= 0 and (exp.ret_i32 & 0xFFFFFF) == 8:
                wat.append(
                    f"    (call $assert_u64 (i64.load (i32.const {CANON_OUTPUT_BASE})) "
                    f"(i64.const {to_s64(exp.reply_u64)}))"
                )
                checks += 1
            for i, w in enumerate(exp.state_words):
                wat.append(
                    f"    (call $assert_u64 (i64.load (i32.const {CANON_STATE_BASE + 8 * i})) "
                    f"(i64.const {to_s64(w)}))"
                )
                checks += 1
            for i, (t, a0, a1, a2) in enumerate(exp.effects):
                base = CANON_EFFECT_BASE + 32 * i
                for j, fv in enumerate((t, a0, a1, a2)):
                    wat.append(
                        f"    (call $assert_u64 (i64.load (i32.const {base + 8 * j})) "
                        f"(i64.const {to_s64(fv)}))"
                    )
                    checks += 1
        for j, sw in enumerate(secret_u64s):
            wat.append(
                f"    (call $assert_u64 (i64.load (i32.const {CANON_SECRET_BASE + 8 * j})) "
                f"(i64.const {to_s64(sw)}))"
            )
            checks += 1
        wat += [f"    (i64.const {checks})", "  )", ")"]

    harness_path = wt_dir / f"harness_{prog}.wat"
    harness_path.write_text("\n".join(wat) + "\n", encoding="utf-8")

    cmd = (
        [wt_resolved, "run"]
        + WASMTIME_FLAGS
        + [
            "--preload",
            f"app=/sandbox_wt/{prog}.wasm",
            "--invoke",
            "run_all",
            f"/sandbox_wt/{harness_path.name}",
        ]
    )
    proc = run_bwrap_seccomp(
        cmd, ro_binds=binds, allow_nrs=WASMTIME_X86_64_ALLOW, timeout=120.0
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"Sandboxed wasmtime (bwrap+seccomp) failed for {prog} (rc={proc.returncode}):\n"
            f"STDOUT:\n{proc.stdout.decode(errors='replace')}\n"
            f"STDERR:\n{proc.stderr.decode(errors='replace')}"
        )
    out_lines = [ln.strip() for ln in proc.stdout.decode().splitlines() if ln.strip()]
    got_checks = int(out_lines[-1])
    assert got_checks == checks, f"wasmtime check count mismatch: {got_checks} vs {checks}"
    return checks


# ---------------------------------------------------------------------------
# Step 4 & 6: Live 6-Kernel Prooflib, Admissions, Coexistence, & Negative Gates
# ---------------------------------------------------------------------------

def run_live_cas_admission_and_execution(
    repo_root: Path,
    wrela_bin: Path,
    wrela_admit_bin: Path,
    runner_bin: Path,
    wasm_bins: Dict[str, bytes],
    tmpdir: Path,
    jobs: int,
) -> Dict[str, Any]:
    cas_dir = tmpdir / "cas"
    bins_dir = tmpdir / "bins"
    bins_dir.mkdir(parents=True, exist_ok=True)
    exec_dir = tmpdir / "exec"
    exec_dir.mkdir(parents=True, exist_ok=True)
    qemu_dir = tmpdir / "qemu"
    qemu_dir.mkdir(parents=True, exist_ok=True)

    # Write extracted .wasm binaries for admission
    extracted_paths: Dict[str, Path] = {}
    for name, bs in wasm_bins.items():
        p = bins_dir / f"{name}.wasm"
        p.write_bytes(bs)
        extracted_paths[name] = p

    # Also extract canonical RV64 seats_bitset & seats_sorted_set binaries via ir_compiler
    # (reusing WrelaIR & WrelaIRSpecLib oleans already compiled in tmpdir/oleans!)
    olean_dir = tmpdir / "oleans"
    compile_lean_module(repo_root, IR_DIR / "WrelaIRToRv64.lean", olean_dir / "WrelaIRToRv64.olean", [olean_dir])
    rv64_ext_dir = tmpdir / "rv64_extract"
    rv64_ext_dir.mkdir(parents=True, exist_ok=True)
    rv64_extracted = ir_compiler.extract_from_lean(repo_root, olean_dir, rv64_ext_dir)
    rv64_canon = {p["name"]: p for p in rv64_extracted["canonical_programs"]}
    rv64_sb_info = rv64_canon["seats_bitset"]
    rv64_ss_info = rv64_canon["seats_sorted_set"]
    rv64_sb_bin = bins_dir / "rv64_seats_bitset.bin"
    rv64_sb_bin.write_bytes(b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in rv64_sb_info["words"]))
    rv64_sb_cost = rv64_sb_info["cost_csv"]
    rv64_ss_prog = ir_compiler.CompiledProgram(
        name="canon_seats_sorted_set",
        mode="machine",
        out_words=1,
        max_effects=0,
        words=list(rv64_ss_info["words"]),
        cost_bound={},
        abi="canonical",
    )

    # 1. Live 6/6 sandboxed prooflib DAG: WrelaIR -> WrelaIRSpecLib -> WrelaIRToRv64
    prooflib_steps: List[Dict[str, Any]] = []
    prev_record_digest: Optional[str] = None
    for mod_name, src_path in [
        ("WrelaIR", IR_DIR / "WrelaIR.lean"),
        ("WrelaIRSpecLib", IR_DIR / "WrelaIRSpecLib.lean"),
        ("WrelaIRToRv64", IR_DIR / "WrelaIRToRv64.lean"),
    ]:
        cmd = [
            str(wrela_admit_bin),
            "install-prooflib",
            "--root", str(repo_root),
            "--cas", str(cas_dir),
            "--name", mod_name,
            "--source", str(src_path),
            "--json",
        ]
        if prev_record_digest is not None:
            cmd += ["--append", "--expected-parent-record", prev_record_digest]
        res, dt = _run_json_cmd(
            cmd,
            repo_root,
            f"install-prooflib {mod_name}",
            timeout=360.0,
        )
        v = res["verdict"]
        assert v["kernels_ok"] == 6 and v["kernels_total"] == 6, f"prooflib 6/6 failed for {mod_name}: {res}"
        assert v["sandboxed"] is True, f"prooflib not sandboxed for {mod_name}: {res}"
        prev_record_digest = res["install_record_digest"]
        prooflib_steps.append(
            {
                "module": mod_name,
                "receipt_id": res["receipt_id"],
                "install_record_digest": res["install_record_digest"],
                "target_modules": res.get("target_modules", []),
                "kernels_ok": v["kernels_ok"],
                "sandboxed": v["sandboxed"],
                "seconds": dt,
            }
        )

    # 2. Admit RV64 seats_bitset BEFORE publishing WrelaIRToWasm (confirms RV64 target_modules == []
    #    and seeds .cas/heads/candidates/<seats_bid> for cross-ISA coexistence!)
    rv64_seats_res, rv64_seats_dt = _run_json_cmd(
        [
            str(wrela_bin),
            "admit",
            "--spec", str(repo_root / "cas_seed/ir/fixtures/seats/spec.wrela"),
            "--bin", str(rv64_sb_bin),
            "--cost", rv64_sb_cost,
            "--solution-lean", str(repo_root / "cas_seed/ir/fixtures/seats_bitset/Solution.lean"),
            "--promote",
            "--cas", str(cas_dir),
            "--root", str(repo_root),
            "--json",
        ],
        repo_root,
        "wrela admit rv64im seats_bitset (for cross-ISA coexistence)",
        timeout=300.0,
    )
    assert rv64_seats_res["verdict"]["kernels_ok"] == 6 and rv64_seats_res["verdict"]["sandboxed"] is True
    assert rv64_seats_res["isa_profile"] == "rv64im"
    assert rv64_seats_res["target_modules"] == [], f"RV64 must not pull Wasm target cone: {rv64_seats_res['target_modules']}"
    assert rv64_seats_res["behavior_id"] == EXPECTED_BEHAVIOR_IDS["seats_bitset"]

    # 3. Publish WrelaIRToWasm to `.cas/heads/prooflib` (real 6/6 sandboxed)
    wasm_pl_res, wasm_pl_dt = _run_json_cmd(
        [
            str(wrela_admit_bin),
            "install-prooflib",
            "--root", str(repo_root),
            "--cas", str(cas_dir),
            "--name", "WrelaIRToWasm",
            "--source", str(WASM_DIR / "WrelaIRToWasm.lean"),
            "--append",
            "--expected-parent-record", prev_record_digest,
            "--json",
        ],
        repo_root,
        "install-prooflib WrelaIRToWasm",
        timeout=420.0,
    )
    wv = wasm_pl_res["verdict"]
    assert wv["kernels_ok"] == 6 and wv["kernels_total"] == 6
    assert wv["sandboxed"] is True
    assert sorted(wasm_pl_res.get("target_modules", [])) == sorted(EXPECTED_WASM_TARGET_MODULES), (
        f"unexpected WrelaIRToWasm target_modules: {wasm_pl_res.get('target_modules')}"
    )
    prooflib_steps.append(
        {
            "module": "WrelaIRToWasm",
            "receipt_id": wasm_pl_res["receipt_id"],
            "install_record_digest": wasm_pl_res["install_record_digest"],
            "target_modules": wasm_pl_res.get("target_modules", []),
            "kernels_ok": wv["kernels_ok"],
            "sandboxed": wv["sandboxed"],
            "seconds": wasm_pl_dt,
        }
    )

    # 4. Live 6/6 sandboxed `wrela admit --target wasm_int` for ALL 4 IR-compiled Wasm apps
    def _admit_wasm_app(fx: Dict[str, Any]) -> Dict[str, Any]:
        app = fx["name"]
        res, dt = _run_json_cmd(
            [
                str(wrela_bin),
                "admit",
                "--spec", str(repo_root / fx["spec"]),
                "--bin", str(extracted_paths[app]),
                "--target", "wasm_int",
                "--cost", fx["cost"],
                "--challenge-lean", str(repo_root / fx["challenge"]),
                "--solution-lean", str(repo_root / fx["solution"]),
                "--promote",
                "--cas", str(cas_dir),
                "--root", str(repo_root),
                "--json",
            ],
            repo_root,
            f"wrela admit --target wasm_int {app}",
            timeout=360.0,
        )
        v = res["verdict"]
        assert v["kernels_ok"] == 6 and v["kernels_total"] == 6, f"6/6 failed for {app}: {res}"
        assert v["sandboxed"] is True, f"not sandboxed for {app}: {res}"
        assert res["isa_profile"] == "wasm_int", f"unexpected isa_profile: {res}"
        assert res["artifact_format"] == "wasm_module_bytes"
        assert res["memory_mode"] == "private"
        assert res["behavior_id"] == EXPECTED_BEHAVIOR_IDS[app], (
            f"BehaviorId mismatch for {app}: got {res['behavior_id']}, expected {EXPECTED_BEHAVIOR_IDS[app]}"
        )
        assert res["target_id"] != rv64_seats_res["target_id"], "wasm_int TargetId must differ from rv64im TargetId"
        assert res["target_cone_id"], f"empty target_cone_id for {app}"
        assert sorted(res["target_modules"]) == sorted(EXPECTED_WASM_TARGET_MODULES), (
            f"unexpected target_modules for {app}: {res['target_modules']}"
        )
        expected_sha = sha256_bytes(wasm_bins[app])
        assert res["artifact_sha256"] == expected_sha
        return {
            "name": app,
            "behavior_id": res["behavior_id"],
            "receipt_id": res["receipt_id"],
            "artifact_sha256": res["artifact_sha256"],
            "artifact_bytes": len(wasm_bins[app]),
            "target_id": res["target_id"],
            "target_cone_id": res["target_cone_id"],
            "target_modules": res["target_modules"],
            "core_kernel_id": res["core_kernel_id"],
            "kernels_ok": v["kernels_ok"],
            "kernels_total": v["kernels_total"],
            "sandboxed": v["sandboxed"],
            "seconds": dt,
        }

    fx_by_name = {fx["name"]: fx for fx in WASM_APP_FIXTURES}
    wasm_admissions: Dict[str, Dict[str, Any]] = {}

    def _admit_wasm_seats_pair() -> List[Dict[str, Any]]:
        r_sorted = _admit_wasm_app(fx_by_name["seats_sorted_set"])
        r_bitset = _admit_wasm_app(fx_by_name["seats_bitset"])
        return [r_sorted, r_bitset]

    t_admit0 = time.monotonic()
    if jobs >= 2:
        with ThreadPoolExecutor(max_workers=min(jobs, 3)) as pool:
            f_arg = pool.submit(_admit_wasm_app, fx_by_name["search_argmin"])
            f_led = pool.submit(_admit_wasm_app, fx_by_name["funded_ledger"])
            f_seats = pool.submit(_admit_wasm_seats_pair)
            for item in (f_arg.result(), f_led.result(), *f_seats.result()):
                wasm_admissions[item["name"]] = item
    else:
        for fx in WASM_APP_FIXTURES:
            item = _admit_wasm_app(fx)
            wasm_admissions[item["name"]] = item
    wasm_admit_wall_seconds = round(time.monotonic() - t_admit0, 3)

    # 5. Verify Cross-ISA & Dual-Repr Coexistence in `.cas/heads/candidates/<seats_bid>`
    seats_bid = EXPECTED_BEHAVIOR_IDS["seats_bitset"]
    w_sb = wasm_admissions["seats_bitset"]
    w_ss = wasm_admissions["seats_sorted_set"]
    assert w_sb["behavior_id"] == w_ss["behavior_id"] == rv64_seats_res["behavior_id"] == seats_bid
    assert len({w_sb["receipt_id"], w_ss["receipt_id"], rv64_seats_res["receipt_id"]}) == 3
    assert len({w_sb["artifact_sha256"], w_ss["artifact_sha256"], rv64_seats_res["artifact_sha256"]}) == 3

    cand_idx, _ = _run_json_cmd(
        [str(wrela_bin), "inspect", f"candidates/{seats_bid}", "--cas", str(cas_dir), "--json"],
        repo_root,
        "wrela inspect candidates/<seats_bid>",
    )
    cand_raw = json.dumps(cand_idx)
    for rid in (rv64_seats_res["receipt_id"], w_ss["receipt_id"], w_sb["receipt_id"]):
        assert rid in cand_raw, f"receipt {rid} missing from candidates/{seats_bid}"

    sel_wasm, _ = _run_json_cmd(
        [
            str(wrela_bin), "select",
            "--behavior", seats_bid,
            "--target", "wasm_int",
            "--cas", str(cas_dir),
            "--root", str(repo_root),
            "--json",
        ],
        repo_root,
        "wrela select seats --target wasm_int",
    )
    sel_rv64, _ = _run_json_cmd(
        [
            str(wrela_bin), "select",
            "--behavior", seats_bid,
            "--target", "rv64im",
            "--cas", str(cas_dir),
            "--root", str(repo_root),
            "--json",
        ],
        repo_root,
        "wrela select seats --target rv64im",
    )
    sel_wasm_s = json.dumps(sel_wasm)
    sel_rv64_s = json.dumps(sel_rv64)
    assert (w_sb["receipt_id"] in sel_wasm_s or w_ss["receipt_id"] in sel_wasm_s), (
        f"select --target wasm_int did not return a Wasm seats receipt: {sel_wasm}"
    )
    assert rv64_seats_res["receipt_id"] in sel_rv64_s, (
        f"select --target rv64im did not return RV64 seats receipt: {sel_rv64}"
    )

    # 6. Execute EXACT admitted `.cas/objects/<artifact_sha256>` `.wasm` bytes across ALL 4 engines!
    admitted_wasm_paths: Dict[str, Path] = {
        "guarded_div_u": extracted_paths["guarded_div_u"],
        "unguarded_div_u": extracted_paths["unguarded_div_u"],
    }
    admitted_wasm_bytes: Dict[str, bytes] = {
        "guarded_div_u": wasm_bins["guarded_div_u"],
        "unguarded_div_u": wasm_bins["unguarded_div_u"],
    }
    for app, info in wasm_admissions.items():
        obj_p = cas_dir / "objects" / info["artifact_sha256"]
        assert obj_p.is_file(), f"admitted object missing: {obj_p}"
        obj_bs = obj_p.read_bytes()
        assert sha256_bytes(obj_bs) == info["artifact_sha256"]
        admitted_wasm_paths[app] = obj_p
        admitted_wasm_bytes[app] = obj_bs

    fuel_bounds = {fx["name"]: fx["fuel"] for fx in WASM_APP_FIXTURES}
    fuel_bounds["guarded_div_u"] = 1024
    fuel_bounds["unguarded_div_u"] = 1024

    ops81 = build_seats_81_ops()
    all_cases: List[CanonCase] = (
        build_stateless_cases()
        + build_seats_cases_for_prog("seats_bitset", ops81)
        + build_seats_cases_for_prog("seats_sorted_set", ops81)
    )

    t_lean0 = time.monotonic()
    lean_workers = min(16, max(8, jobs * 4))
    print(f"[verify_wasm_suite] running Lean wasm_diff_runner ({len(all_cases)} vectors, {lean_workers} workers)...", file=sys.stderr, flush=True)
    lean_res = run_lean_cases(runner_bin, admitted_wasm_paths, fuel_bounds, all_cases, workers=lean_workers)
    lean_s = round(time.monotonic() - t_lean0, 3)
    print(f"[verify_wasm_suite] Lean wasm_diff_runner done in {lean_s}s", file=sys.stderr, flush=True)

    t_node0 = time.monotonic()
    node_res = run_node_sandboxed_cases(admitted_wasm_paths, all_cases, exec_dir)
    node_s = round(time.monotonic() - t_node0, 3)

    # Assert Lean == Node == Oracle for EVERY vector AND secret preservation
    discrepancies = 0
    for tc, lr, nr in zip(all_cases, lean_res, node_res):
        if lr.normalized() != nr.normalized():
            discrepancies += 1
            raise AssertionError(f"Lean vs Node discrepancy on {tc.name}: lean={lr}, node={nr}")
        if tc.expect_trap:
            assert lr.status == "trap", f"expected trap on {tc.name}, got {lr}"
        else:
            assert lr.status == "ok", f"unexpected trap on {tc.name}: {lr}"
            assert lr.secret_preserved, f"secret region modified on {tc.name}"
            if tc.kind == "div":
                assert lr.div_ret_u64 == tc.expected_div_ret
            else:
                assert lr.ret_i32 == tc.expected_ret_i32, f"{tc.name}: ret {lr.ret_i32} != {tc.expected_ret_i32}"
                assert lr.reply_u64 == tc.expected_reply, f"{tc.name}: reply {lr.reply_u64} != {tc.expected_reply}"
                assert lr.state_words == tc.expected_state, f"{tc.name}: state {lr.state_words} != {tc.expected_state}"
                assert lr.effects == tc.expected_effects, f"{tc.name}: effs {lr.effects} != {tc.expected_effects}"

    # Group cases by program for W3C wasm and wasmtime
    cases_by_prog: Dict[str, Tuple[List[CanonCase], List[CanonExecResult]]] = {}
    for tc, lr in zip(all_cases, lean_res):
        cases_by_prog.setdefault(tc.prog, ([], []))
        cases_by_prog[tc.prog][0].append(tc)
        cases_by_prog[tc.prog][1].append(lr)

    t_w3c0 = time.monotonic()
    w3c_checks = 0
    for prog, (p_cases, p_exp) in cases_by_prog.items():
        w3c_checks += run_w3c_sandboxed_for_program(
            prog, admitted_wasm_bytes[prog], p_cases, p_exp, exec_dir
        )
    w3c_s = round(time.monotonic() - t_w3c0, 3)

    t_wt0 = time.monotonic()
    wt_checks = 0
    for prog, (p_cases, p_exp) in cases_by_prog.items():
        wt_checks += run_wasmtime_sandboxed_for_program(
            prog, admitted_wasm_paths[prog], p_cases, p_exp, exec_dir
        )
    wt_s = round(time.monotonic() - t_wt0, 3)

    # 7. 81-Step Cross-ISA Parity: Wasm (from .cas/objects/) == RV64IM (from .cas/objects/ via live bwrap+seccomp+qemu-riscv64)
    rv64_sb_cas_path = cas_dir / "objects" / rv64_seats_res["artifact_sha256"]
    assert rv64_sb_cas_path.is_file()
    rv64_sb_cas_words = ir_compiler.words_from_bin_bytes(rv64_sb_cas_path.read_bytes())
    rv64_sb_prog = ir_compiler.CompiledProgram(
        name="canon_seats_bitset",
        mode="machine",
        out_words=1,
        max_effects=0,
        words=rv64_sb_cas_words,
        cost_bound={},
        abi="canonical",
    )
    t_qemu0 = time.monotonic()
    st_rv_sb = [0]
    st_rv_ss = [0]
    wasm_sb_res = cases_by_prog["seats_bitset"][1]
    wasm_ss_res = cases_by_prog["seats_sorted_set"][1]
    for step_idx, ((op, arg), w_sb_r, w_ss_r) in enumerate(zip(ops81, wasm_sb_res, wasm_ss_res)):
        args4 = (0, 0, 0, 0) if op == "reserve" else (1, arg, 0, 0)
        q_sb = ir_compiler.run_rv64im_qemu(rv64_sb_prog, st_rv_sb, args4, qemu_dir)
        q_ss = ir_compiler.run_rv64im_qemu(rv64_ss_prog, st_rv_ss, args4, qemu_dir)
        st_rv_sb = list(q_sb.out_words)
        st_rv_ss = list(q_ss.out_words)
        # Canonical RV64 x10=0 means accept (Wasm ret_i32=8); RV64 x10=1 means reject (Wasm ret_i32=-1)
        rv_sb_acc = q_sb.x10 == 0
        rv_ss_acc = q_ss.x10 == 0
        w_sb_acc = w_sb_r.ret_i32 == 8
        w_ss_acc = w_ss_r.ret_i32 == 8
        assert rv_sb_acc == rv_ss_acc == w_sb_acc == w_ss_acc, (
            f"81-step cross-ISA accept mismatch at step {step_idx}"
        )
        if rv_sb_acc:
            assert q_sb.x11 == q_ss.x11 == w_sb_r.reply_u64 == w_ss_r.reply_u64, (
                f"81-step cross-ISA reply mismatch at step {step_idx}"
            )
        assert q_sb.out_words[0] == q_ss.out_words[0] == w_sb_r.state_words[0] == w_ss_r.state_words[0], (
            f"81-step cross-ISA mask mismatch at step {step_idx}"
        )
    qemu_s = round(time.monotonic() - t_qemu0, 3)

    # 8. 4 Live Negative Rejections against `wrela admit --target wasm_int` (verifying rejection reason & 0 CAS leaks!)
    neg_dir = tmpdir / "neg_bins"
    neg_dir.mkdir(parents=True, exist_ok=True)
    negative_results: List[Dict[str, Any]] = []

    # Neg 1: wrong tie (replace i64.lt_u [0x54] with i64.le_u [0x56] inside search_argmin.wasm)
    wrong_tie_bs = bytearray(wasm_bins["search_argmin"])
    idx_lt = wrong_tie_bs.rfind(b"\x54\xad\x21\x0c")
    assert idx_lt >= 0, "expected i64.lt_u compare opcode in search_argmin.wasm"
    wrong_tie_bs[idx_lt] = 0x56  # i64.le_u -> breaks ties to latest instead of earliest!
    wrong_tie_path = neg_dir / "wrong_tie_search_argmin.wasm"
    wrong_tie_path.write_bytes(bytes(wrong_tie_bs))

    # Neg 2: shifted frame (corrupt state-base LEB offset in funded_ledger.wasm)
    shifted_bs = bytearray(wasm_bins["funded_ledger"])
    idx_st = shifted_bs.find(b"\x29\x03\x80\x20")  # i64.load offset=0x1000 (CANON_STATE_BASE)
    assert idx_st >= 0, "expected CANON_STATE_BASE load in funded_ledger.wasm"
    shifted_bs[idx_st + 2] = 0x88  # shift state base by +8 bytes
    shifted_path = neg_dir / "shifted_frame_funded_ledger.wasm"
    shifted_path.write_bytes(bytes(shifted_bs))

    # Neg 3: omitted divisor guard (submit unguarded_div_u.wasm against search_argmin canonical spec)
    omitted_div_path = extracted_paths["unguarded_div_u"]

    # Neg 4: unauthorized release (corrupt seats_bitset.wasm release path)
    unauth_bs = bytearray(wasm_bins["seats_bitset"])
    idx_rel = unauth_bs.find(b"\x42\x7f\x21\x0e")  # i64.const -1; local.set 14 in release branch
    assert idx_rel >= 0, "expected release branch in seats_bitset.wasm"
    unauth_bs[idx_rel + 1] = 0x00  # corrupt mask constant -> clears all seats!
    unauth_path = neg_dir / "unauthorized_release_seats.wasm"
    unauth_path.write_bytes(bytes(unauth_bs))

    neg_specs = [
        ("wrong_tie", wrong_tie_path, fx_by_name["search_argmin"]),
        ("shifted_frame", shifted_path, fx_by_name["funded_ledger"]),
        ("omitted_div_guard", omitted_div_path, fx_by_name["search_argmin"]),
        ("unauthorized_release", unauth_path, fx_by_name["seats_bitset"]),
    ]
    cli_error_markers = (
        "usage:",
        "unknown flag",
        "no such file",
        "unexpected argument",
        "unexpected token",
    )
    proof_rejection_markers = (
        "expecteddigest",
        "candidate_bytes_exact",
        "does not match exact --bin",
        "comparator",
        "proof",
    )
    for neg_name, neg_bin, fx in neg_specs:
        snap_before = _snapshot_cas(cas_dir)
        t_n0 = time.monotonic()
        p_neg = subprocess.run(
            [
                str(wrela_bin),
                "admit",
                "--spec", str(repo_root / fx["spec"]),
                "--bin", str(neg_bin),
                "--target", "wasm_int",
                "--cost", fx["cost"],
                "--challenge-lean", str(repo_root / fx["challenge"]),
                "--solution-lean", str(repo_root / fx["solution"]),
                "--cas", str(cas_dir),
                "--root", str(repo_root),
                "--json",
            ],
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            timeout=120.0,
            check=False,
        )
        dt_neg = round(time.monotonic() - t_n0, 3)
        combined = f"{p_neg.stderr}\n{p_neg.stdout}"
        combined_lower = combined.lower()
        assert p_neg.returncode != 0, f"NEGATIVE GATE FAILED: {neg_name} was unexpectedly admitted!"
        assert p_neg.returncode != 2, (
            f"NEGATIVE GATE FAILED: {neg_name} failed with CLI/usage exit code 2!\n{combined[:600]}"
        )
        matched_cli = [m for m in cli_error_markers if m in combined_lower]
        assert not matched_cli, (
            f"NEGATIVE GATE FAILED: {neg_name} hit generic CLI/usage/IO failure ({matched_cli})!\n"
            f"{combined[:600]}"
        )
        matched_marker = next((m for m in proof_rejection_markers if m in combined_lower), None)
        assert matched_marker is not None, (
            f"NEGATIVE GATE FAILED: {neg_name} rejected without genuine comparator/digest/proof "
            f"diagnostic (rc={p_neg.returncode})!\n{combined[:600]}"
        )
        idx = combined_lower.find(matched_marker)
        matched_diagnostic = combined[idx : idx + len(matched_marker)]
        snap_after = _snapshot_cas(cas_dir)
        assert snap_after == snap_before, f"CAS LEAK after {neg_name} rejection!"
        reason = next(
            (ln.strip() for ln in combined.splitlines() if matched_marker in ln.lower()),
            (p_neg.stderr.strip() or p_neg.stdout.strip()).splitlines()[0],
        )[:240]
        negative_results.append(
            {
                "case": neg_name,
                "rejected": True,
                "exit_code": p_neg.returncode,
                "matched_diagnostic": matched_diagnostic,
                "reason": reason,
                "cas_leaks": 0,
                "seconds": dt_neg,
            }
        )

    return {
        "prooflib_install": {
            "modules": prooflib_steps,
            "total_seconds": round(sum(s["seconds"] for s in prooflib_steps), 3),
        },
        "rv64_coexistence_seed": {
            "name": "seats_bitset",
            "behavior_id": rv64_seats_res["behavior_id"],
            "receipt_id": rv64_seats_res["receipt_id"],
            "artifact_sha256": rv64_seats_res["artifact_sha256"],
            "target_id": rv64_seats_res["target_id"],
            "target_modules": rv64_seats_res["target_modules"],
            "seconds": rv64_seats_dt,
        },
        "wasm_admissions": wasm_admissions,
        "wasm_admit_wall_seconds": wasm_admit_wall_seconds,
        "cross_isa_coexistence": {
            "shared_seats_behavior_id": seats_bid,
            "all_3_receipts_in_candidates_index": True,
            "select_target_wasm_int_ok": True,
            "select_target_rv64im_ok": True,
        },
        "four_engine_execution": {
            "total_vectors": len(all_cases),
            "total_engine_executions": len(all_cases) * 4,
            "discrepancies": discrepancies,
            "w3c_assertions": w3c_checks,
            "wasmtime_assertions": wt_checks,
            "cross_isa_seats_parity_steps": len(ops81),
            "timings_seconds": {
                "lean_wasm_diff_runner": lean_s,
                "node_bwrap_seccomp": node_s,
                "w3c_wasm_bwrap": w3c_s,
                "wasmtime_bwrap_seccomp": wt_s,
                "qemu_riscv64_81step_parity": qemu_s,
            },
        },
        "negative_rejections": negative_results,
    }


def compute_reuse_metrics() -> Dict[str, Any]:
    ir_loc = len((IR_DIR / "WrelaIR.lean").read_text(encoding="utf-8").splitlines())
    spec_loc = len((IR_DIR / "WrelaIRSpecLib.lean").read_text(encoding="utf-8").splitlines())
    wasm_loc = len((WASM_DIR / "WrelaIRToWasm.lean").read_text(encoding="utf-8").splitlines())
    rv64_loc = len((IR_DIR / "WrelaIRToRv64.lean").read_text(encoding="utf-8").splitlines())
    fixture_loc = {
        fx["name"]: len((REPO_ROOT / fx["solution"]).read_text(encoding="utf-8").splitlines())
        for fx in WASM_APP_FIXTURES
    }
    return {
        "shared_unchanged": {
            "WrelaIR_sha256": sha256_file(IR_DIR / "WrelaIR.lean"),
            "WrelaIRSpecLib_sha256": sha256_file(IR_DIR / "WrelaIRSpecLib.lean"),
            "WrelaIR_loc": ir_loc,
            "WrelaIRSpecLib_loc": spec_loc,
            "total_shared_loc": ir_loc + spec_loc,
            "shared_reused_pct": 100.0,
        },
        "wasm_lowering_loc": wasm_loc,
        "wasm_fixture_solution_loc": fixture_loc,
        "wasm_fixture_total_loc": sum(fixture_loc.values()),
        "rv64_lowering_reference_loc": rv64_loc,
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="WrelaIR -> Wasm Formal, Live 6-Kernel Admission, and 4-Engine Parity Gate"
    )
    parser.add_argument("--wrela", type=Path, default=DEFAULT_WRELA)
    parser.add_argument("--wrela-admit", type=Path, default=DEFAULT_WRELA_ADMIT)
    parser.add_argument("--runner", type=Path, default=DEFAULT_RUNNER)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--json", action="store_true", help="Print JSON summary")
    parser.add_argument("--json-out", type=Path, default=None, help="Write JSON summary to file")
    args = parser.parse_args()

    t_start = time.monotonic()

    # Step 1: Unchanged shared IR digests, target independence, & formal hygiene
    ir_sha = sha256_file(IR_DIR / "WrelaIR.lean")
    spec_sha = sha256_file(IR_DIR / "WrelaIRSpecLib.lean")
    assert ir_sha == EXPECTED_WRELA_IR_SHA256, (
        f"WrelaIR.lean SHA-256 mismatch: {ir_sha} != {EXPECTED_WRELA_IR_SHA256}"
    )
    assert spec_sha == EXPECTED_WRELA_IR_SPECLIB_SHA256, (
        f"WrelaIRSpecLib.lean SHA-256 mismatch: {spec_sha} != {EXPECTED_WRELA_IR_SPECLIB_SHA256}"
    )
    check_target_independence(IR_DIR / "WrelaIR.lean")
    check_target_independence(IR_DIR / "WrelaIRSpecLib.lean")

    hygiene_paths = [
        IR_DIR / "WrelaIR.lean",
        IR_DIR / "WrelaIRSpecLib.lean",
        WASM_DIR / "WrelaIRToWasm.lean",
    ] + [REPO_ROOT / fx["solution"] for fx in WASM_APP_FIXTURES]
    for p in hygiene_paths:
        check_formal_hygiene(p)

    assert args.runner.is_file(), f"missing wasm_diff_runner at {args.runner}; build it with `lake build wasm_diff_runner`"
    assert args.wrela.is_file(), f"missing wrela binary at {args.wrela}; build release binaries first"
    assert args.wrela_admit.is_file(), f"missing wrela-admit binary at {args.wrela_admit}; build release binaries first"

    tool_versions = {
        "w3c_wasm": get_tool_version(["wasm", "-v"]),
        "wasmtime": get_tool_version(["wasmtime", "--version"]),
        "node": get_tool_version(["node", "--version"]),
        "qemu_riscv64": get_tool_version(["qemu-riscv64", "--version"]),
    }

    print("[verify_wasm_suite] Step 1-3: compiling & auditing 7 Lean modules + extracting .wasm...", file=sys.stderr, flush=True)
    with tempfile.TemporaryDirectory(prefix="wrela_ir_wasm_gate_") as td:
        tmpdir = Path(td)
        compile_timings, audit_modules, wasm_bins = compile_audit_and_extract(REPO_ROOT, tmpdir)
        print(f"[verify_wasm_suite] Step 1-3 done ({sum(compile_timings.values()):.1f}s); starting live 6-kernel CAS admissions...", file=sys.stderr, flush=True)
        live_report = run_live_cas_admission_and_execution(
            REPO_ROOT,
            args.wrela.resolve(),
            args.wrela_admit.resolve(),
            args.runner.resolve(),
            wasm_bins,
            tmpdir,
            max(1, args.jobs),
        )

    reuse = compute_reuse_metrics()
    total_s = round(time.monotonic() - t_start, 3)

    report: Dict[str, Any] = {
        "status": "PASS",
        "total_seconds": total_s,
        "tool_versions": tool_versions,
        "shared_ir_digests": {
            "WrelaIR.lean": ir_sha,
            "WrelaIRSpecLib.lean": spec_sha,
            "byte_for_byte_unchanged": True,
        },
        "compile_timings_seconds": compile_timings,
        "dynamic_axiom_audit": audit_modules,
        "wasm_binary_sizes_bytes": {k: len(v) for k, v in sorted(wasm_bins.items())},
        "proof_reuse": reuse,
        "live_admission_and_execution": live_report,
    }

    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    if args.json:
        print(json.dumps(report, indent=2))
    else:
        print("=== WrelaIR -> Wasm Verification Suite: PASS ===")
        print(f"Shared WrelaIR.lean        SHA-256: {ir_sha} (UNCHANGED, {reuse['shared_unchanged']['WrelaIR_loc']} LOC)")
        print(f"Shared WrelaIRSpecLib.lean SHA-256: {spec_sha} (UNCHANGED, {reuse['shared_unchanged']['WrelaIRSpecLib_loc']} LOC)")
        print(f"WrelaIRToWasm.lean         LOC:     {reuse['wasm_lowering_loc']} (fixtures: {reuse['wasm_fixture_total_loc']} LOC)")
        print("Live 6/6 Sandboxed wasm_int Admissions:")
        for app in ("search_argmin", "funded_ledger", "seats_bitset", "seats_sorted_set"):
            a = live_report["wasm_admissions"][app]
            print(
                f"  - {app:17s} | size={a['artifact_bytes']:4d}B | "
                f"behavior={a['behavior_id'][:16]}... | receipt={a['receipt_id'][:16]}... | "
                f"kernels={a['kernels_ok']}/{a['kernels_total']} | {a['seconds']}s"
            )
        fe = live_report["four_engine_execution"]
        print(
            f"4-Engine Parity: {fe['total_vectors']} vectors x 4 engines = "
            f"{fe['total_engine_executions']} executions, {fe['discrepancies']} discrepancies, "
            f"{fe['cross_isa_seats_parity_steps']}-step cross-ISA QEMU parity OK"
        )
        print(f"4-Engine Timings: {fe['timings_seconds']}")
        print(
            f"Live Negative Rejections: {len(live_report['negative_rejections'])}/4 rejected, "
            f"0 CAS leaks"
        )
        print(f"Total Gate Time: {total_s}s")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
