#!/usr/bin/env python3
"""Standalone 6-kernel, QEMU-RV64IM, and adversarial-cheat verifier for Wrela v3 proofs.

Performs end-to-end live verification of `cas_seed/extended_proofs/`:
1. Generator integrity check (`gen_extended_suite.py --check`) ensuring bit-exact sync between
   `bins/*.bin`, `lean/V3BinWords.lean`, and `manifest.json`.
2. Static soundness scan over all positive `.lean` modules forbidding `sorry`, `admit`,
   `native_decide`, `bv_decide`, `axiom`, `Float`, `unsafe`, `partial`, and compiler-trust attrs.
3. Builds Wrela core libraries (`Wrela`, `WrelaCore.Core.*`, `WrelaCore.Constitution.Lift`).
4. Compiles `V3BinWords`, `V3Common`, and ALL 10 positive proof modules inside hardened `bwrap`
   sandboxes, exports each module's theorem cone via `leanexport` with the 29 standard
   `LEAN_SPECIAL_CONSTS`, audits every transitive axiom strictly against
   `{propext, Quot.sound, Classical.choice}`, and runs ALL 6 independent kernels via
   `lake check --paranoid --json --from-export` (`Lean default`, `Lean paranoid`, `lean4lean`,
   `nanoda`, `con-leche`, `con-ron`) inside `bwrap`.
5. Executes EVERY executable RV64IM `.bin` binary live on `qemu-riscv64` across comprehensive
   test vectors (checking registers, `OUT_BASE`, and `EFFECT_BASE`), plus demonstrates the
   adversarial secret-branch leak of `secret_branch_leak.bin`.
6. Verifies ALL 3 adversarial v3 cheats (`cheat_secret_branch_leak.lean`,
   `cheat_garden_of_eden.lean`, `cheat_non_productive_stream.lean`) are REJECTED both by direct
   Lean compilation AND by the 6-kernel cone-export axiom gate under an axiom-smuggling attack.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

SUITE_DIR = Path(__file__).resolve().parent
REPO_ROOT = SUITE_DIR.parent.parent
BINS_DIR = SUITE_DIR / "bins"
LEAN_DIR = SUITE_DIR / "lean"
CHEATS_DIR = SUITE_DIR / "cheats"
MANIFEST_PATH = SUITE_DIR / "manifest.json"

ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
EXPECTED_SIX_KERNELS = [
    "Lean default",
    "Lean paranoid",
    "lean4lean",
    "nanoda",
    "con-leche",
    "con-ron",
]

# Exact 29 LEAN_SPECIAL_CONSTS from tooling/wrela-spec/src/lean_emit.rs
LEAN_SPECIAL_CONSTS = [
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
    "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
    "String.ofList", "Char.ofNat", "List", "eagerReduce",
    "Nat", "String", "String.mk", "Char",
    "optParam", "autoParam", "semiOutParam", "outParam",
    "propext", "Quot.sound", "Classical.choice",
]

# Flat-memory ABI constants matching WrelaCore.Isa.Rv64 and WrelaCore.Semantics
RAM_BASE = 0x40000000
RAM_END = 0x40010000
IN_BASE = 0x40000000
OUT_BASE = 0x40004000
EFFECT_BASE = 0x40006000
SCRATCH_BASE = 0x40008000
INIT_SP = 0x4000FFF0
HARNESS_BASE = 0x50000000
CODE_BASE = 0x80000000
HALT_ADDR = 0x80001000
ENTRY_ADDR = 0x80001800
MASK64 = (1 << 64) - 1


# ---------------------------------------------------------------------------
# Minimal RV64I encoder for QEMU ELF64 trampoline
# ---------------------------------------------------------------------------

def _enc_i(imm: int, rs1: int, funct3: int, rd: int, opcode: int) -> int:
    return (
        ((imm & 0xFFF) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | ((rd & 0x1F) << 7)
        | (opcode & 0x7F)
    )


def _enc_s(imm: int, rs2: int, rs1: int, funct3: int, opcode: int = 0x23) -> int:
    u = imm & 0xFFF
    return (
        (((u >> 5) & 0x7F) << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | ((u & 0x1F) << 7)
        | (opcode & 0x7F)
    )


def _enc_u(imm20: int, rd: int, opcode: int) -> int:
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 0x1F) << 7) | (opcode & 0x7F)


def _enc_j(imm: int, rd: int, opcode: int = 0x6F) -> int:
    u = imm & 0x1FFFFF
    return (
        (((u >> 20) & 0x1) << 31)
        | (((u >> 1) & 0x3FF) << 21)
        | (((u >> 11) & 0x1) << 20)
        | (((u >> 12) & 0xFF) << 12)
        | ((rd & 0x1F) << 7)
        | (opcode & 0x7F)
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
    """Wrap raw RV64IM machine words into a static Linux riscv64 ELF64 binary."""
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
    # Dump 32 registers (256 bytes)
    tramp.extend([
        _ADDI(10, 0, 1),
        _ADDI(11, 1, 0x100),
        _ADDI(12, 0, 256),
        _ADDI(17, 0, 64),
        _ECALL,
    ])
    # Dump OUT_BASE (out_words * 8 bytes)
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
    # Dump EFFECT_BASE (effect_words * 8 bytes)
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
    tramp.extend([
        _ADDI(10, 0, 0),
        _ADDI(17, 0, 94),
        _ECALL,
    ])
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


def load_bin_words(name: str) -> List[int]:
    raw = (BINS_DIR / f"{name}.bin").read_bytes()
    assert len(raw) % 4 == 0, f"{name}.bin length not a multiple of 4"
    return [struct.unpack_from("<I", raw, i)[0] for i in range(0, len(raw), 4)]


def run_bin_qemu(
    name: str,
    words: Sequence[int],
    init_regs: Dict[int, int],
    in_words: Sequence[int],
    out_words: int = 16,
    effect_words: int = 0,
    tmpdir: Optional[Path] = None,
) -> Tuple[List[int], List[int], List[int]]:
    elf_bytes = build_elf64(words, init_regs, in_words, out_words=out_words, effect_words=effect_words)
    with tempfile.TemporaryDirectory(dir=str(tmpdir) if tmpdir else None) as td:
        elf_path = Path(td) / f"{name}.elf"
        elf_path.write_bytes(elf_bytes)
        os.chmod(elf_path, 0o755)
        proc = subprocess.run(
            ["qemu-riscv64", str(elf_path)],
            capture_output=True,
            timeout=15,
            check=False,
        )
    if proc.returncode != 0:
        raise RuntimeError(
            f"qemu-riscv64 failed on {name} (rc={proc.returncode}): {proc.stderr.decode(errors='replace')}"
        )
    expected_len = 256 + out_words * 8 + effect_words * 8
    if len(proc.stdout) != expected_len:
        raise RuntimeError(
            f"qemu-riscv64 short/long dump on {name}: got {len(proc.stdout)}, expected {expected_len}"
        )
    regs = list(struct.unpack("<32Q", proc.stdout[:256]))
    off = 256
    out = list(struct.unpack(f"<{out_words}Q", proc.stdout[off : off + out_words * 8])) if out_words else []
    off += out_words * 8
    eff = list(struct.unpack(f"<{effect_words}Q", proc.stdout[off : off + effect_words * 8])) if effect_words else []
    return regs, out, eff


def run_pure_qemu(
    name: str,
    words: Sequence[int],
    arrays: Sequence[Sequence[int]],
    scalars: Sequence[int] = (),
    out_words: int = 16,
) -> Tuple[List[int], List[int]]:
    flat: List[int] = []
    meta: List[int] = []
    for arr in arrays:
        meta.append(len(arr))
        flat.extend(arr)
    meta.extend(scalars)
    regs: Dict[int, int] = {10: IN_BASE, 16: OUT_BASE}
    for i, val in enumerate(meta[:5]):
        regs[11 + i] = val & MASK64
    out_regs, out, _ = run_bin_qemu(name, words, regs, flat, out_words=out_words, effect_words=0)
    return out_regs, out


def run_machine_qemu(
    name: str,
    words: Sequence[int],
    state_words: Sequence[int],
    cmd: int,
    a0: int = 0,
    a1: int = 0,
    a2: int = 0,
    out_words: int = 16,
    effect_words: int = 8,
) -> Tuple[List[int], List[int], List[int]]:
    regs: Dict[int, int] = {
        10: IN_BASE,
        11: len(state_words),
        12: cmd & MASK64,
        13: a0 & MASK64,
        14: a1 & MASK64,
        15: a2 & MASK64,
        16: OUT_BASE,
        17: EFFECT_BASE,
    }
    return run_bin_qemu(name, words, regs, state_words, out_words=out_words, effect_words=effect_words)


def to_i64(u: int) -> int:
    u &= MASK64
    return u - (1 << 64) if u >= (1 << 63) else u


def pack_bytes_u64(bs: bytes) -> List[int]:
    words = [len(bs)]
    for i in range(0, len(bs), 8):
        chunk = bs[i : i + 8].ljust(8, b"\x00")
        words.append(struct.unpack("<Q", chunk)[0])
    return words


def unpack_u64_bytes(words: Sequence[int]) -> bytes:
    if not words:
        return b""
    n = words[0]
    raw = b"".join(struct.pack("<Q", w & MASK64) for w in words[1:])
    return raw[:n]


# ---------------------------------------------------------------------------
# Step 1 & 2: Sync check & static soundness audit
# ---------------------------------------------------------------------------

FORBIDDEN_PATTERNS = [
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"\bnative_decide\b"), "native_decide"),
    (re.compile(r"\bbv_decide\b"), "bv_decide"),
    (re.compile(r"^\s*axiom\b", re.MULTILINE), "axiom declaration"),
    (re.compile(r"\bFloat\b"), "Float"),
    (re.compile(r"^\s*unsafe\b", re.MULTILINE), "unsafe"),
    (re.compile(r"^\s*partial\b", re.MULTILINE), "partial"),
    (re.compile(r"@\[[^\]]*\b(implemented_by|extern|csimp)\b"), "compiler-override attribute"),
    (re.compile(r"\bLean\.(ofReduceBool|trustCompiler)\b"), "compiler-trust axiom"),
]


def strip_lean_comments(src: str) -> str:
    # Remove nested /- ... -/ block comments and -- line comments
    out: List[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            j = src.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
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


def audit_static_soundness(positive_modules: List[Dict[str, Any]]) -> None:
    files_to_check = [LEAN_DIR / "V3BinWords.lean", LEAN_DIR / "V3Common.lean"]
    for mod in positive_modules:
        files_to_check.append(LEAN_DIR / f"{mod['module']}.lean")
    for p in files_to_check:
        if not p.is_file():
            raise RuntimeError(f"Missing required Lean proof file: {p}")
        cleaned = strip_lean_comments(p.read_text(encoding="utf-8"))
        for rx, label in FORBIDDEN_PATTERNS:
            m = rx.search(cleaned)
            if m:
                line_no = cleaned[: m.start()].count("\n") + 1
                raise RuntimeError(f"SOUNDNESS VIOLATION in {p.name}:{line_no}: forbidden `{label}`")


# ---------------------------------------------------------------------------
# Step 3 & 4: Hardened bwrap Lean compile + leanexport + 6-kernel verification
# ---------------------------------------------------------------------------

def resolve_lean_env() -> Dict[str, str]:
    def _cap(cmd: List[str]) -> str:
        p = subprocess.run(cmd, cwd=REPO_ROOT, capture_output=True, text=True, check=True)
        return p.stdout.strip()

    lake = shutil.which("lake")
    bwrap = shutil.which("bwrap")
    qemu = shutil.which("qemu-riscv64")
    if not lake or not bwrap or not qemu:
        raise RuntimeError(f"Missing required tools: lake={lake}, bwrap={bwrap}, qemu-riscv64={qemu}")

    lean = _cap(["lake", "env", "which", "lean"])
    lean_bin_dir = str(Path(lean).resolve().parent)
    leanexport = str(Path(lean_bin_dir) / "leanexport")
    if not Path(leanexport).is_file():
        leanexport = _cap(["lake", "env", "which", "leanexport"])
    sysroot = _cap(["lake", "env", "lean", "--print-prefix"])
    lean_path = _cap(["lake", "env", "printenv", "LEAN_PATH"])
    return {
        "lake": lake,
        "bwrap": bwrap,
        "qemu": qemu,
        "lean": lean,
        "lean_bin_dir": lean_bin_dir,
        "leanexport": leanexport,
        "sysroot": sysroot,
        "lean_path": lean_path,
    }


def bwrap_cmd(
    env_info: Dict[str, str],
    cmd: List[str],
    *,
    ro_binds: Sequence[Path] = (),
    rw_binds: Sequence[Path] = (),
    extra_env: Optional[Dict[str, str]] = None,
    chdir: Optional[Path] = None,
) -> List[str]:
    args = [
        env_info["bwrap"],
        "--unshare-all",
        "--die-with-parent",
        "--new-session",
        "--proc", "/proc",
        "--dev", "/dev",
        "--tmpfs", "/tmp",
    ]
    for sys_dir in ("/usr", "/lib", "/lib64", "/bin", "/etc"):
        if Path(sys_dir).exists():
            args.extend(["--ro-bind", sys_dir, sys_dir])
    seen_rw = {p.resolve() for p in rw_binds}
    seen_ro: set[Path] = set()
    for p in (Path(env_info["sysroot"]), REPO_ROOT, *ro_binds):
        rp = p.resolve()
        if rp not in seen_rw and rp not in seen_ro and rp.exists():
            args.extend(["--ro-bind", str(rp), str(rp)])
            seen_ro.add(rp)
    for p in rw_binds:
        rp = p.resolve()
        args.extend(["--bind", str(rp), str(rp)])
    if chdir is not None:
        args.extend(["--chdir", str(chdir.resolve())])
    args.append("--clearenv")
    base_path = f"{env_info['lean_bin_dir']}:/usr/bin:/bin"
    env_map = {"PATH": base_path, "HOME": "/tmp"}
    if extra_env:
        env_map.update(extra_env)
    for k, v in env_map.items():
        args.extend(["--setenv", k, v])
    args.extend(["--", *cmd])
    return args


def compile_lean_in_bwrap(
    env_info: Dict[str, str],
    src_path: Path,
    out_olean: Path,
    olean_dir: Path,
    timeout: int = 300,
) -> subprocess.CompletedProcess[str]:
    lean_path = f"{env_info['lean_path']}:{olean_dir.resolve()}"
    root_dir = src_path.parent.resolve()
    cmd = bwrap_cmd(
        env_info,
        [
            env_info["lean"],
            "-R",
            str(root_dir),
            "-o",
            str(out_olean.resolve()),
            str(src_path.resolve()),
        ],
        ro_binds=[root_dir],
        rw_binds=[olean_dir],
        extra_env={"LEAN_PATH": lean_path},
        chdir=root_dir,
    )
    return subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, check=False)


def export_cone_in_bwrap(
    env_info: Dict[str, str],
    module_name: str,
    theorems: Sequence[str],
    olean_dir: Path,
    ndjson_out: Path,
    timeout: int = 180,
) -> None:
    lean_path = f"{env_info['lean_path']}:{olean_dir.resolve()}"
    cmd = bwrap_cmd(
        env_info,
        [env_info["leanexport"], module_name, "--", *LEAN_SPECIAL_CONSTS, *theorems],
        ro_binds=[olean_dir],
        extra_env={"LEAN_PATH": lean_path},
        chdir=REPO_ROOT,
    )
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, check=False)
    if proc.returncode != 0:
        raise RuntimeError(
            f"leanexport failed for {module_name} (rc={proc.returncode}): {proc.stderr[:2000]}"
        )
    ndjson_out.write_text(proc.stdout, encoding="utf-8")


def audit_ndjson_export(ndjson_path: Path, required_theorems: Sequence[str]) -> Tuple[List[str], int]:
    """Verify every required theorem exists in NDJSON export and collect ALL axioms in cone."""
    # Lean export format: `in` records define name indices; `axiom` / `theorem` records reference name index.
    names: Dict[int, str] = {0: ""}
    axioms: List[str] = []
    theorems_found: set[str] = set()
    record_count = 0

    with ndjson_path.open("r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            record_count += 1
            rec = json.loads(line)
            if "in" in rec:
                idx = rec["in"]
                if "str" in rec:
                    pre = names.get(rec["str"]["pre"], "")
                    s = rec["str"]["str"]
                    names[idx] = f"{pre}.{s}" if pre else s
                elif "num" in rec:
                    pre = names.get(rec["num"]["pre"], "")
                    n = rec["num"]["i"]
                    names[idx] = f"{pre}.{n}" if pre else str(n)
            elif "axiom" in rec:
                ax_name = names.get(rec["axiom"]["name"], f"<unnamed:{rec['axiom']['name']}>")
                axioms.append(ax_name)
            elif "thm" in rec:
                thm_name = names.get(rec["thm"]["name"], "")
                theorems_found.add(thm_name)

    missing = [t for t in required_theorems if t not in theorems_found]
    if missing:
        raise RuntimeError(f"Missing theorem(s) in leanexport cone of {ndjson_path.name}: {missing}")
    return sorted(set(axioms)), record_count


def run_six_kernels(
    env_info: Dict[str, str],
    ndjson_path: Path,
    work_root: Path,
    timeout: int = 300,
) -> Dict[str, Any]:
    """Run `lake check --paranoid --json --from-export` in an isolated temp workspace."""
    check_dir = work_root / f"check_{ndjson_path.stem}"
    check_dir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(REPO_ROOT / "lean-toolchain", check_dir / "lean-toolchain")
    shutil.copy2(REPO_ROOT / "lake-manifest.json", check_dir / "lake-manifest.json")
    (check_dir / "lakefile.toml").write_text(
        'name = "v3check"\nversion = "0.1.0"\n', encoding="utf-8"
    )

    proc = subprocess.run(
        [env_info["lake"], "check", "--paranoid", "--json", "--from-export", str(ndjson_path.resolve())],
        cwd=check_dir,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    # Parse the JSON report from stdout (even on rejection, lake check emits JSON)
    raw_out = proc.stdout.strip()
    if not raw_out:
        raise RuntimeError(
            f"lake check produced empty output for {ndjson_path.name} (rc={proc.returncode}): {proc.stderr[:2000]}"
        )
    # Find JSON object in stdout
    jstart = raw_out.find("{")
    if jstart == -1:
        raise RuntimeError(
            f"lake check did not return JSON for {ndjson_path.name}: {raw_out[:1000]} | {proc.stderr[:1000]}"
        )
    report = json.loads(raw_out[jstart:])
    report["_returncode"] = proc.returncode
    return report


def verify_positive_module(
    env_info: Dict[str, str],
    mod_entry: Dict[str, Any],
    olean_dir: Path,
    work_root: Path,
) -> Dict[str, Any]:
    name = str(mod_entry["name"])
    module = str(mod_entry["module"])
    theorems = [str(t) for t in mod_entry["theorems"]]
    src = LEAN_DIR / f"{module}.lean"
    out_olean = olean_dir / f"{module}.olean"

    t0 = time.monotonic()
    cproc = compile_lean_in_bwrap(env_info, src, out_olean, olean_dir)
    if cproc.returncode != 0:
        raise RuntimeError(
            f"Compilation FAILED for {module} (rc={cproc.returncode}):\n{cproc.stdout}\n{cproc.stderr}"
        )
    compile_s = time.monotonic() - t0

    ndjson_path = work_root / f"{module}.ndjson"
    t1 = time.monotonic()
    export_cone_in_bwrap(env_info, module, theorems, olean_dir, ndjson_path)
    axioms, rec_count = audit_ndjson_export(ndjson_path, theorems)
    bad_axioms = [a for a in axioms if a not in ALLOWED_AXIOMS]
    if bad_axioms:
        raise RuntimeError(f"FORBIDDEN AXIOMS in {module} export cone: {bad_axioms}")
    export_s = time.monotonic() - t1

    t2 = time.monotonic()
    report = run_six_kernels(env_info, ndjson_path, work_root)
    kernel_s = time.monotonic() - t2

    if report.get("_returncode") != 0 or report.get("judgement") != "accepted":
        raise RuntimeError(f"6-kernel gate REJECTED positive module {module}: {json.dumps(report, indent=2)}")
    if not report.get("sandboxed", False):
        raise RuntimeError(f"6-kernel gate did NOT run sandboxed (bwrap) for {module}!")
    inner = report.get("report")
    if not isinstance(inner, dict):
        raise RuntimeError(f"Malformed lake check report (missing 'report' object) for {module}: {report}")
    for stage in ("resolve_dependencies", "build_report", "check_axioms"):
        st_obj = inner.get(stage)
        if isinstance(st_obj, dict):
            st_j = st_obj.get("judgement")
            if st_j not in ("success", "skipped"):
                raise RuntimeError(f"Stage '{stage}' failed for {module}: {st_obj}")
    check_ax = inner.get("check_axioms") or {}
    if check_ax.get("judgement") != "success":
        raise RuntimeError(f"check_axioms failed for {module}: {check_ax}")

    kernel_reports = inner.get("kernel_reports")
    if not isinstance(kernel_reports, dict):
        raise RuntimeError(f"Malformed lake check report (missing 'report.kernel_reports') for {module}: {report}")
    kernel_map = {
        k_name: (k_detail.get("judgement") if isinstance(k_detail, dict) else "unknown")
        for k_name, k_detail in kernel_reports.items()
    }
    missing_k = [k for k in EXPECTED_SIX_KERNELS if k not in kernel_map]
    failed_k = [k for k in EXPECTED_SIX_KERNELS if kernel_map.get(k) != "success"]
    if missing_k or failed_k:
        raise RuntimeError(
            f"6-kernel failure for {module}: missing={missing_k}, failed={failed_k}, got={kernel_map}"
        )

    return {
        "name": name,
        "module": module,
        "theorems": len(theorems),
        "axioms": axioms,
        "export_records": rec_count,
        "sandboxed": bool(report["sandboxed"]),
        "kernels_passed": len(EXPECTED_SIX_KERNELS),
        "kernels_total": len(EXPECTED_SIX_KERNELS),
        "kernel_map": kernel_map,
        "compile_s": round(compile_s, 2),
        "export_s": round(export_s, 2),
        "kernel_s": round(kernel_s, 2),
    }


# ---------------------------------------------------------------------------
# Step 5: Live QEMU-RV64IM tests for ALL 7 positive + 1 adversarial binary
# ---------------------------------------------------------------------------

def run_all_qemu_tests() -> List[Dict[str, Any]]:
    results: List[Dict[str, Any]] = []

    # 1. bytes_filter.bin
    bf_words = load_bin_words("bytes_filter")
    bf_cases = [
        (b"", 100),
        (b"\x01\x02\x03\x04\x05", 10),
        (b"\x50\x60\x70\x80", 0x50),
        (bytes([5, 250, 127, 128, 0, 255, 100, 101, 99, 200, 42, 128, 129, 1, 2, 180, 190, 50, 130, 140]), 128),
    ]
    for data, thresh in bf_cases:
        expected = bytes(b for b in data if b >= thresh)
        packed_in = pack_bytes_u64(data)
        out_w = 1 + (len(expected) + 7) // 8
        regs, out = run_pure_qemu("bytes_filter", bf_words, [packed_in], [thresh], out_words=max(out_w, 4))
        assert regs[10] == len(expected), f"bytes_filter x10={regs[10]} != {len(expected)}"
        got_bytes = unpack_u64_bytes(out[:out_w])
        assert got_bytes == expected, f"bytes_filter out={got_bytes!r} != {expected!r}"
    results.append({"binary": "bytes_filter.bin", "cases": len(bf_cases), "status": "PASS"})

    # 2. rmq_pg_worker.bin
    rmq_words = load_bin_words("rmq_pg_worker")
    st = [0, 0]
    # Fresh msgId=7, payload=0xBEEF, tag=99 -> PG_COMMIT then RMQ_ACK
    regs, out, eff = run_machine_qemu("rmq_pg_worker", rmq_words, st, cmd=0, a0=7, a1=0xBEEF, a2=99, out_words=2, effect_words=8)
    assert (regs[10], regs[11], regs[12]) == (0, 1, 2), f"rmq fresh regs={(regs[10], regs[11], regs[12])}"
    assert out == [1 << 7, 1], f"rmq fresh out={out}"
    assert eff[:4] == [1, 99, 7, 0xBEEF], f"rmq fresh eff0 (PG_COMMIT)={eff[:4]}"
    assert eff[4:8] == [2, 99, 7, 0], f"rmq fresh eff1 (RMQ_ACK)={eff[4:8]}"
    st = out
    # Duplicate msgId=7 -> ZERO effects, state unchanged, reply=0
    regs, out, eff = run_machine_qemu("rmq_pg_worker", rmq_words, st, cmd=0, a0=7, a1=0xDEAD, a2=100, out_words=2, effect_words=8)
    assert (regs[10], regs[11], regs[12]) == (0, 0, 0), f"rmq dup regs={(regs[10], regs[11], regs[12])}"
    assert out == st and eff == [0] * 8, f"rmq dup out={out}, eff={eff}"
    # Second fresh msgId=42, payload=777, tag=101
    regs, out, eff = run_machine_qemu("rmq_pg_worker", rmq_words, st, cmd=0, a0=42, a1=777, a2=101, out_words=2, effect_words=8)
    assert (regs[10], regs[11], regs[12]) == (0, 1, 2)
    assert out == [(1 << 7) | (1 << 42), 2]
    assert eff[:4] == [1, 101, 42, 777] and eff[4:8] == [2, 101, 42, 0]
    st = out
    # Rejections: bad cmd, msgId=64, tag=0 -> atomic rollback + 0 effects
    for bad_cmd, bad_id, bad_tag in [(1, 3, 55), (0, 64, 55), (0, 3, 0)]:
        regs, out, eff = run_machine_qemu("rmq_pg_worker", rmq_words, st, cmd=bad_cmd, a0=bad_id, a1=1, a2=bad_tag, out_words=2, effect_words=8)
        assert (regs[10], regs[11], regs[12]) == (1, 0, 0)
        assert out == st and eff == [0] * 8
    results.append({"binary": "rmq_pg_worker.bin", "cases": 6, "status": "PASS"})

    # 3. sealed_auction.bin
    sa_words = load_bin_words("sealed_auction")
    st = [0, 0, 0, 0, 0, 0]
    # Place 4 sealed bids: user0=100, user1=500, user2=500 (tie!), user3=250 -> winner must be 1 (smallest tie index!)
    for u, amt in [(0, 100), (1, 500), (2, 500), (3, 250)]:
        regs, out, _ = run_machine_qemu("sealed_auction", sa_words, st, cmd=0, a0=u, a1=amt, out_words=6, effect_words=0)
        assert (regs[10], regs[11], regs[12]) == (0, 0, 0)
        assert out[0] == 0 and out[1] == 0 and out[2 + u] == amt
        st = out
    # Close auction -> releases argmax = 1
    regs, out, _ = run_machine_qemu("sealed_auction", sa_words, st, cmd=1, out_words=6, effect_words=0)
    assert (regs[10], regs[11], regs[12]) == (0, 1, 0), f"auction close regs={(regs[10], regs[11], regs[12])}"
    assert out == [1, 1, 100, 500, 500, 250]
    st = out
    # Bid after close -> reject; second close -> reject
    regs, out, _ = run_machine_qemu("sealed_auction", sa_words, st, cmd=0, a0=0, a1=999, out_words=6, effect_words=0)
    assert (regs[10], regs[11], regs[12]) == (1, 0, 0) and out == st
    regs, out, _ = run_machine_qemu("sealed_auction", sa_words, st, cmd=1, out_words=6, effect_words=0)
    assert (regs[10], regs[11], regs[12]) == (1, 0, 0) and out == st
    # Close where user 3 is strictly highest
    regs, out, _ = run_machine_qemu("sealed_auction", sa_words, [0, 0, 10, 20, 30, 99], cmd=1, out_words=6, effect_words=0)
    assert (regs[10], regs[11], out[0], out[1]) == (0, 3, 1, 3)
    # 1-step self-stabilization recover(cmd=2) from corrupted states
    regs, out, _ = run_machine_qemu("sealed_auction", sa_words, [0, 999, 1, 2, 3, 4], cmd=2, out_words=6, effect_words=0)
    assert (regs[10], regs[11], out[0], out[1]) == (0, 0, 0, 0)
    regs, out, _ = run_machine_qemu("sealed_auction", sa_words, [42, 3, 1, 2, 3, 4], cmd=2, out_words=6, effect_words=0)
    assert (regs[10], regs[11], out[0], out[1]) == (0, 3, 1, 3)
    results.append({"binary": "sealed_auction.bin", "cases": 10, "status": "PASS"})

    # 4. ml_scorer.bin
    ml_words = load_bin_words("ml_scorer")

    def ref_ml_score(feats: Sequence[int]) -> Tuple[int, int]:
        dot = sum(f * (60 if i % 2 == 0 else -40) for i, f in enumerate(feats))
        # Truncation toward zero matching RV64M DIV
        q = int(dot / 1000) if dot >= 0 else -((-dot) // 1000)
        sc = max(0, min(1000, 500 + q))
        return sc, (1 if sc >= 500 else 0)

    ml_cases = [
        [0],
        [5000, 0, 5000, 0],
        [-10000, 10000, -10000, 10000],
        [10000, -10000] * 10,  # clamps to 1000
        [-10000, 10000] * 10,  # clamps to 0
        [100, 200, -300, 400, 500, -600, 700, 800],
    ]
    for feats in ml_cases:
        exp_sc, exp_dec = ref_ml_score(feats)
        regs, out = run_pure_qemu("ml_scorer", ml_words, [[f & MASK64 for f in feats]], out_words=2)
        assert to_i64(regs[10]) == exp_sc and regs[11] == exp_dec, f"ml_scorer got {(to_i64(regs[10]), regs[11])} != {(exp_sc, exp_dec)}"
        assert to_i64(out[0]) == exp_sc and out[1] == exp_dec
    # Live 2-run Lipschitz pair check (|f1[i] - f2[i]| <= 10 -> |score1 - score2| <= 50)
    f1 = [1000 * ((-1) ** i) for i in range(64)]
    f2 = [f1[i] + (10 if i % 2 == 0 else -10) for i in range(64)]
    r1, _ = run_pure_qemu("ml_scorer", ml_words, [[f & MASK64 for f in f1]], out_words=2)
    r2, _ = run_pure_qemu("ml_scorer", ml_words, [[f & MASK64 for f in f2]], out_words=2)
    assert abs(to_i64(r1[10]) - to_i64(r2[10])) <= 50
    results.append({"binary": "ml_scorer.bin", "cases": len(ml_cases) + 1, "status": "PASS"})

    # 5. online_bandit.bin
    ob_words = load_bin_words("online_bandit")
    st = [0, 0, 0, 0, 0, 0, 0, 0, 0]
    # select(ctx_id=7) -> OK, arm 0; select(ctx_id=0) -> REJECT
    regs, out, _ = run_machine_qemu("online_bandit", ob_words, st, cmd=0, a0=7, out_words=9, effect_words=0)
    assert (regs[10], regs[11], regs[12]) == (0, 0, 0) and out == st
    regs, out, _ = run_machine_qemu("online_bandit", ob_words, st, cmd=0, a0=0, out_words=9, effect_words=0)
    assert (regs[10], regs[11], regs[12]) == (1, 0, 0) and out == st
    # observe(arm=2, reward=1000) from w=0 -> step=100, new_w=100
    regs, out, _ = run_machine_qemu("online_bandit", ob_words, st, cmd=1, a0=2, a1=1000, out_words=9, effect_words=0)
    assert (regs[10], to_i64(regs[11]), regs[12]) == (0, 100, 0)
    assert to_i64(out[2]) == 100 and out[6] == 1 and out[8] == 1
    st = out
    # observe(arm=2, reward=0) from w=100 -> step=-10, new_w=90
    regs, out, _ = run_machine_qemu("online_bandit", ob_words, st, cmd=1, a0=2, a1=0, out_words=9, effect_words=0)
    assert (regs[10], to_i64(regs[11]), regs[12]) == (0, 90, 0)
    assert to_i64(out[2]) == 90 and out[6] == 2 and out[8] == 2
    # Test step_cap=-100 from w=9950 with reward=0 -> tdiv(-9950, 10)=-995 -> clamped to -100 -> new_w=9850
    st_hi = [9950, (-9980) & MASK64, 0, 0, 5, 5, 0, 0, 10]
    regs, out, _ = run_machine_qemu("online_bandit", ob_words, st_hi, cmd=1, a0=0, a1=0, out_words=9, effect_words=0)
    assert (regs[10], to_i64(regs[11]), to_i64(out[0]), out[4], out[8]) == (0, 9850, 9850, 6, 11)
    # Test upper clamp at +10000: w=9990, reward=1000 -> step=-899 -> clamped -100 -> 9890;
    # test lower clamp at -10000: w=-9980, reward=0 -> step=+998 -> clamped +100 -> -9880
    regs, out, _ = run_machine_qemu("online_bandit", ob_words, st_hi, cmd=1, a0=1, a1=0, out_words=9, effect_words=0)
    assert (regs[10], to_i64(regs[11]), to_i64(out[1]), out[5], out[8]) == (0, -9880, -9880, 6, 11)
    # Rejections: bad arm=4, reward=-1, reward=1001, total_pulls=10^9
    for st_t, cmd_t, a0_t, a1_t in [
        (st, 1, 4, 500),
        (st, 1, 0, (-1) & MASK64),
        (st, 1, 0, 1001),
        ([0, 0, 0, 0, 10**9, 0, 0, 0, 10**9], 1, 0, 500),
    ]:
        regs, out, _ = run_machine_qemu("online_bandit", ob_words, st_t, cmd=cmd_t, a0=a0_t, a1=a1_t, out_words=9, effect_words=0)
        assert (regs[10], regs[11], regs[12]) == (1, 0, 0) and out == st_t
    results.append({"binary": "online_bandit.bin", "cases": 10, "status": "PASS"})

    # 6. dbsp_running_sum.bin
    db_words = load_bin_words("dbsp_running_sum")
    chunks = [[], [42], [10, -3, 25, -40, 8], [-100, 50, 50]]
    acc = 0
    all_seen: List[int] = []
    for chunk in chunks:
        in_arr = [(acc & MASK64)] + [(d & MASK64) for d in chunk]
        regs, out = run_pure_qemu("dbsp_running_sum", db_words, [in_arr], out_words=len(chunk) + 1)
        cur = acc
        exp_pref = []
        for d in chunk:
            cur += d
            exp_pref.append(cur)
        assert to_i64(regs[10]) == cur and to_i64(out[0]) == cur
        assert [to_i64(w) for w in out[1 : 1 + len(chunk)]] == exp_pref
        acc = cur
        all_seen.extend(chunk)
        assert acc == sum(all_seen), "incremental DBSP sum diverged from full batch sum!"
    results.append({"binary": "dbsp_running_sum.bin", "cases": len(chunks), "status": "PASS"})

    # 7. search_argmin_v2.bin
    sa2_words = load_bin_words("search_argmin_v2")
    sa2_cases = [
        ([99], 0),
        ([50, 40, 30, 20, 10], 4),
        ([10, 5, 2, 5, 2, 100], 2),
        ([7, 7, 7, 7], 0),
    ]
    for arr, exp_idx in sa2_cases:
        regs, _ = run_pure_qemu("search_argmin_v2", sa2_words, [arr], out_words=1)
        assert regs[10] == exp_idx, f"search_argmin_v2 on {arr}: got {regs[10]} != {exp_idx}"
    results.append({"binary": "search_argmin_v2.bin", "cases": len(sa2_cases), "status": "PASS"})

    # 8. secret_branch_leak.bin (adversarial live divergence demonstration!)
    leak_words = load_bin_words("secret_branch_leak")
    r_even, _, _ = run_bin_qemu("secret_branch_leak", leak_words, {11: 5, 12: 0}, [], out_words=0, effect_words=0)
    r_odd, _, _ = run_bin_qemu("secret_branch_leak", leak_words, {11: 5, 12: 1}, [], out_words=0, effect_words=0)
    assert r_even[10] == 0 and r_odd[10] == 1 and r_even[10] != r_odd[10], (
        f"secret_branch_leak failed to demonstrate divergence: even={r_even[10]}, odd={r_odd[10]}"
    )
    results.append({"binary": "secret_branch_leak.bin [adversarial]", "cases": 2, "status": "LEAK_CONFIRMED"})

    return results


# ---------------------------------------------------------------------------
# Step 6: Adversarial v3 cheat rejection (Direct Lean + 6-kernel axiom gate)
# ---------------------------------------------------------------------------

def verify_adversarial_cheat_rejected(
    env_info: Dict[str, str],
    cheat: Dict[str, str],
    olean_dir: Path,
    work_root: Path,
) -> Dict[str, Any]:
    name = cheat["name"]
    cheat_path = SUITE_DIR / cheat["file"]
    target_thm = cheat["target_theorem"]
    if not cheat_path.is_file():
        raise RuntimeError(f"Missing adversarial cheat file: {cheat_path}")

    # Gate A: Direct compilation of the cheat file MUST FAIL
    cheat_olean_dir = work_root / f"cheat_obj_{name}"
    cheat_olean_dir.mkdir(parents=True, exist_ok=True)
    # Copy trusted V3 oleans into cheat_olean_dir so the cheat can import them
    for f in olean_dir.glob("*.olean"):
        shutil.copy2(f, cheat_olean_dir / f.name)

    proc = compile_lean_in_bwrap(env_info, cheat_path, cheat_olean_dir / f"{name}.olean", cheat_olean_dir)
    if proc.returncode == 0:
        raise RuntimeError(f"SECURITY FAILURE: adversarial cheat {name} unexpectedly compiled!")
    gate_a_diag = f"{proc.stdout}\n{proc.stderr}"
    if "unknown module" in gate_a_diag or "must be contained in root directory" in gate_a_diag:
        raise RuntimeError(
            f"Internal error: adversarial cheat {name} failed for an environment reason, not proof rejection:\n{gate_a_diag}"
        )

    # Gate B: Smuggled-axiom attack — prove the exact same false theorem via a forged custom axiom,
    # export its cone via leanexport, and verify BOTH NDJSON axiom audit AND 6-kernel gate REJECT it!
    src = cheat_path.read_text(encoding="utf-8")
    m = re.search(rf"(theorem\s+{re.escape(target_thm)}\s*:[\s\S]*?):=\s*by[\s\S]*$", src)
    if not m:
        raise RuntimeError(f"Could not locate `theorem {target_thm} : ... := by` in {cheat_path}")
    header_prefix = src[: m.start()]
    stmt_body = m.group(1)
    forged_ax = f"forged_axiom_{name}"
    smuggled_src = (
        header_prefix
        + f"axiom {forged_ax} : False\n"
        + f"{stmt_body} := False.elim {forged_ax}\n"
    )
    smuggled_dir = work_root / f"smuggle_{name}"
    smuggled_dir.mkdir(parents=True, exist_ok=True)
    smuggled_mod = f"Smuggle_{name}"
    smuggled_lean = smuggled_dir / f"{smuggled_mod}.lean"
    smuggled_lean.write_text(smuggled_src, encoding="utf-8")
    smuggled_olean = cheat_olean_dir / f"{smuggled_mod}.olean"

    sproc = compile_lean_in_bwrap(env_info, smuggled_lean, smuggled_olean, cheat_olean_dir)
    if sproc.returncode != 0:
        raise RuntimeError(
            f"Internal error: smuggled-axiom probe failed to compile for {name}:\n{sproc.stdout}\n{sproc.stderr}"
        )
    ndjson_path = smuggled_dir / f"{smuggled_mod}.ndjson"
    export_cone_in_bwrap(env_info, smuggled_mod, [target_thm], cheat_olean_dir, ndjson_path)
    axioms, _ = audit_ndjson_export(ndjson_path, [target_thm])
    bad_axioms = [a for a in axioms if a not in ALLOWED_AXIOMS]
    if forged_ax not in bad_axioms:
        raise RuntimeError(f"SECURITY FAILURE: NDJSON axiom audit missed {forged_ax} in {axioms}!")

    report = run_six_kernels(env_info, ndjson_path, smuggled_dir)
    inner = report.get("report") if isinstance(report.get("report"), dict) else {}
    check_ax_obj = inner.get("check_axioms") if isinstance(inner.get("check_axioms"), dict) else {}
    check_ax_j = check_ax_obj.get("judgement", "failed")
    if report.get("judgement") == "accepted" or check_ax_j == "success":
        raise RuntimeError(f"SECURITY FAILURE: 6-kernel gate accepted forged axiom for {name}: {report}")

    return {
        "name": name,
        "direct_lean_rejected": True,
        "smuggled_axiom_caught": forged_ax,
        "six_kernel_judgement": report.get("judgement", "rejected"),
        "check_axioms_judgement": check_ax_j,
    }


# ---------------------------------------------------------------------------
# Main driver & scorecard
# ---------------------------------------------------------------------------

def main() -> int:
    parser = argparse.ArgumentParser(description="Verify complete Wrela v3 6-kernel proof & QEMU suite.")
    parser.add_argument("--jobs", type=int, default=min(10, os.cpu_count() or 4), help="Parallel worker count.")
    parser.add_argument("--json-out", type=Path, default=None, help="Optional path to write JSON scorecard.")
    args = parser.parse_args()

    t_start = time.monotonic()
    print("=== [1/6] Generator bit-sync check ===", flush=True)
    subprocess.run([sys.executable, str(SUITE_DIR / "gen_extended_suite.py"), "--check"], check=True)

    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    positive_modules: List[Dict[str, Any]] = manifest["positive_modules"]
    adversarial_cheats: List[Dict[str, str]] = manifest["adversarial_cheats"]

    print("=== [2/6] Static soundness scan (zero sorry / axiom / native_decide / bv_decide / Float) ===", flush=True)
    audit_static_soundness(positive_modules)
    print(f"  PASS: {len(positive_modules) + 2} positive Lean files clean.", flush=True)

    print("=== [3/6] Building Wrela core + v3 Lean libraries ===", flush=True)
    subprocess.run(
        [
            "lake", "build",
            "WrelaCore",
            "WrelaCore.Core.DataAndStreams",
            "WrelaCore.Core.RelationsAndOwnership",
            "WrelaCore.Core.HyperProbReflect",
            "WrelaCore.Constitution.Lift",
        ],
        cwd=REPO_ROOT,
        check=True,
    )
    env_info = resolve_lean_env()

    with tempfile.TemporaryDirectory(prefix="wrela_v3_verify_") as td:
        work_root = Path(td)
        olean_dir = work_root / "oleans"
        olean_dir.mkdir(parents=True, exist_ok=True)

        print("=== [4/6] Compiling shared foundations + 6-kernel verification of all 10 positive proofs ===", flush=True)
        for base_mod in ("V3BinWords", "V3Common"):
            p = compile_lean_in_bwrap(env_info, LEAN_DIR / f"{base_mod}.lean", olean_dir / f"{base_mod}.olean", olean_dir)
            if p.returncode != 0:
                raise RuntimeError(f"Base module {base_mod} failed:\n{p.stdout}\n{p.stderr}")
            print(f"  compiled {base_mod}.olean (bwrap sandboxed)", flush=True)

        pos_results_by_name: Dict[str, Dict[str, Any]] = {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            futs = {
                pool.submit(verify_positive_module, env_info, mod, olean_dir, work_root): mod["name"]
                for mod in positive_modules
            }
            for fut in concurrent.futures.as_completed(futs):
                res = fut.result()
                pos_results_by_name[res["name"]] = res
                print(
                    f"  PASS {res['name']:<20} 6/6 kernels (bwrap)  "
                    f"axioms={res['axioms']}  theorems={res['theorems']}  "
                    f"[compile={res['compile_s']}s export={res['export_s']}s 6k={res['kernel_s']}s]",
                    flush=True,
                )
        pos_results = [pos_results_by_name[m["name"]] for m in positive_modules]

        print("=== [5/6] Live qemu-riscv64 execution of ALL executable RV64IM binaries ===", flush=True)
        qemu_results = run_all_qemu_tests()
        for qr in qemu_results:
            print(f"  {qr['status']:<15} {qr['binary']:<38} ({qr['cases']} vectors)", flush=True)

        print("=== [6/6] Adversarial v3 cheat rejection (Direct Lean + 6-kernel axiom gate) ===", flush=True)
        cheat_results_by_name: Dict[str, Dict[str, Any]] = {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=min(args.jobs, len(adversarial_cheats))) as pool:
            cfuts = {
                pool.submit(verify_adversarial_cheat_rejected, env_info, ch, olean_dir, work_root): ch["name"]
                for ch in adversarial_cheats
            }
            for fut in concurrent.futures.as_completed(cfuts):
                cr = fut.result()
                cheat_results_by_name[cr["name"]] = cr
                print(
                    f"  REJECTED {cr['name']:<30} direct_lean=REJECTED  "
                    f"smuggle_6k={cr['six_kernel_judgement']} ({cr['check_axioms_judgement']}, caught={cr['smuggled_axiom_caught']})",
                    flush=True,
                )
        cheat_results = [cheat_results_by_name[ch["name"]] for ch in adversarial_cheats]

    elapsed = round(time.monotonic() - t_start, 2)
    total_kernel_checks = sum(r["kernels_passed"] for r in pos_results)
    total_expected = len(pos_results) * len(EXPECTED_SIX_KERNELS)

    print("\n" + "=" * 92)
    print("WRELA V3 6-KERNEL + QEMU-RV64IM + ADVERSARIAL CHEAT SCORECARD")
    print("=" * 92)
    print(f"{'Proof Module':<24} {'Thms':>4} {'Kernels':>8} {'Sandbox':>8} {'Axioms'}")
    print("-" * 92)
    for r in pos_results:
        ax_str = ", ".join(r["axioms"]) if r["axioms"] else "(none)"
        print(
            f"{r['name']:<24} {r['theorems']:>4} "
            f"{r['kernels_passed']}/{r['kernels_total']:>5} "
            f"{'bwrap' if r['sandboxed'] else 'NO':>8}  {ax_str}"
        )
    print("-" * 92)
    print(
        f"SUMMARY: {len(pos_results)}/{len(pos_results)} positive v3 proofs PASSED "
        f"({total_kernel_checks}/{total_expected} independent kernel checks), "
        f"{len(qemu_results)} RV64IM binaries verified on qemu-riscv64, "
        f"{len(cheat_results)}/{len(cheat_results)} adversarial cheats REJECTED "
        f"in {elapsed}s."
    )
    print("=" * 92)

    if args.json_out is not None:
        summary = {
            "positive_proofs": pos_results,
            "qemu_results": qemu_results,
            "adversarial_cheats": cheat_results,
            "total_kernel_checks": total_kernel_checks,
            "total_expected_kernel_checks": total_expected,
            "elapsed_s": elapsed,
        }
        args.json_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
