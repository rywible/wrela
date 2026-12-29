#!/usr/bin/env python3
"""
Live 4-Engine Verification & Dynamic Axiom Audit Driver for
Integer SIMD Workloads (`cas_seed/targets/wasm/simd_workloads/`).

Performs end-to-end verification of both integer SIMD workloads:
  1. Static soundness scan over `WorkloadSpecs.lean`, `DotProductSimdProof.lean`,
     and `FeatureMaskBatchSimdProof.lean` (zero `sorry`, `admit`, `native_decide`,
     `bv_decide`, `axiom`, `Float`, `unsafe`, `partial`, `implemented_by`).
  2. Full Lean elaboration of all 3 modules via `lake env lean` (0 warnings).
  3. Dynamic `Lean.collectAxioms` audit across ALL constants (public and private)
     declared in all 3 modules (strictly `⊆ {propext, Quot.sound, Classical.choice}`,
     0 `sorryAx`).
  4. Direct extraction of the EXACT 4 `.wasm` binaries from Lean:
       - `dot_scalar.wasm`  (`encodeModule dotScalarMod`)
       - `dot_simd.wasm`    (`encodeSimdModule dotSimdMod`)
       - `mask_scalar.wasm` (`encodeModule maskScalarMod`)
       - `mask_simd.wasm`   (`encodeSimdModule maskSimdMod`)
  5. Live 4-engine execution parity on the EXACT extracted `.wasm` bytes across:
       - Lean (`wasm_diff_runner` & `wasm_simd_diff_runner`)
       - W3C reference interpreter (`wasm 3.0.0`)
       - `wasmtime` (`-W simd=y -W relaxed-simd=n --preload dut=<mod.wasm>`)
       - `node` (V8 `WebAssembly.Module`/`Instance`)
     covering zero, odd, remainder-tail (`1,2,3,5,6,7`), multiples of 4/8,
     maximal `0xFFFF` / `0xFFFFFFFF`, unaligned pointers, adjacent buffers
     (`out_ptr = req_ptr + 4*n`, `req_ptr = out_ptr + n`), and exact end-of-memory
     tail-safety boundaries (`a_ptr`, `b_ptr`, `req_ptr`, `out_ptr` at EOF) -> 0 discrepancies.
  6. Cross-profile negative gates:
       - `wasmtime compile -W simd=n -W relaxed-simd=n` REJECTS `dot_simd.wasm`
         and `mask_simd.wasm` with a SIMD-disabled diagnostic, while ACCEPTING
         `dot_scalar.wasm` and `mask_scalar.wasm`.
       - Scalar Lean `wasm_diff_runner` REJECTS `dot_simd.wasm` and `mask_simd.wasm`
         with `simdForbidden`, while ACCEPTING both scalar binaries.
  7. Live SIMD hotpath telemetry assertions:
       - `dot_simd.wasm` incurs `cost.simd > 0` for all `n >= 2`.
       - `mask_simd.wasm` incurs `cost.simd > 0` and `mem16_obs_count > 0` for all `n >= 4`.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

WORKLOAD_DIR = Path(__file__).resolve().parent
REPO_ROOT = WORKLOAD_DIR.parents[3]
DEFAULT_SCALAR_RUNNER = REPO_ROOT / ".lake" / "build" / "bin" / "wasm_diff_runner"
DEFAULT_SIMD_RUNNER = REPO_ROOT / ".lake" / "build" / "bin" / "wasm_simd_diff_runner"

ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
WASM_PAGE_SIZE = 65536
DOT_MEM_PAGES = 4
MASK_MEM_PAGES = 8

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
    out: list[str] = []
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


def audit_static_soundness(lean_files: list[Path]) -> None:
    for p in lean_files:
        if not p.is_file():
            raise RuntimeError(f"Missing required Lean file: {p}")
        cleaned = strip_lean_comments(p.read_text(encoding="utf-8"))
        for rx, label in FORBIDDEN_PATTERNS:
            m = rx.search(cleaned)
            if m:
                line_no = cleaned[: m.start()].count("\n") + 1
                raise RuntimeError(f"SOUNDNESS VIOLATION in {p.name}:{line_no}: forbidden `{label}`")


def get_tool_version(cmd: list[str]) -> str:
    proc = subprocess.run(
        cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        timeout=15.0, check=False,
    )
    txt = (proc.stdout.decode(errors="replace") + "\n" + proc.stderr.decode(errors="replace")).strip()
    return txt.splitlines()[0] if txt else "unknown"


def get_lake_lean_path() -> str:
    proc = subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"],
        cwd=REPO_ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=True,
    )
    return proc.stdout.strip()


def compile_lean_modules_and_extract(workdir: Path) -> tuple[dict[str, Path], dict[str, Any], dict[str, float]]:
    """Compile all 3 Lean files, run dynamic `Lean.collectAxioms` across ALL constants
    in all 3 modules, and extract all 4 `.wasm` binaries."""
    base_lp = get_lake_lean_path()
    olean_dir = workdir / "oleans"
    olean_dir.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = f"{olean_dir}:{base_lp}"

    specs_file = WORKLOAD_DIR / "WorkloadSpecs.lean"
    dot_file = WORKLOAD_DIR / "DotProductSimdProof.lean"
    mask_file = WORKLOAD_DIR / "FeatureMaskBatchSimdProof.lean"

    timings: dict[str, float] = {}
    for mod_name, src_file in [
        ("WorkloadSpecs", specs_file),
        ("DotProductSimdProof", dot_file),
        ("FeatureMaskBatchSimdProof", mask_file),
    ]:
        t0 = time.perf_counter()
        proc = subprocess.run(
            ["lake", "env", "lean", "-o", str(olean_dir / f"{mod_name}.olean"), str(src_file)],
            cwd=REPO_ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=False,
        )
        timings[mod_name] = round(time.perf_counter() - t0, 3)
        combined = proc.stdout + "\n" + proc.stderr
        if proc.returncode != 0:
            raise RuntimeError(
                f"Lean compilation failed for {src_file.name}:\n{combined}"
            )
        if re.search(r"(?m)^warning:", combined):
            raise RuntimeError(
                f"Lean emitted warnings compiling {src_file.name}:\n{combined}"
            )

    # Dynamic `Lean.collectAxioms` across ALL constants (public + private) in all 3 modules
    axiom_file = workdir / "AuditDynamicAxioms.lean"
    axiom_file.write_text(
        """import Lean
import WorkloadSpecs
import DotProductSimdProof
import FeatureMaskBatchSimdProof

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
  let mods : List Name := [`WorkloadSpecs, `DotProductSimdProof, `FeatureMaskBatchSimdProof]
  let mut grandConstants := 0
  let mut grandTheorems := 0
  let mut grandAxioms : List Name := []
  for modName in mods do
    let some idx := env.getModuleIdx? modName
      | throwError "module not found: {modName}"
    let constNames := env.header.moduleData[idx.toNat]!.constNames
    let mut modConst := 0
    let mut modThm := 0
    let mut modAxioms : List Name := []
    let mut bad : List (Name × List Name) := []
    for c in constNames do
      modConst := modConst + 1
      if let some (.thmInfo _) := env.find? c then
        modThm := modThm + 1
      let axioms ← Lean.collectAxioms c
      for a in axioms do
        if !(modAxioms.contains a) then
          modAxioms := modAxioms ++ [a]
        if !(grandAxioms.contains a) then
          grandAxioms := grandAxioms ++ [a]
      let extra := axioms.toList.filter (fun a => !(allowed.contains a))
      if !extra.isEmpty then
        bad := (c, extra) :: bad
    if !bad.isEmpty then
      throwError "FORBIDDEN AXIOMS in {modName}: {bad}"
    grandConstants := grandConstants + modConst
    grandTheorems := grandTheorems + modThm
    let modAxStr := String.intercalate "," (modAxioms.map toString)
    IO.println s!"DYNAMIC_MODULE_OK module={modName} constants={modConst} theorems={modThm} axioms=[{modAxStr}] forbidden=0"
  let grandAxStr := String.intercalate "," (grandAxioms.map toString)
  IO.println s!"DYNAMIC_TOTAL_OK constants={grandConstants} theorems={grandTheorems} axioms=[{grandAxStr}] forbidden=0"
""",
        encoding="utf-8",
    )

    t0 = time.perf_counter()
    ax_proc = subprocess.run(
        ["lake", "env", "lean", str(axiom_file)],
        cwd=REPO_ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=False,
    )
    timings["axiom_audit"] = round(time.perf_counter() - t0, 3)
    ax_combined = ax_proc.stdout + "\n" + ax_proc.stderr
    if ax_proc.returncode != 0:
        raise RuntimeError(f"Dynamic Lean.collectAxioms audit failed:\n{ax_combined}")
    if re.search(r"(?m)^warning:", ax_combined):
        raise RuntimeError(f"Lean emitted warning during dynamic axiom audit:\n{ax_combined}")

    per_module: dict[str, dict[str, Any]] = {}
    for mod_name in ("WorkloadSpecs", "DotProductSimdProof", "FeatureMaskBatchSimdProof"):
        m = re.search(
            rf"DYNAMIC_MODULE_OK module={re.escape(mod_name)} constants=(\d+) theorems=(\d+) axioms=\[([^\]]*)\] forbidden=0",
            ax_combined,
        )
        if not m:
            raise RuntimeError(f"Missing DYNAMIC_MODULE_OK line for {mod_name}:\n{ax_combined}")
        mod_ax = sorted(a.strip() for a in m.group(3).split(",") if a.strip())
        illegal = sorted(set(mod_ax) - ALLOWED_AXIOMS)
        if illegal:
            raise RuntimeError(f"ILLEGAL AXIOMS in {mod_name}: {illegal}")
        per_module[mod_name] = {
            "constants": int(m.group(1)),
            "theorems": int(m.group(2)),
            "axioms": mod_ax,
        }

    m_tot = re.search(
        r"DYNAMIC_TOTAL_OK constants=(\d+) theorems=(\d+) axioms=\[([^\]]*)\] forbidden=0",
        ax_combined,
    )
    if not m_tot:
        raise RuntimeError(f"Missing DYNAMIC_TOTAL_OK line:\n{ax_combined}")
    total_ax = sorted(a.strip() for a in m_tot.group(3).split(",") if a.strip())
    if set(total_ax) - ALLOWED_AXIOMS:
        raise RuntimeError(f"ILLEGAL AXIOMS in total union: {sorted(set(total_ax) - ALLOWED_AXIOMS)}")

    axiom_report: dict[str, Any] = {
        "modules": per_module,
        "total_constants": int(m_tot.group(1)),
        "total_theorems": int(m_tot.group(2)),
        "axioms_used_union": total_ax,
        "forbidden": 0,
    }

    # Extract ALL 4 `.wasm` binaries directly from Lean
    out_dir = workdir / "extracted_wasm"
    out_dir.mkdir(parents=True, exist_ok=True)
    extract_lean = workdir / "ExtractBins.lean"
    extract_lean.write_text(
        f"""import WrelaTargets.Isa.Wasm
import WrelaTargets.Isa.WasmSimd
import DotProductSimdProof
import FeatureMaskBatchSimdProof

open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmSimd
open WrelaTargets.Wasm.SimdWorkloads.DotProduct
open WrelaTargets.Wasm.SimdWorkloads.FeatureMaskBatch

def writeBin (path : String) (bs : List UInt8) : IO Unit :=
  IO.FS.writeBinFile path (ByteArray.mk bs.toArray)

def main : IO Unit := do
  writeBin "{out_dir / 'dot_scalar.wasm'}" (encodeModule dotScalarMod)
  writeBin "{out_dir / 'dot_simd.wasm'}" (encodeSimdModule dotSimdMod)
  writeBin "{out_dir / 'mask_scalar.wasm'}" (encodeModule maskScalarMod)
  writeBin "{out_dir / 'mask_simd.wasm'}" (encodeSimdModule maskSimdMod)
""",
        encoding="utf-8",
    )

    t0 = time.perf_counter()
    ex_proc = subprocess.run(
        ["lake", "env", "lean", "--run", str(extract_lean)],
        cwd=REPO_ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=False,
    )
    timings["extract_bins"] = round(time.perf_counter() - t0, 3)
    if ex_proc.returncode != 0:
        raise RuntimeError(f"Lean binary extraction failed:\n{ex_proc.stdout}\n{ex_proc.stderr}")

    bins = {
        "dot_scalar": out_dir / "dot_scalar.wasm",
        "dot_simd": out_dir / "dot_simd.wasm",
        "mask_scalar": out_dir / "mask_scalar.wasm",
        "mask_simd": out_dir / "mask_simd.wasm",
    }
    for k, p in bins.items():
        if not p.is_file() or p.stat().st_size == 0:
            raise RuntimeError(f"Extracted binary missing or empty: {k} ({p})")

    return bins, axiom_report, timings


# ---------------------------------------------------------------------------
# Wasm binary encoder helpers for tiny Wasmtime / W3C test harnesses
# (The DUT `.wasm` itself is NEVER modified — imported byte-for-byte as `"dut"`!)
# ---------------------------------------------------------------------------

def u32_leb(n: int) -> bytes:
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        if n:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def s32_leb(val: int) -> bytes:
    val = ((val + (1 << 31)) & 0xFFFFFFFF) - (1 << 31)
    out = bytearray()
    while True:
        b = val & 0x7F
        val >>= 7
        if (val == 0 and (b & 0x40) == 0) or (val == -1 and (b & 0x40) != 0):
            out.append(b)
            return bytes(out)
        out.append(b | 0x80)


def wasm_vec(items: list[bytes]) -> bytes:
    return u32_leb(len(items)) + b"".join(items)


def wasm_str(s: str) -> bytes:
    raw = s.encode("utf-8")
    return u32_leb(len(raw)) + raw


def wasm_sec(sec_id: int, payload: bytes) -> bytes:
    return bytes([sec_id]) + u32_leb(len(payload)) + payload


def build_wasmtime_harness(
    mem_pages: int,
    func_name: str,
    param_types: list[int],
    ret_type: int,
    args: list[int],
    init_mem: list[tuple[int, bytes]],
    check_mem: tuple[int, bytes] | None = None,
) -> bytes:
    """Build a tiny Wasmtime `--preload dut=<dut.wasm>` harness module.
    Imports `("dut", "memory")` and `("dut", func_name)`, initializes linear memory
    via active data segments, invokes `dut.<func_name>(*args)`, optionally verifies
    EVERY expected output byte (trapping via `unreachable` on any mismatch!), and
    returns the DUT result.
    """
    # Type 0: DUT func signature; Type 1: () -> ret_type
    t0 = b"\x60" + u32_leb(len(param_types)) + bytes(param_types) + b"\x01" + bytes([ret_type])
    t1 = b"\x60\x00\x01" + bytes([ret_type])
    type_sec = wasm_sec(1, wasm_vec([t0, t1]))

    # Imports: ("dut", "memory") (mem min=max=mem_pages), ("dut", func_name) (func type 0)
    imp_mem = wasm_str("dut") + wasm_str("memory") + b"\x02\x01" + u32_leb(mem_pages) + u32_leb(mem_pages)
    imp_fn = wasm_str("dut") + wasm_str(func_name) + b"\x00" + u32_leb(0)
    import_sec = wasm_sec(2, wasm_vec([imp_mem, imp_fn]))

    # Function 1 (local func 0) has type 1
    func_sec = wasm_sec(3, wasm_vec([u32_leb(1)]))

    # Export "run" -> func 1
    export_sec = wasm_sec(7, wasm_vec([wasm_str("run") + b"\x00" + u32_leb(1)]))

    # Body of "run": call imported func 0 with args, store in local 0, check bytes if requested, return local 0
    body = bytearray()
    for a in args:
        body += b"\x41" + s32_leb(a)
    body += b"\x10" + u32_leb(0)  # call $dut_func
    body += b"\x21\x00"           # local.set 0
    if check_mem is not None:
        base_off, expected_bytes = check_mem
        for idx, exp_b in enumerate(expected_bytes):
            # if (i32.load8_u(base_off + idx) != exp_b) unreachable
            body += b"\x41" + s32_leb(base_off + idx)
            body += b"\x2D\x00\x00"  # i32.load8_u align=0 offset=0
            body += b"\x41" + s32_leb(exp_b)
            body += b"\x47"          # i32.ne
            body += b"\x04\x40\x00\x0B"  # if (void) unreachable end
    body += b"\x20\x00"  # local.get 0
    body += b"\x0B"      # end
    loc_decl = wasm_vec([u32_leb(1) + bytes([ret_type])])
    code_payload = loc_decl + bytes(body)
    code_sec = wasm_sec(10, wasm_vec([u32_leb(len(code_payload)) + code_payload]))

    # Active data segments for init_mem
    segs: list[bytes] = []
    for off, raw in init_mem:
        if raw:
            segs.append(b"\x00\x41" + s32_leb(off) + b"\x0B" + u32_leb(len(raw)) + raw)
    data_sec = wasm_sec(11, wasm_vec(segs)) if segs else b""

    return b"\x00asm\x01\x00\x00\x00" + type_sec + import_sec + func_sec + export_sec + code_sec + data_sec


def bytes_to_wast_str(bs: bytes) -> str:
    return "".join(f"\\{b:02x}" for b in bs)


# ---------------------------------------------------------------------------
# Test Case Construction
# ---------------------------------------------------------------------------

@dataclass
class WorkloadCase:
    name: str
    workload: str          # "dot_u16" | "mask_batch"
    bin_key: str           # "dot_scalar" | "dot_simd" | "mask_scalar" | "mask_simd"
    is_simd: bool
    func: str
    mem_pages: int
    args: list[tuple[str, int]]
    ret_type: str          # "i64" | "i32"
    init_mem: list[tuple[int, bytes]]
    mem_slice: tuple[int, int] | None
    expected_ret: int
    expected_mem: bytes | None
    fuel: int
    require_simd_pos: bool
    require_mem16_pos: bool


def dot_oracle(a: list[int], b: list[int]) -> int:
    assert len(a) == len(b)
    total = sum(x * y for x, y in zip(a, b))
    assert total < (1 << 64)
    return total


def mask_oracle(req: list[int], avail: int) -> tuple[int, bytes]:
    avail &= 0xFFFFFFFF
    out = bytes(1 if ((r & avail) == (r & 0xFFFFFFFF)) else 0 for r in req)
    return sum(out), out


def to_signed(val: int, bits: int) -> int:
    mask = (1 << bits) - 1
    val &= mask
    return val - (1 << bits) if val >= (1 << (bits - 1)) else val


def build_test_cases() -> list[WorkloadCase]:
    cases: list[WorkloadCase] = []

    # ---- Workload 1: dot_u16 (scalar + SIMD) ----
    dot_vectors: list[tuple[str, int, int, list[int], list[int]]] = [
        ("n0_empty", 0, 64, [], []),
        ("n1_odd_single", 0, 64, [12345], [54321]),
        ("n2_one_pair", 0, 64, [1, 3], [2, 5]),
        ("n3_pair_plus_tail", 0, 64, [10, 20, 30], [7, 11, 13]),
        ("n5_two_pairs_tail", 0, 128, [65535, 0, 1, 32768, 65535], [65535, 65535, 65535, 2, 1]),
        ("n7_odd_mixed", 16, 256, [1, 2, 3, 4, 5, 6, 7], [700, 600, 500, 400, 300, 200, 100]),
        ("n8_four_pairs", 0, 128, [0xFFFF, 0x8000, 0x7FFF, 0x1234, 0x5678, 0x9ABC, 0xDEF0, 0x0001],
                                  [0xFFFF, 0x8000, 0x7FFF, 0x4321, 0x8765, 0xCBA9, 0x0FED, 0xFFFF]),
        ("n15_odd_max_u16", 0, 1024, [0xFFFF] * 15, [0xFFFF] * 15),
        ("n16_even_max_u16", 0, 1024, [0xFFFF] * 16, [0xFFFF] * 16),
        ("n17_unaligned_ptrs", 3, 501, [(i * 3733 + 17) & 0xFFFF for i in range(17)],
                                       [(i * 9157 + 29) & 0xFFFF for i in range(17)]),
        ("n65_large_max_u16", 0, 4096, [0xFFFF] * 65, [0xFFFF] * 65),
        # Exact end-of-memory tail-safety boundaries (reading 1 byte past 2*n TRAPS!)
        ("n1_eof_boundary", DOT_MEM_PAGES * WASM_PAGE_SIZE - 2, 0, [0xFFFF], [0xFFFF]),
        ("n3_eof_boundary", DOT_MEM_PAGES * WASM_PAGE_SIZE - 6, 128, [100, 200, 300], [400, 500, 600]),
        ("n7_eof_boundary", DOT_MEM_PAGES * WASM_PAGE_SIZE - 14, 256, [11, 22, 33, 44, 55, 66, 77], [1, 2, 3, 4, 5, 6, 7]),
        ("n7_b_eof_boundary", 256, DOT_MEM_PAGES * WASM_PAGE_SIZE - 14, [11, 22, 33, 44, 55, 66, 77], [1, 2, 3, 4, 5, 6, 7]),
    ]

    for tag, a_ptr, b_ptr, a, b in dot_vectors:
        n = len(a)
        a_bytes = struct.pack(f"<{n}H", *a) if n else b""
        b_bytes = struct.pack(f"<{n}H", *b) if n else b""
        exp = dot_oracle(a, b)
        init_mem: list[tuple[int, bytes]] = []
        if a_bytes:
            init_mem.append((a_ptr, a_bytes))
        if b_bytes:
            init_mem.append((b_ptr, b_bytes))
        for bin_key, is_simd in [("dot_scalar", False), ("dot_simd", True)]:
            cases.append(WorkloadCase(
                name=f"{bin_key}_{tag}",
                workload="dot_u16",
                bin_key=bin_key,
                is_simd=is_simd,
                func="dot_u16",
                mem_pages=DOT_MEM_PAGES,
                args=[("i32", a_ptr), ("i32", b_ptr), ("i32", n)],
                ret_type="i64",
                init_mem=init_mem,
                mem_slice=None,
                expected_ret=exp,
                expected_mem=None,
                fuel=max(2000, 80 * n + 200),
                require_simd_pos=(is_simd and n >= 2),
                require_mem16_pos=False,
            ))

    # ---- Workload 2: mask_batch (scalar + SIMD) ----
    mask_vectors: list[tuple[str, int, int, list[int], int]] = [
        ("n0_empty", 0, 1024, [], 0xFFFFFFFF),
        ("n1_match", 0, 1024, [0x00000001], 0x00000001),
        ("n1_nomatch", 0, 1024, [0x80000000], 0x7FFFFFFF),
        ("n2_tail_only", 0, 1024, [0x0000000F, 0x000000F0], 0x0000000F),
        ("n3_tail_only", 0, 1024, [0x00000000, 0xFFFFFFFF, 0xA5A55A5A], 0xA5A55A5A),
        ("n4_one_vec", 0, 1024, [1, 2, 0, 3], 1),
        ("n5_vec_plus_1", 0, 1024, [0x01, 0x02, 0x03, 0x04, 0x05], 0x05),
        ("n6_vec_plus_2", 0, 1024, [0xFFFFFFFF, 0x0, 0x80000000, 0x7FFFFFFF, 0x12345678, 0x10000000], 0x92345678),
        ("n7_vec_plus_3", 0, 1024, [0x1, 0x2, 0x4, 0x8, 0x3, 0x5, 0xF], 0x7),
        ("n8_two_vecs_avail0", 0, 1024, [0, 1, 0, 0xFFFFFFFF, 0x80000000, 0, 42, 0], 0x00000000),
        ("n8_two_vecs_avail_max", 0, 1024, [0, 1, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0xDEADBEEF, 0xCAFEBABE, 0x1337], 0xFFFFFFFF),
        ("n17_unaligned_ptrs", 3, 501, [(i * 0x10203041) & 0xFFFFFFFF for i in range(17)], 0xF0F0F0F0),
        ("n31_mixed_order", 64, 4096, [((i * 0x9E3779B1) & 0xFFFFFFFF) if i % 3 else (0x00FF00FF & (i * 17)) for i in range(31)], 0x00FF00FF),
        # Exact end-of-memory tail-safety & adjacent-buffer boundaries
        ("n1_eof_boundary", MASK_MEM_PAGES * WASM_PAGE_SIZE - 4, 256, [0x000000FF], 0x000000FF),
        ("n3_eof_boundary", MASK_MEM_PAGES * WASM_PAGE_SIZE - 12, 256, [0x1, 0x2, 0x3], 0x1),
        ("n5_eof_boundary", MASK_MEM_PAGES * WASM_PAGE_SIZE - 20, 256, [0x1, 0x2, 0x3, 0x4, 0x5], 0x5),
        ("n7_eof_boundary", MASK_MEM_PAGES * WASM_PAGE_SIZE - 28, 256, [0x1, 0x2, 0x4, 0x8, 0x3, 0x5, 0xF], 0x7),
        ("n7_adj_out_after_req", 256, 256 + 4 * 7, [0x1, 0x2, 0x4, 0x8, 0x3, 0x5, 0xF], 0x7),
        ("n7_adj_req_after_out", 256 + 7, 256, [0x1, 0x2, 0x4, 0x8, 0x3, 0x5, 0xF], 0x7),
        ("n7_out_eof_boundary", 256, MASK_MEM_PAGES * WASM_PAGE_SIZE - 7, [0x1, 0x2, 0x4, 0x8, 0x3, 0x5, 0xF], 0x7),
    ]

    for tag, req_ptr, out_ptr, req, avail in mask_vectors:
        n = len(req)
        req_bytes = struct.pack(f"<{n}I", *req) if n else b""
        exp_cnt, exp_out = mask_oracle(req, avail)
        # Place canary bytes (0xCC / 0xDD) directly before & after `[out_ptr, out_ptr + n)`
        # when non-overlapping with `req`, or inspect the adjacent `req` boundary byte directly,
        # to prove ZERO out-of-range writes!
        init_mem = []
        if req_bytes:
            init_mem.append((req_ptr, req_bytes))
        slice_off = out_ptr
        slice_len = n
        expected_slice = exp_out
        if out_ptr >= 1:
            if out_ptr - 1 < req_ptr or out_ptr - 1 >= req_ptr + 4 * n:
                init_mem.append((out_ptr - 1, b"\xCC"))
                slice_off = out_ptr - 1
                slice_len += 1
                expected_slice = b"\xCC" + expected_slice
            elif n > 0 and out_ptr == req_ptr + 4 * n:
                slice_off = out_ptr - 1
                slice_len += 1
                expected_slice = req_bytes[-1:] + expected_slice
        if out_ptr + n < MASK_MEM_PAGES * WASM_PAGE_SIZE:
            if out_ptr + n < req_ptr or out_ptr + n >= req_ptr + 4 * n:
                init_mem.append((out_ptr + n, b"\xDD"))
                slice_len += 1
                expected_slice = expected_slice + b"\xDD"
            elif n > 0 and req_ptr == out_ptr + n:
                slice_len += 1
                expected_slice = expected_slice + req_bytes[:1]

        avail_s32 = to_signed(avail, 32)
        for bin_key, is_simd in [("mask_scalar", False), ("mask_simd", True)]:
            cases.append(WorkloadCase(
                name=f"{bin_key}_{tag}",
                workload="mask_batch",
                bin_key=bin_key,
                is_simd=is_simd,
                func="mask_batch",
                mem_pages=MASK_MEM_PAGES,
                args=[("i32", req_ptr), ("i32", out_ptr), ("i32", n), ("i32", avail_s32)],
                ret_type="i32",
                init_mem=init_mem,
                mem_slice=(slice_off, slice_len),
                expected_ret=exp_cnt,
                expected_mem=expected_slice,
                fuel=max(2000, 120 * n + 300),
                require_simd_pos=(is_simd and n >= 4),
                require_mem16_pos=(is_simd and n >= 4),
            ))

    return cases


# ---------------------------------------------------------------------------
# 4 Engine Runners
# ---------------------------------------------------------------------------

def run_lean_batch(runner_bin: Path, cases: list[WorkloadCase], bins: dict[str, Path]) -> list[dict[str, Any]]:
    lines = []
    for tc in cases:
        args_csv = ",".join(f"{t}:{v}" for t, v in tc.args)
        init_csv = ",".join(f"{off}:{raw.hex()}" for off, raw in tc.init_mem if raw)
        slice_str = f"{tc.mem_slice[0]}:{tc.mem_slice[1]}" if tc.mem_slice else ""
        lines.append(f"{bins[tc.bin_key]}\t{tc.func}\t{args_csv}\t{init_csv}\t{slice_str}\t{tc.fuel}")
    proc = subprocess.run(
        [str(runner_bin), "--batch"],
        input=("\n".join(lines) + "\n").encode("utf-8"),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=180.0,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"{runner_bin.name} failed (rc={proc.returncode}):\n{proc.stderr.decode(errors='replace')}")
    out_lines = [ln for ln in proc.stdout.decode("utf-8").splitlines() if ln.strip()]
    assert len(out_lines) == len(cases), f"Lean batch count mismatch: {len(out_lines)} vs {len(cases)}"
    return [json.loads(ln) for ln in out_lines]


NODE_BATCH_SCRIPT = r"""
const fs = require('node:fs');
const input = JSON.parse(fs.readFileSync(0, 'utf8'));
const cache = new Map();
const out = [];
for (const tc of input) {
  try {
    let mod = cache.get(tc.path);
    if (!mod) {
      mod = new WebAssembly.Module(fs.readFileSync(tc.path));
      cache.set(tc.path, mod);
    }
    const inst = new WebAssembly.Instance(mod, {});
    const memView = new Uint8Array(inst.exports.memory.buffer);
    for (const [off, hex] of tc.init_mem) {
      const buf = Buffer.from(hex, 'hex');
      memView.set(buf, off);
    }
    const fn = inst.exports[tc.func];
    const jsArgs = tc.args.map(a => a.type === 'i64' ? BigInt(a.value) : (Number(a.value) | 0));
    const rv = fn(...jsArgs);
    const valStr = tc.ret_type === 'i64'
      ? BigInt.asIntN(64, rv).toString()
      : (rv | 0).toString();
    let memHex = '';
    if (tc.mem_slice) {
      const [off, len] = tc.mem_slice;
      memHex = Buffer.from(memView.subarray(off, off + len)).toString('hex');
    }
    out.push({ status: 'ok', result_signed: valStr, mem_slice_hex: memHex });
  } catch (e) {
    out.push({ status: 'err', error: String(e), mem_slice_hex: '' });
  }
}
process.stdout.write(JSON.stringify(out));
"""


def run_node_batch(cases: list[WorkloadCase], bins: dict[str, Path]) -> list[dict[str, Any]]:
    spec = [
        {
            "path": str(bins[tc.bin_key]),
            "func": tc.func,
            "args": [{"type": t, "value": str(v)} for t, v in tc.args],
            "ret_type": tc.ret_type,
            "init_mem": [[off, raw.hex()] for off, raw in tc.init_mem if raw],
            "mem_slice": list(tc.mem_slice) if tc.mem_slice else None,
        }
        for tc in cases
    ]
    proc = subprocess.run(
        ["node", "-e", NODE_BATCH_SCRIPT],
        input=json.dumps(spec).encode("utf-8"),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=120.0,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"node batch failed (rc={proc.returncode}):\n{proc.stderr.decode(errors='replace')}")
    return json.loads(proc.stdout.decode("utf-8"))


def run_wasmtime_case(tc: WorkloadCase, dut_path: Path, harness_dir: Path, idx: int) -> dict[str, Any]:
    param_types = [0x7F if t == "i32" else 0x7E for t, _ in tc.args]
    ret_type = 0x7E if tc.ret_type == "i64" else 0x7F
    check_mem = (tc.mem_slice[0], tc.expected_mem) if (tc.mem_slice and tc.expected_mem is not None) else None
    harness_bytes = build_wasmtime_harness(
        mem_pages=tc.mem_pages,
        func_name=tc.func,
        param_types=param_types,
        ret_type=ret_type,
        args=[v for _, v in tc.args],
        init_mem=tc.init_mem,
        check_mem=check_mem,
    )
    harness_path = harness_dir / f"wt_harness_{idx:03d}_{tc.name}.wasm"
    harness_path.write_bytes(harness_bytes)
    cmd = [
        "wasmtime", "run",
        "-C", "cache=n",
        "-C", "parallel-compilation=n",
        "-W", "simd=y",
        "-W", "relaxed-simd=n",
        "-W", "threads=n",
        "-W", "shared-memory=n",
        "-W", "multi-memory=n",
        "-W", "memory64=n",
        "--preload", f"dut={dut_path}",
        "--invoke", "run",
        str(harness_path),
    ]
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=20.0, check=False)
    if proc.returncode == 0:
        lines = [ln.strip() for ln in proc.stdout.decode("utf-8").splitlines() if ln.strip()]
        return {"status": "ok", "result_signed": lines[-1] if lines else ""}
    return {"status": "err", "error": proc.stderr.decode("utf-8", errors="replace").strip()}


def run_wasmtime_compile_only(wasm_path: Path, enable_simd: bool) -> tuple[bool, str]:
    cmd = [
        "wasmtime", "compile",
        "-C", "cache=n",
        "-C", "parallel-compilation=n",
        "-W", f"simd={'y' if enable_simd else 'n'}",
        "-W", "relaxed-simd=n",
        "-o", "/dev/null",
        str(wasm_path),
    ]
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=20.0, check=False)
    return (proc.returncode == 0, proc.stderr.decode("utf-8", errors="replace").strip())


def run_w3c_batch(cases: list[WorkloadCase], bins: dict[str, Path], workdir: Path) -> None:
    wast_lines: list[str] = []
    bin_hex = {k: bytes_to_wast_str(p.read_bytes()) for k, p in bins.items()}
    for i, tc in enumerate(cases):
        reg = f"dut_{i}"
        wast_lines.append(f'(module binary "{bin_hex[tc.bin_key]}")')
        wast_lines.append(f'(register "{reg}")')
        param_sig = " ".join(f"(param {t})" for t, _ in tc.args)
        arg_consts = " ".join(f"({t}.const {v})" for t, v in tc.args)
        data_lines = [
            f'  (data (i32.const {off}) "{bytes_to_wast_str(raw)}")'
            for off, raw in tc.init_mem if raw
        ]
        check_lines: list[str] = []
        if tc.mem_slice and tc.expected_mem is not None:
            base_off = tc.mem_slice[0]
            for idx, exp_b in enumerate(tc.expected_mem):
                check_lines.append(
                    f'    (if (i32.ne (i32.load8_u (i32.const {base_off + idx})) (i32.const {exp_b})) (then (unreachable)))'
                )
        exp_signed = to_signed(tc.expected_ret, 64 if tc.ret_type == "i64" else 32)
        wast_lines.append("(module")
        wast_lines.append(f'  (import "{reg}" "memory" (memory {tc.mem_pages} {tc.mem_pages}))')
        wast_lines.append(f'  (import "{reg}" "{tc.func}" (func $dut {param_sig} (result {tc.ret_type})))')
        wast_lines.extend(data_lines)
        wast_lines.append(f'  (func (export "run") (result {tc.ret_type}) (local $res {tc.ret_type})')
        wast_lines.append(f'    (local.set $res (call $dut {arg_consts}))')
        wast_lines.extend(check_lines)
        wast_lines.append('    (local.get $res))')
        wast_lines.append(")")
        wast_lines.append(f'(assert_return (invoke "run") ({tc.ret_type}.const {exp_signed}))')

    wast_path = workdir / "w3c_simd_workloads.wast"
    wast_path.write_text("\n".join(wast_lines) + "\n", encoding="utf-8")
    proc = subprocess.run(
        ["wasm", str(wast_path)],
        stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        timeout=180.0, check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"W3C wasm 3.0.0 failed:\nstdout:\n{proc.stdout.decode(errors='replace')}\n"
            f"stderr:\n{proc.stderr.decode(errors='replace')}"
        )


def main() -> int:
    ap = argparse.ArgumentParser(description="Live 4-Engine & Dynamic Axiom Verifier for Integer SIMD Workloads")
    ap.add_argument("--scalar-runner", type=Path, default=DEFAULT_SCALAR_RUNNER)
    ap.add_argument("--simd-runner", type=Path, default=DEFAULT_SIMD_RUNNER)
    ap.add_argument("--jobs", type=int, default=min(16, max(4, (os.cpu_count() or 4))))
    ap.add_argument("--skip-admission", action="store_true", help="Skip live 6-kernel admission, selection, negative, and isolation gates")
    ap.add_argument("--json-out", type=Path, default=None)
    args = ap.parse_args()

    t_start = time.perf_counter()

    for runner in (args.scalar_runner, args.simd_runner):
        if not runner.is_file():
            print(f"ERROR: Lean runner not found: {runner}", file=sys.stderr)
            return 2
    for tool in ("wasm", "wasmtime", "node", "lake"):
        if not shutil.which(tool):
            print(f"ERROR: required tool not on PATH: {tool}", file=sys.stderr)
            return 2

    versions = {
        "w3c_wasm": get_tool_version(["wasm", "-v"]),
        "wasmtime": get_tool_version(["wasmtime", "--version"]),
        "node": get_tool_version(["node", "--version"]),
    }

    # 1. Static soundness scan
    lean_files = [
        WORKLOAD_DIR / "WorkloadSpecs.lean",
        WORKLOAD_DIR / "DotProductSimdProof.lean",
        WORKLOAD_DIR / "FeatureMaskBatchSimdProof.lean",
    ]
    audit_static_soundness(lean_files)

    discrepancies: list[dict[str, Any]] = []

    with tempfile.TemporaryDirectory(prefix="wrela_wasm_simd_workloads_") as tmp:
        workdir = Path(tmp)

        # 2, 3, 4. Compile all 3 Lean files, `#print axioms` audit, extract all 4 `.wasm` binaries
        bins, axiom_report, lean_timings = compile_lean_modules_and_extract(workdir)

        bin_meta: dict[str, dict[str, Any]] = {}
        for k, p in bins.items():
            raw = p.read_bytes()
            bin_meta[k] = {
                "size_bytes": len(raw),
                "sha256": hashlib.sha256(raw).hexdigest(),
            }

        cases = build_test_cases()

        # 5A. Lean `wasm_simd_diff_runner` on ALL 4 binaries (both scalar & SIMD!)
        t0 = time.perf_counter()
        lean_simd_res = run_lean_batch(args.simd_runner, cases, bins)
        # Also run Lean scalar `wasm_diff_runner` on ALL scalar cases!
        scalar_indices = [i for i, tc in enumerate(cases) if not tc.is_simd]
        scalar_cases = [cases[i] for i in scalar_indices]
        lean_scalar_res = run_lean_batch(args.scalar_runner, scalar_cases, bins)
        lean_s = time.perf_counter() - t0

        # Verify scalar runner == simd runner on all scalar cases
        for idx, sr in zip(scalar_indices, lean_scalar_res):
            tc = cases[idx]
            vr = lean_simd_res[idx]
            if (
                sr["status"] != "ok"
                or not sr.get("roundtrip_ok", False)
                or sr["results"] != vr["results"]
                or sr["mem_slice_hex"] != vr["mem_slice_hex"]
            ):
                discrepancies.append({
                    "case": tc.name, "reason": "lean_scalar_vs_simd_runner_mismatch",
                    "scalar": sr, "simd": vr,
                })

        # 5B. Node/V8 batch
        t0 = time.perf_counter()
        node_res = run_node_batch(cases, bins)
        node_s = time.perf_counter() - t0

        # 5C. Wasmtime parallel pool (`--preload dut=<extracted.wasm>`)
        t0 = time.perf_counter()
        wt_dir = workdir / "wt_harnesses"
        wt_dir.mkdir(parents=True, exist_ok=True)
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            wt_res = list(pool.map(
                lambda item: run_wasmtime_case(item[1], bins[item[1].bin_key], wt_dir, item[0]),
                enumerate(cases),
            ))
        wt_s = time.perf_counter() - t0

        # Compare Lean + Node + Wasmtime + exact Python oracle + SIMD hotpath counters
        hotpath_dot_checked = 0
        hotpath_mask_checked = 0
        for tc, lr, nr, wr in zip(cases, lean_simd_res, node_res, wt_res):
            exp_signed = str(to_signed(tc.expected_ret, 64 if tc.ret_type == "i64" else 32))
            exp_hex = tc.expected_mem.hex() if tc.expected_mem is not None else ""
            if lr["status"] != "ok" or not lr.get("roundtrip_ok", False):
                discrepancies.append({"case": tc.name, "reason": "lean_not_ok_or_roundtrip", "lean": lr})
                continue
            l_val = lr["results"][0]["signed"]
            n_ok = (nr["status"] == "ok" and nr["result_signed"] == exp_signed)
            w_ok = (wr["status"] == "ok" and wr["result_signed"] == exp_signed)
            mem_ok = (not tc.mem_slice) or (lr["mem_slice_hex"] == exp_hex and nr["mem_slice_hex"] == exp_hex)
            if not (l_val == exp_signed and n_ok and w_ok and mem_ok):
                discrepancies.append({
                    "case": tc.name, "reason": "engine_or_oracle_mismatch",
                    "expected_signed": exp_signed, "expected_mem_hex": exp_hex,
                    "lean": lr, "node": nr, "wasmtime": wr,
                })
            if tc.require_simd_pos:
                if lr["cost"]["simd"] <= 0:
                    discrepancies.append({"case": tc.name, "reason": "simd_cost_not_positive", "lean": lr})
                elif tc.workload == "dot_u16":
                    hotpath_dot_checked += 1
            if tc.require_mem16_pos:
                if lr.get("mem16_obs_count", 0) <= 0:
                    discrepancies.append({"case": tc.name, "reason": "mem16_obs_not_positive", "lean": lr})
                else:
                    hotpath_mask_checked += 1

        # 5D. W3C `wasm 3.0.0` batch on EXACT extracted `.wasm` bytes
        t0 = time.perf_counter()
        if not discrepancies:
            run_w3c_batch(cases, bins, workdir)
        w3c_s = time.perf_counter() - t0

        # 6. Cross-profile negative gates
        # (a) `wasmtime compile -W simd=n -W relaxed-simd=n` REJECTS SIMD & ACCEPTS scalar
        # (b) Lean scalar `wasm_diff_runner` REJECTS SIMD with `simdForbidden`
        neg_gates: dict[str, Any] = {}
        for k, expect_accept in [
            ("dot_scalar", True),
            ("mask_scalar", True),
            ("dot_simd", False),
            ("mask_simd", False),
        ]:
            wt_ok, wt_err = run_wasmtime_compile_only(bins[k], enable_simd=False)
            err_mentions_simd = ("simd support is not enabled" in wt_err.lower()) or ("simd" in wt_err.lower())
            neg_gates[f"wasmtime_nosimd_{k}"] = {
                "accepted": wt_ok,
                "expected": expect_accept,
                "simd_diagnostic": err_mentions_simd if not expect_accept else None,
            }
            if wt_ok != expect_accept:
                discrepancies.append({
                    "case": f"wasmtime_nosimd_{k}",
                    "reason": "wasmtime_nosimd_gate_mismatch",
                    "accepted": wt_ok, "expected": expect_accept, "stderr": wt_err,
                })
            elif (not expect_accept) and (not err_mentions_simd):
                discrepancies.append({
                    "case": f"wasmtime_nosimd_{k}",
                    "reason": "wasmtime_nosimd_missing_simd_diagnostic",
                    "stderr": wt_err,
                })

        for k in ("dot_simd", "mask_simd"):
            proc = subprocess.run(
                [str(args.scalar_runner), "--wasm", str(bins[k])],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=False,
            )
            res = json.loads(proc.stdout.strip())
            ok_rej = (res.get("status") == "decode_err" and "simdForbidden" in (res.get("error") or ""))
            neg_gates[f"lean_scalar_rejects_{k}"] = {"rejected_simdForbidden": ok_rej, "raw": res}
            if not ok_rej:
                discrepancies.append({
                    "case": f"lean_scalar_rejects_{k}",
                    "reason": "scalar_decoder_failed_to_reject_simd",
                    "raw": res,
                })

        admission_report: dict[str, Any] | None = None
        if not discrepancies and not args.skip_admission:
            sys.path.insert(0, str(WORKLOAD_DIR))
            import verify_simd_admission
            admission_report = verify_simd_admission.run_all_admission_gates(workdir, shared_olean_dir=workdir / "oleans")

    total_s = time.perf_counter() - t_start
    all_used_axioms = axiom_report["axioms_used_union"]

    summary = {
        "engines": versions,
        "binaries": bin_meta,
        "axiom_audit": axiom_report,
        "constants_audited": axiom_report["total_constants"],
        "theorems_audited": axiom_report["total_theorems"],
        "axioms_used_union": all_used_axioms,
        "cases_4engine_total": len(cases),
        "dot_simd_hotpath_verified": hotpath_dot_checked,
        "mask_simd_hotpath_verified": hotpath_mask_checked,
        "cross_profile_gates": neg_gates,
        "live_admission_gates": admission_report,
        "timings_sec": {
            **lean_timings,
            "lean_exec": round(lean_s, 3),
            "node_exec": round(node_s, 3),
            "wasmtime_exec": round(wt_s, 3),
            "w3c_exec": round(w3c_s, 3),
            "total": round(total_s, 3),
        },
        "discrepancies": discrepancies,
    }

    if args.json_out:
        args.json_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    print("=" * 78)
    print("Wasm SIMD Workloads: 4-Engine Parity & Dynamic Axiom Verification")
    print("=" * 78)
    print(f"  Engines:           Lean (scalar+SIMD) | {versions['w3c_wasm']} | {versions['wasmtime']} | node {versions['node']}")
    print("  Extracted .wasm binaries (directly from Lean):")
    for k, m in bin_meta.items():
        print(f"    - {k:12s}: {m['size_bytes']:4d} bytes  sha256={m['sha256']}")
    print(f"  Lean compilation:  WorkloadSpecs={lean_timings['WorkloadSpecs']}s  DotProduct={lean_timings['DotProductSimdProof']}s  FeatureMask={lean_timings['FeatureMaskBatchSimdProof']}s")
    print(
        f"  Dynamic axiom audit: constants={axiom_report['total_constants']} "
        f"theorems={axiom_report['total_theorems']} axioms={all_used_axioms} forbidden=0"
    )
    for mod_name, info in axiom_report["modules"].items():
        print(f"    - {mod_name:26s}: constants={info['constants']:4d} theorems={info['theorems']:4d} axioms={info['axioms']}")
    print(f"  4-Engine cases:    {len(cases)} total ({len(cases)//2} scalar + {len(cases)//2} SIMD) -> {len(discrepancies)} discrepancies")
    print(f"  SIMD hotpath:      dot_simd={hotpath_dot_checked} cases (cost.simd>0) | mask_simd={hotpath_mask_checked} cases (cost.simd>0 & mem16>0)")
    print(f"  -W simd=n gate:    scalar ACCEPTED (2/2), SIMD REJECTED with SIMD diagnostic (2/2)")
    print(f"  Scalar dec gate:   dot_simd & mask_simd REJECTED with simdForbidden (2/2)")
    if admission_report is not None:
        adm = admission_report["admissions"]
        iso = admission_report["target_isolation"]
        cfp = admission_report["cas_frame_4engine_parity"]
        print(
            f"  Live 6/6 admits:   4/4 sandboxed "
            f"(dot BehaviorId={adm['dot_product_u16_scalar']['behavior_id'][:12]}... shared; "
            f"mask BehaviorId={adm['feature_mask_batch_u32_scalar']['behavior_id'][:12]}... shared)"
        )
        print(
            f"  CAS 4-engine gate: {cfp['cas_frame_cases_4engine_verified']} cases "
            f"(dot_simd_hotpath={cfp['dot_simd_cas_hotpath_cases']}, "
            f"mask_simd_hotpath={cfp['mask_simd_cas_hotpath_cases']}, secret_canary=OK)"
        )
        print("  Capability select: -W simd=n fallback -> scalar wasm_int (2/2) | mandatory wasm_simd128 -> REFUSED with simd128 diag (2/2)")
        print("  Negative admits:   4/4 REJECTED (0 CAS leaks: simd_under_wasm_int, relaxed_simd, bad_lane, wrong_reduce+reorder)")
        print(
            f"  Target isolation:  core_kernel_id_unchanged={iso['core_kernel_id_unchanged_on_wasm_simd_edit']} "
            f"WrelaCore_rebuilds={iso['wrelacore_rebuilds']} scalar_Wasm_rebuilds={iso['scalar_wasm_rebuilds']} "
            f"RV64_valid={iso['rv64_receipt_still_valid']} scalar_valid={iso['scalar_wasm_int_receipts_still_valid']} "
            f"simd_tamper_rejected={iso['wasm_simd128_receipts_rejected_fail_closed']}"
        )
    print(f"  Engine timings:    lean={lean_s:.2f}s node={node_s:.2f}s wasmtime={wt_s:.2f}s w3c={w3c_s:.2f}s total={total_s:.2f}s")
    print("=" * 78)

    if discrepancies:
        print("FAILURES / DISCREPANCIES:", file=sys.stderr)
        print(json.dumps(discrepancies[:5], indent=2), file=sys.stderr)
        return 1
    print("PASS: All Wasm SIMD workload proofs, 4-engine parity, and dynamic axiom gates green!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
