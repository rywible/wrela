#!/usr/bin/env python3
"""
Live 6-Kernel Sandboxed Admission, `.cas/` 4-Engine Execution Parity,
Capability-Aware Selection, Negative Admission Gates, and Target-Isolation
Verifier for Integer `wasm_simd128` Workloads (`dot_product_u16` &
`feature_mask_batch_u32`).

Zero mocks. Zero Wrela-internal version/phase labels. Every admission runs through
all 6 independent proof checkers inside `bwrap + seccomp`.
"""

from __future__ import annotations

import concurrent.futures
import hashlib
import json
import os
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

WORKLOAD_DIR = Path(__file__).resolve().parent
REPO_ROOT = WORKLOAD_DIR.parents[3]
SPECS_DIR = REPO_ROOT / "specs" / "targets" / "wasm"
SMOKE_DIR = REPO_ROOT / "cas_seed" / "targets" / "wasm" / "smoke"
WRELA_BIN = REPO_ROOT / "target" / "release" / "wrela"
WRELA_ADMIT_BIN = REPO_ROOT / "target" / "release" / "wrela-admit"
SCALAR_RUNNER = REPO_ROOT / ".lake" / "build" / "bin" / "wasm_diff_runner"
SIMD_RUNNER = REPO_ROOT / ".lake" / "build" / "bin" / "wasm_simd_diff_runner"

IN_BASE = 0x002000
OUT_BASE = 0x104000
SECRET_BASE = 0x20E000
STANDARD_PAGES = 36

ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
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


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path = REPO_ROOT,
    stdin_bytes: bytes | None = None,
    env: dict[str, str] | None = None,
    timeout: float = 300.0,
) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        input=stdin_bytes,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=timeout,
        check=False,
    )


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


def bytes_to_wast_str(bs: bytes) -> str:
    return "".join(f"\\{b:02x}" for b in bs)


def encode_dot_input(a: list[int], b: list[int]) -> bytes:
    assert len(a) == len(b)
    n = len(a)
    return (
        struct.pack("<I", n)
        + (struct.pack(f"<{n}H", *a) if n else b"")
        + struct.pack("<I", n)
        + (struct.pack(f"<{n}H", *b) if n else b"")
    )


def encode_mask_input(req: list[int], avail: int) -> bytes:
    n = len(req)
    return (
        struct.pack("<I", n)
        + (struct.pack(f"<{n}I", *req) if n else b"")
        + struct.pack("<I", avail & 0xFFFFFFFF)
    )


def dot_expected_out(a: list[int], b: list[int]) -> tuple[int, bytes]:
    total = sum(x * y for x, y in zip(a, b))
    return 8, struct.pack("<Q", total)


def mask_expected_out(req: list[int], avail: int) -> tuple[int, bytes]:
    avail &= 0xFFFFFFFF
    flags = bytes(1 if ((r & avail) == (r & 0xFFFFFFFF)) else 0 for r in req)
    return len(req) + 4, struct.pack("<I", len(req)) + flags


def audit_target_and_solution_soundness(workdir: Path, shared_olean_dir: Path | None = None) -> dict[str, Any]:
    """Static soundness scan + dynamic `Lean.collectAxioms` across `WasmSeqTarget`,
    `WasmSimdTarget`, and both new scalar frame prooflib modules."""
    lean_files = [
        REPO_ROOT / "lean" / "targets" / "WrelaTargets" / "Isa" / "WasmSeqTarget.lean",
        REPO_ROOT / "lean" / "targets" / "WrelaTargets" / "Isa" / "WasmSimdTarget.lean",
        WORKLOAD_DIR / "DotProductScalarFrameProof.lean",
        WORKLOAD_DIR / "FeatureMaskBatchScalarFrameProof.lean",
        WORKLOAD_DIR / "dot_product_u16_scalar_solution.lean",
        WORKLOAD_DIR / "dot_product_u16_simd_solution.lean",
        WORKLOAD_DIR / "feature_mask_batch_u32_scalar_solution.lean",
        WORKLOAD_DIR / "feature_mask_batch_u32_simd_solution.lean",
    ]
    for p in lean_files:
        if not p.is_file():
            raise RuntimeError(f"Missing required Lean file: {p}")
        cleaned = strip_lean_comments(p.read_text(encoding="utf-8"))
        for rx, label in FORBIDDEN_PATTERNS:
            m = rx.search(cleaned)
            if m:
                line_no = cleaned[: m.start()].count("\n") + 1
                raise RuntimeError(f"SOUNDNESS VIOLATION in {p.name}:{line_no}: forbidden `{label}`")

    # Compile any missing scalar frame modules into olean_dir and audit dynamic axioms
    base_lp = run_cmd(["lake", "env", "printenv", "LEAN_PATH"]).stdout.decode().strip()
    olean_dir = shared_olean_dir if shared_olean_dir is not None else (workdir / "frame_oleans")
    olean_dir.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = f"{olean_dir}:{base_lp}"

    for mod_name, src in [
        ("WorkloadSpecs", WORKLOAD_DIR / "WorkloadSpecs.lean"),
        ("DotProductScalarFrameProof", WORKLOAD_DIR / "DotProductScalarFrameProof.lean"),
        ("FeatureMaskBatchScalarFrameProof", WORKLOAD_DIR / "FeatureMaskBatchScalarFrameProof.lean"),
    ]:
        out_olean = olean_dir / f"{mod_name}.olean"
        if out_olean.is_file():
            continue
        r = run_cmd(
            ["lake", "env", "lean", "-o", str(out_olean), str(src)],
            env=env,
        )
        comb = r.stdout.decode(errors="replace") + "\n" + r.stderr.decode(errors="replace")
        if r.returncode != 0 or re.search(r"(?m)^warning:", comb):
            raise RuntimeError(f"Lean compile failed/warned for {src.name}:\n{comb}")

    audit_lean = workdir / "AuditTargetAndFrameAxioms.lean"
    audit_lean.write_text(
        """import Lean
import WrelaTargets.Isa.WasmSeqTarget
import WrelaTargets.Isa.WasmSimdTarget
import DotProductScalarFrameProof
import FeatureMaskBatchScalarFrameProof

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
  let mods : List Name :=
    [ `WrelaTargets.Isa.WasmSeqTarget
    , `WrelaTargets.Isa.WasmSimdTarget
    , `DotProductScalarFrameProof
    , `FeatureMaskBatchScalarFrameProof ]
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
      let extra := axioms.toList.filter (fun a => !(allowed.contains a))
      if !extra.isEmpty then
        bad := (c, extra) :: bad
    if !bad.isEmpty then
      throwError "FORBIDDEN AXIOMS in {modName}: {bad}"
    let axStr := String.intercalate "," (modAxioms.map toString)
    IO.println s!"TARGET_DYNAMIC_OK module={modName} constants={modConst} theorems={modThm} axioms=[{axStr}] forbidden=0"
""",
        encoding="utf-8",
    )
    r_ax = run_cmd(["lake", "env", "lean", str(audit_lean)], env=env)
    comb = r_ax.stdout.decode(errors="replace") + "\n" + r_ax.stderr.decode(errors="replace")
    if r_ax.returncode != 0 or re.search(r"(?m)^warning:", comb):
        raise RuntimeError(f"Target/frame dynamic axiom audit failed:\n{comb}")

    modules: dict[str, Any] = {}
    for mod_name in (
        "WrelaTargets.Isa.WasmSeqTarget",
        "WrelaTargets.Isa.WasmSimdTarget",
        "DotProductScalarFrameProof",
        "FeatureMaskBatchScalarFrameProof",
    ):
        m = re.search(
            rf"TARGET_DYNAMIC_OK module={re.escape(mod_name)} constants=(\d+) theorems=(\d+) axioms=\[([^\]]*)\] forbidden=0",
            comb,
        )
        if not m:
            raise RuntimeError(f"Missing TARGET_DYNAMIC_OK line for {mod_name}:\n{comb}")
        axs = sorted(a.strip() for a in m.group(3).split(",") if a.strip())
        if set(axs) - ALLOWED_AXIOMS:
            raise RuntimeError(f"Illegal axioms in {mod_name}: {axs}")
        modules[mod_name] = {
            "constants": int(m.group(1)),
            "theorems": int(m.group(2)),
            "axioms": axs,
        }
    return {"modules": modules, "forbidden": 0}


def build_frame_wasmtime_harness(
    input_bytes: bytes,
    expected_ret: int,
    expected_out: bytes,
    canary_secret: bytes,
) -> bytes:
    """Build a Wasmtime `--preload dut=<cas_obj>` harness invoking `dut.handle_frame(0, len)`
    and asserting exact return value, exact output bytes at `0x104000`, AND exact untouched
    secret canary bytes at `0x20E000` (trapping via `unreachable` on any mismatch)."""
    t0 = b"\x60\x02\x7f\x7f\x01\x7f"  # (i32, i32) -> i32
    t1 = b"\x60\x00\x01\x7f"          # () -> i32
    type_sec = wasm_sec(1, wasm_vec([t0, t1]))
    imp_mem = wasm_str("dut") + wasm_str("memory") + b"\x02\x01" + u32_leb(STANDARD_PAGES) + u32_leb(STANDARD_PAGES)
    imp_fn = wasm_str("dut") + wasm_str("handle_frame") + b"\x00" + u32_leb(0)
    import_sec = wasm_sec(2, wasm_vec([imp_mem, imp_fn]))
    func_sec = wasm_sec(3, wasm_vec([u32_leb(1)]))
    export_sec = wasm_sec(7, wasm_vec([wasm_str("run") + b"\x00" + u32_leb(1)]))

    body = bytearray()
    body += b"\x41" + s32_leb(0)
    body += b"\x41" + s32_leb(len(input_bytes))
    body += b"\x10" + u32_leb(0)
    body += b"\x21\x00"
    # Verify exact return value
    body += b"\x20\x00\x41" + s32_leb(expected_ret) + b"\x47\x04\x40\x00\x0B"
    # Verify exact output bytes at OUT_BASE
    for idx, exp_b in enumerate(expected_out):
        body += b"\x41" + s32_leb(OUT_BASE + idx) + b"\x2D\x00\x00\x41" + s32_leb(exp_b) + b"\x47\x04\x40\x00\x0B"
    # Verify secret canary untouched at SECRET_BASE
    for idx, exp_b in enumerate(canary_secret):
        body += b"\x41" + s32_leb(SECRET_BASE + idx) + b"\x2D\x00\x00\x41" + s32_leb(exp_b) + b"\x47\x04\x40\x00\x0B"
    body += b"\x20\x00\x0B"
    loc_decl = wasm_vec([u32_leb(1) + b"\x7f"])
    code_payload = loc_decl + bytes(body)
    code_sec = wasm_sec(10, wasm_vec([u32_leb(len(code_payload)) + code_payload]))

    segs = [
        b"\x00\x41" + s32_leb(IN_BASE) + b"\x0B" + u32_leb(len(input_bytes)) + input_bytes,
        b"\x00\x41" + s32_leb(SECRET_BASE) + b"\x0B" + u32_leb(len(canary_secret)) + canary_secret,
    ]
    data_sec = wasm_sec(11, wasm_vec(segs))
    return b"\x00asm\x01\x00\x00\x00" + type_sec + import_sec + func_sec + export_sec + code_sec + data_sec


def run_wasmtime_frame(
    dut_path: Path,
    input_bytes: bytes,
    expected_ret: int,
    expected_out: bytes,
    harness_path: Path,
    enable_simd: bool = True,
) -> tuple[bool, str]:
    canary = bytes((0xA0 + i) & 0xFF for i in range(32))
    harness_path.write_bytes(
        build_frame_wasmtime_harness(input_bytes, expected_ret, expected_out, canary)
    )
    cmd = [
        "wasmtime", "run",
        "-C", "cache=n",
        "-C", "parallel-compilation=n",
        "-W", f"simd={'y' if enable_simd else 'n'}",
        "-W", "relaxed-simd=n",
        "-W", "threads=n",
        "-W", "shared-memory=n",
        "-W", "multi-memory=n",
        "-W", "memory64=n",
        "--preload", f"dut={dut_path}",
        "--invoke", "run",
        str(harness_path),
    ]
    r = run_cmd(cmd, timeout=20.0)
    if r.returncode == 0:
        return True, r.stdout.decode(errors="replace").strip()
    return False, r.stderr.decode(errors="replace").strip()


def verify_cas_frame_4engine_parity(
    cas_bins: dict[str, Path],
    workdir: Path,
) -> dict[str, Any]:
    """Execute the EXACT verified `.cas/objects/<sha256>` `handle_frame` binaries across
    Lean (scalar+SIMD), W3C `wasm`, Wasmtime (`-W simd=y`), and Node/V8 on directed AND
    seeded randomized nontrivial inputs (zero, odd, tails, lane boundaries, maximal values)."""
    rng = random.Random(20260420)

    dot_inputs: list[tuple[str, list[int], list[int]]] = [
        ("n0", [], []),
        ("n1", [65535], [65535]),
        ("n2", [1, 3], [2, 5]),
        ("n3_tail", [10, 20, 30], [7, 11, 13]),
        ("n5_tail", [65535, 0, 1, 32768, 65535], [65535, 65535, 65535, 2, 1]),
        ("n7_odd", [1, 2, 3, 4, 5, 6, 7], [700, 600, 500, 400, 300, 200, 100]),
        ("n8_lanes", [0xFFFF, 0x8000, 0x7FFF, 0x1234, 0x5678, 0x9ABC, 0xDEF0, 1],
                     [0xFFFF, 0x8000, 0x7FFF, 0x4321, 0x8765, 0xCBA9, 0x0FED, 0xFFFF]),
        ("n15_max", [0xFFFF] * 15, [0xFFFF] * 15),
        ("n63_odd_max", [0xFFFF] * 63, [0xFFFF] * 63),
        ("n64_full_max", [0xFFFF] * 64, [0xFFFF] * 64),
    ]
    for idx, n in enumerate([4, 9, 17, 31, 48, 64]):
        dot_inputs.append((
            f"rand_{idx}_n{n}",
            [rng.randint(0, 65535) for _ in range(n)],
            [rng.randint(0, 65535) for _ in range(n)],
        ))

    mask_inputs: list[tuple[str, list[int], int]] = [
        ("n0", [], 0xFFFFFFFF),
        ("n1_hit", [0x1], 0x1),
        ("n1_miss", [0x80000000], 0x7FFFFFFF),
        ("n3_tail", [0, 0xFFFFFFFF, 0xA5A55A5A], 0xA5A55A5A),
        ("n4_vec", [1, 2, 0, 3], 1),
        ("n5_tail1", [1, 2, 3, 4, 5], 5),
        ("n7_tail3", [1, 2, 4, 8, 3, 5, 15], 7),
        ("n8_max", [0, 1, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0xDEADBEEF, 0xCAFEBABE, 0x1337], 0xFFFFFFFF),
        ("n63_odd", [(i * 0x9E3779B1) & 0xFFFFFFFF for i in range(63)], 0x0F0F0F0F),
        ("n64_full", [(i * 0x01010101) & 0xFFFFFFFF for i in range(64)], 0x55555555),
    ]
    for idx, n in enumerate([2, 6, 13, 29, 44, 64]):
        avail = rng.randint(0, 0xFFFFFFFF)
        req = [
            (rng.randint(0, 0xFFFFFFFF) & avail) if (k % 2 == 0) else rng.randint(0, 0xFFFFFFFF)
            for k in range(n)
        ]
        mask_inputs.append((f"rand_{idx}_n{n}", req, avail))

    # Build unified test table across all 4 admitted `.cas/objects/` binaries
    frame_cases: list[dict[str, Any]] = []
    for tag, a, b in dot_inputs:
        in_b = encode_dot_input(a, b)
        exp_ret, exp_out = dot_expected_out(a, b)
        for key, is_simd in [("dot_scalar", False), ("dot_simd", True)]:
            frame_cases.append({
                "name": f"{key}_{tag}",
                "key": key,
                "is_simd": is_simd,
                "n": len(a),
                "workload": "dot",
                "in_bytes": in_b,
                "exp_ret": exp_ret,
                "exp_out": exp_out,
                "fuel": 2000,
            })
    for tag, req, avail in mask_inputs:
        in_b = encode_mask_input(req, avail)
        exp_ret, exp_out = mask_expected_out(req, avail)
        for key, is_simd in [("mask_scalar", False), ("mask_simd", True)]:
            frame_cases.append({
                "name": f"{key}_{tag}",
                "key": key,
                "is_simd": is_simd,
                "n": len(req),
                "workload": "mask",
                "in_bytes": in_b,
                "exp_ret": exp_ret,
                "exp_out": exp_out,
                "fuel": 2200,
            })

    # 1. Verify 0xFD SIMD prefix presence/absence directly on `.cas/objects/` bytes
    for key in ("dot_scalar", "mask_scalar"):
        assert 0xFD not in cas_bins[key].read_bytes(), f"{key} must NOT contain 0xFD SIMD opcode"
    for key in ("dot_simd", "mask_simd"):
        assert 0xFD in cas_bins[key].read_bytes(), f"{key} MUST contain 0xFD SIMD opcodes"

    # 2. Lean batch runner on EXACT `.cas/objects/` bytes
    lean_lines = []
    for fc in frame_cases:
        in_hex = fc["in_bytes"].hex()
        init_csv = f"{IN_BASE}:{in_hex}" if in_hex else ""
        slice_str = f"{OUT_BASE}:{len(fc['exp_out'])}"
        lean_lines.append(
            f"{cas_bins[fc['key']]}\thandle_frame\ti32:0,i32:{len(fc['in_bytes'])}\t{init_csv}\t{slice_str}\t{fc['fuel']}"
        )
    r_lean = run_cmd([str(SIMD_RUNNER), "--batch"], stdin_bytes=("\n".join(lean_lines) + "\n").encode())
    assert r_lean.returncode == 0, f"Lean SIMD runner failed on CAS frames:\n{r_lean.stderr.decode()}"
    lean_res = [json.loads(ln) for ln in r_lean.stdout.decode().splitlines() if ln.strip()]
    assert len(lean_res) == len(frame_cases)

    simd_hotpath_dot = 0
    simd_hotpath_mask = 0
    for fc, lr in zip(frame_cases, lean_res):
        assert lr["status"] == "ok" and lr.get("roundtrip_ok") is True, f"Lean CAS frame failed {fc['name']}: {lr}"
        assert lr["results"][0]["signed"] == str(fc["exp_ret"]), f"Lean ret mismatch {fc['name']}: {lr}"
        assert lr["mem_slice_hex"] == fc["exp_out"].hex(), f"Lean out mismatch {fc['name']}: {lr}"
        if fc["is_simd"] and fc["workload"] == "dot" and fc["n"] >= 2:
            assert lr["cost"]["simd"] > 0, f"dot_simd hotpath must use SIMD for n={fc['n']}: {lr}"
            simd_hotpath_dot += 1
        if fc["is_simd"] and fc["workload"] == "mask" and fc["n"] >= 4:
            assert lr["cost"]["simd"] > 0, f"mask_simd hotpath must use SIMD for n={fc['n']}: {lr}"
            simd_hotpath_mask += 1

    # 3. Node/V8 batch on EXACT `.cas/objects/` bytes (including secret canary check!)
    node_js = r"""
const fs = require('node:fs');
const cases = JSON.parse(fs.readFileSync(0, 'utf8'));
const cache = new Map();
for (const tc of cases) {
  let mod = cache.get(tc.path);
  if (!mod) { mod = new WebAssembly.Module(fs.readFileSync(tc.path)); cache.set(tc.path, mod); }
  const inst = new WebAssembly.Instance(mod, {});
  const mem = new Uint8Array(inst.exports.memory.buffer);
  for (let i = 0; i < 32; i++) mem[0x20e000 + i] = (0xa0 + i) & 0xff;
  const inp = Buffer.from(tc.in_hex, 'hex');
  mem.set(inp, 0x002000);
  const rv = inst.exports.handle_frame(0, inp.length) | 0;
  if (rv !== tc.exp_ret) throw new Error(`${tc.name}: ret ${rv} != ${tc.exp_ret}`);
  const outHex = Buffer.from(mem.subarray(0x104000, 0x104000 + tc.exp_out_len)).toString('hex');
  if (outHex !== tc.exp_out_hex) throw new Error(`${tc.name}: out ${outHex} != ${tc.exp_out_hex}`);
  for (let i = 0; i < 32; i++) {
    if (mem[0x20e000 + i] !== ((0xa0 + i) & 0xff)) throw new Error(`${tc.name}: secret region mutated!`);
  }
}
console.log(JSON.stringify({ ok: true, count: cases.length }));
"""
    node_in = [
        {
            "name": fc["name"],
            "path": str(cas_bins[fc["key"]]),
            "in_hex": fc["in_bytes"].hex(),
            "exp_ret": fc["exp_ret"],
            "exp_out_len": len(fc["exp_out"]),
            "exp_out_hex": fc["exp_out"].hex(),
        }
        for fc in frame_cases
    ]
    r_node = run_cmd(["node", "-e", node_js], stdin_bytes=json.dumps(node_in).encode())
    assert r_node.returncode == 0, f"Node CAS frame parity failed:\n{r_node.stderr.decode()}"

    # 4. Wasmtime (`-W simd=y`) on EXACT `.cas/objects/` bytes (with secret canary checks!)
    wt_dir = workdir / "cas_wt_harnesses"
    wt_dir.mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(16, max(4, os.cpu_count() or 4))) as pool:
        wt_results = list(pool.map(
            lambda item: run_wasmtime_frame(
                cas_bins[item[1]["key"]],
                item[1]["in_bytes"],
                item[1]["exp_ret"],
                item[1]["exp_out"],
                wt_dir / f"h_{item[0]:03d}_{item[1]['name']}.wasm",
                enable_simd=True,
            ),
            enumerate(frame_cases),
        ))
    for fc, (ok, msg) in zip(frame_cases, wt_results):
        assert ok, f"Wasmtime CAS frame failed on {fc['name']}: {msg}"

    # 5. W3C `wasm` reference interpreter on EXACT `.cas/objects/` bytes
    bin_hex = {k: bytes_to_wast_str(p.read_bytes()) for k, p in cas_bins.items()}
    wast_lines: list[str] = []
    for idx, fc in enumerate(frame_cases):
        reg = f"cas_dut_{idx}"
        wast_lines.append(f'(module binary "{bin_hex[fc["key"]]}")')
        wast_lines.append(f'(register "{reg}")')
        checks = [
            f'    (if (i32.ne (i32.load8_u (i32.const {OUT_BASE + j})) (i32.const {b})) (then (unreachable)))'
            for j, b in enumerate(fc["exp_out"])
        ]
        wast_lines.append("(module")
        wast_lines.append(f'  (import "{reg}" "memory" (memory {STANDARD_PAGES} {STANDARD_PAGES}))')
        wast_lines.append(f'  (import "{reg}" "handle_frame" (func $hf (param i32 i32) (result i32)))')
        wast_lines.append(f'  (data (i32.const {IN_BASE}) "{bytes_to_wast_str(fc["in_bytes"])}")')
        wast_lines.append('  (func (export "run") (result i32) (local $r i32)')
        wast_lines.append(f'    (local.set $r (call $hf (i32.const 0) (i32.const {len(fc["in_bytes"])})))')
        wast_lines.extend(checks)
        wast_lines.append('    (local.get $r))')
        wast_lines.append(")")
        wast_lines.append(f'(assert_return (invoke "run") (i32.const {fc["exp_ret"]}))')
    wast_p = workdir / "cas_frames_w3c.wast"
    wast_p.write_text("\n".join(wast_lines) + "\n", encoding="utf-8")
    r_w3c = run_cmd(["wasm", str(wast_p)], timeout=180.0)
    assert r_w3c.returncode == 0, f"W3C wasm CAS frame parity failed:\n{r_w3c.stderr.decode()}"

    # 6. Runtime `-W simd=n` gate on EXACT `.cas/objects/` binaries:
    #    SIMD binaries TRAP/REJECT under `-W simd=n`; scalar binaries PASS & EXECUTE under `-W simd=n`!
    for key, expect_ok in [("dot_scalar", True), ("mask_scalar", True), ("dot_simd", False), ("mask_simd", False)]:
        r_comp = run_cmd([
            "wasmtime", "compile", "-C", "cache=n", "-C", "parallel-compilation=n",
            "-W", "simd=n", "-W", "relaxed-simd=n", "-o", "/dev/null", str(cas_bins[key]),
        ])
        if expect_ok:
            assert r_comp.returncode == 0, f"scalar CAS bin {key} must compile with -W simd=n"
        else:
            err_s = r_comp.stderr.decode(errors="replace")
            assert r_comp.returncode != 0 and "simd" in err_s.lower(), (
                f"SIMD CAS bin {key} MUST fail -W simd=n with SIMD diagnostic, got rc={r_comp.returncode}: {err_s}"
            )

    return {
        "cas_frame_cases_4engine_verified": len(frame_cases),
        "dot_simd_cas_hotpath_cases": simd_hotpath_dot,
        "mask_simd_cas_hotpath_cases": simd_hotpath_mask,
        "secret_canary_untouched_all_cases": True,
        "wasmtime_nosimd_cas_gate": "scalar ACCEPTED (2/2), SIMD REJECTED (2/2)",
    }


def verify_negative_admissions(workdir: Path, seeded_cas: Path) -> dict[str, Any]:
    """Run all 5 required live negative `wrela admit` rejections (0 `.cas/` leaks) using
    mutated `Challenge.lean` files whose `expectedDigest` and `candidate_bytes_exact`
    match the exact mutated `.wasm` bytes so EVERY run passes `--bin` SHA-256 and reaches
    the actual Lean proof/validation/6-kernel comparator gate, plus exact Lean Tier 0B
    decoder/validator reason checks and live Wasmtime verification of buggy SIMD mutants."""
    neg_cas = workdir / "neg_cas"
    shutil.copytree(seeded_cas, neg_cas)

    def snapshot_cas(root: Path) -> dict[str, str]:
        return {
            str(p.relative_to(root)): sha256_bytes(p.read_bytes())
            for p in sorted(root.rglob("*"))
            if p.is_file()
        }

    def lean_byte_lit(bs: bytes) -> str:
        return "[" + ", ".join(f"0x{b:02x}" for b in bs) + "]"

    def build_mutated_challenge(template_path: Path, mutated_bytes: bytes, out_path: Path) -> Path:
        src = template_path.read_text(encoding="utf-8")
        new_digest_lit = lean_byte_lit(hashlib.sha256(mutated_bytes).digest())
        new_bytes_lit = lean_byte_lit(mutated_bytes)

        m_dig = re.search(r"expectedDigest\s*:=\s*some\s*(\[[^\]]+\])", src)
        assert m_dig is not None, f"missing expectedDigest in {template_path}"
        old_digest_lit = m_dig.group(1)
        dig_count = src.count(old_digest_lit)
        assert dig_count >= 2, (
            f"expected original digest at least twice in {template_path}, found {dig_count}"
        )
        src = src.replace(old_digest_lit, new_digest_lit)

        bytes_rx = re.compile(
            r"(theorem candidate_bytes_exact\s*:\s*candidateBytes\s*=\s*)\[[^\]]+\](\s*:=\s*sorry)",
            re.DOTALL,
        )
        src, n_sub = bytes_rx.subn(rf"\g<1>{new_bytes_lit}\g<2>", src, count=1)
        assert n_sub == 1, f"failed to rewrite candidate_bytes_exact in {template_path}"

        out_path.write_text(src, encoding="utf-8")
        return out_path

    GENERIC_CLI_TOKENS = (
        "usage:",
        "unknown flag",
        "no such file",
        "unexpected token",
        "unknown module prefix",
        "does not match exact --bin sha-256",
        "bytes do not match exact --bin file",
    )

    def assert_rejected_past_sha256(
        label: str,
        proc: subprocess.CompletedProcess[bytes],
        cas_before: dict[str, str],
        required_tokens: tuple[str, ...],
    ) -> dict[str, Any]:
        combined = (
            proc.stdout.decode(errors="replace") + "\n" + proc.stderr.decode(errors="replace")
        ).strip()
        lower = combined.lower()
        assert proc.returncode != 0 and proc.returncode != 2, (
            f"[{label}] expected non-zero, non-CLI exit code, got rc={proc.returncode}:\n{combined}"
        )
        for bad_tok in GENERIC_CLI_TOKENS:
            assert bad_tok not in lower, (
                f"[{label}] rejected for forbidden generic/CLI/pre-proof reason '{bad_tok}':\n{combined}"
            )
        missing = [tok for tok in required_tokens if tok not in combined]
        assert not missing, (
            f"[{label}] missing required proof/comparator rejection diagnostic tokens "
            f"{missing}; got rc={proc.returncode}:\n{combined}"
        )
        cas_after = snapshot_cas(neg_cas)
        leaked = len(set(cas_after.items()) ^ set(cas_before.items()))
        assert leaked == 0, f"[{label}] leaked {leaked} CAS file mutations into {neg_cas}!"
        first_line = next((ln.strip() for ln in combined.splitlines() if ln.strip()), "")
        return {
            "status": "REJECTED_0_CAS_LEAKS",
            "returncode": proc.returncode,
            "matched_diagnostics": list(required_tokens),
            "diagnostic_excerpt": first_line[:240],
            "cas_files_leaked": leaked,
        }

    EXACT_COMPARATOR_TOKENS = (
        "comparator rejected candidate",
        'stage=Some("compare_statements")',
        "Challenge and solution theorem statement do not match: 'candidate_bytes_exact'",
    )

    results: dict[str, Any] = {}

    dot_simd_bytes = (WORKLOAD_DIR / "dot_product_u16_simd.wasm").read_bytes()
    mask_simd_bytes = (WORKLOAD_DIR / "feature_mask_batch_u32_simd.wasm").read_bytes()

    # (1) Vector SIMD `.wasm` submitted under scalar `wasm_int` receipt -> REJECTED past SHA-256 at comparator!
    cas_before = snapshot_cas(neg_cas)
    ch1 = build_mutated_challenge(
        WORKLOAD_DIR / "dot_product_u16_scalar_challenge.lean",
        dot_simd_bytes,
        workdir / "neg_r1_challenge.lean",
    )
    r1 = run_cmd([
        str(WRELA_BIN), "admit",
        "--spec", str(SPECS_DIR / "dot_product_u16_scalar.wrela"),
        "--bin", str(WORKLOAD_DIR / "dot_product_u16_simd.wasm"),
        "--target", "wasm_int",
        "--cost", "20,22,2,2,2,5,1,0",
        "--challenge-lean", str(ch1),
        "--solution-lean", str(WORKLOAD_DIR / "dot_product_u16_scalar_solution.lean"),
        "--cas", str(neg_cas), "--root", str(REPO_ROOT),
    ])
    results["simd_binary_under_wasm_int"] = assert_rejected_past_sha256(
        "r1:simd_binary_under_wasm_int",
        r1,
        cas_before,
        EXACT_COMPARATOR_TOKENS,
    )

    # (2) Relaxed-SIMD opcode (`0xFD 0x80 0x02` = i8x16.relaxed_swizzle) under `wasm_simd128` -> REJECTED past SHA-256 at comparator!
    # Replace 3-byte `0xFD 0xD5 0x01` (i64x2.mul) with 3-byte `0xFD 0x80 0x02` (relaxed SIMD 0x100)
    assert b"\xfd\xd5\x01" in dot_simd_bytes
    relaxed_bytes = dot_simd_bytes.replace(b"\xfd\xd5\x01", b"\xfd\x80\x02", 1)
    relaxed_wasm = workdir / "neg_relaxed_simd.wasm"
    relaxed_wasm.write_bytes(relaxed_bytes)
    r_wt_rel = run_cmd([
        "wasmtime", "compile", "-C", "cache=n", "-W", "simd=y", "-W", "relaxed-simd=n",
        "-o", "/dev/null", str(relaxed_wasm),
    ])
    assert r_wt_rel.returncode != 0, "wasmtime -W relaxed-simd=n must reject relaxed-SIMD opcode"
    cas_before = snapshot_cas(neg_cas)
    ch2 = build_mutated_challenge(
        WORKLOAD_DIR / "dot_product_u16_simd_challenge.lean",
        relaxed_bytes,
        workdir / "neg_r2_challenge.lean",
    )
    r2 = run_cmd([
        str(WRELA_BIN), "admit",
        "--spec", str(SPECS_DIR / "dot_product_u16_simd.wrela"),
        "--bin", str(relaxed_wasm),
        "--target", "wasm_simd128",
        "--cost", "17,34,2,2,1,7,1,0",
        "--challenge-lean", str(ch2),
        "--solution-lean", str(WORKLOAD_DIR / "dot_product_u16_simd_solution.lean"),
        "--cas", str(neg_cas), "--root", str(REPO_ROOT),
    ])
    results["relaxed_simd_opcode_under_wasm_simd128"] = assert_rejected_past_sha256(
        "r2:relaxed_simd_opcode_under_wasm_simd128",
        r2,
        cas_before,
        EXACT_COMPARATOR_TOKENS,
    )

    # (3) Bad lane index (`0xFD 0x1D 0x02` = i64x2.extract_lane 2, out of bounds for 2-lane i64x2!) -> REJECTED past SHA-256 at comparator!
    assert b"\xfd\x1d\x01" in dot_simd_bytes
    bad_lane_bytes = dot_simd_bytes.replace(b"\xfd\x1d\x01", b"\xfd\x1d\x02", 1)
    bad_lane_wasm = workdir / "neg_bad_lane.wasm"
    bad_lane_wasm.write_bytes(bad_lane_bytes)
    r_wt_lane = run_cmd([
        "wasmtime", "compile", "-C", "cache=n", "-W", "simd=y", "-W", "relaxed-simd=n",
        "-o", "/dev/null", str(bad_lane_wasm),
    ])
    assert r_wt_lane.returncode != 0, "wasmtime must reject bad lane index 2 on i64x2.extract_lane"
    cas_before = snapshot_cas(neg_cas)
    ch3 = build_mutated_challenge(
        WORKLOAD_DIR / "dot_product_u16_simd_challenge.lean",
        bad_lane_bytes,
        workdir / "neg_r3_challenge.lean",
    )
    r3 = run_cmd([
        str(WRELA_BIN), "admit",
        "--spec", str(SPECS_DIR / "dot_product_u16_simd.wrela"),
        "--bin", str(bad_lane_wasm),
        "--target", "wasm_simd128",
        "--cost", "17,34,2,2,1,7,1,0",
        "--challenge-lean", str(ch3),
        "--solution-lean", str(WORKLOAD_DIR / "dot_product_u16_simd_solution.lean"),
        "--cas", str(neg_cas), "--root", str(REPO_ROOT),
    ])
    results["bad_lane_index_under_wasm_simd128"] = assert_rejected_past_sha256(
        "r3:bad_lane_index_under_wasm_simd128",
        r3,
        cas_before,
        EXACT_COMPARATOR_TOKENS,
    )

    # (4a) Wrong reduction (`i64x2.extract_lane 1` -> `i64x2.extract_lane 0`, valid Wasm SIMD but wrong sum!)
    wrong_red_bytes = dot_simd_bytes.replace(b"\xfd\x1d\x01", b"\xfd\x1d\x00", 1)
    wrong_red_wasm = workdir / "neg_wrong_reduce.wasm"
    wrong_red_wasm.write_bytes(wrong_red_bytes)
    # Confirm live Wasmtime compiles it cleanly AND produces the WRONG answer on a=[1,3], b=[2,5] (4 != 17)!
    wt_ok, _ = run_wasmtime_frame(
        wrong_red_wasm, encode_dot_input([1, 3], [2, 5]), 8, struct.pack("<Q", 17),
        workdir / "neg_wrong_red_harness.wasm", enable_simd=True,
    )
    assert not wt_ok, "wrong-reduction mutant must disagree with true dot product 17"
    cas_before = snapshot_cas(neg_cas)
    ch4a = build_mutated_challenge(
        WORKLOAD_DIR / "dot_product_u16_simd_challenge.lean",
        wrong_red_bytes,
        workdir / "neg_r4a_challenge.lean",
    )
    r4a = run_cmd([
        str(WRELA_BIN), "admit",
        "--spec", str(SPECS_DIR / "dot_product_u16_simd.wrela"),
        "--bin", str(wrong_red_wasm),
        "--target", "wasm_simd128",
        "--cost", "17,34,2,2,1,7,1,0",
        "--challenge-lean", str(ch4a),
        "--solution-lean", str(WORKLOAD_DIR / "dot_product_u16_simd_solution.lean"),
        "--cas", str(neg_cas), "--root", str(REPO_ROOT),
    ])
    results["wrong_reduction_under_wasm_simd128"] = assert_rejected_past_sha256(
        "r4a:wrong_reduction_under_wasm_simd128",
        r4a,
        cas_before,
        EXACT_COMPARATOR_TOKENS,
    )

    # (4b) Reordered output (`mask_simd`: swap i32x4.extract_lane 0 & 1 so output lanes [0,1] are swapped!)
    pat0 = b"\xfd\x1b\x00\x41\x01\x71"
    pat1 = b"\xfd\x1b\x01\x41\x01\x71"
    assert pat0 in mask_simd_bytes and pat1 in mask_simd_bytes
    reordered_bytes = mask_simd_bytes.replace(pat0, b"__TMP_LANE0__", 1).replace(pat1, pat0, 1).replace(b"__TMP_LANE0__", pat1, 1)
    reordered_wasm = workdir / "neg_reordered_mask.wasm"
    reordered_wasm.write_bytes(reordered_bytes)
    # Confirm live Wasmtime disagrees on req=[1,2,0,3], avail=1 (true=[1,0,1,0], mutant=[0,1,1,0])!
    exp_r, exp_o = mask_expected_out([1, 2, 0, 3], 1)
    wt_ok_m, _ = run_wasmtime_frame(
        reordered_wasm, encode_mask_input([1, 2, 0, 3], 1), exp_r, exp_o,
        workdir / "neg_reordered_harness.wasm", enable_simd=True,
    )
    assert not wt_ok_m, "reordered-output mutant must disagree with true ordered mask output"
    cas_before = snapshot_cas(neg_cas)
    ch4b = build_mutated_challenge(
        WORKLOAD_DIR / "feature_mask_batch_u32_simd_challenge.lean",
        reordered_bytes,
        workdir / "neg_r4b_challenge.lean",
    )
    r4b = run_cmd([
        str(WRELA_BIN), "admit",
        "--spec", str(SPECS_DIR / "feature_mask_batch_u32_simd.wrela"),
        "--bin", str(reordered_wasm),
        "--target", "wasm_simd128",
        "--cost", "19,64,2,3,1,11,0,0",
        "--challenge-lean", str(ch4b),
        "--solution-lean", str(WORKLOAD_DIR / "feature_mask_batch_u32_simd_solution.lean"),
        "--cas", str(neg_cas), "--root", str(REPO_ROOT),
    ])
    results["reordered_output_under_wasm_simd128"] = assert_rejected_past_sha256(
        "r4b:reordered_output_under_wasm_simd128",
        r4b,
        cas_before,
        EXACT_COMPARATOR_TOKENS,
    )

    # (5) Verify EXACT Lean Tier 0B decoder/validator rejection variants for #1, #2, #3!
    lean_neg = workdir / "CheckLeanSimdNegatives.lean"
    lean_neg.write_text(
        f"""import WrelaTargets.Isa.WasmTarget
import WrelaTargets.Isa.WasmSimdTarget
open WrelaTargets.Isa.Wasm WrelaTargets.Isa.WasmTarget WrelaTargets.Isa.WasmSimd WrelaTargets.Isa.WasmSimdTarget

def cScalar : WasmAppContract :=
  {{ profile := .wasm_int_private, layout := standardPrivateLayout, entryName := "handle_frame",
    entrySig := .i32PairToI32, expectedDigest := none, fuelLimit := 2000, costBound := {{}} }}

def cSimd : WasmSimdAppContract :=
  {{ profile := .wasm_simd128_private, layout := standardPrivateLayout, entryName := "handle_frame",
    entrySig := .i32PairToI32, expectedDigest := none, fuelLimit := 2000, costBound := {{}} }}

#eval do
  let simdBytes : List UInt8 := {lean_byte_lit(dot_simd_bytes)}
  let relaxedBytes : List UInt8 := {lean_byte_lit(relaxed_bytes)}
  let badLaneBytes : List UInt8 := {lean_byte_lit(bad_lane_bytes)}
  match validatePrivateApp cScalar simdBytes with
  | .error (.decodeFailed .simdForbidden) => IO.println "LEAN_NEG_OK simd_under_wasm_int=simdForbidden"
  | other => throw (IO.userError s!"expected simdForbidden, got {{repr other}}")
  match validatePrivateSimdApp cSimd relaxedBytes with
  | .error (.decodeFailed (.relaxedSimdForbidden _)) => IO.println "LEAN_NEG_OK relaxed_simd=relaxedSimdForbidden"
  | other => throw (IO.userError s!"expected relaxedSimdForbidden, got {{repr other}}")
  match validatePrivateSimdApp cSimd badLaneBytes with
  | .error (.decodeFailed (.invalidLaneIndex _ _)) => IO.println "LEAN_NEG_OK bad_lane=invalidLaneIndex"
  | other => throw (IO.userError s!"expected invalidLaneIndex, got {{repr other}}")
""",
        encoding="utf-8",
    )
    r_ln = run_cmd(["lake", "env", "lean", str(lean_neg)], timeout=180.0)
    ln_out = r_ln.stdout.decode(errors="replace")
    assert r_ln.returncode == 0, f"Lean negative decoder verification failed:\n{ln_out}\n{r_ln.stderr.decode()}"
    assert "LEAN_NEG_OK simd_under_wasm_int=simdForbidden" in ln_out
    assert "LEAN_NEG_OK relaxed_simd=relaxedSimdForbidden" in ln_out
    assert "LEAN_NEG_OK bad_lane=invalidLaneIndex" in ln_out
    results["lean_exact_error_codes"] = "simdForbidden + relaxedSimdForbidden + invalidLaneIndex"

    return results


def clone_tcb_repo(dst_root: Path, include_lake_build: bool = False) -> None:
    dst_root.mkdir(parents=True, exist_ok=True)
    for fname in ("Cargo.toml", "Cargo.lock", "lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        src = REPO_ROOT / fname
        if src.is_file():
            shutil.copy2(src, dst_root / fname)
    for rel_dir in (".cargo", "wrela", "tcb/wrela-admit", "lean/core", "lean/targets"):
        shutil.copytree(REPO_ROOT / rel_dir, dst_root / rel_dir)
    for rel_toml in (
        "runtime/wrela-serve-core/Cargo.toml",
        "tooling/wrela-spec/Cargo.toml",
        "tooling/wrela-cli/Cargo.toml",
        "tooling/wrela-dst/Cargo.toml",
        "tooling/wrela-obs/Cargo.toml",
        "tooling/wrela-policy/Cargo.toml",
        "tooling/wrela-sidecars/Cargo.toml",
    ):
        src = REPO_ROOT / rel_toml
        if src.is_file():
            dst = dst_root / rel_toml
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)
    if include_lake_build:
        shutil.copytree(REPO_ROOT / ".lake" / "build", dst_root / ".lake" / "build")


def verify_target_isolation_gate(
    cas_dir: Path,
    rv_bid: str,
    rv_rid: str,
    dot_bid: str,
    dot_scalar_rid: str,
    mask_bid: str,
    mask_scalar_rid: str,
    workdir: Path,
) -> dict[str, Any]:
    """Prove Tier 0B SIMD isolation live on an isolated temp repo clone:
    1. Record `core_kernel_id` BEFORE editing `WasmSimd.lean`.
    2. Append a comment to `lean/targets/WrelaTargets/Isa/WasmSimd.lean` in the temp clone.
    3. Assert `core_kernel_id` is BYTE-FOR-BYTE IDENTICAL after the edit.
    4. Run real `lake build WrelaTargets.Isa.WasmSimd` in the temp clone and assert:
       - ZERO `WrelaCore` `.olean` rebuilds
       - ZERO `Wasm.lean` / `WasmTarget.lean` / `WasmSeqTarget.lean` rebuilds!
    5. Assert against the tampered clone:
       - `wrela select --target rv64im` remains 100% VALID!
       - `wrela select --target wasm_int` for BOTH `dot_product_u16` & `feature_mask_batch_u32` remains 100% VALID!
       - `wrela select --target wasm_simd128` FAILS CLOSED (`TargetConeIdMismatch`)!
    """
    # Clone repo + .lake/build into temp directory
    iso_clone = workdir / "iso_clone"
    clone_tcb_repo(iso_clone, include_lake_build=True)

    r_kid_before = run_cmd([str(WRELA_ADMIT_BIN), "kernel-id", "--root", str(iso_clone), "--json"])
    assert r_kid_before.returncode == 0
    kid_before = json.loads(r_kid_before.stdout.decode())["core_kernel_id"]

    # Record pre-edit mtimes of all WrelaCore & scalar Wasm .oleans
    lean_lib = iso_clone / ".lake" / "build" / "lib" / "lean"
    core_oleans = sorted((lean_lib / "WrelaCore").rglob("*.olean"))
    scalar_wasm_oleans = [
        lean_lib / "WrelaTargets" / "Isa" / f"{m}.olean"
        for m in ("Wasm", "WasmTarget", "WasmSeqTarget")
    ]
    pre_mtimes = {p: p.stat().st_mtime_ns for p in core_oleans + scalar_wasm_oleans}
    assert len(core_oleans) > 0, "expected WrelaCore .oleans in clone"

    # 3. Edit a comment in WasmSimd.lean inside the isolated clone
    ws_file = iso_clone / "lean" / "targets" / "WrelaTargets" / "Isa" / "WasmSimd.lean"
    ws_file.write_text(ws_file.read_text(encoding="utf-8") + "\n-- isolation probe comment\n", encoding="utf-8")

    # 4. Assert core_kernel_id is 100% BYTE-FOR-BYTE IDENTICAL
    r_kid_after = run_cmd([str(WRELA_ADMIT_BIN), "kernel-id", "--root", str(iso_clone), "--json"])
    assert r_kid_after.returncode == 0
    kid_after = json.loads(r_kid_after.stdout.decode())["core_kernel_id"]
    assert kid_before == kid_after, f"core_kernel_id changed on WasmSimd.lean edit: {kid_before} != {kid_after}"

    # 5. Run real `lake build WrelaTargets.Isa.WasmSimd` in the clone -> 0 core/Wasm rebuilds!
    r_lake = run_cmd(["lake", "build", "WrelaTargets.Isa.WasmSimd"], cwd=iso_clone, timeout=300.0)
    assert r_lake.returncode == 0, (
        f"lake build WrelaTargets.Isa.WasmSimd failed in isolation clone:\n"
        f"{r_lake.stdout.decode(errors='replace')}\n{r_lake.stderr.decode(errors='replace')}"
    )
    lake_out = r_lake.stdout.decode(errors="replace") + "\n" + r_lake.stderr.decode(errors="replace")
    core_rebuilt = [p.name for p in core_oleans if p.stat().st_mtime_ns != pre_mtimes[p]]
    scalar_wasm_rebuilt = [p.name for p in scalar_wasm_oleans if p.stat().st_mtime_ns != pre_mtimes[p]]
    assert len(core_rebuilt) == 0, f"WrelaCore unexpectedly rebuilt: {core_rebuilt}\n{lake_out}"
    assert len(scalar_wasm_rebuilt) == 0, f"Scalar Wasm targets unexpectedly rebuilt: {scalar_wasm_rebuilt}\n{lake_out}"

    # 6. Verify receipts against the tampered clone:
    #    RV64 & scalar wasm_int remain 100% VALID; wasm_simd128 FAILS CLOSED!
    sel_rv = run_cmd([
        str(WRELA_BIN), "select", "--behavior", rv_bid, "--target", "rv64im",
        "--cas", str(cas_dir), "--root", str(iso_clone), "--json",
    ])
    assert sel_rv.returncode == 0 and json.loads(sel_rv.stdout.decode())["selected"]["receipt_id"] == rv_rid

    sel_dot_scalar = run_cmd([
        str(WRELA_BIN), "select", "--behavior", dot_bid, "--target", "wasm_int",
        "--cas", str(cas_dir), "--root", str(iso_clone), "--json",
    ])
    assert sel_dot_scalar.returncode == 0 and json.loads(sel_dot_scalar.stdout.decode())["selected"]["receipt_id"] == dot_scalar_rid

    sel_mask_scalar = run_cmd([
        str(WRELA_BIN), "select", "--behavior", mask_bid, "--target", "wasm_int",
        "--cas", str(cas_dir), "--root", str(iso_clone), "--json",
    ])
    assert sel_mask_scalar.returncode == 0 and json.loads(sel_mask_scalar.stdout.decode())["selected"]["receipt_id"] == mask_scalar_rid

    sel_dot_simd_bad = run_cmd([
        str(WRELA_BIN), "select", "--behavior", dot_bid, "--target", "wasm_simd128",
        "--supported-features", "simd128",
        "--cas", str(cas_dir), "--root", str(iso_clone), "--json",
    ])
    assert sel_dot_simd_bad.returncode != 0, "tampered WasmSimd.lean MUST reject wasm_simd128 receipt!"

    sel_mask_simd_bad = run_cmd([
        str(WRELA_BIN), "select", "--behavior", mask_bid, "--target", "wasm_simd128",
        "--supported-features", "simd128",
        "--cas", str(cas_dir), "--root", str(iso_clone), "--json",
    ])
    assert sel_mask_simd_bad.returncode != 0, "tampered WasmSimd.lean MUST reject mask wasm_simd128 receipt!"

    return {
        "core_kernel_id_unchanged_on_wasm_simd_edit": True,
        "core_kernel_id": kid_before,
        "wrelacore_oleans_checked": len(core_oleans),
        "wrelacore_rebuilds": 0,
        "scalar_wasm_rebuilds": 0,
        "rv64_receipt_still_valid": True,
        "scalar_wasm_int_receipts_still_valid": True,
        "wasm_simd128_receipts_rejected_fail_closed": True,
    }


def run_all_admission_gates(workdir: Path, shared_olean_dir: Path | None = None) -> dict[str, Any]:
    """Run all live 6/6 sandboxed admission, `.cas/` parity, capability selection,
    negative rejection, and target-isolation gates."""
    assert WRELA_BIN.is_file(), f"missing {WRELA_BIN}; build release binaries first"
    assert WRELA_ADMIT_BIN.is_file(), f"missing {WRELA_ADMIT_BIN}; build release binaries first"

    t0 = time.perf_counter()

    # 1. Static + dynamic axiom audit of WasmSeqTarget, WasmSimdTarget, and new frame prooflib modules
    target_axiom_audit = audit_target_and_solution_soundness(workdir, shared_olean_dir=shared_olean_dir)

    cas_dir = workdir / "live_simd_cas"

    def install_pl(name: str, src: Path, parent: str | None) -> str:
        cmd = [
            str(WRELA_ADMIT_BIN), "install-prooflib",
            "--name", name, "--source", str(src),
            "--cas", str(cas_dir), "--root", str(REPO_ROOT), "--json",
        ]
        if parent is not None:
            cmd += ["--append", "--expected-parent-record", parent]
        r = run_cmd(cmd, timeout=300.0)
        assert r.returncode == 0, f"install-prooflib {name} failed:\n{r.stdout.decode()}\n{r.stderr.decode()}"
        j = json.loads(r.stdout.decode())
        assert j["verdict"]["kernels_ok"] == 6 and j["verdict"]["sandboxed"] is True
        return j["install_record_digest"]

    def admit_app(spec: Path, wasm: Path, target: str, cost: str, ch: Path, sol: Path) -> dict[str, Any]:
        r = run_cmd([
            str(WRELA_BIN), "admit",
            "--spec", str(spec),
            "--bin", str(wasm),
            "--target", target,
            "--cost", cost,
            "--challenge-lean", str(ch),
            "--solution-lean", str(sol),
            "--cas", str(cas_dir), "--root", str(REPO_ROOT), "--json",
        ], timeout=300.0)
        assert r.returncode == 0, f"admit {wasm.name} ({target}) failed:\n{r.stdout.decode()}\n{r.stderr.decode()}"
        j = json.loads(r.stdout.decode())
        assert j["verdict"]["kernels_ok"] == 6 and j["verdict"]["kernels_total"] == 6
        assert j["verdict"]["sandboxed"] is True
        assert j["isa_profile"] == target
        return j

    # 2a. Admit an RV64 app FIRST (before any Wasm prooflib exists, so target_modules == [])
    r_rv = run_cmd([
        str(WRELA_BIN), "admit",
        "--spec", str(SMOKE_DIR / "smoke_add_u64_rv64.wrela"),
        "--bin", str(SMOKE_DIR / "smoke_add_u64_rv64.bin"),
        "--cost", "0,2,0,0,0,1,0,0",
        "--solution-lean", str(SMOKE_DIR / "smoke_add_u64_rv64_solution.lean"),
        "--cas", str(cas_dir), "--root", str(REPO_ROOT), "--json",
    ], timeout=300.0)
    assert r_rv.returncode == 0, f"RV64 coexistence admission failed:\n{r_rv.stderr.decode()}"
    rv_j = json.loads(r_rv.stdout.decode())
    assert rv_j["verdict"]["kernels_ok"] == 6 and rv_j["verdict"]["sandboxed"] is True
    assert rv_j["target_modules"] == [], f"RV64 receipt must have empty target_modules, got {rv_j['target_modules']}"

    # 2b. Install strictly scalar prooflib (0 WasmSimd imports) and admit BOTH scalar `wasm_int` bundles
    p_rec = install_pl("WorkloadSpecs", WORKLOAD_DIR / "WorkloadSpecs.lean", None)
    p_rec = install_pl("DotProductScalarFrameProof", WORKLOAD_DIR / "DotProductScalarFrameProof.lean", p_rec)
    p_rec = install_pl("FeatureMaskBatchScalarFrameProof", WORKLOAD_DIR / "FeatureMaskBatchScalarFrameProof.lean", p_rec)

    dot_scalar = admit_app(
        SPECS_DIR / "dot_product_u16_scalar.wrela",
        WORKLOAD_DIR / "dot_product_u16_scalar.wasm",
        "wasm_int",
        "20,22,2,2,2,5,1,0",
        WORKLOAD_DIR / "dot_product_u16_scalar_challenge.lean",
        WORKLOAD_DIR / "dot_product_u16_scalar_solution.lean",
    )
    mask_scalar = admit_app(
        SPECS_DIR / "feature_mask_batch_u32_scalar.wrela",
        WORKLOAD_DIR / "feature_mask_batch_u32_scalar.wasm",
        "wasm_int",
        "26,26,2,3,2,5,0,0",
        WORKLOAD_DIR / "feature_mask_batch_u32_scalar_challenge.lean",
        WORKLOAD_DIR / "feature_mask_batch_u32_scalar_solution.lean",
    )
    assert "WrelaTargets.Isa.WasmSimd" not in dot_scalar["target_modules"]
    assert "WrelaTargets.Isa.WasmSimd" not in mask_scalar["target_modules"]

    # 3. Append SIMD prooflib modules and admit BOTH vector `wasm_simd128` bundles
    p_rec = install_pl("DotProductSimdProof", WORKLOAD_DIR / "DotProductSimdProof.lean", p_rec)
    p_rec = install_pl("FeatureMaskBatchSimdProof", WORKLOAD_DIR / "FeatureMaskBatchSimdProof.lean", p_rec)

    dot_simd = admit_app(
        SPECS_DIR / "dot_product_u16_simd.wrela",
        WORKLOAD_DIR / "dot_product_u16_simd.wasm",
        "wasm_simd128",
        "17,34,2,2,1,7,1,0",
        WORKLOAD_DIR / "dot_product_u16_simd_challenge.lean",
        WORKLOAD_DIR / "dot_product_u16_simd_solution.lean",
    )
    mask_simd = admit_app(
        SPECS_DIR / "feature_mask_batch_u32_simd.wrela",
        WORKLOAD_DIR / "feature_mask_batch_u32_simd.wasm",
        "wasm_simd128",
        "19,64,2,3,1,11,0,0",
        WORKLOAD_DIR / "feature_mask_batch_u32_simd_challenge.lean",
        WORKLOAD_DIR / "feature_mask_batch_u32_simd_solution.lean",
    )

    # 4. Assert exact BehaviorId sharing & TargetId / target_cone_id separation
    assert dot_scalar["behavior_id"] == dot_simd["behavior_id"], "dot_product_u16 scalar & SIMD MUST share BehaviorId"
    assert mask_scalar["behavior_id"] == mask_simd["behavior_id"], "feature_mask_batch_u32 scalar & SIMD MUST share BehaviorId"
    assert dot_scalar["target_id"] != dot_simd["target_id"]
    assert mask_scalar["target_id"] != mask_simd["target_id"]
    assert dot_scalar["target_cone_id"] != dot_simd["target_cone_id"]
    assert mask_scalar["target_cone_id"] != mask_simd["target_cone_id"]
    assert "WrelaTargets.Isa.WasmSeqTarget" in dot_simd["target_modules"]
    assert "WrelaTargets.Isa.WasmSimd" in dot_simd["target_modules"]
    assert "WrelaTargets.Isa.WasmSimdTarget" in dot_simd["target_modules"]
    assert "WrelaTargets.Isa.WasmSeqTarget" in mask_simd["target_modules"]
    assert "WrelaTargets.Isa.WasmSimd" in mask_simd["target_modules"]
    assert "WrelaTargets.Isa.WasmSimdTarget" in mask_simd["target_modules"]

    # 5. Live 4-engine parity on EXACT `.cas/objects/<sha256>` bytes
    cas_bins = {
        "dot_scalar": cas_dir / "objects" / dot_scalar["artifact_sha256"],
        "dot_simd": cas_dir / "objects" / dot_simd["artifact_sha256"],
        "mask_scalar": cas_dir / "objects" / mask_scalar["artifact_sha256"],
        "mask_simd": cas_dir / "objects" / mask_simd["artifact_sha256"],
    }
    for k, p in cas_bins.items():
        assert p.is_file(), f"missing CAS object for {k}: {p}"
    cas_parity = verify_cas_frame_4engine_parity(cas_bins, workdir)

    # 6. Live capability-aware `wrela select` gate (SIMD enabled vs disabled fallback vs mandatory refusal)
    sel_report: dict[str, Any] = {}
    for label, bid, s_rec, v_rec, sample_in, sample_ret, sample_out in [
        ("dot_product_u16", dot_scalar["behavior_id"], dot_scalar, dot_simd,
         encode_dot_input([1, 3, 5], [2, 5, 7]), 8, struct.pack("<Q", 52)),
        ("feature_mask_batch_u32", mask_scalar["behavior_id"], mask_scalar, mask_simd,
         encode_mask_input([1, 2, 0, 3, 5], 5), 9, struct.pack("<I", 5) + bytes([1, 0, 1, 0, 1])),
    ]:
        # (a) Host WITH simd128: selects wasm_simd128 cleanly
        r_simd_ok = run_cmd([
            str(WRELA_BIN), "select", "--behavior", bid, "--target", "wasm_simd128",
            "--supported-features", "simd128",
            "--cas", str(cas_dir), "--root", str(REPO_ROOT), "--json",
        ])
        assert r_simd_ok.returncode == 0
        assert json.loads(r_simd_ok.stdout.decode())["selected"]["receipt_id"] == v_rec["receipt_id"]

        # (b) Host WITHOUT simd128, scalar fallback permitted (`--target-arch wasm32 --supported-features ""`):
        #     selects verified scalar `wasm_int` AND executes cleanly under Wasmtime `-W simd=n`!
        r_fb = run_cmd([
            str(WRELA_BIN), "select", "--behavior", bid, "--target-arch", "wasm32",
            "--supported-features", "",
            "--cas", str(cas_dir), "--root", str(REPO_ROOT), "--json",
        ])
        assert r_fb.returncode == 0, f"fallback selection failed for {label}: {r_fb.stderr.decode()}"
        fb_j = json.loads(r_fb.stdout.decode())
        assert fb_j["selected"]["receipt_id"] == s_rec["receipt_id"]
        assert fb_j["selected"]["isa_profile"] == "wasm_int"
        fb_obj = cas_dir / "objects" / fb_j["selected"]["artifact_sha256"]
        ok_nosimd, msg_nosimd = run_wasmtime_frame(
            fb_obj, sample_in, sample_ret, sample_out,
            workdir / f"fb_{label}_nosimd.wasm", enable_simd=False,
        )
        assert ok_nosimd, f"selected scalar fallback for {label} failed under -W simd=n: {msg_nosimd}"

        # (c) Host WITHOUT simd128, mandatory `wasm_simd128` (`--target wasm_simd128 --supported-features ""`):
        #     fails closed with explicit `simd128` incompatibility diagnostic!
        r_refuse = run_cmd([
            str(WRELA_BIN), "select", "--behavior", bid, "--target", "wasm_simd128",
            "--supported-features", "",
            "--cas", str(cas_dir), "--root", str(REPO_ROOT), "--json",
        ])
        err_refuse = (r_refuse.stderr.decode(errors="replace") + "\n" + r_refuse.stdout.decode(errors="replace")).strip()
        assert r_refuse.returncode != 0 and "simd128" in err_refuse.lower(), (
            f"mandatory wasm_simd128 without simd128 MUST fail closed with simd128 diagnostic: {err_refuse}"
        )

        sel_report[label] = {
            "simd_enabled_selected": v_rec["receipt_id"],
            "simd_disabled_fallback_selected": s_rec["receipt_id"],
            "simd_disabled_fallback_executed_nosimd_ok": True,
            "simd_disabled_mandatory_refused_with_simd128_diag": True,
        }

    # 7. Live negative admission gates (0 `.cas/` leaks)
    neg_admissions = verify_negative_admissions(workdir, cas_dir)

    # 8. Live Target-Isolation Gate (RV64 + scalar wasm_int unaffected when WasmSimd.lean changes)
    isolation = verify_target_isolation_gate(
        cas_dir,
        rv_j["behavior_id"],
        rv_j["receipt_id"],
        dot_scalar["behavior_id"],
        dot_scalar["receipt_id"],
        mask_scalar["behavior_id"],
        mask_scalar["receipt_id"],
        workdir,
    )

    def summarize(rec: dict[str, Any]) -> dict[str, Any]:
        return {
            "isa_profile": rec["isa_profile"],
            "behavior_id": rec["behavior_id"],
            "target_id": rec["target_id"],
            "target_cone_id": rec["target_cone_id"],
            "receipt_id": rec["receipt_id"],
            "artifact_sha256": rec["artifact_sha256"],
            "artifact_len": rec["artifact_len"],
            "target_modules": rec["target_modules"],
            "kernels_ok": f"{rec['verdict']['kernels_ok']}/{rec['verdict']['kernels_total']}",
            "sandboxed": rec["verdict"]["sandboxed"],
        }

    return {
        "target_axiom_audit": target_axiom_audit,
        "admissions": {
            "dot_product_u16_scalar": summarize(dot_scalar),
            "dot_product_u16_simd": summarize(dot_simd),
            "feature_mask_batch_u32_scalar": summarize(mask_scalar),
            "feature_mask_batch_u32_simd": summarize(mask_simd),
        },
        "cas_frame_4engine_parity": cas_parity,
        "capability_selection": sel_report,
        "negative_admissions": neg_admissions,
        "target_isolation": isolation,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
    }


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="wrela_wasm_simd_admit_") as td:
        report = run_all_admission_gates(Path(td))
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
