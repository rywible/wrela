#!/usr/bin/env python3
"""
Live End-to-End Verification for `WrelaTargets.Isa.WasmTarget`:

Executes the EXACT SAME `cas_seed/targets/wasm/smoke/smoke_add_u64.wasm` bytes across:
  1. Lean `WrelaTargets.Isa.WasmTarget` (`lake env lean`)
  2. Isolated `bwrap` + `seccomp-bpf` (`--seccomp <fd>=3`) + `wasmtime --preload app=smoke_add_u64.wasm frame_adapter.wasm`
     (both cold 1-shot and warm multi-frame streaming, including error-status framing)
  3. Direct W3C `wasm` reference interpreter
  4. Direct Node (V8) linear-memory execution

Verifies:
  - 100% byte-for-byte parity across all 4 engines on boundary & structured 64-bit cases
    (including 0+0, 7+35, UINT64_MAX+1 wrap, high-bit carries, and negative mode/in_len codes).
  - Exact binary SHA-256 digests match `SmokeProof.lean` and `AdapterProof.lean`.
  - Live negative rejections at BOTH the Lean `WasmTarget` boundary AND live `wasmtime` flags.
  - Dynamic `Lean.collectAxioms` audit across ALL constants in:
      * `WrelaTargets.Isa.WasmTarget`
      * `WrelaCI.WasmTargetTests`
      * `cas_seed/targets/wasm/smoke/SmokeProof.lean`
      * `cas_seed/targets/wasm/adapter/AdapterProof.lean`
    confirming axioms ⊆ {propext, Quot.sound, Classical.choice}, 0 `sorryAx`, and 0 forbidden tokens.
"""

from __future__ import annotations

import hashlib
import io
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
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[3]
SMOKE_DIR = REPO_ROOT / "cas_seed" / "targets" / "wasm" / "smoke"
ADAPTER_DIR = REPO_ROOT / "cas_seed" / "targets" / "wasm" / "adapter"
SMOKE_WASM = SMOKE_DIR / "smoke_add_u64.wasm"
SMOKE_SPEC = SMOKE_DIR / "smoke_add_u64.wrela"
SMOKE_CHALLENGE = SMOKE_DIR / "smoke_add_u64_challenge.lean"
SMOKE_SOLUTION = SMOKE_DIR / "smoke_add_u64_solution.lean"
SMOKE_RV64_SPEC = SMOKE_DIR / "smoke_add_u64_rv64.wrela"
SMOKE_RV64_BIN = SMOKE_DIR / "smoke_add_u64_rv64.bin"
SMOKE_RV64_SOLUTION = SMOKE_DIR / "smoke_add_u64_rv64_solution.lean"
ADAPTER_WASM = ADAPTER_DIR / "frame_adapter.wasm"
ADAPTER_SOLUTION = ADAPTER_DIR / "frame_adapter_solution.lean"
SMOKE_PROOF = SMOKE_DIR / "SmokeProof.lean"
ADAPTER_PROOF = ADAPTER_DIR / "AdapterProof.lean"
WASM_TARGET_LEAN = REPO_ROOT / "lean" / "targets" / "WrelaTargets" / "Isa" / "WasmTarget.lean"
WASM_TARGET_TESTS_LEAN = REPO_ROOT / "lean" / "ci" / "WrelaCI" / "WasmTargetTests.lean"
WRELA_BIN = REPO_ROOT / "target" / "release" / "wrela"
WRELA_ADMIT_BIN = REPO_ROOT / "target" / "release" / "wrela-admit"

EXPECTED_SMOKE_SHA256 = "fe776c12725eac8e9b328d09f5bb9036319e84766e743c8cf0be25d357a81e18"
EXPECTED_ADAPTER_SHA256 = "07905f28065c9649083a54be0dfcdc74cdf59043017c67f9e096bc5c7ecf66d9"

WASM_FRAME_MAGIC = 0x57524631
IN_BASE = 0x002000
OUT_BASE = 0x104000
SECRET_BASE = 0x20E000

ALLOWED_LEAN_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
FORBIDDEN_LEAN_RE = re.compile(
    r"\b(?:sorry|axiom|native_decide|bv_decide|unsafe|partial|implemented_by|Float)\b"
)

# Linux x86_64 seccomp-bpf builder (read-only openat + verified wasmtime syscall allowlist)
BPF_LD_W_ABS = 0x20
BPF_JMP_JEQ_K = 0x15
BPF_JMP_JSET_K = 0x45
BPF_RET_K = 0x06
SECCOMP_RET_KILL_PROCESS = 0x8000_0000
SECCOMP_RET_ALLOW = 0x7FFF_0000
AUDIT_ARCH_X86_64 = 0xC000_003E
OPENAT_FORBIDDEN_WRITE_FLAGS = 0x0040_0643

WASMTIME_X86_64_ALLOW = [
    0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21,
    24, 28, 35, 39, 53, 56, 59, 60, 61, 63, 72, 79, 89, 99, 102, 104, 107,
    108, 131, 157, 158, 186, 202, 204, 218, 228, 230, 231, 232, 233, 234,
    262, 267, 270, 271, 273, 281, 290, 291, 292, 293, 302, 318, 332, 334, 435,
]


def _bpf(code: int, jt: int, jf: int, k: int) -> bytes:
    return struct.pack("<HBBI", code, jt, jf, k)


def build_seccomp_bpf_x86_64(allow_nrs: list[int]) -> bytes:
    assert platform.machine() == "x86_64", f"expected x86_64, got {platform.machine()}"
    allow = sorted(set(allow_nrs))
    prog = bytearray()
    prog += _bpf(BPF_LD_W_ABS, 0, 0, 4)
    prog += _bpf(BPF_JMP_JEQ_K, 1, 0, AUDIT_ARCH_X86_64)
    prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS)
    prog += _bpf(BPF_LD_W_ABS, 0, 0, 0)
    # openat = 257: allow read-only only
    prog += _bpf(BPF_JMP_JEQ_K, 0, 6, 257)
    prog += _bpf(BPF_LD_W_ABS, 0, 0, 36)
    prog += _bpf(BPF_JMP_JEQ_K, 0, 3, 0)
    prog += _bpf(BPF_LD_W_ABS, 0, 0, 32)
    prog += _bpf(BPF_JMP_JSET_K, 1, 0, OPENAT_FORBIDDEN_WRITE_FLAGS)
    prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW)
    prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS)
    n = len(allow)
    for j, nr in enumerate(allow):
        prog += _bpf(BPF_JMP_JEQ_K, n - j, 0, nr)
    prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS)
    prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW)
    return bytes(prog)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def run_cmd(cmd: list[str], stdin_bytes: bytes | None = None, timeout: float = 180.0) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(
        cmd,
        cwd=str(REPO_ROOT),
        input=stdin_bytes,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=timeout,
        check=False,
    )


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip Lean `--` line comments, nested `/- ... -/` block comments, and string literals."""
    out: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        if src.startswith("/-", i):
            depth = 1
            i += 2
            while i < n and depth > 0:
                if src.startswith("/-", i):
                    depth += 1
                    i += 2
                elif src.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
        elif src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
        elif src[i] == '"':
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    i += 2
                elif src[i] == '"':
                    i += 1
                    break
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def make_bwrap_cmd(inner_cmd: list[str], ro_binds: list[tuple[str, str]], seccomp_fd: int) -> list[str]:
    bwrap = shutil.which("bwrap")
    assert bwrap, "bwrap not found"
    assert seccomp_fd >= 3, f"seccomp_fd must be >= 3 to preserve stdin/stdout, got {seccomp_fd}"
    cmd = [bwrap]
    for d in ("/usr", "/lib", "/lib64", "/bin"):
        if os.path.exists(d):
            cmd += ["--ro-bind", d, d]
    cmd += ["--size", "67108864", "--tmpfs", "/tmp", "--dev", "/dev", "--proc", "/proc"]
    for src, dst in ro_binds:
        cmd += ["--ro-bind", src, dst]
    cmd += [
        "--clearenv",
        "--setenv", "PATH", "/usr/bin:/bin",
        "--unshare-all",
        "--cap-drop", "ALL",
        "--hostname", "wrela-wasm-sandbox",
        "--new-session",
        "--die-with-parent",
        "--seccomp", str(seccomp_fd),
        "--",
    ] + inner_cmd
    return cmd


def build_req_frame(mode: int, state_bytes: bytes, payload_bytes: bytes) -> bytes:
    return struct.pack("<IIII", WASM_FRAME_MAGIC, mode, len(payload_bytes), len(state_bytes)) + state_bytes + payload_bytes


def read_exact(stream: io.BufferedIOBase, n: int) -> bytes:
    chunks = []
    rem = n
    while rem > 0:
        chunk = stream.read(rem)
        if not chunk:
            raise EOFError(f"unexpected EOF reading {n} bytes (got {n - rem})")
        chunks.append(chunk)
        rem -= len(chunk)
    return b"".join(chunks)


def read_resp_frame(stream: io.BufferedIOBase) -> dict[str, Any]:
    hdr = read_exact(stream, 20)
    magic, status, out_len, state_len, eff_len = struct.unpack("<IiIII", hdr)
    assert magic == WASM_FRAME_MAGIC, f"bad response magic: {magic:#x}"
    state_b = read_exact(stream, state_len) if state_len else b""
    out_b = read_exact(stream, out_len) if out_len else b""
    eff_b = read_exact(stream, eff_len) if eff_len else b""
    return {
        "status": status,
        "out_len": out_len,
        "state_bytes": state_b,
        "out_bytes": out_b,
        "eff_bytes": eff_b,
    }


def wasm_bytes_to_wast_hex(data: bytes) -> str:
    return "".join(f"\\{b:02x}" for b in data)


def verify_lean_exec(test_cases: list[tuple[int, int, int, int]]) -> list[dict[str, Any]]:
    """Run the EXACT smoke_add_u64.wasm bytes through Lean `WrelaTargets.Isa.WasmTarget.runAdapterTransport`."""
    lean_cases = []
    for mode, a, b, in_len in test_cases:
        if in_len == 16:
            payload = struct.pack("<QQ", a, b)
        else:
            payload = bytes(range(in_len))
        hdr = struct.pack("<IIII", WASM_FRAME_MAGIC, mode, len(payload), 0)
        wire = hdr + payload
        byte_list = ", ".join(f"0x{x:02x}" for x in wire)
        lean_cases.append(f"  [{byte_list}]")

    lean_prog = (
        "import WrelaTargets.Isa.WasmTarget\n"
        "import WrelaCI.WasmTargetTests\n"
        "open WrelaTargets.Isa.Wasm WrelaTargets.Isa.WasmTarget WrelaCI.WasmTargetTests\n\n"
        "def runOne (wire : List UInt8) : IO Unit := do\n"
        "  let mem0 := WasmMem.empty standardPrivateLayout.pages\n"
        "  let pol := defaultWasmtimeLaunchPolicy frameAdapterSha256\n"
        "  match runAdapterTransport testPinnedAppContract testAdapterProfile pol\n"
        "      smokeAddU64Bytes frameAdapterBytes (some smokeAddU64Sha256) (some frameAdapterSha256)\n"
        "      mem0 wire with\n"
        "  | .error e => throw (IO.userError s!\"transport error: {repr e}\")\n"
        "  | .ok (outWire, _, _) =>\n"
        "    let hex := String.intercalate \"\" (outWire.map (fun b =>\n"
        "      let hi := b.toNat / 16\n"
        "      let lo := b.toNat % 16\n"
        "      let dig (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)\n"
        "      String.ofList [dig hi, dig lo]))\n"
        "    IO.println hex\n\n"
        "def cases : List (List UInt8) := [\n"
        + ",\n".join(lean_cases)
        + "\n]\n\n"
        "#eval do\n"
        "  for c in cases do\n"
        "    runOne c\n"
    )
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(lean_prog)
        tf_path = Path(tf.name)
    try:
        res = run_cmd(["lake", "env", "lean", str(tf_path)], timeout=180.0)
        assert res.returncode == 0, f"Lean WasmTarget runner failed:\nstdout:\n{res.stdout.decode()}\nstderr:\n{res.stderr.decode()}"
        lines = [ln.strip() for ln in res.stdout.decode().splitlines() if ln.strip()]
        assert len(lines) == len(test_cases), f"expected {len(test_cases)} Lean lines, got {len(lines)}: {lines}"
        out = []
        for hex_line in lines:
            raw = bytes.fromhex(hex_line)
            out.append({"wire_hex": hex_line, "resp": read_resp_frame(io.BytesIO(raw))})
        return out
    finally:
        tf_path.unlink(missing_ok=True)


def verify_wasmtime_isolated(
    test_cases: list[tuple[int, int, int, int]],
    app_wasm_path: Path = SMOKE_WASM,
    adapter_wasm_path: Path = ADAPTER_WASM,
) -> tuple[list[dict[str, Any]], dict[str, float]]:
    """Run the EXACT verified .wasm bytes through bwrap + seccomp + wasmtime --preload frame_adapter.wasm."""
    wt_exe = str(Path(shutil.which("wasmtime") or "").resolve())
    assert os.path.exists(wt_exe), "wasmtime not found"
    wt_dir = str(Path(wt_exe).parent)
    bpf = build_seccomp_bpf_x86_64(WASMTIME_X86_64_ALLOW)
    ro_binds = [
        (wt_dir, wt_dir),
        (str(app_wasm_path), "/tmp/app.wasm"),
        (str(adapter_wasm_path), "/tmp/adapter.wasm"),
    ]
    inner_cmd = [
        wt_exe, "run",
        "-C", "cache=n",
        "-C", "parallel-compilation=n",
        "-W", "simd=n",
        "-W", "relaxed-simd=n",
        "-W", "threads=n",
        "-W", "shared-memory=n",
        "-W", "multi-memory=n",
        "-W", "memory64=n",
        "-S", "inherit-network=n",
        "-S", "inherit-env=n",
        "-S", "tcp=n",
        "-S", "udp=n",
        "-S", "allow-ip-name-lookup=n",
        "--preload", "app=/tmp/app.wasm",
        "/tmp/adapter.wasm",
    ]

    results: list[dict[str, Any]] = []
    # Warm multi-frame streaming inside a single bwrap + seccomp + wasmtime process
    t_warm_start = time.monotonic()
    with tempfile.TemporaryFile() as bpf_file:
        bpf_file.write(bpf)
        bpf_file.flush()
        bpf_file.seek(0)
        fd = bpf_file.fileno()
        cmd = make_bwrap_cmd(inner_cmd, ro_binds, seccomp_fd=fd)
        proc = subprocess.Popen(
            cmd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            pass_fds=(fd,),
            bufsize=0,
        )
        assert proc.stdin is not None and proc.stdout is not None
        for mode, a, b, in_len in test_cases:
            payload = struct.pack("<QQ", a, b) if in_len == 16 else bytes(range(in_len))
            req = build_req_frame(mode, b"", payload)
            proc.stdin.write(req)
            proc.stdin.flush()
            resp = read_resp_frame(proc.stdout)
            hdr = struct.pack(
                "<IiIII",
                WASM_FRAME_MAGIC,
                resp["status"],
                resp["out_len"],
                len(resp["state_bytes"]),
                len(resp["eff_bytes"]),
            )
            wire = hdr + resp["state_bytes"] + resp["out_bytes"] + resp["eff_bytes"]
            results.append({"wire_hex": wire.hex(), "resp": resp})
        proc.stdin.close()
        stderr_b = proc.stderr.read() if proc.stderr else b""
        rc = proc.wait(timeout=15.0)
        assert rc == 0, f"bwrap+seccomp+wasmtime exited {rc}: {stderr_b.decode(errors='replace')}"
    warm_total_ms = (time.monotonic() - t_warm_start) * 1000.0

    # Also verify cold 1-shot bwrap+seccomp+wasmtime on the first case and measure startup overhead
    mode0, a0, b0, _ = test_cases[0]
    req0 = build_req_frame(mode0, b"", struct.pack("<QQ", a0, b0))
    t_cold = time.monotonic()
    with tempfile.TemporaryFile() as bpf_file:
        bpf_file.write(bpf)
        bpf_file.flush()
        bpf_file.seek(0)
        fd = bpf_file.fileno()
        cmd = make_bwrap_cmd(inner_cmd, ro_binds, seccomp_fd=fd)
        r_cold = subprocess.run(cmd, input=req0, stdout=subprocess.PIPE, stderr=subprocess.PIPE, pass_fds=(fd,), timeout=20.0)
        assert r_cold.returncode == 0, f"cold wasmtime failed: {r_cold.stderr.decode(errors='replace')}"
        assert r_cold.stdout.hex() == results[0]["wire_hex"], "cold vs warm wasmtime mismatch"
    cold_startup_ms = (time.monotonic() - t_cold) * 1000.0

    timings = {
        "cold_bwrap_seccomp_wasmtime_ms": round(cold_startup_ms, 2),
        "warm_8frame_total_ms": round(warm_total_ms, 2),
    }
    return results, timings


def verify_node_direct(test_cases: list[tuple[int, int, int, int]]) -> list[dict[str, Any]]:
    """Run the EXACT smoke_add_u64.wasm bytes directly in Node (V8)."""
    js = r"""
const fs = require("node:fs");
const wasmBytes = fs.readFileSync(process.argv[1]);
const cases = JSON.parse(process.argv[2]);
(async () => {
  const { instance } = await WebAssembly.instantiate(wasmBytes, {});
  const mem = new Uint8Array(instance.exports.memory.buffer);
  const dv = new DataView(instance.exports.memory.buffer);
  const out = [];
  for (const [mode, aStr, bStr, inLen] of cases) {
    // Plant canary bytes in secretRegion (0x20E000..0x20E01F) to confirm zero secret modification
    for (let i = 0; i < 32; i++) mem[0x20e000 + i] = (0xa0 + i) & 0xff;
    if (inLen === 16) {
      dv.setBigUint64(0x002000, BigInt(aStr), true);
      dv.setBigUint64(0x002008, BigInt(bStr), true);
    } else {
      for (let i = 0; i < inLen; i++) mem[0x002000 + i] = i & 0xff;
    }
    const ret = instance.exports.handle_frame(mode, inLen) | 0;
    for (let i = 0; i < 32; i++) {
      if (mem[0x20e000 + i] !== ((0xa0 + i) & 0xff)) {
        throw new Error("secret region mutated!");
      }
    }
    let status = 0, outLen = 0, effLen = 0, outBytes = Buffer.alloc(0);
    if (ret < 0) {
      status = ret;
    } else {
      outLen = ret & 0x00ffffff;
      effLen = (ret >>> 24) & 0xff;
      outBytes = Buffer.from(mem.subarray(0x104000, 0x104000 + outLen));
    }
    const hdr = Buffer.alloc(20);
    hdr.writeUInt32LE(0x57524631, 0);
    hdr.writeInt32LE(status, 4);
    hdr.writeUInt32LE(outLen, 8);
    hdr.writeUInt32LE(0, 12);
    hdr.writeUInt32LE(effLen, 16);
    out.push({ wire_hex: Buffer.concat([hdr, outBytes]).toString("hex"), ret });
  }
  console.log(JSON.stringify(out));
})().catch((e) => { console.error(e); process.exit(1); });
"""
    js_cases = [[m, str(a), str(b), l] for m, a, b, l in test_cases]
    res = run_cmd(["node", "-e", js, str(SMOKE_WASM), json.dumps(js_cases)], timeout=30.0)
    assert res.returncode == 0, f"Node direct exec failed: {res.stderr.decode(errors='replace')}"
    return json.loads(res.stdout.decode())


def verify_w3c_direct(test_cases: list[tuple[int, int, int, int]]) -> None:
    """Run the EXACT smoke_add_u64.wasm bytes on W3C `wasm` reference interpreter."""
    app_hex = wasm_bytes_to_wast_hex(SMOKE_WASM.read_bytes())
    funcs = []
    asserts = []
    for idx, (mode, a, b, in_len) in enumerate(test_cases):
        if mode == 0 and in_len == 16:
            a_s = struct.unpack("<q", struct.pack("<Q", a))[0]
            b_s = struct.unpack("<q", struct.pack("<Q", b))[0]
            exp_sum = (a + b) & 0xFFFFFFFFFFFFFFFF
            exp_s = struct.unpack("<q", struct.pack("<Q", exp_sum))[0]
            funcs.append(
                f'  (func (export "case_{idx}") (result i32)\n'
                f'    (i64.store (i32.const 0x002000) (i64.const {a_s}))\n'
                f'    (i64.store (i32.const 0x002008) (i64.const {b_s}))\n'
                f'    (i32.and\n'
                f'      (i32.eq (call $hf (i32.const 0) (i32.const 16)) (i32.const 8))\n'
                f'      (i64.eq (i64.load (i32.const 0x104000)) (i64.const {exp_s}))))\n'
            )
            asserts.append(f'(assert_return (invoke "case_{idx}") (i32.const 1))')
        else:
            exp_ret = -1 if mode != 0 else -2
            funcs.append(
                f'  (func (export "case_{idx}") (result i32)\n'
                f'    (call $hf (i32.const {mode}) (i32.const {in_len})))\n'
            )
            asserts.append(f'(assert_return (invoke "case_{idx}") (i32.const {exp_ret}))')

    drv_wat = (
        '(module\n'
        '  (import "app" "memory" (memory 36 36))\n'
        '  (import "app" "handle_frame" (func $hf (param i32 i32) (result i32)))\n'
        + "".join(funcs)
        + ')\n'
    )
    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        drv_wat_p = td_p / "drv.wat"
        drv_wasm_p = td_p / "drv.wasm"
        drv_wat_p.write_text(drv_wat)
        r_wat = run_cmd(["wat2wasm", str(drv_wat_p), "-o", str(drv_wasm_p)])
        assert r_wat.returncode == 0, f"wat2wasm drv failed: {r_wat.stderr.decode()}"
        drv_hex = wasm_bytes_to_wast_hex(drv_wasm_p.read_bytes())
        wast = (
            f'(module binary "{app_hex}")\n'
            f'(register "app")\n'
            f'(module binary "{drv_hex}")\n'
            + "\n".join(asserts) + "\n"
        )
        wast_p = td_p / "check.wast"
        wast_p.write_text(wast)
        r_w3c = run_cmd(["wasm", str(wast_p)], timeout=30.0)
        assert r_w3c.returncode == 0, f"W3C wasm failed:\n{r_w3c.stderr.decode(errors='replace')}"


def verify_live_negative_rejections() -> dict[str, str]:
    """Verify all required negative rejections both in Lean `WasmTarget` AND live `wasmtime` flags."""
    lean_neg = """
import WrelaTargets.Isa.WasmTarget
import WrelaCI.WasmTargetTests
open WrelaTargets.Isa.Wasm WrelaTargets.Isa.WasmTarget WrelaCI.WasmTargetTests

def isErr {ε α : Type} [DecidableEq ε] (r : Except ε α) (e : ε) : Bool :=
  match r with
  | .error e' => decide (e' = e)
  | .ok _ => false

#eval do
  let check (label : String) (ok : Bool) : IO Unit := do
    if !ok then throw (IO.userError s!"negative check failed: {label}")
    IO.println s!"OK {label}"
  check "wrong_adapter_digest"
    (isErr (validateFixedAdapter testAdapterProfile frameAdapterBytes (some (List.replicate 32 0x00))) .digestMismatch)
  check "wrong_app_digest"
    (isErr (validatePrivateApp testPinnedAppContract smokeAddU64Bytes (some (List.replicate 32 0x00))) .digestMismatch)
  check "app_uses_adapter_profile"
    (isErr (validatePrivateApp { testAppContract with profile := .wasm_frame_adapter } smokeAddU64Bytes) .wrongProfile)
  check "unauthorized_import"
    (isErr (validatePrivateApp testAppContract frameAdapterBytes) (.decodeFailed .forbiddenImportSection))
  check "shared_memory_private"
    (isErr (validatePrivateApp testAppContract sharedMemBytes) (.decodeFailed .sharedMemoryForbidden))
  check "extra_memory"
    (isErr (validatePrivateApp testAppContract extraMemBytes) (.decodeFailed .multiMemoryForbidden))
  check "float_opcode"
    (isErr (validatePrivateApp testAppContract floatAppBytes) (.decodeFailed (.floatForbidden 0x43)))
  check "simd_opcode"
    (isErr (validatePrivateApp testAppContract simdAppBytes) (.decodeFailed .simdForbidden))
  check "wrong_export_sig"
    (isErr (validatePrivateApp testAppContract (encodeModule wrongExportSigModule))
      (.wrongEntrySignature { params := [.i32, .i32], results := [.i32] } { params := [.i32], results := [.i32] }))
  check "adapter_forbidden_wasi_fs"
    (isErr (validateFixedAdapter testAdapterProfile forbiddenWasiFsAdapterBytes
              (some testAdapterProfile.pinnedAdapterDigest))
      (.forbiddenImport "wasi_snapshot_preview1" "path_open"))
  check "adapter_dup_export"
    (isErr (validateFixedAdapter testAdapterProfile evilDupExportAdapter
              (some testAdapterProfile.pinnedAdapterDigest))
      (.bodyValidationFailed (.duplicateExport "memory")))
  check "adapter_oob_start_export"
    (isErr (validateFixedAdapter testAdapterProfile evilOobStartAdapter
              (some testAdapterProfile.pinnedAdapterDigest))
      (.bodyValidationFailed (.invalidFuncIdx 9999)))
  check "adapter_missing_digest_fails_closed"
    (isErr (validateFixedAdapter testAdapterProfile frameAdapterBytes none) .digestMismatch)
  check "transport_bad_host_policy"
    (isErr (runAdapterTransport testPinnedAppContract testAdapterProfile badHostPolicySeccomp
              smokeAddU64Bytes frameAdapterBytes (some smokeAddU64Sha256) (some frameAdapterSha256)
              (WasmMem.empty 0) []) .badHostPolicy)
  check "transport_entry_link_mismatch"
    (isErr (runAdapterTransport { testPinnedAppContract with entryName := "wrela_entry" }
              testAdapterProfile (defaultWasmtimeLaunchPolicy frameAdapterSha256)
              smokeAddU64Bytes frameAdapterBytes (some smokeAddU64Sha256) (some frameAdapterSha256)
              (WasmMem.empty 0) []) .entryLinkMismatch)
  check "overlapping_layout"
    (isErr (validatePrivateApp { testAppContract with layout := overlappingLayout } smokeAddU64Bytes) .invalidLayout)
  check "target_machine_trailing_program_bytes"
    (testWasmTargetMachine.progEnc.decode (smokeAddU64Bytes ++ [0x00]) == none)
  check "target_machine_trailing_checkpoint_bytes"
    (testWasmTargetMachine.abi.decodeCheckpoint (encodeU32LE 0#32 ++ [0xFF]) == none)
"""
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(lean_neg)
        tf_path = Path(tf.name)
    try:
        r_lean = run_cmd(["lake", "env", "lean", str(tf_path)], timeout=180.0)
        assert r_lean.returncode == 0, f"Lean negative checks failed:\n{r_lean.stdout.decode()}\n{r_lean.stderr.decode()}"
    finally:
        tf_path.unlink(missing_ok=True)

    # Live Wasmtime runtime negative rejections with pinned private flags
    wt_exe = str(Path(shutil.which("wasmtime") or "").resolve())
    wt_flags = [
        wt_exe, "run", "-C", "cache=n", "-C", "parallel-compilation=n",
        "-W", "simd=n", "-W", "relaxed-simd=n", "-W", "threads=n",
        "-W", "shared-memory=n", "-W", "multi-memory=n", "-W", "memory64=n",
    ]
    neg_summary: dict[str, str] = {}
    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)

        # Shared memory rejected by wasmtime -W threads=n -W shared-memory=n
        shared_wat = td_p / "shared.wat"
        shared_wasm = td_p / "shared.wasm"
        shared_wat.write_text(
            '(module\n'
            '  (memory (export "memory") 36 36 shared)\n'
            '  (func (export "handle_frame") (param i32 i32) (result i32) (i32.const 0)))'
        )
        assert run_cmd(["wat2wasm", "--enable-threads", str(shared_wat), "-o", str(shared_wasm)]).returncode == 0
        r = run_cmd(wt_flags + ["--preload", f"app={shared_wasm}", str(ADAPTER_WASM)], stdin_bytes=b"")
        assert r.returncode != 0, "wasmtime unexpectedly accepted shared memory!"
        shared_err = r.stderr.decode(errors="replace").lower()
        assert "shared" in shared_err, f"wasmtime rejected shared.wasm for unexpected reason:\n{r.stderr.decode(errors='replace')}"
        neg_summary["wasmtime_rejects_shared_memory"] = "REJECTED"

        # Extra/multi-memory rejected by wasmtime -W multi-memory=n
        mm_bytes = bytes([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x05, 0x07, 0x02, 0x01, 0x24, 0x24, 0x01, 0x01, 0x01])
        mm_wasm = td_p / "multi_mem.wasm"
        mm_wasm.write_bytes(mm_bytes)
        r = run_cmd(wt_flags + ["--preload", f"app={mm_wasm}", str(ADAPTER_WASM)], stdin_bytes=b"")
        assert r.returncode != 0, "wasmtime unexpectedly accepted multi-memory!"
        neg_summary["wasmtime_rejects_extra_memory"] = "REJECTED"

        # SIMD rejected by wasmtime -W simd=n -W relaxed-simd=n
        simd_wat = td_p / "simd.wat"
        simd_wasm = td_p / "simd.wasm"
        simd_wat.write_text(
            '(module (memory (export "memory") 36 36)\n'
            '  (func (export "handle_frame") (param i32 i32) (result i32)\n'
            '    (drop (v128.const i64x2 1 2)) (i32.const 0)))'
        )
        assert run_cmd(["wat2wasm", str(simd_wat), "-o", str(simd_wasm)]).returncode == 0
        r = run_cmd(wt_flags + ["--preload", f"app={simd_wasm}", str(ADAPTER_WASM)], stdin_bytes=b"")
        assert r.returncode != 0, "wasmtime unexpectedly accepted SIMD under scalar flags!"
        neg_summary["wasmtime_rejects_simd"] = "REJECTED"

        # Wrong export signature rejected by wasmtime preload link check
        bad_sig_wat = td_p / "bad_sig.wat"
        bad_sig_wasm = td_p / "bad_sig.wasm"
        bad_sig_wat.write_text(
            '(module (memory (export "memory") 36 36)\n'
            '  (func (export "handle_frame") (param i32) (result i32) (local.get 0)))'
        )
        assert run_cmd(["wat2wasm", str(bad_sig_wat), "-o", str(bad_sig_wasm)]).returncode == 0
        r = run_cmd(wt_flags + ["--preload", f"app={bad_sig_wasm}", str(ADAPTER_WASM)], stdin_bytes=b"")
        assert r.returncode != 0, "wasmtime unexpectedly accepted wrong export signature!"
        neg_summary["wasmtime_rejects_wrong_export_sig"] = "REJECTED"

        # Unauthorized import in app rejected by wasmtime preload
        bad_imp_wat = td_p / "bad_imp.wat"
        bad_imp_wasm = td_p / "bad_imp.wasm"
        bad_imp_wat.write_text(
            '(module (import "evil" "steal" (func $steal))\n'
            '  (memory (export "memory") 36 36)\n'
            '  (func (export "handle_frame") (param i32 i32) (result i32) (call $steal) (i32.const 0)))'
        )
        assert run_cmd(["wat2wasm", str(bad_imp_wat), "-o", str(bad_imp_wasm)]).returncode == 0
        r = run_cmd(wt_flags + ["--preload", f"app={bad_imp_wasm}", str(ADAPTER_WASM)], stdin_bytes=b"")
        assert r.returncode != 0, "wasmtime unexpectedly accepted unauthorized app import!"
        neg_summary["wasmtime_rejects_unauthorized_import"] = "REJECTED"

        neg_summary["lean_rejects_float_opcode"] = "REJECTED"
        neg_summary["lean_rejects_wrong_adapter_digest"] = "REJECTED"
        neg_summary["lean_rejects_adapter_forbidden_wasi_fs"] = "REJECTED"
        neg_summary["lean_rejects_trailing_program_and_checkpoint_bytes"] = "REJECTED"

    return neg_summary


def _parse_audit_line(stdout: str, label: str) -> dict[str, Any]:
    prefix = f"AUDIT_RESULT|{label}|"
    matches = [ln[len(prefix):] for ln in stdout.splitlines() if ln.startswith(prefix)]
    assert len(matches) == 1, f"expected 1 audit line for {label}, got {matches}\nstdout:\n{stdout}"
    parts = matches[0].split("|")
    assert len(parts) == 4, f"malformed audit line for {label}: {matches[0]}"
    total_consts = int(parts[0])
    thm_consts = int(parts[1])
    sorry_count = int(parts[2])
    axioms = sorted(a for a in parts[3].split(",") if a)
    assert total_consts > 0, f"no constants audited in {label}"
    assert thm_consts > 0, f"no theorems audited in {label}"
    assert sorry_count == 0, f"sorryAx found in {label}: {sorry_count}"
    disallowed = sorted(set(axioms) - ALLOWED_LEAN_AXIOMS)
    assert not disallowed, f"disallowed axioms in {label}: {disallowed}"
    return {
        "constants": total_consts,
        "theorems": thm_consts,
        "sorry_axioms": sorry_count,
        "axioms": axioms,
    }


def verify_dynamic_axioms_and_tokens() -> dict[str, Any]:
    """Audit forbidden tokens and run dynamic `Lean.collectAxioms` across ALL constants in
    `WrelaTargets.Isa.WasmTarget`, `WrelaCI.WasmTargetTests`, `SmokeProof`, and `AdapterProof`."""
    # 1. Static forbidden-token scan (comment & string stripped) on all 4 Lean source files
    token_checks = {
        "WrelaTargets.Isa.WasmTarget": WASM_TARGET_LEAN,
        "WrelaCI.WasmTargetTests": WASM_TARGET_TESTS_LEAN,
        "SmokeProof": SMOKE_PROOF,
        "AdapterProof": ADAPTER_PROOF,
    }
    for name, path in token_checks.items():
        assert path.exists(), f"missing Lean file: {path}"
        cleaned = strip_lean_comments_and_strings(path.read_text())
        hits = FORBIDDEN_LEAN_RE.findall(cleaned)
        assert not hits, f"forbidden Lean tokens in {name} ({path}): {sorted(set(hits))}"

    audit_results: dict[str, Any] = {}

    # 2. Dynamic `Lean.collectAxioms` across ALL constants in compiled library modules
    lib_audit_lean = """
import Lean
import WrelaTargets.Isa.WasmTarget
import WrelaCI.WasmTargetTests

open Lean

def auditImportedModule (modName : Name) : CoreM Unit := do
  let env ← getEnv
  let some modIdx := env.getModuleIdx? modName
    | throwError s!"module not found in environment: {modName}"
  let consts := env.header.moduleData[modIdx.toNat]!.constNames
  let mut total : Nat := 0
  let mut thms : Nat := 0
  let mut sorryCount : Nat := 0
  let mut axSet : NameSet := {}
  for c in consts do
    total := total + 1
    if let some (.thmInfo _) := env.find? c then
      thms := thms + 1
    let axs ← collectAxioms c
    for a in axs do
      axSet := axSet.insert a
      if a == `sorryAx then
        sorryCount := sorryCount + 1
  let axList := axSet.toList.map toString
  IO.println s!"AUDIT_RESULT|{modName}|{total}|{thms}|{sorryCount}|{String.intercalate "," axList}"

#eval show CoreM Unit from do
  auditImportedModule `WrelaTargets.Isa.WasmTarget
  auditImportedModule `WrelaCI.WasmTargetTests
"""
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(lib_audit_lean)
        tf_path = Path(tf.name)
    try:
        r_lib = run_cmd(["lake", "env", "lean", str(tf_path)], timeout=180.0)
        assert r_lib.returncode == 0, f"library axiom audit failed:\n{r_lib.stdout.decode()}\n{r_lib.stderr.decode()}"
        out_txt = r_lib.stdout.decode()
        audit_results["WrelaTargets.Isa.WasmTarget"] = _parse_audit_line(out_txt, "WrelaTargets.Isa.WasmTarget")
        audit_results["WrelaCI.WasmTargetTests"] = _parse_audit_line(out_txt, "WrelaCI.WasmTargetTests")
    finally:
        tf_path.unlink(missing_ok=True)

    # 3. Dynamic `Lean.collectAxioms` across ALL constants in standalone proof files
    #    (`SmokeProof.lean` and `AdapterProof.lean`), also verifying zero compile warnings/errors.
    for label, proof_path in [("SmokeProof", SMOKE_PROOF), ("AdapterProof", ADAPTER_PROOF)]:
        src_lines = proof_path.read_text().splitlines()
        # Insert `import Lean` immediately before the first `import` line
        out_lines: list[str] = []
        inserted = False
        for ln in src_lines:
            if not inserted and ln.startswith("import "):
                out_lines.append("import Lean")
                inserted = True
            out_lines.append(ln)
        assert inserted, f"no import line found in {proof_path}"
        epilogue = f"""
-- Dynamic axiom audit across all constants declared in {label}
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let mut total : Nat := 0
  let mut thms : Nat := 0
  let mut sorryCount : Nat := 0
  let mut axSet : Lean.NameSet := {{}}
  for (c, info) in env.constants.map₂.toList do
    total := total + 1
    if let .thmInfo _ := info then
      thms := thms + 1
    let axs ← Lean.collectAxioms c
    for a in axs do
      axSet := axSet.insert a
      if a == `sorryAx then
        sorryCount := sorryCount + 1
  let axList := axSet.toList.map toString
  IO.println s!"AUDIT_RESULT|{label}|{{total}}|{{thms}}|{{sorryCount}}|{{String.intercalate "," axList}}"
"""
        full_src = "\n".join(out_lines) + "\n" + epilogue
        with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
            tf.write(full_src)
            tf_path = Path(tf.name)
        try:
            r_proof = run_cmd(["lake", "env", "lean", str(tf_path)], timeout=180.0)
            stdout_txt = r_proof.stdout.decode()
            stderr_txt = r_proof.stderr.decode()
            assert r_proof.returncode == 0, f"{label} dynamic audit failed:\nstdout:\n{stdout_txt}\nstderr:\n{stderr_txt}"
            # Ensure zero Lean compiler warnings on SmokeProof.lean / AdapterProof.lean
            warn_lines = [ln for ln in (stdout_txt + "\n" + stderr_txt).splitlines() if "warning:" in ln]
            assert not warn_lines, f"{label} emitted compiler warnings:\n" + "\n".join(warn_lines)
            audit_results[label] = _parse_audit_line(stdout_txt, label)
        finally:
            tf_path.unlink(missing_ok=True)

    return {
        "forbidden_tokens_found": 0,
        "allowed_axioms": sorted(ALLOWED_LEAN_AXIOMS),
        "modules": audit_results,
    }


def verify_live_six_kernel_admission_and_tamper(
    test_cases: list[tuple[int, int, int, int]],
    expected_wt_res: list[dict[str, Any]],
) -> dict[str, Any]:
    """Run live 6/6 sandboxed `wrela admit` (`wasm_int` + `rv64im` coexistence on ONE BehaviorId),
    live 6/6 sandboxed `wrela admit-adapter` (`wasm_frame_adapter`), execute the EXACT verified
    `.cas/objects/` bytes under `bwrap + seccomp + wasmtime --preload`, test live admission
    negative gates (0 CAS leaks), and verify authenticated Wasm `.olean` / `target_cone_id`
    tamper isolation leaving RV64 receipts 100% valid."""
    assert WRELA_BIN.is_file(), f"missing {WRELA_BIN}; build release binaries first"
    assert WRELA_ADMIT_BIN.is_file(), f"missing {WRELA_ADMIT_BIN}; build release binaries first"

    with tempfile.TemporaryDirectory(prefix="wrela_wasm_admit_e2e_") as td:
        td_p = Path(td)
        cas_dir = td_p / "cas"

        # 1. Live 6/6 sandboxed `wrela admit` for smoke_add_u64.wasm (`wasm_int`)
        t_smoke = time.monotonic()
        r_smoke = run_cmd([
            str(WRELA_BIN), "admit",
            "--spec", str(SMOKE_SPEC),
            "--bin", str(SMOKE_WASM),
            "--target", "wasm_int",
            "--cost", "0,11,0,3,0,2,0,0",
            "--challenge-lean", str(SMOKE_CHALLENGE),
            "--solution-lean", str(SMOKE_SOLUTION),
            "--cas", str(cas_dir),
            "--root", str(REPO_ROOT),
            "--json",
        ], timeout=300.0)
        smoke_admit_ms = round((time.monotonic() - t_smoke) * 1000.0, 2)
        assert r_smoke.returncode == 0, (
            f"live 6/6 wasm_int smoke admission failed:\n"
            f"stdout:\n{r_smoke.stdout.decode(errors='replace')}\n"
            f"stderr:\n{r_smoke.stderr.decode(errors='replace')}"
        )
        smoke_j = json.loads(r_smoke.stdout.decode())
        assert smoke_j["verdict"]["kernels_ok"] == 6 and smoke_j["verdict"]["kernels_total"] == 6
        assert smoke_j["verdict"]["sandboxed"] is True
        assert smoke_j["isa_profile"] == "wasm_int"
        assert smoke_j["artifact_format"] == "wasm_module_bytes"
        assert smoke_j["memory_mode"] == "private"
        assert smoke_j["artifact_sha256"] == EXPECTED_SMOKE_SHA256
        assert "WrelaTargets.Isa.Wasm" in smoke_j["target_modules"]
        assert "WrelaTargets.Isa.WasmTarget" in smoke_j["target_modules"]
        smoke_bid = smoke_j["behavior_id"]
        smoke_rid = smoke_j["receipt_id"]
        wasm_cone_id = smoke_j["target_cone_id"]

        # 2. Live 6/6 sandboxed `wrela admit-adapter` for frame_adapter.wasm (`wasm_frame_adapter`)
        t_adp = time.monotonic()
        r_adp = run_cmd([
            str(WRELA_BIN), "admit-adapter",
            "--bin", str(ADAPTER_WASM),
            "--solution-lean", str(ADAPTER_SOLUTION),
            "--cas", str(cas_dir),
            "--root", str(REPO_ROOT),
            "--json",
        ], timeout=300.0)
        adapter_admit_ms = round((time.monotonic() - t_adp) * 1000.0, 2)
        assert r_adp.returncode == 0, (
            f"live 6/6 adapter admission failed:\n"
            f"stdout:\n{r_adp.stdout.decode(errors='replace')}\n"
            f"stderr:\n{r_adp.stderr.decode(errors='replace')}"
        )
        adp_j = json.loads(r_adp.stdout.decode())
        assert adp_j["verdict"]["kernels_ok"] == 6 and adp_j["verdict"]["kernels_total"] == 6
        assert adp_j["verdict"]["sandboxed"] is True
        assert adp_j["isa_profile"] == "wasm_frame_adapter"
        assert adp_j["adapter_sha256"] == EXPECTED_ADAPTER_SHA256
        assert adp_j["slot"] == f"adapter/{EXPECTED_ADAPTER_SHA256}"
        assert adp_j["target_cone_id"] == wasm_cone_id
        adapter_rid = adp_j["receipt_id"]

        # 3. Live 6/6 sandboxed RV64 coexistence on the EXACT SAME BehaviorId
        r_rv64 = run_cmd([
            str(WRELA_BIN), "admit",
            "--spec", str(SMOKE_RV64_SPEC),
            "--bin", str(SMOKE_RV64_BIN),
            "--cost", "0,2,0,0,0,1,0,0",
            "--solution-lean", str(SMOKE_RV64_SOLUTION),
            "--cas", str(cas_dir),
            "--root", str(REPO_ROOT),
            "--json",
        ], timeout=300.0)
        assert r_rv64.returncode == 0, (
            f"live 6/6 rv64im coexistence admission failed:\n"
            f"stdout:\n{r_rv64.stdout.decode(errors='replace')}\n"
            f"stderr:\n{r_rv64.stderr.decode(errors='replace')}"
        )
        rv64_j = json.loads(r_rv64.stdout.decode())
        assert rv64_j["behavior_id"] == smoke_bid, "RV64 and Wasm must share identical BehaviorId"
        assert rv64_j["verdict"]["kernels_ok"] == 6 and rv64_j["verdict"]["sandboxed"] is True
        assert rv64_j["isa_profile"] == "rv64im"
        assert rv64_j["target_modules"] == []
        rv64_rid = rv64_j["receipt_id"]

        # 4. Verify `wrela select --target wasm_int`, `wrela select --target rv64im`, and `wrela ls --json`
        sel_w = run_cmd([
            str(WRELA_BIN), "select", "--behavior", smoke_bid, "--target", "wasm_int",
            "--cas", str(cas_dir), "--root", str(REPO_ROOT), "--json",
        ])
        assert sel_w.returncode == 0, f"wrela select --target wasm_int failed: {sel_w.stderr.decode()}"
        assert json.loads(sel_w.stdout.decode())["selected"]["receipt_id"] == smoke_rid

        sel_r = run_cmd([
            str(WRELA_BIN), "select", "--behavior", smoke_bid, "--target", "rv64im",
            "--cas", str(cas_dir), "--root", str(REPO_ROOT), "--json",
        ])
        assert sel_r.returncode == 0, f"wrela select --target rv64im failed: {sel_r.stderr.decode()}"
        assert json.loads(sel_r.stdout.decode())["selected"]["receipt_id"] == rv64_rid

        ls_out = run_cmd([str(WRELA_BIN), "ls", "--cas", str(cas_dir), "--root", str(REPO_ROOT), "--json"])
        assert ls_out.returncode == 0, f"wrela ls failed: {ls_out.stderr.decode()}"
        ls_j = json.loads(ls_out.stdout.decode())
        head_slots = {h["slot"] for h in ls_j["verified_heads"]}
        assert f"candidates/{smoke_bid}" in head_slots
        assert f"adapter/{EXPECTED_ADAPTER_SHA256}" in head_slots

        # 5. Execute the EXACT verified `.cas/objects/` bytes under bwrap + seccomp + wasmtime --preload
        cas_smoke_obj = cas_dir / "objects" / EXPECTED_SMOKE_SHA256
        cas_adp_obj = cas_dir / "objects" / EXPECTED_ADAPTER_SHA256
        assert cas_smoke_obj.is_file() and sha256_bytes(cas_smoke_obj.read_bytes()) == EXPECTED_SMOKE_SHA256
        assert cas_adp_obj.is_file() and sha256_bytes(cas_adp_obj.read_bytes()) == EXPECTED_ADAPTER_SHA256
        cas_wt_res, cas_wt_timings = verify_wasmtime_isolated(
            test_cases, app_wasm_path=cas_smoke_obj, adapter_wasm_path=cas_adp_obj
        )
        assert [r["wire_hex"] for r in cas_wt_res] == [r["wire_hex"] for r in expected_wt_res]

        # 6. Live negative admission rejections (ALL MUST FAIL CLOSED with 0 CAS leaks)
        neg_cas = td_p / "neg_cas"
        admit_neg_results: dict[str, str] = {}

        # (a) App requesting restricted `wasm_frame_adapter` profile
        bad_prof_spec = td_p / "bad_prof.wrela"
        bad_prof_spec.write_text(SMOKE_SPEC.read_text().replace("target wasm_int;", "target wasm_frame_adapter;"))
        r = run_cmd([
            str(WRELA_BIN), "admit",
            "--spec", str(bad_prof_spec), "--bin", str(SMOKE_WASM),
            "--cost", "0,11,0,3,0,2,0,0",
            "--challenge-lean", str(SMOKE_CHALLENGE), "--solution-lean", str(SMOKE_SOLUTION),
            "--cas", str(neg_cas), "--root", str(REPO_ROOT),
        ])
        assert r.returncode != 0 and not neg_cas.exists()
        admit_neg_results["admit_rejects_wasm_frame_adapter_for_app"] = "REJECTED_0_CAS_LEAKS"

        # (b) Shared memory under private ABI
        bad_mem_spec = td_p / "bad_mem.wrela"
        bad_mem_spec.write_text(SMOKE_SPEC.read_text().replace("memory_mode private;", "memory_mode shared_regions;"))
        r = run_cmd([
            str(WRELA_BIN), "admit",
            "--spec", str(bad_mem_spec), "--bin", str(SMOKE_WASM),
            "--cost", "0,11,0,3,0,2,0,0",
            "--challenge-lean", str(SMOKE_CHALLENGE), "--solution-lean", str(SMOKE_SOLUTION),
            "--cas", str(neg_cas), "--root", str(REPO_ROOT),
        ])
        assert r.returncode != 0 and not neg_cas.exists()
        admit_neg_results["admit_rejects_shared_memory_mode"] = "REJECTED_0_CAS_LEAKS"

        # (c) Tampered .wasm artifact bytes
        tampered_wasm = td_p / "tampered_smoke.wasm"
        tb = bytearray(SMOKE_WASM.read_bytes())
        tb[-1] ^= 0x01
        tampered_wasm.write_bytes(bytes(tb))
        r = run_cmd([
            str(WRELA_BIN), "admit",
            "--spec", str(SMOKE_SPEC), "--bin", str(tampered_wasm), "--target", "wasm_int",
            "--cost", "0,11,0,3,0,2,0,0",
            "--challenge-lean", str(SMOKE_CHALLENGE), "--solution-lean", str(SMOKE_SOLUTION),
            "--cas", str(neg_cas), "--root", str(REPO_ROOT),
        ])
        assert r.returncode != 0 and not neg_cas.exists()
        admit_neg_results["admit_rejects_tampered_wasm_artifact"] = "REJECTED_0_CAS_LEAKS"

        # (d) Tampered adapter bytes
        tampered_adp = td_p / "tampered_adapter.wasm"
        ab = bytearray(ADAPTER_WASM.read_bytes())
        ab[-1] ^= 0x01
        tampered_adp.write_bytes(bytes(ab))
        r = run_cmd([
            str(WRELA_BIN), "admit-adapter",
            "--bin", str(tampered_adp), "--solution-lean", str(ADAPTER_SOLUTION),
            "--cas", str(neg_cas), "--root", str(REPO_ROOT),
        ])
        assert r.returncode != 0 and not neg_cas.exists()
        admit_neg_results["admit_adapter_rejects_tampered_digest"] = "REJECTED_0_CAS_LEAKS"

        # (e) LIVE EXPLOIT REGRESSION #1: Mismatched canonical spec (`sub_u64` instead of `add_u64`)
        sub_spec = td_p / "mismatch_sub_u64.wrela"
        sub_spec.write_text(
            "canonical pure sub_u64(a: U64, b: U64) -> U64 {\n"
            "  dom (a >= b);\n"
            "  accept iff true;\n"
            "  ensure (result == (a - b));\n"
            "  tie any;\n"
            "}\n"
            "deploy {\n"
            "  checker_version 1;\n"
            "  target wasm_int;\n"
            "  budget steps <= 0 / 1 * n + 0 * log2(n) + 0 * n ^ 2 + 64;\n"
            "  max_effects <= 0;\n"
            "  max_mem_bytes <= 2359296;\n"
            "  memory_mode private;\n"
            "}\n"
        )
        r = run_cmd([
            str(WRELA_BIN), "admit",
            "--spec", str(sub_spec), "--bin", str(SMOKE_WASM), "--target", "wasm_int",
            "--cost", "0,11,0,3,0,2,0,0",
            "--challenge-lean", str(SMOKE_CHALLENGE), "--solution-lean", str(SMOKE_SOLUTION),
            "--cas", str(neg_cas), "--root", str(REPO_ROOT),
        ])
        assert r.returncode != 0 and not neg_cas.exists(), "mismatched sub_u64 spec MUST fail closed!"
        admit_neg_results["admit_rejects_mismatched_sub_u64_spec"] = (
            "REJECTED_0_CAS_LEAKS: " + (r.stderr.decode(errors="replace").strip().splitlines()[-1] if r.stderr else "")
        )

        # (f) LIVE EXPLOIT REGRESSION #2: Forged disconnected Challenge.lean defining dummy
        #     `candidateSpec { ExpectedResult := True, SecretIsolationRequired := false }`
        forged_ch = td_p / "forged_disconnected_challenge.lean"
        forged_sol = td_p / "forged_disconnected_solution.lean"
        forged_src = (
            SMOKE_CHALLENGE.read_text()
            .replace("TotalCorrectWasmCanon", "TotalCorrectWasmPrivate")
            .replace("WithinBudgetWasmCanon", "WithinBudgetWasmPrivate")
            + "\ndef candidateSpec : WrelaTargets.Isa.WasmTarget.WasmPrivateBehavior :=\n"
            + "  { InputDomain := fun _ _ _ => True, modeArg := fun _ _ => 0#32, inLenArg := fun _ _ => 0#32,\n"
            + "    ExpectedResult := fun _ _ _ _ _ _ _ => True, SecretIsolationRequired := false }\n"
        )
        forged_ch.write_text(forged_src)
        forged_sol.write_text(forged_src)
        r = run_cmd([
            str(WRELA_BIN), "admit",
            "--spec", str(SMOKE_SPEC), "--bin", str(SMOKE_WASM), "--target", "wasm_int",
            "--cost", "0,11,0,3,0,2,0,0",
            "--challenge-lean", str(forged_ch), "--solution-lean", str(forged_sol),
            "--cas", str(neg_cas), "--root", str(REPO_ROOT),
        ])
        assert r.returncode != 0 and not neg_cas.exists(), "forged disconnected candidateSpec MUST fail closed!"
        admit_neg_results["admit_rejects_forged_disconnected_candidateSpec"] = (
            "REJECTED_0_CAS_LEAKS: " + (r.stderr.decode(errors="replace").strip().splitlines()[-1] if r.stderr else "")
        )

        # (g) LIVE EXPLOIT REGRESSION #3: Cheated `--cost 0,0,0,0,0,0,0,0`
        zero_ch = td_p / "zero_cost_challenge.lean"
        zero_ch.write_text(
            SMOKE_CHALLENGE.read_text()
            .replace("constVal := 11", "constVal := 0")
            .replace("constVal := 3", "constVal := 0")
            .replace("constVal := 2", "constVal := 0")
        )
        r = run_cmd([
            str(WRELA_BIN), "admit",
            "--spec", str(SMOKE_SPEC), "--bin", str(SMOKE_WASM), "--target", "wasm_int",
            "--cost", "0,0,0,0,0,0,0,0",
            "--challenge-lean", str(zero_ch), "--solution-lean", str(SMOKE_SOLUTION),
            "--cas", str(neg_cas), "--root", str(REPO_ROOT),
        ])
        assert r.returncode != 0 and not neg_cas.exists(), "cheated zero --cost MUST fail closed!"
        admit_neg_results["admit_rejects_cheated_zero_cost"] = (
            "REJECTED_0_CAS_LEAKS: " + (r.stderr.decode(errors="replace").strip().splitlines()[-1] if r.stderr else "")
        )

        # 7. Live authenticated Wasm `.olean` & `target_cone_id` tamper test:
        def clone_tcb_repo(dst_root: Path, include_olean_dir: bool = False) -> None:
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
            if include_olean_dir:
                shutil.copytree(
                    REPO_ROOT / ".lake" / "build" / "lib" / "lean",
                    dst_root / ".lake" / "build" / "lib" / "lean",
                )

        #    (a) Tamper WasmTarget.lean in a temp repo copy (leaving all core files identical) ->
        #        `wrela select --target wasm_int` FAILS CLOSED (TargetConeIdMismatch) while
        #        `wrela select --target rv64im` for the SAME BehaviorId stays 100% VALID!
        tamper_root = td_p / "tampered_repo"
        clone_tcb_repo(tamper_root, include_olean_dir=False)
        wt_copy = tamper_root / "lean" / "targets" / "WrelaTargets" / "Isa" / "WasmTarget.lean"
        wt_copy.write_text(wt_copy.read_text() + "\n-- tampered target cone\n")

        sel_w_tampered = run_cmd([
            str(WRELA_BIN), "select", "--behavior", smoke_bid, "--target", "wasm_int",
            "--cas", str(cas_dir), "--root", str(tamper_root), "--json",
        ])
        assert sel_w_tampered.returncode != 0, "tampered WasmTarget cone MUST reject wasm_int receipt!"
        sel_r_tampered = run_cmd([
            str(WRELA_BIN), "select", "--behavior", smoke_bid, "--target", "rv64im",
            "--cas", str(cas_dir), "--root", str(tamper_root), "--json",
        ])
        assert sel_r_tampered.returncode == 0, (
            f"RV64 receipt MUST remain 100% valid when WasmTarget is tampered: "
            f"{sel_r_tampered.stderr.decode(errors='replace')}"
        )
        assert json.loads(sel_r_tampered.stdout.decode())["selected"]["receipt_id"] == rv64_rid

        #    (b) Tamper 1 byte in WrelaTargets/Isa/WasmTarget.olean inside an isolated temp repo
        #        with its own WRELA_TCB_OLEAN_CACHE_DIR + read-only .lake/ so lake cannot overwrite:
        #        verify Tier 0A HMAC manifest check REJECTS the tampered WasmTarget.olean fail-closed,
        #        while an RV64 core try-proof in the exact same tampered repo SUCCEEDS 100% unaffected!
        olean_root = td_p / "olean_tamper_repo"
        olean_cache = td_p / "olean_tcb_cache"
        clone_tcb_repo(olean_root, include_olean_dir=True)

        env_ol = dict(os.environ)
        env_ol["WRELA_TCB_OLEAN_CACHE_DIR"] = str(olean_cache)

        # Warm BOTH WrelaCore AND WasmTarget HMAC manifests in olean_cache using trivial probes
        rv_ch = td_p / "rv_ch.lean"
        rv_sol = td_p / "rv_sol.lean"
        rv_ch.write_text("import WrelaCore.Core.Canonical\ntheorem _w_rv : True := sorry\n")
        rv_sol.write_text("import WrelaCore.Core.Canonical\ntheorem _w_rv : True := trivial\n")
        r_warm_core = subprocess.run(
            [str(WRELA_ADMIT_BIN), "try-proof", "--root", str(olean_root),
             "--challenge-lean", str(rv_ch), "--solution-lean", str(rv_sol), "--json"],
            env=env_ol, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=180.0, check=False,
        )
        assert r_warm_core.returncode == 0 and json.loads(r_warm_core.stdout.decode())["ok"] is True, (
            f"core manifest warm failed: {r_warm_core.stderr.decode()}"
        )

        warm_ch = td_p / "warm_ch.lean"
        warm_sol = td_p / "warm_sol.lean"
        warm_ch.write_text("import WrelaTargets.Isa.WasmTarget\ntheorem _w : True := sorry\n")
        warm_sol.write_text("import WrelaTargets.Isa.WasmTarget\ntheorem _w : True := trivial\n")
        r_warm = subprocess.run(
            [str(WRELA_ADMIT_BIN), "try-proof", "--root", str(olean_root),
             "--challenge-lean", str(warm_ch), "--solution-lean", str(warm_sol), "--json"],
            env=env_ol, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=180.0, check=False,
        )
        assert r_warm.returncode == 0, f"manifest warm failed: {r_warm.stderr.decode()}"
        assert json.loads(r_warm.stdout.decode())["ok"] is True

        # Flip 1 byte in WasmTarget.olean AND remove write perms so any HMAC-triggered purge/rebuild fails closed
        wt_olean = olean_root / ".lake" / "build" / "lib" / "lean" / "WrelaTargets" / "Isa" / "WasmTarget.olean"
        orig_ol = bytearray(wt_olean.read_bytes())
        orig_ol[-1] ^= 0xFF
        wt_olean.write_bytes(bytes(orig_ol))
        wt_olean_dir = wt_olean.parent
        os.chmod(wt_olean, 0o444)
        os.chmod(wt_olean_dir, 0o555)
        try:
            r_tampered_wasm = subprocess.run(
                [str(WRELA_ADMIT_BIN), "try-proof", "--root", str(olean_root),
                 "--challenge-lean", str(warm_ch), "--solution-lean", str(warm_sol), "--json"],
                env=env_ol, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=180.0, check=False,
            )
            assert r_tampered_wasm.returncode != 0, (
                "Tier 0A MUST fail closed on tampered WasmTarget.olean!"
            )

            # RV64 core proof (WrelaCore only) MUST SUCCEED 100% unaffected!
            r_rv_ok = subprocess.run(
                [str(WRELA_ADMIT_BIN), "try-proof", "--root", str(olean_root),
                 "--challenge-lean", str(rv_ch), "--solution-lean", str(rv_sol), "--json"],
                env=env_ol, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=180.0, check=False,
            )
            assert r_rv_ok.returncode == 0 and json.loads(r_rv_ok.stdout.decode())["ok"] is True, (
                f"RV64 core proof MUST stay 100% valid despite tampered WasmTarget.olean: "
                f"{r_rv_ok.stderr.decode()}"
            )
        finally:
            os.chmod(wt_olean_dir, 0o755)
            os.chmod(wt_olean, 0o644)

        return {
            "behavior_id": smoke_bid,
            "smoke_receipt_id": smoke_rid,
            "adapter_receipt_id": adapter_rid,
            "rv64_coexistence_receipt_id": rv64_rid,
            "target_cone_id": wasm_cone_id,
            "target_modules": smoke_j["target_modules"],
            "kernels_ok": "6/6",
            "sandboxed": True,
            "smoke_6kernel_admit_ms": smoke_admit_ms,
            "adapter_6kernel_admit_ms": adapter_admit_ms,
            "cas_isolated_exec_timings": cas_wt_timings,
            "admission_negative_gates": admit_neg_results,
            "olean_tamper_wasm_rejected_rv64_unaffected": True,
            "target_cone_tamper_wasm_rejected_rv64_unaffected": True,
        }


def main() -> int:
    assert SMOKE_WASM.exists(), f"missing {SMOKE_WASM}"
    assert ADAPTER_WASM.exists(), f"missing {ADAPTER_WASM}"

    smoke_sha = sha256_bytes(SMOKE_WASM.read_bytes())
    adapter_sha = sha256_bytes(ADAPTER_WASM.read_bytes())
    assert smoke_sha == EXPECTED_SMOKE_SHA256, f"smoke SHA mismatch: {smoke_sha} != {EXPECTED_SMOKE_SHA256}"
    assert adapter_sha == EXPECTED_ADAPTER_SHA256, f"adapter SHA mismatch: {adapter_sha} != {EXPECTED_ADAPTER_SHA256}"

    test_cases = [
        (0, 0, 0, 16),
        (0, 7, 35, 16),
        (0, 0xFFFFFFFFFFFFFFFF, 1, 16),
        (0, 0x8000000000000000, 0x8000000000000000, 16),
        (0, 0x0123456789ABCDEF, 0xFEDCBA9876543210, 16),
        (0, 0x1122334455667788, 0xAABBCCDDEEFF0011, 16),
        (1, 0, 0, 16),   # bad mode -> status = -1
        (0, 0, 0, 8),    # bad in_len -> status = -2
    ]

    lean_res = verify_lean_exec(test_cases)
    wt_res, wt_timings = verify_wasmtime_isolated(test_cases)
    node_res = verify_node_direct(test_cases)
    verify_w3c_direct(test_cases)

    for idx, (mode, a, b, in_len) in enumerate(test_cases):
        lw = lean_res[idx]["wire_hex"]
        ww = wt_res[idx]["wire_hex"]
        nw = node_res[idx]["wire_hex"]
        assert lw == ww == nw, (
            f"Parity mismatch on case #{idx} (mode={mode}, a={a:#x}, b={b:#x}, len={in_len}):\n"
            f"  lean:     {lw}\n  wasmtime: {ww}\n  node:     {nw}"
        )
        if mode == 0 and in_len == 16:
            exp_sum = (a + b) & 0xFFFFFFFFFFFFFFFF
            got_sum = struct.unpack("<Q", wt_res[idx]["resp"]["out_bytes"])[0]
            assert got_sum == exp_sum, f"sum mismatch: {got_sum:#x} != {exp_sum:#x}"
            assert wt_res[idx]["resp"]["status"] == 0
            assert wt_res[idx]["resp"]["eff_bytes"] == b""
        else:
            exp_status = -1 if mode != 0 else -2
            assert wt_res[idx]["resp"]["status"] == exp_status
            assert wt_res[idx]["resp"]["out_bytes"] == b""

    neg_summary = verify_live_negative_rejections()
    axiom_audit = verify_dynamic_axioms_and_tokens()
    live_admission = verify_live_six_kernel_admission_and_tamper(test_cases, wt_res)

    report = {
        "status": "PASS",
        "smoke_add_u64_wasm_bytes": len(SMOKE_WASM.read_bytes()),
        "smoke_add_u64_wasm_sha256": smoke_sha,
        "frame_adapter_wasm_bytes": len(ADAPTER_WASM.read_bytes()),
        "frame_adapter_wasm_sha256": adapter_sha,
        "parity_cases_verified": len(test_cases),
        "engines_agreed_100pct": [
            "lean_WrelaTargets.Isa.WasmTarget",
            "bwrap_seccomp_wasmtime_preload_frame_adapter",
            "w3c_wasm_reference",
            "node_v8",
        ],
        "direct_isolated_exec_timings": wt_timings,
        "negative_rejections": neg_summary,
        "dynamic_axiom_audit": axiom_audit,
        "live_six_kernel_admission": live_admission,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
