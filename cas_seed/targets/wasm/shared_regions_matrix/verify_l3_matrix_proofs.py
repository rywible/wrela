#!/usr/bin/env python3
"""
End-to-End Verification Harness for Zero-Sorry Level 3 `shared_regions`
Matrix Worker Proofs (Scalar + SIMD) & Live Extracted-Binary Execution.

Verifies all acceptance criteria without mocks:
  1. Static soundness scan over WasmSharedRegions.lean, SharedRegionsTests.lean,
     MatrixRef.lean, and MatrixL3WorkersProof.lean
     (zero sorry/axiom/native_decide/bv_decide/unsafe/partial/implemented_by/Float).
  2. Clean Lean compilation of MatrixRef.lean & MatrixL3WorkersProof.lean
     (0 errors, 0 warnings, 0 sorry).
  3. Dynamic `Lean.collectAxioms` audit across ALL constants (public AND private)
     in `WrelaTargets.Isa.WasmSharedRegions`, `WrelaCI.SharedRegionsTests`,
     `MatrixRef`, and `MatrixL3WorkersProof`
     (strictly ⊆ {propext, Quot.sound, Classical.choice}, 0 sorryAx).
  4. Direct Lean extraction of ALL FOUR proved `.wasm` binaries:
       - matrix_l3_scalar.wasm       (`encodeSharedRegionModule matrixL3ScalarMod`)
       - matrix_l3_simd.wasm         (`encodeSharedRegionModule matrixL3SimdMod`)
       - matrix_private_scalar.wasm  (`encodeModule matrixPrivateScalarMod`)
       - matrix_private_simd.wasm    (`encodeSimdModule matrixPrivateSimdMod`)
     plus live Lean `WasmSharedRegions.execL3WorkerObs` oracle execution on odd/surplus
     dimensions (5x13 across W=1,2,4 and 3x7 at W=4 with empty surplus worker).
  5. Live Node/V8 (`node v22.24.0 --no-liftoff`) execution inside `bwrap` + strict
     x86_64 `seccomp-bpf` (`io_uring_* -> ENOSYS`, zero network, zero write openat):
       - 100% byte-for-byte parity across Python ref == Lean `WasmSharedRegions` ==
         Private Scalar == Private SIMD == L3 Scalar == L3 SIMD across W ∈ {1, 2, 4},
         covering small odd/surplus (5x13, 3x7), odd tail (7x1031), and nontrivial
         shared catalog (32x524288 = 2 MiB catalog, 16 MiB output).
       - Post-spawn dynamic `Atomics` generation nonce backing identity (1× catalog
         copy across W=1,2,4, verified by every worker including empty surplus workers).
       - Real multicore CPU overlap (`sum(worker_cpu_ms) > wall_ms` across ≥ 2 distinct
         CPUs at W=2, 4 for BOTH L3 Scalar and L3 SIMD).
       - Forced cancellation + full zero-verified 64 MiB backing scrub + zero partial
         publication + clean post-cancel recovery.
"""

from __future__ import annotations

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
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[3]
WASM_SHARED_REGIONS_LEAN = REPO_ROOT / "lean" / "targets" / "WrelaTargets" / "Isa" / "WasmSharedRegions.lean"
SHARED_REGIONS_TESTS_LEAN = REPO_ROOT / "lean" / "ci" / "WrelaCI" / "SharedRegionsTests.lean"
MATRIX_REF_LEAN = HERE / "MatrixRef.lean"
MATRIX_PROOF_LEAN = HERE / "MatrixL3WorkersProof.lean"
NODE_DRIVER = HERE / "node_l3_matrix_driver.mjs"
NODE_WORKER = HERE / "node_l3_matrix_worker.mjs"

ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
EXPECTED_NODE_VERSION = "v22.24.0"

# ---------------------------------------------------------------------------
# Linux x86_64 seccomp-bpf builder (strict allowlist + io_uring ENOSYS)
# ---------------------------------------------------------------------------
BPF_LD_W_ABS = 0x20
BPF_JMP_JEQ_K = 0x15
BPF_JMP_JSET_K = 0x45
BPF_RET_K = 0x06
SECCOMP_RET_KILL_PROCESS = 0x8000_0000
SECCOMP_RET_ALLOW = 0x7FFF_0000
SECCOMP_RET_ERRNO_ENOSYS = 0x0005_0026  # ENOSYS = 38
AUDIT_ARCH_X86_64 = 0xC000_003E
OPENAT_FORBIDDEN_WRITE_FLAGS = 0x0040_0643

NODE_X86_64_ALLOW = sorted({
    0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22,
    24, 25, 28, 32, 33, 35, 39, 53, 56, 59, 60, 61, 63, 72, 79, 89, 99, 102,
    104, 107, 108, 125, 131, 137, 138, 157, 158, 186, 202, 204, 217, 218, 228,
    229, 230, 231, 232, 233, 234, 254, 262, 267, 270, 271, 273, 281, 290, 291,
    292, 293, 294, 302, 318, 324, 330, 331, 332, 334, 435,
})
IO_URING_X86_64_ENOSYS = [425, 426, 427]


def _bpf(code: int, jt: int, jf: int, k: int) -> bytes:
    return struct.pack("<HBBI", code, jt, jf, k)


def build_node_seccomp_bpf() -> bytes:
    assert platform.machine() == "x86_64", f"expected x86_64, got {platform.machine()}"
    allow = sorted(set(NODE_X86_64_ALLOW))
    enosys = sorted(set(IO_URING_X86_64_ENOSYS))
    assert not (set(allow) & set(enosys))
    prog = bytearray()
    prog += _bpf(BPF_LD_W_ABS, 0, 0, 4)
    prog += _bpf(BPF_JMP_JEQ_K, 1, 0, AUDIT_ARCH_X86_64)
    prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS)
    prog += _bpf(BPF_LD_W_ABS, 0, 0, 0)
    # Deny write-flagged openat (257)
    prog += _bpf(BPF_JMP_JEQ_K, 0, 6, 257)
    prog += _bpf(BPF_LD_W_ABS, 0, 0, 36)
    prog += _bpf(BPF_JMP_JEQ_K, 0, 3, 0)
    prog += _bpf(BPF_LD_W_ABS, 0, 0, 32)
    prog += _bpf(BPF_JMP_JSET_K, 1, 0, OPENAT_FORBIDDEN_WRITE_FLAGS)
    prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW)
    prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS)
    m = len(enosys)
    n = len(allow)
    for i, nr in enumerate(enosys):
        prog += _bpf(BPF_JMP_JEQ_K, m + n + 1 - i, 0, nr)
    for j, nr in enumerate(allow):
        prog += _bpf(BPF_JMP_JEQ_K, n - j, 0, nr)
    prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS)
    prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW)
    prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_ERRNO_ENOSYS)
    return bytes(prog)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------
# 1. Static soundness scan
# ---------------------------------------------------------------------------
def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth == 0 and in_str:
            c = src[i]
            out.append(c)
            if c == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
                continue
            if c == '"':
                in_str = False
            i += 1
            continue
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            if src[i] == '"':
                in_str = True
            out.append(src[i])
        i += 1
    return "".join(out)


FORBIDDEN_TOKENS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bnative_decide\b",
    r"\bbv_decide\b",
    r"\bunsafe\b",
    r"\bpartial\b",
    r"\bimplemented_by\b",
    r"\bFloat\b",
    r"\bFloat32\b",
    r"\bLean\.(?:ofReduceBool|trustCompiler)\b",
]


def scan_lean_soundness(paths: list[Path]) -> None:
    for p in paths:
        if not p.is_file():
            raise AssertionError(f"Missing required Lean file: {p}")
        cleaned = strip_lean_comments(p.read_text(encoding="utf-8"))
        for pat in FORBIDDEN_TOKENS:
            m = re.search(pat, cleaned)
            if m:
                raise AssertionError(f"Forbidden token {pat!r} found in {p.name}: {m.group(0)!r}")


# ---------------------------------------------------------------------------
# 2. Python deterministic reference matching MatrixRef.lean & Node driver
# ---------------------------------------------------------------------------
def make_deterministic_inputs_py(h: int, j: int, seed: int = 0x12345678) -> tuple[list[int], list[int]]:
    x = seed & 0xFFFF_FFFF

    def nxt() -> int:
        nonlocal x
        x = (x ^ ((x << 13) & 0xFFFF_FFFF)) & 0xFFFF_FFFF
        x = (x ^ (x >> 17)) & 0xFFFF_FFFF
        x = (x ^ ((x << 5) & 0xFFFF_FFFF)) & 0xFFFF_FFFF
        return x

    avail = [(nxt() | nxt()) & 0xFFFF_FFFF for _ in range(h)]
    req = [(nxt() & nxt() & nxt()) & 0xFFFF_FFFF for _ in range(j)]
    return avail, req


def python_matrix_ref_bytes_and_matches(
    avail: list[int], req: list[int]
) -> tuple[bytes, str, int]:
    h_len = len(avail)
    j_len = len(req)
    hasher = hashlib.sha256()
    total_matches = 0
    raw_all = bytearray() if h_len * j_len <= 200_000 else None
    for av in avail:
        row = bytes(1 if (r & av) == r else 0 for r in req)
        total_matches += row.count(1)
        hasher.update(row)
        if raw_all is not None:
            raw_all.extend(row)
    return (bytes(raw_all) if raw_all is not None else b""), hasher.hexdigest(), total_matches


# ---------------------------------------------------------------------------
# 3. Minimal structural Wasm binary section parser (extra host sanity check)
# ---------------------------------------------------------------------------
def _read_u32_leb(buf: bytes, pos: int) -> tuple[int, int]:
    val = 0
    shift = 0
    while True:
        b = buf[pos]
        pos += 1
        val |= (b & 0x7F) << shift
        if (b & 0x80) == 0:
            return val, pos
        shift += 7


def inspect_wasm_binary(data: bytes) -> dict[str, Any]:
    assert data[:4] == b"\x00asm" and data[4:8] == b"\x01\x00\x00\x00", "bad wasm header"
    pos = 8
    sections: list[int] = []
    code_payload = b""
    while pos < len(data):
        sec_id = data[pos]
        pos += 1
        sec_len, pos = _read_u32_leb(data, pos)
        payload = data[pos : pos + sec_len]
        pos += sec_len
        sections.append(sec_id)
        if sec_id == 10:
            code_payload = payload
    assert pos == len(data), "trailing bytes"
    return {
        "size_bytes": len(data),
        "sha256": sha256_bytes(data),
        "sections": sections,
        "has_import_sec": 2 in sections,
        "has_internal_mem_sec": 5 in sections,
        "has_forbidden_sec": any(s in sections for s in (4, 6, 8, 9, 11, 12)),
        "code_bytes": len(code_payload),
    }


# ---------------------------------------------------------------------------
# 4. Run Lean compile, dynamic collectAxioms audit, binary extraction, and oracle
# ---------------------------------------------------------------------------
def get_lake_lean_path() -> str:
    res = subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"],
        cwd=REPO_ROOT,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=True,
    )
    return res.stdout.strip()


AUDITED_MODULES = [
    "WrelaTargets.Isa.WasmSharedRegions",
    "WrelaCI.SharedRegionsTests",
    "MatrixRef",
    "MatrixL3WorkersProof",
]


def run_lean_checks_and_extract(tmpd: Path) -> dict[str, Any]:
    base_lean_path = get_lake_lean_path()
    env = os.environ.copy()
    env["LEAN_PATH"] = f"{tmpd}:{base_lean_path}"

    # Step A: Compile MatrixRef.lean & MatrixL3WorkersProof.lean (0 warnings/errors)
    t0 = time.monotonic()
    r1 = subprocess.run(
        ["lake", "env", "lean", "-o", str(tmpd / "MatrixRef.olean"), str(MATRIX_REF_LEAN)],
        cwd=REPO_ROOT,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    t1 = time.monotonic()
    if r1.returncode != 0 or r1.stdout.strip() or r1.stderr.strip():
        raise RuntimeError(
            f"MatrixRef.lean compile failed/warned (rc={r1.returncode}):\n{r1.stdout}\n{r1.stderr}"
        )

    r2 = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-o",
            str(tmpd / "MatrixL3WorkersProof.olean"),
            str(MATRIX_PROOF_LEAN),
        ],
        cwd=REPO_ROOT,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    t2 = time.monotonic()
    if r2.returncode != 0 or r2.stdout.strip() or r2.stderr.strip():
        raise RuntimeError(
            f"MatrixL3WorkersProof.lean compile failed/warned (rc={r2.returncode}):\n{r2.stdout}\n{r2.stderr}"
        )

    # Step B: Dynamic `Lean.collectAxioms` across ALL constants (public + private)
    # in WrelaTargets.Isa.WasmSharedRegions, WrelaCI.SharedRegionsTests,
    # MatrixRef, and MatrixL3WorkersProof.
    audit_file = tmpd / "AuditDynamicAxioms.lean"
    audit_file.write_text(
        """import Lean
import WrelaTargets.Isa.WasmSharedRegions
import WrelaCI.SharedRegionsTests
import MatrixRef
import MatrixL3WorkersProof

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
  let mods : List Name := [
    `WrelaTargets.Isa.WasmSharedRegions,
    `WrelaCI.SharedRegionsTests,
    `MatrixRef,
    `MatrixL3WorkersProof
  ]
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

    t3 = time.monotonic()
    ra = subprocess.run(
        ["lake", "env", "lean", str(audit_file)],
        cwd=REPO_ROOT,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    t4 = time.monotonic()
    ax_combined = ra.stdout + "\n" + ra.stderr
    if ra.returncode != 0:
        raise RuntimeError(f"Dynamic Lean.collectAxioms audit failed:\n{ax_combined}")
    if re.search(r"(?m)^warning:", ax_combined):
        raise RuntimeError(f"Lean emitted warning during dynamic axiom audit:\n{ax_combined}")

    per_module: dict[str, dict[str, Any]] = {}
    for mod_name in AUDITED_MODULES:
        m = re.search(
            rf"DYNAMIC_MODULE_OK module={re.escape(mod_name)} constants=(\d+) theorems=(\d+) axioms=\[([^\]]*)\] forbidden=0",
            ax_combined,
        )
        if not m:
            raise RuntimeError(f"Missing DYNAMIC_MODULE_OK line for {mod_name}:\n{ax_combined}")
        mod_ax = sorted(a.strip() for a in m.group(3).split(",") if a.strip())
        illegal = sorted(set(mod_ax) - ALLOWED_AXIOMS)
        if illegal:
            raise AssertionError(f"Disallowed axioms in {mod_name}: {illegal}")
        per_module[mod_name] = {
            "constants": int(m.group(1)),
            "theorems": int(m.group(2)),
            "axioms": mod_ax,
            "forbidden": 0,
        }
        assert per_module[mod_name]["constants"] > 0, f"expected >0 constants in {mod_name}"
        assert per_module[mod_name]["theorems"] > 0, f"expected >0 theorems in {mod_name}"

    mtot = re.search(
        r"DYNAMIC_TOTAL_OK constants=(\d+) theorems=(\d+) axioms=\[([^\]]*)\] forbidden=0",
        ax_combined,
    )
    if not mtot:
        raise RuntimeError(f"Missing DYNAMIC_TOTAL_OK line:\n{ax_combined}")
    grand_ax = sorted(a.strip() for a in mtot.group(3).split(",") if a.strip())
    illegal_grand = sorted(set(grand_ax) - ALLOWED_AXIOMS)
    if illegal_grand:
        raise AssertionError(f"Disallowed grand axioms: {illegal_grand}")

    # Step C: Exact .wasm extraction + Lean WasmSharedRegions live oracle execution
    extract_lean = tmpd / "ExtractAndOracle.lean"
    extract_lean.write_text(
        r'''import MatrixRef
import MatrixL3WorkersProof

open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmSimd
open WrelaTargets.Isa.WasmSharedRegions
open CasSeed.Wasm.SharedRegionsMatrix

private def listToByteArray (bs : List UInt8) : ByteArray :=
  ByteArray.mk bs.toArray

private def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

private def bytesToHex (bs : List UInt8) : String :=
  String.ofList (bs.flatMap fun b => [hexChar (b.toNat / 16), hexChar (b.toNat % 16)])

private def makeInputsLean (H J : Nat) (seed : UInt32) : List (BitVec 32) × List (BitVec 32) :=
  let step (x : UInt32) : UInt32 :=
    let x1 := x ^^^ (x <<< 13)
    let x2 := x1 ^^^ (x1 >>> 17)
    x2 ^^^ (x2 <<< 5)
  let rec genHosts (k : Nat) (x : UInt32) (acc : List (BitVec 32)) : UInt32 × List (BitVec 32) :=
    match k with
    | 0 => (x, acc.reverse)
    | k' + 1 =>
      let a := step x
      let b := step a
      genHosts k' b (BitVec.ofNat 32 (a ||| b).toNat :: acc)
  let rec genCatalog (k : Nat) (x : UInt32) (acc : List (BitVec 32)) : UInt32 × List (BitVec 32) :=
    match k with
    | 0 => (x, acc.reverse)
    | k' + 1 =>
      let a := step x
      let b := step a
      let c := step b
      genCatalog k' c (BitVec.ofNat 32 (a &&& b &&& c).toNat :: acc)
  let (x1, hs) := genHosts H seed []
  let (_, cs) := genCatalog J x1 []
  (hs, cs)

private def writeU32s (mem : WasmMem) (base : Nat) (xs : List (BitVec 32)) : WasmMem :=
  let rec go (idx : Nat) (m : WasmMem) : List (BitVec 32) → WasmMem
    | [] => m
    | v :: rest =>
      match m.storeBytesNat (base + 4 * idx) 4 v.toNat with
      | .ok m' => go (idx + 1) m' rest
      | .error _ => m
  go 0 mem xs

private def runOracleCase (name : String) (H J W : Nat) (seed : UInt32) : IO Unit := do
  let (hosts, catalog) := makeInputsLean H J seed
  let refBytes := matrixRef hosts catalog
  let pages := 1
  match mkMatrixL3Layout H J W pages with
  | none => throw (IO.userError s!"mkMatrixL3Layout returned none for {name}")
  | some layout =>
    let zeroMem : WasmMem := { pages := pages, bytes := Array.replicate (pages * WASM_PAGE_SIZE) 0 }
    let mem0 := writeU32s (writeU32s zeroMem 0 hosts) (matrixReqPtr H) catalog
    let jSc := scalarWorkerJob H J W pages
    let jSi := simdWorkerJob H J W pages
    let order := List.finRange W
    let memSc := runWorkersSequential jSc mem0 order
    let memSi := runWorkersSequential jSi mem0 order
    let outSc := gatherOutputs memSc layout
    let outSi := gatherOutputs memSi layout
    let privSc := gatherPrivateScalarSplitJoin H J pages layout mem0
    let privSi := gatherPrivateSimdSplitJoin H J pages layout mem0
    if outSc != refBytes || outSi != refBytes || privSc != refBytes || privSi != refBytes then
      throw (IO.userError s!"Lean oracle mismatch on {name} W={W}")
    -- Also verify SIMD worker 0 executed v128.load (`memLoad16`) and `cost.simd > 0`
    let mut simdCost0 : Nat := 0
    let mut hasLoad16 : Bool := false
    if hW : 0 < W then
      let w0 : Fin W := ⟨0, hW⟩
      match execL3WorkerObs (jSi w0).mod (jSi w0).entry (jSi w0).args mem0 (jSi w0).fuel with
      | .ok _ _ cost obs =>
        simdCost0 := cost.simd
        hasLoad16 := obs.any (fun ev => match ev with | .memLoad16 _ => true | _ => false)
      | _ => throw (IO.userError s!"SIMD worker 0 did not halt ok on {name}")
    IO.println s!"ORACLE {name} {W} {bytesToHex refBytes} {simdCost0} {hasLoad16}"

def main (args : List String) : IO Unit := do
  let outDir := match args with | [d] => d | _ => "."
  IO.FS.writeBinFile s!"{outDir}/matrix_l3_scalar.wasm"
    (listToByteArray (encodeSharedRegionModule matrixL3ScalarMod))
  IO.FS.writeBinFile s!"{outDir}/matrix_l3_simd.wasm"
    (listToByteArray (encodeSharedRegionModule matrixL3SimdMod))
  IO.FS.writeBinFile s!"{outDir}/matrix_private_scalar.wasm"
    (listToByteArray (encodeModule matrixPrivateScalarMod))
  IO.FS.writeBinFile s!"{outDir}/matrix_private_simd.wasm"
    (listToByteArray (encodeSimdModule matrixPrivateSimdMod))
  runOracleCase "small_odd_5x13" 5 13 1 0x12345678
  runOracleCase "small_odd_5x13" 5 13 2 0x12345678
  runOracleCase "small_odd_5x13" 5 13 4 0x12345678
  runOracleCase "surplus_empty_3x7" 3 7 4 0xCAFEBABE
''',
        encoding="utf-8",
    )

    rext = subprocess.run(
        ["lake", "env", "lean", "--run", str(extract_lean), str(tmpd)],
        cwd=REPO_ROOT,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    if rext.returncode != 0:
        raise RuntimeError(f"ExtractAndOracle.lean failed:\n{rext.stdout}\n{rext.stderr}")

    lean_oracles: dict[tuple[str, int], dict[str, Any]] = {}
    for line in rext.stdout.splitlines():
        if line.startswith("ORACLE "):
            _, cname, w_s, hex_s, simd_c_s, load16_s = line.strip().split()
            lean_oracles[(cname, int(w_s))] = {
                "hex": hex_s,
                "simd_cost_w0": int(simd_c_s),
                "has_memLoad16_w0": load16_s == "true",
            }
            assert int(simd_c_s) > 0, f"expected cost.simd > 0 on {cname} W={w_s}"
            assert load16_s == "true", f"expected memLoad16 on {cname} W={w_s}"

    assert len(lean_oracles) == 4, f"expected 4 Lean oracle runs, got {len(lean_oracles)}"

    binaries: dict[str, dict[str, Any]] = {}
    for fname in (
        "matrix_l3_scalar.wasm",
        "matrix_l3_simd.wasm",
        "matrix_private_scalar.wasm",
        "matrix_private_simd.wasm",
    ):
        p = tmpd / fname
        info = inspect_wasm_binary(p.read_bytes())
        assert not info["has_forbidden_sec"], f"forbidden section in {fname}: {info['sections']}"
        if fname.startswith("matrix_l3_"):
            assert info["has_import_sec"] and not info["has_internal_mem_sec"], f"bad L3 mem sections: {fname}"
        else:
            assert not info["has_import_sec"] and info["has_internal_mem_sec"], f"bad private mem sections: {fname}"
        binaries[fname] = info

    return {
        "compile_sec": {
            "MatrixRef.lean": round(t1 - t0, 3),
            "MatrixL3WorkersProof.lean": round(t2 - t1, 3),
            "dynamic_axiom_audit": round(t4 - t3, 3),
            "total": round((t2 - t0) + (t4 - t3), 3),
        },
        "dynamic_axioms_audit": {
            "modules": per_module,
            "total_constants": int(mtot.group(1)),
            "total_theorems": int(mtot.group(2)),
            "axioms": grand_ax,
            "allowed_axioms": sorted(ALLOWED_AXIOMS),
            "sorryAx_count": 0,
            "forbidden": 0,
            "all_clean": True,
        },
        "binaries": binaries,
        "lean_oracles": {f"{k[0]}_W{k[1]}": v for k, v in lean_oracles.items()},
        "_raw_oracles": lean_oracles,
    }


# ---------------------------------------------------------------------------
# 5. Live Node/V8 execution inside bwrap + strict seccomp-bpf
# ---------------------------------------------------------------------------
def run_node_in_bwrap_seccomp(tmpd: Path) -> dict[str, Any]:
    bwrap = shutil.which("bwrap")
    node_bin = shutil.which("node")
    assert bwrap, "bwrap not found on PATH"
    assert node_bin, "node not found on PATH"
    node_real = os.path.realpath(node_bin)

    ver = subprocess.run([node_real, "--version"], stdout=subprocess.PIPE, text=True, check=True).stdout.strip()
    assert ver == EXPECTED_NODE_VERSION, f"expected pinned Node {EXPECTED_NODE_VERSION}, got {ver}"

    # Stage driver & worker inside tmpd so bwrap needs only one read-only work bind
    shutil.copy2(NODE_DRIVER, tmpd / "node_l3_matrix_driver.mjs")
    shutil.copy2(NODE_WORKER, tmpd / "node_l3_matrix_worker.mjs")

    ro_binds: list[tuple[str, str]] = [(str(tmpd), "/work")]
    # Bind non-/usr node prefix if needed (e.g. ~/.nvm or /opt)
    if not node_real.startswith(("/usr/", "/bin/", "/lib/", "/lib64/")):
        node_prefix = str(Path(node_real).parent.parent)
        ro_binds.append((node_prefix, node_prefix))

    inner_cmd = [
        node_real,
        "--no-liftoff",
        "/work/node_l3_matrix_driver.mjs",
        "--l3-scalar", "/work/matrix_l3_scalar.wasm",
        "--l3-simd", "/work/matrix_l3_simd.wasm",
        "--priv-scalar", "/work/matrix_private_scalar.wasm",
        "--priv-simd", "/work/matrix_private_simd.wasm",
    ]

    bpf_bytes = build_node_seccomp_bpf()
    with tempfile.TemporaryFile() as bpf_file:
        bpf_file.write(bpf_bytes)
        bpf_file.flush()
        bpf_file.seek(0)
        fd = bpf_file.fileno()

        cmd = [bwrap]
        for d in ("/usr", "/lib", "/lib64", "/bin"):
            if os.path.exists(d):
                cmd += ["--ro-bind", d, d]
        cmd += [
            "--size", "67108864",
            "--tmpfs", "/tmp",
            "--dev", "/dev",
            "--proc", "/proc",
        ]
        for src, dst in ro_binds:
            cmd += ["--ro-bind", src, dst]
        cmd += [
            "--clearenv",
            "--setenv", "PATH", "/usr/bin:/bin",
            "--unshare-all",
            "--cap-drop", "ALL",
            "--hostname", "wrela-shared-regions-sandbox",
            "--new-session",
            "--die-with-parent",
            "--seccomp", str(fd),
            "--",
        ] + inner_cmd

        res = subprocess.run(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            pass_fds=(fd,),
            timeout=180.0,
            check=False,
        )
        if res.returncode != 0:
            raise RuntimeError(
                f"bwrap+seccomp Node driver failed (rc={res.returncode}):\n"
                f"STDOUT:\n{res.stdout.decode(errors='replace')}\n"
                f"STDERR:\n{res.stderr.decode(errors='replace')}"
            )
        return json.loads(res.stdout.decode("utf-8"))


# ---------------------------------------------------------------------------
# 6. Full cross-verification (Python ref == Lean oracle == All 4 live Wasm bins)
# ---------------------------------------------------------------------------
def _assert_dynamic_nonce_backing(entry: dict[str, Any], label: str) -> None:
    nonce = entry.get("dynamic_nonce", 0)
    assert isinstance(nonce, int) and nonce != 0, f"{label}: missing non-zero dynamic_nonce: {nonce!r}"
    assert entry["backing_identity_all_ok"] is True, f"{label}: backing_identity_all_ok was False"
    workers = entry.get("workers", [])
    assert len(workers) == entry["W"], f"{label}: expected {entry['W']} workers, got {len(workers)}"
    for w in workers:
        assert w["backing_identity_ok"] is True, f"{label}: worker {w['worker_index']} backing_identity_ok=False"
        assert w["observed_dynamic_nonce"] == nonce, (
            f"{label}: worker {w['worker_index']} observed nonce {w['observed_dynamic_nonce']} != {nonce}"
        )


def main() -> int:
    scan_lean_soundness([
        WASM_SHARED_REGIONS_LEAN,
        SHARED_REGIONS_TESTS_LEAN,
        MATRIX_REF_LEAN,
        MATRIX_PROOF_LEAN,
    ])

    with tempfile.TemporaryDirectory(prefix="shared_regions_verify_") as tmp_str:
        tmpd = Path(tmp_str)
        lean_res = run_lean_checks_and_extract(tmpd)
        raw_oracles = lean_res.pop("_raw_oracles")
        node_res = run_node_in_bwrap_seccomp(tmpd)

        assert node_res["node_version"] == EXPECTED_NODE_VERSION
        assert "--no-liftoff" in node_res["exec_argv"]

        # 1. Verify small odd + empty-surplus parity across Python == Lean == All 4 live Wasm binaries
        small_specs = {
            "small_odd_5x13": (5, 13, 0x12345678),
            "surplus_empty_3x7": (3, 7, 0xCAFEBABE),
        }
        py_small: dict[str, tuple[str, str, int]] = {}
        for cname, (h, j, seed) in small_specs.items():
            av, rq = make_deterministic_inputs_py(h, j, seed)
            raw_b, digest, matches = python_matrix_ref_bytes_and_matches(av, rq)
            py_small[cname] = (raw_b.hex(), digest, matches)

        seen_nonces: set[int] = set()
        for entry in node_res["small_cases"]:
            cname = entry["case_name"]
            w = entry["W"]
            py_hex, py_sha, py_matches = py_small[cname]
            lean_hex = raw_oracles[(cname, w)]["hex"]
            assert py_hex == lean_hex, f"Python vs Lean mismatch on {cname} W={w}"
            assert entry["output_hex"] == py_hex, f"Live {entry['variant']} hex mismatch on {cname} W={w}"
            assert entry["output_sha256"] == py_sha, f"Live {entry['variant']} sha mismatch on {cname} W={w}"
            assert int(entry["total_matches"]) == py_matches, f"Match count mismatch on {cname} W={w}"
            if entry["mode"] == "shared_regions":
                _assert_dynamic_nonce_backing(entry, f"{cname}/{entry['variant']}/W={w}")
                seen_nonces.add(entry["dynamic_nonce"])
                assert entry["input_intact"], f"input mutated on {cname} W={w}"
                assert entry["input_copy_multiplier"] == 1.0

        # 2. Verify odd/uneven medium parity (H=7, J=1031, J % 4 = 3 SIMD tail, W=1,2,4)
        av_odd, rq_odd = make_deterministic_inputs_py(7, 1031, 0x12345678)
        _, odd_sha, odd_matches = python_matrix_ref_bytes_and_matches(av_odd, rq_odd)
        for entry in node_res["odd_7x1031"]:
            assert entry["output_sha256"] == odd_sha, f"7x1031 sha mismatch for {entry['variant']} W={entry['W']}"
            assert int(entry["total_matches"]) == odd_matches, "7x1031 matches mismatch"
            if entry["mode"] == "shared_regions":
                _assert_dynamic_nonce_backing(entry, f"7x1031/{entry['variant']}/W={entry['W']}")
                seen_nonces.add(entry["dynamic_nonce"])
                assert entry["input_intact"]
                assert entry["input_copy_multiplier"] == 1.0
            else:
                assert entry["input_copy_multiplier"] == float(entry["W"])

        # 3. Verify nontrivial shared-catalog workload (H=32, J=524288, W=1,2,4)
        av_big, rq_big = make_deterministic_inputs_py(32, 524288, 0x12345678)
        _, big_sha, big_matches = python_matrix_ref_bytes_and_matches(av_big, rq_big)
        l3_overlap_summary: list[dict[str, Any]] = []
        for entry in node_res["nontrivial_32x524288"]:
            assert entry["output_sha256"] == big_sha, f"32x524288 sha mismatch for {entry['variant']} W={entry['W']}"
            assert int(entry["total_matches"]) == big_matches, "32x524288 match count mismatch"
            if entry["mode"] == "shared_regions":
                _assert_dynamic_nonce_backing(entry, f"32x524288/{entry['variant']}/W={entry['W']}")
                seen_nonces.add(entry["dynamic_nonce"])
                assert entry["input_intact"], "L3 input immutability check failed"
                assert entry["input_copy_multiplier"] == 1.0, f"expected 1x copy, got {entry['input_copy_multiplier']}"
                if entry["W"] >= 2:
                    assert entry["sum_worker_cpu_ms"] > entry["wall_ms"], (
                        f"Expected CPU overlap (sum_cpu > wall) for {entry['variant']} W={entry['W']}: "
                        f"cpu={entry['sum_worker_cpu_ms']:.2f}ms wall={entry['wall_ms']:.2f}ms"
                    )
                    assert entry["distinct_cpu_count"] >= 2, (
                        f"Expected >= 2 distinct CPUs for {entry['variant']} W={entry['W']}, "
                        f"got {entry['distinct_cpus']}"
                    )
                l3_overlap_summary.append({
                    "variant": entry["variant"],
                    "W": entry["W"],
                    "rounds": entry["rounds"],
                    "wall_ms": round(entry["wall_ms"], 2),
                    "sum_worker_cpu_ms": round(entry["sum_worker_cpu_ms"], 2),
                    "cpu_overlap_ratio": round(entry["cpu_overlap_ratio"], 2),
                    "distinct_cpu_count": entry["distinct_cpu_count"],
                    "input_copy_multiplier": entry["input_copy_multiplier"],
                    "backing_identity_all_ok": entry["backing_identity_all_ok"],
                    "dynamic_nonce": entry["dynamic_nonce"],
                    "smaps_delta_rss_kb": entry["smaps_delta_kb"]["Rss"],
                })
            else:
                assert entry["input_copy_multiplier"] == float(entry["W"])

        assert len(seen_nonces) >= 10, f"expected distinct dynamic nonces across runs, got {len(seen_nonces)}"

        # 4. Verify forced cancellation + full 64 MiB zero-verified backing scrub + zero partial publication
        cancel = node_res["forced_cancellation"]
        assert cancel["workers_spawned"] == 4
        assert cancel["active_at_cancel"] == 4
        assert cancel["generation_mismatch_at_gate"] is True
        assert cancel["incomplete_workers_at_gate"] is True
        assert cancel["all_workers_joined"] is True
        assert cancel["partial_output_published"] is False
        assert cancel["non_zero_words_after_scrub"] == 0
        assert cancel["backing_scrubbed_and_discarded"] is True
        assert cancel["post_cancel_recovery_backing_ok"] is True
        # Recovery ran on first 7x1031 slice of bigInputs (different stream offset than fresh 7x1031)
        _, rec_sha, _ = python_matrix_ref_bytes_and_matches(av_big[:7], rq_big[:1031])
        assert cancel["post_cancel_recovery_sha256"] == rec_sha, "post-cancel recovery SHA mismatch"

        summary = {
            "status": "PASS",
            "node_version": node_res["node_version"],
            "sandbox": "bwrap + seccomp-bpf (x86_64 strict allowlist, io_uring ENOSYS, --no-liftoff)",
            "lean": lean_res,
            "parity": {
                "small_odd_5x13_sha256": py_small["small_odd_5x13"][1],
                "surplus_empty_3x7_sha256": py_small["surplus_empty_3x7"][1],
                "odd_7x1031_sha256": odd_sha,
                "nontrivial_32x524288_sha256": big_sha,
                "nontrivial_32x524288_total_matches": big_matches,
                "distinct_dynamic_nonces_verified": len(seen_nonces),
                "all_variants_and_W_1_2_4_identical": True,
            },
            "l3_live_metrics_32x524288": l3_overlap_summary,
            "forced_cancellation": {
                "workers_joined": cancel["all_workers_joined"],
                "terminate_join_ms": round(cancel["terminate_join_ms"], 2),
                "partial_output_published": cancel["partial_output_published"],
                "scrubbed_bytes": cancel["scrubbed_bytes"],
                "non_zero_words_after_scrub": cancel["non_zero_words_after_scrub"],
                "post_cancel_recovery_ok": True,
            },
        }
        print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
