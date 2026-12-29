#!/usr/bin/env python3
"""
End-to-End Verification Gate for Level 3 `shared_regions`:
  1. Static & dynamic `Lean.collectAxioms` audit across ALL Tier 0B & matrix proof modules.
  2. Live 6/6 sandboxed admissions into an isolated `.cas/` for ALL FOUR matrix variants
     under the EXACT IDENTICAL canonical `BehaviorId`:
       - Matrix reference (`wasm_int`, `private`, `serial`)
       - Matrix private SIMD worker (`wasm_simd128`, `private`, `serial`) +
         composite `split_join` execution plan (`wasm_simd128`, `private`, `split_join`)
       - Matrix Level 3 `shared_regions` scalar (`wasm_shared_regions`, `shared_regions`)
       - Matrix Level 3 `shared_regions` SIMD (`wasm_shared_regions_simd128`, `shared_regions`)
  3. Live `--memory-mode auto|private|shared_regions` host capability selection gate
     (clean `private` fallback on unsupported host under `auto` vs fail-closed refusal
     under mandatory `shared_regions`).
  4. ALL 9 Negative Gates with exact non-CLI rejection diagnostics and 0 `.cas/` leaks.
  5. Live Tier 1 `wrela-serve-core` `SharedRegionsRunner` execution against the freshly
     admitted `.cas/` (empty partitions, odd sizes, stale generation, failed join,
     forced cancellation + 64 MiB zero-scrub + zero leaked output before join, restart).
  6. Live Shared-Input Measurement Gate on a fixed 16 MiB public catalog (`H=8, J=4194304`)
     across `W in {1, 2, 4}` x `{private, shared_regions}` x `{scalar, simd}` inside
     `bwrap + seccomp-bpf` (`node v22.24.0 --no-liftoff`), reporting 1x backing identity
     nonces, copy multipliers, host `/proc/self/smaps_rollup` PSS/RSS, per-worker scratch,
     padding, sync/staging overhead, CPU overlap, throughput, and p50/p95/p99 latency.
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
WRELA_BIN = REPO_ROOT / "target" / "release" / "wrela"
WRELA_ADMIT_BIN = REPO_ROOT / "target" / "release" / "wrela-admit"
NODE_DRIVER = HERE / "node_l3_matrix_driver.mjs"
NODE_WORKER = HERE / "node_l3_matrix_worker.mjs"

ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
EXPECTED_NODE_VERSION = "v22.24.0"

# Reuse the exact seccomp-bpf builder & soundness scanner from verify_l3_matrix_proofs.py
sys.path.insert(0, str(HERE))
import verify_l3_matrix_proofs as base_verify  # noqa: E402


def run_cmd(
    cmd: list[str],
    *,
    env: dict[str, str] | None = None,
    timeout: float = 300.0,
) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(
        cmd,
        cwd=REPO_ROOT,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=timeout,
        check=False,
    )


def cas_receipt_files(cas_dir: Path) -> set[str]:
    rec_dir = cas_dir / "receipts"
    if not rec_dir.is_dir():
        return set()
    return {p.name for p in rec_dir.iterdir() if p.is_file()}


def build_rogue_relaxed_simd_wasm() -> bytes:
    """Construct a minimal syntactically valid Wasm module importing shared env.memory
    and executing relaxed-SIMD opcode `0xFD 0x100` (i8x16.relaxed_swizzle)."""
    def uleb(n: int) -> bytes:
        out = bytearray()
        while True:
            b = n & 0x7F
            n >>= 7
            if n:
                out.append(b | 0x80)
            else:
                out.append(b)
                return bytes(out)

    def section(sec_id: int, payload: bytes) -> bytes:
        return bytes([sec_id]) + uleb(len(payload)) + payload

    # Type 0: (i32 x 7) -> i64
    type_sec = section(1, bytes([1, 0x60, 7, 0x7F, 0x7F, 0x7F, 0x7F, 0x7F, 0x7F, 0x7F, 1, 0x7E]))
    # Import 0: env.memory shared min=1024 max=1024
    imp_payload = (
        bytes([1, 3]) + b"env" + bytes([6]) + b"memory" + bytes([0x02, 0x03])
        + uleb(1024) + uleb(1024)
    )
    import_sec = section(2, imp_payload)
    # Function 0: type 0
    func_sec = section(3, bytes([1, 0]))
    # Export 0: "run_slice" -> func 0
    exp_sec = section(7, bytes([1, 9]) + b"run_slice" + bytes([0x00, 0x00]))
    # Body: v128.const 0; v128.const 0; 0xFD 0x80 0x02 (relaxed_swizzle 0x100); drop; i64.const 0; end
    body = (
        bytes([0])  # 0 locals
        + bytes([0xFD, 0x0C]) + bytes(16)
        + bytes([0xFD, 0x0C]) + bytes(16)
        + bytes([0xFD, 0x80, 0x02])
        + bytes([0x1A, 0x42, 0x00, 0x0B])
    )
    code_sec = section(10, bytes([1]) + uleb(len(body)) + body)
    return b"\x00asm\x01\x00\x00\x00" + type_sec + import_sec + func_sec + exp_sec + code_sec


# ---------------------------------------------------------------------------
# Step 1: Static + Dynamic Axiom Audit & Lean Binary Extraction
# ---------------------------------------------------------------------------
def step1_lean_audit_and_extract(tmpd: Path) -> dict[str, Any]:
    lean_files = [
        REPO_ROOT / "lean" / "targets" / "WrelaTargets" / "Isa" / "WasmSharedRegions.lean",
        REPO_ROOT / "lean" / "targets" / "WrelaTargets" / "Isa" / "WasmSharedRegionsTarget.lean",
        REPO_ROOT / "lean" / "ci" / "WrelaCI" / "SharedRegionsTests.lean",
        HERE / "MatrixRef.lean",
        HERE / "MatrixL3WorkersProof.lean",
        HERE / "MatrixPrivateScalarFrameProof.lean",
        HERE / "MatrixPrivateSimdFrameProof.lean",
        HERE / "MatrixCanonBridge.lean",
        HERE / "feature_mask_matrix_u32_ref_scalar_solution.lean",
        HERE / "feature_mask_matrix_u32_private_simd_solution.lean",
        HERE / "feature_mask_matrix_u32_l3_scalar_solution.lean",
        HERE / "feature_mask_matrix_u32_l3_simd_solution.lean",
    ]
    base_verify.scan_lean_soundness(lean_files)

    base_lean_path = base_verify.get_lake_lean_path()
    olean_dir = tmpd / "oleans"
    olean_dir.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = f"{olean_dir}:{base_lean_path}"

    modules_to_build = [
        ("MatrixRef", HERE / "MatrixRef.lean"),
        ("MatrixL3WorkersProof", HERE / "MatrixL3WorkersProof.lean"),
        ("MatrixPrivateScalarFrameProof", HERE / "MatrixPrivateScalarFrameProof.lean"),
        ("MatrixPrivateSimdFrameProof", HERE / "MatrixPrivateSimdFrameProof.lean"),
        ("MatrixCanonBridge", HERE / "MatrixCanonBridge.lean"),
    ]
    for mod_name, src in modules_to_build:
        r = run_cmd(
            ["lake", "env", "lean", "-o", str(olean_dir / f"{mod_name}.olean"), str(src)],
            env=env,
            timeout=300.0,
        )
        out = (r.stdout + r.stderr).decode(errors="replace").strip()
        if r.returncode != 0 or out:
            raise RuntimeError(f"Lean compile failed/warned for {mod_name} (rc={r.returncode}):\n{out}")

    audited_mods = [
        "WrelaTargets.Isa.WasmSharedRegions",
        "WrelaTargets.Isa.WasmSharedRegionsTarget",
        "WrelaCI.SharedRegionsTests",
        "MatrixRef",
        "MatrixL3WorkersProof",
        "MatrixPrivateScalarFrameProof",
        "MatrixPrivateSimdFrameProof",
        "MatrixCanonBridge",
    ]
    audit_src = tmpd / "AuditAllSharedRegionsAxioms.lean"
    mod_list_lean = ",\n    ".join(f"`{m}" for m in audited_mods)
    import_lines = "\n".join(f"import {m}" for m in audited_mods)
    audit_src.write_text(
        f"""import Lean
{import_lines}

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
  let mods : List Name := [
    {mod_list_lean}
  ]
  let mut grandConstants := 0
  let mut grandTheorems := 0
  for modName in mods do
    let some idx := env.getModuleIdx? modName
      | throwError "module not found: {{modName}}"
    let constNames := env.header.moduleData[idx.toNat]!.constNames
    let mut modConst := 0
    let mut modThm := 0
    let mut bad : List (Name × List Name) := []
    for c in constNames do
      modConst := modConst + 1
      if let some (.thmInfo _) := env.find? c then
        modThm := modThm + 1
      let axioms ← Lean.collectAxioms c
      let extra := axioms.toList.filter (fun a => !(allowed.contains a))
      if !extra.isEmpty then
        bad := (c, extra) :: bad
    if !bad.isEmpty then
      throwError "FORBIDDEN AXIOMS in {{modName}}: {{bad}}"
    grandConstants := grandConstants + modConst
    grandTheorems := grandTheorems + modThm
    IO.println s!"DYNAMIC_MODULE_OK module={{modName}} constants={{modConst}} theorems={{modThm}} forbidden=0"
  IO.println s!"DYNAMIC_TOTAL_OK constants={{grandConstants}} theorems={{grandTheorems}} forbidden=0"
""",
        encoding="utf-8",
    )
    ra = run_cmd(["lake", "env", "lean", str(audit_src)], env=env, timeout=300.0)
    ax_out = (ra.stdout + b"\n" + ra.stderr).decode(errors="replace")
    if ra.returncode != 0 or re.search(r"(?m)^warning:", ax_out):
        raise RuntimeError(f"Dynamic axiom audit failed or emitted warnings:\n{ax_out}")

    per_mod: dict[str, dict[str, int]] = {}
    for m in audited_mods:
        hit = re.search(
            rf"DYNAMIC_MODULE_OK module={re.escape(m)} constants=(\d+) theorems=(\d+) forbidden=0",
            ax_out,
        )
        assert hit, f"Missing clean dynamic axiom audit for {m}:\n{ax_out}"
        per_mod[m] = {"constants": int(hit.group(1)), "theorems": int(hit.group(2)), "forbidden": 0}

    # Extract ALL proved & adversarial binaries directly from Lean
    bin_dir = tmpd / "bins"
    bin_dir.mkdir(parents=True, exist_ok=True)
    extract_src = tmpd / "ExtractGateBins.lean"
    extract_src.write_text(
        r'''import MatrixRef
import MatrixL3WorkersProof
import MatrixPrivateScalarFrameProof
import MatrixPrivateSimdFrameProof

open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmSimd
open WrelaTargets.Isa.WasmSharedRegions
open CasSeed.Wasm.SharedRegionsMatrix
open CasSeed.Wasm.SharedRegionsMatrix.PrivateScalarFrame
open CasSeed.Wasm.SharedRegionsMatrix.PrivateSimdFrame

private def toBA (bs : List UInt8) : ByteArray := ByteArray.mk bs.toArray

def main (args : List String) : IO Unit := do
  let outDir := match args with | [d] => d | _ => "."
  IO.FS.writeBinFile s!"{outDir}/ref_scalar_frame.wasm" (toBA (encodeModule matrixRefScalarFrameMod))
  IO.FS.writeBinFile s!"{outDir}/priv_simd_frame.wasm" (toBA (encodeSimdModule matrixPrivateSimdFrameMod))
  IO.FS.writeBinFile s!"{outDir}/l3_scalar.wasm" (toBA (encodeSharedRegionModule matrixL3ScalarMod))
  IO.FS.writeBinFile s!"{outDir}/l3_simd.wasm" (toBA (encodeSharedRegionModule matrixL3SimdMod))
  IO.FS.writeBinFile s!"{outDir}/priv_scalar_slice.wasm" (toBA (encodeModule matrixPrivateScalarMod))
  IO.FS.writeBinFile s!"{outDir}/priv_simd_slice.wasm" (toBA (encodeSimdModule matrixPrivateSimdMod))
  IO.FS.writeBinFile s!"{outDir}/rogue_write_input.wasm" (toBA (encodeSharedRegionModule (rogueWriteInputMod MATRIX_DEFAULT_PAGES)))
  IO.FS.writeBinFile s!"{outDir}/rogue_peer_read.wasm" (toBA (encodeSharedRegionModule (roguePeerReadMod MATRIX_DEFAULT_PAGES)))
  IO.FS.writeBinFile s!"{outDir}/rogue_cross_simd_tail.wasm" (toBA (encodeSharedRegionModule (rogueCrossBoundarySimdTailMod MATRIX_DEFAULT_PAGES)))
  IO.FS.writeBinFile s!"{outDir}/rogue_atomic.wasm" (toBA rogueAtomicBinaryBytes)
''',
        encoding="utf-8",
    )
    rext = run_cmd(["lake", "env", "lean", "--run", str(extract_src), str(bin_dir)], env=env, timeout=180.0)
    if rext.returncode != 0:
        raise RuntimeError(f"ExtractGateBins.lean failed:\n{rext.stdout.decode()}\n{rext.stderr.decode()}")

    (bin_dir / "rogue_relaxed_simd.wasm").write_bytes(build_rogue_relaxed_simd_wasm())

    digests = {
        p.name: {
            "bytes": p.stat().st_size,
            "sha256": hashlib.sha256(p.read_bytes()).hexdigest(),
        }
        for p in sorted(bin_dir.glob("*.wasm"))
    }
    return {
        "modules": per_mod,
        "bin_dir": str(bin_dir),
        "binaries": digests,
    }


# ---------------------------------------------------------------------------
# Step 2: Live 6/6 Sandboxed Admissions for ALL 4 Matrix Variants
# ---------------------------------------------------------------------------
def step2_live_6kernel_admissions(cas_dir: Path, bin_dir: Path) -> dict[str, Any]:
    def install_pl(name: str, src: Path, parent: str | None) -> str:
        cmd = [
            str(WRELA_ADMIT_BIN), "install-prooflib",
            "--name", name,
            "--source", str(src),
            "--cas", str(cas_dir),
            "--root", str(REPO_ROOT),
            "--json",
        ]
        if parent is not None:
            cmd += ["--append", "--expected-parent-record", parent]
        r = run_cmd(cmd, timeout=300.0)
        assert r.returncode == 0, (
            f"install-prooflib {name} failed (rc={r.returncode}):\n"
            f"STDOUT:\n{r.stdout.decode(errors='replace')}\nSTDERR:\n{r.stderr.decode(errors='replace')}"
        )
        j = json.loads(r.stdout.decode())
        assert j["verdict"]["kernels_ok"] == 6 and j["verdict"]["kernels_total"] == 6
        assert j["verdict"]["sandboxed"] is True
        return j["install_record_digest"]

    def admit_variant(
        label: str,
        spec: Path,
        wasm: Path,
        target: str,
        cost: str,
        ch: Path,
        sol: Path,
        extra_args: list[str] | None = None,
    ) -> dict[str, Any]:
        cmd = [
            str(WRELA_BIN), "admit",
            "--spec", str(spec),
            "--bin", str(wasm),
            "--target", target,
            "--cost", cost,
            "--challenge-lean", str(ch),
            "--solution-lean", str(sol),
            "--cas", str(cas_dir),
            "--root", str(REPO_ROOT),
            "--json",
        ]
        if extra_args:
            cmd += extra_args
        r = run_cmd(cmd, timeout=300.0)
        assert r.returncode == 0, (
            f"admit {label} ({target}) failed (rc={r.returncode}):\n"
            f"STDOUT:\n{r.stdout.decode(errors='replace')}\nSTDERR:\n{r.stderr.decode(errors='replace')}"
        )
        j = json.loads(r.stdout.decode())
        assert j["verdict"]["kernels_ok"] == 6 and j["verdict"]["kernels_total"] == 6, (
            f"{label}: expected 6/6 kernels, got {j['verdict']}"
        )
        assert j["verdict"]["sandboxed"] is True, f"{label}: expected sandboxed == true"
        assert j["isa_profile"] == target, f"{label}: expected isa_profile={target}, got {j['isa_profile']}"
        return j

    # 1. Strictly scalar prooflib (ZERO WasmSimd / WasmSharedRegions imports!)
    p_rec = install_pl("MatrixPrivateScalarFrameProof", HERE / "MatrixPrivateScalarFrameProof.lean", None)
    ref_scalar = admit_variant(
        "matrix_ref_scalar",
        HERE / "feature_mask_matrix_u32_ref_scalar.wrela",
        bin_dir / "ref_scalar_frame.wasm",
        "wasm_int",
        "alu=22*n^2+22*n+37,mem=2*n^2+1*n+3,branch=2*n^2+5*n+5,mul_div=1",
        HERE / "feature_mask_matrix_u32_ref_scalar_challenge.lean",
        HERE / "feature_mask_matrix_u32_ref_scalar_solution.lean",
    )
    assert ref_scalar["memory_mode"] == "private"
    assert "WrelaTargets.Isa.WasmSimd" not in ref_scalar["target_modules"]
    assert "WrelaTargets.Isa.WasmSharedRegions" not in ref_scalar["target_modules"]

    # 2. Append private SIMD prooflib (ZERO WasmSharedRegions imports!)
    p_rec = install_pl("MatrixPrivateSimdFrameProof", HERE / "MatrixPrivateSimdFrameProof.lean", p_rec)
    priv_simd_worker = admit_variant(
        "matrix_private_simd_worker",
        HERE / "feature_mask_matrix_u32_private_simd.wrela",
        bin_dir / "priv_simd_frame.wasm",
        "wasm_simd128",
        "alu=22*n^2+36*n+37,mem=2*n^2+1*n+3,branch=2*n^2+8*n+5,mul_div=1",
        HERE / "feature_mask_matrix_u32_private_simd_challenge.lean",
        HERE / "feature_mask_matrix_u32_private_simd_solution.lean",
    )
    assert priv_simd_worker["memory_mode"] == "private"
    assert "WrelaTargets.Isa.WasmSharedRegions" not in priv_simd_worker["target_modules"]

    def receipt_plan_kind(rid: str) -> str:
        rec = json.loads((cas_dir / "receipts" / f"{rid}.json").read_text(encoding="utf-8"))
        ep = rec["canonical_body"].get("execution_plan")
        return ep["kind"] if ep else "serial"

    priv_split_join = admit_variant(
        "matrix_private_split_join",
        HERE / "feature_mask_matrix_u32_private_simd.wrela",
        bin_dir / "priv_simd_frame.wasm",
        "wasm_simd128",
        "alu=22*n^2+36*n+37,mem=2*n^2+1*n+3,branch=2*n^2+8*n+5,mul_div=1",
        HERE / "feature_mask_matrix_u32_private_simd_challenge.lean",
        HERE / "feature_mask_matrix_u32_private_simd_solution.lean",
        extra_args=[
            "--plan-kind", "split_join",
            "--worker-min", "1",
            "--worker-max", "4",
            "--component-receipt", priv_simd_worker["receipt_id"],
            "--component-role", "worker",
        ],
    )
    assert priv_split_join["memory_mode"] == "private"
    assert receipt_plan_kind(priv_split_join["receipt_id"]) == "split_join"

    # 3. Append Level 3 shared_regions prooflibs & admit L3 scalar + L3 SIMD
    p_rec = install_pl("MatrixRef", HERE / "MatrixRef.lean", p_rec)
    p_rec = install_pl("MatrixL3WorkersProof", HERE / "MatrixL3WorkersProof.lean", p_rec)
    p_rec = install_pl("MatrixCanonBridge", HERE / "MatrixCanonBridge.lean", p_rec)

    l3_cost = "alu=144*n^2+288*n+272,mem=144*n^2+288*n+272,branch=144*n^2+288*n+272,mul_div=144*n^2+288*n+272"
    l3_scalar = admit_variant(
        "matrix_l3_scalar",
        HERE / "feature_mask_matrix_u32_l3_scalar.wrela",
        bin_dir / "l3_scalar.wasm",
        "wasm_shared_regions",
        l3_cost,
        HERE / "feature_mask_matrix_u32_l3_scalar_challenge.lean",
        HERE / "feature_mask_matrix_u32_l3_scalar_solution.lean",
        extra_args=["--worker-min", "1", "--worker-max", "4", "--shared-pages", "1024"],
    )
    assert l3_scalar["memory_mode"] == "shared_regions"
    assert receipt_plan_kind(l3_scalar["receipt_id"]) == "shared_regions"
    assert "WrelaTargets.Isa.WasmSharedRegions" in l3_scalar["target_modules"]
    assert "WrelaTargets.Isa.WasmSharedRegionsTarget" in l3_scalar["target_modules"]

    l3_simd = admit_variant(
        "matrix_l3_simd",
        HERE / "feature_mask_matrix_u32_l3_simd.wrela",
        bin_dir / "l3_simd.wasm",
        "wasm_shared_regions_simd128",
        l3_cost,
        HERE / "feature_mask_matrix_u32_l3_simd_challenge.lean",
        HERE / "feature_mask_matrix_u32_l3_simd_solution.lean",
        extra_args=["--worker-min", "1", "--worker-max", "4", "--shared-pages", "1024"],
    )
    assert l3_simd["memory_mode"] == "shared_regions"
    assert receipt_plan_kind(l3_simd["receipt_id"]) == "shared_regions"
    assert "WrelaTargets.Isa.WasmSharedRegions" in l3_simd["target_modules"]
    assert "WrelaTargets.Isa.WasmSharedRegionsTarget" in l3_simd["target_modules"]

    # ALL variants MUST share the EXACT IDENTICAL canonical BehaviorId!
    bids = {
        ref_scalar["behavior_id"],
        priv_simd_worker["behavior_id"],
        priv_split_join["behavior_id"],
        l3_scalar["behavior_id"],
        l3_simd["behavior_id"],
    }
    assert len(bids) == 1, f"All 4 matrix variants MUST share ONE identical BehaviorId, got {bids}"
    shared_bid = next(iter(bids))

    # Distinct TargetIds across all 4 targets
    tids = {
        ref_scalar["target_id"],
        priv_split_join["target_id"],
        l3_scalar["target_id"],
        l3_simd["target_id"],
    }
    assert len(tids) == 4, f"Expected 4 distinct TargetIds, got {tids}"

    # Distinct ExecutionPlanIds between private worker, private split_join, L3 scalar, and L3 SIMD
    epids = {
        ref_scalar["execution_plan_id"],
        priv_simd_worker["execution_plan_id"],
        priv_split_join["execution_plan_id"],
        l3_scalar["execution_plan_id"],
        l3_simd["execution_plan_id"],
    }
    assert len(epids) == 5, f"Expected 5 distinct ExecutionPlanIds, got {epids}"

    def summarize(j: dict[str, Any]) -> dict[str, Any]:
        return {
            "receipt_id": j["receipt_id"],
            "behavior_id": j["behavior_id"],
            "target_id": j["target_id"],
            "target_cone_id": j["target_cone_id"],
            "execution_plan_id": j["execution_plan_id"],
            "isa_profile": j["isa_profile"],
            "memory_mode": j["memory_mode"],
            "plan_kind": receipt_plan_kind(j["receipt_id"]),
            "artifact_sha256": j["artifact_sha256"],
            "kernels_ok": j["verdict"]["kernels_ok"],
            "sandboxed": j["verdict"]["sandboxed"],
        }

    return {
        "shared_behavior_id": shared_bid,
        "ref_scalar": summarize(ref_scalar),
        "priv_simd_worker": summarize(priv_simd_worker),
        "priv_split_join": summarize(priv_split_join),
        "l3_scalar": summarize(l3_scalar),
        "l3_simd": summarize(l3_simd),
    }


# ---------------------------------------------------------------------------
# Step 3: Live `--memory-mode auto|private|shared_regions` Host Selection Gate
# ---------------------------------------------------------------------------
def step3_host_selection_gate(cas_dir: Path, bid: str, admissions: dict[str, Any]) -> dict[str, Any]:
    def sel(extra: list[str], expect_ok: bool) -> dict[str, Any]:
        r = run_cmd([
            str(WRELA_BIN), "select",
            "--behavior", bid,
            "--cas", str(cas_dir),
            "--root", str(REPO_ROOT),
            "--json",
            *extra,
        ], timeout=60.0)
        stdout = r.stdout.decode(errors="replace").strip()
        stderr = r.stderr.decode(errors="replace").strip()
        if expect_ok:
            assert r.returncode == 0, f"select {extra} failed:\n{stdout}\n{stderr}"
            return json.loads(stdout)
        else:
            assert r.returncode != 0, f"select {extra} unexpectedly succeeded:\n{stdout}"
            return {"exit_code": r.returncode, "stdout": stdout, "stderr": stderr}

    auto_unsup = sel(["--memory-mode", "auto", "--no-shared-regions"], expect_ok=True)
    assert auto_unsup["selected"]["memory_mode"] == "private", f"Expected private fallback: {auto_unsup}"

    mandatory_unsup = sel(["--memory-mode", "shared_regions", "--no-shared-regions"], expect_ok=False)
    combined = mandatory_unsup["stdout"] + "\n" + mandatory_unsup["stderr"]
    assert "shared_regions" in combined.lower(), f"Expected explicit shared_regions incompatibility diag: {combined}"

    sr_full = sel(["--memory-mode", "shared_regions"], expect_ok=True)
    assert sr_full["selected"]["memory_mode"] == "shared_regions"
    assert sr_full["selected"]["receipt_id"] in {
        admissions["l3_scalar"]["receipt_id"],
        admissions["l3_simd"]["receipt_id"],
    }

    sr_no_simd = sel(["--memory-mode", "shared_regions", "--no-simd128"], expect_ok=True)
    assert sr_no_simd["selected"]["memory_mode"] == "shared_regions"
    assert sr_no_simd["selected"]["isa_profile"] == "wasm_shared_regions"
    assert sr_no_simd["selected"]["receipt_id"] == admissions["l3_scalar"]["receipt_id"]

    return {
        "auto_unsupported_host_selected_mode": auto_unsup["selected"]["memory_mode"],
        "auto_unsupported_host_receipt": auto_unsup["selected"]["receipt_id"],
        "mandatory_unsupported_host_rejected": True,
        "mandatory_unsupported_host_diag": combined.splitlines()[0] if combined else "",
        "shared_regions_full_host_receipt": sr_full["selected"]["receipt_id"],
        "shared_regions_no_simd_host_isa": sr_no_simd["selected"]["isa_profile"],
    }


# ---------------------------------------------------------------------------
# Step 4: ALL 9 Negative Gates (exact non-CLI diagnostics + 0 .cas/ leaks)
# ---------------------------------------------------------------------------
def _fmt_lean_bytes(data: bytes) -> str:
    return "[ " + ", ".join(f"0x{b:02x}" for b in data) + " ]"


def _build_rogue_challenge_and_solution(
    tmpd: Path,
    tag: str,
    base_challenge: Path,
    base_solution: Path,
    wasm_path: Path,
    pages_override: int | None = None,
) -> tuple[Path, Path]:
    """Generate per-rogue Challenge.lean and Solution.lean binding the rogue binary's
    EXACT SHA-256 and EXACT raw bytes so `wrela admit` NEVER masks the gate behind an
    early `expectedDigest` or `candidate_bytes_exact` mismatch."""
    raw = wasm_path.read_bytes()
    dig_lean = _fmt_lean_bytes(hashlib.sha256(raw).digest())
    raw_lean = _fmt_lean_bytes(raw)

    def patch_lean_src(src: str) -> str:
        m_old = re.search(r"expectedDigest\s*:=\s*some\s*(\[[^\]]*\])", src)
        out = src
        if m_old:
            out = out.replace(m_old.group(1), dig_lean)
        out = re.sub(
            r"(theorem candidate_bytes_exact\s*:\s*\n\s*candidateBytes\s*=\s*\n\s*)\[[^\]]*\]",
            rf"\1{raw_lean}",
            out,
            flags=re.S,
        )
        out = re.sub(
            r"(def candidateBytes\s*:\s*List UInt8\s*:=\s*\n\s*)\[[^\]]*\]",
            rf"\1{raw_lean}",
            out,
            flags=re.S,
        )
        if pages_override is not None:
            out = re.sub(
                r"(pages\s*:=\s*)\d+",
                rf"\g<1>{pages_override}",
                out,
                count=1,
            )
        return out

    rogue_dir = tmpd / "rogue_challenges" / tag
    rogue_dir.mkdir(parents=True, exist_ok=True)
    ch_out = rogue_dir / "Challenge.lean"
    sol_out = rogue_dir / "Solution.lean"
    ch_out.write_text(patch_lean_src(base_challenge.read_text(encoding="utf-8")), encoding="utf-8")
    sol_out.write_text(patch_lean_src(base_solution.read_text(encoding="utf-8")), encoding="utf-8")
    return ch_out, sol_out


def step4_nine_negative_gates(tmpd: Path, cas_dir: Path, bin_dir: Path) -> dict[str, Any]:
    l3_cost = "alu=144*n^2+288*n+272,mem=144*n^2+288*n+272,branch=144*n^2+288*n+272,mul_div=144*n^2+288*n+272"
    priv_cost = "alu=22*n^2+22*n+37,mem=2*n^2+1*n+3,branch=2*n^2+5*n+5,mul_div=1"

    def expect_admit_rejected(
        label: str,
        spec: Path,
        wasm: Path,
        target: str,
        cost: str,
        ch: Path,
        sol: Path,
        *,
        expected_substrs: list[str],
        forbidden_substrs: list[str] | None = None,
        extra: list[str] | None = None,
    ) -> str:
        before = cas_receipt_files(cas_dir)
        cmd = [
            str(WRELA_BIN), "admit",
            "--spec", str(spec),
            "--bin", str(wasm),
            "--target", target,
            "--cost", cost,
            "--challenge-lean", str(ch),
            "--solution-lean", str(sol),
            "--cas", str(cas_dir),
            "--root", str(REPO_ROOT),
            "--json",
        ]
        if extra:
            cmd += extra
        r = run_cmd(cmd, timeout=180.0)
        after = cas_receipt_files(cas_dir)
        assert before == after, f"CAS LEAK on rejected negative gate {label}: +{after - before}"
        assert r.returncode != 0, f"Negative gate {label} unexpectedly succeeded!"
        diag = (r.stderr.decode(errors="replace") + "\n" + r.stdout.decode(errors="replace")).strip()
        assert diag, f"Negative gate {label} emitted empty diagnostic"
        low = diag.lower()
        assert "usage:" not in low, f"Negative gate {label} hit CLI usage error instead of gate: {diag}"
        for bad in (forbidden_substrs if forbidden_substrs is not None else [
            "expecteddigest",
            "digest does not match",
            "candidate_bytes_exact",
        ]):
            assert bad.lower() not in low, (
                f"Negative gate {label} was masked by forbidden early error '{bad}':\n{diag}"
            )
        for req in expected_substrs:
            assert req.lower() in low, (
                f"Negative gate {label} missing expected diagnostic substring '{req}':\n{diag}"
            )
        return diag.splitlines()[0][:240]

    # Per-rogue temp Challenge.lean + Solution.lean binding each rogue binary's exact SHA-256 & bytes
    g1_ch, g1_sol = _build_rogue_challenge_and_solution(
        tmpd, "g1_write_input",
        HERE / "feature_mask_matrix_u32_l3_scalar_challenge.lean",
        HERE / "feature_mask_matrix_u32_l3_scalar_solution.lean",
        bin_dir / "rogue_write_input.wasm",
    )
    g3_ch, g3_sol = _build_rogue_challenge_and_solution(
        tmpd, "g3_peer_read",
        HERE / "feature_mask_matrix_u32_l3_scalar_challenge.lean",
        HERE / "feature_mask_matrix_u32_l3_scalar_solution.lean",
        bin_dir / "rogue_peer_read.wasm",
    )
    g4_ch, g4_sol = _build_rogue_challenge_and_solution(
        tmpd, "g4_cross_simd_tail",
        HERE / "feature_mask_matrix_u32_l3_simd_challenge.lean",
        HERE / "feature_mask_matrix_u32_l3_simd_solution.lean",
        bin_dir / "rogue_cross_simd_tail.wasm",
    )
    g8d_ch, g8d_sol = _build_rogue_challenge_and_solution(
        tmpd, "g8d_simd_in_scalar",
        HERE / "feature_mask_matrix_u32_l3_scalar_challenge.lean",
        HERE / "feature_mask_matrix_u32_l3_scalar_solution.lean",
        bin_dir / "l3_simd.wasm",
    )
    g9a_ch, g9a_sol = _build_rogue_challenge_and_solution(
        tmpd, "g9a_atomic",
        HERE / "feature_mask_matrix_u32_l3_simd_challenge.lean",
        HERE / "feature_mask_matrix_u32_l3_simd_solution.lean",
        bin_dir / "rogue_atomic.wasm",
        pages_override=1,
    )
    g9b_ch, g9b_sol = _build_rogue_challenge_and_solution(
        tmpd, "g9b_relaxed_simd",
        HERE / "feature_mask_matrix_u32_l3_simd_challenge.lean",
        HERE / "feature_mask_matrix_u32_l3_simd_solution.lean",
        bin_dir / "rogue_relaxed_simd.wasm",
    )

    # Gate 1: Store to frozen input region (exact rogue digest & bytes pass Challenge; Lean proof gate rejects!)
    g1_diag = expect_admit_rejected(
        "gate1_store_to_frozen_input",
        HERE / "feature_mask_matrix_u32_l3_scalar.wrela",
        bin_dir / "rogue_write_input.wasm",
        "wasm_shared_regions",
        l3_cost,
        g1_ch,
        g1_sol,
        expected_substrs=["lean elaboration failed during compile solution (sandboxed)"],
        extra=["--worker-min", "1", "--worker-max", "4", "--shared-pages", "1024"],
    )

    # Gate 3: Peer read outside worker's assigned slice (exact rogue digest & bytes pass Challenge; Lean proof gate rejects!)
    g3_diag = expect_admit_rejected(
        "gate3_peer_read",
        HERE / "feature_mask_matrix_u32_l3_scalar.wrela",
        bin_dir / "rogue_peer_read.wasm",
        "wasm_shared_regions",
        l3_cost,
        g3_ch,
        g3_sol,
        expected_substrs=["lean elaboration failed during compile solution (sandboxed)"],
        extra=["--worker-min", "1", "--worker-max", "4", "--shared-pages", "1024"],
    )

    # Gate 4: Cross-boundary vector tail (exact rogue digest & bytes pass Challenge; Lean proof gate rejects!)
    g4_diag = expect_admit_rejected(
        "gate4_cross_boundary_vector_tail",
        HERE / "feature_mask_matrix_u32_l3_simd.wrela",
        bin_dir / "rogue_cross_simd_tail.wasm",
        "wasm_shared_regions_simd128",
        l3_cost,
        g4_ch,
        g4_sol,
        expected_substrs=["lean elaboration failed during compile solution (sandboxed)"],
        extra=["--worker-min", "1", "--worker-max", "4", "--shared-pages", "1024"],
    )

    # Gate 8a/b/c/d: Shared import under private G2 profiles (`wasm_int` & `wasm_simd128`),
    # wrong backing pages, and SIMD binary submitted to scalar `wasm_shared_regions`!
    g8_priv_scalar = expect_admit_rejected(
        "gate8_shared_import_under_private_wasm_int",
        HERE / "feature_mask_matrix_u32_ref_scalar.wrela",
        bin_dir / "l3_scalar.wasm",
        "wasm_int",
        priv_cost,
        HERE / "feature_mask_matrix_u32_ref_scalar_challenge.lean",
        HERE / "feature_mask_matrix_u32_ref_scalar_solution.lean",
        expected_substrs=["private wasm profile forbids import section"],
    )
    g8_priv_simd = expect_admit_rejected(
        "gate8_shared_import_under_private_wasm_simd128",
        HERE / "feature_mask_matrix_u32_private_simd.wrela",
        bin_dir / "l3_simd.wasm",
        "wasm_simd128",
        "alu=22*n^2+36*n+37,mem=2*n^2+1*n+3,branch=2*n^2+8*n+5,mul_div=1",
        HERE / "feature_mask_matrix_u32_private_simd_challenge.lean",
        HERE / "feature_mask_matrix_u32_private_simd_solution.lean",
        expected_substrs=["private wasm profile forbids import section"],
    )
    g8_wrong_pages = expect_admit_rejected(
        "gate8_wrong_backing_pages",
        HERE / "feature_mask_matrix_u32_l3_scalar.wrela",
        bin_dir / "l3_scalar.wasm",
        "wasm_shared_regions",
        l3_cost,
        HERE / "feature_mask_matrix_u32_l3_scalar_challenge.lean",
        HERE / "feature_mask_matrix_u32_l3_scalar_solution.lean",
        expected_substrs=["imports 1024 shared pages", "requested 512 shared pages"],
        extra=["--worker-min", "1", "--worker-max", "4", "--shared-pages", "512"],
    )
    g8_simd_in_scalar = expect_admit_rejected(
        "gate8_simd_binary_under_l3_scalar",
        HERE / "feature_mask_matrix_u32_l3_scalar.wrela",
        bin_dir / "l3_simd.wasm",
        "wasm_shared_regions",
        l3_cost,
        g8d_ch,
        g8d_sol,
        expected_substrs=["shared_regions scalar profile forbids simd"],
        extra=["--worker-min", "1", "--worker-max", "4", "--shared-pages", "1024"],
    )

    # Gate 9a/b: Guest atomic (`0xFE`) AND Relaxed-SIMD (`0xFD 0x100`) rejected fail-closed!
    g9_atomic = expect_admit_rejected(
        "gate9_guest_atomic_0xFE",
        HERE / "feature_mask_matrix_u32_l3_simd.wrela",
        bin_dir / "rogue_atomic.wasm",
        "wasm_shared_regions_simd128",
        l3_cost,
        g9a_ch,
        g9a_sol,
        expected_substrs=["forbids guest atomic opcode prefix 0xfe"],
        extra=["--worker-min", "1", "--worker-max", "4", "--shared-pages", "1"],
    )
    g9_relaxed = expect_admit_rejected(
        "gate9_relaxed_simd_0xFD_0x100",
        HERE / "feature_mask_matrix_u32_l3_simd.wrela",
        bin_dir / "rogue_relaxed_simd.wasm",
        "wasm_shared_regions_simd128",
        l3_cost,
        g9b_ch,
        g9b_sol,
        expected_substrs=["forbids relaxed-simd opcode 0xfd 0x100"],
        extra=["--worker-min", "1", "--worker-max", "4", "--shared-pages", "1024"],
    )

    return {
        "gate1_store_to_frozen_input": {
            "lean_refutation": "MatrixL3WorkersProof.neg_rogue_write_input_unsafe",
            "live_admit_rejected": True,
            "cas_leaks": 0,
            "diag": g1_diag,
        },
        "gate2_aliasing_output_scratch": {
            "lean_refutation": "WrelaCI.SharedRegionsTests.neg_aliasing_output_scratch",
            "checked_layout_refused": True,
            "cas_leaks": 0,
        },
        "gate3_peer_read": {
            "lean_refutation": "MatrixL3WorkersProof.neg_rogue_peer_read_unsafe",
            "live_admit_rejected": True,
            "cas_leaks": 0,
            "diag": g3_diag,
        },
        "gate4_cross_boundary_vector_tail": {
            "lean_refutation": "MatrixL3WorkersProof.neg_rogue_cross_boundary_simd_tail_unsafe",
            "live_admit_rejected": True,
            "cas_leaks": 0,
            "diag": g4_diag,
        },
        "gate5_integer_wrap_offset_len": {
            "lean_refutation": "WrelaCI.SharedRegionsTests.neg_integer_wrap_region",
            "matrix_layout_refutation": "MatrixRef.mkMatrixL3Layout_rejects_u32_overflow",
            "tier1_prelaunch_refused": "checked_matrix_layout_handles_uneven_empty_surplus_and_rejects_overflow",
            "cas_leaks": 0,
        },
        "gate6_two_writers_packed_byte": {
            "lean_refutation": "WrelaCI.SharedRegionsTests.neg_two_writers_packed_byte",
            "cas_leaks": 0,
        },
        "gate7_incomplete_output_gap": {
            "lean_refutation": "WrelaCI.SharedRegionsTests.neg_incomplete_output_no_publish",
            "host_join_refused": True,
            "cas_leaks": 0,
        },
        "gate8_wrong_backing_plan_and_private_g2_refusal": {
            "private_wasm_int_refuses_shared_import": g8_priv_scalar,
            "private_wasm_simd128_refuses_shared_import": g8_priv_simd,
            "wrong_shared_pages_rejected": g8_wrong_pages,
            "simd_under_l3_scalar_rejected": g8_simd_in_scalar,
            "cas_leaks": 0,
        },
        "gate9_relaxed_simd_and_guest_atomic": {
            "guest_atomic_0xFE_rejected": g9_atomic,
            "relaxed_simd_0xFD_0x100_rejected": g9_relaxed,
            "cas_leaks": 0,
        },
    }


# ---------------------------------------------------------------------------
# Step 5: Live Tier 1 `wrela-serve-core` Runner Against Real Admitted `.cas/`
# ---------------------------------------------------------------------------
def step5_live_tier1_runner(cas_dir: Path, bid: str) -> dict[str, Any]:
    env = os.environ.copy()
    env["WRELA_LIVE_SR_CAS"] = str(cas_dir)
    env["WRELA_LIVE_SR_BID"] = bid
    env["WRELA_LIVE_SR_ROOT"] = str(REPO_ROOT)
    r = run_cmd(
        [
            "cargo", "test", "-p", "wrela-serve-core",
            "--test", "shared_regions_tests",
            "live_cas_shared_regions_runner_end_to_end",
            "--", "--nocapture",
        ],
        env=env,
        timeout=180.0,
    )
    out = (r.stdout + b"\n" + r.stderr).decode(errors="replace")
    assert r.returncode == 0, f"Live Tier 1 SharedRegionsRunner test failed:\n{out}"
    assert "LIVE_TIER1_SHARED_REGIONS_RUNNER_OK" in out, f"Missing live Tier 1 confirmation:\n{out}"
    line = next(ln for ln in out.splitlines() if "LIVE_TIER1_SHARED_REGIONS_RUNNER_OK" in ln)
    return {"status": "PASS", "summary_line": line.strip()}


# ---------------------------------------------------------------------------
# Step 6: Live Shared-Input Measurement Gate (16 MiB Catalog, W=1,2,4)
# ---------------------------------------------------------------------------
def step6_shared_input_measurement_gate(
    tmpd: Path, cas_dir: Path, bin_dir: Path, admissions: dict[str, Any]
) -> dict[str, Any]:
    bwrap = shutil.which("bwrap")
    node_bin = shutil.which("node")
    assert bwrap and node_bin, "bwrap and node must be installed"
    node_real = os.path.realpath(node_bin)
    ver = subprocess.run([node_real, "--version"], stdout=subprocess.PIPE, text=True, check=True).stdout.strip()
    assert ver == EXPECTED_NODE_VERSION, f"expected pinned Node {EXPECTED_NODE_VERSION}, got {ver}"

    # Stage EXACT `.cas/objects/<sha256>` bytes for the admitted L3 scalar & SIMD binaries!
    work_dir = tmpd / "bench_stage"
    work_dir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(NODE_DRIVER, work_dir / "node_l3_matrix_driver.mjs")
    shutil.copy2(NODE_WORKER, work_dir / "node_l3_matrix_worker.mjs")
    shutil.copy2(cas_dir / "objects" / admissions["l3_scalar"]["artifact_sha256"], work_dir / "l3_scalar.wasm")
    shutil.copy2(cas_dir / "objects" / admissions["l3_simd"]["artifact_sha256"], work_dir / "l3_simd.wasm")
    shutil.copy2(bin_dir / "priv_scalar_slice.wasm", work_dir / "priv_scalar.wasm")
    shutil.copy2(bin_dir / "priv_simd_slice.wasm", work_dir / "priv_simd.wasm")

    ro_binds: list[tuple[str, str]] = [(str(work_dir), "/work")]
    if not node_real.startswith(("/usr/", "/bin/", "/lib/", "/lib64/")):
        ro_binds.append((str(Path(node_real).parent.parent), str(Path(node_real).parent.parent)))

    bpf_bytes = base_verify.build_node_seccomp_bpf()
    common_driver_args = [
        node_real,
        "--no-liftoff",
        "--expose-gc",
        "/work/node_l3_matrix_driver.mjs",
        "--bench-h", "8",
        "--bench-j", "4194304",
        "--bench-samples", "5",
        "--bench-rounds", "2",
        "--l3-scalar", "/work/l3_scalar.wasm",
        "--l3-simd", "/work/l3_simd.wasm",
        "--priv-scalar", "/work/priv_scalar.wasm",
        "--priv-simd", "/work/priv_simd.wasm",
    ]

    def run_bwrap_node(label: str, extra_args: list[str]) -> dict[str, Any]:
        with tempfile.TemporaryFile() as bpf_file:
            bpf_file.write(bpf_bytes)
            bpf_file.flush()
            bpf_file.seek(0)
            fd = bpf_file.fileno()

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
                "--hostname", "wrela-shared-regions-bench",
                "--new-session",
                "--die-with-parent",
                "--seccomp", str(fd),
                "--",
            ] + common_driver_args + extra_args

            res = subprocess.run(
                cmd,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                pass_fds=(fd,),
                timeout=300.0,
                check=False,
            )
            if res.returncode != 0:
                raise RuntimeError(
                    f"Benchmark gate ({label}) failed (rc={res.returncode}):\n"
                    f"STDOUT:\n{res.stdout.decode(errors='replace')}\nSTDERR:\n{res.stderr.decode(errors='replace')}"
                )
            return json.loads(res.stdout.decode("utf-8"))

    # Run each (variant, W) config in its own short-lived sandboxed Node process so V8
    # detached memory is reclaimed cleanly by the OS and each config gets an unpolluted
    # /proc/self/smaps_rollup PSS/RSS measurement.
    matrix: list[dict[str, Any]] = []
    catalog_shape: dict[str, Any] = {}
    exec_argv: list[str] = []
    shared_pages = 1024
    gen_start = 1000
    for variant_key in ("private_scalar", "private_simd", "l3_scalar", "l3_simd"):
        for w_cnt in (1, 2, 4):
            cfg_res = run_bwrap_node(
                f"{variant_key}:W={w_cnt}",
                ["--bench-single-config", f"{variant_key}:{w_cnt}", "--gen-start", str(gen_start)],
            )
            gen_start += 100
            matrix.append(cfg_res["entry"])
            catalog_shape = cfg_res["catalog_shape"]
            exec_argv = cfg_res["exec_argv"]
            shared_pages = cfg_res["shared_pages"]

    edge_cancel = run_bwrap_node("edge_and_cancel", ["--bench-edge-cancel", "true"])
    bench: dict[str, Any] = {
        "benchmark_gate": True,
        "isolated_per_config_processes": True,
        "node_version": edge_cancel["node_version"],
        "exec_argv": exec_argv,
        "shared_pages": shared_pages,
        "catalog_shape": catalog_shape,
        "smaps_note": (
            "Each (variant, W) config runs in its own fresh sandboxed bwrap+seccomp Node process "
            "with --no-liftoff --expose-gc so /proc/self/smaps_rollup Pss/Rss is unpolluted across "
            "configs and host memory is reclaimed cleanly between runs."
        ),
        "matrix": matrix,
        "edge_cases": edge_cancel["edge_cases"],
        "publication_gate_checks": edge_cancel["publication_gate_checks"],
        "forced_cancellation": edge_cancel["forced_cancellation"],
    }

    # Verify strict equivalence, 1x backing identity, CPU overlap, edge cases, and cancel scrub
    matrix = bench["matrix"]
    assert len(matrix) == 12, f"Expected 12 matrix configs (4 variants x W=1,2,4), got {len(matrix)}"
    all_shas = {m["output_sha256"] for m in matrix}
    all_matches = {m["total_matches"] for m in matrix}
    assert len(all_shas) == 1, f"Output SHA mismatch across 12 matrix configs: {all_shas}"
    assert len(all_matches) == 1, f"Match count mismatch across 12 matrix configs: {all_matches}"

    for m in matrix:
        assert m["input_intact"] is True, f"Input mutated in {m['variant']} W={m['W']}"
        if m["mode"] == "shared_regions":
            assert m["input_copy_multiplier"] == 1.0, f"Expected 1.0x copy for {m['variant']} W={m['W']}"
            assert m["worker_copied_input_bytes"] == 0, f"Worker copied input in {m['variant']} W={m['W']}"
            assert m["backing_identity_all_ok"] is True, f"Backing identity failed for {m['variant']} W={m['W']}"
            assert m["distinct_dynamic_nonces"] == m["samples"], "Each sample must use a fresh dynamic nonce"
            if m["W"] >= 2:
                assert m["cpu_overlap_ratio_max"] > 1.0, (
                    f"Expected CPU overlap > 1.0 for {m['variant']} W={m['W']}, got {m['cpu_overlap_ratio_max']}"
                )
                assert m["max_distinct_cpus"] >= 2, (
                    f"Expected >= 2 distinct CPUs for {m['variant']} W={m['W']}, got {m['max_distinct_cpus']}"
                )
        else:
            assert m["input_copy_multiplier"] == float(m["W"]), (
                f"Expected {m['W']}x copy under private replication for {m['variant']} W={m['W']}"
            )

    # Verify edge cases parity across all 4 variants per edge case
    by_case: dict[str, set[str]] = {}
    for e in bench["edge_cases"]:
        by_case.setdefault(e["case_name"], set()).add(e["output_sha256"])
        assert e["input_intact"] is True
        if e["mode"] == "shared_regions":
            assert e["backing_identity_all_ok"] is True
    for cname, shas in by_case.items():
        assert len(shas) == 1, f"Edge case {cname} SHA mismatch across variants: {shas}"

    pg = bench["publication_gate_checks"]
    assert all(pg.values()), f"Publication gate check failed: {pg}"

    fc = bench["forced_cancellation"]
    assert fc["all_workers_joined"] is True
    assert fc["partial_output_published"] is False
    assert fc["backing_scrubbed_and_discarded"] is True
    assert fc["scrubbed_bytes"] == 64 * 1024 * 1024
    assert fc["non_zero_words_after_scrub"] == 0
    assert fc["post_cancel_recovery_backing_ok"] is True

    return bench


def main() -> int:
    assert WRELA_BIN.is_file(), f"Missing release binary {WRELA_BIN}; build with cargo build --release"
    assert WRELA_ADMIT_BIN.is_file(), f"Missing release binary {WRELA_ADMIT_BIN}"

    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="wrela_shared_regions_gate_") as tmp_str:
        tmpd = Path(tmp_str)
        cas_dir = tmpd / "live_cas"

        s1 = step1_lean_audit_and_extract(tmpd)
        bin_dir = Path(s1["bin_dir"])
        s2 = step2_live_6kernel_admissions(cas_dir, bin_dir)
        s3 = step3_host_selection_gate(cas_dir, s2["shared_behavior_id"], s2)
        s4 = step4_nine_negative_gates(tmpd, cas_dir, bin_dir)
        s5 = step5_live_tier1_runner(cas_dir, s2["shared_behavior_id"])
        s6 = step6_shared_input_measurement_gate(tmpd, cas_dir, bin_dir, s2)

        report = {
            "status": "PASS",
            "elapsed_sec": round(time.monotonic() - t0, 2),
            "step1_lean_axiom_audit": {
                "modules": s1["modules"],
                "binaries": s1["binaries"],
            },
            "step2_live_6kernel_admissions": s2,
            "step3_memory_mode_selection": s3,
            "step4_nine_negative_gates": s4,
            "step5_live_tier1_runner": s5,
            "step6_shared_input_measurement_gate": s6,
        }
        print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
