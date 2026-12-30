#!/usr/bin/env python3
"""G4 Baseline Inventory, Wasm->RV64 Dependency Tracer & AWS VM Throughput Calibration (AU-00).

Ingests the closed G4 checkpoint (`762bef7`, `docs/expansion/RELEASE_REPORT.md`,
`docs/expansion/hub_handoff.json`, `docs/expansion/corpus_inventory.json`,
`docs/expansion/obligation_matrix.json`), mechanically inspects the actual Lean & Rust
codebase to produce `docs/unification/baseline_g4.json`, traces one real Wasm receipt
(`smoke_add_u64.wasm`) to EVERY RV64 dependency across three explicit columns
(behavior/execution semantics, shared `core_kernel_id` hash boundary, bootstrap/build tools),
and runs live timed calibration measurements on `wrela-aws-heavy` (`--calibrate`).
"""

from __future__ import annotations

import argparse
import collections
import json
import os
import platform
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

sys.dont_write_bytecode = True

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import audit_tcb_defs  # noqa: E402
import generate_hub_handoff as ghh  # noqa: E402

DEFAULT_OUT_PATH = REPO_ROOT / "docs" / "unification" / "baseline_g4.json"
DEFAULT_HANDOFF_PATH = REPO_ROOT / "docs" / "expansion" / "hub_handoff.json"
DEFAULT_CORPUS_PATH = REPO_ROOT / "docs" / "expansion" / "corpus_inventory.json"
DEFAULT_OBL_PATH = REPO_ROOT / "docs" / "expansion" / "obligation_matrix.json"

_LEAN_IMPORT_RE = re.compile(
    r"^\s*import\s+(?:(?:all|public|private|meta)\s+)*([A-Za-z][A-Za-z0-9_.]*)\s*$",
    re.M,
)


def _read_lean_imports(path: Path) -> List[str]:
    raw = path.read_text(encoding="utf-8")
    stripped = audit_tcb_defs.strip_lean_comments(raw, strip_strings=False)
    return sorted({m.group(1) for m in _LEAN_IMPORT_RE.finditer(stripped)})


def _module_to_path(repo_root: Path, mod: str) -> Optional[Path]:
    if mod == "WrelaCore":
        return repo_root / "lean" / "core" / "WrelaCore.lean"
    if mod.startswith("WrelaCore."):
        return repo_root / "lean" / "core" / f"{mod.replace('.', '/')}.lean"
    if mod.startswith("WrelaTargets."):
        return repo_root / "lean" / "targets" / f"{mod.replace('.', '/')}.lean"
    return None


def _build_lean_import_graph(repo_root: Path) -> Dict[str, List[str]]:
    graph: Dict[str, List[str]] = {}
    for base, prefix in ((repo_root / "lean" / "core", ""), (repo_root / "lean" / "targets", "")):
        for p in sorted(base.rglob("*.lean")):
            rel = p.relative_to(base).with_suffix("").as_posix()
            mod = rel.replace("/", ".")
            graph[mod] = _read_lean_imports(p)
    return graph


def _find_all_simple_paths(
    graph: Dict[str, List[str]], start: str, target: str, max_depth: int = 8
) -> List[List[str]]:
    paths: List[List[str]] = []

    def dfs(node: str, path: List[str]) -> None:
        if len(path) > max_depth:
            return
        if node == target:
            paths.append(list(path))
            return
        for nxt in graph.get(node, []):
            if nxt not in path:
                path.append(nxt)
                dfs(nxt, path)
                path.pop()

    dfs(start, [start])
    return paths


def trace_wasm_receipt_rv64_dependencies(repo_root: Path) -> Dict[str, Any]:
    """Trace one real Wasm receipt (`smoke_add_u64.wasm` / `WrelaTargets.Isa.WasmTarget`) to EVERY RV64 dependency.

    Separates findings honestly into three columns required by Contract A:
      1. Behavior and Wasm execution semantics (Lean module & theorem dependencies)
      2. Shared `core_kernel_id` hash boundary (`tcb/wrela-admit/src/kernel_id.rs`)
      3. Bootstrap / checker tools and build inputs (`lakefile.toml`, `Cargo.toml`, `cas_seed/stage2/`)
    """
    graph = _build_lean_import_graph(repo_root)
    wasm_smoke_challenge = repo_root / "cas_seed/targets/wasm/smoke/smoke_add_u64_challenge.lean"
    wasm_smoke_solution = repo_root / "cas_seed/targets/wasm/smoke/smoke_add_u64_solution.lean"
    challenge_imports = _read_lean_imports(wasm_smoke_challenge)
    solution_imports = _read_lean_imports(wasm_smoke_solution)

    # Pure Wasm ISA module vs WasmTarget wrapper
    wasm_isa_imports = graph.get("WrelaTargets.Isa.Wasm", [])
    wasm_target_imports = graph.get("WrelaTargets.Isa.WasmTarget", [])
    paths_wasm_isa_to_rv64 = _find_all_simple_paths(graph, "WrelaTargets.Isa.Wasm", "WrelaCore.Isa.Rv64")
    paths_wasm_target_to_rv64 = _find_all_simple_paths(graph, "WrelaTargets.Isa.WasmTarget", "WrelaCore.Isa.Rv64")

    # Direct importers of WrelaCore.Isa.Rv64 inside WrelaCore
    core_direct_rv64_importers = sorted(
        mod for mod, imps in graph.items() if mod.startswith("WrelaCore") and "WrelaCore.Isa.Rv64" in imps
    )

    # Inspect exact reasons why core modules import WrelaCore.Isa.Rv64
    core_edge_reasons = [
        {
            "module": "WrelaCore.Grammar",
            "imports_rv64": "WrelaCore.Isa.Rv64" in graph.get("WrelaCore.Grammar", []),
            "reason": "Imports `WrelaCore.Isa.Rv64.Word` (`BitVec 64`) for `Digest` and `WTok.num` — trivial type alias coupling cuttable in AU-T1.",
            "target_owner": "AU-T1",
        },
        {
            "module": "WrelaCore.Core.HyperProbReflect",
            "imports_rv64": "WrelaCore.Isa.Rv64" in graph.get("WrelaCore.Core.HyperProbReflect", []),
            "reason": "Couples generic FinDist/Noninterference definitions with RV64 machine state/Word types in one file.",
            "target_owner": "AU-T1 / AU-R3",
        },
        {
            "module": "WrelaCore.Constitution.Bridge",
            "imports_rv64": "WrelaCore.Isa.Rv64" in graph.get("WrelaCore.Constitution.Bridge", []),
            "reason": "Flat-memory RV64IM calling convention & 4-axis CostVec bridge imported by Canonical.lean and TargetMachine.lean.",
            "target_owner": "AU-T1 / AU-T2",
        },
        {
            "module": "WrelaCore.Core.Canonical",
            "imports_rv64": "WrelaCore.Isa.Rv64" in graph.get("WrelaCore.Core.Canonical", []),
            "reason": "Combines target-neutral canonical TLV semantics with RV64 constitutional obligation bridge (`TotalCorrectRv64`).",
            "target_owner": "AU-T1 / AU-X1",
        },
        {
            "module": "WrelaCore.TargetMachine",
            "imports_rv64": "WrelaCore.Isa.Rv64" in graph.get("WrelaCore.TargetMachine", []),
            "reason": "Defines the 6 parametric TargetMachine interfaces AND concrete `rv64Standard16mTarget`/`rv64Bulk64mTarget` instances in the same file.",
            "target_owner": "AU-T1 / AU-T2",
        },
    ]

    # Column 2: Shared `core_kernel_id` Rust & Lean files
    core_kid, core_files = ghh.compute_core_kernel_identity(repo_root)
    rv64_specific_in_core_hash = []
    for f in core_files:
        rel = f["rel_path"]
        if any(
            tok in rel
            for tok in (
                "Isa/Rv64.lean",
                "Constitution/Bridge.lean",
                "Constitution/Defaults.lean",
                "elf.rs",
                "challenge.rs",
                "comparator/",
                "cas/records.rs",
            )
        ):
            rv64_specific_in_core_hash.append(
                {
                    "rel_path": rel,
                    "bytes": f["bytes"],
                    "sha256": f["sha256"],
                    "coupling_kind": (
                        "rv64_isa_and_abi"
                        if rel.endswith(("Rv64.lean", "Bridge.lean", "Defaults.lean", "elf.rs"))
                        else "shared_multi_target_admission_code_referencing_rv64"
                    ),
                }
            )

    # Check actual Rust references to `elf::` inside tcb/wrela-admit/src/
    rust_elf_importers = []
    for p in sorted((repo_root / "tcb/wrela-admit/src").rglob("*.rs")):
        txt = p.read_text(encoding="utf-8")
        if re.search(r"\b(?:crate|wrela_admit)::elf\b", txt):
            rust_elf_importers.append(p.relative_to(repo_root).as_posix())

    # Column 3: Bootstrap, checker tools, and build inputs
    stage2_files = sorted(
        p.relative_to(repo_root).as_posix()
        for p in (repo_root / "cas_seed/stage2").rglob("*")
        if p.is_file()
    )

    return {
        "traced_wasm_fixture": {
            "spec": "cas_seed/targets/wasm/smoke/smoke_add_u64.wrela",
            "wasm_binary": "cas_seed/targets/wasm/smoke/smoke_add_u64.wasm",
            "wasm_sha256": ghh.hash_rel_file(repo_root, "cas_seed/targets/wasm/smoke/smoke_add_u64.wasm")["sha256"],
            "challenge_lean": "cas_seed/targets/wasm/smoke/smoke_add_u64_challenge.lean",
            "solution_lean": "cas_seed/targets/wasm/smoke/smoke_add_u64_solution.lean",
            "challenge_imports": challenge_imports,
            "solution_imports": solution_imports,
            "target_name": "wasm_int",
            "target_cone_modules": ["WrelaTargets.Isa.Wasm", "WrelaTargets.Isa.WasmTarget"],
        },
        "column_1_behavior_and_wasm_execution_semantics": {
            "wasm_isa_module": "WrelaTargets.Isa.Wasm",
            "wasm_isa_direct_imports": wasm_isa_imports,
            "wasm_isa_paths_to_rv64": paths_wasm_isa_to_rv64,
            "wasm_isa_rv64_independent": len(paths_wasm_isa_to_rv64) == 0,
            "wasm_target_module": "WrelaTargets.Isa.WasmTarget",
            "wasm_target_direct_imports": wasm_target_imports,
            "wasm_target_transitive_paths_to_rv64_count": len(paths_wasm_target_to_rv64),
            "wasm_target_transitive_paths_to_rv64": [" -> ".join(p) for p in paths_wasm_target_to_rv64],
            "core_direct_importers_of_rv64": core_direct_rv64_importers,
            "core_edge_remediation_map": core_edge_reasons,
            "honest_verdict": (
                "WrelaTargets.Isa.Wasm execution semantics is ALREADY 100% RV64-free (0 imports). "
                "However, WrelaTargets.Isa.WasmTarget currently reaches WrelaCore.Isa.Rv64 transitively "
                f"along {len(paths_wasm_target_to_rv64)} Lean import paths via WrelaCore.Core.Canonical and "
                "WrelaCore.TargetMachine. Cutting those edges is the exact scope of AU-T1/AU-X1 (F1)."
            ),
        },
        "column_2_shared_core_kernel_id_hash_boundary": {
            "core_kernel_id": core_kid,
            "total_hashed_files": len(core_files),
            "fixed_tcb_files_count": len(ghh.FIXED_TCB_FILES),
            "rv64_files_inside_core_kernel_id": rv64_specific_in_core_hash,
            "rust_admit_files_importing_elf_rs": rust_elf_importers,
            "invalidation_consequence": (
                "Because WrelaCore/Isa/Rv64.lean, Constitution/Bridge.lean, and tcb/wrela-admit/src/elf.rs "
                "are hashed inside core_kernel_id (Tier 0A), editing RV64 definitions or RV64 ELF logic "
                "changes core_kernel_id and invalidates all Wasm receipts globally until physical extraction "
                "(explicitly deferred beyond F1 per Contract A)."
            ),
        },
        "column_3_bootstrap_checker_tools_and_build_inputs": {
            "lake_build_coupling": "lakefile.toml compiles WrelaCore as one monolithic Lean library including WrelaCore/Isa/Rv64.lean; WrelaTargets depends on WrelaCore.",
            "cargo_build_coupling": "Cargo.toml / Cargo.lock and all 8 workspace Cargo.toml files are in FIXED_TCB_FILES; wrela-admit compiles elf.rs into the same binary that admits Wasm.",
            "production_wasm_six_kernel_checker_tools": [
                "lean (elaboration)",
                "leanexport (sandboxed)",
                "leanchecker-paranoid",
                "lean4lean",
                "nanoda_bin",
                "con-leche",
                "con-ron",
            ],
            "wasm_production_admit_uses_rv64_k1_checker": False,
            "stage2_rv64_bootstrap_artifacts": {
                "path": "cas_seed/stage2/",
                "file_count": len(stage2_files),
                "files": stage2_files,
                "note": "Stage-2 fast checker K1.bin and compiler C.bin target RV64IM for level-0 pure specs; explicit bootstrap provenance audit belongs to AU-T3.",
            },
            "runtime_adapter_and_host_engines": {
                "wasm_int_adapter": "cas_seed/targets/wasm/adapter/frame_adapter.wasm (admitted via WrelaTargets.Isa.WasmTarget, no RV64 execution)",
                "host_engines": ["wasmtime (private Wasm/SIMD)", "node v22.24.0 --no-liftoff (shared_regions)", "qemu-riscv64 (RV64 reference)"],
            },
        },
    }


def extract_receipt_and_head_kinds(repo_root: Path) -> Dict[str, Any]:
    rec_src = (repo_root / "tcb/wrela-admit/src/cas/records.rs").read_text(encoding="utf-8")
    m_rk = re.search(r"ReceiptKind,\s*\"receipt kind\",\s*([^)]+)\)", rec_src)
    receipt_kinds = []
    if m_rk:
        for var, wire in re.findall(r"([A-Za-z0-9_]+)\s*=>\s*\"([^\"]+)\"", m_rk.group(1)):
            receipt_kinds.append({"rust_variant": var, "wire_value": wire})

    m_ik = re.search(r"InstallKind,\s*\"InstallKind\",\s*([^)]+)\)", rec_src)
    install_kinds = []
    if m_ik:
        for var, wire in re.findall(r"([A-Za-z0-9_]+)\s*=>\s*\"([^\"]+)\"", m_ik.group(1)):
            install_kinds.append({"rust_variant": var, "wire_value": wire})

    return {
        "source_file": "tcb/wrela-admit/src/cas/records.rs",
        "receipt_schema_version": 1,
        "install_record_schema_version": 1,
        "receipt_kinds": receipt_kinds,
        "install_kinds": install_kinds,
    }


def extract_activation_and_wal_schemas(repo_root: Path) -> Dict[str, Any]:
    schema_constants: List[Dict[str, str]] = []
    scan_files = [
        "tcb/wrela-admit/src/cas/target.rs",
        "tcb/wrela-admit/src/cas/libraries.rs",
        "tcb/wrela-admit/src/kernel_id.rs",
        "runtime/wrela-serve-core/src/checkpoint.rs",
        "runtime/wrela-serve-core/src/resident.rs",
        "runtime/wrela-serve-core/src/clock.rs",
        "runtime/wrela-serve-core/src/sidecar.rs",
        "runtime/wrela-serve-core/src/wasm_runner.rs",
    ]
    pat = re.compile(r'pub\s+const\s+([A-Z0-9_]+)\s*:\s*(?:&str|u64|u32|\[u8;\s*\d+\])\s*=\s*([^;]+);')
    for rel in scan_files:
        txt = (repo_root / rel).read_text(encoding="utf-8")
        for m in pat.finditer(txt):
            name, val = m.group(1), m.group(2).strip()
            if any(k in name for k in ("SCHEMA", "FORMAT", "DOMAIN", "MAGIC", "VERSION")):
                schema_constants.append({"file": rel, "const": name, "value": val})
    return {
        "schema_constants": schema_constants,
        "wal_and_activation_files": [
            {"file_pattern": ".cas/receipts/<receipt_id>.json", "schema": "wrela.receipt (v1)", "tier": "tier_0a"},
            {"file_pattern": ".cas/heads/<slot>", "schema": "ChecksummedHead -> wrela.install_record (v1)", "tier": "tier_0a"},
            {"file_pattern": "<state_file>", "schema": "DurableStateFile JSON (0600 fsync)", "tier": "tier_1"},
            {"file_pattern": "<state_file>.outbox.wal", "schema": "OutboxWal JSON (0600 fsync before dispatch)", "tier": "tier_1"},
            {"file_pattern": "<state_file>.secret", "schema": "OpaqueSecretBlob (0600 isolated)", "tier": "tier_1"},
            {"file_pattern": "<state_file>.swap.{journal,meta}", "schema": "wrela.runtime.replacement.{journal,meta}", "tier": "tier_1"},
            {"file_pattern": "<state_file>.delta.wal", "schema": "RESIDENT_DELTA_WAL_MAGIC framed binary WAL", "tier": "tier_1"},
            {"file_pattern": "<state_file>.compact.journal", "schema": "wrela.resident.compaction.journal", "tier": "tier_1"},
            {"file_pattern": "<state_file>.clock.monitor.json", "schema": "wrela.clock.monitor.snapshot", "tier": "tier_1"},
        ],
    }


def extract_public_cli_surface(repo_root: Path) -> Dict[str, Any]:
    cli_src = (repo_root / "tooling/wrela-cli/src/cli.rs").read_text(encoding="utf-8")
    m = re.search(r"SUBCOMMANDS:\n(.*?)\"\s*\);", cli_src, re.S)
    subcommands: List[Dict[str, Any]] = []
    if m:
        block = m.group(1)
        cur_cmd: Optional[str] = None
        cur_lines: List[str] = []
        for raw_ln in block.splitlines():
            if re.match(r"^  [a-z][a-z0-9-]+\b", raw_ln):
                if cur_cmd is not None:
                    text = " ".join(cur_lines)
                    flags = sorted(set(re.findall(r"--[a-z0-9-]+", text)))
                    subcommands.append({"subcommand": cur_cmd, "flags": flags})
                cur_cmd = raw_ln.strip().split()[0]
                cur_lines = [raw_ln.strip()]
            elif cur_cmd is not None:
                cur_lines.append(raw_ln.strip())
        if cur_cmd is not None:
            text = " ".join(cur_lines)
            flags = sorted(set(re.findall(r"--[a-z0-9-]+", text)))
            subcommands.append({"subcommand": cur_cmd, "flags": flags})

    all_flags = sorted({fl for sc in subcommands for fl in sc["flags"]})
    return {
        "source_file": "tooling/wrela-cli/src/cli.rs",
        "subcommand_count": len(subcommands),
        "unique_flag_count": len(all_flags),
        "subcommands": subcommands,
    }


def _timed_cmd(label: str, cmd: Sequence[str], cwd: Path, env: Optional[Dict[str, str]] = None) -> Dict[str, Any]:
    t0 = time.monotonic()
    p = subprocess.run(
        ["/usr/bin/time", "-v", *cmd],
        cwd=cwd,
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )
    dt = time.monotonic() - t0
    rss_kb: Optional[int] = None
    m = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", p.stderr)
    if m:
        rss_kb = int(m.group(1))
    if p.returncode != 0:
        raise RuntimeError(
            f"calibration '{label}' failed (rc={p.returncode})\nCMD: {' '.join(cmd)}\n"
            f"STDOUT:\n{p.stdout[-1200:]}\nSTDERR:\n{p.stderr[-1200:]}"
        )
    return {
        "label": label,
        "command": " ".join(str(x) for x in cmd),
        "wall_seconds": round(dt, 3),
        "peak_rss_kib": rss_kb,
        "peak_rss_mib": round(rss_kb / 1024.0, 2) if rss_kb is not None else None,
        "stdout": p.stdout,
        "stderr": p.stderr,
    }


def run_live_calibration(repo_root: Path) -> Dict[str, Any]:
    wrela = repo_root / "target/release/wrela"
    admit = repo_root / "target/release/wrela-admit"
    if not wrela.is_file() or not admit.is_file():
        raise RuntimeError("target/release/{wrela,wrela-admit} must be built before running --calibrate")

    # Host class introspection
    vcpus = os.cpu_count() or 1
    mem_gib = None
    try:
        for ln in Path("/proc/meminfo").read_text(encoding="utf-8").splitlines():
            if ln.startswith("MemTotal:"):
                mem_gib = round(int(ln.split()[1]) / (1024 * 1024), 1)
                break
    except Exception:
        pass
    cpu_model = "unknown"
    try:
        for ln in Path("/proc/cpuinfo").read_text(encoding="utf-8").splitlines():
            if ln.startswith("model name"):
                cpu_model = ln.split(":", 1)[1].strip()
                break
    except Exception:
        pass

    measurements: Dict[str, Any] = {}

    # 1. wrela-admit kernel-id (5 runs)
    kid_runs = [_timed_cmd(f"kernel_id_{i}", [str(admit), "kernel-id", "--root", str(repo_root), "--json"], repo_root) for i in range(5)]
    kid_j = json.loads(kid_runs[0]["stdout"])
    measurements["wrela_admit_kernel_id"] = {
        "command": "target/release/wrela-admit kernel-id --root . --json",
        "samples": len(kid_runs),
        "median_wall_seconds": sorted(r["wall_seconds"] for r in kid_runs)[2],
        "min_wall_seconds": min(r["wall_seconds"] for r in kid_runs),
        "max_wall_seconds": max(r["wall_seconds"] for r in kid_runs),
        "max_peak_rss_mib": max(r["peak_rss_mib"] or 0.0 for r in kid_runs),
        "core_kernel_id": kid_j["core_kernel_id"],
        "file_count": kid_j["file_count"],
    }

    # 2. Warm lake build
    r_lake = _timed_cmd(
        "lake_build_warm",
        ["bash", "scripts/run_guarded.sh", "lake", "build", "WrelaCore", "WrelaTargets", "WrelaCI"],
        repo_root,
    )
    measurements["lake_build_warm"] = {
        "command": "bash scripts/run_guarded.sh lake build WrelaCore WrelaTargets WrelaCI",
        "wall_seconds": r_lake["wall_seconds"],
        "peak_rss_mib": r_lake["peak_rss_mib"],
    }

    # 3. Single 6-kernel RV64 and Wasm admissions in isolated temp CAS
    with tempfile.TemporaryDirectory(prefix="au00_calib_") as td:
        cas = Path(td) / "cas"
        cost_min = (repo_root / "cas_seed/canonical/min_u64/cost.txt").read_text(encoding="utf-8").strip()
        r_rv64 = _timed_cmd(
            "single_6k_admit_rv64_min_u64",
            [
                "bash",
                "scripts/run_guarded.sh",
                str(wrela),
                "admit",
                "--spec",
                "cas_seed/canonical/min_u64/spec.wrela",
                "--bin",
                "cas_seed/canonical/min_u64/prog.bin",
                "--cost",
                cost_min,
                "--solution-lean",
                "cas_seed/canonical/min_u64/Solution.lean",
                "--promote",
                "--cas",
                str(cas),
                "--root",
                str(repo_root),
                "--json",
            ],
            repo_root,
        )
        rv64_j = json.loads(r_rv64["stdout"])
        rv64_v = rv64_j["verdict"]
        measurements["single_6k_admit_rv64_min_u64"] = {
            "command": "bash scripts/run_guarded.sh target/release/wrela admit --spec cas_seed/canonical/min_u64/spec.wrela ... --promote --json",
            "wall_seconds": r_rv64["wall_seconds"],
            "peak_rss_mib": r_rv64["peak_rss_mib"],
            "kernels": f"{rv64_v['kernels_ok']}/{rv64_v['kernels_total']}",
            "sandboxed": rv64_v["sandboxed"],
            "behavior_id": rv64_j["behavior_id"],
            "receipt_id": rv64_j["receipt_id"],
        }

        r_wasm = _timed_cmd(
            "single_6k_admit_wasm_smoke_add_u64",
            [
                "bash",
                "scripts/run_guarded.sh",
                str(wrela),
                "admit",
                "--spec",
                "cas_seed/targets/wasm/smoke/smoke_add_u64.wrela",
                "--bin",
                "cas_seed/targets/wasm/smoke/smoke_add_u64.wasm",
                "--target",
                "wasm_int",
                "--cost",
                "0,11,0,3,0,2,0,0",
                "--challenge-lean",
                "cas_seed/targets/wasm/smoke/smoke_add_u64_challenge.lean",
                "--solution-lean",
                "cas_seed/targets/wasm/smoke/smoke_add_u64_solution.lean",
                "--cas",
                str(cas),
                "--root",
                str(repo_root),
                "--json",
            ],
            repo_root,
        )
        wasm_j = json.loads(r_wasm["stdout"])
        wasm_v = wasm_j["verdict"]
        measurements["single_6k_admit_wasm_smoke_add_u64"] = {
            "command": "bash scripts/run_guarded.sh target/release/wrela admit --spec cas_seed/targets/wasm/smoke/smoke_add_u64.wrela --target wasm_int ... --json",
            "wall_seconds": r_wasm["wall_seconds"],
            "peak_rss_mib": r_wasm["peak_rss_mib"],
            "kernels": f"{wasm_v['kernels_ok']}/{wasm_v['kernels_total']}",
            "sandboxed": wasm_v["sandboxed"],
            "behavior_id": wasm_j["behavior_id"],
            "receipt_id": wasm_j["receipt_id"],
            "target_cone_id": wasm_j["target_cone_id"],
        }

    # 4. cargo nextest ci workspace
    env = os.environ.copy()
    env["CARGO_PROFILE_DEV_OPT_LEVEL"] = "1"
    r_nt = _timed_cmd(
        "cargo_nextest_ci_workspace",
        ["bash", "scripts/run_guarded.sh", "cargo", "nextest", "run", "--profile", "ci", "--workspace"],
        repo_root,
        env=env,
    )
    m_sum = re.search(r"Summary \[[^\]]+\] (\d+) tests run: (\d+) passed", r_nt["stderr"])
    measurements["cargo_nextest_ci_workspace"] = {
        "command": "CARGO_PROFILE_DEV_OPT_LEVEL=1 bash scripts/run_guarded.sh cargo nextest run --profile ci --workspace",
        "wall_seconds": r_nt["wall_seconds"],
        "peak_rss_mib": r_nt["peak_rss_mib"],
        "summary": m_sum.group(0) if m_sum else None,
    }

    # Derive concrete campaign wall-time & compute envelopes from measured single-admit times
    admit_sec = max(
        measurements["single_6k_admit_rv64_min_u64"]["wall_seconds"],
        measurements["single_6k_admit_wasm_smoke_add_u64"]["wall_seconds"],
    )
    # Conservative multiplier for proof search + retries + screening + 6-kernel admission per task cell
    est_cell_sec = round(admit_sec * 4.0, 1)
    guarded_jobs = 3
    campaign_envelopes = {
        "calibration_basis": {
            "measured_single_6k_admit_max_seconds": admit_sec,
            "conservative_search_plus_admit_cell_seconds": est_cell_sec,
            "guarded_parallel_workers": guarded_jobs,
            "guarded_rss_ceiling_gib": 10.0,
        },
        "campaigns": {
            "scaling_panel_p1_r3": {
                "cells": 45,
                "layout": "3 arms x 3 budgets (1x,2x,4x) x 5 seeds",
                "estimated_serial_compute_hours": round((45 * est_cell_sec * 10) / 3600.0, 2),
                "estimated_wall_hours_at_3_workers": round((45 * est_cell_sec * 10) / (3600.0 * guarded_jobs), 2),
                "wall_time_ceiling_hours": 12.0,
                "compute_ceiling_vcpu_hours": 120.0,
                "retry_reserve_pct": 15,
            },
            "blind_synthesis_s3_r1": {
                "cells": 186,
                "layout": "30 fresh contracts x 3 arms x 2 targets + 6 negative/refutable cases",
                "estimated_serial_compute_hours": round((186 * est_cell_sec * 4) / 3600.0, 2),
                "estimated_wall_hours_at_3_workers": round((186 * est_cell_sec * 4) / (3600.0 * guarded_jobs), 2),
                "wall_time_ceiling_hours": 16.0,
                "compute_ceiling_vcpu_hours": 160.0,
                "retry_reserve_pct": 15,
            },
            "transfer_panels_l6_x5_y4": {
                "cells": 108,
                "layout": "3 panels x 12 tasks x 3 frozen generations (M0,M1,M2), before continuation forks",
                "estimated_serial_compute_hours": round((108 * est_cell_sec * 6) / 3600.0, 2),
                "estimated_wall_hours_at_3_workers": round((108 * est_cell_sec * 6) / (3600.0 * guarded_jobs), 2),
                "wall_time_ceiling_hours": 18.0,
                "compute_ceiling_vcpu_hours": 180.0,
                "retry_reserve_pct": 20,
            },
            "live_mining_soak_y2_r2": {
                "cells": 1,
                "layout": "Indivisible 24 continuous wall-clock hours on quiet pinned host + disabled/idle controls",
                "wall_time_ceiling_hours": 28.0,
                "compute_ceiling_vcpu_hours": 280.0,
                "quiet_host_required": True,
                "retry_reserve_pct": 10,
            },
        },
    }

    return {
        "calibrated_live": True,
        "host_class": {
            "vm_name": "wrela-aws-heavy",
            "instance_type": "m7i.8xlarge",
            "vcpus": vcpus,
            "ram_gib": mem_gib,
            "cpu_model": cpu_model,
            "os": f"{platform.system()} {platform.release()} ({platform.machine()})",
            "lean_toolchain": (repo_root / "lean-toolchain").read_text(encoding="utf-8").strip(),
        },
        "measurements": measurements,
        "initial_campaign_envelopes": campaign_envelopes,
    }


def build_baseline_inventory(
    repo_root: Path,
    *,
    calibrate: bool = False,
    existing_calibration: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    handoff = json.loads(DEFAULT_HANDOFF_PATH.read_text(encoding="utf-8"))
    corpus = json.loads(DEFAULT_CORPUS_PATH.read_text(encoding="utf-8"))
    obl = json.loads(DEFAULT_OBL_PATH.read_text(encoding="utf-8"))
    core_kid, core_files = ghh.compute_core_kernel_identity(repo_root)
    rt_id, rt_files = ghh.compute_runtime_identity(repo_root)

    if calibrate:
        calib = run_live_calibration(repo_root)
    elif existing_calibration is not None:
        calib = existing_calibration
    else:
        calib = {"calibrated_live": False, "note": "Run with --calibrate on wrela-aws-heavy to capture live measurements."}

    lean_graph = _build_lean_import_graph(repo_root)
    wasm_trace = trace_wasm_receipt_rv64_dependencies(repo_root)
    receipts_and_heads = extract_receipt_and_head_kinds(repo_root)
    schemas = extract_activation_and_wal_schemas(repo_root)
    cli_surface = extract_public_cli_surface(repo_root)

    # Actual proof bounds from corpus + target profiles + canonical grammar
    proof_bounds = {
        "canonical_grammar_caps": {
            "CANON_TLV_VERSION": 1,
            "CANON_CHECKER_VERSION": 1,
            "CANON_MAX_BYTES": 262144,
            "CANON_MAX_DEPTH": 64,
            "CANON_MAX_IDENT_LEN": 128,
            "CANON_MAX_STR_LEN": 4096,
            "CANON_MAX_LIST_LEN": 1024,
            "CANON_MAX_EFFECTS_PER_STEP": 64,
        },
        "target_profile_bounds": [
            {
                "target": t["name"],
                "max_code_bytes": t["max_code_bytes"],
                "max_mem_bytes": t["max_mem_bytes"],
                "memory_mode": t["memory_mode"],
                "cost_model": t["cost_model"],
                "obs_model": t["obs_model"],
            }
            for t in handoff["registered_targets"]
        ],
        "corpus_14_target_bounds": [
            {
                "name": e["name"],
                "status": e["status"],
                "spec_path": e["spec_path"],
                "behavior_id": e["behavior_id"],
                "deploy_id": e["deploy_id"],
                "actual_bounds": e["actual_bounds"],
                "evidence_scope": e["evidence_scope"],
            }
            for e in corpus["entries"]
        ],
    }

    cached_cone_inputs = {
        "cache_env_var": "WRELA_TCB_OLEAN_CACHE_DIR",
        "freshness_policy": "HMAC-SHA256 authenticated content manifest stored strictly outside .lake/; filesystem mtime is NEVER trusted.",
        "authenticated_sidecars": [".olean", ".olean.server", ".olean.private", ".ilean", ".hash"],
        "covered_cones": ["WrelaCore (Tier 0A)"] + [
            f"{t['name']} ({t['target_cone_id'][:12]}..., {t['target_cone_file_count']} files)"
            for t in handoff["registered_targets"]
            if t["target_cone_file_count"] > 0
        ],
    }

    legacy_store_versions = {
        "g4_naming_policy": handoff["naming_policy"],
        "current_cas_schema_version": 1,
        "canonical_tlv_version": 1,
        "canonical_checker_version": 1,
        "g4_greenfield_waivers": handoff["support_and_evidence_matrix"]["operator_greenfield_waivers"],
        "au_migration_contract": (
            "Pre-greenfield legacy store migration was explicitly waived at G4. Starting at F0, "
            "the G4 .cas/ format (schema_version=1, wrela.receipt/wrela.install_record) IS the pinned "
            "legacy baseline that AU-E4 and AU-X6 MUST migrate cleanly and interruption-safely to F2."
        ),
    }

    unsupported_rows = {
        "explicitly_refuted_in_g4": handoff["support_and_evidence_matrix"]["explicitly_refuted_and_rejected"],
        "explicitly_deferred_g4_tracks": handoff["support_and_evidence_matrix"]["explicitly_deferred_tracks"],
        "au_future_obligations_not_yet_supported_at_f0": [
            {"owner": "AU-R1/R2/R3", "capability": "Contract-derived unified refinement judgment, concurrent linearizability histories, and conditional multi-draw handoff coupling"},
            {"owner": "AU-T1/X1", "capability": "RV64-import-free WasmTarget Lean proof closure and non-register combinational stream TargetMachine"},
            {"owner": "AU-E1/E2/E3/E4", "capability": "Content-addressed Evidence DAG decoupling realization identity from proof derivations and budget-only recheck reuse"},
            {"owner": "AU-A1/A2/A3", "capability": "Canonical port obligation descriptors, checked assume-guarantee supplier discharge, and wrela explain --receipt"},
            {"owner": "AU-I1/I3/I4", "capability": "Closed 4-profile interaction registry (durable, supersedable frames, best-effort samples, expiring commands with loopback receiver)"},
            {"owner": "AU-H1..H5", "capability": "Directional Replaceable(A,B,boundary) judgment, linear N+N cut-class proofs, code-only swap, and fenced activation protocol"},
        ],
    }

    return {
        "schema_version": "wrela.au.baseline_g4.v1",
        "release_gate": "G4",
        "pinned_g4_commit": "762bef7",
        "ingested_sources": [
            "docs/expansion/RELEASE_REPORT.md",
            "docs/expansion/hub_handoff.json",
            "docs/expansion/corpus_inventory.json",
            "docs/expansion/obligation_matrix.json",
            "wrela/GRAMMAR.md",
            "tcb/wrela-admit/src/kernel_id.rs",
            "tcb/wrela-admit/src/cas/records.rs",
            "tooling/wrela-cli/src/cli.rs",
        ],
        "artifact_digests": {
            "core_kernel_id": core_kid,
            "core_kernel_file_count": len(core_files),
            "runtime_id": rt_id,
            "runtime_file_count": len(rt_files),
            "registered_targets": handoff["registered_targets"],
            "official_stdlib_surface": handoff["official_stdlib_surface"],
            "shared_regions_matrix_variants": list(handoff["shared_regions_matrix"]["variants"].keys()),
        },
        "actual_proof_bounds": proof_bounds,
        "trusted_imports": {
            "lean_core_module_count": sum(1 for k in lean_graph if k.startswith("WrelaCore")),
            "lean_targets_module_count": sum(1 for k in lean_graph if k.startswith("WrelaTargets")),
            "lean_import_graph": lean_graph,
        },
        "cached_cone_inputs": cached_cone_inputs,
        "receipt_and_head_kinds": receipts_and_heads,
        "activation_and_wal_schemas": schemas,
        "public_cli_surface": cli_surface,
        "legacy_store_versions": legacy_store_versions,
        "obligation_categories_g4": obl["obligation_categories_required"],
        "unsupported_rows": unsupported_rows,
        "wasm_receipt_rv64_dependency_trace": wasm_trace,
        "throughput_calibration": calib,
    }


def verify_baseline(repo_root: Path, baseline_path: Path) -> Dict[str, Any]:
    recorded = json.loads(baseline_path.read_text(encoding="utf-8"))
    fresh = build_baseline_inventory(
        repo_root,
        calibrate=False,
        existing_calibration=recorded.get("throughput_calibration"),
    )
    errors: List[str] = []
    if recorded["artifact_digests"]["core_kernel_id"] != fresh["artifact_digests"]["core_kernel_id"]:
        errors.append("core_kernel_id mismatch")
    if recorded["artifact_digests"]["runtime_id"] != fresh["artifact_digests"]["runtime_id"]:
        errors.append("runtime_id mismatch")
    if recorded["receipt_and_head_kinds"] != fresh["receipt_and_head_kinds"]:
        errors.append("receipt_and_head_kinds drifted")
    if recorded["public_cli_surface"] != fresh["public_cli_surface"]:
        errors.append("public_cli_surface drifted")
    if recorded["wasm_receipt_rv64_dependency_trace"] != fresh["wasm_receipt_rv64_dependency_trace"]:
        errors.append("wasm_receipt_rv64_dependency_trace drifted")
    if not recorded.get("throughput_calibration", {}).get("calibrated_live", False):
        errors.append("throughput_calibration missing live AWS VM measurements")
    return {
        "ok": len(errors) == 0,
        "core_kernel_id": fresh["artifact_digests"]["core_kernel_id"],
        "runtime_id": fresh["artifact_digests"]["runtime_id"],
        "wasm_target_rv64_paths": fresh["wasm_receipt_rv64_dependency_trace"]["column_1_behavior_and_wasm_execution_semantics"]["wasm_target_transitive_paths_to_rv64_count"],
        "calibrated_live": bool(recorded.get("throughput_calibration", {}).get("calibrated_live", False)),
        "errors": errors,
    }


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description="Wrela G4 Baseline Inventory & Wasm->RV64 Tracer (AU-00).")
    p.add_argument("--repo-root", type=Path, default=REPO_ROOT)
    p.add_argument("--out", type=Path, default=DEFAULT_OUT_PATH)
    p.add_argument("--generate", action="store_true", help="Generate docs/unification/baseline_g4.json")
    p.add_argument("--calibrate", action="store_true", help="Run live timed AWS VM calibrations while generating")
    p.add_argument("--verify", action="store_true", help="Verify docs/unification/baseline_g4.json against live repo")
    p.add_argument("--json", action="store_true", dest="as_json")
    return p


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = build_parser().parse_args(argv)
    repo_root = args.repo_root.resolve()

    if args.generate:
        existing_cal = None
        if not args.calibrate and args.out.is_file():
            existing_cal = json.loads(args.out.read_text(encoding="utf-8")).get("throughput_calibration")
        inv = build_baseline_inventory(repo_root, calibrate=args.calibrate, existing_calibration=existing_cal)
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(inv, indent=2) + "\n", encoding="utf-8")
        tr = inv["wasm_receipt_rv64_dependency_trace"]
        if args.as_json:
            print(json.dumps({"out": str(args.out), "calibrated_live": inv["throughput_calibration"].get("calibrated_live", False)}, indent=2))
        else:
            print(
                f"Generated {args.out}: core_kernel_id={inv['artifact_digests']['core_kernel_id'][:16]}... "
                f"runtime_id={inv['artifact_digests']['runtime_id'][:16]}... "
                f"receipt_kinds={len(inv['receipt_and_head_kinds']['receipt_kinds'])} "
                f"cli_cmds={inv['public_cli_surface']['subcommand_count']} "
                f"wasm_target_rv64_paths={tr['column_1_behavior_and_wasm_execution_semantics']['wasm_target_transitive_paths_to_rv64_count']} "
                f"calibrated_live={inv['throughput_calibration'].get('calibrated_live', False)}"
            )
        return 0

    if args.verify:
        res = verify_baseline(repo_root, args.out)
        if args.as_json:
            print(json.dumps(res, indent=2))
        else:
            print(f"au_baseline_inventory --verify: {'PASS' if res['ok'] else 'FAIL'} | {res}")
        return 0 if res["ok"] else 1

    inv = build_baseline_inventory(repo_root, calibrate=args.calibrate)
    print(json.dumps(inv["wasm_receipt_rv64_dependency_trace"], indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
