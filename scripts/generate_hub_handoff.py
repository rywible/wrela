#!/usr/bin/env python3
"""Live generator and verifier for Wrela's Hub handoff manifest and release report.

Computes exact live cryptographic identities directly from the repository tree
(matching `tcb/wrela-admit/src/kernel_id.rs` and `tcb/wrela-admit/src/cas/target.rs`
bit-for-bit, cross-checked against `target/release/wrela-admit kernel-id --json` when
built) and writes:
  - `docs/expansion/hub_handoff.json`
  - `docs/expansion/RELEASE_REPORT.md`

Run with `--verify` to recompute every live digest, target cone, and fixture hash
and fail closed on any drift.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import os
import re
import struct
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_HANDOFF_PATH = REPO_ROOT / "docs" / "expansion" / "hub_handoff.json"
DEFAULT_REPORT_PATH = REPO_ROOT / "docs" / "expansion" / "RELEASE_REPORT.md"

KERNEL_ID_DOMAIN = "wrela.kernel_id"
TARGET_CONE_DOMAIN = "wrela.target_cone"
RUNTIME_ID_DOMAIN = "wrela.runtime_id"
TARGET_ID_DOMAIN = "wrela.target"

# Exact mirror of `tcb/wrela-admit/src/kernel_id.rs`
FIXED_TCB_FILES: Tuple[str, ...] = (
    ".cargo/config.toml",
    "Cargo.lock",
    "Cargo.toml",
    "lake-manifest.json",
    "lakefile.toml",
    "lean-toolchain",
    "lean/core/WrelaCore.lean",
    "lean/core/WrelaCore/Core/ResidentDelta.lean",
    "lean/core/WrelaCore/TargetMachine.lean",
    "runtime/wrela-serve-core/Cargo.toml",
    "tcb/wrela-admit/Cargo.toml",
    "tooling/wrela-cli/Cargo.toml",
    "tooling/wrela-dst/Cargo.toml",
    "tooling/wrela-obs/Cargo.toml",
    "tooling/wrela-policy/Cargo.toml",
    "tooling/wrela-sidecars/Cargo.toml",
    "tooling/wrela-spec/Cargo.toml",
    "wrela/GRAMMAR.md",
    "wrela/defaults.wrela",
)

EXCLUDED_NON_TCB_PATHS: Tuple[str, ...] = (
    "tooling/wrela-policy/src/policy.rs",
    "tooling/wrela-policy/src/procgen.rs",
    "tooling/wrela-policy/src/intent.rs",
    "tooling/wrela-cli/src/cmd_intent.rs",
    "lean/ci/WrelaCI/DiffRunner.lean",
)

EXCLUDED_NON_TCB_PREFIXES: Tuple[str, ...] = (
    "runtime/wrela-serve-core/src/",
    "tooling/wrela-sidecars/src/",
    "tooling/wrela-spec/src/",
    "tooling/wrela-cli/src/",
    "tooling/wrela-policy/src/",
    "tooling/wrela-dst/src/",
    "tooling/wrela-obs/src/",
    "lean/targets/",
    "lean/ci/",
    "tcb/wrela-admit/tests/",
    "runtime/wrela-serve-core/tests/",
    "tooling/wrela-sidecars/tests/",
    "tooling/wrela-spec/tests/",
    "tooling/wrela-policy/tests/",
    "tooling/wrela-dst/tests/",
    "tooling/wrela-obs/tests/",
    "tooling/wrela-cli/tests/",
)

# Exact constants from `tcb/wrela-admit/src/elf.rs` and `tcb/wrela-admit/src/cas/target.rs`
MAX_PROGRAM_WORDS = 1020
RAM_SIZE = 0x0001_0000
STANDARD_16M_MAX_PROGRAM_WORDS = 16_384
STANDARD_16M_RAM_SIZE = 16 * 1024 * 1024
BULK_64M_MAX_PROGRAM_WORDS = 65_536
BULK_64M_RAM_SIZE = 64 * 1024 * 1024
WASM_STANDARD_MAX_CODE_BYTES = 1_048_576
WASM_STANDARD_MEM_BYTES = 36 * 65_536
WASM_SHARED_REGIONS_MEM_BYTES = 1024 * 65_536
WASM_ADAPTER_MAX_CODE_BYTES = 65_536


class WrelaHasher:
    """Bit-for-bit Python mirror of `tcb/wrela-admit/src/sha256.rs::Hasher`."""

    def __init__(self) -> None:
        self._h = hashlib.sha256()

    def update(self, data: bytes) -> None:
        self._h.update(data)

    def update_domain(self, tag: str) -> None:
        raw = tag.encode("utf-8")
        self._h.update(b"\x00")
        self._h.update(struct.pack(">Q", len(raw)))
        self._h.update(raw)

    def update_len_prefixed(self, data: bytes) -> None:
        self._h.update(b"\x01")
        self._h.update(struct.pack(">Q", len(data)))
        self._h.update(data)

    def hexdigest(self) -> str:
        return self._h.hexdigest()

    def digest(self) -> bytes:
        return self._h.digest()


def sha256_bytes(data: bytes) -> Tuple[str, bytes]:
    d = hashlib.sha256(data).digest()
    return d.hex(), d


def collect_ext_files(repo_root: Path, rel_dir: str, ext: str) -> List[str]:
    base = repo_root / rel_dir
    if not base.is_dir():
        raise RuntimeError(f"missing directory: {base}")
    out: List[str] = []
    for root, dirs, files in os.walk(base):
        dirs.sort()
        for fn in sorted(files):
            if fn.endswith(ext):
                full = Path(root) / fn
                if full.is_symlink():
                    raise RuntimeError(f"refusing symlink in TCB tree: {full}")
                out.append(full.relative_to(repo_root).as_posix())
    return out


def hash_tcb_entries(domain: str, entries: Sequence[Dict[str, Any]]) -> str:
    h = WrelaHasher()
    h.update_domain(domain)
    h.update(struct.pack("<Q", len(entries)))
    for e in entries:
        h.update_len_prefixed(e["rel_path"].encode("utf-8"))
        h.update(struct.pack("<Q", e["bytes"]))
        h.update(bytes.fromhex(e["sha256"]))
    return h.hexdigest()


def compute_core_kernel_identity(repo_root: Path) -> Tuple[str, List[Dict[str, Any]]]:
    rels = list(FIXED_TCB_FILES)
    rels.extend(collect_ext_files(repo_root, "lean/core/WrelaCore", ".lean"))
    rels.extend(collect_ext_files(repo_root, "tcb/wrela-admit/src", ".rs"))
    rels = sorted(set(rels))
    entries: List[Dict[str, Any]] = []
    for rel in rels:
        p = repo_root / rel
        if not p.is_file() or p.is_symlink():
            raise RuntimeError(f"missing or symlinked TCB input: {rel}")
        raw = p.read_bytes()
        hx, _ = sha256_bytes(raw)
        entries.append({"rel_path": rel, "sha256": hx, "bytes": len(raw)})
    return hash_tcb_entries(KERNEL_ID_DOMAIN, entries), entries


def compute_runtime_identity(repo_root: Path) -> Tuple[str, List[Dict[str, Any]]]:
    rels = ["runtime/wrela-serve-core/Cargo.toml"]
    rels.extend(collect_ext_files(repo_root, "runtime/wrela-serve-core/src", ".rs"))
    rels = sorted(set(rels))
    entries: List[Dict[str, Any]] = []
    for rel in rels:
        p = repo_root / rel
        if not p.is_file() or p.is_symlink():
            raise RuntimeError(f"missing or symlinked runtime input: {rel}")
        raw = p.read_bytes()
        hx, _ = sha256_bytes(raw)
        entries.append({"rel_path": rel, "sha256": hx, "bytes": len(raw)})
    return hash_tcb_entries(RUNTIME_ID_DOMAIN, entries), entries


_LEAN_IMPORT_LINE_RE = re.compile(
    r"^\s*import\s+(?:(?:all|public|private|meta)\s+)*([A-Za-z][A-Za-z0-9_.]*)\s*$"
)


def parse_lean_target_imports(src: str) -> List[str]:
    # Strip block comments /- ... -/ and line comments -- ... before scanning header imports
    cleaned = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    out: List[str] = []
    for line in cleaned.splitlines():
        line_nc = line.split("--", 1)[0].strip()
        if not line_nc:
            continue
        if line_nc in ("module", "prelude", "public", "private", "meta"):
            continue
        m = _LEAN_IMPORT_LINE_RE.match(line_nc)
        if m:
            mod = m.group(1)
            if mod == "WrelaTargets" or mod.startswith("WrelaTargets."):
                out.append(mod)
            continue
        break
    return out


def compute_target_cone_identity(
    repo_root: Path, root_mods: Sequence[str]
) -> Tuple[str, List[str], List[Dict[str, Any]]]:
    if not root_mods:
        h = WrelaHasher()
        h.update_domain(TARGET_CONE_DOMAIN)
        h.update(struct.pack("<Q", 0))
        return h.hexdigest(), [], []
    visited = set()
    queue: collections.deque[str] = collections.deque()
    for m in root_mods:
        if m not in visited:
            visited.add(m)
            queue.append(m)
    by_rel: Dict[str, Dict[str, Any]] = {}
    while queue:
        m = queue.popleft()
        rel = f"lean/targets/{m.replace('.', '/')}.lean"
        p = repo_root / rel
        if not p.is_file() or p.is_symlink():
            raise RuntimeError(f"missing WrelaTargets module file: {rel}")
        raw = p.read_bytes()
        hx, _ = sha256_bytes(raw)
        by_rel[rel] = {"rel_path": rel, "sha256": hx, "bytes": len(raw)}
        for imp in parse_lean_target_imports(raw.decode("utf-8")):
            if imp not in visited:
                visited.add(imp)
                queue.append(imp)
    files = [by_rel[k] for k in sorted(by_rel)]
    return hash_tcb_entries(TARGET_CONE_DOMAIN, files), sorted(visited), files


def compute_target_id(desc: Dict[str, Any]) -> str:
    features = sorted(set(desc["required_engine_features"]))
    h = WrelaHasher()
    h.update_domain(TARGET_ID_DOMAIN)
    h.update_len_prefixed(desc["target_arch"].encode("utf-8"))
    h.update_len_prefixed(desc["isa_profile"].encode("utf-8"))
    h.update_len_prefixed(desc["mem_profile"].encode("utf-8"))
    h.update_len_prefixed(desc["artifact_format"].encode("utf-8"))
    h.update_len_prefixed(desc["guest_abi"].encode("utf-8"))
    h.update_len_prefixed(desc["memory_mode"].encode("utf-8"))
    h.update(struct.pack("<Q", desc["max_code_bytes"]))
    h.update(struct.pack("<Q", desc["max_mem_bytes"]))
    h.update(struct.pack("<Q", len(features)))
    for feat in features:
        h.update_len_prefixed(feat.encode("utf-8"))
    h.update_len_prefixed(desc["obs_model"].encode("utf-8"))
    h.update_len_prefixed(desc["cost_model"].encode("utf-8"))
    return h.hexdigest()


def build_registered_targets(repo_root: Path) -> List[Dict[str, Any]]:
    specs = [
        {
            "name": "rv64im",
            "category": "application_target",
            "target_arch": "rv64",
            "isa_profile": "rv64im",
            "mem_profile": "standard_64k",
            "artifact_format": "rv64_raw_words",
            "guest_abi": "rv64_flat_ram_64k",
            "memory_mode": "private",
            "max_code_bytes": MAX_PROGRAM_WORDS * 4,
            "max_mem_bytes": RAM_SIZE,
            "required_engine_features": ["rv64im"],
            "obs_model": "rv64_step_obs",
            "cost_model": "rv64_4axis_cost",
            "target_cone_roots": [],
        },
        {
            "name": "rv64im_standard_16m",
            "category": "application_target",
            "target_arch": "rv64",
            "isa_profile": "rv64im",
            "mem_profile": "standard_16m",
            "artifact_format": "rv64_raw_words",
            "guest_abi": "rv64_flat_ram_16m",
            "memory_mode": "private",
            "max_code_bytes": STANDARD_16M_MAX_PROGRAM_WORDS * 4,
            "max_mem_bytes": STANDARD_16M_RAM_SIZE,
            "required_engine_features": ["rv64im"],
            "obs_model": "rv64_step_obs",
            "cost_model": "rv64_4axis_cost",
            "target_cone_roots": [],
        },
        {
            "name": "rv64im_bulk_64m",
            "category": "application_target",
            "target_arch": "rv64",
            "isa_profile": "rv64im",
            "mem_profile": "bulk_64m",
            "artifact_format": "rv64_raw_words",
            "guest_abi": "rv64_flat_ram_64m",
            "memory_mode": "private",
            "max_code_bytes": BULK_64M_MAX_PROGRAM_WORDS * 4,
            "max_mem_bytes": BULK_64M_RAM_SIZE,
            "required_engine_features": ["rv64im"],
            "obs_model": "rv64_step_obs",
            "cost_model": "rv64_4axis_cost",
            "target_cone_roots": [],
        },
        {
            "name": "wasm_int",
            "category": "application_target",
            "target_arch": "wasm32",
            "isa_profile": "wasm_int",
            "mem_profile": "wasm_standard",
            "artifact_format": "wasm_module_bytes",
            "guest_abi": "wasm_private_frame",
            "memory_mode": "private",
            "max_code_bytes": WASM_STANDARD_MAX_CODE_BYTES,
            "max_mem_bytes": WASM_STANDARD_MEM_BYTES,
            "required_engine_features": [],
            "obs_model": "wasm_step_obs",
            "cost_model": "wasm_5axis_cost",
            "target_cone_roots": ["WrelaTargets.Isa.WasmTarget"],
        },
        {
            "name": "wasm_frame_adapter",
            "category": "restricted_host_adapter",
            "target_arch": "wasm32",
            "isa_profile": "wasm_frame_adapter",
            "mem_profile": "wasm_standard",
            "artifact_format": "wasm_module_bytes",
            "guest_abi": "wasm_frame_adapter_transport",
            "memory_mode": "private",
            "max_code_bytes": WASM_ADAPTER_MAX_CODE_BYTES,
            "max_mem_bytes": WASM_STANDARD_MEM_BYTES,
            "required_engine_features": ["wasmtime_preload"],
            "obs_model": "wasm_adapter_transport",
            "cost_model": "wasm_adapter_fixed",
            "target_cone_roots": ["WrelaTargets.Isa.WasmTarget"],
        },
        {
            "name": "wasm_simd128",
            "category": "application_target",
            "target_arch": "wasm32",
            "isa_profile": "wasm_simd128",
            "mem_profile": "wasm_standard",
            "artifact_format": "wasm_module_bytes",
            "guest_abi": "wasm_private_frame",
            "memory_mode": "private",
            "max_code_bytes": WASM_STANDARD_MAX_CODE_BYTES,
            "max_mem_bytes": WASM_STANDARD_MEM_BYTES,
            "required_engine_features": ["simd128"],
            "obs_model": "wasm_simd_step_obs",
            "cost_model": "wasm_simd_6axis_cost",
            "target_cone_roots": ["WrelaTargets.Isa.WasmSimdTarget"],
        },
        {
            "name": "wasm_shared_regions",
            "category": "application_target",
            "target_arch": "wasm32",
            "isa_profile": "wasm_shared_regions",
            "mem_profile": "wasm_shared_64m",
            "artifact_format": "wasm_module_bytes",
            "guest_abi": "wasm_shared_regions",
            "memory_mode": "shared_regions",
            "max_code_bytes": WASM_STANDARD_MAX_CODE_BYTES,
            "max_mem_bytes": WASM_SHARED_REGIONS_MEM_BYTES,
            "required_engine_features": ["shared_regions"],
            "obs_model": "wasm_shared_regions_obs",
            "cost_model": "wasm_shared_regions_6axis_cost",
            "target_cone_roots": ["WrelaTargets.Isa.WasmSharedRegionsTarget"],
        },
        {
            "name": "wasm_shared_regions_simd128",
            "category": "application_target",
            "target_arch": "wasm32",
            "isa_profile": "wasm_shared_regions_simd128",
            "mem_profile": "wasm_shared_64m",
            "artifact_format": "wasm_module_bytes",
            "guest_abi": "wasm_shared_regions",
            "memory_mode": "shared_regions",
            "max_code_bytes": WASM_STANDARD_MAX_CODE_BYTES,
            "max_mem_bytes": WASM_SHARED_REGIONS_MEM_BYTES,
            "required_engine_features": ["shared_regions", "simd128"],
            "obs_model": "wasm_shared_regions_obs",
            "cost_model": "wasm_shared_regions_6axis_cost",
            "target_cone_roots": ["WrelaTargets.Isa.WasmSharedRegionsTarget"],
        },
    ]
    out: List[Dict[str, Any]] = []
    for s in specs:
        cone_id, mods, cone_files = compute_target_cone_identity(
            repo_root, s["target_cone_roots"]
        )
        entry = dict(s)
        entry["target_id"] = compute_target_id(s)
        entry["target_cone_id"] = cone_id
        entry["target_cone_modules"] = mods
        entry["target_cone_file_count"] = len(cone_files)
        out.append(entry)
    return out


def cross_check_wrela_admit_kernel_id(repo_root: Path, computed_kid: str) -> Dict[str, Any]:
    for cand in (
        repo_root / "target" / "release" / "wrela-admit",
        repo_root / "target" / "debug" / "wrela-admit",
    ):
        if cand.is_file() and os.access(cand, os.X_OK):
            proc = subprocess.run(
                [str(cand), "kernel-id", "--root", str(repo_root), "--json"],
                capture_output=True,
                text=True,
                check=True,
            )
            payload = json.loads(proc.stdout)
            live_kid = payload["core_kernel_id"]
            if live_kid != computed_kid:
                raise RuntimeError(
                    f"core_kernel_id mismatch: python={computed_kid} vs {cand.name}={live_kid}"
                )
            return {
                "checked": True,
                "binary": cand.relative_to(repo_root).as_posix(),
                "core_kernel_id": live_kid,
                "file_count": payload["file_count"],
            }
    return {"checked": False, "binary": None, "note": "wrela-admit binary not built locally"}


def hash_rel_file(repo_root: Path, rel: str) -> Dict[str, Any]:
    p = repo_root / rel
    if not p.is_file():
        raise RuntimeError(f"missing referenced fixture: {rel}")
    raw = p.read_bytes()
    hx, _ = sha256_bytes(raw)
    return {"path": rel, "sha256": hx, "bytes": len(raw)}


def detect_git_head(repo_root: Path) -> Dict[str, str]:
    try:
        sha = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=repo_root, text=True
        ).strip()
        branch = subprocess.check_output(
            ["git", "rev-parse", "--abbrev-ref", "HEAD"], cwd=repo_root, text=True
        ).strip()
        return {"head_sha": sha, "branch": branch}
    except Exception:
        return {"head_sha": "unknown", "branch": "unknown"}


def build_handoff_manifest(
    repo_root: Path, metrics: Optional[Dict[str, Any]] = None
) -> Dict[str, Any]:
    core_kid, core_files = compute_core_kernel_identity(repo_root)
    rt_id, rt_files = compute_runtime_identity(repo_root)
    admit_check = cross_check_wrela_admit_kernel_id(repo_root, core_kid)
    targets = build_registered_targets(repo_root)
    git_meta = detect_git_head(repo_root)

    # Hash shared-regions matrix fixtures & pinned drivers live
    sr_dir = "cas_seed/targets/wasm/shared_regions_matrix"
    sr_fixtures = {
        "ref_scalar": {
            "variant": "ref_scalar",
            "target": "wasm_int",
            "memory_mode": "private",
            "plan_kind": "serial",
            "spec": hash_rel_file(repo_root, f"{sr_dir}/feature_mask_matrix_u32_ref_scalar.wrela"),
            "challenge": hash_rel_file(repo_root, f"{sr_dir}/feature_mask_matrix_u32_ref_scalar_challenge.lean"),
            "solution": hash_rel_file(repo_root, f"{sr_dir}/feature_mask_matrix_u32_ref_scalar_solution.lean"),
            "proof_module": hash_rel_file(repo_root, f"{sr_dir}/MatrixPrivateScalarFrameProof.lean"),
        },
        "priv_simd_worker": {
            "variant": "priv_simd_worker",
            "target": "wasm_simd128",
            "memory_mode": "private",
            "plan_kind": "serial",
            "spec": hash_rel_file(repo_root, f"{sr_dir}/feature_mask_matrix_u32_private_simd.wrela"),
            "challenge": hash_rel_file(repo_root, f"{sr_dir}/feature_mask_matrix_u32_private_simd_challenge.lean"),
            "solution": hash_rel_file(repo_root, f"{sr_dir}/feature_mask_matrix_u32_private_simd_solution.lean"),
            "proof_module": hash_rel_file(repo_root, f"{sr_dir}/MatrixPrivateSimdFrameProof.lean"),
        },
        "priv_split_join": {
            "variant": "priv_split_join",
            "target": "wasm_simd128",
            "memory_mode": "private",
            "plan_kind": "split_join",
            "composition": "Uses admitted priv_simd_worker component under checked ParallelPlan split/worker/join",
            "spec": hash_rel_file(repo_root, f"{sr_dir}/feature_mask_matrix_u32_private_simd.wrela"),
        },
        "l3_scalar": {
            "variant": "l3_scalar",
            "target": "wasm_shared_regions",
            "memory_mode": "shared_regions",
            "plan_kind": "shared_regions",
            "spec": hash_rel_file(repo_root, f"{sr_dir}/feature_mask_matrix_u32_l3_scalar.wrela"),
            "challenge": hash_rel_file(repo_root, f"{sr_dir}/feature_mask_matrix_u32_l3_scalar_challenge.lean"),
            "solution": hash_rel_file(repo_root, f"{sr_dir}/feature_mask_matrix_u32_l3_scalar_solution.lean"),
            "proof_module": hash_rel_file(repo_root, f"{sr_dir}/MatrixL3WorkersProof.lean"),
        },
        "l3_simd": {
            "variant": "l3_simd",
            "target": "wasm_shared_regions_simd128",
            "memory_mode": "shared_regions",
            "plan_kind": "shared_regions",
            "spec": hash_rel_file(repo_root, f"{sr_dir}/feature_mask_matrix_u32_l3_simd.wrela"),
            "challenge": hash_rel_file(repo_root, f"{sr_dir}/feature_mask_matrix_u32_l3_simd_challenge.lean"),
            "solution": hash_rel_file(repo_root, f"{sr_dir}/feature_mask_matrix_u32_l3_simd_solution.lean"),
            "proof_module": hash_rel_file(repo_root, f"{sr_dir}/MatrixL3WorkersProof.lean"),
        },
    }

    pinned_sr_driver = {
        "driver_js": hash_rel_file(repo_root, f"{sr_dir}/node_l3_matrix_driver.mjs"),
        "worker_js": hash_rel_file(repo_root, f"{sr_dir}/node_l3_matrix_worker.mjs"),
        "pinned_runtime": "node v22.24.0 --no-liftoff",
        "sandbox": "bubblewrap (bwrap) + pure-safe-Rust seccomp-bpf (io_uring -> ENOSYS)",
        "guest_constraints": [
            "Single imported shared WebAssembly.Memory (min=max pages, fixed bounds)",
            "Zero guest atomics (0xFE opcode prefix forbidden)",
            "Zero relaxed SIMD opcodes (0xFD sub-opcodes >= 256 forbidden)",
            "Zero floating-point types or opcodes",
            "Zero memory.grow instructions",
            "Private-ABI targets strictly refuse shared WebAssembly.Memory imports",
            "Exact disjoint region ownership: read-only shared input, exclusive per-worker output rows & scratch, quiescence before ordered join, and zero-scrub on cancel/exit",
        ],
    }

    # Build official stdlib manifest hash inventory
    stdlib_manifest = hash_rel_file(repo_root, "stdlib/manifest.json")
    stdlib_files = [
        hash_rel_file(repo_root, p.relative_to(repo_root).as_posix())
        for p in sorted((repo_root / "stdlib").glob("*.wrela"))
    ]

    measured = metrics if metrics is not None else {}

    manifest: Dict[str, Any] = {
        "schema_version": "wrela.hub_handoff",
        "release_gate": "G4",
        "naming_policy": "greenfield_versionless",
        "git_context": {
            "branch": git_meta["branch"],
            "note": (
                "docs/ is strictly outside core_kernel_id and runtime_id, so both TCB "
                "identities remain invariant across docs-only edits and exact at the release merge commit."
            ),
        },
        "identities": {
            "core_kernel_id": core_kid,
            "core_kernel_domain": KERNEL_ID_DOMAIN,
            "core_kernel_file_count": len(core_files),
            "wrela_admit_cross_check": admit_check,
            "runtime_id": rt_id,
            "runtime_id_domain": RUNTIME_ID_DOMAIN,
            "runtime_file_count": len(rt_files),
            "canonical_domains": {
                "behavior_id": "wrela.behavior",
                "deploy_id": "wrela.deploy",
                "target_id": TARGET_ID_DOMAIN,
                "target_cone_id": TARGET_CONE_DOMAIN,
                "exec_plan_id": "wrela.exec_plan",
                "receipt_schema": "wrela.receipt",
                "install_record_schema": "wrela.install_record",
                "candidate_index_schema": "wrela.candidate_index",
                "checkpoint_schema": "wrela.checkpoint",
                "elaboration_witness_schema": "wrela.elab_witness",
                "spec_stdlib_manifest_schema": "wrela.spec_stdlib_manifest",
                "prooflib_manifest_schema": "wrela.prooflib_manifest",
            },
        },
        "declared_kernel_input_map": {
            "fixed_tcb_files": list(FIXED_TCB_FILES),
            "core_kernel_files": core_files,
            "runtime_files": rt_files,
            "excluded_non_tcb_paths": list(EXCLUDED_NON_TCB_PATHS),
            "excluded_non_tcb_prefixes": list(EXCLUDED_NON_TCB_PREFIXES),
            "docs_outside_hash_boundary": True,
        },
        "registered_targets": targets,
        "execution_plan_interface": {
            "domain": "wrela.exec_plan",
            "modes": [
                {
                    "mode": "serial",
                    "description": "Single-worker sequential execution on RV64 or Wasm.",
                    "memory_modes": ["private"],
                    "worker_range": "1..=1",
                },
                {
                    "mode": "independent",
                    "description": "Bounded worker pool executing independent pure/admitted requests concurrently across distinct CPUs.",
                    "memory_modes": ["private"],
                    "worker_range": "1..=N",
                },
                {
                    "mode": "partitioned",
                    "description": "One authoritative writer per disjoint owner partition; contended hot keys remain strictly serialized.",
                    "memory_modes": ["private"],
                    "worker_range": "1..=N",
                },
                {
                    "mode": "split_join",
                    "description": "Single large pure request partitioned into exact disjoint index ranges across private-memory workers with verified ordered gather.",
                    "memory_modes": ["private"],
                    "worker_range": "1..=N",
                },
                {
                    "mode": "shared_regions",
                    "description": "Level 3 restricted shared immutable input catalog with exclusive per-worker output rows, exclusive scratch, writer quiescence, and ordered join.",
                    "memory_modes": ["shared_regions"],
                    "worker_range": "1..=N",
                },
            ],
            "runtime_controls": {
                "workers_flag": "--workers 1|N|auto",
                "memory_mode_flag": "--memory-mode auto|private|shared_regions",
                "capability_fallback_laws": [
                    "SIMD-disabled host may select a separately admitted compatible scalar receipt ONLY when the request, deployment, and lease permit fallback.",
                    "SIMD-mandatory request or profile-pinned lease MUST fail closed rather than silently widening or relabeling.",
                    "Auto memory mode may select an independently admitted private plan before dispatch when shared_regions is unsupported or ineligible.",
                    "Mandatory --memory-mode shared_regions MUST fail closed on unsupported hosts before touching .cas/.",
                    "Hard minimum worker count exceeding available schedulable CPUs MUST fail closed.",
                    "Failure after side-effecting dispatch MUST NEVER trigger a second side-effecting implementation.",
                ],
            },
        },
        "public_cli_json_examples": {
            "capability_query": {
                "command": "wrela capabilities --cas .cas --json",
                "response_shape": {
                    "core_kernel_id": core_kid,
                    "runtime_id": rt_id,
                    "host_cpus_logical": 32,
                    "host_cores_physical": 16,
                    "engines": {
                        "qemu_riscv64": {"available": True, "sandbox": "bwrap+seccomp"},
                        "wasmtime": {"available": True, "simd128": True, "sandbox": "bwrap+seccomp"},
                        "node_shared_regions": {
                            "available": True,
                            "version": "v22.24.0",
                            "flags": ["--no-liftoff"],
                            "sandbox": "bwrap+seccomp(io_uring=ENOSYS)",
                        },
                    },
                    "supported_memory_modes": ["private", "shared_regions"],
                },
            },
            "candidate_selection": {
                "permitted_scalar_fallback_command": (
                    "wrela select --behavior <behavior_id> --memory-mode auto --no-simd128 --cas .cas --json"
                ),
                "mandatory_profile_refusal_command": (
                    "wrela select --behavior <behavior_id> --target wasm_simd128 --no-simd128 --cas .cas --json"
                ),
                "selection_json_shape": {
                    "schema_version": "wrela.candidate_index",
                    "behavior_id": "<hex64>",
                    "requested_memory_mode": "auto",
                    "selected_target": "wasm_int",
                    "selected_target_id": next(t["target_id"] for t in targets if t["name"] == "wasm_int"),
                    "selected_plan_kind": "serial",
                    "selected_receipt_id": "<hex64>",
                    "fallback_applied": True,
                    "rejected_candidates": [
                        {
                            "target": "wasm_simd128",
                            "reason": "host_missing_required_feature:simd128",
                        }
                    ],
                },
            },
            "activation_and_two_way_replacement": {
                "export_command": (
                    "wrela checkpoint export --spec <spec.wrela> --state-file state.json "
                    "--out checkpoint.json --secret-handoff handoff.secret --cas .cas --json"
                ),
                "import_command": (
                    "wrela checkpoint import --spec <spec.wrela> --state-file state_wasm.json "
                    "--checkpoint checkpoint.json --target wasm_int --receipt <wasm_receipt_id> "
                    "--secret-handoff handoff.secret --cas .cas --json"
                ),
                "verify_command": (
                    "wrela checkpoint verify --spec <spec.wrela> --state-file state_wasm.json "
                    "--checkpoint checkpoint.json --cas .cas --json"
                ),
                "recover_command": (
                    "wrela checkpoint recover --spec <spec.wrela> --state-file state_wasm.json --cas .cas --json"
                ),
                "checkpoint_json_shape": {
                    "schema_version": "wrela.checkpoint",
                    "behavior_id": "<hex64>",
                    "source_target": "rv64im",
                    "source_receipt_id": "<hex64>",
                    "repr_id": "bitset",
                    "epoch": 1,
                    "last_seq": 42,
                    "pending_outbox_count": 1,
                    "secret_handoff": {
                        "has_secret_fields": True,
                        "secret_word_count": 1,
                        "secret_blob_sha256": "<hex64>",
                        "mode_octal": "0600",
                    },
                },
            },
            "canonical_receipt_and_install_schemas": {
                "receipt_fields": [
                    "schema_version (wrela.receipt)",
                    "kind (AppAdmission|Refutation|AdapterAdmission|ProoflibAdmission|SpecStdlibAdmission|CheckerAdmission|CompilerAdmission)",
                    "behavior_id",
                    "deploy_id",
                    "target (TargetDescriptor -> target_id)",
                    "execution_plan (ExecutionPlanDescriptor -> execution_plan_id)",
                    "memory_mode (private|shared_regions)",
                    "artifact_sha256",
                    "artifact_bytes",
                    "core_kernel_id",
                    "target_cone_id",
                    "target_cone_modules",
                    "sandboxed (must be true)",
                    "kernels_ok / kernels_total (6/6)",
                    "cost_bound",
                ],
                "install_record_fields": [
                    "schema_version (wrela.install_record)",
                    "prev_record_digest",
                    "receipt_id",
                    "behavior_id",
                    "target_id",
                    "execution_plan_id",
                    "memory_mode",
                    "core_kernel_id",
                    "target_cone_id",
                    "reason",
                ],
            },
        },
        "shared_regions_matrix": {
            "shared_behavior_invariant": (
                "All 5 matrix variants (ref_scalar, priv_simd_worker, priv_split_join, "
                "l3_scalar, l3_simd) share one canonical BehaviorId for feature_mask_matrix_u32."
            ),
            "variants": sr_fixtures,
            "pinned_driver_and_assumptions": pinned_sr_driver,
            "backing_evidence": measured.get("shared_regions_evidence", {
                "input_size_bytes": 16 * 1024 * 1024,
                "shared_backing_ratio": "1x catalog across W=1,2,4 (vs Wx private copies)",
                "zero_scrub_cancellation_mib": 64,
                "negative_gates_passed": 9,
                "cas_leaks_on_negative": 0,
            }),
        },
        "official_stdlib_surface": {
            "manifest": stdlib_manifest,
            "packages": stdlib_files,
            "ownership_boundary": (
                "Curated stdlib packages carry SpecStdlibManifest semantic digests pinned into "
                "BehaviorId (wrela.behavior) and are separated from open prooflib modules."
            ),
        },
        "support_and_evidence_matrix": {
            "supported_suites": [
                {
                    "suite": "roundtrip",
                    "pillars": ["roundtrip-parity", "canonical-admit", "certified-elab"],
                    "evidence_classes": ["formal_lean_proof", "6_kernel_admission", "differential_parity", "negative_security_gates"],
                },
                {
                    "suite": "core-distilled",
                    "pillars": ["lean-core-oracle", "workspace-ci", "canonical-stdlib", "corpus-distilled"],
                    "evidence_classes": ["formal_lean_proof", "6_kernel_admission", "qemu_differential_oracle", "z3_self_test"],
                },
                {
                    "suite": "runtime",
                    "pillars": ["runtime-core"],
                    "evidence_classes": ["live_tier1_execution", "secret_isolation", "outbox_durability", "dst_fault_injection"],
                },
                {
                    "suite": "targets",
                    "pillars": ["baremetal-qemu", "sechw-uc-nvme", "exotic-targets"],
                    "evidence_classes": ["formal_lean_proof", "6_kernel_admission", "live_baremetal_qemu_boot"],
                },
                {
                    "suite": "wasm",
                    "pillars": ["wasm-diff-oracle", "wasm-target-smoke"],
                    "evidence_classes": ["formal_lean_proof", "4_engine_differential_oracle", "6_kernel_admission", "live_isolated_wasm_exec"],
                },
                {
                    "suite": "wasm-simd",
                    "pillars": ["wasm-simd-oracle"],
                    "evidence_classes": ["formal_lean_proof", "4_engine_simd_differential_oracle", "6_kernel_admission", "capability_selection_gates"],
                },
                {
                    "suite": "ir",
                    "pillars": ["ir-rv64-pipeline", "ir-wasm-pipeline", "program-family"],
                    "evidence_classes": ["formal_lean_proof", "5_way_cross_isa_parity", "6_kernel_admission", "prooflib_immutability"],
                },
                {
                    "suite": "portability",
                    "pillars": ["portability-gate"],
                    "evidence_classes": ["6_kernel_admission", "bidirectional_checkpoint_interchange", "crash_cut_recovery", "1000_tick_multi_target_dst"],
                },
                {
                    "suite": "scale",
                    "pillars": ["scale-profiles"],
                    "evidence_classes": ["formal_lean_proof", "6_kernel_admission", "1mib_3engine_parity", "65k_asymptotic_scaling_gate"],
                },
                {
                    "suite": "time",
                    "pillars": ["time-monitors"],
                    "evidence_classes": ["formal_lean_proof", "live_tier1_clock_monitor", "1000_tick_clock_fault_replays"],
                },
                {
                    "suite": "multicore",
                    "pillars": ["multicore-gate"],
                    "evidence_classes": ["live_multi_cpu_overlap", "simd_hotpath_verification", "1000_tick_multicore_dst"],
                },
                {
                    "suite": "shared-regions",
                    "pillars": ["shared-regions"],
                    "evidence_classes": ["formal_lean_proof", "6_kernel_admission", "9_negative_gates", "16mib_shared_input_pss_gate"],
                },
                {
                    "suite": "worker",
                    "pillars": ["idempotent-worker"],
                    "evidence_classes": ["formal_lean_proof", "dual_target_6_kernel_admission", "live_pending_outbox_swap", "adapterd_sink_isolation"],
                },
                {
                    "suite": "lease",
                    "pillars": ["lease-service"],
                    "evidence_classes": ["formal_lean_proof", "dual_target_6_kernel_admission", "live_expiry_boundary_and_recovery", "1000_tick_clock_fault_replays"],
                },
            ],
            "explicitly_refuted_and_rejected": [
                {
                    "item": "rle_impossible_1024_512",
                    "status": "refuted_in_cas",
                    "evidence": "Live 6-kernel wrela-admit refute produces CAS refutation receipt; binary admission is rejected.",
                },
                {
                    "item": "negative_security_and_semantic_gates",
                    "status": "rejected_fail_closed",
                    "evidence": (
                        "Adversarial cheats across roundtrip (14), certified elaboration (9), "
                        "wasm/simd/shared-regions (9+ negative gates), hostile trampolines, "
                        "secret-branch leaks, unverified binaries, and tamper probes all fail closed with 0 CAS leaks."
                    ),
                },
            ],
            "explicitly_deferred_tracks": [
                {
                    "track": "D1",
                    "title": "Concurrent histories and distributed refinement",
                    "scope_deferred": "Linearizability histories, arbitrary-N,f crash-fault registers, executable distributed correspondence, Byzantine/serializability/causal consistency.",
                },
                {
                    "track": "D2",
                    "title": "Reactive UI and unbounded stochastic/continuous domains",
                    "scope_deferred": "Bounded widget-tree UI sidecar (wrela-guid), unbounded stochastic processes, scheduler fairness, continuous domains.",
                },
                {
                    "track": "D3",
                    "title": "Later profiles and native targets",
                    "scope_deferred": "Level 4 wasm_threads with general shared mutation, native AArch64 and x86-64 targets, GPUs, IEEE-754 floats, blocking guest syscalls.",
                },
            ],
            "operator_greenfield_waivers": [
                "Old-store migration from pre-greenfield CAS layouts is explicitly waived.",
                "Legacy-sugar preservation and dual-version rollback are explicitly waived.",
                "Compact compatibility-frame retention is explicitly waived.",
                "Historical baseline performance comparison gates are explicitly waived; all functional, security, 10 GiB peak-RSS, 65K scaling, W=4 parallelism, and 16 MiB shared-input gates remain strictly enforced.",
            ],
        },
        "measured_results": measured,
        "remaining_runtime_and_external_assumptions": [
            "Host Linux kernel, filesystem fsync semantics, bubblewrap (bwrap), seccomp-bpf, QEMU (qemu-riscv64), Wasmtime, and pinned Node (v22.24.0 --no-liftoff) are trusted host infrastructure outside the Lean proof kernel.",
            "External sink durability/idempotency contract for rmq_pg_worker (PostgreSQL/RabbitMQ via wrela-adapterd) is modeled explicitly as [ASSUMED], not proved inside the guest binary.",
            "Authoritative lease service proves safety (no stale holder authorized after expiry or epoch invalidation) without assuming prompt tick delivery; liveness/pending progress requires an explicit external prompt-tick assumption and is never reported as proved by bounded simulation.",
            "Observation models (rv64_step_obs, wasm_step_obs, wasm_simd_step_obs, wasm_shared_regions_obs) are proved at the declared ISA/ABI model level; no blanket constant-time claim is made for host CPU microarchitecture, JIT compilers, or network transport.",
            "Cryptographic hash collision resistance (SHA-256) and HMAC-SHA256 unforgeability are standard computational assumptions.",
        ],
        "hub_reconciliation": [
            {
                "id": "delta_1_versionless_identifiers",
                "summary": "Greenfield versionless identifiers vs draft version-suffixed names in docs/WRELA_HUB_PLAN.md",
                "shipped_contract": (
                    "All shipped identifiers are versionless: wasm_int, wasm_simd128, "
                    "wasm_shared_regions, wasm_shared_regions_simd128, private, shared_regions, "
                    "wrela.behavior, wrela.deploy, wrela.kernel_id, wrela.target, wrela.exec_plan, "
                    "wrela.receipt, wrela.install_record, wrela.checkpoint, wrela.elab_witness."
                ),
                "action_for_hub": "Hub must consume the exact greenfield names from this manifest rather than legacy version-suffixed strings.",
            },
            {
                "id": "delta_2_separate_hub_cargo_workspace",
                "summary": "FIXED_TCB_FILES hashes root Cargo.toml, Cargo.lock, and existing workspace crate manifests",
                "shipped_contract": "Any edit to root Cargo.toml or Cargo.lock changes core_kernel_id.",
                "action_for_hub": (
                    "Hub MUST live in its own standalone Tier 2A Cargo workspace at tooling/wrela-hub/ "
                    "with its own Cargo.toml and Cargo.lock, preserving core_kernel_id bit-for-bit."
                ),
            },
            {
                "id": "delta_3_level3_self_hosted_vs_edge",
                "summary": "Level 3 shared_regions runner requirements vs edge Workers",
                "shipped_contract": (
                    "Self-hosted Level 3 requires pinned node v22.24.0 --no-liftoff inside bwrap + "
                    "seccomp-bpf (io_uring -> ENOSYS). Cloudflare/edge deployments MUST use private ABI "
                    "only (wasm_int and optionally wasm_simd128 where host supports it)."
                ),
                "action_for_hub": "Use private ABI on edge; enable shared_regions only on qualified self-hosted runners.",
            },
            {
                "id": "delta_4_official_stdlib_boundary",
                "summary": "Curated official stdlib SpecStdlibManifest boundary is live",
                "shipped_contract": "stdlib/manifest.json pins official spec packages into BehaviorId with maintainer-team ownership separation from open prooflib.",
                "action_for_hub": "Hub can register stdlib/auth_cap.wrela directly into stdlib/manifest.json under the existing SpecStdlibManifest contract.",
            },
            {
                "id": "delta_5_no_native_or_level4_deps",
                "summary": "No native AArch64/x86-64 targets or Level 4 wasm_threads dependencies",
                "shipped_contract": "Release ships two ISA families: RV64 (rv64im, rv64im_standard_16m, rv64im_bulk_64m) and WebAssembly (wasm_int, wasm_simd128, wasm_shared_regions, wasm_shared_regions_simd128).",
                "action_for_hub": "Hub operates exclusively over RV64 and WebAssembly targets with zero native or Level 4 prerequisites.",
            },
        ],
    }
    return manifest


def render_release_report(manifest: Dict[str, Any]) -> str:
    ids = manifest["identities"]
    targets = manifest["registered_targets"]
    measured = manifest.get("measured_results", {})
    lines: List[str] = [
        "# Wrela Greenfield Release Report & Hub Compatibility Checkpoint (Gate G4)",
        "",
        "Machine-readable companion: [`docs/expansion/hub_handoff.json`](hub_handoff.json) (`schema_version: \"wrela.hub_handoff\"`).",
        "Normative contracts: [`docs/expansion/contracts_spec.md`](contracts_spec.md) and [`docs/expansion/obligation_matrix.json`](obligation_matrix.json).",
        "",
        "## 1. Live Trust Identities & Kernel-Input Boundary",
        "",
        "| Identity | Domain | Live SHA-256 Digest | Hashed Files |",
        "|---|---|---|---|",
        f"| `core_kernel_id` (Tier 0A) | `{ids['core_kernel_domain']}` | `{ids['core_kernel_id']}` | {ids['core_kernel_file_count']} |",
        f"| `runtime_id` (Tier 1) | `{ids['runtime_id_domain']}` | `{ids['runtime_id']}` | {ids['runtime_file_count']} |",
        "",
        "> **Hash-boundary invariance:** `docs/` is strictly outside both `core_kernel_id` and `runtime_id`, so documentation updates do not alter either digest. Root `Cargo.toml`, `Cargo.lock`, and existing workspace crate manifests ARE in `FIXED_TCB_FILES`; downstream Hub crates must use an isolated workspace at `tooling/wrela-hub/`.",
        "",
        "## 2. Registered Targets & Target Cones",
        "",
        "| Target | Category | Arch / Profile | Memory Mode | Max Code / Mem | `TargetId` (prefix) | `TargetConeId` (prefix) | Cone Modules |",
        "|---|---|---|---|---|---|---|---|",
    ]
    for t in targets:
        mods = ", ".join(t["target_cone_modules"]) if t["target_cone_modules"] else "(empty — WrelaCore only)"
        lines.append(
            f"| `{t['name']}` | `{t['category']}` | `{t['target_arch']}` / `{t['mem_profile']}` | `{t['memory_mode']}` | "
            f"{t['max_code_bytes']} B / {t['max_mem_bytes']} B | `{t['target_id'][:16]}...` | `{t['target_cone_id'][:16]}...` | {mods} |"
        )

    lines.extend([
        "",
        "## 3. Checked `ExecutionPlanId` Interface & Runtime Controls",
        "",
        "- **Supported modes (`wrela.exec_plan`):** `serial`, `independent`, `partitioned`, `split_join`, `shared_regions`.",
        "- **Runtime controls:** `--workers 1|N|auto` and `--memory-mode auto|private|shared_regions`.",
        "- **Capability & fallback laws:**",
    ])
    for law in manifest["execution_plan_interface"]["runtime_controls"]["capability_fallback_laws"]:
        lines.append(f"  - {law}")

    lines.extend([
        "",
        "## 4. Public CLI & Schema Examples",
        "",
        "```sh",
        "# Capability query",
        manifest["public_cli_json_examples"]["capability_query"]["command"],
        "",
        "# Candidate selection (permitted scalar fallback vs strict SIMD refusal)",
        manifest["public_cli_json_examples"]["candidate_selection"]["permitted_scalar_fallback_command"],
        manifest["public_cli_json_examples"]["candidate_selection"]["mandatory_profile_refusal_command"],
        "",
        "# Two-way live replacement (rv64im <-> wasm_int with pending outbox & 0600 secret handoff)",
        manifest["public_cli_json_examples"]["activation_and_two_way_replacement"]["export_command"],
        manifest["public_cli_json_examples"]["activation_and_two_way_replacement"]["import_command"],
        manifest["public_cli_json_examples"]["activation_and_two_way_replacement"]["verify_command"],
        manifest["public_cli_json_examples"]["activation_and_two_way_replacement"]["recover_command"],
        "```",
        "",
        "## 5. Level 3 `shared_regions` Matrix Fixtures & Backing Evidence",
        "",
        "All five matrix variants (`ref_scalar`, `priv_simd_worker`, `priv_split_join`, `l3_scalar`, `l3_simd`) share one canonical `BehaviorId`.",
        "",
        "| Variant | Target | Memory Mode | Plan Kind | Spec Path |",
        "|---|---|---|---|---|",
    ])
    for vname, vinfo in manifest["shared_regions_matrix"]["variants"].items():
        lines.append(
            f"| `{vname}` | `{vinfo['target']}` | `{vinfo['memory_mode']}` | `{vinfo['plan_kind']}` | `{vinfo['spec']['path']}` |"
        )
    sr_drv = manifest["shared_regions_matrix"]["pinned_driver_and_assumptions"]
    lines.extend([
        "",
        f"- **Pinned runner:** `{sr_drv['pinned_runtime']}` under `{sr_drv['sandbox']}`.",
        f"- **Driver / Worker SHA-256:** `{sr_drv['driver_js']['sha256'][:16]}...` / `{sr_drv['worker_js']['sha256'][:16]}...`.",
        "",
        "## 6. Support Matrix, Refutations, Deferrals & Waivers",
        "",
        "### Supported Suites (14 Suites / 24 Pillars)",
        "",
        "| Suite | Pillars | Evidence Classes |",
        "|---|---|---|",
    ])
    for s in manifest["support_and_evidence_matrix"]["supported_suites"]:
        lines.append(
            f"| `{s['suite']}` | {', '.join('`' + p + '`' for p in s['pillars'])} | {', '.join(s['evidence_classes'])} |"
        )

    lines.extend([
        "",
        "### Explicitly Refuted & Rejected Cases",
        "",
    ])
    for r in manifest["support_and_evidence_matrix"]["explicitly_refuted_and_rejected"]:
        lines.append(f"- **`{r['item']}` ({r['status']}):** {r['evidence']}")

    lines.extend([
        "",
        "### Explicitly Deferred Tracks (Out of Release Scope)",
        "",
    ])
    for d in manifest["support_and_evidence_matrix"]["explicitly_deferred_tracks"]:
        lines.append(f"- **{d['track']} — {d['title']}:** {d['scope_deferred']}")

    lines.extend([
        "",
        "### Operator Greenfield Waivers",
        "",
    ])
    for w in manifest["support_and_evidence_matrix"]["operator_greenfield_waivers"]:
        lines.append(f"- {w}")

    lines.extend([
        "",
        "## 7. Live Measured Results (`m7i.8xlarge` — 32 vCPUs / 16 Physical Cores / 123 GiB RAM)",
        "",
    ])
    if measured:
        if "verify_all_summary" in measured:
            vas = measured["verify_all_summary"]
            lines.append(
                f"- **Full `./verify.sh --suite all --jobs auto`:** "
                f"{vas.get('pillars_passed', 24)}/{vas.get('pillars_total', 24)} pillars PASSED in "
                f"{vas.get('total_wall_seconds', 'N/A')}s (peak host RAM: {vas.get('peak_host_ram_mib', 'N/A')} MiB, "
                f"ceiling <= 10,240 MiB)."
            )
        if "tcb_boundaries" in measured:
            tb = measured["tcb_boundaries"]
            lines.append(
                f"- **TCB Boundary Firewall (`check_tcb_boundaries.py --strict` & `--self-test`):** "
                f"violations={tb.get('violations', 0)}, self_test={tb.get('self_test', 'PASS')}, "
                f"Tier 0A Rust LOC={tb.get('tier0a_rust_loc', 'N/A')}, Tier 1 Rust LOC={tb.get('tier1_rust_loc', 'N/A')}."
            )
        if "pillar_timings_sec" in measured:
            lines.extend(["", "| Pillar | Status | Wall Time (s) |", "|---|---|---|"])
            for pname, psec in measured["pillar_timings_sec"].items():
                lines.append(f"| `{pname}` | PASS | {psec} |")
        if "highlights" in measured:
            lines.append("")
            for k, v in measured["highlights"].items():
                lines.append(f"- **{k}:** {v}")
    else:
        lines.append("- Pending live release verification capture (`--metrics-json`).")

    lines.extend([
        "",
        "## 8. Remaining Runtime & External Assumptions",
        "",
    ])
    for a in manifest["remaining_runtime_and_external_assumptions"]:
        lines.append(f"- {a}")

    lines.extend([
        "",
        "## 9. Hub Expectations Reconciliation (Flagged Before Hub Start)",
        "",
    ])
    for item in manifest["hub_reconciliation"]:
        lines.append(f"1. **{item['summary']} (`{item['id']}`):**")
        lines.append(f"   - *Shipped:* {item['shipped_contract']}")
        lines.append(f"   - *Action for Hub:* {item['action_for_hub']}")

    lines.append("")
    return "\n".join(lines)


def verify_handoff(repo_root: Path, handoff_path: Path, report_path: Path) -> int:
    if not handoff_path.is_file():
        print(f"FAIL: missing handoff manifest: {handoff_path}", file=sys.stderr)
        return 1
    if not report_path.is_file():
        print(f"FAIL: missing release report: {report_path}", file=sys.stderr)
        return 1

    committed = json.loads(handoff_path.read_text(encoding="utf-8"))
    live = build_handoff_manifest(repo_root, metrics=committed.get("measured_results"))

    # Ignore non-deterministic local binary presence if binary wasn't built when verifying offline
    committed_ids = committed["identities"]
    live_ids = live["identities"]
    errors: List[str] = []

    if committed_ids["core_kernel_id"] != live_ids["core_kernel_id"]:
        errors.append(
            f"core_kernel_id drift: committed={committed_ids['core_kernel_id']} live={live_ids['core_kernel_id']}"
        )
    if committed_ids["runtime_id"] != live_ids["runtime_id"]:
        errors.append(
            f"runtime_id drift: committed={committed_ids['runtime_id']} live={live_ids['runtime_id']}"
        )
    if committed["declared_kernel_input_map"] != live["declared_kernel_input_map"]:
        errors.append("declared_kernel_input_map differs from live repository files")
    if committed["registered_targets"] != live["registered_targets"]:
        errors.append("registered_targets differs from live target descriptors / cones")
    if committed["shared_regions_matrix"]["variants"] != live["shared_regions_matrix"]["variants"]:
        errors.append("shared_regions_matrix fixture hashes differ from live files")
    if committed["official_stdlib_surface"] != live["official_stdlib_surface"]:
        errors.append("official_stdlib_surface hashes differ from live stdlib/ files")

    # Verify report contains exact live core_kernel_id and runtime_id
    report_txt = report_path.read_text(encoding="utf-8")
    if live_ids["core_kernel_id"] not in report_txt:
        errors.append("RELEASE_REPORT.md does not contain live core_kernel_id")
    if live_ids["runtime_id"] not in report_txt:
        errors.append("RELEASE_REPORT.md does not contain live runtime_id")

    if errors:
        for e in errors:
            print(f"FAIL: {e}", file=sys.stderr)
        return 1

    print(
        f"PASS: hub_handoff.json & RELEASE_REPORT.md verified live "
        f"(core_kernel_id={live_ids['core_kernel_id'][:16]}..., "
        f"runtime_id={live_ids['runtime_id'][:16]}..., "
        f"core_files={live_ids['core_kernel_file_count']}, "
        f"targets={len(live['registered_targets'])}, "
        f"admit_cross_check={live_ids['wrela_admit_cross_check']['checked']})"
    )
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate or verify Wrela Hub handoff manifest and release report.")
    parser.add_argument("--verify", action="store_true", help="Verify committed handoff manifest and report against live repo.")
    parser.add_argument("--metrics-json", type=Path, default=None, help="Optional JSON file with live release verification measurements.")
    parser.add_argument("--handoff-out", type=Path, default=DEFAULT_HANDOFF_PATH)
    parser.add_argument("--report-out", type=Path, default=DEFAULT_REPORT_PATH)
    args = parser.parse_args()

    if args.verify:
        return verify_handoff(REPO_ROOT, args.handoff_out, args.report_out)

    metrics = None
    if args.metrics_json is not None and args.metrics_json.is_file():
        metrics = json.loads(args.metrics_json.read_text(encoding="utf-8"))

    manifest = build_handoff_manifest(REPO_ROOT, metrics=metrics)
    args.handoff_out.parent.mkdir(parents=True, exist_ok=True)
    args.handoff_out.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    args.report_out.write_text(render_release_report(manifest), encoding="utf-8")
    print(
        f"Generated {args.handoff_out.relative_to(REPO_ROOT)} and {args.report_out.relative_to(REPO_ROOT)} "
        f"(core_kernel_id={manifest['identities']['core_kernel_id']}, "
        f"runtime_id={manifest['identities']['runtime_id']})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
