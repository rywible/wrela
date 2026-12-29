#!/usr/bin/env python3
"""
Live Parallelism Gate Measurement & Verification Driver.

Executes real `.cas/`-verified `wasm_int`, `wasm_simd128`, and `rv64im` workloads
through Tier 1 `IsolatedWorkerPool` and `PartitionedServicePool` (`bwrap` +
`seccomp-bpf` + `wasmtime` / `qemu-riscv64`), collects per-worker `/proc` guest
CPU time, distinct OS worker PIDs, observed CPU cores, vCPU vs physical core
topology, tail latencies, queueing delays, peak RSS, and separate `W=1` SIMD vs
scalar baselines, and validates every Parallelism Gate invariant fail-closed.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
SIMD_WORKLOAD_DIR = REPO_ROOT / "cas_seed" / "targets" / "wasm" / "simd_workloads"


def detect_host_cpu_topology() -> dict[str, Any]:
    vcpus = 0
    phys_cores: set[tuple[str, str]] = set()
    cur_phys: str | None = None
    cur_core: str | None = None
    model = ""
    cpuinfo = Path("/proc/cpuinfo")
    if cpuinfo.is_file():
        for line in cpuinfo.read_text(encoding="utf-8", errors="replace").splitlines():
            s = line.strip()
            if not s:
                if cur_phys is not None and cur_core is not None:
                    phys_cores.add((cur_phys, cur_core))
                cur_phys = None
                cur_core = None
                continue
            if ":" not in s:
                continue
            k, v = [p.strip() for p in s.split(":", 1)]
            if k == "processor":
                vcpus += 1
            elif k == "physical id":
                cur_phys = v
            elif k == "core id":
                cur_core = v
            elif k == "model name" and not model:
                model = v
        if cur_phys is not None and cur_core is not None:
            phys_cores.add((cur_phys, cur_core))
    if vcpus == 0:
        vcpus = os.cpu_count() or 1
    return {
        "host_vcpus": vcpus,
        "host_physical_cores": len(phys_cores) if phys_cores else vcpus,
        "cpu_model": model,
    }


def verify_simd_disabled_refusal(wasm_file: Path) -> str:
    with tempfile.TemporaryDirectory(prefix="wrela_simd_check_") as td:
        out_cwasm = Path(td) / "out.cwasm"
        proc = subprocess.run(
            [
                "wasmtime",
                "compile",
                "-W",
                "simd=n",
                "-W",
                "relaxed-simd=n",
                "-o",
                str(out_cwasm),
                str(wasm_file),
            ],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=30,
            check=False,
        )
        if proc.returncode == 0:
            raise RuntimeError(
                f"FAIL: wasmtime -W simd=n unexpectedly accepted SIMD binary {wasm_file.name}"
            )
        diag = (proc.stderr or proc.stdout).strip()
        if "simd" not in diag.lower():
            raise RuntimeError(
                f"FAIL: wasmtime -W simd=n rejected {wasm_file.name} without SIMD diagnostic: {diag}"
            )
        return diag


def validate_parallelism_gate_report(report: dict[str, Any], host_topo: dict[str, Any]) -> None:
    host = report.get("host", {})
    if host.get("host_vcpus", 0) != host_topo["host_vcpus"]:
        raise RuntimeError(
            f"host_vcpus mismatch: report={host.get('host_vcpus')} vs /proc/cpuinfo={host_topo['host_vcpus']}"
        )
    if host.get("host_physical_cores", 0) != host_topo["host_physical_cores"]:
        raise RuntimeError(
            f"host_physical_cores mismatch: report={host.get('host_physical_cores')} vs /proc/cpuinfo={host_topo['host_physical_cores']}"
        )

    vpe = report.get("vector_path_evidence", {})
    for name in ("dot_product_u16", "feature_mask_batch_u32"):
        ev = vpe.get(name)
        if not isinstance(ev, dict):
            raise RuntimeError(f"missing vector_path_evidence for {name}")
        if ev.get("scalar_simd_opcodes") != 0:
            raise RuntimeError(f"{name}: scalar binary must have 0 SIMD opcodes")
        if ev.get("simd_opcodes_in_loop", 0) <= 0:
            raise RuntimeError(f"{name}: SIMD binary must execute 0xFD ops inside loop")
        if not ev.get("wasmtime_simd_disabled_refused"):
            raise RuntimeError(f"{name}: missing -W simd=n engine refusal")
        if ev.get("vector_loop_iterations_per_frame", 0) <= 1000:
            raise RuntimeError(f"{name}: vector_loop_iterations_per_frame too small")

    cont = report.get("contended_key_serialization", {})
    if not (
        cont.get("verified")
        and cont.get("zero_interleaving")
        and cont.get("zero_secret_leakage")
        and cont.get("monotonic_final_seq", 0) > 0
        and cont.get("single_owner_pid", 0) > 0
    ):
        raise RuntimeError(f"contended key serialization evidence incomplete: {cont}")

    rows = report.get("matrix", [])
    if not rows:
        raise RuntimeError("empty parallelism measurement matrix")

    required_fields = (
        "mode",
        "workload",
        "profile_id",
        "target_id",
        "execution_plan_id",
        "workers",
        "worker_pids",
        "observed_cpus",
        "per_worker_guest_cpu_us",
        "aggregate_worker_cpu_us",
        "wall_time_us",
        "cpu_overlap_ratio",
        "throughput_ops_per_sec",
        "tail_latency_us",
        "queueing_delay_us",
        "peak_rss_kb",
        "failures",
        "output_digest",
        "speedup_vs_same_profile_w1",
    )
    by_group: dict[tuple[str, str, str], dict[int, dict[str, Any]]] = {}
    for row in rows:
        for field in required_fields:
            if field not in row:
                raise RuntimeError(f"measurement row missing required field '{field}': {row}")
        if row["failures"] != 0:
            raise RuntimeError(f"non-zero failures in row: {row}")
        if row["tail_latency_us"].get("estimation_method") != "per_worker_mean_estimate":
            raise RuntimeError(
                f"tail_latency_us must declare estimation_method=per_worker_mean_estimate: {row['tail_latency_us']}"
            )
        if row["queueing_delay_us"].get("estimation_method") != "analytical_wave_estimate":
            raise RuntimeError(
                f"queueing_delay_us must declare estimation_method=analytical_wave_estimate: {row['queueing_delay_us']}"
            )
        key = (row["mode"], row["workload"], row["profile_id"])
        by_group.setdefault(key, {})[int(row["workers"])] = row

    # Verify full matrix coverage:
    # - wasm_int at W = 1, 2, 4
    # - wasm_simd128 at W = 1, 2, 4
    # - rv64im at W = 1, 2
    expected_groups = [
        ("independent", "sustained_dot_u16", "wasm_int", (1, 2, 4), True),
        ("independent", "sustained_dot_u16", "wasm_simd128", (1, 2, 4), True),
        ("independent", "sustained_dot_u16", "rv64im", (1, 2), True),
        ("independent", "dot_product_u16", "wasm_int", (1, 2, 4), False),
        ("independent", "dot_product_u16", "wasm_simd128", (1, 2, 4), False),
        ("independent", "dot_product_u16", "rv64im", (1, 2), False),
        ("independent", "feature_mask_batch_u32", "wasm_int", (1, 2, 4), False),
        ("independent", "feature_mask_batch_u32", "wasm_simd128", (1, 2, 4), False),
        ("independent", "feature_mask_batch_u32", "rv64im", (1, 2), False),
        ("split_join", "sustained_dot_u16", "wasm_int", (1, 2, 4), True),
        ("split_join", "sustained_dot_u16", "wasm_simd128", (1, 2, 4), True),
        ("split_join", "sustained_dot_u16", "rv64im", (1, 2), True),
        ("split_join", "dot_product_u16", "wasm_int", (1, 2, 4), False),
        ("split_join", "dot_product_u16", "wasm_simd128", (1, 2, 4), False),
        ("split_join", "dot_product_u16", "rv64im", (1, 2), False),
        ("split_join", "feature_mask_batch_u32", "wasm_int", (1, 2, 4), False),
        ("split_join", "feature_mask_batch_u32", "wasm_simd128", (1, 2, 4), False),
        ("split_join", "feature_mask_batch_u32", "rv64im", (1, 2), False),
        ("partitioned", "keyed_vault", "wasm_int", (1, 2, 4), True),
        ("partitioned", "keyed_vault", "rv64im", (1, 2), True),
    ]

    for mode, workload, profile, worker_counts, require_cpu_overlap in expected_groups:
        grp = by_group.get((mode, workload, profile))
        if grp is None:
            raise RuntimeError(f"missing required matrix group ({mode}, {workload}, {profile})")
        digests = set()
        for w in worker_counts:
            row = grp.get(w)
            if row is None:
                raise RuntimeError(f"missing W={w} for ({mode}, {workload}, {profile})")
            digests.add(row["output_digest"])
            if profile != "rv64im" and w > 1:
                if len(set(row["worker_pids"])) != w:
                    raise RuntimeError(
                        f"({mode}, {workload}, {profile}) W={w}: expected {w} distinct OS PIDs, got {row['worker_pids']}"
                    )
            if require_cpu_overlap:
                ratio = float(row["cpu_overlap_ratio"])
                if w == 2 and ratio <= 1.2:
                    raise RuntimeError(
                        f"({mode}, {workload}, {profile}) W=2 overlap {ratio:.3f}x <= 1.2x"
                    )
                if w == 4 and ratio <= 2.0:
                    raise RuntimeError(
                        f"({mode}, {workload}, {profile}) W=4 overlap {ratio:.3f}x <= 2.0x"
                    )
                if w >= 2 and host_topo["host_vcpus"] >= 2 and len(row["observed_cpus"]) < 2:
                    raise RuntimeError(
                        f"({mode}, {workload}, {profile}) W={w}: observed CPUs {row['observed_cpus']} < 2"
                    )
        if len(digests) != 1:
            raise RuntimeError(
                f"({mode}, {workload}, {profile}) output_digest diverged across W={worker_counts}: {digests}"
            )

    # Cross-profile parity between wasm_int and wasm_simd128 on all pure workloads
    for mode in ("independent", "split_join"):
        for workload in ("sustained_dot_u16", "dot_product_u16", "feature_mask_batch_u32"):
            d_sc = by_group[(mode, workload, "wasm_int")][1]["output_digest"]
            d_si = by_group[(mode, workload, "wasm_simd128")][1]["output_digest"]
            if d_sc != d_si:
                raise RuntimeError(
                    f"cross-profile digest mismatch on ({mode}, {workload}): wasm_int={d_sc} vs wasm_simd128={d_si}"
                )

    recs = report.get("workload_recommendations", {})
    if not recs.get("recommended_multicore_workloads") or not recs.get("recommended_simd_workloads"):
        raise RuntimeError("missing workload_recommendations section in parallelism gate report")


def main() -> int:
    parser = argparse.ArgumentParser(description="Live Wrela Parallelism Gate Measurement Harness")
    parser.add_argument(
        "--profile",
        choices=("release", "debug"),
        default="release",
        help="Cargo build profile for measurement harness (default: release)",
    )
    parser.add_argument(
        "--json-out",
        type=Path,
        default=None,
        help="Optional path to write full structured JSON measurement report",
    )
    args = parser.parse_args()

    host_topo = detect_host_cpu_topology()
    dot_diag = verify_simd_disabled_refusal(SIMD_WORKLOAD_DIR / "dot_product_u16_simd.wasm")
    mask_diag = verify_simd_disabled_refusal(SIMD_WORKLOAD_DIR / "feature_mask_batch_u32_simd.wasm")

    with tempfile.TemporaryDirectory(prefix="wrela_multicore_meas_") as td:
        report_path = Path(td) / "multicore_report.json"
        env = os.environ.copy()
        env["WRELA_MULTICORE_REPORT_JSON"] = str(report_path)

        cargo_cmd = ["cargo", "test"]
        if args.profile == "release":
            cargo_cmd.append("--release")
        cargo_cmd.extend(
            [
                "-p",
                "wrela-serve-core",
                "--test",
                "multicore_gate_tests",
                "--",
                "--nocapture",
            ]
        )
        proc = subprocess.run(
            cargo_cmd,
            cwd=REPO_ROOT,
            env=env,
            check=False,
        )
        if proc.returncode != 0:
            return proc.returncode

        if not report_path.is_file():
            raise RuntimeError("multicore_gate_tests did not produce WRELA_MULTICORE_REPORT_JSON")
        report = json.loads(report_path.read_text(encoding="utf-8"))

    report["independent_simd_disabled_checks"] = {
        "dot_product_u16_simd": dot_diag,
        "feature_mask_batch_u32_simd": mask_diag,
    }
    validate_parallelism_gate_report(report, host_topo)

    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    print(
        f"PARALLELISM_GATE_OK host_vcpus={host_topo['host_vcpus']} "
        f"host_physical_cores={host_topo['host_physical_cores']} "
        f"rows={len(report['matrix'])} "
        f"contended_seq={report['contended_key_serialization']['monotonic_final_seq']}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
