#!/usr/bin/env python3
"""
AU-H2 Live Cross-Target Transfer, Effectful Handoff, Schema Migration,
and Fault-Injection Verification Harness (`cas_seed/handoff/h2/verify_h2.py`).

Zero mocks:
  1. Extracts the exact 6-kernel-proved RV64IM & Wasm binaries directly from
     the repository's `Solution.lean` fixtures (`seats_bitset`, `seats_sorted_set`,
     `funded_ledger`) and checks exact SHA-256 digests against the verified fixtures.
  2. Compiles the standalone Tier 3 Rust driver (`cas_seed/handoff/h2/driver/`)
     against real Tier 1 `runtime/wrela-serve-core` and Tier 0A `tcb/wrela-admit`
     into an ephemeral temporary target directory (leaving zero build artifacts
     in the worktree).
  3. Executes the compiled live driver across:
     - All 12 ordered non-identity pairs of the 4 base seats realizations
       (`BitsetRv64`, `BitsetWasm`, `SortedSetRv64`, `SortedSetWasm`),
     - All 8 new ordered pairs for the 5th seats realization (`SplitMaskWasm`,
       2-word `[lo, hi]` half-mask Wasm module) = 20 ordered pairs total,
     - Reachable empty, partly-full (hole/tie), and full cuts + rejected calls,
     - Specialized Direct transfer (`BitsetRv64 <-> BitsetWasm`) & `CodeOnly` vs
       `Canonical` byte-cost and restart/recovery work comparison,
     - Live effectful `funded_ledger` & `rmq_pg_worker` RV64 <-> Wasm handoffs
       preserving buyer/funds, pending outbox `DurableEffectIdentity`, and dedup,
     - Reversible `v1 <-> v2` schema migration AND labeled one-way migration
       with fail-closed rollback refusal,
     - All 6 mandatory live fault & negative cases + equal-bytes `CodeOnly` refusal.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Dict, List

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parents[3]
H2_DIR = Path(__file__).resolve().parent
DRIVER_MANIFEST = H2_DIR / "driver" / "Cargo.toml"

EXPECTED_WASM_SHA256: Dict[str, str] = {
    "seats_bitset": "72e9a28da59aed67d024908b70ccd8591075d8ad518f44575969fadddeb6e8ec",
    "seats_sorted_set": "490fa5427ee489cdfbaf47c73ac0435d720b5ed5c73def98d7eb96e901793540",
    "funded_ledger": "2f7c6aa17173e0d98eb6a83e705a13f0cbe5e58ec59866fe6574b81d5f996399",
}

RV64_SOLUTIONS: Dict[str, Path] = {
    "seats_bitset": REPO_ROOT / "cas_seed/ir/fixtures/seats_bitset/Solution.lean",
    "seats_sorted_set": REPO_ROOT / "cas_seed/ir/fixtures/seats_sorted_set/Solution.lean",
    "funded_ledger": REPO_ROOT / "cas_seed/ir/fixtures/funded_ledger/Solution.lean",
}

WASM_SOLUTIONS: Dict[str, Path] = {
    "seats_bitset": REPO_ROOT
    / "cas_seed/targets/wasm/ir_lowering/fixtures/seats_bitset/Solution.lean",
    "seats_sorted_set": REPO_ROOT
    / "cas_seed/targets/wasm/ir_lowering/fixtures/seats_sorted_set/Solution.lean",
    "funded_ledger": REPO_ROOT
    / "cas_seed/targets/wasm/ir_lowering/fixtures/funded_ledger/Solution.lean",
}


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def extract_rv64_words_from_solution(path: Path) -> bytes:
    text = path.read_text(encoding="utf-8")
    m = re.search(
        r"theorem\s+candidate_words_exact\s*:\s*candidateWords\s*=\s*\[([^\]]+)\]",
        text,
        re.DOTALL,
    )
    if not m:
        raise RuntimeError(f"Could not locate candidate_words_exact in {path}")
    hex_words = re.findall(r"0x([0-9a-fA-F]+)#32", m.group(1))
    if not hex_words:
        raise RuntimeError(f"No BitVec 32 words extracted from {path}")
    return b"".join(struct.pack("<I", int(h, 16)) for h in hex_words)


def extract_wasm_bytes_from_solution(path: Path, expected_sha256: str) -> bytes:
    text = path.read_text(encoding="utf-8")
    m = re.search(
        r"def\s+candidateBytes\s*:\s*List\s+UInt8\s*:=(.*?)def\s+candidateCostBound",
        text,
        re.DOTALL,
    )
    if not m:
        raise RuntimeError(f"Could not locate candidateBytes in {path}")
    hex_bytes = re.findall(r"0x([0-9a-fA-F]{2})\b", m.group(1))
    raw = bytes(int(b, 16) for b in hex_bytes)
    actual_sha = sha256_bytes(raw)
    if actual_sha != expected_sha256:
        raise RuntimeError(
            f"Wasm binary SHA-256 mismatch for {path}: expected {expected_sha256}, got {actual_sha}"
        )
    return raw


def extract_all_binaries(bins_dir: Path) -> Dict[str, Dict[str, object]]:
    bins_dir.mkdir(parents=True, exist_ok=True)
    extracted: Dict[str, Dict[str, object]] = {}

    for app, sol_path in RV64_SOLUTIONS.items():
        raw = extract_rv64_words_from_solution(sol_path)
        out = bins_dir / f"rv64_{app}.bin"
        out.write_bytes(raw)
        extracted[f"rv64_{app}"] = {
            "bytes": len(raw),
            "words": len(raw) // 4,
            "sha256": sha256_bytes(raw),
            "source": str(sol_path.relative_to(REPO_ROOT)),
        }

    for app, sol_path in WASM_SOLUTIONS.items():
        raw = extract_wasm_bytes_from_solution(sol_path, EXPECTED_WASM_SHA256[app])
        out = bins_dir / f"wasm_{app}.wasm"
        out.write_bytes(raw)
        extracted[f"wasm_{app}"] = {
            "bytes": len(raw),
            "sha256": sha256_bytes(raw),
            "source": str(sol_path.relative_to(REPO_ROOT)),
        }

    return extracted


def build_and_run_driver(
    bins_dir: Path,
    work_dir: Path,
    target_dir: Path,
    jobs: int,
) -> Dict[str, object]:
    env = os.environ.copy()
    env.setdefault("CARGO_PROFILE_DEV_OPT_LEVEL", "1")
    build_cmd: List[str] = [
        "cargo",
        "build",
        "--manifest-path",
        str(DRIVER_MANIFEST),
        "--target-dir",
        str(target_dir),
        "-j",
        str(jobs),
    ]
    t_build = time.monotonic()
    bproc = subprocess.run(
        build_cmd,
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    build_s = round(time.monotonic() - t_build, 3)
    if bproc.returncode != 0:
        raise RuntimeError(
            f"Failed compiling AU-H2 live driver (rc={bproc.returncode}, {build_s}s):\n"
            f"STDOUT:\n{bproc.stdout}\nSTDERR:\n{bproc.stderr}"
        )

    driver_bin = target_dir / "debug" / "au-h2-live-driver"
    if not driver_bin.is_file():
        raise RuntimeError(f"Expected compiled driver binary at {driver_bin}")

    run_cmd = [
        str(driver_bin),
        "--repo-root",
        str(REPO_ROOT),
        "--bins-dir",
        str(bins_dir),
        "--work-dir",
        str(work_dir),
    ]
    t_run = time.monotonic()
    rproc = subprocess.run(
        run_cmd,
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    run_s = round(time.monotonic() - t_run, 3)
    if rproc.returncode != 0:
        raise RuntimeError(
            f"AU-H2 live driver FAILED (rc={rproc.returncode}, {run_s}s):\n"
            f"STDOUT:\n{rproc.stdout}\nSTDERR:\n{rproc.stderr}"
        )
    data = json.loads(rproc.stdout)
    data["driver_build_seconds"] = build_s
    data["driver_exec_seconds"] = run_s
    return data


def validate_report(report: Dict[str, object]) -> None:
    assert report.get("all_passed") is True
    assert report.get("base_seats_pairs_count") == 12
    assert report.get("fifth_impl_pairs_count") == 8
    assert report.get("total_ordered_seats_pairs") == 20

    base_pairs = report["base_12_pairs"]
    assert isinstance(base_pairs, list) and len(base_pairs) == 12
    seen_base = {(p["src"], p["dst"]) for p in base_pairs}
    expected_base_impls = ["BitsetRv64", "BitsetWasm", "SortedSetRv64", "SortedSetWasm"]
    expected_base_pairs = {
        (a, b) for a in expected_base_impls for b in expected_base_impls if a != b
    }
    assert seen_base == expected_base_pairs, f"Missing base pairs: {expected_base_pairs - seen_base}"

    for p in base_pairs:
        assert p["passed"] is True
        assert p["canonical_bytes_empty"] < p["canonical_bytes_partial"] < p["canonical_bytes_full"]
        assert p["resident_replayed_deltas"] == 5
        if p["same_repr"]:
            assert p["direct_transfer_bytes"] == 8
            assert p["direct_transfer_bytes"] < p["canonical_bytes_empty"]
        else:
            assert p["code_only_refused_reason"] is not None

    fifth_pairs = report["fifth_8_pairs"]
    assert isinstance(fifth_pairs, list) and len(fifth_pairs) == 8
    for p in fifth_pairs:
        assert p["passed"] is True
        assert p["is_fifth_impl_pair"] is True
        assert "SplitMaskWasm" in (p["src"], p["dst"])
        assert p["code_only_refused_reason"] is not None

    direct = report["direct_vs_canonical"]
    assert direct["passed"] is True
    assert direct["code_only_bytes"] == 0
    assert direct["direct_transfer_bytes"] == 8
    assert direct["direct_transfer_bytes"] < direct["canonical_checkpoint_bytes"]

    eff = report["effectful_ledger_and_worker"]
    assert eff["passed"] is True
    assert eff["effect_id_preserved_exact"] is True
    assert eff["dedup_logical_apply_count"] == 1
    assert eff["total_distinct_transfers_applied"] == 3
    assert eff["dedup_duplicate_acked_count"] == 1
    assert eff["worker_pending_ack_preserved"] is True
    assert eff["worker_dedup_preserved"] is True

    mig = report["schema_migration"]
    assert mig["passed"] is True
    assert mig["reversible_v1_v2_v1_live_passed"] is True
    assert mig["one_way_reverse_handoff_refusal"] == "unknown_schema"

    faults = report["faults_and_negatives"]
    assert faults["passed"] is True
    assert faults["fault_1_incompatible_schemas"]["rejected"] is True
    assert faults["fault_2_stale_private_resume"]["rejected"] is True
    assert faults["fault_3_outstanding_receipt_preserved_and_dedup"] is True
    assert faults["fault_4_interrupted_compaction_and_swap"]["passed"] is True
    assert len(faults["fault_4_interrupted_compaction_and_swap"]["compaction_crash_points"]) == 3
    assert faults["fault_5_insufficient_destination_size"]["rejected"] is True
    assert faults["fault_6_forbidden_reverse_one_way_migration"] is True
    assert faults["fault_7_equal_bytes_different_invariants_code_only"]["rejected"] is True
    assert faults["fault_8_secret_leak_rejected"]["rejected"] is True
    assert faults["fault_9_corrupted_checkpoint_rejected"]["rejected"] is True
    assert faults["fault_10_unsupported_cut_rejected"]["rejected"] is True
    assert len(faults["fault_10_unsupported_cut_rejected"]["distributed_all_modes_refused"]) == 4
    assert len(faults["fault_10_unsupported_cut_rejected"]["code_only_disallowed_classes_refused"]) == 4


def main() -> int:
    ap = argparse.ArgumentParser(description="AU-H2 live cross-target transfer verification suite")
    ap.add_argument("--jobs", type=int, default=4, help="Cargo build parallelism")
    ap.add_argument("--out", type=Path, default=None, help="Optional path to write JSON report")
    args = ap.parse_args()

    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="wrela_au_h2_") as tmp_str:
        tmp = Path(tmp_str)
        bins_dir = tmp / "bins"
        work_dir = tmp / "work"
        # Reuse a persistent temp target dir under /tmp so incremental builds are fast while
        # keeping the git worktree completely clean!
        target_dir = Path(tempfile.gettempdir()) / f"wrela_au_h2_driver_target_{os.getuid()}"
        extracted = extract_all_binaries(bins_dir)
        report = build_and_run_driver(bins_dir, work_dir, target_dir, args.jobs)

    validate_report(report)
    report["extracted_binaries"] = extracted
    report["total_wall_seconds"] = round(time.monotonic() - t0, 3)

    rendered = json.dumps(report, indent=2, sort_keys=False)
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(rendered + "\n", encoding="utf-8")
    print(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
