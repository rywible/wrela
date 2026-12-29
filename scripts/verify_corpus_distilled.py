#!/usr/bin/env python3
"""End-to-end live verification harness for Wrela's canonical RV64IM proof corpus.

Covers all 14 canonical corpus targets across RLE, data structures, streams,
finite distributions, stateful machines, and algorithms:
  - 1 live 6/6 sandboxed impossibility refutation (`rle_impossible_1024_512` via
    `wrela-admit refute` + live binary admission rejection)
  - 13 live 6/6 sandboxed RV64IM admissions via `wrela admit` into a fresh
    temporary `.cas/` store (cleaned up on exit)

Stages:
  Pre-check: Generator sync checks (`gen_core_bins.py --check`,
             `gen_corpus_bins.py --check`).
  Stage 1:   Static forbidden-token scan + dynamic `Lean.collectAxioms` audit
             over every constant in all corpus Lean proof modules (strictly
             within `{propext, Quot.sound, Classical.choice}`, zero `sorryAx`)
             plus bit-exact `.bin` <-> Lean word-list parity across all 15
             committed RV64IM binaries (13 primary + 2 inverse RLE decoders).
  Stage 2:   Tier 2A (`wrela check-spec`, `wrela expand` + idempotence) and
             Tier 0A (`wrela-admit verify-canonical`) on all 14 specs.
  Stage 3:   Live `bwrap + seccomp-bpf + qemu-riscv64` execution parity against
             golden Python reference oracles across all 13 executable binaries
             and both inverse RLE decoders.
  Stage 4:   Parallelized live 6/6 sandboxed `wrela admit` for all 13
             executables + live 6/6 sandboxed `wrela-admit refute` and live
             binary admission rejection for `rle_impossible_1024_512` +
             pure-verified `.cas/` layout audit.
"""

from __future__ import annotations

import argparse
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
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "cas_seed/corpus_data"
STREAMS_DIR = ROOT / "cas_seed/corpus_streams_auction"
CORE_DIR = ROOT / "cas_seed/corpus_core"

MASK64 = (1 << 64) - 1
RAM_BASE = 0x40000000
IN_BASE = 0x40000000
OUT_BASE = 0x40004000
EFFECT_BASE = 0x40006000
INIT_SP = 0x4000FFF0
HARNESS_BASE = 0x40020000
CODE_BASE = 0x40100000
HALT_ADDR = 0x40101000
ENTRY_ADDR = 0x40101800

QEMU_CPU_FLAGS = "rv64,c=false,f=false,d=false,zfa=false,zbb=true,zkr=false"
PERMITTED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
FORBIDDEN_LEAN_PATTERNS = [
    (r"\bsorry\b", "sorry"),
    (r"(?m)^\s*axiom\b", "custom axiom"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bbv_decide\b", "bv_decide"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bpartial\b", "partial"),
    (r"\bimplemented_by\b", "implemented_by"),
    (r"\bFloat\b", "Float"),
]


CORPUS_ENTRIES: List[Dict[str, Any]] = [
    {
        "name": "rle_impossible_1024_512",
        "family": "rle",
        "kind": "pure",
        "status": "refuted",
        "spec": "specs/algorithms/rle_impossible_1024_512.wrela",
        "challenge": "cas_seed/corpus_data/rle_impossible_1024_512/Challenge.lean",
        "solution": "cas_seed/corpus_data/rle_impossible_1024_512/Solution.lean",
        "bin": None,
        "cost": None,
        "actual_bounds": "input len in 0..=1024 bytes, output cap <= 512 bytes (provably impossible for 513-byte alternating input)",
        "evidence_scope": "6-kernel sandboxed impossibility refutation (`SpecImpossibleRv64`) + live binary admission rejection",
    },
    {
        "name": "rle_exact_511",
        "family": "rle",
        "kind": "pure",
        "status": "admitted",
        "spec": "specs/algorithms/rle_exact_511.wrela",
        "solution": "cas_seed/corpus_data/rle_exact_511/Solution.lean",
        "bin": "cas_seed/corpus_data/rle_exact_511/prog.bin",
        "cost": "cas_seed/corpus_data/rle_exact_511/cost.txt",
        "actual_bounds": "input len in 0..=511 bytes, max 511 runs (run_len <= 255), step budget 18*n + 48, 8192B private mem",
        "evidence_scope": "6-kernel RV64IM TotalCorrectRv64 + WithinBudgetRv64 + NonVacuous + exact roundtrip inverse decoder",
    },
    {
        "name": "rle_corrected_1024",
        "family": "rle",
        "kind": "pure",
        "status": "admitted",
        "spec": "specs/algorithms/rle_corrected_1024.wrela",
        "solution": "cas_seed/corpus_data/rle_corrected_1024/Solution.lean",
        "bin": "cas_seed/corpus_data/rle_corrected_1024/prog.bin",
        "cost": "cas_seed/corpus_data/rle_corrected_1024/cost.txt",
        "actual_bounds": "input len in 0..=1024 bytes, max 1024 packed 2B runs (2048B output), step budget 18*n + 48, 8192B private mem",
        "evidence_scope": "6-kernel RV64IM TotalCorrectRv64 + WithinBudgetRv64 + NonVacuous + exact roundtrip inverse decoder",
    },
    {
        "name": "bytes_filter",
        "family": "data",
        "kind": "pure",
        "status": "admitted",
        "spec": "specs/algorithms/bytes_filter.wrela",
        "solution": "cas_seed/corpus_data/bytes_filter/Solution.lean",
        "bin": "cas_seed/corpus_data/bytes_filter/prog.bin",
        "cost": "cas_seed/corpus_data/bytes_filter/cost.txt",
        "actual_bounds": "input len in 0..=1024 bytes, threshold in 0..=255, step budget 12*n + 32, 8192B private mem",
        "evidence_scope": "6-kernel RV64IM TotalCorrectRv64 + WithinBudgetRv64 + NonVacuous + order-preserving filter soundness",
    },
    {
        "name": "canonical_utf8",
        "family": "data",
        "kind": "pure",
        "status": "admitted",
        "spec": "specs/algorithms/canonical_utf8.wrela",
        "solution": "cas_seed/corpus_data/canonical_utf8/Solution.lean",
        "bin": "cas_seed/corpus_data/canonical_utf8/prog.bin",
        "cost": "cas_seed/corpus_data/canonical_utf8/cost.txt",
        "actual_bounds": "input len in 0..=1024 bytes, RFC 3629 canonical UTF-8, step budget 36*n + 64, 8192B private mem",
        "evidence_scope": "6-kernel RV64IM TotalCorrectRv64 + WithinBudgetRv64 + NonVacuous; rejects overlongs, UTF-16 surrogates, OOR > U+10FFFF, truncation",
    },
    {
        "name": "bounded_tree_fold",
        "family": "data",
        "kind": "pure",
        "status": "admitted",
        "spec": "specs/algorithms/bounded_tree_fold.wrela",
        "solution": "cas_seed/corpus_data/bounded_tree_fold/Solution.lean",
        "bin": "cas_seed/corpus_data/bounded_tree_fold/prog.bin",
        "cost": "cas_seed/corpus_data/bounded_tree_fold/cost.txt",
        "actual_bounds": "preorder rose tree len in 0..=64 nodes, value <= 10^9, step budget 16*n + 48, 4096B private mem",
        "evidence_scope": "6-kernel RV64IM TotalCorrectRv64 + WithinBudgetRv64 + NonVacuous; rejects empty len=0, truncated, and trailing nodes",
    },
    {
        "name": "map_256",
        "family": "data",
        "kind": "pure",
        "status": "admitted",
        "spec": "specs/algorithms/map_256.wrela",
        "solution": "cas_seed/corpus_data/map_256/Solution.lean",
        "bin": "cas_seed/corpus_data/map_256/prog.bin",
        "cost": "cas_seed/corpus_data/map_256/cost.txt",
        "actual_bounds": "sorted key-value map cap 256 entries, step budget 32*n + 128, 8192B private mem",
        "evidence_scope": "6-kernel RV64IM TotalCorrectRv64 + WithinBudgetRv64 + NonVacuous; full OUT_BASE sorted layout proof & capacity-257 rejection",
    },
    {
        "name": "keyed_running_sum",
        "family": "streams",
        "kind": "pure",
        "status": "admitted",
        "spec": "specs/streams/keyed_running_sum.wrela",
        "solution": "cas_seed/corpus_streams_auction/KeyedRunningSumProof.lean",
        "bin": "cas_seed/corpus_streams_auction/bins/keyed_running_sum.bin",
        "cost": "cas_seed/corpus_streams_auction/bins/keyed_running_sum.cost.txt",
        "actual_bounds": "batch len in 0..=64, 4 keys (0..3), delta <= 10^6, step budget 16*n + 32, 4096B private mem",
        "evidence_scope": "6-kernel RV64IM TotalCorrectRv64 + WithinBudgetRv64 + NonVacuous + incremental == closed-form prefix equivalence",
    },
    {
        "name": "finite_dist_fair_bits",
        "family": "probabilistic",
        "kind": "pure",
        "status": "admitted",
        "spec": "specs/algorithms/finite_dist_fair_bits.wrela",
        "solution": "cas_seed/corpus_streams_auction/FiniteDistProof.lean",
        "bin": "cas_seed/corpus_streams_auction/bins/finite_dist_fair_bits.bin",
        "cost": "cas_seed/corpus_streams_auction/bins/finite_dist_fair_bits.cost.txt",
        "actual_bounds": "2 fair-bit inputs (b0,b1 in {0,1}), exact pushforward {0:1/4, 1:1/4, 2:1/2}, step budget 24, 4096B private mem",
        "evidence_scope": "6-kernel RV64IM TotalCorrectRv64 + WithinBudgetRv64 + NonVacuous + exact pushforward measure + wrong-weights/uniform-thirds/approx refutations",
    },
    {
        "name": "seq_counter",
        "family": "machines",
        "kind": "transition",
        "status": "admitted",
        "spec": "specs/machines/seq_counter.wrela",
        "solution": "cas_seed/corpus_streams_auction/SeqCounterProof.lean",
        "bin": "cas_seed/corpus_streams_auction/bins/seq_counter.bin",
        "cost": "cas_seed/corpus_streams_auction/bins/seq_counter.cost.txt",
        "actual_bounds": "sequential counter value <= max_value (1000000), step_count <= 1000000, max_effects 1, step budget 64, 4096B private mem",
        "evidence_scope": "6-kernel RV64IM TotalCorrectRv64 + WithinBudgetRv64 + NonVacuous; explicit sequential scope (monotone value, closed-frame max_value, reject-preserves-state)",
    },
    {
        "name": "secret_auction",
        "family": "machines",
        "kind": "transition",
        "status": "admitted",
        "spec": "specs/machines/secret_auction.wrela",
        "solution": "cas_seed/corpus_streams_auction/SecretAuctionProof.lean",
        "bin": "cas_seed/corpus_streams_auction/bins/secret_auction.bin",
        "cost": "cas_seed/corpus_streams_auction/bins/secret_auction.cost.txt",
        "actual_bounds": "4 secret sealed-bid slots (bid <= 10^9), branchless close(), max_effects 1, step budget 512, 4096B private mem",
        "evidence_scope": "6-kernel RV64IM TotalCorrectRv64 + WithinBudgetRv64 + NonVacuous + branchless DeclassifyingNI (pre-close zero leak, post-close losing bids hidden)",
    },
    {
        "name": "search_argmin",
        "family": "algorithms",
        "kind": "pure",
        "status": "admitted",
        "spec": "specs/algorithms/search_argmin_canon.wrela",
        "solution": "cas_seed/corpus_core/SearchArgminProof.lean",
        "bin": "cas_seed/corpus_core/bins/search_argmin.bin",
        "cost": "cas_seed/corpus_core/bins/search_argmin.cost.txt",
        "actual_bounds": "non-empty u64 sequence len in 1..=64, smallest-index tie-breaking, step budget 12*n + 32, 4096B private mem",
        "evidence_scope": "6-kernel RV64IM TotalCorrectRv64 + WithinBudgetRv64 + NonVacuous (argmin optimality + strict earliest-index tie-breaking)",
    },
    {
        "name": "funded_ledger",
        "family": "machines",
        "kind": "transition",
        "status": "admitted",
        "spec": "specs/machines/funded_ledger.wrela",
        "solution": "cas_seed/corpus_core/FundedLedgerProof.lean",
        "bin": "cas_seed/corpus_core/bins/funded_ledger.bin",
        "cost": "cas_seed/corpus_core/bins/funded_ledger.cost.txt",
        "actual_bounds": "4 funded accounts (init 1000 each, conserved sum 4000), max_effects 1, step budget 128, 4096B private mem",
        "evidence_scope": "6-kernel RV64IM TotalCorrectRv64 + WithinBudgetRv64 + NonVacuous (strict conservation bal0+bal1+bal2+bal3=4000 + closed frame + self/zero/overdraft rejections)",
    },
    {
        "name": "seats",
        "family": "machines",
        "kind": "transition",
        "status": "admitted",
        "spec": "specs/machines/seats_bitset.wrela",
        "solution": "cas_seed/corpus_core/SeatsProof.lean",
        "bin": "cas_seed/corpus_core/bins/seats.bin",
        "cost": "cas_seed/corpus_core/bins/seats.cost.txt",
        "actual_bounds": "64-seat bitset (cap=64), count == popcount(taken) <= 64, max_effects 1, step budget 12*n + 384, 4096B private mem",
        "evidence_scope": "6-kernel RV64IM TotalCorrectRv64 + WithinBudgetRv64 + NonVacuous (smallest-free reserve tie-breaking, release bit clearing, empty/full bounds)",
    },
]

LEAN_AUDIT_MODULES: List[Dict[str, Any]] = [
    {
        "module": "RleCorpusProof",
        "path": "cas_seed/corpus_data/RleCorpusProof.lean",
        "word_bindings": [
            ("RleCorpusProof.rleExact511EncWords", "cas_seed/corpus_data/rle_exact_511/prog.bin"),
            ("RleCorpusProof.rleExact511DecWords", "cas_seed/corpus_data/rle_exact_511/decode.bin"),
            ("RleCorpusProof.rleCorrected1024EncWords", "cas_seed/corpus_data/rle_corrected_1024/prog.bin"),
            ("RleCorpusProof.rleCorrected1024DecWords", "cas_seed/corpus_data/rle_corrected_1024/decode.bin"),
        ],
        "required_theorems": [],
    },
    {
        "module": "DataFamilyProof",
        "path": "cas_seed/corpus_data/DataFamilyProof.lean",
        "word_bindings": [
            ("CorpusData.bytesFilterWords", "cas_seed/corpus_data/bytes_filter/prog.bin"),
            ("CorpusData.canonicalUtf8Words", "cas_seed/corpus_data/canonical_utf8/prog.bin"),
            ("CorpusData.boundedTreeFoldWords", "cas_seed/corpus_data/bounded_tree_fold/prog.bin"),
            ("CorpusData.map256Words", "cas_seed/corpus_data/map_256/prog.bin"),
        ],
        "required_theorems": [],
    },
    {
        "module": "KeyedRunningSumProof",
        "path": "cas_seed/corpus_streams_auction/KeyedRunningSumProof.lean",
        "word_bindings": [
            ("candidateWords", "cas_seed/corpus_streams_auction/bins/keyed_running_sum.bin"),
        ],
        "required_theorems": [
            "candidate_total_correct",
            "candidate_budget_ok",
            "spec_non_vacuous",
            "KeyedRunningSumCorpus.incremental_equiv_closed_form",
            "KeyedRunningSumCorpus.rv64_prefix_order_preserved",
            "KeyedRunningSumCorpus.rv64_empty_batch_preserves_state",
            "KeyedRunningSumCorpus.rv64_multi_batch_equiv_closed_form",
        ],
    },
    {
        "module": "FiniteDistProof",
        "path": "cas_seed/corpus_streams_auction/FiniteDistProof.lean",
        "word_bindings": [
            ("candidateWords", "cas_seed/corpus_streams_auction/bins/finite_dist_fair_bits.bin"),
        ],
        "required_theorems": [
            "candidate_total_correct",
            "candidate_budget_ok",
            "spec_non_vacuous",
            "FiniteDistCorpus.targetEntries_normalized",
            "FiniteDistCorpus.rv64_matches_sampler",
            "FiniteDistCorpus.rv64_realizes_exact_pushforward_dist",
            "FiniteDistCorpus.neg_wrong_probability_weights_rejected",
            "FiniteDistCorpus.neg_uniform_thirds_unrealizable_on_fair_bits",
            "FiniteDistCorpus.neg_approximation_bound_violation_rejected",
        ],
    },
    {
        "module": "SeqCounterProof",
        "path": "cas_seed/corpus_streams_auction/SeqCounterProof.lean",
        "word_bindings": [
            ("candidateWords", "cas_seed/corpus_streams_auction/bins/seq_counter.bin"),
        ],
        "required_theorems": [
            "candidate_total_correct",
            "candidate_budget_ok",
            "spec_non_vacuous",
            "SeqCounterCorpus.seqCounter_monotone_value",
            "SeqCounterCorpus.seqCounter_frame_closed_maxValue",
            "SeqCounterCorpus.seqCounter_reject_preserves_state",
        ],
    },
    {
        "module": "SecretAuctionProof",
        "path": "cas_seed/corpus_streams_auction/SecretAuctionProof.lean",
        "word_bindings": [
            ("candidateWords", "cas_seed/corpus_streams_auction/bins/secret_auction.bin"),
        ],
        "required_theorems": [
            "candidate_total_correct",
            "candidate_budget_ok",
            "spec_non_vacuous",
            "SecretAuctionCorpus.secretAuction_declassifyingNI",
            "SecretAuctionCorpus.secretAuction_before_close_zero_leak",
            "SecretAuctionCorpus.secretAuction_after_close_losing_bids_hidden",
            "SecretAuctionCorpus.neg_disclosure_before_close_rejected",
            "SecretAuctionCorpus.neg_secret_dependent_observation_rejected",
        ],
    },
    {
        "module": "SearchArgminProof",
        "path": "cas_seed/corpus_core/SearchArgminProof.lean",
        "word_bindings": [
            ("candidateWords", "cas_seed/corpus_core/bins/search_argmin.bin"),
        ],
        "required_theorems": [
            "candidate_words_exact",
            "candidate_cost_exact",
            "candidate_total_correct",
            "candidate_budget_ok",
            "spec_non_vacuous",
        ],
    },
    {
        "module": "FundedLedgerProof",
        "path": "cas_seed/corpus_core/FundedLedgerProof.lean",
        "word_bindings": [
            ("candidateWords", "cas_seed/corpus_core/bins/funded_ledger.bin"),
        ],
        "required_theorems": [
            "candidate_words_exact",
            "candidate_cost_exact",
            "candidate_total_correct",
            "candidate_budget_ok",
            "spec_non_vacuous",
        ],
    },
    {
        "module": "SeatsProof",
        "path": "cas_seed/corpus_core/SeatsProof.lean",
        "word_bindings": [
            ("candidateWords", "cas_seed/corpus_core/bins/seats.bin"),
        ],
        "required_theorems": [
            "candidate_words_exact",
            "candidate_cost_exact",
            "candidate_total_correct",
            "candidate_budget_ok",
            "spec_non_vacuous",
        ],
    },
]


def run_cmd(
    cmd: Sequence[str],
    *,
    cwd: Path = ROOT,
    env: Optional[Dict[str, str]] = None,
    timeout: int = 360,
    expect_ok: bool = True,
) -> Tuple[subprocess.CompletedProcess[str], int]:
    t0 = time.monotonic()
    proc = subprocess.run(
        list(cmd),
        cwd=str(cwd),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        timeout=timeout,
        check=False,
    )
    ms = int((time.monotonic() - t0) * 1000)
    if expect_ok and proc.returncode != 0:
        raise RuntimeError(
            f"command failed (rc={proc.returncode}, {ms}ms): {' '.join(cmd)}\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    if not expect_ok and proc.returncode == 0:
        raise RuntimeError(
            f"command UNEXPECTEDLY SUCCEEDED ({ms}ms): {' '.join(cmd)}\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc, ms


def strip_lean_comments(src: str) -> str:
    out: List[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth == 0 and not in_str and src[i : i + 2] == "/-":
            depth = 1
            i += 2
            continue
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if not in_str and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i] == '"':
            in_str = not in_str
            out.append(src[i])
            i += 1
            continue
        if in_str and src[i] == "\\" and i + 1 < n:
            out.append(src[i : i + 2])
            i += 2
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def check_forbidden_lean_tokens(path: Path) -> None:
    cleaned = strip_lean_comments(path.read_text(encoding="utf-8"))
    for pat, label in FORBIDDEN_LEAN_PATTERNS:
        if re.search(pat, cleaned):
            raise RuntimeError(f"forbidden Lean construct '{label}' detected in {path}")


# ---------------------------------------------------------------------------
# Stage 1: Static scan + dynamic Lean.collectAxioms + binary word parity
# ---------------------------------------------------------------------------

def run_stage1(tmp: Path, jobs: int) -> Dict[str, Any]:
    print("=== Stage 1: Static Soundness Scan, Dynamic Lean.collectAxioms & Binary Parity ===")
    for gen_script in [
        STREAMS_DIR / "gen_corpus_bins.py",
        CORE_DIR / "gen_core_bins.py",
    ]:
        run_cmd([sys.executable, str(gen_script), "--check"], cwd=ROOT)

    for entry in CORPUS_ENTRIES:
        sol_path = ROOT / entry["solution"]
        if not sol_path.is_file():
            raise RuntimeError(f"missing solution proof: {sol_path}")
        check_forbidden_lean_tokens(sol_path)
    for mod in LEAN_AUDIT_MODULES:
        mod_path = ROOT / mod["path"]
        if not mod_path.is_file():
            raise RuntimeError(f"missing audit proof module: {mod_path}")
        check_forbidden_lean_tokens(mod_path)

    olean_dir = tmp / "stage1_oleans"
    olean_dir.mkdir(parents=True, exist_ok=True)
    lp_proc, _ = run_cmd(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT)
    base_lp = lp_proc.stdout.strip()
    audit_env = os.environ.copy()
    audit_env["LEAN_PATH"] = f"{olean_dir}:{base_lp}" if base_lp else str(olean_dir)

    def _audit_one(mod_cfg: Dict[str, Any]) -> Tuple[str, Dict[str, Any], Dict[str, int]]:
        mod_name = mod_cfg["module"]
        mod_path = ROOT / mod_cfg["path"]
        olean_out = olean_dir / f"{mod_name}.olean"
        _, compile_ms = run_cmd(
            ["lake", "env", "lean", "-o", str(olean_out), str(mod_path)],
            cwd=ROOT,
            env=audit_env,
        )

        req_lean = ", ".join(f"`{t}" for t in mod_cfg["required_theorems"])
        dump_lines = "\n".join(
            f'  IO.println s!"WORDS={sym}={{String.intercalate "," ({sym}.map (fun w => toString w.toNat))}}"'
            for sym, _ in mod_cfg["word_bindings"]
        )
        inspector = tmp / f"inspect_{mod_name}.lean"
        inspector.write_text(
            f"""import Lean
import {mod_name}

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{{ module := `{mod_name} }}] {{}} 0
  let some modIdx := env.getModuleIdx? `{mod_name}
    | throw (IO.userError "module `{mod_name}` not found")
  let constNames := env.header.moduleData[modIdx.toNat]!.constNames
  let mut declCount : Nat := 0
  let mut thmCount : Nat := 0
  let mut usedAxioms : NameSet := {{}}
  let coreCtx : Core.Context := {{ fileName := "inspect", fileMap := FileMap.ofString "" }}
  let coreState : Core.State := {{ env := env }}
  for n in constNames do
    if !n.isInternal then
      if let some ci := env.constants.find? n then
        match ci with
        | .thmInfo _ =>
          declCount := declCount + 1
          thmCount := thmCount + 1
          let (axs, _) ← ((Lean.collectAxioms n : CoreM (Array Name)).toIO coreCtx coreState)
          for ax in axs do
            usedAxioms := usedAxioms.insert ax
        | .defnInfo v =>
          declCount := declCount + 1
          if v.safety != DefinitionSafety.safe then
            throw (IO.userError s!"non-safe definition: {{n}}")
          let (axs, _) ← ((Lean.collectAxioms n : CoreM (Array Name)).toIO coreCtx coreState)
          for ax in axs do
            usedAxioms := usedAxioms.insert ax
        | .axiomInfo _ =>
          throw (IO.userError s!"custom axiom declared in module: {{n}}")
        | _ => pure ()
  let reqs : List Name := [{req_lean}]
  let mut missing : Array String := #[]
  for r in reqs do
    match env.find? r with
    | some (.thmInfo _) => pure ()
    | _ => missing := missing.push r.toString
  let axList := (usedAxioms.toList.map toString).mergeSort (· < ·)
  IO.println s!"DECLS={{declCount}}"
  IO.println s!"THEOREMS={{thmCount}}"
  IO.println s!"AXIOMS={{String.intercalate "," axList}}"
  IO.println s!"MISSING={{String.intercalate "," missing.toList}}"
{dump_lines}
""",
            encoding="utf-8",
        )
        proc, inspect_ms = run_cmd(
            ["lake", "env", "lean", "--run", str(inspector)],
            cwd=ROOT,
            env=audit_env,
        )
        decls = 0
        thms = 0
        axioms: List[str] = []
        missing: List[str] = []
        lean_words_map: Dict[str, List[int]] = {}
        for line in proc.stdout.splitlines():
            if line.startswith("DECLS="):
                decls = int(line.split("=", 1)[1].strip())
            elif line.startswith("THEOREMS="):
                thms = int(line.split("=", 1)[1].strip())
            elif line.startswith("AXIOMS="):
                raw = line.split("=", 1)[1].strip()
                axioms = sorted(a for a in raw.split(",") if a)
            elif line.startswith("MISSING="):
                raw = line.split("=", 1)[1].strip()
                missing = [m for m in raw.split(",") if m]
            elif line.startswith("WORDS="):
                payload = line.split("=", 1)[1]
                sym, csv = payload.split("=", 1)
                lean_words_map[sym] = [int(x) for x in csv.split(",") if x]

        bad_axioms = [a for a in axioms if a not in PERMITTED_AXIOMS]
        if bad_axioms:
            raise RuntimeError(f"{mod_name}: forbidden axioms detected: {bad_axioms}")
        if missing:
            raise RuntimeError(f"{mod_name}: missing required theorems: {missing}")
        if thms == 0:
            raise RuntimeError(f"{mod_name}: declared zero theorems")

        mod_bins: Dict[str, int] = {}
        for sym, rel_bin in mod_cfg["word_bindings"]:
            bin_path = ROOT / rel_bin
            raw = bin_path.read_bytes()
            if len(raw) == 0 or len(raw) % 4 != 0:
                raise RuntimeError(f"invalid binary byte length for {rel_bin}")
            disk_words = list(struct.unpack(f"<{len(raw) // 4}I", raw))
            if lean_words_map.get(sym) != disk_words:
                raise RuntimeError(
                    f"bit-exact mismatch between {rel_bin} ({len(disk_words)}w) "
                    f"and {mod_name}.{sym} ({len(lean_words_map.get(sym, []))}w)"
                )
            mod_bins[rel_bin] = len(disk_words)

        rep = {
            "declarations": decls,
            "theorems": thms,
            "axioms": axioms,
            "compile_ms": compile_ms,
            "inspect_ms": inspect_ms,
        }
        return mod_name, rep, mod_bins

    module_reports: Dict[str, Any] = {}
    verified_bins: Dict[str, int] = {}
    total_decls = 0
    total_theorems = 0
    all_axioms: set[str] = set()

    with ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        for mod_name, rep, mod_bins in pool.map(_audit_one, LEAN_AUDIT_MODULES):
            module_reports[mod_name] = rep
            verified_bins.update(mod_bins)
            total_decls += rep["declarations"]
            total_theorems += rep["theorems"]
            all_axioms.update(rep["axioms"])
            print(
                f"  PASS  {mod_name}: decls={rep['declarations']}, theorems={rep['theorems']}, "
                f"axioms={rep['axioms']} ({rep['compile_ms']}ms compile, {rep['inspect_ms']}ms audit)"
            )

    assert len(verified_bins) == 15, f"expected 15 verified binaries, got {len(verified_bins)}"
    print(
        f"  PASS  Dynamic Lean.collectAxioms clean: total_decls={total_decls}, "
        f"total_theorems={total_theorems}, axioms={sorted(all_axioms)}, "
        f"bin_parity={len(verified_bins)}/15"
    )
    return {
        "modules": module_reports,
        "total_declarations": total_decls,
        "total_theorems": total_theorems,
        "axioms": sorted(all_axioms),
        "verified_bins": verified_bins,
    }


# ---------------------------------------------------------------------------
# Stage 2: Tier 2A (check-spec, expand) & Tier 0A (verify-canonical)
# ---------------------------------------------------------------------------

def run_stage2(wrela: Path, wrela_admit: Path, tmp: Path, jobs: int) -> Dict[str, Dict[str, Any]]:
    print("=== Stage 2: Tier 2A (check-spec, expand) & Tier 0A (verify-canonical) on all 14 specs ===")

    def _certify_one(entry: Dict[str, Any]) -> Tuple[str, Dict[str, Any]]:
        name = entry["name"]
        spec_path = ROOT / entry["spec"]
        if not spec_path.is_file():
            raise RuntimeError(f"missing spec: {spec_path}")
        source_sha256 = hashlib.sha256(spec_path.read_bytes()).hexdigest()

        chk_proc, _ = run_cmd(
            [str(wrela), "check-spec", str(spec_path), "--root", str(ROOT), "--json"],
            cwd=ROOT,
        )
        chk = json.loads(chk_proc.stdout)
        assert chk.get("has_deploy") is True, f"{name}: missing deploy block"
        assert chk.get("source_authority") == "canonical_only", f"{name}: bad source_authority"
        assert chk.get("kind") == entry["kind"], f"{name}: kind mismatch: {chk.get('kind')} != {entry['kind']}"

        exp1 = tmp / f"exp1_{name}"
        exp2 = tmp / f"exp2_{name}"
        exp_proc, _ = run_cmd(
            [str(wrela), "expand", str(spec_path), "--out-dir", str(exp1), "--root", str(ROOT), "--json"],
            cwd=ROOT,
        )
        exp = json.loads(exp_proc.stdout)
        assert exp["behavior_id"] == chk["behavior_id"]
        assert exp["deploy_id"] == chk["deploy_id"]

        run_cmd(
            [str(wrela), "expand", str(exp1 / "canonical.wrela"), "--out-dir", str(exp2), "--root", str(ROOT), "--json"],
            cwd=ROOT,
        )
        assert (exp1 / "canonical.wrela").read_bytes() == (exp2 / "canonical.wrela").read_bytes(), (
            f"{name}: expand not idempotent"
        )
        assert (exp1 / "behavior.tlv").read_bytes() == (exp2 / "behavior.tlv").read_bytes()
        assert (exp1 / "deploy.tlv").read_bytes() == (exp2 / "deploy.tlv").read_bytes()

        ver_proc, _ = run_cmd(
            [
                str(wrela_admit),
                "verify-canonical",
                "--spec",
                str(spec_path),
                "--behavior-tlv",
                str(exp1 / "behavior.tlv"),
                "--deploy-tlv",
                str(exp1 / "deploy.tlv"),
                "--behavior-id",
                chk["behavior_id"],
                "--deploy-id",
                chk["deploy_id"],
                "--root",
                str(ROOT),
                "--json",
            ],
            cwd=ROOT,
        )
        ver = json.loads(ver_proc.stdout)
        assert ver["behavior_id"] == chk["behavior_id"]
        assert ver["deploy_id"] == chk["deploy_id"]

        meta = {
            "spec_path": entry["spec"],
            "source_sha256": source_sha256,
            "behavior_id": ver["behavior_id"],
            "deploy_id": ver["deploy_id"],
            "behavior_tlv": str(exp1 / "behavior.tlv"),
            "deploy_tlv": str(exp1 / "deploy.tlv"),
            "size_range": chk.get("size_range"),
        }
        return name, meta

    spec_meta: Dict[str, Dict[str, Any]] = {}
    with ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        for name, meta in pool.map(_certify_one, CORPUS_ENTRIES):
            spec_meta[name] = meta
            print(
                f"  PASS  {name}: bid={meta['behavior_id'][:16]}... "
                f"did={meta['deploy_id'][:16]}..."
            )
    return spec_meta


# ---------------------------------------------------------------------------
# Stage 3: Live bwrap + seccomp-bpf + qemu-riscv64 execution parity
# ---------------------------------------------------------------------------

def eval_bin_qemu(
    wrela: Path,
    bin_path: Path,
    arrays: Optional[List[List[int]]] = None,
    scalars: Optional[List[int]] = None,
    out_is_array: bool = False,
    out_words: int = 1,
) -> Any:
    cmd = [str(wrela), "eval-bin", "--bin", str(bin_path), "--mode", "pure", "--root", str(ROOT), "--json"]
    if arrays is not None:
        if len(arrays) == 1:
            cmd += ["--input", ",".join(str(x) for x in arrays[0])]
        elif len(arrays) == 2:
            cmd += [
                "--input", ",".join(str(x) for x in arrays[0]),
                "--input2", ",".join(str(x) for x in arrays[1]),
            ]
        else:
            raise ValueError(f"unsupported array count {len(arrays)}")
    if scalars:
        cmd += ["--args", ",".join(str(x) for x in scalars)]
    if out_is_array:
        cmd += ["--out-is-array", "--out-words", str(out_words)]
    proc, _ = run_cmd(cmd, cwd=ROOT)
    return json.loads(proc.stdout)["result"]


def _enc_i(imm: int, rs1: int, f3: int, rd: int, op: int) -> int:
    return ((imm & 0xFFF) << 20) | ((rs1 & 0x1F) << 15) | ((f3 & 0x7) << 12) | ((rd & 0x1F) << 7) | (op & 0x7F)


def _enc_s(imm: int, rs2: int, rs1: int, f3: int) -> int:
    u = imm & 0xFFF
    return (((u >> 5) & 0x7F) << 25) | ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | ((f3 & 0x7) << 12) | ((u & 0x1F) << 7) | 0x23


def _enc_u(imm20: int, rd: int, op: int) -> int:
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 0x1F) << 7) | (op & 0x7F)


def _enc_j(imm: int, rd: int) -> int:
    u = imm & 0x1FFFFF
    return (
        (((u >> 20) & 0x1) << 31)
        | (((u >> 1) & 0x3FF) << 21)
        | (((u >> 11) & 0x1) << 20)
        | (((u >> 12) & 0xFF) << 12)
        | ((rd & 0x1F) << 7)
        | 0x6F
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
    assert len(words) <= 1020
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

    tramp: List[int] = [_LUI(1, HARNESS_BASE >> 12), _SD(1, 0, 0x100), _SD(1, 0, 0x108)]
    for r in range(2, 32):
        tramp.append(_SD(1, r, 0x100 + 8 * r))
    tramp.extend([_ADDI(10, 0, 1), _ADDI(11, 1, 0x100), _ADDI(12, 0, 256), _ADDI(17, 0, 64), _ECALL])
    if out_words > 0:
        tramp.extend([_ADDI(10, 0, 1), _LUI(11, OUT_BASE >> 12), _ADDI(12, 0, out_words * 8), _ADDI(17, 0, 64), _ECALL])
    if effect_words > 0:
        tramp.extend([_ADDI(10, 0, 1), _LUI(11, EFFECT_BASE >> 12), _ADDI(12, 0, effect_words * 8), _ADDI(17, 0, 64), _ECALL])
    tramp.extend([_ADDI(10, 0, 0), _ADDI(17, 0, 94), _ECALL])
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
    ehdr = struct.pack("<16sHHIQQQIHHHHHH", e_ident, 2, 243, 1, ENTRY_ADDR, 64, 0, 0, 64, 56, 3, 0, 0, 0)

    def phdr(p_flags: int, p_offset: int, p_vaddr: int, p_size: int) -> bytes:
        return struct.pack("<IIQQQQQQ", 1, p_flags, p_offset, p_vaddr, p_vaddr, p_size, p_size, 0x1000)

    phdrs = (
        phdr(6, 0x1000, RAM_BASE, len(ram))
        + phdr(6, 0x11000, HARNESS_BASE, len(harness))
        + phdr(5, 0x12000, CODE_BASE, len(code))
    )
    header_page = ehdr + phdrs + b"\x00" * (0x1000 - len(ehdr) - len(phdrs))
    return header_page + bytes(ram) + bytes(harness) + bytes(code)


def build_qemu_seccomp_bpf() -> bytes:
    mach = platform.machine().lower()
    if mach in ("x86_64", "amd64"):
        audit_arch = 0xC000003E
        openat_nr = 257
        allow = [
            0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 24, 28, 35, 39, 59, 60, 61,
            63, 89, 99, 102, 104, 107, 108, 131, 158, 186, 202, 218, 228, 230, 231, 234, 262, 267,
            273, 302, 318, 334, 435,
        ]
    elif mach in ("aarch64", "arm64"):
        audit_arch = 0xC00000B7
        openat_nr = 56
        allow = [
            48, 57, 62, 63, 64, 66, 67, 78, 79, 80, 93, 94, 96, 98, 99, 101, 113, 115, 124, 131,
            132, 134, 135, 139, 160, 172, 174, 175, 176, 177, 178, 179, 214, 215, 221, 222, 226,
            233, 260, 261, 278, 293, 435,
        ]
    else:
        raise RuntimeError(f"seccomp-bpf unsupported on host arch '{mach}'")

    BPF_LD_W_ABS = 0x20
    BPF_JMP_JEQ_K = 0x15
    BPF_JMP_JSET_K = 0x45
    BPF_RET_K = 0x06
    SECCOMP_RET_KILL_PROCESS = 0x80000000
    SECCOMP_RET_ALLOW = 0x7FFF0000
    OPENAT_FORBIDDEN_WRITE_FLAGS = 0x00400643

    insns: List[bytes] = []

    def push(code: int, jt: int, jf: int, k: int) -> None:
        insns.append(struct.pack("<HBBI", code, jt, jf, k))

    push(BPF_LD_W_ABS, 0, 0, 4)
    push(BPF_JMP_JEQ_K, 1, 0, audit_arch)
    push(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS)
    push(BPF_LD_W_ABS, 0, 0, 0)
    push(BPF_JMP_JEQ_K, 0, 6, openat_nr)
    push(BPF_LD_W_ABS, 0, 0, 36)
    push(BPF_JMP_JEQ_K, 0, 3, 0)
    push(BPF_LD_W_ABS, 0, 0, 32)
    push(BPF_JMP_JSET_K, 1, 0, OPENAT_FORBIDDEN_WRITE_FLAGS)
    push(BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW)
    push(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS)
    for idx, nr in enumerate(allow):
        push(BPF_JMP_JEQ_K, len(allow) - idx, 0, nr)
    push(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS)
    push(BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW)
    return b"".join(insns)


def run_rv64_sandboxed(
    words: Sequence[int],
    init_regs: Dict[int, int],
    in_words: Sequence[int],
    *,
    out_words: int = 16,
    effect_words: int = 0,
    tmp: Path,
    bpf_bytes: bytes,
) -> Tuple[List[int], List[int], List[int]]:
    bwrap = shutil.which("bwrap")
    qemu = shutil.which("qemu-riscv64")
    prlimit = shutil.which("prlimit")
    if not bwrap or not qemu or not prlimit:
        raise RuntimeError(f"missing sandbox deps: bwrap={bwrap}, qemu={qemu}, prlimit={prlimit}")

    elf_bytes = build_elf64(words, init_regs, in_words, out_words=out_words, effect_words=effect_words)
    elf_fd, elf_path_str = tempfile.mkstemp(prefix="corpus_prog_", suffix=".elf", dir=str(tmp))
    bpf_fd_num, bpf_path_str = tempfile.mkstemp(prefix="corpus_seccomp_", suffix=".bpf", dir=str(tmp))
    try:
        with os.fdopen(elf_fd, "wb") as f:
            f.write(elf_bytes)
        os.chmod(elf_path_str, 0o700)
        os.write(bpf_fd_num, bpf_bytes)
        os.lseek(bpf_fd_num, 0, os.SEEK_SET)
        os.unlink(bpf_path_str)
        bpf_path_str = ""

        bargs: List[str] = [bwrap]
        for d in ("/usr", "/lib", "/lib64", "/bin"):
            if os.path.exists(d):
                bargs.extend(["--ro-bind", d, d])
        bargs.extend([
            "--size", "16777216",
            "--tmpfs", "/tmp",
            "--dev", "/dev",
            "--proc", "/proc",
            "--clearenv",
        ])
        for extra in {qemu, os.path.realpath(qemu), prlimit, os.path.realpath(prlimit)}:
            if not any(extra.startswith(d + "/") for d in ("/usr", "/lib", "/lib64", "/bin")):
                parent = str(Path(extra).parent)
                bargs.extend(["--ro-bind", parent, parent])
        bargs.extend([
            "--ro-bind", elf_path_str, "/tmp/prog.elf",
            "--setenv", "PATH", "/usr/bin:/bin",
            "--unshare-all",
            "--cap-drop", "ALL",
            "--hostname", "wrela-sandbox",
            "--new-session",
            "--die-with-parent",
            "--seccomp", "0",
            "--",
            prlimit, "--as=8589934592", "--fsize=16777216", "--nproc=64",
            "--",
            qemu, "-cpu", QEMU_CPU_FLAGS, "/tmp/prog.elf",
        ])
        proc = subprocess.run(bargs, stdin=bpf_fd_num, capture_output=True, timeout=30, check=False)
        if proc.returncode != 0:
            raise RuntimeError(
                f"sandboxed qemu-riscv64 failed (rc={proc.returncode}): {proc.stderr.decode(errors='replace')}"
            )
        raw = proc.stdout
        expected_len = 256 + out_words * 8 + effect_words * 8
        if len(raw) != expected_len:
            raise RuntimeError(f"unexpected stdout len {len(raw)}, expected {expected_len}")
        regs = list(struct.unpack_from("<32Q", raw, 0))
        outs = list(struct.unpack_from(f"<{out_words}Q", raw, 256)) if out_words > 0 else []
        effs = list(struct.unpack_from(f"<{effect_words}Q", raw, 256 + out_words * 8)) if effect_words > 0 else []
        return regs, outs, effs
    finally:
        os.close(bpf_fd_num)
        if os.path.exists(elf_path_str):
            os.unlink(elf_path_str)
        if bpf_path_str and os.path.exists(bpf_path_str):
            os.unlink(bpf_path_str)


def load_words(path: Path) -> List[int]:
    raw = path.read_bytes()
    assert len(raw) % 4 == 0
    return [struct.unpack_from("<I", raw, i)[0] for i in range(0, len(raw), 4)]


def oracle_rle_encode_255(bs: Sequence[int]) -> List[Tuple[int, int]]:
    if not bs:
        return []
    runs: List[Tuple[int, int]] = []
    cur, cnt = bs[0], 1
    for b in bs[1:]:
        if b == cur and cnt < 255:
            cnt += 1
        else:
            runs.append((cnt, cur))
            cur, cnt = b, 1
    runs.append((cnt, cur))
    return runs


def oracle_canonical_utf8(bs: Sequence[int]) -> Tuple[bool, int]:
    i = 0
    n = len(bs)
    scalars = 0
    while i < n:
        b0 = bs[i]
        if b0 <= 0x7F:
            i += 1
            scalars += 1
        elif 0xC2 <= b0 <= 0xDF:
            if i + 1 >= n or not (0x80 <= bs[i + 1] <= 0xBF):
                return False, 1
            i += 2
            scalars += 1
        elif 0xE0 <= b0 <= 0xEF:
            if i + 2 >= n:
                return False, 1
            b1, b2 = bs[i + 1], bs[i + 2]
            if not (0x80 <= b1 <= 0xBF and 0x80 <= b2 <= 0xBF):
                return False, 1
            if (b0 == 0xE0 and b1 < 0xA0) or (b0 == 0xED and b1 >= 0xA0):
                return False, 1
            i += 3
            scalars += 1
        elif 0xF0 <= b0 <= 0xF4:
            if i + 3 >= n:
                return False, 1
            b1, b2, b3 = bs[i + 1], bs[i + 2], bs[i + 3]
            if not (0x80 <= b1 <= 0xBF and 0x80 <= b2 <= 0xBF and 0x80 <= b3 <= 0xBF):
                return False, 1
            if (b0 == 0xF0 and b1 < 0x90) or (b0 == 0xF4 and b1 >= 0x90):
                return False, 1
            i += 4
            scalars += 1
        else:
            return False, 1
    return True, scalars


def oracle_tree_fold(arities: Sequence[int], vals: Sequence[int]) -> Tuple[bool, int]:
    need = 1
    acc = 0
    for a, v in zip(arities, vals):
        if need == 0:
            return False, 1
        need = need - 1 + a
        acc += v
    if need != 0:
        return False, 2
    return True, acc


def oracle_map_256(
    keys: Sequence[int], vals: Sequence[int], op: int, key: int, val: int
) -> Tuple[int, int, List[int], List[int]]:
    if op == 0:
        for k, v in zip(keys, vals):
            if k == key:
                return 0, v, [], []
        return 1, 0, [], []
    for idx, k in enumerate(keys):
        if k == key:
            nv = list(vals)
            nv[idx] = val
            return 0, len(keys), list(keys), nv
    if len(keys) >= 256:
        return 1, 256, [], []
    pos = 0
    while pos < len(keys) and keys[pos] < key:
        pos += 1
    return 0, len(keys) + 1, list(keys[:pos]) + [key] + list(keys[pos:]), list(vals[:pos]) + [val] + list(vals[pos:])


def run_stage3(wrela: Path, tmp: Path, jobs: int) -> Dict[str, int]:
    print("=== Stage 3: Live bwrap + seccomp-bpf + qemu-riscv64 Execution Parity (13 binaries + 2 decoders) ===")
    bpf_bytes = build_qemu_seccomp_bpf()
    counts: Dict[str, int] = {}

    # 1. rle_exact_511 + inverse decode
    rle511_cases = [
        ("empty", []),
        ("single", [42]),
        ("mixed", [5, 5, 5, 9, 2, 2, 0, 255, 255]),
        ("split_300", [7] * 300),
        ("alt_511", [i % 2 for i in range(511)]),
    ]
    enc511, dec511 = DATA_DIR / "rle_exact_511/prog.bin", DATA_DIR / "rle_exact_511/decode.bin"
    for label, bs in rle511_cases:
        exp_runs = oracle_rle_encode_255(bs)
        rc = eval_bin_qemu(wrela, enc511, [bs])
        assert rc == len(exp_runs), f"rle_exact_511 {label}"
        out = eval_bin_qemu(wrela, enc511, [bs], out_is_array=True, out_words=1 + 2 * len(exp_runs))
        assert out == [len(exp_runs)] + [x for c, v in exp_runs for x in (c, v)]
        assert eval_bin_qemu(wrela, dec511, [out]) == len(bs)
        if bs:
            assert eval_bin_qemu(wrela, dec511, [out], out_is_array=True, out_words=len(bs)) == bs
    counts["rle_exact_511"] = len(rle511_cases)
    print(f"  PASS  rle_exact_511 + decode ({len(rle511_cases)} cases)")

    # 2. rle_corrected_1024 + inverse decode
    rle1024_cases = [
        ("empty", []),
        ("alt_513", [i % 2 for i in range(513)]),
        ("alt_1024", [i % 2 for i in range(1024)]),
        ("same_1024", [9] * 1024),
        ("mixed_1024", ([3] * 260) + ([i % 7 for i in range(504)]) + ([250] * 260)),
    ]
    enc1024, dec1024 = DATA_DIR / "rle_corrected_1024/prog.bin", DATA_DIR / "rle_corrected_1024/decode.bin"
    for label, bs in rle1024_cases:
        exp_runs = oracle_rle_encode_255(bs)
        assert eval_bin_qemu(wrela, enc1024, [bs]) == len(exp_runs)
        if exp_runs:
            out = eval_bin_qemu(wrela, enc1024, [bs], out_is_array=True, out_words=len(exp_runs))
            assert out == [(c << 8) | v for c, v in exp_runs]
            assert eval_bin_qemu(wrela, dec1024, [out]) == len(bs)
            assert eval_bin_qemu(wrela, dec1024, [out], out_is_array=True, out_words=len(bs)) == bs
    counts["rle_corrected_1024"] = len(rle1024_cases)
    print(f"  PASS  rle_corrected_1024 + decode ({len(rle1024_cases)} cases)")

    # 3. bytes_filter
    bf_cases = [
        ("empty", [], 10),
        ("all_dropped", [0, 1, 5, 9], 10),
        ("all_kept", [10, 255, 10, 42], 10),
        ("stable_dups", [5, 10, 3, 10, 99, 1, 99, 10, 255, 9], 10),
        ("max_1024", [(i * 37) % 256 for i in range(1024)], 128),
    ]
    bf_bin = DATA_DIR / "bytes_filter/prog.bin"
    for _, bs, th in bf_cases:
        exp = [b for b in bs if b >= th]
        assert eval_bin_qemu(wrela, bf_bin, [bs], [th]) == len(exp)
        if exp:
            assert eval_bin_qemu(wrela, bf_bin, [bs], [th], out_is_array=True, out_words=len(exp)) == exp
    counts["bytes_filter"] = len(bf_cases)
    print(f"  PASS  bytes_filter ({len(bf_cases)} cases)")

    # 4. canonical_utf8
    utf8_cases = [
        ("empty", []), ("ascii", list(b"Wrela RV64 corpus!")),
        ("2byte_min", [0xC2, 0x80]), ("2byte_max", [0xDF, 0xBF]),
        ("3byte_e0_min", [0xE0, 0xA0, 0x80]), ("3byte_pre_surr", [0xED, 0x9F, 0xBF]),
        ("3byte_post_surr", [0xEE, 0x80, 0x80]), ("4byte_f0_min", [0xF0, 0x90, 0x80, 0x80]),
        ("4byte_f4_max", [0xF4, 0x8F, 0xBF, 0xBF]), ("mixed_valid", list("Aé€😀".encode("utf-8"))),
        ("overlong_c0", [0xC0, 0x80]), ("overlong_c1", [0xC1, 0xBF]),
        ("overlong_e0_80", [0xE0, 0x80, 0x80]), ("overlong_e0_9f", [0xE0, 0x9F, 0xBF]),
        ("overlong_f0_80", [0xF0, 0x80, 0x80, 0x80]), ("overlong_f0_8f", [0xF0, 0x8F, 0xBF, 0xBF]),
        ("surr_d800", [0xED, 0xA0, 0x80]), ("surr_dfff", [0xED, 0xBF, 0xBF]),
        ("oor_110000", [0xF4, 0x90, 0x80, 0x80]), ("oor_f5", [0xF5, 0x80, 0x80, 0x80]),
        ("oor_ff", [0xFF]), ("trunc_2", [0xC2]), ("trunc_3", [0xE2, 0x82]),
        ("trunc_4", [0xF0, 0x9F, 0x98]), ("stray_cont", [0x80]), ("extra_cont", [0xC2, 0x80, 0x80]),
    ]
    utf8_bin = DATA_DIR / "canonical_utf8/prog.bin"

    def _chk_utf8(item: Tuple[str, List[int]]) -> None:
        _, bs = item
        ok, ev = oracle_canonical_utf8(bs)
        assert eval_bin_qemu(wrela, utf8_bin, [bs], out_is_array=True, out_words=2) == [0 if ok else 1, ev]

    with ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        list(pool.map(_chk_utf8, utf8_cases))
    counts["canonical_utf8"] = len(utf8_cases)
    print(f"  PASS  canonical_utf8 ({len(utf8_cases)} cases)")

    # 5. bounded_tree_fold
    tree_cases = [
        ("empty_len0", [], []), ("leaf", [0], [42]), ("rose_3", [2, 0, 0], [10, 20, 30]),
        ("nested", [3, 0, 2, 0, 0, 1, 0], [1, 2, 3, 4, 5, 6, 7]),
        ("deep_16", [1] * 15 + [0], list(range(1, 17))), ("max_64", [1] * 63 + [0], [100] * 64),
        ("trailing", [0, 0], [1, 2]), ("truncated", [2, 0], [1, 2]), ("mid_trailing", [1, 0, 0], [1, 2, 3]),
    ]
    tree_bin = DATA_DIR / "bounded_tree_fold/prog.bin"
    for _, ar, vs in tree_cases:
        ok, ev = oracle_tree_fold(ar, vs)
        assert eval_bin_qemu(wrela, tree_bin, [ar, vs], out_is_array=True, out_words=2) == [0 if ok else 1, ev]
    counts["bounded_tree_fold"] = len(tree_cases)
    print(f"  PASS  bounded_tree_fold ({len(tree_cases)} cases)")

    # 6. map_256
    ks256 = [i * 2 for i in range(256)]
    vs256 = [i * 10 + 1 for i in range(256)]
    map_cases = [
        ("empty_miss", [], [], 0, 42, 0), ("empty_ins", [], [], 1, 42, 999),
        ("head_ins", [10, 30], [100, 300], 1, 5, 50), ("mid_ins", [10, 30], [100, 300], 1, 20, 200),
        ("tail_ins", [10, 30], [100, 300], 1, 40, 400), ("hit", [10, 20, 30], [100, 200, 300], 0, 20, 0),
        ("miss", [10, 20, 30], [100, 200, 300], 0, 25, 0), ("overwrite", [10, 20, 30], [100, 200, 300], 1, 20, 9999),
        ("full_hit", ks256, vs256, 0, 510, 0), ("full_overwrite", ks256, vs256, 1, 200, 77777),
        ("full_reject_257", ks256, vs256, 1, 999, 123),
    ]
    map_bin = DATA_DIR / "map_256/prog.bin"

    def _chk_map(item: Tuple[str, List[int], List[int], int, int, int]) -> None:
        _, ks, vs, op, key, val = item
        st, res, ek, ev = oracle_map_256(ks, vs, op, key, val)
        out = eval_bin_qemu(wrela, map_bin, [ks, vs], [op, key, val], out_is_array=True, out_words=2 + len(ek) + len(ev))
        assert out == [st, res] + ek + ev

    with ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        list(pool.map(_chk_map, map_cases))
    counts["map_256"] = len(map_cases)
    print(f"  PASS  map_256 ({len(map_cases)} cases)")

    # 7. keyed_running_sum
    krs_words = load_words(STREAMS_DIR / "bins/keyed_running_sum.bin")

    def run_krs(keys: List[int], deltas: List[int], qk: int, init_t: int) -> Tuple[int, List[int]]:
        regs, outs, _ = run_rv64_sandboxed(
            krs_words,
            {10: IN_BASE, 11: len(keys), 12: len(deltas), 13: qk, 14: init_t, 16: OUT_BASE},
            keys + deltas, out_words=max(1, len(keys)), effect_words=0, tmp=tmp, bpf_bytes=bpf_bytes,
        )
        assert regs[11] == 0
        return regs[10], outs[: len(keys)]

    assert run_krs([], [], 2, 42) == (42, [])
    assert run_krs([2, 0, 2, 1, 2, 3, 2], [10, 5, 20, 3, 7, 99, 1], 2, 100) == (138, [110, 110, 130, 130, 137, 137, 138])
    s_inc = 0
    batches = [([1, 0, 1], [10, 5, 20]), ([], []), ([2, 1, 3, 1], [100, 7, 50, 13])]
    for ks, ds in batches:
        s_inc, _ = run_krs(ks, ds, 1, s_inc)
    s_closed, _ = run_krs([k for ks, _ in batches for k in ks], [d for _, ds in batches for d in ds], 1, 0)
    assert s_inc == s_closed == 50
    counts["keyed_running_sum"] = 6
    print("  PASS  keyed_running_sum (6 cases, incremental == closed-form)")

    # 8. finite_dist_fair_bits
    fd_words = load_words(STREAMS_DIR / "bins/finite_dist_fair_bits.bin")
    hist = {0: 0, 1: 0, 2: 0}
    for (b0, b1), exp in {(0, 0): 0, (0, 1): 1, (1, 0): 2, (1, 1): 2}.items():
        regs, _, _ = run_rv64_sandboxed(
            fd_words, {10: IN_BASE, 11: b0, 12: b1, 16: OUT_BASE}, [],
            out_words=0, effect_words=0, tmp=tmp, bpf_bytes=bpf_bytes,
        )
        assert regs[11] == 0 and regs[10] == exp
        hist[regs[10]] += 1
    assert {k: Fraction(v, 4) for k, v in hist.items()} == {0: Fraction(1, 4), 1: Fraction(1, 4), 2: Fraction(1, 2)}
    counts["finite_dist_fair_bits"] = 4
    print("  PASS  finite_dist_fair_bits (4/4 exhaustive fair-bit pushforward)")

    # 9. seq_counter
    sc_words = load_words(STREAMS_DIR / "bins/seq_counter.bin")

    def run_sc(st: List[int], hi: int, delta: int = 0) -> Tuple[int, int, int, List[int], List[int]]:
        regs, outs, effs = run_rv64_sandboxed(
            sc_words, {10: IN_BASE, 11: 3, 12: hi, 13: delta, 16: OUT_BASE, 17: EFFECT_BASE},
            st, out_words=3, effect_words=3, tmp=tmp, bpf_bytes=bpf_bytes,
        )
        return regs[10], regs[11], regs[12], outs, effs

    assert run_sc([0, 10, 0], 1)[:4] == (0, 0, 0, [0, 10, 0])
    assert run_sc([0, 10, 0], 0, 7) == (0, 7, 1, [7, 10, 1], [0, 7, 1])
    assert run_sc([7, 10, 1], 0, 3) == (0, 10, 1, [10, 10, 2], [0, 10, 2])
    assert run_sc([10, 10, 2], 0, 1)[:4] == (1, 1, 0, [10, 10, 2])
    assert run_sc([0, 10, 1000000], 0, 0)[:4] == (1, 1, 0, [0, 10, 1000000])
    counts["seq_counter"] = 5
    print("  PASS  seq_counter (5 cases)")

    # 10. secret_auction (including pre-close NI and post-close losing-bid hiding)
    sa_words = load_words(STREAMS_DIR / "bins/secret_auction.bin")

    def run_sa(st: List[int], hi: int, a0: int = 0, a1: int = 0) -> Tuple[int, int, int, List[int], List[int]]:
        regs, outs, effs = run_rv64_sandboxed(
            sa_words, {10: IN_BASE, 11: 8, 12: hi, 13: a0, 14: a1, 16: OUT_BASE, 17: EFFECT_BASE},
            st, out_words=8, effect_words=3, tmp=tmp, bpf_bytes=bpf_bytes,
        )
        return regs[10], regs[11], regs[12], outs, effs

    s = [0] * 8
    assert run_sa(s, 1, 0, 100)[:4] == (1, 1, 0, s)
    st_c, rep, neff, s, effs = run_sa(s, 0)
    assert (st_c, rep, neff, s[:4], effs[:2]) == (0, 1, 1, [1, 0, 0, 0], [0, 1])
    # Pre-close NI across different secret bids
    ra = run_sa([1, 0, 0, 2, 10, 20, 30, 40], 1, 2, 100)
    rb = run_sa([1, 0, 0, 2, 8888, 7777, 6666, 5555], 1, 2, 100)
    assert (ra[0], ra[1], ra[2], ra[3][:4], ra[4][:2]) == (rb[0], rb[1], rb[2], rb[3][:4], rb[4][:2])
    # Post-close losing-bid hiding (same winner=2, bid=500; different losing bids)
    ca = run_sa([1, 0, 0, 4, 10, 20, 500, 30], 2)
    cb = run_sa([1, 0, 0, 4, 499, 1, 500, 498], 2)
    assert (ca[0], ca[1], ca[2], ca[3][:4], ca[4][:2]) == (0, 2, 1, [2, 2, 500, 4], [0, 2])
    assert (cb[0], cb[1], cb[2], cb[3][:4], cb[4][:2]) == (0, 2, 1, [2, 2, 500, 4], [0, 2])
    # Tie-break smallest index (bid0=500, bid2=500 -> winner=0)
    ct = run_sa([1, 0, 0, 4, 500, 100, 500, 200], 2)
    assert (ct[0], ct[1], ct[3][:3]) == (0, 0, [2, 0, 500])
    counts["secret_auction"] = 7
    print("  PASS  secret_auction (7 cases, pre-close NI + losing-bid hiding + tie-break)")

    # 11. search_argmin
    argmin_cases = [
        ("single", [42], 0),
        ("head_min", [1, 5, 9, 2], 0),
        ("mid_min", [9, 8, 2, 5, 7], 2),
        ("tail_min", [9, 8, 7, 1], 3),
        ("tie_earliest", [10, 3, 5, 3, 3], 1),
        ("all_equal", [7] * 16, 0),
        ("max_64", [100 - (i % 13) for i in range(64)], 12),
    ]
    argmin_bin = CORE_DIR / "bins/search_argmin.bin"
    for label, xs, exp_idx in argmin_cases:
        got = eval_bin_qemu(wrela, argmin_bin, [xs])
        assert got == exp_idx, f"search_argmin {label}: got {got} != {exp_idx}"
    counts["search_argmin"] = len(argmin_cases)
    print(f"  PASS  search_argmin ({len(argmin_cases)} cases, incl. earliest-index ties & len=64)")

    # 12. funded_ledger
    fl_words = load_words(CORE_DIR / "bins/funded_ledger.bin")

    def run_fl(st: List[int], hi: int, a0: int = 0, a1: int = 0, a2: int = 0) -> Tuple[int, int, int, List[int], List[int]]:
        regs, outs, effs = run_rv64_sandboxed(
            fl_words, {10: IN_BASE, 11: 4, 12: hi, 13: a0, 14: a1, 15: a2, 16: OUT_BASE, 17: EFFECT_BASE},
            st, out_words=4, effect_words=4, tmp=tmp, bpf_bytes=bpf_bytes,
        )
        return regs[10], regs[11], regs[12], outs, effs

    fl_s = [1000, 1000, 1000, 1000]
    st_c, rep, neff, fl_s, effs = run_fl(fl_s, 0, 0, 1, 250)
    assert (st_c, rep, neff, fl_s, effs) == (0, 250, 1, [750, 1250, 1000, 1000], [0, 0, 1, 250])
    assert sum(fl_s) == 4000
    # Self-transfer, zero-amount, overdraft rejections
    assert run_fl(fl_s, 0, 1, 1, 10)[:4] == (1, 1, 0, fl_s)
    assert run_fl(fl_s, 0, 1, 2, 0)[:4] == (1, 1, 0, fl_s)
    assert run_fl(fl_s, 0, 0, 2, 751)[:4] == (1, 1, 0, fl_s)
    # Read-only balance() preserves state
    for acct, exp_bal in enumerate(fl_s):
        assert run_fl(fl_s, 1, acct)[:4] == (0, exp_bal, 0, fl_s)
    counts["funded_ledger"] = 8
    print("  PASS  funded_ledger (8 cases, conservation + self/zero/overdraft reject + balance)")

    # 13. seats
    seats_words = load_words(CORE_DIR / "bins/seats.bin")

    def run_seats(st: List[int], hi: int, seat: int = 0) -> Tuple[int, int, int, List[int], List[int]]:
        regs, outs, effs = run_rv64_sandboxed(
            seats_words, {10: IN_BASE, 11: 3, 12: hi, 13: seat, 16: OUT_BASE, 17: EFFECT_BASE},
            st, out_words=3, effect_words=4, tmp=tmp, bpf_bytes=bpf_bytes,
        )
        return regs[10], regs[11], regs[12], outs, effs

    ss = [0, 0, 64]
    # Release on empty rejects
    assert run_seats(ss, 1, 0)[:4] == (1, 1, 0, ss)
    # Reserve 0, 1, 2
    for exp_seat in (0, 1, 2):
        st_c, rep, neff, ss, effs = run_seats(ss, 0)
        assert (st_c, rep, neff, effs) == (0, exp_seat, 1, [0, exp_seat, 0, 0])
    assert ss == [0b111, 3, 64]
    # Release seat 1, re-reserve -> smallest-free tie-break returns 1!
    st_c, rep, neff, ss, effs = run_seats(ss, 1, 1)
    assert (st_c, rep, neff, ss, effs) == (0, 1, 1, [0b101, 2, 64], [0, 1, 0, 0])
    assert run_seats(ss, 1, 1)[:4] == (1, 1, 0, ss)
    st_c, rep, neff, ss, effs = run_seats(ss, 0)
    assert (st_c, rep, neff, ss) == (0, 1, 1, [0b111, 3, 64])
    # Full bound: count=64 rejects reserve, release(63) succeeds, next reserve returns 63
    full_s = [MASK64, 64, 64]
    assert run_seats(full_s, 0)[:4] == (1, 1, 0, full_s)
    st_c, rep, neff, after_rel, _ = run_seats(full_s, 1, 63)
    assert (st_c, rep, neff, after_rel) == (0, 63, 1, [MASK64 ^ (1 << 63), 63, 64])
    st_c, rep, neff, back_full, _ = run_seats(after_rel, 0)
    assert (st_c, rep, neff, back_full) == (0, 63, 1, full_s)
    counts["seats"] = 10
    print("  PASS  seats (10 cases, smallest-free tie-break + empty/full bounds)")

    return counts


# ---------------------------------------------------------------------------
# Stage 4: Live 6/6 sandboxed admissions + refutation into fresh temp .cas/
# ---------------------------------------------------------------------------

def run_stage4(
    wrela: Path,
    wrela_admit: Path,
    spec_meta: Dict[str, Dict[str, Any]],
    tmp: Path,
    jobs: int,
) -> Dict[str, Any]:
    print("=== Stage 4: Live 6/6 Sandboxed Admissions (13) & Refutation (1) in Fresh .cas/ ===")
    cas_dir = tmp / "cas"
    cas_dir.mkdir(parents=True, exist_ok=True)

    admit_entries = [e for e in CORPUS_ENTRIES if e["status"] == "admitted"]
    refute_entries = [e for e in CORPUS_ENTRIES if e["status"] == "refuted"]

    def _admit_one(entry: Dict[str, Any]) -> Tuple[str, Dict[str, Any]]:
        name = entry["name"]
        spec_p = ROOT / entry["spec"]
        bin_p = ROOT / entry["bin"]
        cost_s = (ROOT / entry["cost"]).read_text(encoding="utf-8").strip()
        sol_p = ROOT / entry["solution"]
        rv64_words = len(bin_p.read_bytes()) // 4

        proc, elapsed_ms = run_cmd(
            [
                str(wrela),
                "admit",
                "--spec", str(spec_p),
                "--bin", str(bin_p),
                "--cost", cost_s,
                "--solution-lean", str(sol_p),
                "--cas", str(cas_dir),
                "--root", str(ROOT),
                "--json",
            ],
            cwd=ROOT,
        )
        res = json.loads(proc.stdout)
        verdict = res["verdict"]
        assert verdict["accepted"] is True, f"{name}: admission rejected: {res}"
        assert verdict["kernels_ok"] == 6 and verdict["kernels_total"] == 6, f"{name}: bad quorum: {verdict}"
        assert verdict["sandboxed"] is True, f"{name}: admission not sandboxed"
        assert res["behavior_id"] == spec_meta[name]["behavior_id"]
        assert res["deploy_id"] == spec_meta[name]["deploy_id"]
        receipt_id = res["receipt_id"]
        rec_path = cas_dir / "receipts" / f"{receipt_id}.json"
        assert rec_path.is_file(), f"{name}: missing receipt {rec_path}"
        return name, {
            "status": "admitted",
            "rv64_words": rv64_words,
            "behavior_id": res["behavior_id"],
            "deploy_id": res["deploy_id"],
            "receipt_id": receipt_id,
            "kernels_ok": verdict["kernels_ok"],
            "kernels_total": verdict["kernels_total"],
            "sandboxed": verdict["sandboxed"],
            "wall_time_ms": res["wall_time_ms"],
            "elapsed_ms": elapsed_ms,
        }

    def _refute_one(entry: Dict[str, Any]) -> Tuple[str, Dict[str, Any]]:
        name = entry["name"]
        spec_p = ROOT / entry["spec"]
        ch_p = ROOT / entry["challenge"]
        sol_p = ROOT / entry["solution"]
        meta = spec_meta[name]

        # Confirm Challenge.lean canonicalBehavior matches live wrela emit-challenge verbatim
        emit_proc, _ = run_cmd(
            [
                str(wrela),
                "emit-challenge",
                "--spec", str(spec_p),
                "--bin", str(DATA_DIR / "bytes_filter/prog.bin"),
                "--cost", (DATA_DIR / "bytes_filter/cost.txt").read_text(encoding="utf-8").strip(),
                "--root", str(ROOT),
            ],
            cwd=ROOT,
        )

        def _extract_cb(src: str) -> str:
            m = re.search(
                r"(def canonicalBehavior\s*:\s*WrelaCore\.Core\.Canonical\.CanonBehavior\s*:=\s*\n[^\n]+)",
                src,
            )
            if not m:
                raise RuntimeError("canonicalBehavior definition not found")
            return m.group(1).strip()

        assert _extract_cb(emit_proc.stdout) == _extract_cb(ch_p.read_text(encoding="utf-8")), (
            f"{name}: Challenge.lean drifted from live emit-challenge"
        )

        ref_proc, elapsed_ms = run_cmd(
            [
                str(wrela_admit),
                "refute",
                "--spec", str(spec_p),
                "--behavior-tlv", meta["behavior_tlv"],
                "--deploy-tlv", meta["deploy_tlv"],
                "--behavior-id", meta["behavior_id"],
                "--challenge-lean", str(ch_p),
                "--solution-lean", str(sol_p),
                "--cas", str(cas_dir),
                "--root", str(ROOT),
                "--json",
            ],
            cwd=ROOT,
        )
        res = json.loads(ref_proc.stdout)
        verdict = res["verdict"]
        assert verdict["accepted"] is True, f"{name}: refutation not accepted: {res}"
        assert verdict["kernels_ok"] == 6 and verdict["kernels_total"] == 6
        assert verdict["sandboxed"] is True
        receipt_id = res["receipt_id"]
        rec_path = cas_dir / "receipts" / f"{receipt_id}.json"
        head_path = cas_dir / "heads" / "refutation" / meta["behavior_id"]
        assert rec_path.is_file(), f"{name}: missing refutation receipt {rec_path}"
        assert head_path.is_file(), f"{name}: missing refutation head {head_path}"
        head_json = json.loads(head_path.read_text(encoding="utf-8"))
        head_rec_digest = head_json["record_digest"]
        assert head_rec_digest == res["record_digest"], (
            f"{name}: refutation head record_digest mismatch: {head_rec_digest} != {res['record_digest']}"
        )
        inst_rec_path = cas_dir / "objects" / head_rec_digest
        assert inst_rec_path.is_file(), f"{name}: missing refutation InstallRecord {inst_rec_path}"
        inst_rec = json.loads(inst_rec_path.read_text(encoding="utf-8"))
        assert inst_rec["target_digest"] == receipt_id, (
            f"{name}: refutation InstallRecord target_digest mismatch: {inst_rec['target_digest']} != {receipt_id}"
        )

        # Negative probe: binary admission against impossible spec MUST fail with zero CAS leak
        neg_cas = tmp / f"neg_cas_{name}"
        neg_proc, _ = run_cmd(
            [
                str(wrela),
                "admit",
                "--spec", str(spec_p),
                "--bin", str(DATA_DIR / "bytes_filter/prog.bin"),
                "--cost", (DATA_DIR / "bytes_filter/cost.txt").read_text(encoding="utf-8").strip(),
                "--solution-lean", str(sol_p),
                "--cas", str(neg_cas),
                "--root", str(ROOT),
                "--json",
            ],
            cwd=ROOT,
            expect_ok=False,
        )
        if neg_cas.exists():
            leaked = [p for p in neg_cas.rglob("*") if p.is_file()]
            assert not leaked, f"rejected impossible admission leaked CAS files: {leaked}"

        return name, {
            "status": "refuted",
            "rv64_words": 0,
            "behavior_id": meta["behavior_id"],
            "deploy_id": meta["deploy_id"],
            "refutation_receipt_id": receipt_id,
            "kernels_ok": verdict["kernels_ok"],
            "kernels_total": verdict["kernels_total"],
            "sandboxed": verdict["sandboxed"],
            "elapsed_ms": elapsed_ms,
            "binary_admission_rejected": True,
            "rejection_excerpt": (neg_proc.stderr or neg_proc.stdout).strip().splitlines()[0][:140],
        }

    results: Dict[str, Dict[str, Any]] = {}
    with ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        futs = [pool.submit(_admit_one, e) for e in admit_entries]
        futs.extend(pool.submit(_refute_one, e) for e in refute_entries)
        for fut in futs:
            name, info = fut.result()
            results[name] = info
            if info["status"] == "admitted":
                print(
                    f"  PASS  admit  {name:24s} ({info['rv64_words']:3d}w): "
                    f"6/6 sandboxed CAS receipt={info['receipt_id'][:16]}... ({info['wall_time_ms']}ms)"
                )
            else:
                print(
                    f"  PASS  refute {name:24s} (  0w): "
                    f"6/6 sandboxed CAS refutation={info['refutation_receipt_id'][:16]}... "
                    f"binary_admit=REJECTED ({info['elapsed_ms']}ms)"
                )

    # Pure-verified .cas/ layout audit
    receipts_dir = cas_dir / "receipts"
    receipt_files = sorted(receipts_dir.glob("*.json"))
    assert len(receipt_files) == len(CORPUS_ENTRIES), (
        f"expected {len(CORPUS_ENTRIES)} receipts in fresh .cas/, found {len(receipt_files)}"
    )
    for rf in receipt_files:
        rdata = json.loads(rf.read_text(encoding="utf-8"))
        body = rdata.get("canonical_body", {})
        assert body.get("sandboxed") is True and len(body.get("kernel_names", [])) == 6, (
            f"unverified receipt in fresh .cas/: {rf.name}"
        )
    print(f"  PASS  fresh .cas/ pure-verified audit ({len(receipt_files)}/14 receipts, 6/6 sandboxed)")
    return results


def build_inventory(
    stage1: Dict[str, Any],
    spec_meta: Dict[str, Dict[str, Any]],
    stage4: Dict[str, Dict[str, Any]],
) -> Dict[str, Any]:
    entries_out: List[Dict[str, Any]] = []
    for entry in CORPUS_ENTRIES:
        name = entry["name"]
        meta = spec_meta[name]
        s4 = stage4[name]
        row: Dict[str, Any] = {
            "name": name,
            "family": entry["family"],
            "kind": entry["kind"],
            "spec_path": entry["spec"],
            "source_sha256": meta["source_sha256"],
            "behavior_id": meta["behavior_id"],
            "deploy_id": meta["deploy_id"],
            "status": s4["status"],
            "actual_bounds": entry["actual_bounds"],
            "rv64_words": s4["rv64_words"],
            "kernels_ok": s4["kernels_ok"],
            "kernels_total": s4["kernels_total"],
            "sandboxed": s4["sandboxed"],
            "evidence_scope": entry["evidence_scope"],
        }
        if s4["status"] == "admitted":
            row["receipt_id"] = s4["receipt_id"]
        else:
            row["refutation_receipt_id"] = s4["refutation_receipt_id"]
            row["binary_admission_rejected"] = True
        entries_out.append(row)

    return {
        "schema": "wrela.corpus_inventory",
        "total_targets": len(entries_out),
        "admitted_count": sum(1 for e in entries_out if e["status"] == "admitted"),
        "refuted_count": sum(1 for e in entries_out if e["status"] == "refuted"),
        "lean_audit": {
            "total_declarations": stage1["total_declarations"],
            "total_theorems": stage1["total_theorems"],
            "axioms": stage1["axioms"],
            "verified_binaries": len(stage1["verified_bins"]),
        },
        "entries": entries_out,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--wrela", default=str(ROOT / "target/release/wrela"))
    ap.add_argument("--wrela-admit", default=str(ROOT / "target/release/wrela-admit"))
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--write-inventory", default=None)
    ap.add_argument("--json-out", default=None)
    args = ap.parse_args()

    wrela = Path(args.wrela).resolve()
    wrela_admit = Path(args.wrela_admit).resolve()
    if not wrela.is_file():
        raise SystemExit(f"FAIL: wrela binary not found at {wrela}")
    if not wrela_admit.is_file():
        raise SystemExit(f"FAIL: wrela-admit binary not found at {wrela_admit}")

    jobs = max(1, min(args.jobs, 16))
    t0 = time.monotonic()
    tmp = Path(tempfile.mkdtemp(prefix="wrela_corpus_distilled_"))
    try:
        stage1 = run_stage1(tmp, jobs)
        spec_meta = run_stage2(wrela, wrela_admit, tmp, jobs)
        stage3 = run_stage3(wrela, tmp, jobs)
        stage4 = run_stage4(wrela, wrela_admit, spec_meta, tmp, jobs)

        inventory = build_inventory(stage1, spec_meta, stage4)
        if args.write_inventory:
            inv_path = Path(args.write_inventory)
            inv_path.parent.mkdir(parents=True, exist_ok=True)
            inv_path.write_text(json.dumps(inventory, indent=2) + "\n", encoding="utf-8")
            print(f"Wrote corpus inventory to {inv_path}")

        if args.json_out:
            report = {
                "stage1_lean_axioms": stage1,
                "stage2_spec_certification": {
                    k: {kk: vv for kk, vv in v.items() if not kk.endswith("_tlv")}
                    for k, v in spec_meta.items()
                },
                "stage3_qemu_parity": stage3,
                "stage4_six_kernel": stage4,
                "inventory": inventory,
                "elapsed_s": round(time.monotonic() - t0, 2),
            }
            Path(args.json_out).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

        elapsed = time.monotonic() - t0
        print(
            f"OK  Canonical RV64IM corpus verified ({inventory['admitted_count']} admitted 6/6, "
            f"{inventory['refuted_count']} refuted 6/6, {stage1['total_theorems']} theorems, "
            f"{elapsed:.1f}s)"
        )
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    main()
