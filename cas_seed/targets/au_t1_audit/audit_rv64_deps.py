#!/usr/bin/env python3
"""AU-T1 Mechanical Lean & Rust Concrete RV64 Dependency Auditor.

Audits the complete Lean (`WrelaCore.TargetInterface`, `WrelaTargets.Isa.DataflowWitness`,
`WrelaCI.AuTargetNeutralTests`, `WrelaCore.Grammar`, `WrelaCore.Semantics`,
`WrelaCore.Core.HyperProbReflect`, cost tables, `WrelaCore.Constitution.Bridge`,
`WrelaCore.Constitution.Defaults`, `WrelaCore.Core.Canonical`, `WrelaCore.TargetMachine`,
`WrelaTargets.Isa.WasmTarget`, `WrelaTargets.Isa.WasmSimdTarget`,
`WrelaTargets.Isa.WasmSharedRegionsTarget`) and Rust (`tcb/wrela-admit/src/`) paths to
concrete RV64 machine facts (`Isa/Rv64.lean`, `elf.rs`, register/word constants, cost
tables, checker tools, and `core_kernel_id`).

Assigns EVERY concrete dependency a named destination from:
  - `neutral_subgraph`
  - `rv64_reference_local`
  - `wasm_target_local`
  - `bootstrap_explicit_provenance`
  - `shared_core_kernel_id_hash`
and a concrete proof obligation for `AU-T2`, `AU-T3`, or `AU-X1`.

Modes:
  --generate           Scan the live tree and write `dependency_audit.json`.
  --verify             Verify `dependency_audit.json` against the live tree AND verify
                       neutral-subgraph isolation (`TargetInterface`, `DataflowWitness`,
                       `AuTargetNeutralTests` have 0 transitive RV64 imports) while
                       honestly reporting remaining `TargetMachine`/`core_kernel_id` edges.
  --verify-lean-env    Additionally run compiled Lean `.olean` environment inspection
                       (`Lean.importModules` + `Lean.collectAxioms`) via `lake env lean`.
  --json               Emit structured JSON output.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

sys.dont_write_bytecode = True

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parents[2]
DEFAULT_AUDIT_JSON = SCRIPT_DIR / "dependency_audit.json"

ALLOWED_DESTINATIONS = frozenset(
    {
        "neutral_subgraph",
        "rv64_reference_local",
        "wasm_target_local",
        "bootstrap_explicit_provenance",
        "shared_core_kernel_id_hash",
    }
)

PERMITTED_LEAN_AXIOMS = frozenset({"propext", "Quot.sound", "Classical.choice"})

_LEAN_IMPORT_RE = re.compile(
    r"^\s*import\s+(?:(?:all|public|private|meta)\s+)*([A-Za-z][A-Za-z0-9_.]*)\s*$",
    re.MULTILINE,
)

_LEAN_BLOCK_LEX_RE = re.compile(
    r"/-|--[^\n]*|\"(?:\\.|[^\"\\])*\""
)
_LEAN_BLOCK_DELIM_RE = re.compile(r"/-|-/")
_NON_NEWLINE_RE = re.compile(r"[^\n]")

_RUST_LEX_RE = re.compile(
    r"//[^\n]*|/\*|(?<![A-Za-z0-9_])(?:[bc])?r(#*)\".*?\"\1|\"(?:\\.|[^\"\\])*\""
    r"|'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F_]+\}|.)|[^'\\\n])'",
    re.DOTALL,
)
_RUST_BLOCK_DELIM_RE = re.compile(r"/\*|\*/")

_LEAN_CONCRETE_FACT_RE = re.compile(
    r"\b("
    r"WrelaCore\.Isa\.Rv64|InstWord|MachineState|CostVec|CostBound|AxisBound|"
    r"RelocatableFrame|CODE_BASE|HALT_ADDR|RAM_END|INIT_SP|IN_BASE|OUT_BASE|"
    r"EFFECT_BASE|SCRATCH_BASE|stepN|stepWithObs|execInstr|loadWords|SeedOpst|"
    r"rvDivu64|rvRemu64|rvMulhu64|wasmCostToCoreCostVec|TotalCorrectRv64|"
    r"WithinBudgetRv64|SpecImpossibleRv64|instrCost|extInstrCost|"
    r"rv64Standard16mTarget|rv64Bulk64mTarget|Word"
    r")\b"
)

_RUST_CONCRETE_FACT_RE = re.compile(
    r"\b("
    r"elf::[A-Za-z0-9_]+|Rv64ElfProfile|MAX_PROGRAM_WORDS|MAX_INPUT_WORDS|RAM_SIZE|"
    r"STANDARD_16M_[A-Z0-9_]+|BULK_64M_[A-Z0-9_]+|CODE_BASE|HALT_ADDR|"
    r"decode_program_bytes(?:_for_limit)?|read_program_file(?:_for_limit)?|"
    r"max_program_words_for_target|is_rvv_word|is_zkr_seed_word|"
    r"RV64_COST_MODEL|RV64_OBS_MODEL|CostBound|CostVec|"
    r"TotalCorrectRv64|WithinBudgetRv64|SpecImpossibleRv64|"
    r"rv64Standard16mFrame|rv64Bulk64mFrame|rv64_target_frame_const|"
    r"rv64im(?:_standard_16m|_bulk_64m|_zbb|_zkr)?|rv64imv|rv64ima_zkr|"
    r"K1|core_kernel_identity_digest|compute_core_kernel_identity"
    r")\b"
)


def strip_lean_comments(src: str) -> str:
    out: List[str] = []
    pos = 0
    n = len(src)
    while pos < n:
        m = _LEAN_BLOCK_LEX_RE.search(src, pos)
        if m is None:
            out.append(src[pos:])
            break
        start, end = m.span()
        if start > pos:
            out.append(src[pos:start])
        tok = m.group(0)
        if tok == "/-":
            depth = 1
            cur = end
            while depth > 0:
                cm = _LEAN_BLOCK_DELIM_RE.search(src, cur)
                if cm is None:
                    out.append(_NON_NEWLINE_RE.sub(" ", src[start:]))
                    pos = n
                    break
                if cm.group(0) == "/-":
                    depth += 1
                else:
                    depth -= 1
                cur = cm.end()
            else:
                out.append(_NON_NEWLINE_RE.sub(" ", src[start:cur]))
                pos = cur
        elif tok.startswith("--"):
            out.append(" " * (end - start))
            pos = end
        else:
            out.append(tok)
            pos = end
    return "".join(out)


def strip_rust_comments(src: str) -> str:
    out: List[str] = []
    pos = 0
    n = len(src)
    while pos < n:
        m = _RUST_LEX_RE.search(src, pos)
        if m is None:
            out.append(src[pos:])
            break
        start, end = m.span()
        if start > pos:
            out.append(src[pos:start])
        tok = m.group(0)
        if tok == "/*":
            depth = 1
            cur = end
            while depth > 0:
                cm = _RUST_BLOCK_DELIM_RE.search(src, cur)
                if cm is None:
                    out.append(_NON_NEWLINE_RE.sub(" ", src[start:]))
                    pos = n
                    break
                if cm.group(0) == "/*":
                    depth += 1
                else:
                    depth -= 1
                cur = cm.end()
            else:
                out.append(_NON_NEWLINE_RE.sub(" ", src[start:cur]))
                pos = cur
        elif tok.startswith("//"):
            out.append(" " * (end - start))
            pos = end
        else:
            out.append(tok)
            pos = end
    return "".join(out)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def lean_module_name(repo_root: Path, path: Path) -> str:
    rel = path.relative_to(repo_root).as_posix()
    for prefix in ("lean/core/", "lean/targets/", "lean/ci/"):
        if rel.startswith(prefix):
            return rel[len(prefix) : -len(".lean")].replace("/", ".")
    return rel


def build_lean_import_graph(repo_root: Path) -> Tuple[Dict[str, List[str]], Dict[str, str]]:
    """Return `(module -> sorted direct imports, module -> rel_path)` across `lean/{core,targets,ci}`."""
    graph: Dict[str, List[str]] = {}
    mod_paths: Dict[str, str] = {}
    for sub in ("lean/core", "lean/targets", "lean/ci"):
        base = repo_root / sub
        if not base.is_dir():
            continue
        for p in sorted(base.rglob("*.lean")):
            mod = lean_module_name(repo_root, p)
            rel = p.relative_to(repo_root).as_posix()
            code = strip_lean_comments(p.read_text(encoding="utf-8"))
            imps = sorted({m.group(1) for m in _LEAN_IMPORT_RE.finditer(code)})
            graph[mod] = imps
            mod_paths[mod] = rel
    return graph, mod_paths


def transitive_imports(graph: Dict[str, List[str]], root: str) -> List[str]:
    seen: Set[str] = set()
    stack = list(graph.get(root, []))
    while stack:
        cur = stack.pop()
        if cur in seen:
            continue
        seen.add(cur)
        for nxt in graph.get(cur, []):
            if nxt not in seen:
                stack.append(nxt)
    return sorted(seen)


def all_paths_to(graph: Dict[str, List[str]], src: str, dst: str) -> List[str]:
    paths: List[str] = []

    def dfs(node: str, trail: List[str]) -> None:
        if node == dst and len(trail) > 1:
            paths.append(" -> ".join(trail))
            return
        for nxt in graph.get(node, []):
            if nxt in trail:
                continue
            dfs(nxt, trail + [nxt])

    dfs(src, [src])
    return sorted(paths)


def scan_lean_concrete_facts(path: Path) -> Dict[str, Any]:
    raw = path.read_text(encoding="utf-8")
    code = strip_lean_comments(raw)
    sym_counts: Dict[str, int] = {}
    first_lines: Dict[str, int] = {}
    for idx, ln in enumerate(code.splitlines(), start=1):
        for m in _LEAN_CONCRETE_FACT_RE.finditer(ln):
            sym = m.group(1)
            sym_counts[sym] = sym_counts.get(sym, 0) + 1
            if sym not in first_lines:
                first_lines[sym] = idx
    return {
        "distinct_fact_symbols": sorted(sym_counts.keys()),
        "symbol_counts": dict(sorted(sym_counts.items())),
        "first_line_by_symbol": dict(sorted(first_lines.items())),
        "total_fact_occurrences": sum(sym_counts.values()),
    }


def scan_rust_concrete_facts(path: Path) -> Dict[str, Any]:
    raw = path.read_text(encoding="utf-8")
    code = strip_rust_comments(raw)
    elf_uses = sorted(
        {
            ln.strip()
            for ln in code.splitlines()
            if re.search(r"\buse\b.*\belf\b", ln)
        }
    )
    sym_counts: Dict[str, int] = {}
    first_lines: Dict[str, int] = {}
    for idx, ln in enumerate(code.splitlines(), start=1):
        for m in _RUST_CONCRETE_FACT_RE.finditer(ln):
            sym = m.group(1)
            sym_counts[sym] = sym_counts.get(sym, 0) + 1
            if sym not in first_lines:
                first_lines[sym] = idx
    return {
        "elf_import_lines": elf_uses,
        "imports_elf_rs": len(elf_uses) > 0,
        "distinct_fact_symbols": sorted(sym_counts.keys()),
        "symbol_counts": dict(sorted(sym_counts.items())),
        "first_line_by_symbol": dict(sorted(first_lines.items())),
        "total_fact_occurrences": sum(sym_counts.values()),
    }


# Authoritative AU-T1 classification catalog assigning every Lean path, cost table,
# and Rust admission file a named destination and concrete downstream proof obligation.
LEAN_AUDIT_CATALOG: List[Dict[str, Any]] = [
    {
        "id": "lean_target_interface",
        "module": "WrelaCore.TargetInterface",
        "layer": "lean_core_neutral_subgraph",
        "destination": "neutral_subgraph",
        "status": "cut_in_au_t1",
        "owner_package": "AU-T1",
        "rationale": (
            "Zero-import pure neutral subgraph extracted in AU-T1 housing ExecOutcome, "
            "MachineSemantics, ProgramEncoding, MemoryLayout, FrameCodec, ExternalABI, "
            "ObservationModel, ResourceModel, driver-parametric TargetMachine, "
            "ProgramEntryObsInterface, and neutral obligations."
        ),
        "proof_obligation": (
            "AU-T1: mechanically verify 0 transitive imports of WrelaCore.Isa.Rv64, "
            "WrelaCore.Semantics, Constitution.Defaults, and Constitution.Bridge, and "
            "axioms subset {propext, Quot.sound, Classical.choice}."
        ),
    },
    {
        "id": "lean_dataflow_witness",
        "module": "WrelaTargets.Isa.DataflowWitness",
        "layer": "lean_targets_neutral_witness",
        "destination": "neutral_subgraph",
        "status": "cut_in_au_t1",
        "owner_package": "AU-T1",
        "rationale": (
            "Non-register combinational stream transform witness instantiated directly over "
            "WrelaCore.TargetInterface with zero registers, zero PC, zero linear instruction "
            "memory, and zero transitive RV64 import."
        ),
        "proof_obligation": (
            "AU-T1: prove deterministic framing, additive combinational costs, single-semantics "
            "observation erasure, ProgramEncoding round-trip/trailing rejection, TotalCorrectAtTarget, "
            "WithinBudgetAtTarget, NonVacuousAtTarget, and negative rejections for reordered output "
            "and inconsistent trailing/entry-mismatch loaders."
        ),
    },
    {
        "id": "lean_semantics",
        "module": "WrelaCore.Semantics",
        "layer": "lean_core_semantics",
        "destination": "neutral_subgraph",
        "status": "already_rv64_free",
        "owner_package": "AU-T1",
        "rationale": (
            "Already 0-import pure denotational semantics (`U64 := BitVec 64`, `WExpr`, `WPred`, "
            "`BudgetExpr`, `PureSpecDef`). Contains zero RV64 ISA facts."
        ),
        "proof_obligation": (
            "AU-T1/AU-X1: preserve zero-import invariant so all generic semantics remain "
            "independent of RV64 execution semantics."
        ),
    },
    {
        "id": "lean_grammar",
        "module": "WrelaCore.Grammar",
        "layer": "lean_core_grammar",
        "destination": "neutral_subgraph",
        "status": "remaining_honest_edge",
        "owner_package": "AU-X1",
        "rationale": (
            "Imports `WrelaCore.Isa.Rv64` solely for the `Word` (`BitVec 64`) alias used in "
            "`Digest`, `WTok.num`, `packDigestWord`, and `scanNumber`."
        ),
        "proof_obligation": (
            "AU-X1: replace `WrelaCore.Isa.Rv64.Word` with `BitVec 64` (or `WrelaCore.Semantics.U64`) "
            "in `WrelaCore.Grammar` and prove exact SHA-256 / token equivalence with zero RV64 import."
        ),
    },
    {
        "id": "lean_hyper_prob_reflect",
        "module": "WrelaCore.Core.HyperProbReflect",
        "layer": "lean_core_reflection",
        "destination": "rv64_reference_local",
        "status": "remaining_honest_edge",
        "owner_package": "AU-T2",
        "rationale": (
            "Mixes target-neutral `NNRat`, `FinDist`, `ConstantTimeNI`, and `ZkWitnessHiding` "
            "with concrete RV64 `stepWithObs`, `instrMemAddr`, `instrVarLatencyObs`, and "
            "`Rv64RunOutcome` in one file, forcing `BoundedValues`, `Refinement`, and `Canonical` "
            "to transitively import `WrelaCore.Isa.Rv64`."
        ),
        "proof_obligation": (
            "AU-T2/AU-X1: split generic `NNRat`/`FinDist`/coupled-run defs into the neutral subgraph "
            "while keeping `stepWithObs` and RV64 constant-time observation witnesses RV64-local, "
            "proving conservative correspondence for all existing NI/ZK theorems."
        ),
    },
    {
        "id": "lean_constitution_defaults",
        "module": "WrelaCore.Constitution.Defaults",
        "layer": "lean_core_defaults",
        "destination": "rv64_reference_local",
        "status": "remaining_honest_edge",
        "owner_package": "AU-T2",
        "rationale": (
            "Couples target-neutral `ConstitutionalDefaults` / `wrelaDefaults` / overflow-guard "
            "semantics with RV64M instruction parity theorems (`execInstr_REMU_eq_evalArith_mod`, "
            "`evalArith_div_zero_vs_rvDivu64`, `execInstr_MULHU_eq_rvMulhu64`)."
        ),
        "proof_obligation": (
            "AU-T2/AU-X1: separate target-neutral constitutional defaults from RV64M DIVU/REMU/MULHU "
            "parity lemmas so neutral specs and Wasm proofs do not import RV64 instructions."
        ),
    },
    {
        "id": "lean_constitution_bridge",
        "module": "WrelaCore.Constitution.Bridge",
        "layer": "lean_core_bridge_and_cost",
        "destination": "rv64_reference_local",
        "status": "remaining_honest_edge",
        "owner_package": "AU-T2",
        "rationale": (
            "Defines both generic `AxisBound` (rational/log/quadratic bound algebra) and concrete "
            "RV64 4-axis `CostBound`, `RelocatableFrame`, `initPureRegsAt`, `initMachineRegsAt`, "
            "and `TotalCorrectAtFrame` over `WrelaCore.Isa.Rv64`."
        ),
        "proof_obligation": (
            "AU-T2/AU-X1: hoist target-neutral `AxisBound` into the neutral subgraph, keep "
            "`RelocatableFrame` and RV64 register calling-convention proofs in RV64 reference scope, "
            "and prove exact correspondence with `WrelaCore.TargetInterface` obligations."
        ),
    },
    {
        "id": "lean_core_canonical",
        "module": "WrelaCore.Core.Canonical",
        "layer": "lean_core_canonical",
        "destination": "neutral_subgraph",
        "status": "remaining_honest_edge",
        "owner_package": "AU-X1",
        "rationale": (
            "Combines target-neutral canonical AST, TLV round-trip (`WrelaRoundtripBundle`), "
            "and declarative `toTransitionContract` / `NonVacuous` with RV64-specific "
            "`TotalCorrectRv64`, `WithinBudgetRv64`, and `SpecImpossibleRv64` (lines 1729+)."
        ),
        "proof_obligation": (
            "AU-X1: factor canonical AST/TLV/behavior semantics into an RV64-free neutral module "
            "and relocate `TotalCorrectRv64`/`WithinBudgetRv64`/`SpecImpossibleRv64` to the RV64 "
            "reference bridge with proved `↔` equivalence."
        ),
    },
    {
        "id": "lean_target_machine",
        "module": "WrelaCore.TargetMachine",
        "layer": "lean_core_target_machine",
        "destination": "rv64_reference_local",
        "status": "partially_cut_in_au_t1",
        "owner_package": "AU-T2",
        "rationale": (
            "In AU-T1, all six generic law-carrying interfaces (`MachineSemantics`, "
            "`ProgramEncoding`, `MemoryLayout`, `ExternalABI`, `ObservationModel`, `ResourceModel`), "
            "`ExecOutcome`, `HyperSafeAtTarget`, and `ProgramEntryObsInterface` were extracted to "
            "RV64-free `WrelaCore.TargetInterface`. `TargetMachine.lean` still imports RV64 and "
            "`Canonical` for G4 `TargetContractDriver`, `rv64Standard16mTarget`, `rv64Bulk64mTarget`, "
            "and `rv64_totalCorrect_iff` compatibility."
        ),
        "proof_obligation": (
            "AU-T2/AU-X1: migrate WasmTarget/WasmSimdTarget/WasmSharedRegionsTarget onto "
            "`WrelaCore.TargetInterface` + RV64-free canonical driver so Wasm targets drop "
            "`WrelaCore.TargetMachine` (leaving RV64 instances local to the RV64 reference module)."
        ),
    },
    {
        "id": "lean_rv64_isa_and_cost_table",
        "module": "WrelaCore.Isa.Rv64",
        "layer": "lean_core_isa_and_cost",
        "destination": "shared_core_kernel_id_hash",
        "status": "retained_by_contract_a",
        "owner_package": "AU-T2",
        "rationale": (
            "Single unified RV64IM+Zbb+RVV+RV64A+Zkr decoder, flat-memory semantics, and 4-axis "
            "cost table (`CostVec`, `instrCost`, `extInstrCost`). Retained in `lean/core/` and "
            "`core_kernel_id` per Contract A (no file move, no duplicated decoder)."
        ),
        "proof_obligation": (
            "AU-T2: reuse this single RV64 decoder and cost table directly in RV64 instance proofs "
            "with zero duplicated decoders and honest `core_kernel_id` attribution."
        ),
    },
    {
        "id": "lean_wasm_isa",
        "module": "WrelaTargets.Isa.Wasm",
        "layer": "lean_targets_wasm_isa",
        "destination": "wasm_target_local",
        "status": "already_rv64_free",
        "owner_package": "AU-T2",
        "rationale": (
            "Core `wasm_int` decoder, validator, semantics, and 5-axis `WasmCostVec` table "
            "already have 0 imports and 0 RV64 references."
        ),
        "proof_obligation": (
            "AU-T2: preserve 0-RV64-import invariant for `WrelaTargets.Isa.Wasm` and lift "
            "its 5-axis cost model directly into `WasmTarget` without folding into RV64 `CostVec`."
        ),
    },
    {
        "id": "lean_wasm_target",
        "module": "WrelaTargets.Isa.WasmTarget",
        "layer": "lean_targets_wasm_target",
        "destination": "wasm_target_local",
        "status": "remaining_honest_edge",
        "owner_package": "AU-T2",
        "rationale": (
            "Imports `WrelaCore.Core.Canonical` and `WrelaCore.TargetMachine` (creating 15 "
            "transitive paths to `WrelaCore.Isa.Rv64`) and explicitly folds `WasmCostVec` into "
            "`WrelaCore.Isa.Rv64.CostVec` (`wasmCostToCoreCostVec`) and `WrelaCore.Constitution.CostBound`."
        ),
        "proof_obligation": (
            "AU-T2/AU-X1: replace `wasmCostToCoreCostVec` / RV64 `CostBound` with Wasm-native "
            "5-axis `WasmCostBound` over neutral `AxisBound` and switch imports from "
            "`WrelaCore.TargetMachine` to `WrelaCore.TargetInterface`, eliminating all 15 "
            "transitive Lean paths from `WasmTarget` to `WrelaCore.Isa.Rv64`."
        ),
    },
    {
        "id": "lean_wasm_simd_target",
        "module": "WrelaTargets.Isa.WasmSimdTarget",
        "layer": "lean_targets_wasm_target",
        "destination": "wasm_target_local",
        "status": "remaining_honest_edge",
        "owner_package": "AU-T2",
        "rationale": (
            "Transitively reaches `WrelaCore.Isa.Rv64` via `WrelaCore.Core.Canonical`, "
            "`WrelaCore.TargetMachine`, and `WrelaTargets.Isa.WasmTarget`."
        ),
        "proof_obligation": (
            "AU-T2/AU-X1: repoint `WasmSimdTarget` to `WrelaCore.TargetInterface` and RV64-free "
            "canonical driver; prove 0 transitive Lean imports of `WrelaCore.Isa.Rv64`."
        ),
    },
    {
        "id": "lean_wasm_shared_regions_target",
        "module": "WrelaTargets.Isa.WasmSharedRegionsTarget",
        "layer": "lean_targets_wasm_target",
        "destination": "wasm_target_local",
        "status": "remaining_honest_edge",
        "owner_package": "AU-T2",
        "rationale": (
            "Transitively reaches `WrelaCore.Isa.Rv64` via `WrelaCore.Core.Canonical`, "
            "`WrelaCore.TargetMachine`, `WasmTarget`, and `WasmSimdTarget`."
        ),
        "proof_obligation": (
            "AU-T2/AU-X1: repoint `WasmSharedRegionsTarget` to `WrelaCore.TargetInterface` and "
            "RV64-free canonical driver; prove 0 transitive Lean imports of `WrelaCore.Isa.Rv64`."
        ),
    },
]

RUST_AUDIT_CATALOG: Dict[str, Dict[str, Any]] = {
    "tcb/wrela-admit/src/elf.rs": {
        "destination": "rv64_reference_local",
        "owner_package": "AU-T2",
        "role": "RV64IM/Zbb/RVV/Zkr raw-word decoder, ELF trampoline builder, and flat-memory profile constants (`RAM_SIZE`, `CODE_BASE`, `HALT_ADDR`, `MAX_PROGRAM_WORDS`, 16M/64M constants).",
        "proof_obligation": "AU-T2: verify exact correspondence between `elf.rs` RV64 limits/trampolines and Lean `Rv64FrameConfig` (`rv64Standard16mConfig`, `rv64Bulk64mConfig`); retained in `core_kernel_id` per Contract A.",
    },
    "tcb/wrela-admit/src/kernel_id.rs": {
        "destination": "shared_core_kernel_id_hash",
        "owner_package": "AU-X1",
        "role": "Computes `core_kernel_id` over `lean/core/**`, `tcb/wrela-admit/src/**`, `wrela/**`, and `FIXED_TCB_FILES` — hashing RV64 Lean & `elf.rs` into the common Tier 0A identity.",
        "proof_obligation": "AU-X1/AU-T3: report `core_kernel_id` shared hash boundary honestly on every receipt and verify HMAC `.olean` freshness covers `WrelaCore.TargetInterface` and every `WrelaTargets` cone.",
    },
    "tcb/wrela-admit/src/challenge.rs": {
        "destination": "bootstrap_explicit_provenance",
        "owner_package": "AU-T3",
        "role": "Imports `elf::{MAX_INPUT_WORDS, MAX_PROGRAM_WORDS}` and emits Lean challenge templates for RV64 apps, Wasm apps, adapters, Stage-2 `K1.bin` checker, and `C.bin` compiler.",
        "proof_obligation": "AU-T3/AU-X1: separate RV64 frame constants from target-neutral challenge dispatch and bind Stage-2 checker/compiler challenge templates to explicit bootstrap provenance.",
    },
    "tcb/wrela-admit/src/comparator/inspect.rs": {
        "destination": "rv64_reference_local",
        "owner_package": "AU-X1",
        "role": "Verifies exported Lean theorem statements against expected RV64 (`TotalCorrectRv64`, `WithinBudgetRv64`, `SpecImpossibleRv64`, `rv64Standard16mFrame`/`rv64Bulk64mFrame`) and Wasm challenge obligations.",
        "proof_obligation": "AU-X1: keep Wasm challenge statement checking disjoint from RV64 theorem constants and verify `WrelaCore.Isa.Rv64` is absent from Wasm application proof export cones.",
    },
    "tcb/wrela-admit/src/comparator/mod.rs": {
        "destination": "shared_core_kernel_id_hash",
        "owner_package": "AU-T3",
        "role": "Sandboxed 6-kernel Lean elaboration & checker quorum driver (`bwrap` + `seccomp-bpf`), `.olean` HMAC manifest verifier, and `CostBound` plumbing.",
        "proof_obligation": "AU-T3/AU-X1: verify authenticated `.olean` cones for both `WrelaCore` and `WrelaTargets` and preserve full 6-kernel quorum across RV64 and Wasm admissions.",
    },
    "tcb/wrela-admit/src/cas/target.rs": {
        "destination": "rv64_reference_local",
        "owner_package": "AU-T2",
        "role": "Target descriptor registry importing `elf::*` RV64 RAM/word caps and declaring `RV64_COST_MODEL`, `RV64_OBS_MODEL`, and Wasm target descriptors in one module.",
        "proof_obligation": "AU-T2/AU-X1: ensure target descriptors enforce exact per-target cost/obs/memory bounds without conflating RV64 4-axis and Wasm 5/6-axis cost models.",
    },
    "tcb/wrela-admit/src/cas/records.rs": {
        "destination": "shared_core_kernel_id_hash",
        "owner_package": "AU-T2",
        "role": "Receipt/InstallRecord schema importing `elf::{Rv64ElfProfile, is_rvv_word, is_zkr_seed_word}` and `RV64_COST_MODEL` for ISA niche classification and cost dominance.",
        "proof_obligation": "AU-T2/AU-E1: keep RV64 ISA word scanners isolated to RV64 artifact validation and prevent cross-unit comparison between RV64 and Wasm cost bounds.",
    },
    "tcb/wrela-admit/src/cas/mod.rs": {
        "destination": "bootstrap_explicit_provenance",
        "owner_package": "AU-T3",
        "role": "CAS store reader/verifier importing `elf::decode_program_bytes` for RV64 binary/K1 validation alongside target-neutral SHA-256 object and receipt chain verification.",
        "proof_obligation": "AU-T3: bind Stage-2 `K1.bin` checker verification and RV64 word decoding to explicit bootstrap provenance while keeping Wasm object verification RV64-decoder-free.",
    },
    "tcb/wrela-admit/src/cas_write.rs": {
        "destination": "bootstrap_explicit_provenance",
        "owner_package": "AU-T3",
        "role": "Atomic CAS admission writer importing `elf::decode_program_bytes` and `CostBound`/`CostVec` for RV64 app/checker admission and candidate archive updates.",
        "proof_obligation": "AU-T3/AU-E2: verify RV64 word decoding runs only for RV64 targets and record exact `(core_kernel_id, target_cone_id)` closure on every admitted root.",
    },
    "tcb/wrela-admit/src/cas/selector.rs": {
        "destination": "rv64_reference_local",
        "owner_package": "AU-T2",
        "role": "Host capability & target selector referencing RV64 target profile IDs (`rv64im*`) and `CostBound`/`CostVec` dominance checks alongside Wasm profiles.",
        "proof_obligation": "AU-T2: verify target substitution fails closed (RV64 candidate cannot be selected for Wasm target or incompatible host features).",
    },
    "tcb/wrela-admit/src/main.rs": {
        "destination": "bootstrap_explicit_provenance",
        "owner_package": "AU-T3",
        "role": "Admission CLI entry point importing `elf::{max_program_words_for_target, read_program_file*}` and dispatching RV64, Wasm, adapter, refutation, compiler, and checker admissions.",
        "proof_obligation": "AU-T3/AU-X1: isolate RV64 program-word loading to RV64 targets and explicitly record bootstrap checker receipts in consuming evidence.",
    },
    "tcb/wrela-admit/src/spec_bind.rs": {
        "destination": "neutral_subgraph",
        "owner_package": "AU-X1",
        "role": "Canonical Lean AST/expression binder for challenge verification; references `CostBound` (shared 4-axis bound struct) and target-specific contract binders.",
        "proof_obligation": "AU-X1: generalize `lean_cost_bound` binding so Wasm targets bind native Wasm cost bounds rather than RV64 4-axis `CostBound`.",
    },
    "tcb/wrela-admit/src/canon_roundtrip.rs": {
        "destination": "neutral_subgraph",
        "owner_package": "AU-X1",
        "role": "Target-neutral canonical `.wrela` source-to-TLV round-trip checker (`WRLBEH`/`WRLDEP`); zero `elf.rs` import (only a comment/reference to `TotalCorrectRv64`).",
        "proof_obligation": "AU-X1: preserve 100% target neutrality of canonical source-to-TLV round-trip verification.",
    },
    "tcb/wrela-admit/src/cas/libraries.rs": {
        "destination": "neutral_subgraph",
        "owner_package": "AU-X1",
        "role": "Curated `SpecStdlib` and `Prooflib` manifest/digest validator; zero `elf.rs` import and zero RV64 constants.",
        "proof_obligation": "AU-X1: keep stdlib and prooflib manifest verification target-neutral while tracking transitive target cones.",
    },
    "tcb/wrela-admit/src/json.rs": {
        "destination": "neutral_subgraph",
        "owner_package": "AU-X1",
        "role": "Zero-dependency strict JSON parser/serializer; zero RV64 machine facts.",
        "proof_obligation": "AU-X1: retain zero target-specific dependencies.",
    },
    "tcb/wrela-admit/src/sha256.rs": {
        "destination": "neutral_subgraph",
        "owner_package": "AU-X1",
        "role": "Zero-dependency SHA-256 / HMAC-SHA256 primitives; zero RV64 machine facts.",
        "proof_obligation": "AU-X1: retain zero target-specific dependencies.",
    },
    "tcb/wrela-admit/src/lib.rs": {
        "destination": "shared_core_kernel_id_hash",
        "owner_package": "AU-X1",
        "role": "Library root exporting `pub mod elf` alongside neutral modules (`canon_roundtrip`, `cas`, `json`, `kernel_id`, `sha256`).",
        "proof_obligation": "AU-X1: keep `comparator` private and document `elf` module as RV64-reference-local inside the shared Tier 0A crate.",
    },
}


def run_lean_env_inspection(repo_root: Path) -> Dict[str, Any]:
    """Run live Lean 4 `.olean` environment import & `Lean.collectAxioms` inspection."""
    lean_script = r"""
import Lean

open Lean

def checkModule (mod : Name) (forbidImports : List Name) (checkAxioms : Bool) : IO Unit := do
  let env ← importModules #[{ module := mod }] {} 0
  let mods := env.header.moduleNames.toList
  let hasRv64 := mods.contains `WrelaCore.Isa.Rv64
  let forbiddenFound := forbidImports.filter (fun f => mods.contains f)
  let mut badAxioms : List (Name × List Name) := []
  let mut declCount : Nat := 0
  let mut allUsedAxioms : NameSet := {}
  if checkAxioms then
    let modIdx? := env.getModuleIdx? mod
    match modIdx? with
    | none =>
      IO.println s!"ERR module_idx_missing {mod}"
      IO.Process.exit 1
    | some modIdx =>
      let modData := env.header.moduleData[modIdx.toNat]!
      let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
      let coreCtx : Core.Context := { fileName := "au_t1_audit", fileMap := FileMap.ofString "" }
      let coreState : Core.State := { env := env }
      for nm in modData.constNames do
        if !nm.isInternal then
          if let some ci := env.constants.find? nm then
            match ci with
            | .thmInfo _ =>
              declCount := declCount + 1
              let (axs, _) ← ((Lean.collectAxioms nm : CoreM (Array Name)).toIO coreCtx coreState)
              let mut illegal : List Name := []
              for ax in axs do
                allUsedAxioms := allUsedAxioms.insert ax
                if !allowed.contains ax then
                  illegal := ax :: illegal
              if !illegal.isEmpty then
                badAxioms := (nm, illegal) :: badAxioms
            | .defnInfo v =>
              declCount := declCount + 1
              if v.safety != DefinitionSafety.safe then
                badAxioms := (nm, [`non_safe_def]) :: badAxioms
              let (axs, _) ← ((Lean.collectAxioms nm : CoreM (Array Name)).toIO coreCtx coreState)
              let mut illegal : List Name := []
              for ax in axs do
                allUsedAxioms := allUsedAxioms.insert ax
                if !allowed.contains ax then
                  illegal := ax :: illegal
              if !illegal.isEmpty then
                badAxioms := (nm, illegal) :: badAxioms
            | .axiomInfo _ =>
              badAxioms := (nm, [`custom_axiom]) :: badAxioms
            | _ => pure ()
  let wrelaMods := mods.filter (fun m =>
    let s := m.toString
    s.startsWith "WrelaCore" || s.startsWith "WrelaTargets" || s.startsWith "WrelaCI")
  let usedAxList := (allUsedAxioms.toList.map Name.toString).mergeSort (· < ·)
  let wrelaStrs := (wrelaMods.map Name.toString).mergeSort (· < ·)
  let forbidStrs := (forbiddenFound.map Name.toString).mergeSort (· < ·)
  IO.println s!"MOD_RESULT {mod} rv64={hasRv64} forbidden={forbidStrs} decls={declCount} bad_axioms={badAxioms.length} axioms={usedAxList} wrela_imports={wrelaStrs}"
  if !forbiddenFound.isEmpty || !badAxioms.isEmpty then
    IO.Process.exit 1

#eval show IO Unit from do
  initSearchPath (← findSysroot)
  let neutralForbidden : List Name :=
    [`WrelaCore.Isa.Rv64, `WrelaCore.Semantics, `WrelaCore.Constitution.Defaults,
     `WrelaCore.Constitution.Bridge, `WrelaCore.Core.Canonical, `WrelaCore.TargetMachine]
  checkModule `WrelaCore.TargetInterface neutralForbidden true
  checkModule `WrelaTargets.Isa.DataflowWitness neutralForbidden true
  checkModule `WrelaCI.AuTargetNeutralTests neutralForbidden true
  checkModule `WrelaCore.TargetMachine [] false
  checkModule `WrelaTargets.Isa.WasmTarget [] false
"""
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=lean_script,
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=False,
    )
    results: Dict[str, Any] = {
        "exit_code": proc.returncode,
        "ok": proc.returncode == 0,
        "modules": {},
        "raw_stdout": proc.stdout.strip(),
        "raw_stderr": proc.stderr.strip(),
    }
    for ln in proc.stdout.splitlines():
        if not ln.startswith("MOD_RESULT "):
            continue
        m = re.match(
            r"^MOD_RESULT\s+(\S+)\s+rv64=(true|false)\s+forbidden=(\[.*?\])\s+"
            r"decls=(\d+)\s+bad_axioms=(\d+)\s+axioms=(\[.*?\])\s+wrela_imports=(\[.*\])$",
            ln.strip(),
        )
        if m:
            def _parse_list(s: str) -> List[str]:
                inner = s[1:-1].strip()
                if not inner:
                    return []
                return [x.strip() for x in inner.split(",") if x.strip()]

            results["modules"][m.group(1)] = {
                "imports_rv64": m.group(2) == "true",
                "forbidden_imports_found": _parse_list(m.group(3)),
                "audited_decls": int(m.group(4)),
                "bad_axioms_count": int(m.group(5)),
                "axioms_used": _parse_list(m.group(6)),
                "wrela_transitive_imports": _parse_list(m.group(7)),
            }
    return results


def build_audit_report(repo_root: Path) -> Dict[str, Any]:
    graph, mod_paths = build_lean_import_graph(repo_root)

    # 1. Lean module & cost-table concrete dependency audit
    lean_entries: List[Dict[str, Any]] = []
    for spec in LEAN_AUDIT_CATALOG:
        mod = spec["module"]
        rel_path = mod_paths.get(mod)
        if rel_path is None:
            raise RuntimeError(f"Expected Lean module '{mod}' missing under lean/")
        abs_path = repo_root / rel_path
        direct = graph.get(mod, [])
        trans = transitive_imports(graph, mod)
        paths_rv64 = all_paths_to(graph, mod, "WrelaCore.Isa.Rv64")
        facts = scan_lean_concrete_facts(abs_path)
        lean_entries.append(
            {
                "id": spec["id"],
                "module": mod,
                "path": rel_path,
                "sha256": sha256_file(abs_path),
                "layer": spec["layer"],
                "direct_imports": direct,
                "transitive_imports_count": len(trans),
                "transitive_imports": trans,
                "imports_rv64_transitively": (
                    mod == "WrelaCore.Isa.Rv64" or "WrelaCore.Isa.Rv64" in trans
                ),
                "imports_semantics_transitively": "WrelaCore.Semantics" in trans,
                "imports_defaults_transitively": "WrelaCore.Constitution.Defaults" in trans,
                "imports_bridge_transitively": "WrelaCore.Constitution.Bridge" in trans,
                "transitive_paths_to_rv64_count": len(paths_rv64),
                "transitive_paths_to_rv64": paths_rv64,
                "concrete_machine_facts": facts,
                "destination": spec["destination"],
                "status": spec["status"],
                "owner_package": spec["owner_package"],
                "rationale": spec["rationale"],
                "proof_obligation": spec["proof_obligation"],
            }
        )

    # 2. Rust Tier 0A (`tcb/wrela-admit/src/`) concrete dependency audit
    rust_files = sorted((repo_root / "tcb" / "wrela-admit" / "src").rglob("*.rs"))
    rust_entries: List[Dict[str, Any]] = []
    for p in rust_files:
        rel = p.relative_to(repo_root).as_posix()
        meta = RUST_AUDIT_CATALOG.get(rel)
        if meta is None:
            raise RuntimeError(
                f"Uncataloged Tier 0A Rust file '{rel}' — every Rust admission file must have a named destination"
            )
        facts = scan_rust_concrete_facts(p)
        rust_entries.append(
            {
                "path": rel,
                "sha256": sha256_file(p),
                "imports_elf_rs": facts["imports_elf_rs"],
                "elf_import_lines": facts["elf_import_lines"],
                "concrete_machine_facts": facts,
                "destination": meta["destination"],
                "owner_package": meta["owner_package"],
                "role": meta["role"],
                "proof_obligation": meta["proof_obligation"],
            }
        )

    # 3. Bootstrap checker tools & shared hash boundary inventory (Contract A Column 2 & 3)
    stage2_dir = repo_root / "cas_seed" / "stage2"
    stage2_files = (
        sorted(p.relative_to(repo_root).as_posix() for p in stage2_dir.rglob("*") if p.is_file())
        if stage2_dir.is_dir()
        else []
    )
    bootstrap_and_hash_edges = [
        {
            "id": "bootstrap_stage2_k1_c_chain",
            "category": "checker_and_compiler_tools",
            "paths": stage2_files,
            "file_count": len(stage2_files),
            "destination": "bootstrap_explicit_provenance",
            "owner_package": "AU-T3",
            "honest_status": "remaining_honest_edge",
            "rationale": (
                "Stage-2 fast checker `K1.bin` and compiler `C.bin` target RV64IM for level-0 "
                "pure specs; production Wasm admission uses the 6-kernel Lean quorum directly "
                "(not `K1.bin`), while Stage-2 bootstrap lineage remains an explicit RV64 edge."
            ),
            "proof_obligation": (
                "AU-T3: enumerate acyclic bootstrap build sequence, rebuild checker twice from "
                "an empty store, and bind checker receipt to consuming source evidence."
            ),
        },
        {
            "id": "shared_tier0a_core_kernel_id_hash",
            "category": "shared_hash_boundary",
            "paths": [
                "lean/core/WrelaCore/Isa/Rv64.lean",
                "lean/core/WrelaCore/Constitution/Bridge.lean",
                "lean/core/WrelaCore/Constitution/Defaults.lean",
                "lean/core/WrelaCore/TargetMachine.lean",
                "tcb/wrela-admit/src/elf.rs",
                "tcb/wrela-admit/src/kernel_id.rs",
            ],
            "destination": "shared_core_kernel_id_hash",
            "owner_package": "AU-X1",
            "honest_status": "retained_by_contract_a",
            "rationale": (
                "Per Design Contract A, `WrelaCore/Isa/Rv64.lean` remains in `lean/core/` and "
                "`elf.rs` remains in `tcb/wrela-admit/src/`, so both are hashed into `core_kernel_id`. "
                "Changing RV64 definitions still changes `core_kernel_id` globally until future "
                "physical extraction."
            ),
            "proof_obligation": (
                "AU-X1: report exact shared `core_kernel_id` boundary honestly alongside "
                "RV64-free Wasm application proof cone (`target_cone_id`), without hiding the edge."
            ),
        },
    ]

    # 4. Neutral subgraph verification summary
    neutral_modules = [
        "WrelaCore.TargetInterface",
        "WrelaTargets.Isa.DataflowWitness",
        "WrelaCI.AuTargetNeutralTests",
        "WrelaCore.Semantics",
        "WrelaTargets.Isa.Wasm",
    ]
    neutral_summary = {}
    for m in neutral_modules:
        tr = transitive_imports(graph, m)
        neutral_summary[m] = {
            "direct_imports": graph.get(m, []),
            "transitive_imports": tr,
            "rv64_free": "WrelaCore.Isa.Rv64" not in tr,
            "semantics_free": "WrelaCore.Semantics" not in tr,
            "defaults_free": "WrelaCore.Constitution.Defaults" not in tr,
            "bridge_free": "WrelaCore.Constitution.Bridge" not in tr,
        }

    # Count entries by destination
    dest_counts: Dict[str, int] = {d: 0 for d in sorted(ALLOWED_DESTINATIONS)}
    for item in lean_entries:
        dest_counts[item["destination"]] += 1
    for item in rust_entries:
        dest_counts[item["destination"]] += 1
    for item in bootstrap_and_hash_edges:
        dest_counts[item["destination"]] += 1

    return {
        "schema_version": "wrela.au.t1_rv64_dependency_audit.v1",
        "package_id": "AU-T1",
        "design_contract": "Design Contract A (RV64 is a reference machine, not a mandatory intermediate language)",
        "rv64_file_retained_in_core": (repo_root / "lean/core/WrelaCore/Isa/Rv64.lean").is_file(),
        "allowed_destinations": sorted(ALLOWED_DESTINATIONS),
        "summary": {
            "lean_modules_audited": len(lean_entries),
            "rust_admit_files_audited": len(rust_entries),
            "rust_files_importing_elf_rs": sorted(
                e["path"] for e in rust_entries if e["imports_elf_rs"]
            ),
            "bootstrap_and_hash_edges_audited": len(bootstrap_and_hash_edges),
            "counts_by_destination": dest_counts,
            "neutral_subgraph_verified_rv64_free": all(
                v["rv64_free"] for v in neutral_summary.values()
            ),
            "target_interface_zero_imports": len(graph.get("WrelaCore.TargetInterface", [])) == 0,
            "dataflow_witness_only_target_interface": graph.get("WrelaTargets.Isa.DataflowWitness", [])
            == ["WrelaCore.TargetInterface"],
            "remaining_lean_rv64_importers_in_core": sorted(
                m
                for m, imps in graph.items()
                if m.startswith("WrelaCore") and "WrelaCore.Isa.Rv64" in imps
            ),
            "remaining_wasm_target_paths_to_rv64": len(
                all_paths_to(graph, "WrelaTargets.Isa.WasmTarget", "WrelaCore.Isa.Rv64")
            ),
        },
        "neutral_subgraph_isolation": neutral_summary,
        "lean_dependency_audit": lean_entries,
        "rust_dependency_audit": rust_entries,
        "bootstrap_and_hash_boundary_audit": bootstrap_and_hash_edges,
    }


def verify_audit(
    repo_root: Path,
    audit_path: Path,
    *,
    verify_lean_env: bool = False,
) -> Dict[str, Any]:
    violations: List[str] = []
    live = build_audit_report(repo_root)

    # 1. Neutral subgraph isolation checks (hard AU-T1 invariants)
    for mod in ("WrelaCore.TargetInterface", "WrelaTargets.Isa.DataflowWitness", "WrelaCI.AuTargetNeutralTests"):
        info = live["neutral_subgraph_isolation"][mod]
        if not info["rv64_free"]:
            violations.append(f"{mod} transitively imports WrelaCore.Isa.Rv64: {info['transitive_imports']}")
        if not info["semantics_free"]:
            violations.append(f"{mod} transitively imports WrelaCore.Semantics: {info['transitive_imports']}")
        if not info["defaults_free"]:
            violations.append(f"{mod} transitively imports WrelaCore.Constitution.Defaults")
        if not info["bridge_free"]:
            violations.append(f"{mod} transitively imports WrelaCore.Constitution.Bridge")

    if not live["rv64_file_retained_in_core"]:
        violations.append("Contract A violation: lean/core/WrelaCore/Isa/Rv64.lean was moved or deleted")

    # 2. Validate every entry has a valid named destination & non-empty obligation
    for section_name in ("lean_dependency_audit", "rust_dependency_audit", "bootstrap_and_hash_boundary_audit"):
        for item in live[section_name]:
            dest = item.get("destination")
            if dest not in ALLOWED_DESTINATIONS:
                violations.append(f"{section_name} entry has invalid destination: {dest!r}")
            if not item.get("proof_obligation"):
                violations.append(f"{section_name} entry missing proof_obligation: {item}")
            if not item.get("owner_package"):
                violations.append(f"{section_name} entry missing owner_package: {item}")

    # 3. Verify honesty: remaining known concrete RV64 edges MUST be reported, not suppressed
    tm_entry = next(e for e in live["lean_dependency_audit"] if e["module"] == "WrelaCore.TargetMachine")
    if not tm_entry["imports_rv64_transitively"]:
        violations.append("Unexpected: TargetMachine reported as RV64-free while still hosting RV64 instances")
    if not live["summary"]["rust_files_importing_elf_rs"]:
        violations.append("Unexpected: zero Rust files importing elf.rs reported (suppressed edge)")

    # 4. Verify committed dependency_audit.json matches live tree exactly
    if not audit_path.is_file():
        violations.append(f"Missing audit report file: {audit_path}")
    else:
        recorded = json.loads(audit_path.read_text(encoding="utf-8"))
        if recorded != live:
            violations.append(
                f"Stale audit report at {audit_path}: run `python3 {Path(__file__).name} --generate` to refresh"
            )

    # 5. Live Lean compiled `.olean` environment inspection (automatic when built `.olean`s & `lake` are present, or required if `verify_lean_env=True`)
    lean_env_result: Optional[Dict[str, Any]] = None
    olean_ready = (
        shutil.which("lake") is not None
        and (repo_root / ".lake/build/lib/lean/WrelaCore/TargetInterface.olean").is_file()
        and (repo_root / ".lake/build/lib/lean/WrelaTargets/Isa/DataflowWitness.olean").is_file()
    )
    if verify_lean_env or olean_ready:
        if shutil.which("lake") is None:
            violations.append("--verify-lean-env requested but `lake` is not on PATH")
        else:
            lean_env_result = run_lean_env_inspection(repo_root)
            if not lean_env_result["ok"]:
                violations.append(
                    f"Lean environment inspection failed (rc={lean_env_result['exit_code']}): "
                    f"{lean_env_result['raw_stderr'] or lean_env_result['raw_stdout']}"
                )
            for mod in ("WrelaCore.TargetInterface", "WrelaTargets.Isa.DataflowWitness", "WrelaCI.AuTargetNeutralTests"):
                mres = lean_env_result["modules"].get(mod)
                if mres is None:
                    violations.append(f"Lean env check missing output for {mod}")
                else:
                    if mres["imports_rv64"]:
                        violations.append(f"Compiled .olean {mod} transitively imports WrelaCore.Isa.Rv64!")
                    if mres["forbidden_imports_found"]:
                        violations.append(
                            f"Compiled .olean {mod} has forbidden imports: {mres['forbidden_imports_found']}"
                        )
                    if mres["bad_axioms_count"] != 0:
                        violations.append(f"Compiled .olean {mod} uses disallowed axioms!")

    return {
        "ok": len(violations) == 0,
        "violations": violations,
        "summary": live["summary"],
        "lean_env_inspection": lean_env_result,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="AU-T1 Mechanical Lean & Rust Concrete RV64 Dependency Auditor.")
    ap.add_argument("--repo-root", type=Path, default=REPO_ROOT)
    ap.add_argument("--out", type=Path, default=DEFAULT_AUDIT_JSON)
    ap.add_argument("--generate", action="store_true", help="Generate/overwrite dependency_audit.json")
    ap.add_argument("--verify", action="store_true", help="Verify neutral subgraph isolation and audit freshness")
    ap.add_argument(
        "--verify-lean-env",
        action="store_true",
        help="Also inspect compiled Lean .olean environments (`Lean.importModules` + `Lean.collectAxioms`)",
    )
    ap.add_argument("--json", action="store_true", dest="as_json")
    args = ap.parse_args(argv)

    repo_root = args.repo_root.resolve()
    out_path = args.out.resolve()

    if args.generate:
        report = build_audit_report(repo_root)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        if args.as_json:
            print(json.dumps(report["summary"], indent=2))
        else:
            s = report["summary"]
            print(
                f"Generated {out_path.relative_to(repo_root)}: "
                f"lean={s['lean_modules_audited']} rust={s['rust_admit_files_audited']} "
                f"elf_importers={len(s['rust_files_importing_elf_rs'])} "
                f"neutral_rv64_free={s['neutral_subgraph_verified_rv64_free']} "
                f"remaining_wasm_paths_to_rv64={s['remaining_wasm_target_paths_to_rv64']}"
            )
        return 0

    if args.verify or args.verify_lean_env:
        res = verify_audit(repo_root, out_path, verify_lean_env=args.verify_lean_env)
        if args.as_json:
            print(json.dumps(res, indent=2))
        else:
            status = "PASS" if res["ok"] else "FAIL"
            s = res["summary"]
            print(
                f"audit_rv64_deps --verify: {status} | "
                f"target_interface_zero_imports={s['target_interface_zero_imports']} "
                f"dataflow_witness_rv64_free={s['neutral_subgraph_verified_rv64_free']} "
                f"remaining_core_rv64_importers={len(s['remaining_lean_rv64_importers_in_core'])} "
                f"remaining_wasm_paths_to_rv64={s['remaining_wasm_target_paths_to_rv64']} "
                f"rust_elf_importers={len(s['rust_files_importing_elf_rs'])}"
            )
            if res["lean_env_inspection"] is not None:
                for m, mi in res["lean_env_inspection"]["modules"].items():
                    print(
                        f"  LEAN_ENV {m}: rv64={mi['imports_rv64']} forbidden={mi['forbidden_imports_found']} "
                        f"decls={mi['audited_decls']} bad_axioms={mi['bad_axioms_count']} "
                        f"axioms={mi['axioms_used']}"
                    )
            for v in res["violations"]:
                print(f"  FAIL: {v}", file=sys.stderr)
        return 0 if res["ok"] else 1

    report = build_audit_report(repo_root)
    print(json.dumps(report["summary"], indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
