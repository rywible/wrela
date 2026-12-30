#!/usr/bin/env python3
"""Trusted Complexity Ledger & Budget Gate for Wrela Architectural Unification (AU-00 / Gate F0).

Measures the live G4 baseline across:
  - Tier 0A (`lean/core/`, `tcb/wrela-admit/src/`, `wrela/`, `FIXED_TCB_FILES`)
  - Every Tier 0B cone (`lean/targets/` per registered target cone from `docs/expansion/hub_handoff.json`
    plus all remaining Tier 0B domain/device/ISA modules)
  - Tier 1 (`runtime/wrela-serve-core/src/`)

Tracks:
  - Formatted Rust LOC (both non-test LOC excluding `#[cfg(test)]` items AND total `src/` LOC)
  - Lean declarations (`def`, `structure`, `inductive`, `abbrev`, `opaque`, `axiom`, `theorem`)
    via `scripts/audit_tcb_defs.py`
  - Trusted imports, public interfaces, parsers, durable formats, decision branches,
    runner states, normal & recovery state-transition table with verified covering test names,
    and peak stack/memory notes.
  - Explicit gap against target-architecture Rust LOC targets (~2-3k admission, ~1-1.4k runner)
    with a concrete containment and reduction plan.
  - Numeric per-tier ceilings and per-package allocations for all Tier 0A/0B/1-touching AU packages.

Modes:
  --generate       Measure live tree and write `docs/unification/complexity_ledger_g4.json`.
  --check          Verify current repo against baseline ceilings (plus optional `--package AU-XX`)
                   and verify that every Tier 1 state/recovery enum variant, recovery function,
                   and covering test name matches the registered transition table.
  --self-test      Exercise isolated temporary mutations verifying:
                   (a) over-budget Tier 0A Rust LOC fails with exact diagnostic
                   (b) over-budget Tier 1 Rust LOC fails with exact diagnostic
                   (c) over-budget Tier 0A Lean defs fails with exact diagnostic
                   (d) over-budget Tier 0B Lean theorems fails with exact diagnostic
                   (e) unregistered Tier 1 recovery enum variant fails with exact diagnostic
                   (f) unregistered Tier 1 recovery function (including restart_and_recover) fails
                   (g) over-budget Tier 1 recovery edge count fails with exact diagnostic
                   (h) nonexistent covering test name fails with exact diagnostic
                   (i) all 60 AU packages have valid allocations and dropped AU-E4 is rejected
"""

from __future__ import annotations

import argparse
import copy
import json
import os
import re
import shutil
import sys
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

sys.dont_write_bytecode = True

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import audit_tcb_defs  # noqa: E402
import check_tcb_boundaries as ctb  # noqa: E402
import generate_hub_handoff as ghh  # noqa: E402

DEFAULT_LEDGER_PATH = REPO_ROOT / "docs" / "unification" / "complexity_ledger_g4.json"
DEFAULT_HANDOFF_PATH = REPO_ROOT / "docs" / "expansion" / "hub_handoff.json"

DESIGN_TARGETS = {
    "tier_0a_admission_rust_non_test_loc_range": [2000, 3000],
    "tier_1_runner_rust_non_test_loc_range": [1000, 1400],
    "note": (
        "Design targets from docs/ARCHITECTURAL_UNIFICATION_PLAN.md ('Trusted complexity budget'). "
        "These are architectural targets, not assertions about G4; actual G4 measurements and the "
        "gap/reduction plan are recorded honestly below."
    ),
}

# Tracked Tier 1 state & recovery enums whose variants MUST all be registered in the transition table.
TRACKED_TIER1_STATE_ENUMS: Tuple[Tuple[str, str], ...] = (
    ("runtime/wrela-serve-core/src/checkpoint.rs", "ReplacementPhase"),
    ("runtime/wrela-serve-core/src/checkpoint.rs", "SwapCrashPoint"),
    ("runtime/wrela-serve-core/src/checkpoint.rs", "SwapRecoveryOutcome"),
    ("runtime/wrela-serve-core/src/resident.rs", "CompactionCrashPoint"),
    ("runtime/wrela-serve-core/src/resident.rs", "CompactionJournalStage"),
    ("runtime/wrela-serve-core/src/resident.rs", "CompactionRecoveryAction"),
    ("runtime/wrela-serve-core/src/lib.rs", "EventOutcome"),
    ("runtime/wrela-serve-core/src/clock.rs", "ClockStepKind"),
    ("runtime/wrela-serve-core/src/clock.rs", "TemporalOutcome"),
)

_LEAN_IMPORT_RE = re.compile(r"^\s*import\s+(?:(?:all|public|private|meta)\s+)*([A-Za-z][A-Za-z0-9_.]*)\s*$", re.M)
_RUST_USE_RE = re.compile(r"^\s*(?:pub(?:\([^)]*\))?\s+)?use\s+([^;]+);", re.M)
_RUST_PUB_ITEM_RE = re.compile(
    r"^\s*pub(?:\([^)]*\))?\s+(?:const\s+|unsafe\s+|async\s+)?(fn|struct|enum|trait|type|const|static|mod)\s+([A-Za-z_][A-Za-z0-9_]*)",
    re.M,
)
_RUST_BRANCH_RE = re.compile(r"\b(?:if|while|for)\b|=>|&&|\|\||\?")
_RUST_TEST_FN_RE = re.compile(r"#\[test\]\s*(?:#\[[^\]]*\]\s*)*(?:pub\s+)?fn\s+([A-Za-z0-9_]+)")
_RECOVERY_FN_RE = re.compile(r"^(?:recover|rollback|restart_and_recover)(?:_|$)")


def _line_offsets(raw: str) -> List[int]:
    starts = [0]
    for ln in raw.splitlines(keepends=True):
        starts.append(starts[-1] + len(ln))
    return starts


def analyze_rust_file(path: Path, repo_root: Path) -> Dict[str, Any]:
    raw = path.read_text(encoding="utf-8")
    lines = raw.splitlines()
    total_loc = len(lines)
    code_no_comments = ctb.strip_rust_comments(raw, strip_strings=False)
    items = ctb._parse_rust_items(code_no_comments)
    test_spans = [(it.start, it.end) for it in items if it.is_cfg_test]

    starts = _line_offsets(raw)
    test_line_idxs: Set[int] = set()
    for s, e in test_spans:
        for idx in range(total_loc):
            ls, le = starts[idx], starts[idx + 1]
            if ls < e and le > s:
                test_line_idxs.add(idx)

    test_loc = len(test_line_idxs)
    non_test_loc = total_loc - test_loc

    non_test_code = ctb._blank_spans(code_no_comments, test_spans)
    non_test_no_str = ctb.strip_rust_comments(ctb._blank_spans(raw, test_spans), strip_strings=True)

    uses = sorted({m.group(1).strip() for m in _RUST_USE_RE.finditer(non_test_code)})
    pub_items = [
        {"kind": m.group(1), "name": m.group(2)}
        for m in _RUST_PUB_ITEM_RE.finditer(non_test_code)
    ]
    branches = len(_RUST_BRANCH_RE.findall(non_test_no_str))
    recovery_fns = sorted(
        {
            it.name
            for it in items
            if (not it.is_cfg_test) and it.kind == "fn" and _RECOVERY_FN_RE.match(it.name)
        }
    )

    return {
        "rel_path": path.relative_to(repo_root).as_posix(),
        "bytes": len(raw.encode("utf-8")),
        "non_test_loc": non_test_loc,
        "test_loc_in_src": test_loc,
        "total_loc": total_loc,
        "decision_branches": branches,
        "pub_interface_count": len(pub_items),
        "pub_interfaces_by_kind": _count_by(pub_items, "kind"),
        "trusted_imports": uses,
        "recovery_fns": recovery_fns,
    }


def _count_by(items: Sequence[Dict[str, Any]], key: str) -> Dict[str, int]:
    out: Dict[str, int] = {}
    for it in items:
        v = str(it[key])
        out[v] = out.get(v, 0) + 1
    return dict(sorted(out.items()))


def analyze_rust_dir(repo_root: Path, rel_dir: str) -> Dict[str, Any]:
    base = repo_root / rel_dir
    files: List[Dict[str, Any]] = []
    for p in sorted(base.rglob("*.rs")):
        files.append(analyze_rust_file(p, repo_root))

    all_imports = sorted({imp for f in files for imp in f["trusted_imports"]})
    external_or_crate_imports = sorted(
        {
            imp.split("::")[0]
            for imp in all_imports
            if imp.split("::")[0] not in ("self", "super", "crate")
        }
    )
    return {
        "root": rel_dir,
        "file_count": len(files),
        "non_test_loc": sum(f["non_test_loc"] for f in files),
        "test_loc_in_src": sum(f["test_loc_in_src"] for f in files),
        "total_loc": sum(f["total_loc"] for f in files),
        "total_bytes": sum(f["bytes"] for f in files),
        "decision_branches": sum(f["decision_branches"] for f in files),
        "pub_interface_count": sum(f["pub_interface_count"] for f in files),
        "top_level_import_roots": external_or_crate_imports,
        "files": files,
    }


def analyze_lean_files(repo_root: Path, rel_paths: Sequence[str]) -> Dict[str, Any]:
    all_entries: List[Dict[str, Any]] = []
    per_file: List[Dict[str, Any]] = []
    all_imports: Set[str] = set()
    total_loc = 0
    total_bytes = 0

    for rel in sorted(set(rel_paths)):
        p = repo_root / rel
        raw = p.read_text(encoding="utf-8")
        loc = len(raw.splitlines())
        total_loc += loc
        total_bytes += len(raw.encode("utf-8"))
        entries = audit_tcb_defs.audit_lean_file(p, rel)
        all_entries.extend(entries)
        stripped = audit_tcb_defs.strip_lean_comments(raw, strip_strings=False)
        imps = sorted({m.group(1) for m in _LEAN_IMPORT_RE.finditer(stripped)})
        all_imports.update(imps)
        kinds = _count_by(entries, "kind")
        per_file.append(
            {
                "rel_path": rel,
                "loc": loc,
                "bytes": len(raw.encode("utf-8")),
                "total_decls": len(entries),
                "def_loc": sum(e["def_loc"] for e in entries),
                "counts_by_kind": kinds,
                "imports": imps,
            }
        )

    kinds_all: Dict[str, int] = {
        k: 0 for k in ("def", "structure", "inductive", "abbrev", "opaque", "axiom", "theorem")
    }
    for e in all_entries:
        kinds_all[e["kind"]] = kinds_all.get(e["kind"], 0) + 1

    non_theorem_defs = sum(
        kinds_all[k] for k in ("def", "structure", "inductive", "abbrev", "opaque", "axiom")
    )
    return {
        "file_count": len(per_file),
        "total_loc": total_loc,
        "total_bytes": total_bytes,
        "total_decls": len(all_entries),
        "non_theorem_defs": non_theorem_defs,
        "theorems": kinds_all["theorem"],
        "total_def_loc": sum(e["def_loc"] for e in all_entries),
        "counts_by_kind": kinds_all,
        "imports": sorted(all_imports),
        "files": per_file,
    }


def extract_tracked_tier1_enums(repo_root: Path) -> Dict[str, List[str]]:
    """Extract exact variant lists for all tracked Tier 1 state/recovery enums."""
    out: Dict[str, List[str]] = {}
    cache: Dict[str, str] = {}
    for rel, enum_name in TRACKED_TIER1_STATE_ENUMS:
        if rel not in cache:
            raw = (repo_root / rel).read_text(encoding="utf-8")
            code = ctb.strip_rust_comments(raw, strip_strings=False)
            items = ctb._parse_rust_items(code)
            test_spans = [(it.start, it.end) for it in items if it.is_cfg_test]
            cache[rel] = ctb._blank_spans(code, test_spans)
        code = cache[rel]
        m = re.search(rf"(?:pub(?:\([^)]*\))?\s+)?enum\s+{re.escape(enum_name)}\s*\{{", code)
        if not m:
            raise RuntimeError(f"tracked Tier 1 enum '{enum_name}' missing in {rel}")
        end = ctb._find_matching_delim(code, m.end() - 1, "{", "}", len(code))
        body = code[m.end() : end - 1]
        variants: List[str] = []
        depth = 0
        cur: List[str] = []
        for ch in body:
            if ch in "({[":
                depth += 1
                cur.append(ch)
            elif ch in ")}]":
                depth = max(0, depth - 1)
                cur.append(ch)
            elif ch == "," and depth == 0:
                seg = "".join(cur).strip()
                if seg:
                    variants.append(seg)
                cur = []
            else:
                cur.append(ch)
        seg = "".join(cur).strip()
        if seg:
            variants.append(seg)
        vnames: List[str] = []
        for v in variants:
            v2 = re.sub(r"#\[[^\]]*\]\s*", "", v).strip()
            vm = re.match(r"([A-Za-z_][A-Za-z0-9_]*)", v2)
            if vm:
                vnames.append(vm.group(1))
        out[f"{rel}::{enum_name}"] = vnames
    return out


def extract_tier1_recovery_fns(repo_root: Path) -> List[str]:
    """Return sorted `rel_path::fn_name` for every non-test `recover_*`/`rollback_*`/`restart_and_recover*` fn in Tier 1."""
    found: List[str] = []
    for p in sorted((repo_root / "runtime" / "wrela-serve-core" / "src").rglob("*.rs")):
        info = analyze_rust_file(p, repo_root)
        for fn in info["recovery_fns"]:
            found.append(f"{info['rel_path']}::{fn}")
    return sorted(found)


def discover_tier1_tests(repo_root: Path) -> Dict[str, str]:
    """Map every `#[test] fn <name>` in `runtime/wrela-serve-core/{src,tests}` to its rel path."""
    found: Dict[str, str] = {}
    base = repo_root / "runtime" / "wrela-serve-core"
    for p in sorted(base.rglob("*.rs")):
        raw = p.read_text(encoding="utf-8")
        rel = p.relative_to(repo_root).as_posix()
        for m in _RUST_TEST_FN_RE.finditer(raw):
            found[m.group(1)] = rel
    return found


def build_parsers_and_formats_inventory() -> Dict[str, Any]:
    return {
        "tier_0a_parsers": [
            {
                "id": "p0a_canon_roundtrip",
                "file": "tcb/wrela-admit/src/canon_roundtrip.rs",
                "inputs": ["canonical .wrela source", "WRLBEH\\0\\0 TLV", "WRLDEP\\0\\0 TLV"],
                "bounds": "CANON_MAX_BYTES=262144, CANON_MAX_DEPTH=64, CANON_MAX_LIST_LEN=1024",
                "fail_closed": "Rejects non-ASCII, float tokens, version!=1, trailing bytes, noncanonical unprint."
            },
            {
                "id": "p0a_json",
                "file": "tcb/wrela-admit/src/json.rs",
                "inputs": ["zero-dependency strict JSON"],
                "bounds": "Bounded recursion & UTF-8 validation",
                "fail_closed": "Rejects trailing tokens, duplicate/unknown keys at schema layer."
            },
            {
                "id": "p0a_kernel_id_imports",
                "file": "tcb/wrela-admit/src/kernel_id.rs",
                "inputs": ["Lean module header imports"],
                "bounds": "Strict ASCII identifier segments",
                "fail_closed": "Rejects guillemet-obfuscated imports, WrelaCI imports, symlinks, path traversal."
            },
            {
                "id": "p0a_cas_records_and_targets",
                "file": "tcb/wrela-admit/src/cas/{records,target,selector,libraries}.rs",
                "inputs": ["AdmissionReceipt", "InstallRecord", "ChecksummedHead", "TargetDescriptor", "ExecutionPlanDescriptor", "CandidateIndex", "SpecStdlibManifest", "ProoflibManifest"],
                "bounds": "SHA-256 content-addressed objects, zstd MAX_ZSTD_OUTPUT_BYTES=256 MiB",
                "fail_closed": "Rejects corrupted digests, invalid schema versions, missing 6/6 quorum, unsandboxed app receipts."
            },
            {
                "id": "p0a_lean_export_inspector",
                "file": "tcb/wrela-admit/src/comparator/inspect.rs",
                "inputs": ["sandboxed leanexport proof streams"],
                "bounds": "MAX_LEANEXPORT_CAPTURE_BYTES=256 MiB, DEFAULT_SANDBOX_TIMEOUT=120s",
                "fail_closed": "Rejects forbidden axioms, missing required theorems, target module mismatches."
            },
            {
                "id": "p0a_elf_raw_words",
                "file": "tcb/wrela-admit/src/elf.rs",
                "inputs": ["RV64IM 32-bit little-endian instruction words"],
                "bounds": "standard_64k<=4080B, standard_16m<=65536B, bulk_64m<=262144B",
                "fail_closed": "Rejects unaligned lengths, oversized binaries, unauthorized Zkr instructions."
            }
        ],
        "tier_0a_durable_formats": [
            {"id": "d0a_cas_objects", "path_pattern": ".cas/objects/<sha256>", "encoding": "raw binary or zstd-compressed export", "integrity": "SHA-256 content digest"},
            {"id": "d0a_cas_receipts", "path_pattern": ".cas/receipts/<receipt_id>.json", "encoding": "canonical JSON (wrela.receipt)", "integrity": "receipt_id == sha256(canonical_body)"},
            {"id": "d0a_cas_heads", "path_pattern": ".cas/heads/<slot>", "encoding": "ChecksummedHead JSON -> InstallRecord chain", "integrity": "head_sha256(wrela.cas.head, slot, record_digest) + prev_record_digest chain"},
            {"id": "d0a_cas_lock", "path_pattern": ".cas/lock", "encoding": "advisory OS lockfile", "integrity": "exclusive writer serialization"},
            {"id": "d0a_olean_hmac_manifest", "path_pattern": "$WRELA_TCB_OLEAN_CACHE_DIR/*.manifest.json", "encoding": "HMAC-SHA256 authenticated JSON manifest outside .lake/", "integrity": "HMAC over core_kernel_id + target_cone_id + .olean content hashes (never mtime)"}
        ],
        "tier_1_parsers": [
            {"id": "p1_capability_and_meta", "file": "runtime/wrela-serve-core/src/lib.rs", "inputs": ["CapabilityManifest JSON", "MachineRuntimeMeta JSON", "NDJSON event lines"], "bounds": "MAX_TCP_LINE_BYTES=64 KiB, MAX_EVENTS_LINE_BYTES=1 MiB, MAX_CONCURRENT_TCP_CONNECTIONS=16"},
            {"id": "p1_outbox_and_state", "file": "runtime/wrela-serve-core/src/outbox.rs", "inputs": ["DurableStateFile JSON", "OutboxWal JSON"], "bounds": "0600 regular files only (no symlinks)"},
            {"id": "p1_checkpoint_and_swap", "file": "runtime/wrela-serve-core/src/checkpoint.rs", "inputs": ["wrela.canonical.checkpoint", "wrela.runtime.replacement.journal", "wrela.runtime.replacement.meta"], "bounds": "Canonical sorted sets/records, SHA-256 checkpoint & secret blob digests"},
            {"id": "p1_resident_delta_and_snap", "file": "runtime/wrela-serve-core/src/resident.rs", "inputs": ["RESIDENT_SNAPSHOT_MAGIC", "RESIDENT_DELTA_WAL_MAGIC", "wrela.resident.compaction.journal"], "bounds": "MAX_RESIDENT_KV_KEYS=65536, MAX_WAL_FRAME_BYTES, HMAC/digest header tags"},
            {"id": "p1_clock_monitor", "file": "runtime/wrela-serve-core/src/clock.rs", "inputs": ["wrela.clock.monitor.snapshot"], "bounds": "DEFAULT_MAX_PENDING_DEADLINES bounded O(active_obligations)"},
            {"id": "p1_wasm_and_resident_wire", "file": "runtime/wrela-serve-core/src/{wasm_runner,resident_runner}.rs", "inputs": ["WASM_FRAME_MAGIC (0x57524631)", "RESIDENT_WIRE_MAGIC"], "bounds": "WASM_MAX_INPUT/OUTPUT_BYTES=1 MiB, DEFAULT_WASM_CALL_TIMEOUT"},
            {"id": "p1_shared_regions_report", "file": "runtime/wrela-serve-core/src/shared_regions.rs", "inputs": ["Pinned Node L3 worker report JSON"], "bounds": "SHARED_REGIONS_DEFAULT_TIMEOUT, 64 MiB shared memory cap"}
        ],
        "tier_1_durable_formats": [
            {"id": "d1_state_file", "path_pattern": "<state_file>", "mode": "0600 atomic write + fsync + dir fsync", "format": "DurableStateFile JSON"},
            {"id": "d1_outbox_wal", "path_pattern": "<state_file>.outbox.wal", "mode": "0600 atomic write + fsync + dir fsync", "format": "OutboxWal JSON (persisted BEFORE outbound dispatch)"},
            {"id": "d1_secret_state", "path_pattern": "<state_file>.secret_state", "mode": "0600 isolated file", "format": "OpaqueSecretBlob (never emitted in TCP/logs/telemetry/checkpoints)"},
            {"id": "d1_swap_journal", "path_pattern": "<state_file>.swap.{journal,meta,bak.*}", "mode": "0600 two-phase atomic journal", "format": "wrela.runtime.replacement.{journal,meta}"},
            {"id": "d1_resident_delta_wal", "path_pattern": "<state_file>.{delta.wal,compact.journal}", "mode": "0600 framed binary WAL + JSON compaction journal", "format": "RESIDENT_DELTA_WAL_MAGIC + wrela.resident.compaction.journal"},
            {"id": "d1_clock_monitor", "path_pattern": "<state_file>.clock.monitor.json", "mode": "0600 atomic write + fsync", "format": "wrela.clock.monitor.snapshot"},
            {"id": "d1_advisory_lock", "path_pattern": "<path>.lock", "mode": "O_CREAT|O_EXCL exclusive lockfile", "format": "Single-writer process guard"}
        ]
    }


def build_runner_state_transition_table() -> Dict[str, Any]:
    """Explicit Tier 1 runner state & recovery transition table mapped to actual symbols and tests."""
    states = [
        {"state_id": "S_UNINITIALIZED", "subsystem": "serve_core", "description": "Before .cas/ verification and lock acquisition."},
        {"state_id": "S_VERIFIED_READY", "subsystem": "serve_core", "description": "Verified 6/6 sandboxed binary loaded from .cas/, locks acquired, recovery completed, ready to serve."},
        {"state_id": "S_EXEC_ACCEPTED", "subsystem": "serve_core", "description": "Guest step accepted; durable state + outbox persisted; effects dispatched."},
        {"state_id": "S_EXEC_OUTBOX_PENDING", "subsystem": "serve_core", "description": "Durable state + outbox committed; outbound effect dispatch deferred/failed; pending outbox retained."},
        {"state_id": "S_EXEC_REJECTED", "subsystem": "serve_core", "description": "Guest business rejection; state unchanged, zero effects emitted, zero secret release."},
        {"state_id": "S_EXEC_CAP_DENIED", "subsystem": "serve_core", "description": "Capability allowlist denied emitted effect; staged WAL rolled back, state unchanged."},
        {"state_id": "S_SWAP_CLEAN", "subsystem": "checkpoint", "description": "No active swap.journal present."},
        {"state_id": "S_SWAP_PREPARED", "subsystem": "checkpoint", "description": "ReplacementPhase::Prepared persisted with backups before target files overwritten."},
        {"state_id": "S_SWAP_COMMITTED", "subsystem": "checkpoint", "description": "ReplacementPhase::Committed persisted after atomic state/outbox/secret/meta updates."},
        {"state_id": "S_COMPACT_CLEAN", "subsystem": "resident", "description": "No active compaction journal; serving incremental delta.wal."},
        {"state_id": "S_COMPACT_TEMP_SNAP", "subsystem": "resident", "description": "Temporary compacted snapshot written before journal creation."},
        {"state_id": "S_COMPACT_PREPARED", "subsystem": "resident", "description": "CompactionJournalStage::Prepared persisted with backups prior to snapshot swap."},
        {"state_id": "S_COMPACT_SWAPPED", "subsystem": "resident", "description": "CompactionJournalStage::SnapshotSwapped persisted after snapshot swap, before WAL reset."},
        {"state_id": "S_COMPACT_COMMITTED", "subsystem": "resident", "description": "CompactionJournalStage::Committed persisted after WAL reset, before journal cleanup."},
        {"state_id": "S_CLOCK_ACTIVE", "subsystem": "clock", "description": "DurableClockState authority_valid=true; accepting monotonic ticks & bounded obligations."},
        {"state_id": "S_CLOCK_SUSPENDED", "subsystem": "clock", "description": "Epoch changed/rebooted; authority_valid=false until explicit EpochRevalidationEvidence."},
        {"state_id": "S_CLOCK_MISSING", "subsystem": "clock", "description": "Clock port unconfigured or missing when required by ClockPolicy."},
        {"state_id": "S_CLOCK_ENV_FAULT", "subsystem": "clock", "description": "Environment broke clock assumption (regression/rollback/skew/stall); distinct from guest failure."},
        {"state_id": "S_CLOCK_VIOLATED", "subsystem": "clock", "description": "Concrete deadline violation witness under admissible environment."},
        {"state_id": "S_CLOCK_OP_FAULT", "subsystem": "clock", "description": "Operational persistence/overflow/revalidation fault."},
        {"state_id": "S_SHARED_REGIONS_ACTIVE", "subsystem": "shared_regions", "description": "Verified Level 3 shared_regions runner executing bounded generation."},
        {"state_id": "S_SHARED_REGIONS_QUARANTINED", "subsystem": "shared_regions", "description": "Runner quarantined after forced cancel / 64 MiB zero-scrub; refuses subsequent joins."},
    ]

    transitions = [
        # --- ServeCore normal & recovery edges ---
        {
            "edge_id": "T_SERVE_ACCEPT",
            "subsystem": "serve_core",
            "kind": "normal",
            "from_state": "S_VERIFIED_READY",
            "trigger": "guest step returns ok + caps allowed + outbox flushed",
            "to_state": "S_EXEC_ACCEPTED",
            "enum_binding": "runtime/wrela-serve-core/src/lib.rs::EventOutcome::Accepted",
            "fn_binding": None,
            "invariant": "Durable state and outbox.wal fsynced before dispatch; secret words scrubbed from public reply/logs.",
            "covering_tests": [
                "serve_core_standalone_binary_tcp_and_capability_denial_work_end_to_end",
                "dual_target_live_tcp_transactions_effects_and_secret_canary_isolation",
            ],
        },
        {
            "edge_id": "T_SERVE_OUTBOX_PENDING",
            "subsystem": "serve_core",
            "kind": "recovery",
            "from_state": "S_VERIFIED_READY",
            "trigger": "durable state + outbox committed; adapter/sink unavailable or crash before ACK",
            "to_state": "S_EXEC_OUTBOX_PENDING",
            "enum_binding": "runtime/wrela-serve-core/src/lib.rs::EventOutcome::CommittedOutboxPending",
            "fn_binding": None,
            "invariant": "Committed effects remain durable in outbox.wal for idempotent replay on restart or handoff.",
            "covering_tests": [
                "abrupt_process_restart_preserves_state_secrets_and_outbox_wal_for_both_targets",
                "bidirectional_rv64_wasm_checkpoint_swap_preserves_state_secrets_and_pending_outbox",
            ],
        },
        {
            "edge_id": "T_SERVE_REJECT",
            "subsystem": "serve_core",
            "kind": "normal",
            "from_state": "S_VERIFIED_READY",
            "trigger": "guest step returns business rejection",
            "to_state": "S_EXEC_REJECTED",
            "enum_binding": "runtime/wrela-serve-core/src/lib.rs::EventOutcome::Rejected",
            "fn_binding": None,
            "invariant": "State unchanged, zero effects emitted, zero secret projection released.",
            "covering_tests": [
                "serve_core_secret_isolation_zero_leak_in_tcp_outlog_and_sidecar_frame_plus_0600_restart",
                "wasm_canonical_handler_abi_dispatches_exact_arity_and_mode",
            ],
        },
        {
            "edge_id": "T_SERVE_CAP_DENIED_ROLLBACK",
            "subsystem": "serve_core",
            "kind": "recovery",
            "from_state": "S_VERIFIED_READY",
            "trigger": "emitted effect fails CapabilityManifest allowlist",
            "to_state": "S_EXEC_CAP_DENIED",
            "enum_binding": "runtime/wrela-serve-core/src/lib.rs::EventOutcome::CapabilityDenied",
            "fn_binding": "runtime/wrela-serve-core/src/lib.rs::rollback_staged_wal",
            "invariant": "Staged WAL entry rolled back before commit; zero unauthorized effect dispatched.",
            "covering_tests": [
                "serve_core_standalone_binary_tcp_and_capability_denial_work_end_to_end",
            ],
        },
        # --- Checkpoint / Replacement journal normal & recovery edges ---
        {
            "edge_id": "T_SWAP_PREPARE",
            "subsystem": "checkpoint",
            "kind": "normal",
            "from_state": "S_SWAP_CLEAN",
            "trigger": "import_checkpoint_atomic verifies 6/6 receipt + digest + monotonic (epoch,seq) and writes Prepared journal",
            "to_state": "S_SWAP_PREPARED",
            "enum_binding": "runtime/wrela-serve-core/src/checkpoint.rs::ReplacementPhase::Prepared",
            "fn_binding": None,
            "invariant": "Prior durable files backed up before any target file overwrite.",
            "covering_tests": [
                "bidirectional_rv64_wasm_checkpoint_swap_preserves_state_secrets_and_pending_outbox",
                "rollback_idempotency_journal_before_backups_and_fresh_store_abort",
            ],
        },
        {
            "edge_id": "T_SWAP_COMMIT",
            "subsystem": "checkpoint",
            "kind": "normal",
            "from_state": "S_SWAP_PREPARED",
            "trigger": "atomic state, outbox, secret (0600), clock_monitor, and swap.meta persisted",
            "to_state": "S_SWAP_COMMITTED",
            "enum_binding": "runtime/wrela-serve-core/src/checkpoint.rs::ReplacementPhase::Committed",
            "fn_binding": None,
            "invariant": "All new target durable artifacts fsynced before journal advances to Committed.",
            "covering_tests": [
                "bidirectional_rv64_wasm_checkpoint_swap_preserves_state_secrets_and_pending_outbox",
                "serve_core_binary_cli_export_and_import_checkpoint_across_targets",
            ],
        },
        {
            "edge_id": "T_SWAP_CRASH_NONE",
            "subsystem": "checkpoint",
            "kind": "normal",
            "from_state": "S_SWAP_PREPARED",
            "trigger": "SwapCrashPoint::None (uninterrupted swap completes cleanly)",
            "to_state": "S_SWAP_CLEAN",
            "enum_binding": "runtime/wrela-serve-core/src/checkpoint.rs::SwapCrashPoint::None",
            "fn_binding": None,
            "invariant": "Journal and backups cleaned after Committed fsync.",
            "covering_tests": [
                "bidirectional_rv64_wasm_checkpoint_swap_preserves_state_secrets_and_pending_outbox",
            ],
        },
        {
            "edge_id": "T_SWAP_CRASH_AFTER_JOURNAL",
            "subsystem": "checkpoint",
            "kind": "recovery",
            "from_state": "S_SWAP_PREPARED",
            "trigger": "SwapCrashPoint::AfterJournalPrepared -> restart",
            "to_state": "S_SWAP_CLEAN",
            "enum_binding": "runtime/wrela-serve-core/src/checkpoint.rs::SwapCrashPoint::AfterJournalPrepared",
            "fn_binding": "runtime/wrela-serve-core/src/checkpoint.rs::recover_interrupted_replacement",
            "invariant": "Interrupted swap rolls back cleanly to exact prior consistent snapshot.",
            "covering_tests": [
                "checkpoint_fail_closed_rejections_and_interrupted_swap_recovery",
                "rollback_idempotency_journal_before_backups_and_fresh_store_abort",
            ],
        },
        {
            "edge_id": "T_SWAP_CRASH_AFTER_STATE_BEFORE_OUTBOX",
            "subsystem": "checkpoint",
            "kind": "recovery",
            "from_state": "S_SWAP_PREPARED",
            "trigger": "SwapCrashPoint::AfterStateBeforeOutbox -> restart",
            "to_state": "S_SWAP_CLEAN",
            "enum_binding": "runtime/wrela-serve-core/src/checkpoint.rs::SwapCrashPoint::AfterStateBeforeOutbox",
            "fn_binding": "runtime/wrela-serve-core/src/checkpoint.rs::recover_interrupted_replacement_locked",
            "invariant": "Partial target overwrite reverted from backups; zero lost or duplicated pending effects.",
            "covering_tests": [
                "checkpoint_fail_closed_rejections_and_interrupted_swap_recovery",
            ],
        },
        {
            "edge_id": "T_SWAP_RECOVER_CLEAN",
            "subsystem": "checkpoint",
            "kind": "recovery",
            "from_state": "S_SWAP_CLEAN",
            "trigger": "recover_interrupted_replacement with no journal present",
            "to_state": "S_SWAP_CLEAN",
            "enum_binding": "runtime/wrela-serve-core/src/checkpoint.rs::SwapRecoveryOutcome::Clean",
            "fn_binding": "runtime/wrela-serve-core/src/checkpoint.rs::recover_interrupted_replacement",
            "invariant": "Idempotent no-op when no interrupted swap exists.",
            "covering_tests": [
                "checkpoint_fail_closed_rejections_and_interrupted_swap_recovery",
                "rollback_idempotency_journal_before_backups_and_fresh_store_abort",
            ],
        },
        {
            "edge_id": "T_SWAP_RECOVER_ROLLBACK",
            "subsystem": "checkpoint",
            "kind": "recovery",
            "from_state": "S_SWAP_PREPARED",
            "trigger": "recover_interrupted_replacement encounters Prepared journal",
            "to_state": "S_SWAP_CLEAN",
            "enum_binding": "runtime/wrela-serve-core/src/checkpoint.rs::SwapRecoveryOutcome::RolledBackInterruptedSwap",
            "fn_binding": "runtime/wrela-serve-core/src/checkpoint.rs::recover_interrupted_replacement_locked",
            "invariant": "Restores exact prior (state, outbox, secret, meta, clock_monitor) or removes fresh partial artifacts.",
            "covering_tests": [
                "checkpoint_fail_closed_rejections_and_interrupted_swap_recovery",
                "rollback_idempotency_journal_before_backups_and_fresh_store_abort",
            ],
        },
        {
            "edge_id": "T_SWAP_RECOVER_FINALIZE",
            "subsystem": "checkpoint",
            "kind": "recovery",
            "from_state": "S_SWAP_COMMITTED",
            "trigger": "recover_interrupted_replacement encounters Committed journal",
            "to_state": "S_SWAP_CLEAN",
            "enum_binding": "runtime/wrela-serve-core/src/checkpoint.rs::SwapRecoveryOutcome::FinalizedCommittedSwap",
            "fn_binding": "runtime/wrela-serve-core/src/checkpoint.rs::recover_interrupted_replacement_locked",
            "invariant": "Removes stale backups and journal without rolling back committed new epoch.",
            "covering_tests": [
                "checkpoint_fail_closed_rejections_and_interrupted_swap_recovery",
            ],
        },
        # --- Resident delta compaction normal & recovery edges ---
        {
            "edge_id": "T_COMPACT_PREPARE",
            "subsystem": "resident",
            "kind": "normal",
            "from_state": "S_COMPACT_TEMP_SNAP",
            "trigger": "compact_with_crash_point persists Prepared compaction journal",
            "to_state": "S_COMPACT_PREPARED",
            "enum_binding": "runtime/wrela-serve-core/src/resident.rs::CompactionJournalStage::Prepared",
            "fn_binding": None,
            "invariant": "Temp snapshot fsynced and prior snapshot/WAL backed up before swap.",
            "covering_tests": [
                "interrupted_compaction_crash_recovery_every_boundary_idempotent",
            ],
        },
        {
            "edge_id": "T_COMPACT_SWAP",
            "subsystem": "resident",
            "kind": "normal",
            "from_state": "S_COMPACT_PREPARED",
            "trigger": "new base snapshot atomically renamed in place before WAL reset",
            "to_state": "S_COMPACT_SWAPPED",
            "enum_binding": "runtime/wrela-serve-core/src/resident.rs::CompactionJournalStage::SnapshotSwapped",
            "fn_binding": None,
            "invariant": "New snapshot digest verified before advancing stage to SnapshotSwapped.",
            "covering_tests": [
                "interrupted_compaction_crash_recovery_every_boundary_idempotent",
            ],
        },
        {
            "edge_id": "T_COMPACT_COMMIT",
            "subsystem": "resident",
            "kind": "normal",
            "from_state": "S_COMPACT_SWAPPED",
            "trigger": "delta.wal truncated/reset to new base_seq",
            "to_state": "S_COMPACT_COMMITTED",
            "enum_binding": "runtime/wrela-serve-core/src/resident.rs::CompactionJournalStage::Committed",
            "fn_binding": None,
            "invariant": "Journal advances to Committed only after WAL reset + dir fsync.",
            "covering_tests": [
                "interrupted_compaction_crash_recovery_every_boundary_idempotent",
            ],
        },
        {
            "edge_id": "T_COMPACT_CRASH_NONE",
            "subsystem": "resident",
            "kind": "normal",
            "from_state": "S_COMPACT_CLEAN",
            "trigger": "CompactionCrashPoint::None (normal compaction completes)",
            "to_state": "S_COMPACT_CLEAN",
            "enum_binding": "runtime/wrela-serve-core/src/resident.rs::CompactionCrashPoint::None",
            "fn_binding": None,
            "invariant": "Compacted snapshot replaces prior base + delta WAL with exact state equivalence.",
            "covering_tests": [
                "interrupted_compaction_crash_recovery_every_boundary_idempotent",
                "live_full_copy_vs_resident_incremental_parity_and_metrics_both_targets",
            ],
        },
        {
            "edge_id": "T_COMPACT_CRASH_AFTER_TEMP",
            "subsystem": "resident",
            "kind": "recovery",
            "from_state": "S_COMPACT_TEMP_SNAP",
            "trigger": "CompactionCrashPoint::AfterTempSnapshot -> restart",
            "to_state": "S_COMPACT_CLEAN",
            "enum_binding": "runtime/wrela-serve-core/src/resident.rs::CompactionCrashPoint::AfterTempSnapshot",
            "fn_binding": "runtime/wrela-serve-core/src/resident.rs::recover_compaction_locked",
            "invariant": "Orphan .compact.snap.tmp deleted without touching base snapshot or WAL.",
            "covering_tests": [
                "interrupted_compaction_crash_recovery_every_boundary_idempotent",
            ],
        },
        {
            "edge_id": "T_COMPACT_CRASH_AFTER_JOURNAL",
            "subsystem": "resident",
            "kind": "recovery",
            "from_state": "S_COMPACT_PREPARED",
            "trigger": "CompactionCrashPoint::AfterJournalBeforeSwap -> restart",
            "to_state": "S_COMPACT_CLEAN",
            "enum_binding": "runtime/wrela-serve-core/src/resident.rs::CompactionCrashPoint::AfterJournalBeforeSwap",
            "fn_binding": "runtime/wrela-serve-core/src/resident.rs::recover_compaction_locked",
            "invariant": "Rolls back Prepared compaction and preserves prior base_seq + WAL deltas.",
            "covering_tests": [
                "interrupted_compaction_crash_recovery_every_boundary_idempotent",
            ],
        },
        {
            "edge_id": "T_COMPACT_CRASH_AFTER_SWAP",
            "subsystem": "resident",
            "kind": "recovery",
            "from_state": "S_COMPACT_SWAPPED",
            "trigger": "CompactionCrashPoint::AfterSnapshotSwapBeforeWalReset -> restart",
            "to_state": "S_COMPACT_CLEAN",
            "enum_binding": "runtime/wrela-serve-core/src/resident.rs::CompactionCrashPoint::AfterSnapshotSwapBeforeWalReset",
            "fn_binding": "runtime/wrela-serve-core/src/resident.rs::recover_resident_store",
            "invariant": "Rolls forward swapped snapshot and resets WAL cleanly with zero duplicate replay.",
            "covering_tests": [
                "interrupted_compaction_crash_recovery_every_boundary_idempotent",
                "regression_recover_resident_store_preserves_compaction_action_and_polish_invariants",
            ],
        },
        {
            "edge_id": "T_COMPACT_REC_CLEAN",
            "subsystem": "resident",
            "kind": "recovery",
            "from_state": "S_COMPACT_CLEAN",
            "trigger": "recover_resident_store with clean store",
            "to_state": "S_COMPACT_CLEAN",
            "enum_binding": "runtime/wrela-serve-core/src/resident.rs::CompactionRecoveryAction::Clean",
            "fn_binding": "runtime/wrela-serve-core/src/resident.rs::recover_resident_store",
            "invariant": "Verified snapshot + WAL scan returns Clean.",
            "covering_tests": [
                "interrupted_compaction_crash_recovery_every_boundary_idempotent",
                "regression_recover_resident_store_preserves_compaction_action_and_polish_invariants",
            ],
        },
        {
            "edge_id": "T_COMPACT_REC_ORPHAN_TMP",
            "subsystem": "resident",
            "kind": "recovery",
            "from_state": "S_COMPACT_TEMP_SNAP",
            "trigger": "recover_compaction_locked cleans orphan temp snapshot",
            "to_state": "S_COMPACT_CLEAN",
            "enum_binding": "runtime/wrela-serve-core/src/resident.rs::CompactionRecoveryAction::RemovedOrphanTempSnapshot",
            "fn_binding": "runtime/wrela-serve-core/src/resident.rs::recover_compaction_locked",
            "invariant": "Temp file unlinked; base + WAL intact.",
            "covering_tests": [
                "interrupted_compaction_crash_recovery_every_boundary_idempotent",
            ],
        },
        {
            "edge_id": "T_COMPACT_REC_ROLLBACK_PREPARED",
            "subsystem": "resident",
            "kind": "recovery",
            "from_state": "S_COMPACT_PREPARED",
            "trigger": "recover_compaction_locked rolls back Prepared stage",
            "to_state": "S_COMPACT_CLEAN",
            "enum_binding": "runtime/wrela-serve-core/src/resident.rs::CompactionRecoveryAction::RolledBackPreparedCompaction",
            "fn_binding": "runtime/wrela-serve-core/src/resident.rs::recover_compaction_locked",
            "invariant": "Restores old_base_seq and prior WAL idempotently across repeated restarts.",
            "covering_tests": [
                "interrupted_compaction_crash_recovery_every_boundary_idempotent",
            ],
        },
        {
            "edge_id": "T_COMPACT_REC_ROLLFORWARD_SWAPPED",
            "subsystem": "resident",
            "kind": "recovery",
            "from_state": "S_COMPACT_SWAPPED",
            "trigger": "recover_compaction_locked rolls forward SnapshotSwapped stage",
            "to_state": "S_COMPACT_CLEAN",
            "enum_binding": "runtime/wrela-serve-core/src/resident.rs::CompactionRecoveryAction::RolledForwardSwappedCompaction",
            "fn_binding": "runtime/wrela-serve-core/src/resident.rs::recover_compaction_locked",
            "invariant": "Completes WAL reset and cleanup against verified new_snapshot_sha256.",
            "covering_tests": [
                "interrupted_compaction_crash_recovery_every_boundary_idempotent",
                "regression_recover_resident_store_preserves_compaction_action_and_polish_invariants",
            ],
        },
        {
            "edge_id": "T_COMPACT_REC_FINALIZE_COMMITTED",
            "subsystem": "resident",
            "kind": "recovery",
            "from_state": "S_COMPACT_COMMITTED",
            "trigger": "recover_compaction_locked finalizes Committed stage",
            "to_state": "S_COMPACT_CLEAN",
            "enum_binding": "runtime/wrela-serve-core/src/resident.rs::CompactionRecoveryAction::FinalizedCommittedCompaction",
            "fn_binding": "runtime/wrela-serve-core/src/resident.rs::recover_compaction_locked",
            "invariant": "Deletes stale backups and compaction journal cleanly.",
            "covering_tests": [
                "interrupted_compaction_crash_recovery_every_boundary_idempotent",
            ],
        },
        {
            "edge_id": "T_RESIDENT_RESTART_AND_RECOVER",
            "subsystem": "resident",
            "kind": "recovery",
            "from_state": "S_COMPACT_CLEAN",
            "trigger": "abrupt guest crash or process restart invokes explicit restart_and_recover() to reopen store, replay WAL, and rehydrate guest",
            "to_state": "S_COMPACT_CLEAN",
            "enum_binding": None,
            "fn_binding": "runtime/wrela-serve-core/src/resident_runner.rs::restart_and_recover",
            "invariant": "Kills crashed guest, recovers snapshot + delta WAL + pending outbox idempotently, re-establishes canonical state and 0600 secret canary; refuses silent unhydrated respawn.",
            "covering_tests": [
                "live_restart_before_after_durable_cuts_and_outbox_idempotency_both_targets",
                "regression_no_silent_unhydrated_respawn_and_kill_on_append_failure",
                "live_full_copy_vs_resident_incremental_parity_and_metrics_both_targets",
            ],
        },
        # --- Clock & TemporalMonitor normal & fault/recovery edges ---
        {
            "edge_id": "T_CLOCK_STALLED",
            "subsystem": "clock",
            "kind": "normal",
            "from_state": "S_CLOCK_ACTIVE",
            "trigger": "identical tick within same epoch (within stall limit)",
            "to_state": "S_CLOCK_ACTIVE",
            "enum_binding": "runtime/wrela-serve-core/src/clock.rs::ClockStepKind::Stalled",
            "fn_binding": None,
            "invariant": "Increments stall_count; enforces max_stall_ticks assumption bound.",
            "covering_tests": [
                "clock_policy_separates_all_five_verdicts_and_satisfied",
            ],
        },
        {
            "edge_id": "T_CLOCK_ADVANCED",
            "subsystem": "clock",
            "kind": "normal",
            "from_state": "S_CLOCK_ACTIVE",
            "trigger": "strictly advancing tick within same epoch (within max_step_delta)",
            "to_state": "S_CLOCK_ACTIVE",
            "enum_binding": "runtime/wrela-serve-core/src/clock.rs::ClockStepKind::Advanced",
            "fn_binding": None,
            "invariant": "Resets stall_count; checks active deadlines against new tick.",
            "covering_tests": [
                "clock_policy_separates_all_five_verdicts_and_satisfied",
            ],
        },
        {
            "edge_id": "T_CLOCK_EPOCH_CHANGED",
            "subsystem": "clock",
            "kind": "recovery",
            "from_state": "S_CLOCK_ACTIVE",
            "trigger": "reboot or host migration advances clock_epoch > max_observed_epoch",
            "to_state": "S_CLOCK_SUSPENDED",
            "enum_binding": "runtime/wrela-serve-core/src/clock.rs::ClockStepKind::EpochChanged",
            "fn_binding": None,
            "invariant": "Suspends authority_valid=false and raises max_observed_epoch floor to block epoch rollback.",
            "covering_tests": [
                "epoch_rollback_blocked_and_reboot_suspends_authority_until_revalidation",
                "runtime_restart_checkpoint_migration_rollback_and_zero_secret_leakage",
            ],
        },
        {
            "edge_id": "T_TEMPORAL_MISSING_CLOCK",
            "subsystem": "clock",
            "kind": "recovery",
            "from_state": "S_CLOCK_ACTIVE",
            "trigger": "required clock port absent or epoch==0",
            "to_state": "S_CLOCK_MISSING",
            "enum_binding": "runtime/wrela-serve-core/src/clock.rs::TemporalOutcome::MissingClock",
            "fn_binding": None,
            "invariant": "Reported explicitly as missing_clock, never conflated with satisfied.",
            "covering_tests": [
                "clock_policy_separates_all_five_verdicts_and_satisfied",
                "outcome_and_diagnostics_defensively_report_missing_clock_when_reason_is_none",
            ],
        },
        {
            "edge_id": "T_TEMPORAL_ENV_FAULT",
            "subsystem": "clock",
            "kind": "recovery",
            "from_state": "S_CLOCK_ACTIVE",
            "trigger": "regression, epoch rollback, excess skew, stall, or env_ok=false",
            "to_state": "S_CLOCK_ENV_FAULT",
            "enum_binding": "runtime/wrela-serve-core/src/clock.rs::TemporalOutcome::FailedEnvironmentAssumption",
            "fn_binding": None,
            "invariant": "Separates inadmissible environment from guest guarantee violation.",
            "covering_tests": [
                "clock_policy_separates_all_five_verdicts_and_satisfied",
                "epoch_rollback_blocked_and_reboot_suspends_authority_until_revalidation",
            ],
        },
        {
            "edge_id": "T_TEMPORAL_OP_FAULT",
            "subsystem": "clock",
            "kind": "recovery",
            "from_state": "S_CLOCK_ACTIVE",
            "trigger": "u64 overflow, capacity bound, or persistence corruption",
            "to_state": "S_CLOCK_OP_FAULT",
            "enum_binding": "runtime/wrela-serve-core/src/clock.rs::TemporalOutcome::OperationalFault",
            "fn_binding": None,
            "invariant": "Fails closed without corrupting monotonic epoch floor.",
            "covering_tests": [
                "clock_policy_separates_all_five_verdicts_and_satisfied",
                "u64_max_overflow_in_trigger_partition_and_migrate_fails_closed",
            ],
        },
        {
            "edge_id": "T_TEMPORAL_VIOLATED",
            "subsystem": "clock",
            "kind": "normal",
            "from_state": "S_CLOCK_ACTIVE",
            "trigger": "observed_tick > deadline_tick under admissible environment",
            "to_state": "S_CLOCK_VIOLATED",
            "enum_binding": "runtime/wrela-serve-core/src/clock.rs::TemporalOutcome::ViolatedGuarantee",
            "fn_binding": None,
            "invariant": "Emits concrete ViolationWitness with correlation_id and ticks.",
            "covering_tests": [
                "clock_policy_separates_all_five_verdicts_and_satisfied",
            ],
        },
        {
            "edge_id": "T_TEMPORAL_PENDING",
            "subsystem": "clock",
            "kind": "normal",
            "from_state": "S_CLOCK_ACTIVE",
            "trigger": "trace ends with open obligation still within deadline",
            "to_state": "S_CLOCK_ACTIVE",
            "enum_binding": "runtime/wrela-serve-core/src/clock.rs::TemporalOutcome::PendingResponse",
            "fn_binding": None,
            "invariant": "Open obligation NEVER reported as Satisfied.",
            "covering_tests": [
                "clock_policy_separates_all_five_verdicts_and_satisfied",
            ],
        },
        {
            "edge_id": "T_TEMPORAL_SATISFIED",
            "subsystem": "clock",
            "kind": "normal",
            "from_state": "S_CLOCK_ACTIVE",
            "trigger": "all triggered obligations resolved within deadline under admissible environment",
            "to_state": "S_CLOCK_ACTIVE",
            "enum_binding": "runtime/wrela-serve-core/src/clock.rs::TemporalOutcome::Satisfied",
            "fn_binding": None,
            "invariant": "Bounded O(active_obligations) monitor confirms every correlation key resolved on time.",
            "covering_tests": [
                "clock_policy_separates_all_five_verdicts_and_satisfied",
            ],
        },
        # --- Parallel & SharedRegions fault/recovery edges ---
        {
            "edge_id": "T_PARALLEL_WORKER_REPLACE",
            "subsystem": "parallel",
            "kind": "recovery",
            "from_state": "S_VERIFIED_READY",
            "trigger": "worker crash/timeout during independent/partitioned/split_join batch",
            "to_state": "S_VERIFIED_READY",
            "enum_binding": None,
            "fn_binding": None,
            "invariant": "Zero partial commits; stale EpochFence rejected; replacement worker spawned from verified CAS bytes.",
            "covering_tests": [
                "adversarial_fault_matrix_zero_partial_commits_and_clean_worker_replacement",
                "audit_hardening_partitioned_atomic_prevalidation_and_per_batch_work_accounting",
            ],
        },
        {
            "edge_id": "T_SHARED_REGIONS_FORCED_CANCEL_QUARANTINE",
            "subsystem": "shared_regions",
            "kind": "recovery",
            "from_state": "S_SHARED_REGIONS_ACTIVE",
            "trigger": "execute_matrix_forced_cancel / worker timeout / join error",
            "to_state": "S_SHARED_REGIONS_QUARANTINED",
            "enum_binding": None,
            "fn_binding": None,
            "invariant": "64 MiB shared memory zero-scrubbed on cancel/exit; zero partial output published; runner quarantined.",
            "covering_tests": [
                "live_cas_shared_regions_runner_end_to_end",
            ],
        },
    ]

    normal_count = sum(1 for t in transitions if t["kind"] == "normal")
    recovery_count = sum(1 for t in transitions if t["kind"] == "recovery")
    return {
        "runner_state_count": len(states),
        "normal_edge_count": normal_count,
        "recovery_edge_count": recovery_count,
        "total_edge_count": len(transitions),
        "tracked_enums": [f"{rel}::{name}" for rel, name in TRACKED_TIER1_STATE_ENUMS],
        "states": states,
        "transitions": transitions,
    }


def build_ceilings_and_allocations(
    t0a_rust_nt: int,
    t0a_lean_defs: int,
    t0a_lean_thms: int,
    t0b_lean_defs: int,
    t0b_lean_thms: int,
    t1_rust_nt: int,
) -> Dict[str, Any]:
    """Publish explicit F0 zero-growth ceilings, F5 containment ceilings, reduction plan, and per-package allocations.

    Covers ALL 60 clean-break AU packages (`AU-E4` dropped per `f24b24e`), including explicit 0-delta
    allocations for all Tier 2A/2B/3-only packages so `--package <ANY_VALID_AU_ID>` works cleanly.
    """
    # Per-package allocations across ALL 60 AU packages.
    # Negative numbers represent planned deletions/extractions to Tier 2A.
    def _zero_alloc(rationale: str) -> Dict[str, Any]:
        return {
            "tiers_touched": [],
            "tier_0a_rust_non_test_loc_delta": 0,
            "tier_0a_lean_non_thm_defs_delta": 0,
            "tier_0a_lean_theorems_delta": 0,
            "tier_0b_lean_non_thm_defs_delta": 0,
            "tier_0b_lean_theorems_delta": 0,
            "tier_1_rust_non_test_loc_delta": 0,
            "new_tier_1_recovery_edges": 0,
            "rationale": rationale,
        }

    allocations: Dict[str, Dict[str, Any]] = {
        "AU-00": _zero_alloc("F0 baseline gate is strictly read-only on Tier 0A, Tier 0B, and Tier 1."),
        "AU-R1": {
            "tiers_touched": ["tier_0a_lean"],
            "tier_0a_rust_non_test_loc_delta": 0,
            "tier_0a_lean_non_thm_defs_delta": 45,
            "tier_0a_lean_theorems_delta": 90,
            "tier_0b_lean_non_thm_defs_delta": 0,
            "tier_0b_lean_theorems_delta": 0,
            "tier_1_rust_non_test_loc_delta": 0,
            "new_tier_1_recovery_edges": 0,
            "rationale": "Factor contract-derived refinement judgment and observation-map composition in WrelaCore/Refinement/.",
        },
        "AU-R2": {
            "tiers_touched": ["tier_0a_lean", "tier_0b_lean"],
            "tier_0a_rust_non_test_loc_delta": 0,
            "tier_0a_lean_non_thm_defs_delta": 40,
            "tier_0a_lean_theorems_delta": 80,
            "tier_0b_lean_non_thm_defs_delta": 80,
            "tier_0b_lean_theorems_delta": 120,
            "tier_1_rust_non_test_loc_delta": 0,
            "new_tier_1_recovery_edges": 0,
            "rationale": "Generic histories/progress in core; bounded register linearizability scoped in Tier 0B WrelaTargets/Domains/Linearizability.lean.",
        },
        "AU-R3": {
            "tiers_touched": ["tier_0a_lean"],
            "tier_0a_rust_non_test_loc_delta": 0,
            "tier_0a_lean_non_thm_defs_delta": 45,
            "tier_0a_lean_theorems_delta": 95,
            "tier_0b_lean_non_thm_defs_delta": 0,
            "tier_0b_lean_theorems_delta": 0,
            "tier_1_rust_non_test_loc_delta": 0,
            "new_tier_1_recovery_edges": 0,
            "rationale": "Paired-run release composition and conditional finite-measure pushforward/coupling laws.",
        },
        "AU-R4": {
            "tiers_touched": ["tier_0a_lean", "tier_0b_lean"],
            "tier_0a_rust_non_test_loc_delta": 0,
            "tier_0a_lean_non_thm_defs_delta": -30,
            "tier_0a_lean_theorems_delta": 40,
            "tier_0b_lean_non_thm_defs_delta": 60,
            "tier_0b_lean_theorems_delta": 90,
            "tier_1_rust_non_test_loc_delta": 0,
            "new_tier_1_recovery_edges": 0,
            "rationale": "Net reduction in Tier 0A Lean defs by moving domain-specific trusted rules into scoped Tier 0B theories or checked derivations.",
        },
        "AU-T1": {
            "tiers_touched": ["tier_0a_lean", "tier_0b_lean"],
            "tier_0a_rust_non_test_loc_delta": 0,
            "tier_0a_lean_non_thm_defs_delta": 35,
            "tier_0a_lean_theorems_delta": 60,
            "tier_0b_lean_non_thm_defs_delta": 55,
            "tier_0b_lean_theorems_delta": 80,
            "tier_1_rust_non_test_loc_delta": 0,
            "new_tier_1_recovery_edges": 0,
            "rationale": "Cut RV64 imports from neutral core definitions and add non-register combinational stream witness in Tier 0B.",
        },
        "AU-T2": {
            "tiers_touched": ["tier_0a_lean", "tier_0b_lean"],
            "tier_0a_rust_non_test_loc_delta": 0,
            "tier_0a_lean_non_thm_defs_delta": 25,
            "tier_0a_lean_theorems_delta": 80,
            "tier_0b_lean_non_thm_defs_delta": 40,
            "tier_0b_lean_theorems_delta": 80,
            "tier_1_rust_non_test_loc_delta": 0,
            "new_tier_1_recovery_edges": 0,
            "rationale": "Wire RV64 and Wasm instance correspondence proofs reusing the single RV64 decoder.",
        },
        "AU-T3": {
            "tiers_touched": ["tier_0a_rust"],
            "tier_0a_rust_non_test_loc_delta": 180,
            "tier_0a_lean_non_thm_defs_delta": 0,
            "tier_0a_lean_theorems_delta": 0,
            "tier_0b_lean_non_thm_defs_delta": 0,
            "tier_0b_lean_theorems_delta": 0,
            "tier_1_rust_non_test_loc_delta": 0,
            "new_tier_1_recovery_edges": 0,
            "rationale": "Bind Stage-2 bootstrap checker receipt provenance to consuming source evidence in Tier 0A.",
        },
        "AU-E1": {
            "tiers_touched": ["tier_0a_rust"],
            "tier_0a_rust_non_test_loc_delta": 650,
            "tier_0a_lean_non_thm_defs_delta": 0,
            "tier_0a_lean_theorems_delta": 0,
            "tier_0b_lean_non_thm_defs_delta": 0,
            "tier_0b_lean_theorems_delta": 0,
            "tier_1_rust_non_test_loc_delta": 0,
            "new_tier_1_recovery_edges": 0,
            "rationale": "One clean canonical encoding for Contract/Realization/Claim/Evidence/AdmissionRoot/Activation records and strict bounded codecs (no legacy G4 dual-version shims).",
        },
        "AU-E2": {
            "tiers_touched": ["tier_0a_rust"],
            "tier_0a_rust_non_test_loc_delta": 500,
            "tier_0a_lean_non_thm_defs_delta": 0,
            "tier_0a_lean_theorems_delta": 0,
            "tier_0b_lean_non_thm_defs_delta": 0,
            "tier_0b_lean_theorems_delta": 0,
            "tier_1_rust_non_test_loc_delta": 0,
            "new_tier_1_recovery_edges": 0,
            "rationale": "Bounded read-only forward dependency closure validator in Tier 0A; reverse index strictly in Tier 2A.",
        },
        "AU-E3": {
            "tiers_touched": ["tier_0a_rust", "tier_0a_lean"],
            "tier_0a_rust_non_test_loc_delta": 400,
            "tier_0a_lean_non_thm_defs_delta": 30,
            "tier_0a_lean_theorems_delta": 60,
            "tier_0b_lean_non_thm_defs_delta": 0,
            "tier_0b_lean_theorems_delta": 0,
            "tier_1_rust_non_test_loc_delta": 0,
            "new_tier_1_recovery_edges": 0,
            "rationale": "Decomposed admission obligations (source/program/refinement/cost/deploy/plan) sharing identical realization bytes.",
        },
        "AU-A1": {
            "tiers_touched": ["tier_0a_lean"],
            "tier_0a_rust_non_test_loc_delta": 0,
            "tier_0a_lean_non_thm_defs_delta": 35,
            "tier_0a_lean_theorems_delta": 45,
            "tier_0b_lean_non_thm_defs_delta": 0,
            "tier_0b_lean_theorems_delta": 0,
            "tier_1_rust_non_test_loc_delta": 0,
            "new_tier_1_recovery_edges": 0,
            "rationale": "Canonical port obligation descriptors and observation projections.",
        },
        "AU-A2": {
            "tiers_touched": ["tier_0a_lean"],
            "tier_0a_rust_non_test_loc_delta": 0,
            "tier_0a_lean_non_thm_defs_delta": 30,
            "tier_0a_lean_theorems_delta": 75,
            "tier_0b_lean_non_thm_defs_delta": 0,
            "tier_0b_lean_theorems_delta": 0,
            "tier_1_rust_non_test_loc_delta": 0,
            "new_tier_1_recovery_edges": 0,
            "rationale": "Assume-guarantee supplier discharge, non-circularity, and deterministic residual set laws.",
        },
        "AU-A3": _zero_alloc("Tier 2A only (`wrela explain` and residual policy inputs in wrela-cli / wrela-policy)."),
        "AU-I1": {
            "tiers_touched": ["tier_0b_lean", "tier_1_rust"],
            "tier_0a_rust_non_test_loc_delta": 0,
            "tier_0a_lean_non_thm_defs_delta": 0,
            "tier_0a_lean_theorems_delta": 0,
            "tier_0b_lean_non_thm_defs_delta": 65,
            "tier_0b_lean_theorems_delta": 90,
            "tier_1_rust_non_test_loc_delta": 350,
            "new_tier_1_recovery_edges": 2,
            "rationale": "Closed interaction profile registry (4 profiles) and Observe->Transition->Commit->Interact mixed-decision check.",
        },
        "AU-I2": {
            "tiers_touched": ["tier_1_rust"],
            "tier_0a_rust_non_test_loc_delta": 0,
            "tier_0a_lean_non_thm_defs_delta": 0,
            "tier_0a_lean_theorems_delta": 0,
            "tier_0b_lean_non_thm_defs_delta": 0,
            "tier_0b_lean_theorems_delta": 0,
            "tier_1_rust_non_test_loc_delta": 250,
            "new_tier_1_recovery_edges": 2,
            "rationale": "Route existing G4 durable outbox and resident delta commit through durable interaction profile.",
        },
        "AU-I3": {
            "tiers_touched": ["tier_0b_lean", "tier_1_rust"],
            "tier_0a_rust_non_test_loc_delta": 0,
            "tier_0a_lean_non_thm_defs_delta": 0,
            "tier_0a_lean_theorems_delta": 0,
            "tier_0b_lean_non_thm_defs_delta": 40,
            "tier_0b_lean_theorems_delta": 60,
            "tier_1_rust_non_test_loc_delta": 450,
            "new_tier_1_recovery_edges": 2,
            "rationale": "Supersedable public frame generation and nonblocking best-effort sample sink with explicit drop counters.",
        },
        "AU-I4": {
            "tiers_touched": ["tier_0b_lean", "tier_1_rust"],
            "tier_0a_rust_non_test_loc_delta": 0,
            "tier_0a_lean_non_thm_defs_delta": 0,
            "tier_0a_lean_theorems_delta": 0,
            "tier_0b_lean_non_thm_defs_delta": 45,
            "tier_0b_lean_theorems_delta": 60,
            "tier_1_rust_non_test_loc_delta": 350,
            "new_tier_1_recovery_edges": 2,
            "rationale": "Expiring leased command profile with authoritative epoch/deadline validation; receiver lives in Tier 2A sidecars.",
        },
        "AU-H1": {
            "tiers_touched": ["tier_0b_lean", "tier_1_rust"],
            "tier_0a_rust_non_test_loc_delta": 0,
            "tier_0a_lean_non_thm_defs_delta": 0,
            "tier_0a_lean_theorems_delta": 0,
            "tier_0b_lean_non_thm_defs_delta": 75,
            "tier_0b_lean_theorems_delta": 100,
            "tier_1_rust_non_test_loc_delta": 300,
            "new_tier_1_recovery_edges": 1,
            "rationale": "Directional Replaceable(A,B,boundary) judgment and secret-free cut descriptor.",
        },
        "AU-H2": {
            "tiers_touched": ["tier_0b_lean"],
            "tier_0a_rust_non_test_loc_delta": 0,
            "tier_0a_lean_non_thm_defs_delta": 0,
            "tier_0a_lean_theorems_delta": 0,
            "tier_0b_lean_non_thm_defs_delta": 90,
            "tier_0b_lean_theorems_delta": 140,
            "tier_1_rust_non_test_loc_delta": 0,
            "new_tier_1_recovery_edges": 0,
            "rationale": "Linear N+N export/import class composition theorem and code-only/direct transfer proofs in Tier 0B.",
        },
        "AU-H3": {
            "tiers_touched": ["tier_0b_lean"],
            "tier_0a_rust_non_test_loc_delta": 0,
            "tier_0a_lean_non_thm_defs_delta": 0,
            "tier_0a_lean_theorems_delta": 0,
            "tier_0b_lean_non_thm_defs_delta": 85,
            "tier_0b_lean_theorems_delta": 130,
            "tier_1_rust_non_test_loc_delta": 0,
            "new_tier_1_recovery_edges": 0,
            "rationale": "Mixed-history temporal, paired-run secrecy, and conditional probability handoff theorems in Tier 0B.",
        },
        "AU-H4": {
            "tiers_touched": ["tier_0a_rust", "tier_1_rust"],
            "tier_0a_rust_non_test_loc_delta": 350,
            "tier_0a_lean_non_thm_defs_delta": 0,
            "tier_0a_lean_theorems_delta": 0,
            "tier_0b_lean_non_thm_defs_delta": 0,
            "tier_0b_lean_theorems_delta": 0,
            "tier_1_rust_non_test_loc_delta": 400,
            "new_tier_1_recovery_edges": 2,
            "rationale": "Flat size-bounded activation record check in Tier 1 (no graph traversal) and handoff challenge binding in Tier 0A.",
        },
        "AU-H5": {
            "tiers_touched": ["tier_1_rust"],
            "tier_0a_rust_non_test_loc_delta": 0,
            "tier_0a_lean_non_thm_defs_delta": 0,
            "tier_0a_lean_theorems_delta": 0,
            "tier_0b_lean_non_thm_defs_delta": 0,
            "tier_0b_lean_theorems_delta": 0,
            "tier_1_rust_non_test_loc_delta": 650,
            "new_tier_1_recovery_edges": 6,
            "rationale": "Fenced single-owner activation state machine, code-only swap, and bounded incremental catch-up recovery.",
        },
        "AU-O1": _zero_alloc("Tier 2A/3 research only (producer job protocol in wrela-policy)."),
        "AU-O2": _zero_alloc("Tier 2A/3 research only (compatibility-aware Pareto/MAP-Elites ranking in wrela-policy)."),
        "AU-O3": _zero_alloc("Tier 2A/3 research only (O3 proof DAG wake/sleep distillation in wrela-policy / cas_seed)."),
        "AU-M1": _zero_alloc("Tier 2A research only (host compute supervisor & policy in wrela-sidecars / wrela-policy)."),
        "AU-M2": _zero_alloc("Tier 2A research only (privacy-scoped public profile sidecar in wrela-sidecars)."),
        "AU-M3": _zero_alloc("Tier 2A research only (payback allocator & stop controller in wrela-policy / wrela-sidecars)."),
        "AU-M4": _zero_alloc("Tier 2A research only (private fleet coordinator & leases in wrela-sidecars / wrela-policy)."),
        "AU-M5": _zero_alloc("Tier 2A/3 research only (two-stage mining funnel in wrela-policy / cas_seed)."),
        "AU-M6": _zero_alloc("Tier 2B research only (integrated workload mining harness in scripts/au_mining_soak)."),
        "AU-S1": _zero_alloc("Tier 2B research only (blinded synthesis benchmark generator in scripts/au_synthesis_eval)."),
        "AU-S2": _zero_alloc("Tier 3 research only (untrusted synthesis producer in cas_seed/synthesis)."),
        "AU-S3": _zero_alloc("Tier 2B research only (blinded synthesis scorecard evaluator in scripts/au_synthesis_eval)."),
        "AU-L1": _zero_alloc("Tier 2A research only (replaceable toolchain contract map in wrela-policy / docs/unification)."),
        "AU-L2": {
            "tiers_touched": ["tier_0b_lean"],
            "tier_0a_rust_non_test_loc_delta": 0,
            "tier_0a_lean_non_thm_defs_delta": 0,
            "tier_0a_lean_theorems_delta": 0,
            "tier_0b_lean_non_thm_defs_delta": 90,
            "tier_0b_lean_theorems_delta": 120,
            "tier_1_rust_non_test_loc_delta": 0,
            "new_tier_1_recovery_edges": 0,
            "rationale": "Optional research finite switch-utility theory strictly isolated in Tier 0B WrelaTargets/Domains/SwitchUtility.lean (0 foundation impact).",
        },
        "AU-L3": _zero_alloc("Tier 3 research only (untrusted meta-search producer in cas_seed/recursion)."),
        "AU-L4": _zero_alloc("Tier 3 research only (tool mining subjects in cas_seed/recursion)."),
        "AU-L5": _zero_alloc("Tier 2A/3 research only (generation manager in wrela-policy / cas_seed/recursion)."),
        "AU-L6": _zero_alloc("Tier 2A/2B research only (transfer panel evaluator in wrela-policy / scripts/au_recursion_eval)."),
        "AU-P0": _zero_alloc("Tier 2B research only (longitudinal computational economics dashboard)."),
        "AU-P1": _zero_alloc("Tier 2B research only (Experiment 1 synthesis scaling panel)."),
        "AU-P2": _zero_alloc("Tier 2B research only (Experiment 2 knowledge compounding panel)."),
        "AU-P3": _zero_alloc("Tier 2B research only (Experiment 3 self-search comparison panel)."),
        "AU-P4": _zero_alloc("Tier 2B research only (Experiment 4 proof economics panel)."),
        "AU-P5": _zero_alloc("Tier 2B research only (Experiment 5 replacement cost & interruption panel)."),
        "AU-P6": _zero_alloc("Tier 2B research only (Experiment 6 mining economics panel)."),
        "AU-P7": _zero_alloc("Tier 2B research only (Experiment 7 foundation scale & invalidation panel)."),
        "AU-P8": _zero_alloc("Tier 2B research only (Experiment 8 representation panel)."),
        "AU-P9": _zero_alloc("Tier 2B research only (Experiment 9 self-hosting seed generator panel)."),
        "AU-X1": {
            "tiers_touched": ["tier_0a_rust", "tier_0a_lean"],
            "tier_0a_rust_non_test_loc_delta": -200,
            "tier_0a_lean_non_thm_defs_delta": 10,
            "tier_0a_lean_theorems_delta": 30,
            "tier_0b_lean_non_thm_defs_delta": 0,
            "tier_0b_lean_theorems_delta": 0,
            "tier_1_rust_non_test_loc_delta": 0,
            "new_tier_1_recovery_edges": 0,
            "rationale": "Deduplicate target challenge dispatch and enforce neutral Lean boundary at F1.",
        },
        "AU-X2": {
            "tiers_touched": ["tier_0a_rust"],
            "tier_0a_rust_non_test_loc_delta": -600,
            "tier_0a_lean_non_thm_defs_delta": 0,
            "tier_0a_lean_theorems_delta": 0,
            "tier_0b_lean_non_thm_defs_delta": 0,
            "tier_0b_lean_theorems_delta": 0,
            "tier_1_rust_non_test_loc_delta": 0,
            "new_tier_1_recovery_edges": 0,
            "rationale": "Switch cleanly to F2 evidence-graph store with crash-safe atomic root commits and remove legacy G4 monolithic receipt readers/selector/archive duplication from Tier 0A (F2; AU-E4 dropped).",
        },
        "AU-X3": {
            "tiers_touched": ["tier_1_rust"],
            "tier_0a_rust_non_test_loc_delta": 0,
            "tier_0a_lean_non_thm_defs_delta": 0,
            "tier_0a_lean_theorems_delta": 0,
            "tier_0b_lean_non_thm_defs_delta": 0,
            "tier_0b_lean_theorems_delta": 0,
            "tier_1_rust_non_test_loc_delta": -300,
            "new_tier_1_recovery_edges": 1,
            "rationale": "Remove obsolete single-profile dispatch and wire unified multi-profile + residual check at F3.",
        },
        "AU-X4": {
            "tiers_touched": ["tier_1_rust"],
            "tier_0a_rust_non_test_loc_delta": 0,
            "tier_0a_lean_non_thm_defs_delta": 0,
            "tier_0a_lean_theorems_delta": 0,
            "tier_0b_lean_non_thm_defs_delta": 0,
            "tier_0b_lean_theorems_delta": 0,
            "tier_1_rust_non_test_loc_delta": -450,
            "new_tier_1_recovery_edges": 2,
            "rationale": "Retire legacy direct head-flip and offline trace comparator helpers from Tier 1 when wiring F3+H5 fenced replacement at F4.",
        },
        "AU-X5": _zero_alloc("Tier 2B qualification gate only (R3 offline RSI continuation evaluation)."),
        "AU-X6": _zero_alloc("Tier 2A/2B handoff gate only (F5 Foundation handoff manifest, clean bootstrap & fresh-store verification)."),
        "AU-Y1": _zero_alloc("Tier 2B qualification gate only (R1 synthesis & knowledge qualification)."),
        "AU-Y2": _zero_alloc("Tier 2B qualification gate only (R2 24h live mining soak qualification)."),
        "AU-Y4": _zero_alloc("Tier 2B qualification gate only (R4 combined causal improvement handoff)."),
    }

    net_t0a_rust = sum(a["tier_0a_rust_non_test_loc_delta"] for a in allocations.values())
    net_t0a_lean_defs = sum(a["tier_0a_lean_non_thm_defs_delta"] for a in allocations.values())
    net_t0a_lean_thms = sum(a["tier_0a_lean_theorems_delta"] for a in allocations.values())
    net_t0b_lean_defs = sum(a["tier_0b_lean_non_thm_defs_delta"] for a in allocations.values())
    net_t0b_lean_thms = sum(a["tier_0b_lean_theorems_delta"] for a in allocations.values())
    net_t1_rust = sum(a["tier_1_rust_non_test_loc_delta"] for a in allocations.values())

    gap_t0a_low = t0a_rust_nt - DESIGN_TARGETS["tier_0a_admission_rust_non_test_loc_range"][1]
    gap_t0a_high = t0a_rust_nt - DESIGN_TARGETS["tier_0a_admission_rust_non_test_loc_range"][0]
    gap_t1_low = t1_rust_nt - DESIGN_TARGETS["tier_1_runner_rust_non_test_loc_range"][1]
    gap_t1_high = t1_rust_nt - DESIGN_TARGETS["tier_1_runner_rust_non_test_loc_range"][0]

    return {
        "design_targets": DESIGN_TARGETS,
        "measured_gap_vs_design_targets": {
            "tier_0a_rust_non_test_loc_actual": t0a_rust_nt,
            "tier_0a_design_target_range": [2000, 3000],
            "tier_0a_over_target_loc_range": [gap_t0a_low, gap_t0a_high],
            "tier_0a_ratio_to_upper_target": round(t0a_rust_nt / 3000.0, 2),
            "tier_1_rust_non_test_loc_actual": t1_rust_nt,
            "tier_1_design_target_range": [1000, 1400],
            "tier_1_over_target_loc_range": [gap_t1_low, gap_t1_high],
            "tier_1_ratio_to_upper_target": round(t1_rust_nt / 1400.0, 2),
            "status": "ALREADY_OVER_TARGET_CONTAINMENT_AND_REDUCTION_REQUIRED",
        },
        "reduction_and_containment_plan": {
            "principle": "Builders propose; small checkers decide. Default to 0 unbudgeted growth over G4 baseline.",
            "tier_0a_reduction_actions": [
                {
                    "phase": "F1-F2 (AU-X1, AU-E2, AU-X2)",
                    "target_modules": ["tcb/wrela-admit/src/cas/selector.rs", "tcb/wrela-admit/src/cas/records.rs", "tcb/wrela-admit/src/comparator/inspect.rs"],
                    "action": "Move reverse indexing, MAP-Elites archive management, and candidate selection ranking strictly to Tier 2A (wrela-policy / wrela-cli); remove legacy G4 monolithic receipt shims under clean-break F2; unify duplicated per-target Lean export inspection across RV64/Wasm/SIMD/SharedRegions.",
                    "estimated_loc_reduction": 4500,
                },
                {
                    "phase": "Post-F2 Consolidation",
                    "target_modules": ["tcb/wrela-admit/src/elf.rs", "tcb/wrela-admit/src/main.rs", "tcb/wrela-admit/src/cas/mod.rs"],
                    "action": "Move non-admission CLI formatting, RV64 execution harness helpers, and GC/reporting orchestration out of Tier 0A admission binary, leaving only bounded closure checker, 6-kernel comparator bouncer, canon_roundtrip, and atomic root writer.",
                    "estimated_loc_reduction": 15000,
                },
                {
                    "phase": "Target Architecture Steady State",
                    "target_modules": ["tcb/wrela-admit/src/**"],
                    "action": "Converge Tier 0A admission checker toward <= 8,000 LOC (Phase 1) and 2,000-3,000 LOC (checker-only target).",
                    "estimated_loc_reduction": 5700,
                },
            ],
            "tier_1_reduction_actions": [
                {
                    "phase": "F3-F4 (AU-X3, AU-X4)",
                    "target_modules": ["runtime/wrela-serve-core/src/checkpoint.rs", "runtime/wrela-serve-core/src/resident_runner.rs", "runtime/wrela-serve-core/src/parallel.rs"],
                    "action": "Move offline trace admissibility comparators (compare_admissible_choice_traces), unverified test harness launchers (spawn_*_unverified_harness), benchmark metric histograms, and inline benchmark frame encoders out of Tier 1 into Tier 2A (wrela-dst / test support).",
                    "estimated_loc_reduction": 4200,
                },
                {
                    "phase": "Post-F4 Consolidation",
                    "target_modules": ["runtime/wrela-serve-core/src/shared_regions.rs", "runtime/wrela-serve-core/src/resident.rs", "runtime/wrela-serve-core/src/clock.rs"],
                    "action": "Externalize embedded Node L3 JS assets under pinned CAS digests (already digest-checked), factor common WAL framing between outbox/resident/swap journals, and keep Tier 1 focused strictly on verified-binary load, fenced ownership commit, durable WAL/outbox, capability checks, and 0600 secret isolation.",
                    "estimated_loc_reduction": 12000,
                },
                {
                    "phase": "Target Architecture Steady State",
                    "target_modules": ["runtime/wrela-serve-core/src/**"],
                    "action": "Converge Tier 1 micro-runner toward <= 6,000 LOC (Phase 1) and 1,000-1,400 LOC (minimal execution core target).",
                    "estimated_loc_reduction": 3000,
                },
            ],
        },
        "f0_unallocated_ceilings": {
            "tier_0a_rust_non_test_loc_max": t0a_rust_nt,
            "tier_0a_lean_non_thm_defs_max": t0a_lean_defs,
            "tier_0a_lean_theorems_max": t0a_lean_thms,
            "tier_0b_lean_non_thm_defs_max": t0b_lean_defs,
            "tier_0b_lean_theorems_max": t0b_lean_thms,
            "tier_1_rust_non_test_loc_max": t1_rust_nt,
            "rule": "Default ceiling equals exact G4 baseline (0 unbudgeted growth). Any package modifying Tier 0A/0B/1 must pass --package <AU-ID> and stay within its approved allocation or obtain an explicit budget decision.",
        },
        "program_f5_containment_ceilings": {
            "tier_0a_rust_non_test_loc_max": t0a_rust_nt + net_t0a_rust,
            "tier_0a_rust_net_allocated_delta": net_t0a_rust,
            "tier_0a_lean_non_thm_defs_max": t0a_lean_defs + net_t0a_lean_defs,
            "tier_0a_lean_net_allocated_defs_delta": net_t0a_lean_defs,
            "tier_0a_lean_theorems_max": t0a_lean_thms + net_t0a_lean_thms,
            "tier_0b_lean_non_thm_defs_max": t0b_lean_defs + net_t0b_lean_defs,
            "tier_0b_lean_net_allocated_defs_delta": net_t0b_lean_defs,
            "tier_0b_lean_theorems_max": t0b_lean_thms + net_t0b_lean_thms,
            "tier_0b_lean_net_allocated_theorems_delta": net_t0b_lean_thms,
            "tier_1_rust_non_test_loc_max": t1_rust_nt + net_t1_rust,
            "tier_1_rust_net_allocated_delta": net_t1_rust,
            "note": "Hard upper containment ceilings across all Foundation + optional L2 packages before post-F5 reduction phases.",
        },
        "per_package_allocations": allocations,
    }


def measure_complexity_ledger(repo_root: Path, handoff_path: Path) -> Dict[str, Any]:
    handoff = json.loads(handoff_path.read_text(encoding="utf-8"))
    core_kid, core_entries = ghh.compute_core_kernel_identity(repo_root)
    rt_id, rt_entries = ghh.compute_runtime_identity(repo_root)

    # Tier 0A
    t0a_rust = analyze_rust_dir(repo_root, "tcb/wrela-admit/src")
    t0a_lean_paths = [
        p.relative_to(repo_root).as_posix()
        for p in sorted((repo_root / "lean" / "core").rglob("*.lean"))
    ]
    t0a_lean = analyze_lean_files(repo_root, t0a_lean_paths)
    wrela_contract = {}
    for rel in ("wrela/GRAMMAR.md", "wrela/defaults.wrela"):
        raw = (repo_root / rel).read_text(encoding="utf-8")
        wrela_contract[rel] = {
            "loc": len(raw.splitlines()),
            "bytes": len(raw.encode("utf-8")),
            "sha256": ghh.sha256_bytes(raw.encode("utf-8"))[0],
        }
    fixed_tcb_summary = [
        e for e in core_entries if e["rel_path"] in set(ghh.FIXED_TCB_FILES)
    ]

    # Tier 0B: per registered target cone + all remaining Tier 0B modules
    t0b_all_paths = [
        p.relative_to(repo_root).as_posix()
        for p in sorted((repo_root / "lean" / "targets").rglob("*.lean"))
    ]
    t0b_all_lean = analyze_lean_files(repo_root, t0b_all_paths)

    registered_target_cones: Dict[str, Any] = {}
    covered_target_files: Set[str] = set()
    for tgt in handoff["registered_targets"]:
        mods = tgt["target_cone_modules"]
        rel_files = [f"lean/targets/{m.replace('.', '/')}.lean" for m in mods]
        covered_target_files.update(rel_files)
        cone_stats = analyze_lean_files(repo_root, rel_files) if rel_files else {
            "file_count": 0,
            "total_loc": 0,
            "total_bytes": 0,
            "total_decls": 0,
            "non_theorem_defs": 0,
            "theorems": 0,
            "total_def_loc": 0,
            "counts_by_kind": {k: 0 for k in ("def", "structure", "inductive", "abbrev", "opaque", "axiom", "theorem")},
            "imports": [],
            "files": [],
        }
        registered_target_cones[tgt["name"]] = {
            "target_id": tgt["target_id"],
            "target_cone_id": tgt["target_cone_id"],
            "category": tgt["category"],
            "memory_mode": tgt["memory_mode"],
            "target_cone_modules": mods,
            "metrics": cone_stats,
        }

    # Additional Tier 0B cones (Devices, Domains, non-registered Exotic/Privileged ISAs)
    additional_cones: Dict[str, Any] = {}
    for rel in sorted(set(t0b_all_paths) - covered_target_files):
        mod_name = rel[len("lean/targets/") : -len(".lean")].replace("/", ".")
        cone_id, cone_mods, _ = ghh.compute_target_cone_identity(repo_root, [mod_name])
        cone_files = [f"lean/targets/{m.replace('.', '/')}.lean" for m in cone_mods]
        additional_cones[mod_name] = {
            "target_cone_id": cone_id,
            "target_cone_modules": cone_mods,
            "metrics": analyze_lean_files(repo_root, cone_files),
        }

    # Tier 1
    t1_rust = analyze_rust_dir(repo_root, "runtime/wrela-serve-core/src")
    t1_enums = extract_tracked_tier1_enums(repo_root)
    t1_recovery_fns = extract_tier1_recovery_fns(repo_root)
    t1_tests = discover_tier1_tests(repo_root)
    transition_table = build_runner_state_transition_table()

    parsers_and_formats = build_parsers_and_formats_inventory()
    ceilings = build_ceilings_and_allocations(
        t0a_rust["non_test_loc"],
        t0a_lean["non_theorem_defs"],
        t0a_lean["theorems"],
        t0b_all_lean["non_theorem_defs"],
        t0b_all_lean["theorems"],
        t1_rust["non_test_loc"],
    )

    peak_stack_memory_notes = {
        "guarded_full_suite_rss_ceiling_gib": 10.0,
        "tier_0a_limits": {
            "bwrap_tmpfs_bytes": 67108864,
            "max_leanexport_capture_bytes": 268435456,
            "max_zstd_output_bytes": 268435456,
            "canon_max_bytes": 262144,
            "canon_max_depth": 64,
            "rv64_standard_64k_ram_bytes": 65536,
            "rv64_standard_16m_ram_bytes": 16777216,
            "rv64_bulk_64m_ram_bytes": 67108864,
        },
        "tier_1_limits": {
            "max_tcp_line_bytes": 65536,
            "max_events_line_bytes": 1048576,
            "max_concurrent_tcp_connections": 16,
            "wasm_standard_mem_bytes": 2359296,
            "wasm_shared_regions_mem_bytes": 67108864,
            "shared_regions_input_gate_bytes": 16777216,
            "shared_regions_zero_scrub_bytes": 67108864,
            "max_resident_kv_keys": 65536,
            "clock_monitor_memory_complexity": "O(active_obligations), bounded by DEFAULT_MAX_PENDING_DEADLINES",
        },
    }

    return {
        "schema_version": "wrela.au.complexity_ledger.v1",
        "baseline_gate": "G4",
        "pinned_g4_commit": "762bef7",
        "identities": {
            "core_kernel_id": core_kid,
            "core_kernel_file_count": len(core_entries),
            "runtime_id": rt_id,
            "runtime_file_count": len(rt_entries),
        },
        "summary": {
            "tier_0a_rust_non_test_loc": t0a_rust["non_test_loc"],
            "tier_0a_rust_test_loc_in_src": t0a_rust["test_loc_in_src"],
            "tier_0a_rust_total_loc": t0a_rust["total_loc"],
            "tier_0a_rust_decision_branches": t0a_rust["decision_branches"],
            "tier_0a_rust_pub_interfaces": t0a_rust["pub_interface_count"],
            "tier_0a_lean_files": t0a_lean["file_count"],
            "tier_0a_lean_total_loc": t0a_lean["total_loc"],
            "tier_0a_lean_non_theorem_defs": t0a_lean["non_theorem_defs"],
            "tier_0a_lean_theorems": t0a_lean["theorems"],
            "tier_0a_lean_total_decls": t0a_lean["total_decls"],
            "tier_0a_lean_def_loc": t0a_lean["total_def_loc"],
            "tier_0b_lean_files": t0b_all_lean["file_count"],
            "tier_0b_lean_total_loc": t0b_all_lean["total_loc"],
            "tier_0b_lean_non_theorem_defs": t0b_all_lean["non_theorem_defs"],
            "tier_0b_lean_theorems": t0b_all_lean["theorems"],
            "tier_0b_lean_total_decls": t0b_all_lean["total_decls"],
            "tier_0b_lean_def_loc": t0b_all_lean["total_def_loc"],
            "tier_1_rust_non_test_loc": t1_rust["non_test_loc"],
            "tier_1_rust_test_loc_in_src": t1_rust["test_loc_in_src"],
            "tier_1_rust_total_loc": t1_rust["total_loc"],
            "tier_1_rust_decision_branches": t1_rust["decision_branches"],
            "tier_1_rust_pub_interfaces": t1_rust["pub_interface_count"],
            "tier_0a_parsers_count": len(parsers_and_formats["tier_0a_parsers"]),
            "tier_0a_durable_formats_count": len(parsers_and_formats["tier_0a_durable_formats"]),
            "tier_1_parsers_count": len(parsers_and_formats["tier_1_parsers"]),
            "tier_1_durable_formats_count": len(parsers_and_formats["tier_1_durable_formats"]),
            "tier_1_runner_states_count": transition_table["runner_state_count"],
            "tier_1_normal_edges_count": transition_table["normal_edge_count"],
            "tier_1_recovery_edges_count": transition_table["recovery_edge_count"],
            "tier_1_discovered_test_count": len(t1_tests),
        },
        "tier_0a": {
            "rust_admit": t0a_rust,
            "lean_core": t0a_lean,
            "wrela_contract_files": wrela_contract,
            "fixed_tcb_files": fixed_tcb_summary,
        },
        "tier_0b": {
            "all_targets_aggregate": t0b_all_lean,
            "registered_target_cones": registered_target_cones,
            "additional_domain_and_device_cones": additional_cones,
        },
        "tier_1": {
            "rust_serve_core": t1_rust,
            "tracked_state_enums": t1_enums,
            "discovered_recovery_fns": t1_recovery_fns,
            "runner_state_transition_table": transition_table,
        },
        "parsers_and_durable_formats": parsers_and_formats,
        "peak_stack_and_memory_notes": peak_stack_memory_notes,
        "budgets_and_allocations": ceilings,
    }


def check_against_ledger(
    repo_root: Path,
    ledger: Dict[str, Any],
    *,
    package_id: Optional[str] = None,
    allow_identity_change: bool = False,
) -> Dict[str, Any]:
    """Verify `repo_root` against `ledger` ceilings, identities, and registered Tier 1 transitions."""
    violations: List[Dict[str, Any]] = []

    base_summary = ledger["summary"]
    allocs = ledger["budgets_and_allocations"]["per_package_allocations"]
    if package_id is not None:
        if package_id not in allocs:
            violations.append(
                {
                    "rule": "unknown_package_allocation",
                    "package_id": package_id,
                    "message": f"package '{package_id}' has no approved TCB allocation in complexity ledger",
                }
            )
            alloc = {
                "tier_0a_rust_non_test_loc_delta": 0,
                "tier_0a_lean_non_thm_defs_delta": 0,
                "tier_0a_lean_theorems_delta": 0,
                "tier_0b_lean_non_thm_defs_delta": 0,
                "tier_0b_lean_theorems_delta": 0,
                "tier_1_rust_non_test_loc_delta": 0,
                "new_tier_1_recovery_edges": 0,
            }
        else:
            alloc = allocs[package_id]
    else:
        alloc = {
            "tier_0a_rust_non_test_loc_delta": 0,
            "tier_0a_lean_non_thm_defs_delta": 0,
            "tier_0a_lean_theorems_delta": 0,
            "tier_0b_lean_non_thm_defs_delta": 0,
            "tier_0b_lean_theorems_delta": 0,
            "tier_1_rust_non_test_loc_delta": 0,
            "new_tier_1_recovery_edges": 0,
        }

    # Live measurements on repo_root
    t0a_rust = analyze_rust_dir(repo_root, "tcb/wrela-admit/src")
    t1_rust = analyze_rust_dir(repo_root, "runtime/wrela-serve-core/src")
    t0a_lean_paths = [
        p.relative_to(repo_root).as_posix()
        for p in sorted((repo_root / "lean" / "core").rglob("*.lean"))
    ]
    t0a_lean = analyze_lean_files(repo_root, t0a_lean_paths)
    t0b_lean_paths = [
        p.relative_to(repo_root).as_posix()
        for p in sorted((repo_root / "lean" / "targets").rglob("*.lean"))
    ]
    t0b_lean = analyze_lean_files(repo_root, t0b_lean_paths)

    # 1. Identity preservation (when not explicitly allowed by a post-F0 package)
    if not allow_identity_change:
        live_kid, _ = ghh.compute_core_kernel_identity(repo_root)
        live_rt, _ = ghh.compute_runtime_identity(repo_root)
        if live_kid != ledger["identities"]["core_kernel_id"]:
            violations.append(
                {
                    "rule": "core_kernel_id_drift",
                    "expected": ledger["identities"]["core_kernel_id"],
                    "actual": live_kid,
                    "message": f"core_kernel_id drifted ({ledger['identities']['core_kernel_id']} != {live_kid})",
                }
            )
        if live_rt != ledger["identities"]["runtime_id"]:
            violations.append(
                {
                    "rule": "runtime_id_drift",
                    "expected": ledger["identities"]["runtime_id"],
                    "actual": live_rt,
                    "message": f"runtime_id drifted ({ledger['identities']['runtime_id']} != {live_rt})",
                }
            )

    # 2. Numeric budget ceilings
    def check_cap(rule: str, metric: str, actual: int, base: int, delta_allow: int) -> None:
        ceiling = base + delta_allow
        if actual > ceiling:
            violations.append(
                {
                    "rule": rule,
                    "metric": metric,
                    "actual": actual,
                    "baseline": base,
                    "allocated_delta": delta_allow,
                    "ceiling": ceiling,
                    "overrun": actual - ceiling,
                    "message": f"OVER BUDGET [{metric}]: actual={actual} exceeds ceiling={ceiling} (baseline={base}, allocated_delta={delta_allow:+d}, overrun=+{actual - ceiling})",
                }
            )

    check_cap(
        "over_budget_tier_0a_rust_loc",
        "tier_0a_rust_non_test_loc",
        t0a_rust["non_test_loc"],
        base_summary["tier_0a_rust_non_test_loc"],
        alloc["tier_0a_rust_non_test_loc_delta"],
    )
    check_cap(
        "over_budget_tier_1_rust_loc",
        "tier_1_rust_non_test_loc",
        t1_rust["non_test_loc"],
        base_summary["tier_1_rust_non_test_loc"],
        alloc["tier_1_rust_non_test_loc_delta"],
    )
    check_cap(
        "over_budget_tier_0a_lean_defs",
        "tier_0a_lean_non_theorem_defs",
        t0a_lean["non_theorem_defs"],
        base_summary["tier_0a_lean_non_theorem_defs"],
        alloc["tier_0a_lean_non_thm_defs_delta"],
    )
    check_cap(
        "over_budget_tier_0a_lean_theorems",
        "tier_0a_lean_theorems",
        t0a_lean["theorems"],
        base_summary["tier_0a_lean_theorems"],
        alloc["tier_0a_lean_theorems_delta"],
    )
    check_cap(
        "over_budget_tier_0b_lean_defs",
        "tier_0b_lean_non_theorem_defs",
        t0b_lean["non_theorem_defs"],
        base_summary["tier_0b_lean_non_theorem_defs"],
        alloc["tier_0b_lean_non_thm_defs_delta"],
    )
    check_cap(
        "over_budget_tier_0b_lean_theorems",
        "tier_0b_lean_theorems",
        t0b_lean["theorems"],
        base_summary["tier_0b_lean_theorems"],
        alloc.get("tier_0b_lean_theorems_delta", 0),
    )

    # 3. Registered Tier 1 runner state & recovery transitions check
    table = ledger["tier_1"]["runner_state_transition_table"]
    transitions = table["transitions"]
    table_recovery_edges = sum(1 for t in transitions if t.get("kind") == "recovery")
    check_cap(
        "over_budget_tier_1_recovery_edges",
        "tier_1_recovery_edges",
        table_recovery_edges,
        base_summary["tier_1_recovery_edges_count"],
        alloc.get("new_tier_1_recovery_edges", 0),
    )
    registered_enum_bindings = {
        t["enum_binding"] for t in transitions if t.get("enum_binding")
    }
    registered_fn_bindings = {
        t["fn_binding"] for t in transitions if t.get("fn_binding")
    }

    live_enums = extract_tracked_tier1_enums(repo_root)
    for enum_key, variants in live_enums.items():
        for var in variants:
            full_sym = f"{enum_key}::{var}"
            if full_sym not in registered_enum_bindings:
                violations.append(
                    {
                        "rule": "unregistered_tier1_recovery_variant",
                        "symbol": full_sym,
                        "message": f"UNREGISTERED Tier 1 runner state/recovery enum variant: {full_sym} is not registered in complexity_ledger_g4.json runner_state_transition_table",
                    }
                )

    live_recovery_fns = extract_tier1_recovery_fns(repo_root)
    for fn_sym in live_recovery_fns:
        if fn_sym not in registered_fn_bindings:
            violations.append(
                {
                    "rule": "unregistered_tier1_recovery_fn",
                    "symbol": fn_sym,
                    "message": f"UNREGISTERED Tier 1 recovery transition function: {fn_sym} is not registered in complexity_ledger_g4.json runner_state_transition_table",
                }
            )

    # 4. Verify every covering test in the transition table actually exists in runtime/wrela-serve-core/
    live_tests = discover_tier1_tests(repo_root)
    for edge in transitions:
        cov = edge.get("covering_tests", [])
        if not cov:
            violations.append(
                {
                    "rule": "uncovered_transition_edge",
                    "edge_id": edge["edge_id"],
                    "message": f"Tier 1 transition edge '{edge['edge_id']}' lists zero covering tests",
                }
            )
        for tname in cov:
            if tname not in live_tests:
                violations.append(
                    {
                        "rule": "missing_transition_covering_test",
                        "edge_id": edge["edge_id"],
                        "test_name": tname,
                        "message": f"Tier 1 transition edge '{edge['edge_id']}' references nonexistent test '{tname}'",
                    }
                )

    deltas = {
        "tier_0a_rust_non_test_delta": t0a_rust["non_test_loc"] - base_summary["tier_0a_rust_non_test_loc"],
        "tier_0a_lean_defs_delta": t0a_lean["non_theorem_defs"] - base_summary["tier_0a_lean_non_theorem_defs"],
        "tier_0a_lean_theorems_delta": t0a_lean["theorems"] - base_summary["tier_0a_lean_theorems"],
        "tier_0b_lean_defs_delta": t0b_lean["non_theorem_defs"] - base_summary["tier_0b_lean_non_theorem_defs"],
        "tier_0b_lean_theorems_delta": t0b_lean["theorems"] - base_summary["tier_0b_lean_theorems"],
        "tier_1_rust_non_test_delta": t1_rust["non_test_loc"] - base_summary["tier_1_rust_non_test_loc"],
        "tier_1_recovery_edges_delta": table_recovery_edges - base_summary["tier_1_recovery_edges_count"],
    }
    return {
        "ok": len(violations) == 0,
        "package_id": package_id or "AU-00",
        "deltas": deltas,
        "tracked_tier1_enum_variants_checked": sum(len(v) for v in live_enums.values()),
        "tracked_tier1_recovery_fns_checked": len(live_recovery_fns),
        "covering_tests_verified": sum(len(e.get("covering_tests", [])) for e in transitions),
        "violations": violations,
    }


def _make_minimal_sandbox_repo(repo_root: Path, dst_root: Path) -> None:
    """Create a fast lightweight copy of Tier 0A, Tier 0B, and Tier 1 trees for isolated self-tests."""
    for rel_dir in (
        "tcb/wrela-admit",
        "runtime/wrela-serve-core",
        "lean/core",
        "lean/targets",
        "wrela",
        ".cargo",
    ):
        shutil.copytree(repo_root / rel_dir, dst_root / rel_dir)
    for rel_file in (
        "Cargo.toml",
        "Cargo.lock",
        "lake-manifest.json",
        "lakefile.toml",
        "lean-toolchain",
        "tooling/wrela-cli/Cargo.toml",
        "tooling/wrela-dst/Cargo.toml",
        "tooling/wrela-obs/Cargo.toml",
        "tooling/wrela-policy/Cargo.toml",
        "tooling/wrela-sidecars/Cargo.toml",
        "tooling/wrela-spec/Cargo.toml",
    ):
        dst_p = dst_root / rel_file
        dst_p.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(repo_root / rel_file, dst_p)


def run_self_test(repo_root: Path, ledger_path: Path) -> Dict[str, Any]:
    """Exercise clean baseline + all mandatory negative failure modes in an isolated temp copy."""
    ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
    cases: List[Dict[str, Any]] = []

    with tempfile.TemporaryDirectory(prefix="au00_ledger_selftest_") as td:
        sim = Path(td) / "repo"
        _make_minimal_sandbox_repo(repo_root, sim)

        # 0. Clean baseline must PASS
        res0 = check_against_ledger(sim, ledger)
        if not res0["ok"]:
            raise AssertionError(f"clean baseline self-test failed: {res0['violations']}")
        cases.append({"case": "clean_baseline_passes", "passed": True})

        # 1. Deliberately over-budget Tier 0A Rust LOC change -> MUST FAIL with over_budget_tier_0a_rust_loc
        admit_main = sim / "tcb/wrela-admit/src/main.rs"
        orig_admit_main = admit_main.read_text(encoding="utf-8")
        admit_main.write_text(
            orig_admit_main + "\n// simulated over-budget Tier 0A addition\n" + "\n".join(f"fn _over_budget_dummy_{i}() {{}}" for i in range(25)) + "\n",
            encoding="utf-8",
        )
        res1 = check_against_ledger(sim, ledger, allow_identity_change=True)
        rules1 = [v["rule"] for v in res1["violations"]]
        if res1["ok"] or "over_budget_tier_0a_rust_loc" not in rules1:
            raise AssertionError(f"expected over_budget_tier_0a_rust_loc failure, got: {res1}")
        cases.append(
            {
                "case": "over_budget_tier_0a_rust_loc",
                "expected_rule": "over_budget_tier_0a_rust_loc",
                "observed_rules": rules1,
                "diagnostic": next(v["message"] for v in res1["violations"] if v["rule"] == "over_budget_tier_0a_rust_loc"),
                "passed": True,
            }
        )
        admit_main.write_text(orig_admit_main, encoding="utf-8")

        # 2. Deliberately over-budget Tier 1 Rust LOC change -> MUST FAIL with over_budget_tier_1_rust_loc
        serve_lib = sim / "runtime/wrela-serve-core/src/lib.rs"
        orig_serve_lib = serve_lib.read_text(encoding="utf-8")
        serve_lib.write_text(
            orig_serve_lib + "\n" + "\n".join(f"fn _over_budget_t1_{i}() {{}}" for i in range(15)) + "\n",
            encoding="utf-8",
        )
        res2 = check_against_ledger(sim, ledger, allow_identity_change=True)
        rules2 = [v["rule"] for v in res2["violations"]]
        if res2["ok"] or "over_budget_tier_1_rust_loc" not in rules2:
            raise AssertionError(f"expected over_budget_tier_1_rust_loc failure, got: {res2}")
        cases.append(
            {
                "case": "over_budget_tier_1_rust_loc",
                "expected_rule": "over_budget_tier_1_rust_loc",
                "observed_rules": rules2,
                "diagnostic": next(v["message"] for v in res2["violations"] if v["rule"] == "over_budget_tier_1_rust_loc"),
                "passed": True,
            }
        )
        serve_lib.write_text(orig_serve_lib, encoding="utf-8")

        # 3. Deliberately over-budget Tier 0A Lean def addition -> MUST FAIL with over_budget_tier_0a_lean_defs
        grammar_lean = sim / "lean/core/WrelaCore/Grammar.lean"
        orig_grammar = grammar_lean.read_text(encoding="utf-8")
        grammar_lean.write_text(orig_grammar + "\ndef _unbudgetedCoreHelper (x : Nat) : Nat := x + 1\n", encoding="utf-8")
        res3 = check_against_ledger(sim, ledger, allow_identity_change=True)
        rules3 = [v["rule"] for v in res3["violations"]]
        if res3["ok"] or "over_budget_tier_0a_lean_defs" not in rules3:
            raise AssertionError(f"expected over_budget_tier_0a_lean_defs failure, got: {res3}")
        cases.append(
            {
                "case": "over_budget_tier_0a_lean_defs",
                "expected_rule": "over_budget_tier_0a_lean_defs",
                "observed_rules": rules3,
                "diagnostic": next(v["message"] for v in res3["violations"] if v["rule"] == "over_budget_tier_0a_lean_defs"),
                "passed": True,
            }
        )
        grammar_lean.write_text(orig_grammar, encoding="utf-8")

        # 3b. Deliberately over-budget Tier 0B Lean theorem addition -> MUST FAIL with over_budget_tier_0b_lean_theorems
        wasm_lean = sim / "lean/targets/WrelaTargets/Isa/Wasm.lean"
        orig_wasm = wasm_lean.read_text(encoding="utf-8")
        wasm_lean.write_text(orig_wasm + "\ntheorem _unbudgetedTargetTheorem : True := trivial\n", encoding="utf-8")
        res3b = check_against_ledger(sim, ledger, allow_identity_change=True)
        rules3b = [v["rule"] for v in res3b["violations"]]
        if res3b["ok"] or "over_budget_tier_0b_lean_theorems" not in rules3b:
            raise AssertionError(f"expected over_budget_tier_0b_lean_theorems failure, got: {res3b}")
        cases.append(
            {
                "case": "over_budget_tier_0b_lean_theorems",
                "expected_rule": "over_budget_tier_0b_lean_theorems",
                "observed_rules": rules3b,
                "diagnostic": next(v["message"] for v in res3b["violations"] if v["rule"] == "over_budget_tier_0b_lean_theorems"),
                "passed": True,
            }
        )
        wasm_lean.write_text(orig_wasm, encoding="utf-8")

        # 4. New unregistered Tier 1 recovery enum variant -> MUST FAIL with unregistered_tier1_recovery_variant
        ckpt_rs = sim / "runtime/wrela-serve-core/src/checkpoint.rs"
        orig_ckpt = ckpt_rs.read_text(encoding="utf-8")
        needle = "pub enum SwapRecoveryOutcome {\n    Clean,"
        if needle not in orig_ckpt:
            raise RuntimeError("expected SwapRecoveryOutcome needle missing in checkpoint.rs")
        ckpt_rs.write_text(
            orig_ckpt.replace(needle, "pub enum SwapRecoveryOutcome {\n    Clean,\n    UnregisteredBypassRecovery,", 1),
            encoding="utf-8",
        )
        # Use AU-H5 package allocation so LOC does not mask the unregistered recovery variant violation!
        res4 = check_against_ledger(sim, ledger, package_id="AU-H5", allow_identity_change=True)
        rules4 = [v["rule"] for v in res4["violations"]]
        if res4["ok"] or "unregistered_tier1_recovery_variant" not in rules4:
            raise AssertionError(f"expected unregistered_tier1_recovery_variant failure, got: {res4}")
        cases.append(
            {
                "case": "unregistered_tier1_recovery_variant",
                "expected_rule": "unregistered_tier1_recovery_variant",
                "observed_rules": rules4,
                "diagnostic": next(v["message"] for v in res4["violations"] if v["rule"] == "unregistered_tier1_recovery_variant"),
                "passed": True,
            }
        )
        ckpt_rs.write_text(orig_ckpt, encoding="utf-8")

        # 5. New unregistered Tier 1 recovery function -> MUST FAIL with unregistered_tier1_recovery_fn
        res_rs = sim / "runtime/wrela-serve-core/src/resident.rs"
        orig_res = res_rs.read_text(encoding="utf-8")
        res_rs.write_text(
            orig_res + "\npub fn recover_unregistered_emergency_skip() {}\n",
            encoding="utf-8",
        )
        res5 = check_against_ledger(sim, ledger, package_id="AU-H5", allow_identity_change=True)
        rules5 = [v["rule"] for v in res5["violations"]]
        if res5["ok"] or "unregistered_tier1_recovery_fn" not in rules5:
            raise AssertionError(f"expected unregistered_tier1_recovery_fn failure, got: {res5}")
        cases.append(
            {
                "case": "unregistered_tier1_recovery_fn",
                "expected_rule": "unregistered_tier1_recovery_fn",
                "observed_rules": rules5,
                "diagnostic": next(v["message"] for v in res5["violations"] if v["rule"] == "unregistered_tier1_recovery_fn"),
                "passed": True,
            }
        )
        res_rs.write_text(orig_res, encoding="utf-8")

        # 5b. Unregistered restart_and_recover-family function -> MUST FAIL with unregistered_tier1_recovery_fn
        rr_rs = sim / "runtime/wrela-serve-core/src/resident_runner.rs"
        orig_rr = rr_rs.read_text(encoding="utf-8")
        rr_rs.write_text(
            orig_rr + "\npub fn restart_and_recover_unregistered_probe() {}\n",
            encoding="utf-8",
        )
        res5b = check_against_ledger(sim, ledger, package_id="AU-H5", allow_identity_change=True)
        rules5b = [v["rule"] for v in res5b["violations"]]
        if res5b["ok"] or "unregistered_tier1_recovery_fn" not in rules5b:
            raise AssertionError(f"expected unregistered_tier1_recovery_fn for restart_and_recover probe, got: {res5b}")
        cases.append(
            {
                "case": "unregistered_tier1_restart_recovery_fn",
                "expected_rule": "unregistered_tier1_recovery_fn",
                "observed_rules": rules5b,
                "diagnostic": next(v["message"] for v in res5b["violations"] if v["rule"] == "unregistered_tier1_recovery_fn"),
                "passed": True,
            }
        )
        rr_rs.write_text(orig_rr, encoding="utf-8")

        # 6. Nonexistent covering test name -> MUST FAIL with missing_transition_covering_test
        bad_ledger = copy.deepcopy(ledger)
        bad_ledger["tier_1"]["runner_state_transition_table"]["transitions"][0]["covering_tests"].append(
            "nonexistent_ghost_test_name_xyz"
        )
        res6 = check_against_ledger(sim, bad_ledger)
        rules6 = [v["rule"] for v in res6["violations"]]
        if res6["ok"] or "missing_transition_covering_test" not in rules6:
            raise AssertionError(f"expected missing_transition_covering_test failure, got: {res6}")
        cases.append(
            {
                "case": "missing_transition_covering_test",
                "expected_rule": "missing_transition_covering_test",
                "observed_rules": rules6,
                "diagnostic": next(v["message"] for v in res6["violations"] if v["rule"] == "missing_transition_covering_test"),
                "passed": True,
            }
        )

        # 7. Over-budget new Tier 1 recovery edge -> MUST FAIL under AU-00 (0 allowed) and PASS under AU-H5 (6 allowed)
        edge_ledger = copy.deepcopy(ledger)
        edge_ledger["tier_1"]["runner_state_transition_table"]["transitions"].append(
            {
                "edge_id": "T_SIMULATED_EXTRA_RECOVERY_EDGE",
                "subsystem": "resident",
                "kind": "recovery",
                "from_state": "S_COMPACT_CLEAN",
                "trigger": "simulated extra recovery edge",
                "to_state": "S_COMPACT_CLEAN",
                "enum_binding": None,
                "fn_binding": None,
                "invariant": "simulated",
                "covering_tests": ["interrupted_compaction_crash_recovery_every_boundary_idempotent"],
            }
        )
        res7_fail = check_against_ledger(sim, edge_ledger, package_id="AU-00")
        rules7 = [v["rule"] for v in res7_fail["violations"]]
        if res7_fail["ok"] or "over_budget_tier_1_recovery_edges" not in rules7:
            raise AssertionError(f"expected over_budget_tier_1_recovery_edges under AU-00, got: {res7_fail}")
        res7_ok = check_against_ledger(sim, edge_ledger, package_id="AU-H5")
        if not res7_ok["ok"]:
            raise AssertionError(f"expected AU-H5 (6 recovery edges allocated) to allow +1 edge, got: {res7_ok}")
        cases.append(
            {
                "case": "over_budget_tier_1_recovery_edges",
                "expected_rule": "over_budget_tier_1_recovery_edges",
                "observed_rules": rules7,
                "diagnostic": next(v["message"] for v in res7_fail["violations"] if v["rule"] == "over_budget_tier_1_recovery_edges"),
                "passed": True,
            }
        )

        # 8. All 60 clean-break AU packages have valid allocations (and dropped AU-E4 is rejected)
        alloc_keys = set(ledger["budgets_and_allocations"]["per_package_allocations"].keys())
        if len(alloc_keys) != 60 or "AU-E4" in alloc_keys:
            raise AssertionError(f"expected exactly 60 clean-break allocations without AU-E4, got {len(alloc_keys)}")
        for sample_pkg in ("AU-00", "AU-A3", "AU-X6", "AU-P0", "AU-P9", "AU-Y4"):
            res_pkg = check_against_ledger(sim, ledger, package_id=sample_pkg)
            if not res_pkg["ok"]:
                raise AssertionError(f"expected valid allocation for {sample_pkg}, got: {res_pkg}")
        res_e4 = check_against_ledger(sim, ledger, package_id="AU-E4")
        rules_e4 = [v["rule"] for v in res_e4["violations"]]
        if res_e4["ok"] or "unknown_package_allocation" not in rules_e4:
            raise AssertionError(f"expected dropped AU-E4 to fail with unknown_package_allocation, got: {res_e4}")
        cases.append(
            {
                "case": "all_60_packages_allocated_and_dropped_e4_rejected",
                "expected_rule": "unknown_package_allocation",
                "observed_rules": rules_e4,
                "allocated_package_count": len(alloc_keys),
                "passed": True,
            }
        )

    return {
        "ok": True,
        "self_test_passed": len(cases),
        "cases": cases,
    }


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description="Wrela Trusted Complexity Ledger & Budget Gate (AU-00).")
    p.add_argument("--repo-root", type=Path, default=REPO_ROOT)
    p.add_argument("--ledger", type=Path, default=DEFAULT_LEDGER_PATH)
    p.add_argument("--handoff", type=Path, default=DEFAULT_HANDOFF_PATH)
    p.add_argument("--generate", action="store_true", help="Generate/overwrite docs/unification/complexity_ledger_g4.json")
    p.add_argument("--check", action="store_true", help="Verify current repo against complexity ledger ceilings & transitions")
    p.add_argument("--package", help="Optional AU package ID whose approved allocation applies during --check")
    p.add_argument("--allow-identity-change", action="store_true", help="Allow core_kernel_id/runtime_id change (for post-F0 packages)")
    p.add_argument("--self-test", action="store_true", help="Run isolated negative-case self-tests")
    p.add_argument("--json", action="store_true", dest="as_json")
    return p


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = build_parser().parse_args(argv)
    repo_root = args.repo_root.resolve()

    if args.generate:
        ledger = measure_complexity_ledger(repo_root, args.handoff)
        args.ledger.parent.mkdir(parents=True, exist_ok=True)
        args.ledger.write_text(json.dumps(ledger, indent=2) + "\n", encoding="utf-8")
        if args.as_json:
            print(json.dumps(ledger["summary"], indent=2))
        else:
            s = ledger["summary"]
            print(
                f"Generated {args.ledger}: "
                f"T0A Rust={s['tier_0a_rust_non_test_loc']} non-test ({s['tier_0a_rust_total_loc']} total), "
                f"T0A Lean={s['tier_0a_lean_non_theorem_defs']} defs/{s['tier_0a_lean_theorems']} thms, "
                f"T0B Lean={s['tier_0b_lean_non_theorem_defs']} defs/{s['tier_0b_lean_theorems']} thms, "
                f"T1 Rust={s['tier_1_rust_non_test_loc']} non-test ({s['tier_1_rust_total_loc']} total), "
                f"T1 transitions={s['tier_1_normal_edges_count']} normal + {s['tier_1_recovery_edges_count']} recovery"
            )
        return 0

    if args.self_test:
        res = run_self_test(repo_root, args.ledger)
        if args.as_json:
            print(json.dumps(res, indent=2))
        else:
            print(f"au_complexity_ledger --self-test: PASS ({res['self_test_passed']} cases)")
            for c in res["cases"]:
                print(f"  OK  {c['case']}")
        return 0

    if args.check:
        ledger = json.loads(args.ledger.read_text(encoding="utf-8"))
        res = check_against_ledger(
            repo_root,
            ledger,
            package_id=args.package,
            allow_identity_change=args.allow_identity_change,
        )
        if args.as_json:
            print(json.dumps(res, indent=2))
        else:
            status = "PASS" if res["ok"] else "FAIL"
            print(
                f"au_complexity_ledger --check ({res['package_id']}): {status} | "
                f"deltas={res['deltas']} | "
                f"t1_enum_variants={res['tracked_tier1_enum_variants_checked']} "
                f"t1_recovery_fns={res['tracked_tier1_recovery_fns_checked']} "
                f"covering_tests={res['covering_tests_verified']}"
            )
            for v in res["violations"]:
                print(f"  FAIL [{v['rule']}]: {v['message']}", file=sys.stderr)
        return 0 if res["ok"] else 1

    # Default: print summary of current measurements
    ledger = measure_complexity_ledger(repo_root, args.handoff)
    print(json.dumps(ledger["summary"], indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
