#!/usr/bin/env python3
"""PX-01 deterministic contract, golden digest, and 8-domain semantic verifier.

Pure-stdlib verification tool for Wave 0 / PX-01:
  1. Verifies immutability of frozen Tier 0A `wrela/GRAMMAR.md` and `wrela/defaults.wrela`
     against pinned PX-00 SHA-256 digests.
  2. Recomputes every golden SHA-256 digest in
     `docs/expansion/vectors/identities_and_receipts.json` using exact domain-separated
     framing matching `tcb/wrela-admit/src/sha256.rs` and canonical JSON matching
     `tcb/wrela-admit/src/json.rs` & `tcb/wrela-admit/src/cas/records.rs`.
  3. Executes independent Python semantic reference checkers over every positive,
     valid-rejection, and negative fixture across all 8 required domains in
     `docs/expansion/vectors/domain_fixtures.json`, verifying every positive & valid
     rejection case PASSES and every negative case FAILS with its EXACT expected
     violation code.
  4. Unless `--vectors-only` is passed, also validates Slice 1A's
     `docs/expansion/px01_obligation_matrix.json` (all 14 obligations & G0..G4 gates)
     and `docs/expansion/px01_contracts_spec.md` (existence & required contract sections).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import struct
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

sys.dont_write_bytecode = True

PINNED_GRAMMAR_SHA256 = "5080ee16b572b605e60dae1d9d98777758fdc086d3d41dd129abfeba9c5e8f65"
PINNED_DEFAULTS_SHA256 = "a2913ebda207618db61390de448f3665e7a34b81961826b7a4b5f91a1b46ffa8"
PINNED_EMPTY_TARGET_CONE_ID = "0f1159d2c6f0519c489a2bb535267969a8d5c393edf171a478e24b451bfb7245"

REQUIRED_TARGET_PROFILES: Tuple[str, ...] = (
    "rv64im_compact_v1",
    "rv64im_standard_v1",
    "wasm_int_v1_private",
    "wasm_simd128_private",
    "wasm_int_v1_shared_regions_v1",
    "wasm_simd128_shared_regions_v1",
)

REQUIRED_DOMAINS: Tuple[str, ...] = (
    "seats",
    "ledger",
    "stable_filter",
    "keyed_running_sum",
    "cyclic_graph",
    "rle",
    "auction",
    "worker",
)

REQUIRED_RLE_CASES: Tuple[str, ...] = (
    "rle_impossible_1024_512",
    "rle_exact_511_511",
    "rle_corrected_1024_1024",
)

REQUIRED_14_OBLIGATIONS: Dict[str, Tuple[str, ...]] = {
    "domain": ("domain",),
    "totality": ("totality", "total"),
    "non_vacuity": ("non_vacuity", "non-vacuity", "nonvacuity", "non vacuity"),
    "unreachable_guards": ("unreachable_guards", "unreachable guards", "unreachable"),
    "rejection": ("rejection", "reject"),
    "linearity": ("linearity", "linear", "ownership"),
    "effects": ("effects", "effect"),
    "secrecy": ("secrecy", "secret", "noninterference", "release"),
    "productivity": ("productivity", "productive"),
    "round_trips": ("round_trips", "round-trips", "roundtrips", "round trip", "round_trip", "birel"),
    "recovery": ("recovery", "recover", "self_stab", "crash"),
    "reflection": ("reflection", "reflect", "stratified"),
    "stochastic": ("stochastic", "probability", "prob", "dist"),
    "budgets": ("budgets", "budget", "cost"),
}

REQUIRED_GATES: Tuple[str, ...] = ("G0", "G1", "G2", "G3", "G4")

U64_MAX = (1 << 64) - 1


# ---------------------------------------------------------------------------
# Exact Tier 0A SHA-256 framing & canonical JSON helpers
# ---------------------------------------------------------------------------

def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def update_domain(h: "hashlib._Hash", tag: str) -> None:
    raw = tag.encode("utf-8")
    h.update(b"\x00" + struct.pack(">Q", len(raw)) + raw)


def update_len_prefixed(h: "hashlib._Hash", data: bytes) -> None:
    h.update(b"\x01" + struct.pack(">Q", len(data)) + data)


def dom_hash(domain: str, *parts: bytes) -> str:
    h = hashlib.sha256()
    update_domain(h, domain)
    for part in parts:
        update_len_prefixed(h, part)
    return h.hexdigest()


def canonical_json_bytes(obj: Any) -> bytes:
    """Matches `tcb/wrela-admit/src/json.rs` (`JsonValue::to_canonical_string`)."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def checksummed_head_sha256(slot_key: str, record_digest_hex: str) -> str:
    """Matches `tcb/wrela-admit/src/cas/records.rs` (`ChecksummedHead::compute_checksum`)."""
    return dom_hash("wrela.cas.head.v1", slot_key.encode("utf-8"), bytes.fromhex(record_digest_hex))


def canonicalize_behavior_source(raw_source: str, imported_semantic_digests: Dict[str, str]) -> str:
    """Reference canonicalizer for PX-01 behavior identity invariance vectors.

    Strips `#` and `//` comments, strips `label "..."` clauses, strips `deploy <name> { ... }`
    blocks, normalizes whitespace deterministically, and prepends sorted pinned
    `import <pkg> @ <semantic_digest>` bindings.
    """
    # 1. Strip line comments (# and //) outside string literals
    lines_no_comments: List[str] = []
    for line in raw_source.splitlines():
        in_str = False
        esc = False
        out_chars: List[str] = []
        i = 0
        while i < len(line):
            ch = line[i]
            if in_str:
                out_chars.append(ch)
                if esc:
                    esc = False
                elif ch == "\\":
                    esc = True
                elif ch == '"':
                    in_str = False
                i += 1
            else:
                if ch == '"':
                    in_str = True
                    out_chars.append(ch)
                    i += 1
                elif ch == "#" or (ch == "/" and i + 1 < len(line) and line[i + 1] == "/"):
                    break
                else:
                    out_chars.append(ch)
                    i += 1
        lines_no_comments.append("".join(out_chars))
    text = "\n".join(lines_no_comments)

    # 2. Strip `deploy <ident> { ... }` top-level blocks (brace-balanced)
    result_parts: List[str] = []
    idx = 0
    deploy_re = re.compile(r"\bdeploy\s+[A-Za-z_][A-Za-z0-9_]*\s*\{")
    while idx < len(text):
        m = deploy_re.search(text, idx)
        if not m:
            result_parts.append(text[idx:])
            break
        result_parts.append(text[idx : m.start()])
        depth = 1
        j = m.end()
        while j < len(text) and depth > 0:
            if text[j] == "{":
                depth += 1
            elif text[j] == "}":
                depth -= 1
            j += 1
        idx = j
    text = "".join(result_parts)

    # 3. Strip `label "..."` annotations
    text = re.sub(r'\blabel\s+"(?:\\.|[^"\\])*"', "", text)

    # 4. Normalize whitespace to single spaces while preserving token boundaries
    normalized_body = " ".join(text.split())

    # 5. Prepend sorted pinned imported semantic digests
    pin_lines = [
        f"import {pkg} @ {imported_semantic_digests[pkg]}"
        for pkg in sorted(imported_semantic_digests.keys())
    ]
    if pin_lines:
        return "\n".join(pin_lines) + "\n" + normalized_body
    return normalized_body


def normalize_deploy_constraints(raw: Dict[str, Any]) -> Dict[str, Any]:
    """Deterministically normalizes deploy constraints (sorted targets, canonical keys)."""
    out = json.loads(json.dumps(raw))
    if "targets" in out and isinstance(out["targets"], list):
        out["targets"] = sorted(set(out["targets"]))
    if "required_host_capabilities" in out and isinstance(out["required_host_capabilities"], list):
        out["required_host_capabilities"] = sorted(set(out["required_host_capabilities"]))
    return out


def encode_abi_wire_frame(frame_kind: str, fields: Dict[str, Any]) -> bytes:
    """Deterministic little-endian canonical ABI wire encoder matching PX-01 vectors."""
    if frame_kind == "abi_v2_seats_reserve_request":
        return struct.pack(
            "<4sHHQIIQ",
            fields["magic"].encode("ascii"),
            fields["version"],
            fields["op"],
            fields["epoch"],
            fields["payload_len"],
            fields["flags"],
            fields["taken_mask"],
        )
    if frame_kind == "abi_v2_seats_reserve_reply":
        return struct.pack(
            "<4sHHQIIQQ",
            fields["magic"].encode("ascii"),
            fields["version"],
            fields["status"],
            fields["epoch"],
            fields["reply_len"],
            fields["effect_count"],
            fields["seat"],
            fields["next_taken_mask"],
        )
    if frame_kind == "abi_v2_seats_checkpoint":
        seats = sorted(fields["taken_seats"])
        header = struct.pack(
            "<4sHHQII",
            fields["magic"].encode("ascii"),
            fields["version"],
            fields["schema_tag"],
            fields["epoch"],
            len(seats),
            fields["reserved"],
        )
        return header + b"".join(struct.pack("<Q", s) for s in seats)
    if frame_kind == "abi_v2_private_wasm_frame_header":
        return struct.pack(
            "<4sHHII",
            fields["magic"].encode("ascii"),
            fields["version"],
            fields["mode"],
            fields["payload_len"],
            fields["state_len"],
        )
    if frame_kind == "abi_v2_shared_regions_descriptor":
        return struct.pack(
            "<4sHHQIIIIIIII",
            fields["magic"].encode("ascii"),
            fields["version"],
            fields["worker_id"],
            fields["generation"],
            fields["input_base"],
            fields["input_len"],
            fields["output_base"],
            fields["output_len"],
            fields["scratch_base"],
            fields["scratch_len"],
            fields["row_start"],
            fields["row_end"],
        )
    raise ValueError(f"unknown ABI wire frame kind: {frame_kind}")


# ---------------------------------------------------------------------------
# Part 1: Verify wrela/ immutability
# ---------------------------------------------------------------------------

def verify_wrela_immutability(repo_root: Path) -> Dict[str, Any]:
    errors: List[str] = []
    grammar_path = repo_root / "wrela" / "GRAMMAR.md"
    defaults_path = repo_root / "wrela" / "defaults.wrela"

    if not grammar_path.is_file():
        errors.append(f"missing {grammar_path}")
        grammar_sha = ""
    else:
        grammar_sha = sha256_hex(grammar_path.read_bytes())
        if grammar_sha != PINNED_GRAMMAR_SHA256:
            errors.append(
                f"wrela/GRAMMAR.md SHA-256 drifted: got {grammar_sha}, expected {PINNED_GRAMMAR_SHA256}"
            )

    if not defaults_path.is_file():
        errors.append(f"missing {defaults_path}")
        defaults_sha = ""
    else:
        defaults_sha = sha256_hex(defaults_path.read_bytes())
        if defaults_sha != PINNED_DEFAULTS_SHA256:
            errors.append(
                f"wrela/defaults.wrela SHA-256 drifted: got {defaults_sha}, expected {PINNED_DEFAULTS_SHA256}"
            )

    # Also verify our Python Hasher reproduces Rust TargetConeId::empty()
    h = hashlib.sha256()
    update_domain(h, "wrela.target_cone.v1")
    h.update(struct.pack("<Q", 0))
    empty_cone = h.hexdigest()
    if empty_cone != PINNED_EMPTY_TARGET_CONE_ID:
        errors.append(
            f"empty_target_cone_id framing mismatch: got {empty_cone}, expected {PINNED_EMPTY_TARGET_CONE_ID}"
        )

    return {
        "ok": not errors,
        "errors": errors,
        "grammar_sha256": grammar_sha,
        "defaults_sha256": defaults_sha,
        "empty_target_cone_id": empty_cone,
    }


# ---------------------------------------------------------------------------
# Part 2: Verify identities_and_receipts.json
# ---------------------------------------------------------------------------

def verify_identities_and_receipts(repo_root: Path) -> Dict[str, Any]:
    vec_path = repo_root / "docs" / "expansion" / "vectors" / "identities_and_receipts.json"
    errors: List[str] = []
    digests_checked = 0

    if not vec_path.is_file():
        return {"ok": False, "errors": [f"missing {vec_path}"], "digests_checked": 0}

    data = json.loads(vec_path.read_text(encoding="utf-8"))
    defaults_bytes = (repo_root / "wrela" / "defaults.wrela").read_bytes()

    # 2.0 Framing sanity check
    framing = data.get("framing_rules", {})
    if framing.get("empty_target_cone_id_sha256") != PINNED_EMPTY_TARGET_CONE_ID:
        errors.append("framing_rules.empty_target_cone_id_sha256 mismatch")
    else:
        digests_checked += 1
    if framing.get("defaults_wrela_sha256") != PINNED_DEFAULTS_SHA256:
        errors.append("framing_rules.defaults_wrela_sha256 mismatch")
    else:
        digests_checked += 1
    if framing.get("grammar_md_sha256") != PINNED_GRAMMAR_SHA256:
        errors.append("framing_rules.grammar_md_sha256 mismatch")
    else:
        digests_checked += 1

    # 2.1 BehaviorId vectors
    beh_map: Dict[str, str] = {}
    for entry in data.get("behavior_id_vectors", []):
        vid = entry["id"]
        domain = entry["domain"]
        expected = entry["behavior_id"]
        if domain == "wrela.behavior.v2":
            canon_computed = canonicalize_behavior_source(
                entry["raw_source"], entry.get("imported_semantic_digests", {})
            )
            if canon_computed != entry["canonical_behavior"]:
                errors.append(
                    f"behavior_id[{vid}]: canonical_behavior mismatch:\n"
                    f"  computed: {canon_computed!r}\n  stored:   {entry['canonical_behavior']!r}"
                )
            actual = dom_hash(domain, defaults_bytes, canon_computed.encode("utf-8"))
        elif domain == "wrela.behavior.v3":
            tlv_words = entry["behavior_tlv_u64_words"]
            tlv_bytes = b"".join(struct.pack("<Q", w) for w in tlv_words)
            if tlv_bytes.hex() != entry["behavior_tlv_hex"]:
                errors.append(f"behavior_id[{vid}]: behavior_tlv_hex mismatch")
            actual = dom_hash(domain, defaults_bytes, tlv_bytes)
        else:
            errors.append(f"behavior_id[{vid}]: unexpected domain '{domain}'")
            continue
        if actual != expected:
            errors.append(f"behavior_id[{vid}]: SHA-256 mismatch: computed {actual} != stored {expected}")
        else:
            digests_checked += 1
        beh_map[vid] = actual

    for pair in data.get("behavior_id_assertions", {}).get("must_equal", []):
        a, b = pair["a"], pair["b"]
        if beh_map.get(a) != beh_map.get(b):
            errors.append(f"behavior_id must_equal failed: {a} ({beh_map.get(a)}) != {b} ({beh_map.get(b)})")
    for pair in data.get("behavior_id_assertions", {}).get("must_differ", []):
        a, b = pair["a"], pair["b"]
        if beh_map.get(a) == beh_map.get(b):
            errors.append(f"behavior_id must_differ failed: {a} == {b} ({beh_map.get(a)})")

    # 2.2 DeployId vectors
    dep_map: Dict[str, str] = {}
    for entry in data.get("deploy_id_vectors", []):
        vid = entry["id"]
        domain = entry["domain"]
        if domain != "wrela.deploy.v2":
            errors.append(f"deploy_id[{vid}]: expected domain wrela.deploy.v2, got {domain}")
            continue
        beh_ref = entry["behavior_id_ref"]
        beh_hex = beh_map.get(beh_ref, entry["behavior_id"])
        if beh_hex != entry["behavior_id"]:
            errors.append(f"deploy_id[{vid}]: behavior_id_ref '{beh_ref}' mismatch")
        norm = normalize_deploy_constraints(entry["raw_constraints"])
        if norm != entry["normalized_constraints"]:
            errors.append(f"deploy_id[{vid}]: normalized_constraints mismatch")
        actual = dom_hash(domain, bytes.fromhex(beh_hex), canonical_json_bytes(norm))
        if actual != entry["deploy_id"]:
            errors.append(f"deploy_id[{vid}]: SHA-256 mismatch: computed {actual} != stored {entry['deploy_id']}")
        else:
            digests_checked += 1
        dep_map[vid] = actual

    for pair in data.get("deploy_id_assertions", {}).get("must_equal", []):
        a, b = pair["a"], pair["b"]
        if dep_map.get(a) != dep_map.get(b):
            errors.append(f"deploy_id must_equal failed: {a} != {b}")
    for pair in data.get("deploy_id_assertions", {}).get("must_differ", []):
        a, b = pair["a"], pair["b"]
        if dep_map.get(a) == dep_map.get(b):
            errors.append(f"deploy_id must_differ failed: {a} == {b}")

    # 2.3 TargetId vectors (all 6 required profiles)
    tgt_map: Dict[str, str] = {}
    for entry in data.get("target_id_vectors", []):
        name = entry["profile_name"]
        domain = entry["domain"]
        if domain != "wrela.target.v1":
            errors.append(f"target_id[{name}]: expected domain wrela.target.v1, got {domain}")
            continue
        desc = entry["descriptor"]
        for req_key in (
            "schema_version",
            "profile_name",
            "architecture",
            "isa_profile",
            "artifact_format",
            "guest_abi",
            "memory_mode",
            "memory_layout_limits",
            "required_engine_features",
            "observation_model_version",
            "cost_model_version",
        ):
            if req_key not in desc:
                errors.append(f"target_id[{name}]: missing required descriptor field '{req_key}'")
        actual = dom_hash(domain, canonical_json_bytes(desc))
        if actual != entry["target_id"]:
            errors.append(f"target_id[{name}]: SHA-256 mismatch: computed {actual} != stored {entry['target_id']}")
        else:
            digests_checked += 1
        tgt_map[name] = actual

    for req_prof in REQUIRED_TARGET_PROFILES:
        if req_prof not in tgt_map:
            errors.append(f"missing required TargetId profile '{req_prof}'")
    if len(set(tgt_map.values())) != len(tgt_map):
        errors.append("TargetId collision detected among target profiles")

    # 2.4 ExecutionPlanId vectors
    plan_map: Dict[str, str] = {}
    seen_kinds: Set[str] = set()
    for entry in data.get("execution_plan_id_vectors", []):
        pid = entry["id"]
        domain = entry["domain"]
        if domain != "wrela.exec_plan.v1":
            errors.append(f"exec_plan_id[{pid}]: expected domain wrela.exec_plan.v1, got {domain}")
            continue
        desc = entry["descriptor"]
        kind = desc.get("kind")
        seen_kinds.add(kind)
        if kind == "serial" and desc.get("components"):
            errors.append(f"exec_plan_id[{pid}]: serial base case must have empty components (no self-reference)")
        actual = dom_hash(domain, canonical_json_bytes(desc))
        if actual != entry["execution_plan_id"]:
            errors.append(
                f"exec_plan_id[{pid}]: SHA-256 mismatch: computed {actual} != stored {entry['execution_plan_id']}"
            )
        else:
            digests_checked += 1
        plan_map[pid] = actual

    for req_kind in ("serial", "parallel_private", "shared_regions_v1"):
        if req_kind not in seen_kinds:
            errors.append(f"missing required ExecutionPlanId kind '{req_kind}'")
    if len(set(plan_map.values())) != len(plan_map):
        errors.append("ExecutionPlanId collision detected")

    # 2.5 Canonical ABI wire frames
    abi_frames_checked = 0
    for entry in data.get("abi_wire_frame_vectors", []):
        fid = entry["id"]
        raw = encode_abi_wire_frame(entry["frame_kind"], entry["decoded_fields"])
        if len(raw) != entry["byte_len"]:
            errors.append(f"abi_frame[{fid}]: byte_len mismatch ({len(raw)} != {entry['byte_len']})")
        if raw.hex() != entry["hex_bytes"]:
            errors.append(f"abi_frame[{fid}]: hex_bytes mismatch")
        actual_sha = sha256_hex(raw)
        if actual_sha != entry["sha256"]:
            errors.append(f"abi_frame[{fid}]: SHA-256 mismatch: computed {actual_sha} != stored {entry['sha256']}")
        else:
            digests_checked += 1
            abi_frames_checked += 1
        # Extra half-open disjointness check for shared_regions descriptor
        if entry["frame_kind"] == "abi_v2_shared_regions_descriptor":
            f = entry["decoded_fields"]
            intervals = [
                ("input", f["input_base"], f["input_base"] + f["input_len"]),
                ("output", f["output_base"], f["output_base"] + f["output_len"]),
                ("scratch", f["scratch_base"], f["scratch_base"] + f["scratch_len"]),
            ]
            mem_limit = entry["memory_ceiling_bytes"]
            for nm, lo, hi in intervals:
                if not (0 <= lo < hi <= mem_limit):
                    errors.append(f"abi_frame[{fid}]: interval {nm} [{lo},{hi}) outside [0,{mem_limit})")
            for i in range(len(intervals)):
                for j in range(i + 1, len(intervals)):
                    n1, a1, b1 = intervals[i]
                    n2, a2, b2 = intervals[j]
                    if max(a1, a2) < min(b1, b2):
                        errors.append(f"abi_frame[{fid}]: overlapping intervals {n1} and {n2}")

    # 2.6 Receipts & Manifests
    rm = data.get("receipt_and_manifest_vectors", {})

    # Legacy ReceiptBody v2
    legacy_v2 = rm.get("legacy_receipt_body_v2_rv64")
    if not legacy_v2:
        errors.append("missing legacy_receipt_body_v2_rv64 compatibility vector")
    else:
        body = legacy_v2["body"]
        if body.get("record_type") != "receipt_body" or body.get("schema_version") != 2:
            errors.append("legacy_receipt_body_v2_rv64 must have record_type='receipt_body' and schema_version=2")
        if body.get("kernels_ok") != 6 or body.get("kernels_total") != 6 or not body.get("sandboxed"):
            errors.append("legacy_receipt_body_v2_rv64 must assert 6/6 sandboxed quorum")
        actual_rid = sha256_hex(canonical_json_bytes(body))
        if actual_rid != legacy_v2["receipt_id"]:
            errors.append(f"legacy_v2 receipt_id mismatch: {actual_rid} != {legacy_v2['receipt_id']}")
        else:
            digests_checked += 1
        head = legacy_v2["checksummed_head"]
        actual_hsha = checksummed_head_sha256(head["slot_key"], head["record_digest"])
        if actual_hsha != head["head_sha256"]:
            errors.append(f"legacy_v2 head_sha256 mismatch: {actual_hsha} != {head['head_sha256']}")
        else:
            digests_checked += 1

    # ReceiptBody v3 vectors
    v3_receipts: Dict[str, Dict[str, Any]] = {}
    for entry in rm.get("receipt_body_v3_vectors", []):
        vid = entry["id"]
        body = entry["body"]
        if body.get("record_type") != "receipt_body" or body.get("schema_version") != 3:
            errors.append(f"receipt_v3[{vid}]: must have record_type='receipt_body' and schema_version=3")
        if body.get("kernels_ok") != 6 or body.get("kernels_total") != 6 or not body.get("sandboxed"):
            errors.append(f"receipt_v3[{vid}]: must assert 6/6 sandboxed quorum")
        # Cross-link check against TargetId and ExecutionPlanId
        tref = entry.get("target_profile_ref")
        if tref and tgt_map.get(tref) != body.get("target_id"):
            errors.append(f"receipt_v3[{vid}]: target_id does not match target_id_vectors[{tref}]")
        pref = entry.get("execution_plan_ref")
        if pref and plan_map.get(pref) != body.get("execution_plan_id"):
            errors.append(f"receipt_v3[{vid}]: execution_plan_id does not match execution_plan_id_vectors[{pref}]")
        actual_rid = sha256_hex(canonical_json_bytes(body))
        if actual_rid != entry["receipt_id"]:
            errors.append(f"receipt_v3[{vid}]: receipt_id mismatch: {actual_rid} != {entry['receipt_id']}")
        else:
            digests_checked += 1
        v3_receipts[vid] = {"receipt_id": actual_rid, "body": body}

    # Verify cross-target portability pair shares identical behavior_id with distinct target_id/receipt_id
    r_rv64 = v3_receipts.get("receipt_v3_rv64_compact_seats")
    r_wasm = v3_receipts.get("receipt_v3_wasm_int_private_seats")
    if not (r_rv64 and r_wasm):
        errors.append("missing paired RV64 + Wasm v3 seats receipts")
    else:
        if r_rv64["body"]["behavior_id"] != r_wasm["body"]["behavior_id"]:
            errors.append("paired RV64 and Wasm seats v3 receipts must share identical behavior_id")
        if r_rv64["body"]["target_id"] == r_wasm["body"]["target_id"]:
            errors.append("paired RV64 and Wasm seats v3 receipts must have distinct target_id")
        if r_rv64["receipt_id"] == r_wasm["receipt_id"]:
            errors.append("paired RV64 and Wasm seats v3 receipts must have distinct receipt_id")

    # SpecStdlibManifest v1
    spec_stdlib = rm.get("spec_stdlib_manifest_v1")
    if not spec_stdlib:
        errors.append("missing spec_stdlib_manifest_v1")
    else:
        m = spec_stdlib["manifest"]
        if m.get("record_type") != "spec_stdlib_manifest" or m.get("schema_version") != 1:
            errors.append("spec_stdlib_manifest_v1 schema mismatch")
        # Check DAG topological order
        seen_mods: Set[str] = set()
        for mod in m.get("modules", []):
            for dep in mod.get("deps", []):
                if dep not in seen_mods:
                    errors.append(f"spec_stdlib_manifest_v1 DAG violation: {mod['name']} depends on unseen {dep}")
            seen_mods.add(mod["name"])
        actual_mid = dom_hash("wrela.spec_stdlib.v1", canonical_json_bytes(m))
        if actual_mid != spec_stdlib["manifest_id"]:
            errors.append(f"spec_stdlib_manifest_v1 digest mismatch: {actual_mid} != {spec_stdlib['manifest_id']}")
        else:
            digests_checked += 1
        head = spec_stdlib["checksummed_head"]
        if head["slot_key"] != "stdlib":
            errors.append("spec_stdlib_manifest_v1 must bind to head slot 'stdlib'")
        actual_hsha = checksummed_head_sha256(head["slot_key"], head["record_digest"])
        if actual_hsha != head["head_sha256"]:
            errors.append(f"spec_stdlib_manifest_v1 head_sha256 mismatch")
        else:
            digests_checked += 1

    # ProoflibManifest v1 + non-invalidation check
    prooflib = rm.get("prooflib_manifest_v1")
    if not prooflib:
        errors.append("missing prooflib_manifest_v1")
    else:
        m = prooflib["manifest"]
        if m.get("record_type") != "prooflib_manifest" or m.get("schema_version") != 1:
            errors.append("prooflib_manifest_v1 schema mismatch")
        if m.get("provenance_only") is not True:
            errors.append("prooflib_manifest_v1 must set provenance_only=true")
        seen_mods = set()
        for mod in m.get("modules", []):
            for dep in mod.get("deps", []):
                if dep not in seen_mods:
                    errors.append(f"prooflib_manifest_v1 DAG violation: {mod['module_name']} depends on unseen {dep}")
            seen_mods.add(mod["module_name"])
        actual_mid = dom_hash("wrela.prooflib.v1", canonical_json_bytes(m))
        if actual_mid != prooflib["manifest_id"]:
            errors.append(f"prooflib_manifest_v1 digest mismatch: {actual_mid} != {prooflib['manifest_id']}")
        else:
            digests_checked += 1
        head = prooflib["checksummed_head"]
        if head["slot_key"] != "prooflib":
            errors.append("prooflib_manifest_v1 must bind to head slot 'prooflib'")
        actual_hsha = checksummed_head_sha256(head["slot_key"], head["record_digest"])
        if actual_hsha != head["head_sha256"]:
            errors.append("prooflib_manifest_v1 head_sha256 mismatch")
        else:
            digests_checked += 1

        # Verify updated ProoflibManifest changes manifest_id without invalidating prior receipt
        upd = prooflib.get("updated_manifest_non_invalidating")
        if not upd:
            errors.append("missing prooflib_manifest_v1.updated_manifest_non_invalidating")
        else:
            actual_upd = dom_hash("wrela.prooflib.v1", canonical_json_bytes(upd["manifest"]))
            if actual_upd != upd["manifest_id"]:
                errors.append("prooflib updated_manifest_non_invalidating digest mismatch")
            elif actual_upd == actual_mid:
                errors.append("prooflib updated_manifest_non_invalidating must have distinct manifest_id")
            else:
                digests_checked += 1
            if upd.get("prior_receipt_id_unchanged") != v3_receipts.get("receipt_v3_rv64_compact_seats", {}).get(
                "receipt_id"
            ):
                errors.append("prooflib update check failed to reference unchanged prior receipt_id")

    return {
        "ok": not errors,
        "errors": errors,
        "digests_checked": digests_checked,
        "behavior_vectors": len(beh_map),
        "deploy_vectors": len(dep_map),
        "target_vectors": len(tgt_map),
        "exec_plan_vectors": len(plan_map),
        "abi_frames": abi_frames_checked,
        "v3_receipts": len(v3_receipts),
    }


# ---------------------------------------------------------------------------
# Part 3: Independent Python semantic reference checkers for ALL 8 domains
# ---------------------------------------------------------------------------

def check_seats_case(case: Dict[str, Any]) -> List[str]:
    violations: List[str] = []
    cap = 64
    op = case["op"]
    pre = case["pre_state"]
    out = case["outcome"]
    taken_pre = set(pre["taken"])
    aux_pre = pre.get("aux_state", {})
    post = out["post_state"]
    taken_post = set(post["taken"])
    aux_post = post.get("aux_state", {})
    effects = out.get("effects", [])
    status = out["status"]

    if aux_post != aux_pre:
        violations.append("FRAME_VIOLATION")

    if op == "reserve":
        free = [s for s in range(cap) if s not in taken_pre]
        if free:
            expected_seat = min(free)
            if status != "ok":
                violations.append("SEATS_OVER_REJECTION")
            else:
                seat = out.get("result")
                if seat not in free:
                    violations.append("SEATS_INVALID_SEAT")
                elif seat != expected_seat:
                    violations.append("SEATS_TIE_POLICY_VIOLATION")
                if taken_post != (taken_pre | {seat}):
                    violations.append("SEATS_POST_STATE_MISMATCH")
            if effects:
                violations.append("UNEXPECTED_EFFECT")
        else:
            if status != "reject" or out.get("reject_reason") != "Full":
                violations.append("SEATS_MISSING_FULL_REJECTION")
            if taken_post != taken_pre:
                violations.append("REJECT_STATE_MUTATION")
            if effects:
                violations.append("REJECT_SPURIOUS_EFFECT")
    elif op == "release":
        s = case["args"]["seat"]
        if 0 <= s < cap and s in taken_pre:
            if status != "ok":
                violations.append("SEATS_OVER_REJECTION")
            elif taken_post != (taken_pre - {s}):
                violations.append("SEATS_POST_STATE_MISMATCH")
            if effects:
                violations.append("UNEXPECTED_EFFECT")
        else:
            if status != "reject" or out.get("reject_reason") != "NotTaken":
                violations.append("SEATS_MISSING_NOT_TAKEN_REJECTION")
            if taken_post != taken_pre:
                violations.append("REJECT_STATE_MUTATION")
            if effects:
                violations.append("REJECT_SPURIOUS_EFFECT")
    else:
        violations.append("UNKNOWN_OP")
    return violations


def check_ledger_case(case: Dict[str, Any]) -> List[str]:
    violations: List[str] = []
    if case.get("check_kind") == "invariant_ast_check":
        expr = case["invariant_expr"].replace(" ", "")
        # Historical tautology detector: `lhs == rhs` with identical side and no old() or prime
        if "==" in expr:
            lhs, rhs = expr.split("==", 1)
            if lhs == rhs and "old(" not in expr and "'" not in expr:
                violations.append("LEDGER_VACUOUS_CONSERVATION_TAUTOLOGY")
        return violations

    bal_pre: List[int] = case["pre_state"]["balance"]
    args = case["args"]
    src, dst, amt = args["src"], args["dst"], args["amt"]
    out = case["outcome"]
    bal_post: List[int] = out["post_state"]["balance"]
    status = out["status"]
    effects = out.get("effects", [])

    accounts = len(bal_pre)
    valid_domain = (
        0 <= src < accounts
        and 0 <= dst < accounts
        and src != dst
        and 0 <= amt <= bal_pre[src]
        and (bal_pre[dst] + amt) <= U64_MAX
    )

    if len(bal_post) != accounts:
        violations.append("LEDGER_SHAPE_MISMATCH")
        return violations

    # Exact mathematical conservation (arbitrary-precision Python ints, never modular!)
    if sum(bal_post) != sum(bal_pre):
        violations.append("LEDGER_CONSERVATION_VIOLATION")

    if valid_domain:
        if status != "ok":
            violations.append("LEDGER_OVER_REJECTION")
        else:
            # Closed frame check for accounts outside {src, dst}
            for idx in range(accounts):
                if idx not in (src, dst) and bal_post[idx] != bal_pre[idx]:
                    violations.append("LEDGER_FRAME_VIOLATION")
                    break
            if bal_post[src] != bal_pre[src] - amt or bal_post[dst] != bal_pre[dst] + amt:
                violations.append("LEDGER_DELTA_MISMATCH")
        if effects:
            violations.append("UNEXPECTED_EFFECT")
    else:
        if status == "ok":
            if src == dst:
                violations.append("LEDGER_SELF_TRANSFER_ACCEPTED")
            elif amt > bal_pre[src]:
                violations.append("LEDGER_INSUFFICIENT_FUNDS_ACCEPTED")
            elif bal_pre[dst] + amt > U64_MAX:
                violations.append("LEDGER_OVERFLOW_ACCEPTED")
            else:
                violations.append("LEDGER_INVALID_DOMAIN_ACCEPTED")
        else:
            if bal_post != bal_pre:
                violations.append("REJECT_STATE_MUTATION")
            if effects:
                violations.append("REJECT_SPURIOUS_EFFECT")
    return violations


def check_stable_filter_case(case: Dict[str, Any]) -> List[str]:
    violations: List[str] = []
    data: List[int] = case["input"]["data"]
    threshold: int = case["input"]["threshold"]
    got: List[int] = case["outcome"]["out"]

    if not (1 <= len(data) <= 1024) or any(not (0 <= b <= 255) for b in data):
        violations.append("FILTER_INPUT_DOMAIN_ERROR")
        return violations
    if not (0 <= threshold <= 255):
        violations.append("FILTER_THRESHOLD_DOMAIN_ERROR")
        return violations

    expected = [b for b in data if b >= threshold]
    if got != expected:
        if any(b < threshold for b in got):
            violations.append("FILTER_PREDICATE_VIOLATION")
        elif sorted(got) == sorted(expected):
            violations.append("FILTER_ORDER_VIOLATION")
        elif len(got) < len(expected) and set(got) == set(expected) and len(got) == len(set(got)):
            violations.append("FILTER_DUPLICATES_LOST")
        else:
            violations.append("FILTER_LENGTH_OR_ELEMENT_DROPPED")
    return violations


def check_keyed_running_sum_case(case: Dict[str, Any]) -> List[str]:
    violations: List[str] = []
    buckets = 64
    max_diff = 1_000_000
    max_total = 1_000_000_000_000

    # Reconstruct exact logical history view if prior history is provided
    history: List[Dict[str, int]] = case.get("prior_accepted_history", [])
    history_totals: Dict[int, int] = {}
    for entry in history:
        history_totals[entry["key"]] = history_totals.get(entry["key"], 0) + entry["diff"]

    initial_totals = {int(k): int(v) for k, v in case["pre_state"]["totals"].items()}
    if history and initial_totals != {k: v for k, v in history_totals.items() if v != 0}:
        violations.append("DBSP_PRE_STATE_HISTORY_DIVERGENCE")

    delta: List[Dict[str, int]] = case["input"]["delta"]
    out = case["outcome"]
    status = out["status"]

    # Validate chunk domain
    domain_ok = 1 <= len(delta) <= 256
    proj_totals = dict(initial_totals)
    if domain_ok:
        for e in delta:
            if not (0 <= e["key"] < buckets) or abs(e["diff"]) > max_diff:
                domain_ok = False
                break
            proj_totals[e["key"]] = proj_totals.get(e["key"], 0) + e["diff"]
        if domain_ok and any(abs(v) > max_total for v in proj_totals.values()):
            domain_ok = False

    if not domain_ok:
        if status != "reject":
            violations.append("DBSP_INVALID_CHUNK_ACCEPTED")
        post_totals = {int(k): int(v) for k, v in out["post_state"]["totals"].items() if int(v) != 0}
        clean_pre = {k: v for k, v in initial_totals.items() if v != 0}
        if post_totals != clean_pre:
            violations.append("REJECT_STATE_MUTATION")
        return violations

    if status != "ok":
        violations.append("DBSP_OVER_REJECTION")
        return violations

    # Compute exact ordered per-entry prefix sums
    running = dict(initial_totals)
    expected_out: List[Dict[str, int]] = []
    for e in delta:
        k = e["key"]
        running[k] = running.get(k, 0) + e["diff"]
        expected_out.append({"key": k, "diff": running[k]})

    got_out = out["out"]
    post_totals = {int(k): int(v) for k, v in out["post_state"]["totals"].items() if int(v) != 0}
    expected_post = {k: v for k, v in running.items() if v != 0}

    # Check restart-summary mismatch specifically when restart flag is set
    if case.get("after_restart"):
        zero_running: Dict[int, int] = {}
        zero_out: List[Dict[str, int]] = []
        for e in delta:
            k = e["key"]
            zero_running[k] = zero_running.get(k, 0) + e["diff"]
            zero_out.append({"key": k, "diff": zero_running[k]})
        if got_out == zero_out and got_out != expected_out:
            violations.append("DBSP_RESTART_SUMMARY_MISMATCH")
            return violations

    if got_out != expected_out:
        # Distinguish collapsed final-map output (losing intermediate prefixes)
        if len(got_out) < len(expected_out) or all(
            entry["diff"] == running.get(entry["key"], 0) for entry in got_out
        ):
            violations.append("DBSP_INTERMEDIATE_PREFIX_LOST")
        else:
            violations.append("DBSP_OUTPUT_MISMATCH")

    if post_totals != expected_post:
        violations.append("DBSP_SUMMARY_POST_STATE_MISMATCH")

    return violations


def compute_lfp_path(nodes: Sequence[int], edges: Sequence[Tuple[int, int]]) -> Set[Tuple[int, int]]:
    """Computes exact least fixed point of nonempty transitive closure on a finite directed graph."""
    rel: Set[Tuple[int, int]] = set((a, b) for a, b in edges if a in nodes and b in nodes)
    edge_set = set(rel)
    changed = True
    while changed:
        changed = False
        new_pairs: Set[Tuple[int, int]] = set()
        for a, m in rel:
            for m2, b in edge_set:
                if m == m2 and (a, b) not in rel:
                    new_pairs.add((a, b))
        if new_pairs:
            rel |= new_pairs
            changed = True
    return rel


def check_cyclic_graph_case(case: Dict[str, Any]) -> List[str]:
    violations: List[str] = []
    if case.get("check_kind") == "positivity_syntax_gate":
        rel_name = case["relation_name"]
        body = case["definition_body"]
        # Reject negation immediately preceding recursive relation occurrence
        neg_pattern = re.compile(rf"(!|\bnot\b)\s*{re.escape(rel_name)}\s*\(")
        if neg_pattern.search(body):
            violations.append("LFP_NEGATIVE_RECURSION_REJECTED")
        return violations

    nodes = case["graph"]["nodes"]
    edges = [tuple(e) for e in case["graph"]["edges"]]
    expected_lfp = compute_lfp_path(nodes, edges)
    cand_rel = {tuple(p) for p in case["outcome"]["path_pairs"]}

    # 1. Closure check: edge(a,b) -> path(a,b) and path(a,m) && edge(m,b) -> path(a,b)
    if not set(edges).issubset(cand_rel):
        violations.append("LFP_MISSING_BASE_EDGES")
    for a, m in list(cand_rel):
        for m2, b in edges:
            if m == m2 and (a, b) not in cand_rel:
                violations.append("LFP_NOT_CLOSED_TRANSITIVELY")
                break

    # 2. Leastness check: cand_rel must be subset of exact LFP
    extra = cand_rel - expected_lfp
    if extra:
        violations.append("LFP_NOT_LEAST_FIXED_POINT")

    # 3. Completeness check
    missing = expected_lfp - cand_rel
    if missing:
        violations.append("LFP_MISSING_REACHABLE_PAIRS")

    # 4. Explicit query assertions if present
    for q in case.get("queries", []):
        pair = (q["a"], q["b"])
        actual = pair in cand_rel
        if actual != q["expected"]:
            violations.append("LFP_QUERY_MISMATCH")

    return violations


def rle_canonical_encode(raw: Sequence[int]) -> List[Tuple[int, int]]:
    if not raw:
        return []
    runs: List[Tuple[int, int]] = []
    cur_val = raw[0]
    cur_len = 1
    for b in raw[1:]:
        if b == cur_val and cur_len < 255:
            cur_len += 1
        else:
            runs.append((cur_len, cur_val))
            cur_val = b
            cur_len = 1
    runs.append((cur_len, cur_val))
    return runs


def rle_canonical_runs_valid(runs: Sequence[Tuple[int, int]]) -> bool:
    for i, (rlen, val) in enumerate(runs):
        if not (1 <= rlen <= 255) or not (0 <= val <= 255):
            return False
        if i + 1 < len(runs):
            next_val = runs[i + 1][1]
            if val == next_val and rlen < 255:
                return False
    return True


def rle_decode(runs: Sequence[Tuple[int, int]]) -> List[int]:
    out: List[int] = []
    for rlen, val in runs:
        out.extend([val] * rlen)
    return out


def expand_pattern_bytes(spec: Dict[str, Any]) -> List[int]:
    kind = spec["kind"]
    if kind == "literal":
        return list(spec["bytes"])
    if kind == "alternating":
        n = spec["length"]
        a, b = spec.get("a", 0), spec.get("b", 1)
        return [a if i % 2 == 0 else b for i in range(n)]
    if kind == "repeat":
        return [spec["value"]] * spec["length"]
    raise ValueError(f"unknown byte pattern kind: {kind}")


def check_rle_case(case: Dict[str, Any]) -> List[str]:
    violations: List[str] = []
    subcase = case["subcase"]
    max_raw = case["bounds"]["max_raw_bytes"]
    max_runs = case["bounds"]["max_runs"]
    frame_max_words = case["bounds"]["frame_max_words"]
    raw = expand_pattern_bytes(case["input"]["raw_pattern"])
    out = case["outcome"]

    if subcase == "rle_impossible_1024_512":
        # Corpus rule mandatory regression: 513-byte alternating input proves spec impossibility
        runs = rle_canonical_encode(raw)
        needs_runs = len(runs)
        abi_words_at_max_runs = 1 + 2 * max_runs
        is_impossible = (len(raw) <= max_raw and needs_runs > max_runs) or (abi_words_at_max_runs > frame_max_words)
        if not is_impossible:
            violations.append("RLE_COUNTEREXAMPLE_NOT_IMPOSSIBLE")
        claimed = out["corpus_verdict"]
        if claimed != "refuted_6k":
            violations.append("RLE_IMPOSSIBLE_SPEC_FALSE_ADMISSION")
        return violations

    # Check domain capacity for feasible codecs (`rle_exact_511_511` & `rle_corrected_1024_1024`)
    if len(raw) > max_raw:
        if out["status"] == "ok":
            violations.append("RLE_OVER_CAPACITY_ACCEPTED")
        return violations

    if out["status"] != "ok":
        violations.append("RLE_OVER_REJECTION")
        return violations

    # Check frame word capacity
    if "encoded_runs" in out:
        runs = [(r["run_len"], r["value"]) for r in out["encoded_runs"]]
    else:
        runs = rle_canonical_encode(raw)

    if not rle_canonical_runs_valid(runs):
        violations.append("RLE_NON_CANONICAL_RUNS")
    if len(runs) > max_runs:
        violations.append("RLE_RUN_CAPACITY_EXCEEDED")
    encoded_words = 1 + 2 * len(runs)
    if encoded_words > frame_max_words:
        violations.append("RLE_ABI_FRAME_OVERFLOW")
    decoded = rle_decode(runs)
    if decoded != raw:
        violations.append("RLE_ROUNDTRIP_DECODE_MISMATCH")
    elif rle_canonical_runs_valid(runs) and rle_canonical_encode(decoded) != runs:
        violations.append("RLE_ROUNDTRIP_REENCODE_MISMATCH")
    return violations


def check_auction_case(case: Dict[str, Any]) -> List[str]:
    violations: List[str] = []
    mode = case["check_kind"]

    if mode == "single_step":
        op = case["op"]
        pre = case["pre_state"]
        out = case["outcome"]
        closed_pre = pre["closed"]
        released = out.get("released_fields", [])
        if op == "bid":
            if closed_pre:
                if out["status"] != "reject":
                    violations.append("AUCTION_BID_AFTER_CLOSE_ACCEPTED")
                if out["post_state"] != pre:
                    violations.append("REJECT_STATE_MUTATION")
                if released:
                    violations.append("AUCTION_EARLY_SECRET_RELEASE")
            else:
                if out["status"] != "ok":
                    violations.append("AUCTION_OVER_REJECTION")
                if released:
                    violations.append("AUCTION_EARLY_SECRET_RELEASE")
        elif op == "close":
            if closed_pre:
                if out["status"] != "reject":
                    violations.append("AUCTION_DOUBLE_CLOSE_ACCEPTED")
                if released:
                    violations.append("AUCTION_UNAUTHORIZED_RELEASE_SCOPE")
            else:
                # Only exact authorized field ["winner"] may be released on successful close
                if out["status"] != "ok":
                    violations.append("AUCTION_OVER_REJECTION")
                elif set(released) != {"winner"}:
                    violations.append("AUCTION_UNAUTHORIZED_RELEASE_SCOPE")
        return violations

    if mode == "two_run_noninterference":
        r1 = case["run1"]
        r2 = case["run2"]
        # Verify both runs share equal public inputs and equal authorized release (winner on close)
        if r1["public_inputs"] != r2["public_inputs"]:
            violations.append("AUCTION_TEST_INVALID_PUBLIC_INPUTS_DIFFER")
            return violations
        if r1["authorized_release"] != r2["authorized_release"]:
            violations.append("AUCTION_TEST_INVALID_RELEASES_DIFFER")
            return violations

        # Check step-level release scope on both runs
        for r in (r1, r2):
            for step in r["steps"]:
                if step["op"] == "bid" and step.get("released_fields"):
                    violations.append("AUCTION_EARLY_SECRET_RELEASE")
                if step["op"] == "close" and step["status"] == "ok":
                    if set(step.get("released_fields", [])) != {"winner"}:
                        violations.append("AUCTION_UNAUTHORIZED_RELEASE_SCOPE")

        # Termination-sensitive two-run noninterference over public outputs & observation traces
        if r1["public_outputs"] != r2["public_outputs"]:
            violations.append("AUCTION_PUBLIC_OUTPUT_LEAK")
        if (
            r1["branch_trace"] != r2["branch_trace"]
            or r1["mem_trace"] != r2["mem_trace"]
            or r1["cost"] != r2["cost"]
        ):
            violations.append("AUCTION_SECRET_TIMING_OR_BRANCH_LEAK")
        return violations

    violations.append("AUCTION_UNKNOWN_CHECK_KIND")
    return violations


def check_worker_case(case: Dict[str, Any]) -> List[str]:
    violations: List[str] = []
    trace: List[Dict[str, Any]] = case["trace"]
    processed: Set[int] = set(case.get("initial_durable", {}).get("processed_ids", []))
    write_counts: Dict[int, int] = {
        int(k): int(v) for k, v in case.get("initial_durable", {}).get("write_count", {}).items()
    }
    pending_outbox_acks: Set[int] = set(case.get("initial_durable", {}).get("pending_outbox_acks", []))
    inflight: Optional[Dict[str, int]] = None
    committed_txs: Set[int] = set()
    acked_txs: Set[int] = set()

    for step in trace:
        ev = step["event"]
        emitted = step.get("emitted_effects", [])

        if ev == "begin_delivery":
            tag = step["delivery_tag"]
            msg_id = step["msg_id"]
            # Commit-before-ACK law: begin_delivery may NEVER emit rmq_ack!
            if any(eff.startswith("rmq_ack(") for eff in emitted):
                violations.append("WORKER_PREMATURE_ACK_BEFORE_COMMIT")
            if msg_id in processed:
                # Duplicate delivery MUST NOT trigger another Postgres upsert/write!
                if any(eff.startswith("pg_upsert") for eff in emitted) or step.get("durable_write_delta", 0) > 0:
                    violations.append("WORKER_DUPLICATE_LOGICAL_WRITE")
            else:
                inflight = {"tag": tag, "msg_id": msg_id}
                expected_effs = [
                    f"pg_begin({tag})",
                    f"pg_upsert_if_absent({tag},{msg_id},{step['payload']})",
                    f"pg_commit({tag})",
                ]
                if emitted != expected_effs and "WORKER_PREMATURE_ACK_BEFORE_COMMIT" not in violations:
                    violations.append("WORKER_BEGIN_EFFECT_ORDER_MISMATCH")

        elif ev == "on_pg_commit_result":
            tx = step["tx_id"]
            outcome = step["outcome"]
            if inflight is None or inflight["tag"] != tx:
                violations.append("WORKER_UNCORRELATED_COMMIT_RESULT")
                continue
            msg_id = inflight["msg_id"]
            if outcome == "Committed":
                committed_txs.add(tx)
                processed.add(msg_id)
                write_counts[msg_id] = write_counts.get(msg_id, 0) + 1
                if write_counts[msg_id] > 1:
                    violations.append("WORKER_DUPLICATE_LOGICAL_WRITE")
                # Durable outbox persists rmq_ack(tx) atomically with commit
                pending_outbox_acks.add(tx)
                if f"rmq_ack({tx})" in emitted:
                    pending_outbox_acks.discard(tx)
                    acked_txs.add(tx)
                inflight = None
            else:
                inflight = None
                expected_effs = [f"pg_rollback({tx})", f"rmq_nack_requeue({tx})"]
                if emitted != expected_effs:
                    violations.append("WORKER_ROLLBACK_EFFECT_MISMATCH")

        elif ev == "ack_duplicate":
            tag = step["delivery_tag"]
            msg_id = step["msg_id"]
            if msg_id not in processed:
                violations.append("WORKER_ACK_DUPLICATE_ON_UNPROCESSED_MSG")
            if any(eff.startswith("pg_") for eff in emitted) or step.get("durable_write_delta", 0) > 0:
                violations.append("WORKER_DUPLICATE_LOGICAL_WRITE")
            if emitted != [f"rmq_ack({tag})"]:
                violations.append("WORKER_DUPLICATE_ACK_EFFECT_MISMATCH")
            acked_txs.add(tag)

        elif ev == "crash_and_restart":
            # Volatile inflight is cleared; durable processed_ids & outbox MUST survive!
            inflight = None
            recovered_processed = set(step["recovered_durable"]["processed_ids"])
            recovered_outbox = set(step["recovered_durable"]["pending_outbox_acks"])
            if not processed.issubset(recovered_processed) or not pending_outbox_acks.issubset(recovered_outbox):
                violations.append("WORKER_DROPPED_COMMITTED_EFFECT_ON_CRASH")
            processed = recovered_processed
            pending_outbox_acks = recovered_outbox

        elif ev == "drain_outbox":
            for eff in emitted:
                m = re.match(r"^rmq_ack\((\d+)\)$", eff)
                if m:
                    tx = int(m.group(1))
                    if tx not in committed_txs and tx not in pending_outbox_acks:
                        violations.append("WORKER_PREMATURE_ACK_BEFORE_COMMIT")
                    pending_outbox_acks.discard(tx)
                    acked_txs.add(tx)

    # Check post-trace invariants
    expected_final = case.get("expected_final_state", {})
    if "processed_ids" in expected_final and set(expected_final["processed_ids"]) != processed:
        violations.append("WORKER_FINAL_PROCESSED_MISMATCH")
    if any(cnt > 1 for cnt in write_counts.values()):
        if "WORKER_DUPLICATE_LOGICAL_WRITE" not in violations:
            violations.append("WORKER_DUPLICATE_LOGICAL_WRITE")
    if case.get("require_outbox_drained", False) and pending_outbox_acks:
        violations.append("WORKER_UNDRAINED_OUTBOX_EFFECT")

    return violations


DOMAIN_CHECKERS = {
    "seats": check_seats_case,
    "ledger": check_ledger_case,
    "stable_filter": check_stable_filter_case,
    "keyed_running_sum": check_keyed_running_sum_case,
    "cyclic_graph": check_cyclic_graph_case,
    "rle": check_rle_case,
    "auction": check_auction_case,
    "worker": check_worker_case,
}


def verify_domain_fixtures(repo_root: Path) -> Dict[str, Any]:
    fix_path = repo_root / "docs" / "expansion" / "vectors" / "domain_fixtures.json"
    errors: List[str] = []
    stats: Dict[str, Dict[str, int]] = {}

    if not fix_path.is_file():
        return {"ok": False, "errors": [f"missing {fix_path}"], "domains": {}}

    data = json.loads(fix_path.read_text(encoding="utf-8"))
    domains_by_id = {d["domain_id"]: d for d in data.get("domains", [])}

    for req_dom in REQUIRED_DOMAINS:
        if req_dom not in domains_by_id:
            errors.append(f"missing required domain '{req_dom}' in domain_fixtures.json")

    total_pos = 0
    total_rej = 0
    total_neg = 0

    for dom_id, dom in domains_by_id.items():
        checker = DOMAIN_CHECKERS.get(dom_id)
        if checker is None:
            errors.append(f"no semantic checker registered for domain '{dom_id}'")
            continue
        if not dom.get("acceptance_relation"):
            errors.append(f"domain[{dom_id}]: missing acceptance_relation")
        if not dom.get("input_domain"):
            errors.append(f"domain[{dom_id}]: missing input_domain")

        pos_cases = dom.get("positive_cases", [])
        rej_cases = dom.get("valid_rejection_cases", [])
        neg_cases = dom.get("negative_cases", [])

        if len(pos_cases) < 1:
            errors.append(f"domain[{dom_id}]: must have at least 1 positive case")
        if len(neg_cases) < 2:
            errors.append(f"domain[{dom_id}]: must have at least 2 negative cases")

        if dom_id == "rle":
            seen_rle_subcases = {c.get("subcase") for c in pos_cases + rej_cases + neg_cases}
            for req_sub in REQUIRED_RLE_CASES:
                if req_sub not in seen_rle_subcases:
                    errors.append(f"domain[rle]: missing required subcase '{req_sub}'")

        for case in pos_cases:
            cid = case["id"]
            v = checker(case)
            if v:
                errors.append(f"domain[{dom_id}] positive[{cid}] FAILED unexpectedly: {v}")
            total_pos += 1

        for case in rej_cases:
            cid = case["id"]
            v = checker(case)
            if v:
                errors.append(f"domain[{dom_id}] valid_rejection[{cid}] FAILED unexpectedly: {v}")
            total_rej += 1

        for case in neg_cases:
            cid = case["id"]
            expected_code = case.get("expected_violation_code")
            if not expected_code:
                errors.append(f"domain[{dom_id}] negative[{cid}]: missing expected_violation_code")
                continue
            v = checker(case)
            if not v:
                errors.append(
                    f"domain[{dom_id}] negative[{cid}] VACUOUS PASS (expected violation '{expected_code}')"
                )
            elif expected_code not in v:
                errors.append(
                    f"domain[{dom_id}] negative[{cid}] wrong violation: got {v}, expected '{expected_code}'"
                )
            total_neg += 1

        stats[dom_id] = {
            "positive": len(pos_cases),
            "valid_rejection": len(rej_cases),
            "negative": len(neg_cases),
        }

    return {
        "ok": not errors,
        "errors": errors,
        "domains": stats,
        "total_positive": total_pos,
        "total_valid_rejection": total_rej,
        "total_negative": total_neg,
    }


# ---------------------------------------------------------------------------
# Part 4: Verify Slice 1A artifacts (px01_obligation_matrix.json & px01_contracts_spec.md)
# ---------------------------------------------------------------------------

def verify_slice_1a_contracts(repo_root: Path) -> Dict[str, Any]:
    errors: List[str] = []
    matrix_path = repo_root / "docs" / "expansion" / "px01_obligation_matrix.json"
    spec_path = repo_root / "docs" / "expansion" / "px01_contracts_spec.md"

    obligations_found: List[str] = []
    gates_found: List[str] = []

    if not matrix_path.is_file():
        errors.append(f"missing Slice 1A obligation matrix: {matrix_path}")
    else:
        raw_text = matrix_path.read_text(encoding="utf-8")
        try:
            matrix = json.loads(raw_text)
        except json.JSONDecodeError as exc:
            errors.append(f"px01_obligation_matrix.json invalid JSON: {exc}")
            matrix = None

        if matrix is not None:
            # Locate the list/dict of obligation entries cleanly across reasonable schemas
            obl_entries: List[Any] = []
            if isinstance(matrix, list):
                obl_entries = matrix
            elif isinstance(matrix, dict):
                for key in ("obligations", "obligation_matrix", "rows", "entries"):
                    val = matrix.get(key)
                    if isinstance(val, list) and val:
                        obl_entries = val
                        break
                    if isinstance(val, dict) and val:
                        obl_entries = list(val.values())
                        break

            if len(obl_entries) < 14:
                errors.append(
                    f"px01_obligation_matrix.json must contain at least 14 obligations (found {len(obl_entries)})"
                )

            lowered_matrix_blob = raw_text.lower()
            for canonical_name, aliases in REQUIRED_14_OBLIGATIONS.items():
                if any(alias in lowered_matrix_blob for alias in aliases):
                    obligations_found.append(canonical_name)
                else:
                    errors.append(
                        f"px01_obligation_matrix.json missing coverage for required obligation '{canonical_name}'"
                    )

            for gate in REQUIRED_GATES:
                if re.search(rf"\b{gate}\b", raw_text):
                    gates_found.append(gate)
                else:
                    errors.append(f"px01_obligation_matrix.json missing coverage for gate '{gate}'")

    if not spec_path.is_file():
        errors.append(f"missing Slice 1A contracts spec: {spec_path}")
    else:
        spec_text = spec_path.read_text(encoding="utf-8")
        if len(spec_text.strip()) < 2000:
            errors.append(f"px01_contracts_spec.md is unexpectedly short ({len(spec_text)} chars)")
        for marker_name, pattern in (
            ("Contract A", r"contract\s+a"),
            ("Contract B", r"contract\s+b"),
            ("Contract C", r"contract\s+c"),
            ("Contract D", r"contract\s+d"),
            ("Corpus rule / RLE regression", r"rle_codec"),
            ("Tier 0A round-trip checker", r"lex_roundtrip"),
        ):
            if not re.search(pattern, spec_text, re.IGNORECASE):
                errors.append(f"px01_contracts_spec.md missing required section/reference: {marker_name}")

    return {
        "ok": not errors,
        "errors": errors,
        "obligations_matched": len(obligations_found),
        "gates_matched": gates_found,
    }


# ---------------------------------------------------------------------------
# CLI entrypoint
# ---------------------------------------------------------------------------

def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify PX-01 golden identity/ABI/receipt vectors, 8-domain fixtures, and contract specs."
    )
    mode_group = parser.add_mutually_exclusive_group()
    mode_group.add_argument(
        "--vectors-only",
        action="store_true",
        help="Validate wrela/ immutability, identities_and_receipts.json, and domain_fixtures.json only.",
    )
    mode_group.add_argument(
        "--all",
        action="store_true",
        help="Validate vectors + wrela/ immutability + Slice 1A obligation matrix and contracts spec (default).",
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Repository root directory (defaults to parent of scripts/).",
    )
    parser.add_argument("--json", action="store_true", help="Emit machine-readable JSON summary.")
    args = parser.parse_args(argv)

    repo_root = args.repo_root.resolve()
    vectors_only = bool(args.vectors_only)

    res_wrela = verify_wrela_immutability(repo_root)
    res_ident = verify_identities_and_receipts(repo_root)
    res_domains = verify_domain_fixtures(repo_root)
    res_1a = None if vectors_only else verify_slice_1a_contracts(repo_root)

    all_ok = res_wrela["ok"] and res_ident["ok"] and res_domains["ok"] and (True if res_1a is None else res_1a["ok"])

    summary = {
        "ok": all_ok,
        "mode": "vectors-only" if vectors_only else "all",
        "repo_root": str(repo_root),
        "wrela_immutability": res_wrela,
        "identities_and_receipts": res_ident,
        "domain_fixtures": res_domains,
        "slice_1a_contracts": res_1a,
    }

    if args.json:
        print(json.dumps(summary, indent=2, sort_keys=True))
    else:
        status_tag = "PASS" if all_ok else "FAIL"
        print(f"px01_verify_contracts [{status_tag}] mode={summary['mode']}")
        print(
            f"  wrela/ immutability: {'PASS' if res_wrela['ok'] else 'FAIL'} "
            f"(GRAMMAR.md={res_wrela['grammar_sha256'][:12]}..., "
            f"defaults.wrela={res_wrela['defaults_sha256'][:12]}...)"
        )
        print(
            f"  identities_and_receipts: {'PASS' if res_ident['ok'] else 'FAIL'} "
            f"(digests={res_ident.get('digests_checked', 0)}, "
            f"behavior={res_ident.get('behavior_vectors', 0)}, "
            f"deploy={res_ident.get('deploy_vectors', 0)}, "
            f"targets={res_ident.get('target_vectors', 0)}, "
            f"exec_plans={res_ident.get('exec_plan_vectors', 0)}, "
            f"abi_frames={res_ident.get('abi_frames', 0)}, "
            f"v3_receipts={res_ident.get('v3_receipts', 0)})"
        )
        print(
            f"  domain_fixtures: {'PASS' if res_domains['ok'] else 'FAIL'} "
            f"(domains={len(res_domains.get('domains', {}))}/8, "
            f"positive={res_domains.get('total_positive', 0)}, "
            f"valid_rejection={res_domains.get('total_valid_rejection', 0)}, "
            f"negative={res_domains.get('total_negative', 0)})"
        )
        if res_1a is not None:
            print(
                f"  slice_1a_contracts: {'PASS' if res_1a['ok'] else 'FAIL'} "
                f"(obligations={res_1a['obligations_matched']}/14, gates={res_1a['gates_matched']})"
            )
        all_errors: List[str] = []
        for sec_name, sec in (
            ("wrela_immutability", res_wrela),
            ("identities_and_receipts", res_ident),
            ("domain_fixtures", res_domains),
            ("slice_1a_contracts", res_1a),
        ):
            if sec and sec.get("errors"):
                for err in sec["errors"]:
                    all_errors.append(f"[{sec_name}] {err}")
        if all_errors:
            print("Errors:")
            for err in all_errors:
                print(f"  - {err}")

    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
