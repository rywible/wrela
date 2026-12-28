#!/usr/bin/env python3
"""
PX-00 Slice 0A: Deterministic Repository, Spec, Seed, and Theorem Bounds Inventory.

Inspects the post-separation Wrela repository and generates:
  - docs/expansion/px00_inventory.json  (structured, machine-readable)
  - docs/expansion/px00_inventory.md    (comprehensive engineering report)

Pure Python 3 standard library only. Deterministic: zero timestamps, zero host
paths, sorted collections throughout. Re-running produces byte-identical outputs.

Usage:
  python3 scripts/px00_inventory.py            # Generate JSON and Markdown
  python3 scripts/px00_inventory.py --verify   # Self-check determinism, sync, & completeness
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import struct
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

sys.dont_write_bytecode = True

SCHEMA_VERSION = "wrela.px00_inventory.v1"

# Pinned post-separation baseline commit SHA (overridable via `--baseline-rev`).
# Pinning git queries to BASELINE_REV ensures `--verify` is deterministic on
# the PX-00 commit itself and on all subsequent commits without a HEAD paradox.
BASELINE_REV = "2dd4871021adbc8fc5b4faf0b33864ea3182c7fdf14c94c5067033368e5e27aa"

# Live digests captured from `wrela kernel-id --json` on wrela-aws-heavy
# via `wrela-gcp-exec --cwd /home/ryanwible/.t3/worktrees/wrela/wt-px-00 --name px-00-a`
# at post-separation baseline commit `2dd4871021adbc8fc5b4faf0b33864ea3182c7fdf14c94c5067033368e5e27aa`.
LIVE_CAPTURED_IDENTITIES = {
    "captured_on_host": "wrela-aws-heavy",
    "captured_via": "wrela-gcp-exec --name px-00-a -- ./target/debug/wrela kernel-id --json",
    "baseline_head_sha": BASELINE_REV,
    "domain": "wrela.kernel_id.v4",
    "core_kernel_id": "3748e05cb33b9d6d7141d45d1846144bf29ebee31d62fb11eb10cd1f193f5245",
    "empty_target_cone_id": "0f1159d2c6f0519c489a2bb535267969a8d5c393edf171a478e24b451bfb7245",
    "runtime_id": "cb968d900a7585ff3f75284055cf7d279dcd00f6ba3fe4c9e804fae748bf7964",
    "core_file_count": 43,
}

PRE_PR6_COMMITS = [
    ("f833819", "Merge PR-5B checkpoint (pre-PR-6 legacy v2/v3/v4/v5 layout)"),
    ("35006e0", "Merge PR-5A (Tier 1 runtime/wrela-serve-core split)"),
]


# ---------------------------------------------------------------------------
# Pure FIPS 180-4 SHA-256 & Wrela Domain Framing (matching tcb/wrela-admit/src/sha256.rs)
# ---------------------------------------------------------------------------

def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


class WrelaHasher:
    """Exact mirror of `tcb/wrela-admit/src/sha256.rs::Hasher`."""

    def __init__(self) -> None:
        self._h = hashlib.sha256()

    def update(self, data: bytes) -> None:
        self._h.update(data)

    def update_domain(self, tag: str) -> None:
        tb = tag.encode("utf-8")
        self._h.update(b"\x00")
        self._h.update(struct.pack(">Q", len(tb)))
        self._h.update(tb)

    def update_len_prefixed(self, data: bytes) -> None:
        self._h.update(b"\x01")
        self._h.update(struct.pack(">Q", len(data)))
        self._h.update(data)

    def finalize_hex(self) -> str:
        return self._h.hexdigest()


def hash_tcb_entries(domain: str, entries: Sequence[Dict[str, Any]]) -> str:
    """Exact mirror of `tcb/wrela-admit/src/kernel_id.rs::hash_entries`."""
    h = WrelaHasher()
    h.update_domain(domain)
    h.update(struct.pack("<Q", len(entries)))
    for e in entries:
        h.update_len_prefixed(e["path"].encode("utf-8"))
        h.update(struct.pack("<Q", e["bytes"]))
        h.update(bytes.fromhex(e["sha256"]))
    return h.finalize_hex()


# ---------------------------------------------------------------------------
# Git Helpers
# ---------------------------------------------------------------------------

def git_cmd(repo: Path, args: Sequence[str]) -> str:
    return subprocess.check_output(
        ["git", *args], cwd=str(repo), text=True, stderr=subprocess.DEVNULL
    )


def git_blob_oid(data: bytes, use_sha256: bool) -> str:
    hdr = f"blob {len(data)}\x00".encode("utf-8")
    h = hashlib.sha256() if use_sha256 else hashlib.sha1()
    h.update(hdr)
    h.update(data)
    return h.hexdigest()


def build_git_history_index(repo: Path, baseline_rev: str) -> Dict[str, Any]:
    """Build exact blob-OID and rename indices for pre-PR-6 historical path mapping."""
    sample_oid = git_cmd(repo, ["rev-parse", baseline_rev]).strip()
    use_sha256 = len(sample_oid) == 64

    def tree_maps(rev: str) -> Tuple[Dict[str, List[str]], Dict[str, str]]:
        by_oid: Dict[str, List[str]] = {}
        by_path: Dict[str, str] = {}
        out = git_cmd(repo, ["ls-tree", "-r", rev])
        for line in out.splitlines():
            meta, p = line.split("\t", 1)
            _, typ, oid = meta.split()
            if typ == "blob":
                by_oid.setdefault(oid, []).append(p)
                by_path[p] = oid
        for v in by_oid.values():
            v.sort()
        return by_oid, by_path

    f8_by_oid, f8_by_path = tree_maps("f833819")
    c35_by_oid, c35_by_path = tree_maps("35006e0")

    # Full git log up to baseline_rev (not --all) for deterministic historical blob paths
    all_oid_paths: Dict[str, set[str]] = {}
    raw_out = git_cmd(
        repo, ["log", baseline_rev, "--raw", "--no-renames", "--format="]
    )
    for line in raw_out.splitlines():
        if not line.startswith(":"):
            continue
        meta, path = line.split("\t", 1)
        parts = meta.split()
        if len(parts) >= 4:
            old_oid, new_oid = parts[2], parts[3]
            if old_oid and set(old_oid) != {"0"}:
                all_oid_paths.setdefault(old_oid, set()).add(path)
            if new_oid and set(new_oid) != {"0"}:
                all_oid_paths.setdefault(new_oid, set()).add(path)

    # Git rename map from f833819 -> baseline_rev for files whose bytes changed during/after PR-6
    rename_f8_to_baseline: Dict[str, Dict[str, str]] = {}
    diff_out = git_cmd(
        repo,
        [
            "diff",
            "--name-status",
            "-M30%",
            "f833819",
            baseline_rev,
            "--",
            "specs",
            "cas_seed",
        ],
    )
    for line in diff_out.splitlines():
        parts = line.split("\t")
        st = parts[0]
        if st.startswith("R") and len(parts) == 3:
            rename_f8_to_baseline[parts[2]] = {"status": st, "old_path": parts[1]}
        elif st == "M" and len(parts) == 2:
            rename_f8_to_baseline[parts[1]] = {"status": "M", "old_path": parts[1]}

    # Also check e192107~1 -> e192107 specifically (exact PR-6 commit)
    rename_pr6: Dict[str, Dict[str, str]] = {}
    pr6_out = git_cmd(
        repo, ["diff", "--name-status", "-M30%", "e192107~1", "e192107", "--", "specs", "cas_seed"]
    )
    for line in pr6_out.splitlines():
        parts = line.split("\t")
        st = parts[0]
        if st.startswith("R") and len(parts) == 3:
            rename_pr6[parts[2]] = {"status": st, "old_path": parts[1]}
        elif st == "M" and len(parts) == 2:
            rename_pr6[parts[1]] = {"status": "M", "old_path": parts[1]}

    return {
        "use_sha256": use_sha256,
        "f8_by_oid": f8_by_oid,
        "f8_by_path": f8_by_path,
        "c35_by_oid": c35_by_oid,
        "c35_by_path": c35_by_path,
        "all_oid_paths": {k: sorted(v) for k, v in all_oid_paths.items()},
        "rename_f8_to_baseline": rename_f8_to_baseline,
        "rename_pr6": rename_pr6,
    }


def resolve_historical_mapping(
    rel_path: str, data: bytes, hist_idx: Dict[str, Any]
) -> Dict[str, Any]:
    oid = git_blob_oid(data, hist_idx["use_sha256"])
    f8_exact = hist_idx["f8_by_oid"].get(oid, [])
    c35_exact = hist_idx["c35_by_oid"].get(oid, [])
    all_exact = sorted(
        p for p in hist_idx["all_oid_paths"].get(oid, []) if p != rel_path
    )
    ren_f8 = hist_idx["rename_f8_to_baseline"].get(rel_path)
    ren_pr6 = hist_idx["rename_pr6"].get(rel_path)

    # Determine primary pre-PR-6 path & match method
    if f8_exact:
        # Prefer path matching filename/stem if multiple identical blobs exist
        pre_path = f8_exact[0]
        if len(f8_exact) > 1:
            stem = Path(rel_path).name
            for cand in f8_exact:
                if Path(cand).name == stem:
                    pre_path = cand
                    break
        method = "unchanged_path_exact_digest" if pre_path == rel_path else "exact_digest"
    elif ren_f8:
        pre_path = ren_f8["old_path"]
        method = (
            "unchanged_path_modified"
            if pre_path == rel_path
            else f"git_rename({ren_f8['status']})"
        )
    elif ren_pr6:
        pre_path = ren_pr6["old_path"]
        method = f"git_rename_pr6({ren_pr6['status']})"
    elif rel_path in hist_idx["f8_by_path"]:
        pre_path = rel_path
        method = "unchanged_path_modified"
    else:
        pre_path = None
        method = "post_pr6_new"

    return {
        "pre_pr6_path": pre_path,
        "match_method": method,
        "f833819_exact_digest_paths": f8_exact,
        "35006e0_exact_digest_paths": c35_exact,
        "other_historical_exact_digest_paths": all_exact,
    }


# ---------------------------------------------------------------------------
# Section 1: Post-Separation Baseline Identity
# ---------------------------------------------------------------------------

def parse_rust_str_array(src: str, const_name: str) -> List[str]:
    m = re.search(
        rf"pub const {re.escape(const_name)}\s*:\s*&\[&str\]\s*=\s*&\[([\s\S]*?)\];",
        src,
    )
    if not m:
        return []
    body = m.group(1)
    # Resolve string literals AND identifier references like EXCLUDED_POLICY_PATH
    consts = dict(
        re.findall(r'pub const ([A-Z0-9_]+)\s*:\s*&str\s*=\s*"([^"]+)";', src)
    )
    out: List[str] = []
    for tok in body.split(","):
        t = tok.strip()
        if not t:
            continue
        if t.startswith('"') and t.endswith('"'):
            out.append(t[1:-1])
        elif t in consts:
            out.append(consts[t])
    return out


def compute_identities_from_kernel_id_rs(repo: Path) -> Dict[str, Any]:
    kid_path = repo / "tcb/wrela-admit/src/kernel_id.rs"
    src = kid_path.read_text(encoding="utf-8")

    def get_const(name: str) -> str:
        m = re.search(rf'pub const {name}\s*:\s*&str\s*=\s*"([^"]+)";', src)
        if not m:
            raise RuntimeError(f"Missing {name} in kernel_id.rs")
        return m.group(1)

    kernel_domain = get_const("KERNEL_ID_DOMAIN")
    target_cone_domain = get_const("TARGET_CONE_DOMAIN")
    runtime_domain = get_const("RUNTIME_ID_DOMAIN")
    fixed_files = parse_rust_str_array(src, "FIXED_TCB_FILES")
    excl_paths = parse_rust_str_array(src, "EXCLUDED_NON_TCB_PATHS")
    excl_prefixes = parse_rust_str_array(src, "EXCLUDED_NON_TCB_PREFIXES")
    shadowing = parse_rust_str_array(src, "SHADOWING_CONFIG_FILES")

    def is_excluded(rel: str) -> bool:
        if rel in fixed_files:
            return False
        if rel in excl_paths:
            return True
        return any(rel.startswith(p) or rel == p.rstrip("/") for p in excl_prefixes)

    core_rels = set(fixed_files)
    for rel_dir, ext in [
        ("lean/core/WrelaCore", ".lean"),
        ("tcb/wrela-admit/src", ".rs"),
    ]:
        for p in sorted((repo / rel_dir).rglob(f"*{ext}")):
            if p.is_file():
                rel = p.relative_to(repo).as_posix()
                if not is_excluded(rel):
                    core_rels.add(rel)

    core_files: List[Dict[str, Any]] = []
    for rel in sorted(core_rels):
        b = (repo / rel).read_bytes()
        core_files.append({"path": rel, "bytes": len(b), "sha256": sha256_bytes(b)})

    core_kernel_id = hash_tcb_entries(kernel_domain, core_files)
    empty_target_cone_id = hash_tcb_entries(target_cone_domain, [])

    rt_rels = {"runtime/wrela-serve-core/Cargo.toml"}
    for p in sorted((repo / "runtime/wrela-serve-core/src").rglob("*.rs")):
        if p.is_file():
            rt_rels.add(p.relative_to(repo).as_posix())
    rt_files: List[Dict[str, Any]] = []
    for rel in sorted(rt_rels):
        b = (repo / rel).read_bytes()
        rt_files.append({"path": rel, "bytes": len(b), "sha256": sha256_bytes(b)})
    runtime_id = hash_tcb_entries(runtime_domain, rt_files)

    return {
        "source_file": "tcb/wrela-admit/src/kernel_id.rs",
        "source_sha256": sha256_file(kid_path),
        "domains": {
            "core_kernel_id": kernel_domain,
            "target_cone_id": target_cone_domain,
            "runtime_id": runtime_domain,
        },
        "fixed_tcb_files": fixed_files,
        "excluded_non_tcb_paths": excl_paths,
        "excluded_non_tcb_prefixes": excl_prefixes,
        "shadowing_config_files": shadowing,
        "computed": {
            "core_kernel_id": core_kernel_id,
            "empty_target_cone_id": empty_target_cone_id,
            "runtime_id": runtime_id,
            "core_file_count": len(core_files),
            "core_total_bytes": sum(f["bytes"] for f in core_files),
            "runtime_file_count": len(rt_files),
            "runtime_total_bytes": sum(f["bytes"] for f in rt_files),
        },
        "live_capture": LIVE_CAPTURED_IDENTITIES,
        "live_matches_computed": (
            core_kernel_id == LIVE_CAPTURED_IDENTITIES["core_kernel_id"]
            and empty_target_cone_id == LIVE_CAPTURED_IDENTITIES["empty_target_cone_id"]
            and runtime_id == LIVE_CAPTURED_IDENTITIES["runtime_id"]
            and len(core_files) == LIVE_CAPTURED_IDENTITIES["core_file_count"]
        ),
        "core_covered_files": core_files,
        "runtime_covered_files": rt_files,
    }


def collect_baseline_identity(repo: Path, baseline_rev: str) -> Dict[str, Any]:
    head_sha = git_cmd(repo, ["rev-parse", baseline_rev]).strip()
    head_short = git_cmd(repo, ["rev-parse", "--short=7", baseline_rev]).strip()
    head_subject = git_cmd(repo, ["show", "-s", "--format=%s", baseline_rev]).strip()

    parents: List[Dict[str, Any]] = []
    log_out = git_cmd(repo, ["log", "-n", "12", "--format=%H|%h|%P|%s", baseline_rev])
    for line in log_out.splitlines():
        full, short, par_str, subj = line.split("|", 3)
        parents.append(
            {
                "sha": full,
                "short": short,
                "parents": [p[:7] for p in par_str.split() if p],
                "subject": subj,
            }
        )

    pre_refs = []
    for rev, role in PRE_PR6_COMMITS:
        full = git_cmd(repo, ["rev-parse", rev]).strip()
        subj = git_cmd(repo, ["show", "-s", "--format=%s", rev]).strip()
        pre_refs.append({"short": rev, "sha": full, "role": role, "subject": subj})

    # Toolchains & workspace
    lean_tc_path = repo / "lean-toolchain"
    lakefile_path = repo / "lakefile.toml"
    cargo_path = repo / "Cargo.toml"
    lake_txt = lakefile_path.read_text(encoding="utf-8")
    cargo_txt = cargo_path.read_text(encoding="utf-8")

    lake_libs = re.findall(
        r'\[\[lean_lib\]\]\s*name\s*=\s*"([^"]+)"\s*srcDir\s*=\s*"([^"]+)"\s*globs\s*=\s*\[([^\]]+)\]',
        lake_txt,
    )
    lake_exes = re.findall(
        r'\[\[lean_exe\]\]\s*name\s*=\s*"([^"]+)"\s*srcDir\s*=\s*"([^"]+)"\s*root\s*=\s*"([^"]+)"',
        lake_txt,
    )

    members = re.findall(r'"((?:tcb|runtime|tooling)/[^"]+)"', cargo_txt)
    tier_by_prefix = {
        "tcb/": "Tier 0A",
        "runtime/": "Tier 1",
        "tooling/": "Tier 2A",
    }
    workspace_members = []
    for m in members:
        m_toml = (repo / m / "Cargo.toml").read_text(encoding="utf-8")
        pkg_name = re.search(r'^name\s*=\s*"([^"]+)"', m_toml, re.M)
        bins = re.findall(
            r'\[\[bin\]\]\s*name\s*=\s*"([^"]+)"\s*path\s*=\s*"([^"]+)"', m_toml
        )
        deps = re.findall(r'^([a-z0-9_-]+)\s*=\s*\{\s*path\s*=\s*"([^"]+)"\s*\}', m_toml, re.M)
        has_lib = "[lib]" in m_toml or (repo / m / "src/lib.rs").is_file()
        tier = next((v for k, v in tier_by_prefix.items() if m.startswith(k)), "unknown")
        workspace_members.append(
            {
                "path": m,
                "package": pkg_name.group(1) if pkg_name else Path(m).name,
                "tier": tier,
                "has_lib": has_lib,
                "bins": [{"name": b, "path": p} for b, p in bins],
                "internal_deps": [d for d, _ in deps],
                "cargo_toml_sha256": sha256_file(repo / m / "Cargo.toml"),
            }
        )

    # TCB manifest
    tcb_man_path = repo / "scripts/tcb_manifest.json"
    tcb_man_raw = tcb_man_path.read_bytes()
    tcb_man = json.loads(tcb_man_raw.decode("utf-8"))

    # Frozen language contract
    grammar_path = repo / "wrela/GRAMMAR.md"
    grammar_txt = grammar_path.read_text(encoding="utf-8")
    grammar_v3_path = repo / "docs/V3_V4_GRAMMAR_SPEC.md"
    grammar_v3_txt = grammar_v3_path.read_text(encoding="utf-8")
    defaults_path = repo / "wrela/defaults.wrela"
    defaults_txt = defaults_path.read_text(encoding="utf-8")

    defaults_block = re.search(r"defaults\s+([A-Za-z0-9_]+)\s*\{", defaults_txt)
    core_flags = {
        k: (v == "true")
        for k, v in re.findall(r"^\s*core\s+([A-Za-z0-9_]+)\s*=\s*(true|false)", defaults_txt, re.M)
    }
    default_flags = {
        k: (v == "true")
        for k, v in re.findall(
            r"^\s*default\s+([A-Za-z0-9_]+)\s*=\s*(true|false)", defaults_txt, re.M
        )
    }

    # ABI & Memory layout constants
    abi_constants = extract_abi_constants(repo)

    # Legacy CAS heads, receipt schema & consumers
    cas_schema = extract_cas_schema_and_consumers(repo)

    return {
        "git": {
            "baseline_rev": baseline_rev,
            "head_sha": head_sha,
            "head_short": head_short,
            "head_subject": head_subject,
            "recent_commits": parents,
            "pre_pr6_reference_commits": pre_refs,
        },
        "toolchains_and_workspace": {
            "lean_toolchain": {
                "value": lean_tc_path.read_text(encoding="utf-8").strip(),
                "sha256": sha256_file(lean_tc_path),
            },
            "lakefile_toml": {
                "sha256": sha256_file(lakefile_path),
                "lean_libs": [
                    {"name": n, "src_dir": d, "globs": g.strip()} for n, d, g in lake_libs
                ],
                "lean_exes": [
                    {"name": n, "src_dir": d, "root": r} for n, d, r in lake_exes
                ],
            },
            "cargo_workspace": {
                "sha256": sha256_file(cargo_path),
                "edition": "2024",
                "version": "0.1.0",
                "lints": {"unsafe_code": "forbid", "warnings": "deny"},
                "member_count": len(workspace_members),
                "members": workspace_members,
            },
        },
        "identity_manifests": {
            "tcb_manifest": {
                "path": "scripts/tcb_manifest.json",
                "schema_version": tcb_man["schema_version"],
                "sha256": sha256_bytes(tcb_man_raw),
                "tiers": {
                    k: tcb_man[k]
                    for k in ["tier_0a", "tier_0b", "tier_1", "tier_2a", "tier_2b", "tier_3"]
                },
                "high_scrutiny_triggers": tcb_man["high_scrutiny_triggers"],
            },
            "kernel_id": compute_identities_from_kernel_id_rs(repo),
        },
        "frozen_language_contract": {
            "wrela_grammar_md": {
                "path": "wrela/GRAMMAR.md",
                "title": grammar_txt.splitlines()[0].lstrip("# ").strip(),
                "sha256": sha256_file(grammar_path),
                "bytes": grammar_path.stat().st_size,
                "lines": len(grammar_txt.splitlines()),
            },
            "v3_v4_grammar_spec_md": {
                "path": "docs/V3_V4_GRAMMAR_SPEC.md",
                "title": grammar_v3_txt.splitlines()[0].lstrip("# ").strip(),
                "sha256": sha256_file(grammar_v3_path),
                "bytes": grammar_v3_path.stat().st_size,
                "lines": len(grammar_v3_txt.splitlines()),
                "in_core_kernel_id": True,
            },
            "wrela_defaults": {
                "path": "wrela/defaults.wrela",
                "version_block": defaults_block.group(1) if defaults_block else "unknown",
                "sha256": sha256_file(defaults_path),
                "bytes": defaults_path.stat().st_size,
                "core_mandatory_flags": core_flags,
                "default_optional_flags": default_flags,
            },
        },
        "abi_and_memory_layout": abi_constants,
        "cas_schema_and_legacy_heads": cas_schema,
    }


def extract_abi_constants(repo: Path) -> Dict[str, Any]:
    out: Dict[str, Dict[str, str]] = {}
    targets = [
        ("lean/core/WrelaCore/Isa/Rv64.lean", "lean"),
        ("lean/core/WrelaCore/Semantics.lean", "lean"),
        ("lean/core/WrelaCore/Constitution/Bridge.lean", "lean"),
        ("lean/core/WrelaCore/Constitution/ExtendedSpec.lean", "lean"),
        ("tcb/wrela-admit/src/elf.rs", "rust"),
    ]
    for rel, lang in targets:
        txt = (repo / rel).read_text(encoding="utf-8")
        found: Dict[str, str] = {}
        if lang == "lean":
            for m in re.finditer(
                r"^(?:def|abbrev)\s+((?:MAX_|IN_BASE|OUT_BASE|CODE_BASE|EFFECT_BASE|SCRATCH_BASE|RAM_|HALT_ADDR|EXT_OUT_MAX_WORDS)[A-Za-z0-9_]*)\s*:\s*[^:=]+:=\s*([^\n]+)",
                txt,
                re.M,
            ):
                found[m.group(1)] = m.group(2).strip()
        else:
            for m in re.finditer(
                r"^pub const\s+((?:MAX_|IN_BASE|OUT_BASE|CODE_BASE|EFFECT_BASE|SCRATCH_BASE|RAM_|HALT_ADDR|PUBLIC_OUT_BASE|SECRET_STATE_BASE)[A-Za-z0-9_]*)\s*:\s*[^=]+=\s*([^;]+);",
                txt,
                re.M,
            ):
                found[m.group(1)] = m.group(2).strip()
        out[rel] = found
    return out


def extract_cas_schema_and_consumers(repo: Path) -> Dict[str, Any]:
    rec_src = (repo / "tcb/wrela-admit/src/cas/records.rs").read_text(encoding="utf-8")
    mod_src = (repo / "tcb/wrela-admit/src/cas/mod.rs").read_text(encoding="utf-8")
    write_src = (repo / "tcb/wrela-admit/src/cas_write.rs").read_text(encoding="utf-8")

    head_domain = re.search(r'const HEAD_CHECKSUM_DOMAIN\s*:\s*&str\s*=\s*"([^"]+)";', rec_src)
    min_kernels = re.search(r"pub const MIN_PARANOID_KERNELS\s*:\s*usize\s*=\s*(\d+);", mod_src)
    reserved_stdlib = parse_rust_str_array(rec_src, "RESERVED_STDLIB_MODULES")

    # Parse struct fields from records.rs
    def parse_struct_fields(name: str) -> List[str]:
        m = re.search(rf"pub struct {name}\s*\{{([\s\S]*?)\}}", rec_src)
        if not m:
            return []
        return re.findall(r"pub\s+([a-z0-9_]+)\s*:", m.group(1))

    # Parse impl_str_enum! variants
    def parse_str_enum(name: str) -> List[Dict[str, str]]:
        m = re.search(rf"impl_str_enum!\([^;]*?{name},\s*\"[^\"]+\",([\s\S]*?)\);", rec_src)
        if not m:
            return []
        return [
            {"variant": v, "wire": w}
            for v, w in re.findall(r"([A-Za-z0-9_]+)\s*=>\s*\"([^\"]+)\"", m.group(1))
        ]

    # Find every file referencing HeadSlot::Stdlib / StdlibManifest / StdlibAdmission / heads/stdlib
    stdlib_consumers: List[str] = []
    app_head_consumers: List[str] = []
    comparator_consumers: List[str] = []
    for base in ["tcb", "runtime", "tooling"]:
        for p in sorted((repo / base).rglob("*.rs")):
            rel = p.relative_to(repo).as_posix()
            txt = p.read_text(encoding="utf-8")
            if re.search(r"HeadSlot::Stdlib|StdlibManifest|StdlibAdmission|heads/stdlib", txt):
                stdlib_consumers.append(rel)
            if re.search(r"HeadSlot::App|heads/app", txt):
                app_head_consumers.append(rel)
            if re.search(r"ComparatorVerdict|verify_challenge_and_solution|BUNDLED_PARALLEL_KERNELS|admit_exec", txt):
                comparator_consumers.append(rel)

    # Extract write_head schema_version from cas_write.rs
    install_sv = re.search(r"InstallRecord\s*\{\s*schema_version:\s*(\d+)", write_src)
    archive_sv = re.search(r'"schema_version",\s*JsonValue::Uint\((\d+)\)\),\s*\("kind",\s*JsonValue::from\("archive_snapshot"\)', rec_src)

    return {
        "source_files": {
            "cas_mod": {
                "path": "tcb/wrela-admit/src/cas/mod.rs",
                "sha256": sha256_file(repo / "tcb/wrela-admit/src/cas/mod.rs"),
            },
            "cas_records": {
                "path": "tcb/wrela-admit/src/cas/records.rs",
                "sha256": sha256_file(repo / "tcb/wrela-admit/src/cas/records.rs"),
            },
            "cas_write": {
                "path": "tcb/wrela-admit/src/cas_write.rs",
                "sha256": sha256_file(repo / "tcb/wrela-admit/src/cas_write.rs"),
            },
        },
        "head_checksum_domain": head_domain.group(1) if head_domain else "unknown",
        "min_paranoid_kernels": int(min_kernels.group(1)) if min_kernels else 6,
        "six_kernel_quorum": [
            "Lean default",
            "Lean paranoid",
            "lean4lean",
            "nanoda",
            "con-leche",
            "con-ron",
        ],
        "head_slots": [
            {"variant": "HeadSlot::App(BehaviorId)", "install_kind": "app_head", "rel_path": "heads/app/<behavior_id>", "notes": "Single active winner per BehaviorId; PX-21 expands to compatibility-scoped selection."},
            {"variant": "HeadSlot::Archive(BehaviorId)", "install_kind": "archive_head", "rel_path": "heads/archive/<behavior_id>", "notes": "MAP-Elites + Pareto frontier snapshot (schema_version=2)."},
            {"variant": "HeadSlot::Refutation(BehaviorId)", "install_kind": "refutation_head", "rel_path": "heads/refutation/<behavior_id>", "notes": "Verified SpecImpossible / SpecImpossibleExt refutation proof."},
            {"variant": "HeadSlot::Lift(BehaviorId)", "install_kind": "lift_head", "rel_path": "heads/lift/<behavior_id>", "notes": "Verified prior-epoch v2->v3 lifted receipt."},
            {"variant": "HeadSlot::Checker(Digest)", "install_kind": "checker_head", "rel_path": "heads/checker/<bin_digest>", "notes": "Verified Stage-2 K1 proof checker binary."},
            {"variant": "HeadSlot::Compiler", "install_kind": "compiler_head", "rel_path": "heads/compiler", "notes": "Verified Stage-2 C.bin compiler binary."},
            {"variant": "HeadSlot::Stdlib", "install_kind": "stdlib_head", "rel_path": "heads/stdlib", "notes": "LEGACY PROOF LIBRARY HEAD (StdlibManifest of distilled Lean proof modules); PX-10 splits official spec stdlib (heads/stdlib) from open prooflib (heads/prooflib)."},
        ],
        "manifest_and_record_schemas": {
            "InstallRecord": {
                "record_type": "install_record",
                "schema_version": int(install_sv.group(1)) if install_sv else 2,
                "fields": parse_struct_fields("InstallRecord"),
            },
            "ChecksummedHead": {
                "domain": head_domain.group(1) if head_domain else "wrela.cas.head.v1",
                "fields": parse_struct_fields("ChecksummedHead"),
            },
            "ReceiptBody": {
                "record_type": "receipt_body",
                "schema_version": 2,
                "receipt_kinds": parse_str_enum("ReceiptKind"),
                "fields": parse_struct_fields("ReceiptBody"),
            },
            "AdmissionReceipt": {
                "fields": ["receipt_id", "canonical_body", "telemetry"],
                "telemetry_fields": parse_struct_fields("ReceiptTelemetry"),
            },
            "MapElitesArchive": {
                "kind": "archive_snapshot",
                "schema_version": int(archive_sv.group(1)) if archive_sv else 2,
                "niche_axes": {
                    "control_style": parse_str_enum("ControlStyle"),
                    "isa_profile": parse_str_enum("IsaProfile"),
                    "size_bucket": parse_str_enum("SizeBucket"),
                    "reuse_bucket": parse_str_enum("ReuseBucket"),
                    "composition_style": parse_str_enum("CompositionStyle"),
                },
            },
            "StdlibManifest": {
                "record_type": "stdlib_manifest",
                "legacy_role": "Distilled Lean proof-library DAG (NOT curated .wrela spec stdlib)",
                "reserved_module_names": reserved_stdlib,
                "fields": parse_struct_fields("StdlibManifest"),
                "module_entry_fields": parse_struct_fields("StdlibModuleEntry"),
            },
            "LiftReceipt": {
                "record_type": "lift_receipt",
                "fields": parse_struct_fields("LiftReceipt"),
            },
        },
        "consumers": {
            "legacy_stdlib_head_consumers": stdlib_consumers,
            "app_head_consumers": app_head_consumers,
            "comparator_and_admit_consumers": comparator_consumers,
        },
    }


# ---------------------------------------------------------------------------
# Section 2: Verification Suites & Public CLI/JSON Inventory
# ---------------------------------------------------------------------------

def collect_verify_suites(repo: Path) -> Dict[str, Any]:
    vpath = repo / "verify.sh"
    txt = vpath.read_text(encoding="utf-8")

    # Extract ALL_PILLAR_ORDER
    order_m = re.search(r"ALL_PILLAR_ORDER=\(([\s\S]*?)\)", txt)
    all_order = order_m.group(1).split() if order_m else []

    # Extract suite -> pillars mapping from case "$SUITE" in ...
    suite_map: Dict[str, List[str]] = {}
    case_m = re.search(r'case "\$SUITE" in([\s\S]*?)esac\nfi', txt)
    if case_m:
        body = case_m.group(1)
        for sm in re.finditer(r"([a-z0-9]+)\)\s*\n([\s\S]*?);;", body):
            sname, sbody = sm.group(1), sm.group(2)
            if sname == "all":
                suite_map["all"] = list(all_order)
            else:
                for_m = re.search(r"for p in ([^;]+);", sbody)
                if for_m:
                    suite_map[sname] = for_m.group(1).split()
                else:
                    single_m = re.findall(r'RUN_PILLAR\["([^"]+)"\]=1', sbody)
                    suite_map[sname] = single_m

    # Extract pillar descriptions from record_pillar calls
    pillar_info: Dict[str, Dict[str, str]] = {}
    for m in re.finditer(
        r'record_pillar\s+"([^"]+)"\s+"([^"]+)"\s+"([^"]+)"', txt
    ):
        pid, suite_label, title = m.group(1), m.group(2), m.group(3)
        if pid not in pillar_info:
            pillar_info[pid] = {"id": pid, "suite": suite_label, "description": title}

    # Preserve exact execution order
    ordered_pillars = [
        pillar_info.get(pid, {"id": pid, "suite": "unknown", "description": ""})
        for pid in all_order
    ]

    # Suite descriptions from usage()
    suite_descs: Dict[str, str] = {}
    usage_m = re.search(r"Select verification suite([\s\S]*?)--pillar", txt)
    if usage_m:
        for line in usage_m.group(1).splitlines():
            dm = re.match(r"^\s+([a-z0-9]+)\s+(.+)$", line)
            if dm:
                suite_descs[dm.group(1)] = dm.group(2).strip()

    suites = []
    for sname in ["all", "core", "runtime", "extended", "targets", "stage2", "cluster", "roundtrip"]:
        suites.append(
            {
                "name": sname,
                "description": suite_descs.get(sname, ""),
                "pillar_count": len(suite_map.get(sname, [])),
                "pillars": suite_map.get(sname, []),
            }
        )

    return {
        "script_path": "verify.sh",
        "sha256": sha256_file(vpath),
        "mandatory_gate": "python3 scripts/check_tcb_boundaries.py --strict",
        "devloop_delegation": ["verify.sh --fast", "verify.sh --changed"],
        "suite_count": len(suites),
        "pillar_count": len(ordered_pillars),
        "suites": suites,
        "pillars": ordered_pillars,
    }


def collect_public_cli_inventory(repo: Path) -> Dict[str, Any]:
    # Parse `wrela` subcommands directly from tooling/wrela-cli/src/cli.rs print_help()
    cli_rs = (repo / "tooling/wrela-cli/src/cli.rs").read_text(encoding="utf-8")
    help_m = re.search(r"SUBCOMMANDS:\n([\s\S]*?)\"\s*\);", cli_rs)
    wrela_subcommands: List[Dict[str, Any]] = []
    if help_m:
        lines = help_m.group(1).splitlines()
        i = 0
        while i < len(lines):
            line = lines[i]
            m = re.match(r"^  ([a-z][a-z0-9-]*)\s*(.*)$", line)
            if m:
                name = m.group(1)
                usage_parts = [line.strip()]
                desc_parts: List[str] = []
                i += 1
                while i < len(lines) and not re.match(r"^  [a-z][a-z0-9-]*\b", lines[i]):
                    s = lines[i].strip()
                    if s:
                        if lines[i].startswith("      ") and not s.startswith(("[", "(", "|", "--")):
                            desc_parts.append(s)
                        else:
                            usage_parts.append(s)
                    i += 1
                usage = " ".join(usage_parts)
                flags = sorted(set(re.findall(r"--[a-z0-9-]+", usage)))
                wrela_subcommands.append(
                    {
                        "name": name,
                        "supports_json": "--json" in flags,
                        "flags": flags,
                        "usage": usage,
                        "summary": " ".join(desc_parts),
                    }
                )
            else:
                i += 1

    # Parse `wrela obs` subcommands from tooling/wrela-obs/src/lib.rs
    obs_rs = (repo / "tooling/wrela-obs/src/lib.rs").read_text(encoding="utf-8")
    obs_m = re.search(r"SUBCOMMANDS:\n([\s\S]*?)\"\n\}", obs_rs)
    obs_subcommands: List[Dict[str, Any]] = []
    if obs_m:
        lines = obs_m.group(1).splitlines()
        i = 0
        while i < len(lines):
            m = re.match(r"^  ([a-z][a-z0-9-]*)\s*(.*)$", lines[i])
            if m:
                name = m.group(1)
                usage_parts = [lines[i].strip()]
                desc_parts = []
                i += 1
                while i < len(lines) and not re.match(r"^  [a-z][a-z0-9-]*\b", lines[i]):
                    s = lines[i].strip()
                    if s:
                        if lines[i].startswith("      ") and not s.startswith("["):
                            desc_parts.append(s)
                        else:
                            usage_parts.append(s)
                    i += 1
                usage = " ".join(usage_parts)
                flags = sorted(set(re.findall(r"--[a-z0-9-]+", usage)))
                obs_subcommands.append(
                    {
                        "name": name,
                        "supports_json": "--json" in flags,
                        "flags": flags,
                        "usage": usage,
                        "summary": " ".join(desc_parts),
                    }
                )
            else:
                i += 1

    # Parse sidecar daemon binaries flags
    sidecar_bins = []
    for bin_name, rel in [
        ("wrela-telemetryd", "tooling/wrela-sidecars/src/bin/wrela_telemetryd.rs"),
        ("wrela-shadowd", "tooling/wrela-sidecars/src/bin/wrela_shadowd.rs"),
        ("wrela-adapterd", "tooling/wrela-sidecars/src/bin/wrela_adapterd.rs"),
    ]:
        txt = (repo / rel).read_text(encoding="utf-8")
        usage_m = re.search(r'"(usage: [^"]+)"', txt)
        flags = sorted(set(re.findall(r'"(--[a-z0-9-]+)"', txt)))
        sidecar_bins.append(
            {
                "binary": bin_name,
                "source": rel,
                "tier": "Tier 2A",
                "flags": flags,
                "usage": usage_m.group(1) if usage_m else "",
            }
        )

    # Parse wrela_intent_solver.py CLI flags
    intent_path = repo / "tooling/wrela-intent/wrela_intent_solver.py"
    intent_txt = intent_path.read_text(encoding="utf-8")
    intent_arg_m = re.search(r"def build_arg_parser\([\s\S]*?return [a-z_]+", intent_txt)
    intent_flags = (
        sorted(set(re.findall(r'"(--[a-z0-9-]+)"', intent_arg_m.group(0))))
        if intent_arg_m
        else []
    )

    # Parse wrela-admit internal subcommands (Tier 0A) & wrela-serve-core (Tier 1)
    admit_rs = (repo / "tcb/wrela-admit/src/main.rs").read_text(encoding="utf-8")
    admit_usage = re.search(r'"(usage: wrela-admit [^"]+)"', admit_rs)
    admit_subs = re.findall(r'"([a-z0-9-]+)"\s*=>\s*cmd_[a-z0-9_]+\(', admit_rs)

    serve_rs = (repo / "runtime/wrela-serve-core/src/main.rs").read_text(encoding="utf-8")
    serve_usage = re.search(r'"(usage: wrela-serve-core [^"]+)"', serve_rs)
    serve_flags = sorted(set(re.findall(r'"(--[a-z0-9-]+)"', serve_rs)))

    return {
        "tier_2a_public_clis_and_libraries": {
            "wrela_cli": {
                "crate": "tooling/wrela-cli",
                "binary": "wrela",
                "tier": "Tier 2A",
                "subcommand_count": len(wrela_subcommands),
                "subcommands": wrela_subcommands,
            },
            "wrela_dst": {
                "crate": "tooling/wrela-dst",
                "tier": "Tier 2A (library backing `wrela dst` & `wrela compare-specs`)",
                "modes": [
                    "single-node deterministic simulation (`wrela dst --spec <file> --seed <u64> --steps <n> --drop-rate --dup-rate --reorder-rate --crash-rate`)",
                    "multi-node BFT/causal cluster (`wrela dst --cluster --nodes <N> --faulty <f> --ticks <T> --consistency <model> --spec <file> [--require-verified-binary]`)",
                    "external Postgres/RabbitMQ fault simulation (`wrela dst --extern-sim --bin <worker.bin> --seed <u64> --steps <n>`)",
                    "side-by-side spec/binary comparison (`wrela compare-specs --spec-a <a.wrela> --spec-b <b.wrela> | --bin-a <a.bin> --bin-b <b.bin>`)",
                ],
                "json_support": True,
            },
            "wrela_obs": {
                "crate": "tooling/wrela-obs",
                "tier": "Tier 2A (library backing `wrela obs` & `wrela diff-shadow`)",
                "default_telemetry_dir": ".wrela-runtime/telemetry",
                "storage_layout": ["runs/<run_id>.json", "metrics.zst", "shadow_diffs.zst", "replays/<sha256>[.json]"],
                "subcommand_count": len(obs_subcommands),
                "subcommands": obs_subcommands,
            },
            "wrela_spec": {
                "crate": "tooling/wrela-spec",
                "tier": "Tier 2A (frontend library — zero soundness trust)",
                "capabilities": [
                    "ASCII UTF-8 lexer & LL(2) parser for v2/v3/v4/v5 `.wrela` grammar",
                    "Vocab loader (`vocab_*.wrela` sibling lookup; targeted for migration in PX-10/PX-16)",
                    "Static typechecker, linearity/secrecy/stratification frontend checks, Zoomable Controlled-English badges (`[PROVED]`/`[ASSUMED]`/`[CRITIC]`)",
                    "Canonical split TLV encoder (`encode_behavior_wire` -> `BehaviorId`, `encode_deploy_wire` -> `DeployId`)",
                    "Lean `Challenge.lean` emitter (`lean_emit.rs`)",
                ],
            },
            "wrela_policy": {
                "crate": "tooling/wrela-policy",
                "tier": "Tier 2A (library backing promotion, MAP-Elites, distill, procgen, CAS admin)",
                "modules": ["bridge", "cas_admin", "challenge", "intent", "policy", "procgen", "scratch", "zstd_codec"],
            },
            "wrela_sidecars": {
                "crate": "tooling/wrela-sidecars",
                "tier": "Tier 2A (OS-isolated unprivileged sidecar daemons)",
                "binaries": sidecar_bins,
            },
            "wrela_intent": {
                "path": "tooling/wrela-intent/wrela_intent_solver.py",
                "tier": "Tier 2A (Python 3 stdlib + live Z3 SMT-LIB2 solver backing `wrela probe|imply|lint-spec`)",
                "sha256": sha256_file(intent_path),
                "modes": ["probe", "imply", "lint", "--self-test"],
                "flags": intent_flags,
                "epistemic_badges": ["[PROVED]", "[SMT-BOUNDED]", "[SMT-UNSAT-CORE]", "[COUNTEREXAMPLE]", "[UNVERIFIED-CLAUSE]", "[ASSUMED]", "[CRITIC]"],
                "json_support": True,
            },
        },
        "tier_0a_and_tier_1_binaries": {
            "wrela_admit": {
                "crate": "tcb/wrela-admit",
                "binary": "wrela-admit",
                "tier": "Tier 0A (standalone admission binary; resolved adjacent to current_exe, spawned with env_clear)",
                "subcommand_count": len(admit_subs),
                "subcommands": admit_subs,
                "usage": admit_usage.group(1) if admit_usage else "",
            },
            "wrela_serve_core": {
                "crate": "runtime/wrela-serve-core",
                "binary": "wrela-serve-core",
                "tier": "Tier 1 (standalone zero-dependency execution micro-runner)",
                "flags": serve_flags,
                "usage": serve_usage.group(1) if serve_usage else "",
            },
        },
    }


# ---------------------------------------------------------------------------
# Section 3: Complete Reference Specs & Seed Fixtures Inventory
# ---------------------------------------------------------------------------

def _extract_type_bounds(clean: str) -> List[str]:
    """Extract type bounds with balanced angle-bracket nesting (e.g. Array<Fixed<1000>>[1..64])."""
    found: set[str] = set()
    n = len(clean)
    for m in re.finditer(r"\b(Array|Bitset|Map|Fixed|Bag)<", clean):
        ctor = m.group(1)
        start = m.start()
        i = m.end() - 1  # points at '<'
        depth = 0
        ok = False
        while i < n:
            ch = clean[i]
            if ch in "\n;{}":
                break
            if ch == "<":
                depth += 1
            elif ch == ">":
                depth -= 1
                if depth == 0:
                    ok = True
                    i += 1
                    break
            i += 1
        if not ok:
            continue
        if ctor == "Array":
            if i < n and clean[i] == "[":
                j = clean.find("]", i + 1)
                if j != -1 and "\n" not in clean[i : j + 1]:
                    found.add(clean[start : j + 1])
        else:
            found.add(clean[start:i])
    for m in re.finditer(r"\b(?:Bytes\[[^\]]+\]|Real\s*\+-\s*[^\s,)\]]+)", clean):
        found.add(m.group(0))
    return sorted(found)


def parse_wrela_spec_file(rel_path: str, txt: str) -> Dict[str, Any]:
    lines = txt.splitlines()
    # Strip comments for declaration parsing
    clean_lines = []
    for ln in lines:
        s = re.sub(r"(?:#|//).*$", "", ln)
        clean_lines.append(s)
    clean = "\n".join(clean_lines)

    top_blocks = re.findall(
        r"^(spec|machine|compose|stream|relate|protocol|crn|vocab|deploy|hyperproperty)\s+([A-Za-z0-9_]+)",
        clean,
        re.M,
    )
    primary_kinds = [k for k, _ in top_blocks if k not in ("deploy", "hyperproperty")]
    is_cheat = (
        rel_path.startswith("cas_seed/cheats/")
        or "impossible" in Path(rel_path).name
        or rel_path.endswith(".wrela.cheat")
    )
    if rel_path.endswith(".wrela.spec"):
        spec_kind = "stage2_spec"
    elif is_cheat:
        base_k = primary_kinds[0] if primary_kinds else "cheat"
        spec_kind = f"cheat({base_k})"
    elif "compose" in primary_kinds:
        spec_kind = "compose"
    elif "relate" in primary_kinds:
        spec_kind = "codec/relate"
    elif "stream" in primary_kinds:
        spec_kind = "stream"
    elif "protocol" in primary_kinds:
        spec_kind = "protocol"
    elif "crn" in primary_kinds:
        spec_kind = "crn"
    elif "vocab" in primary_kinds:
        spec_kind = "vocab"
    elif "machine" in primary_kinds:
        spec_kind = "machine"
    elif "spec" in primary_kinds:
        spec_kind = "pure"
    else:
        spec_kind = "unknown"

    params = [
        {"name": m.group(1), "type": m.group(2).strip(), "value": m.group(3).strip()}
        for m in re.finditer(
            r"^\s*param\s+([A-Za-z0-9_]+)\s*:\s*([^=]+?)\s*=\s*([^\n;]+)", clean, re.M
        )
    ]
    structs = re.findall(r"^\s*struct\s+([A-Za-z0-9_]+)", clean, re.M)
    enums = re.findall(r"^\s*enum\s+([A-Za-z0-9_]+)", clean, re.M)
    inductives = re.findall(r"^\s*inductive\s+([A-Za-z0-9_]+)", clean, re.M)
    vocabs_used = re.findall(r"^\s*(?:use\s+vocab|import)\s+([A-Za-z0-9_]+)", clean, re.M)

    inputs = [
        {"name": m.group(1), "type": m.group(2).strip()}
        for m in re.finditer(r"^\s*input\s+([A-Za-z0-9_]+)\s*:\s*([^\n{;]+)", clean, re.M)
    ]
    outputs = [
        {"name": m.group(1), "type": m.group(2).strip()}
        for m in re.finditer(r"^\s*output\s+([A-Za-z0-9_]+)\s*:\s*([^\n{;]+)", clean, re.M)
    ]
    # Also capture relate header parameters: relate name(a : T1, b : T2)
    relate_m = re.search(r"^\s*relate\s+[A-Za-z0-9_]+\s*\(([^)]+)\)", clean, re.M)
    relate_params = []
    if relate_m:
        for p in relate_m.group(1).split(","):
            if ":" in p:
                k, t = p.split(":", 1)
                relate_params.append({"name": k.strip(), "type": t.strip()})

    states = [
        {
            "durability": m.group(1),
            "name": m.group(2),
            "type": m.group(3).strip(),
        }
        for m in re.finditer(
            r"^\s*state\s+(durable|ephemeral)\s+([A-Za-z0-9_]+)\s*:\s*([^=\n{;]+)", clean, re.M
        )
    ]
    handlers = re.findall(r"^\s*on\s+([A-Za-z0-9_]+)\s*(?:\(|{)", clean, re.M)
    effects = re.findall(r"^\s*effect\s+([A-Za-z0-9_]+)", clean, re.M)
    invariants = [
        m.group(1).strip()
        for m in re.finditer(r"^\s*invariant\s+([^\n]+)", clean, re.M)
    ]
    budgets = [
        m.group(1).strip()
        for m in re.finditer(r"^\s*budget\s+([^\n]+)", clean, re.M)
    ]
    within_clauses = [
        m.group(1).strip()
        for m in re.finditer(r"^\s*within\s+([^\n]+)", clean, re.M)
    ]
    recover_clauses = [
        m.group(1).strip()
        for m in re.finditer(r"^\s*recover\s+([^\n]+)", clean, re.M)
    ]
    roundtrips = re.findall(r"^\s*roundtrip\s+([A-Za-z0-9_]+)", clean, re.M)
    targets = sorted(set(re.findall(r"\btarget\(([^)]+)\)", clean)))
    type_bounds = _extract_type_bounds(clean)

    return {
        "spec_kind": spec_kind,
        "top_level_blocks": [{"kind": k, "name": n} for k, n in top_blocks],
        "vocabs_imported": vocabs_used,
        "params": params,
        "structs": structs,
        "enums": enums,
        "inductives": inductives,
        "inputs": inputs,
        "outputs": outputs,
        "relate_params": relate_params,
        "states": states,
        "handlers": handlers,
        "effects": effects,
        "invariants": invariants,
        "budgets": budgets,
        "within_clauses": within_clauses,
        "recover_clauses": recover_clauses,
        "roundtrips": roundtrips,
        "declared_targets": targets,
        "type_bounds": type_bounds,
    }


def collect_specs_and_seed_inventory(
    repo: Path, hist_idx: Dict[str, Any]
) -> Dict[str, Any]:
    wrela_specs: List[Dict[str, Any]] = []
    # All .wrela under specs/ and cas_seed/ plus .wrela.cheat and .wrela.spec
    spec_paths = sorted(
        list((repo / "specs").rglob("*.wrela"))
        + list((repo / "cas_seed").rglob("*.wrela"))
        + list((repo / "cas_seed").rglob("*.wrela.cheat"))
        + list((repo / "cas_seed").rglob("*.wrela.spec"))
    )

    for p in spec_paths:
        rel = p.relative_to(repo).as_posix()
        raw = p.read_bytes()
        txt = raw.decode("utf-8")
        parsed = parse_wrela_spec_file(rel, txt)
        hist = resolve_historical_mapping(rel, raw, hist_idx)
        wrela_specs.append(
            {
                "path": rel,
                "tree": "specs" if rel.startswith("specs/") else "cas_seed",
                "sha256": sha256_bytes(raw),
                "bytes": len(raw),
                "lines": len(txt.splitlines()),
                "historical": hist,
                **parsed,
            }
        )

    # Complete cas_seed fixture inventory (all 200 files)
    cas_seed_fixtures: List[Dict[str, Any]] = []
    cat_counts: Dict[str, int] = {}
    for p in sorted((repo / "cas_seed").rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(repo).as_posix()
        raw = p.read_bytes()
        suffix = p.suffix
        if rel.endswith(".bin"):
            cat = "rv64_binary"
        elif rel.endswith(".lean"):
            cat = "lean_cheat" if ("/cheats/" in rel or Path(rel).name.startswith("cheat_")) else "lean_proof"
        elif rel.endswith(".wrela"):
            cat = "wrela_cheat" if rel.startswith("cas_seed/cheats/") else "wrela_e2e_spec"
        elif rel.endswith(".wrela.cheat"):
            cat = "wrela_hardening_cheat"
        elif rel.endswith(".wrela.spec"):
            cat = "stage2_wrela_spec"
        elif rel.endswith(".py"):
            cat = "python_script"
        elif rel.endswith(".txt"):
            cat = "cost_bound_txt"
        elif rel.endswith(".json"):
            cat = "suite_manifest_json"
        elif rel.endswith(".md"):
            cat = "suite_readme_md"
        else:
            cat = f"other({suffix})"
        cat_counts[cat] = cat_counts.get(cat, 0) + 1
        hist = resolve_historical_mapping(rel, raw, hist_idx)
        entry: Dict[str, Any] = {
            "path": rel,
            "category": cat,
            "bytes": len(raw),
            "sha256": sha256_bytes(raw),
            "historical": hist,
        }
        if cat == "rv64_binary":
            entry["rv64_words"] = len(raw) // 4
        if cat == "cost_bound_txt":
            entry["cost_csv"] = raw.decode("utf-8").strip()
        cas_seed_fixtures.append(entry)

    return {
        "counts": {
            "specs_wrela": sum(1 for s in wrela_specs if s["tree"] == "specs"),
            "cas_seed_wrela": sum(
                1 for s in wrela_specs if s["tree"] == "cas_seed" and s["path"].endswith(".wrela")
            ),
            "cas_seed_wrela_cheat": sum(
                1 for s in wrela_specs if s["path"].endswith(".wrela.cheat")
            ),
            "cas_seed_stage2_spec": sum(
                1 for s in wrela_specs if s["path"].endswith(".wrela.spec")
            ),
            "total_spec_files": len(wrela_specs),
            "total_cas_seed_files": len(cas_seed_fixtures),
            "cas_seed_by_category": dict(sorted(cat_counts.items())),
        },
        "wrela_specs": wrela_specs,
        "cas_seed_fixtures": cas_seed_fixtures,
    }


# ---------------------------------------------------------------------------
# Section 4: Actual Theorem Bounds, Artifacts & Corpus Rule Classification
# ---------------------------------------------------------------------------

def parse_lean_file_summary(repo: Path, rel_path: str) -> Dict[str, Any]:
    p = repo / rel_path
    raw = p.read_bytes()
    txt = raw.decode("utf-8")
    imports = re.findall(r"^import\s+(\S+)", txt, re.M)
    wrela_core_imports = sorted(m for m in imports if m == "WrelaCore" or m.startswith("WrelaCore."))
    wrela_target_imports = sorted(
        m for m in imports if m == "WrelaTargets" or m.startswith("WrelaTargets.")
    )
    local_imports = sorted(
        m for m in imports if not m.startswith(("WrelaCore", "WrelaTargets", "WrelaCI"))
    )

    # Numeric bound constants
    consts: Dict[str, str] = {}
    for m in re.finditer(
        r"^(?:def|abbrev)\s+([A-Za-z0-9_]+)\s*:\s*(?:Nat|Int|U64|Word|BitVec\s+\d+)\s*:=\s*([^\n]+)",
        txt,
        re.M,
    ):
        consts[m.group(1)] = m.group(2).strip()

    # Public theorems (non-private)
    theorems: List[Dict[str, Any]] = []
    for m in re.finditer(r"^(?:protected\s+)?theorem\s+([A-Za-z0-9_.\x27]+)\b", txt, re.M):
        tname = m.group(1)
        chunk = txt[m.start() : m.start() + 1400]
        end_m = re.search(r":=\s*(?:by\b|⟨|fun\b)", chunk)
        sig = re.sub(r"\s+", " ", (chunk[: end_m.start()] if end_m else chunk[:320]).strip())
        # Extract explicit bound/inequality predicates from signature
        bounds = sorted(
            set(
                b.strip()
                for b in re.findall(
                    r"(?:[A-Za-z0-9_.()]+\s*(?:≤|<=|<|≥|>=)\s*[A-Za-z0-9_.*+^/ ()#]+|\b[0-9]+\s*(?:≤|<=|<)\s*[A-Za-z0-9_.()]+)",
                    sig,
                )
                if len(b.strip()) <= 64
            )
        )[:8]
        theorems.append(
            {
                "name": tname,
                "bounds_extracted": bounds,
                "signature_prefix": sig[:240],
            }
        )

    defs_count = len(
        re.findall(r"^(?:protected\s+)?(?:def|structure|inductive)\s+[A-Za-z0-9_.\x27]+", txt, re.M)
    )
    return {
        "path": rel_path,
        "sha256": sha256_bytes(raw),
        "bytes": len(raw),
        "lines": len(txt.splitlines()),
        "wrela_core_imports": wrela_core_imports,
        "wrela_target_imports": wrela_target_imports,
        "local_imports": local_imports,
        "numeric_constants": consts,
        "public_def_struct_inductive_count": defs_count,
        "public_theorem_count": len(theorems),
        "public_theorems": theorems,
    }


def build_curated_theorem_bounds_matrix(repo: Path) -> List[Dict[str, Any]]:
    """
    Exact per-spec / per-proof concrete bounds, artifact digests, and Corpus Rule
    classification. Every file path and binary digest is verified live on disk.
    """
    def bin_info(rel: Optional[str]) -> Optional[Dict[str, Any]]:
        if not rel:
            return None
        p = repo / rel
        if not p.is_file():
            raise FileNotFoundError(f"Expected artifact missing on disk: {rel}")
        raw = p.read_bytes()
        return {
            "path": rel,
            "bytes": len(raw),
            "rv64_words": len(raw) // 4,
            "sha256": sha256_bytes(raw),
        }

    def cost_info(rel: Optional[str]) -> Optional[str]:
        if not rel:
            return None
        return (repo / rel).read_text(encoding="utf-8").strip()

    rows: List[Dict[str, Any]] = [
        # ---- Mandatory Regression & High-Priority Reference Specs ----
        {
            "id": "rle_codec_spec_impossible",
            "reference_spec": "specs/algorithms/rle_codec.wrela",
            "historical_spec": "specs/v4/rle_codec.wrela",
            "lean_proof_file": None,
            "theorem_names": [],
            "target_isa": "RV64IM (flat-memory ABI)",
            "target_imports": ["WrelaCore.Constitution.ExtendedSpec", "WrelaCore.Core.RelationsAndOwnership"],
            "spec_bounds": "raw : Bytes[0..1024], encoded : Array<RleRun>[0..512], run_len in [1..255], universal encode_then_decode forall b : Bytes[0..1024], budget <= 24*len(raw)+64",
            "proved_theorem_bounds": "NONE — mathematically impossible: (1) 513-byte alternating input [0,1,0,1,...] requires 513 runs > 512 cap; (2) 512 runs encode to 1 + 2*512 = 1025 words > EXT_OUT_MAX_WORDS (1024)",
            "binary_artifact": None,
            "cost_bound": None,
            "corpus_rule": {
                "faithfully_represented": "parses_and_lowers_with_roundtrip_check",
                "meaningful_and_realizable": "mathematically_impossible",
                "exact_binary_receipt_status": "impossible_must_refute_never_admit",
                "bounds_parity_with_reference_spec": "impossible_spec",
            },
            "mandatory_regression": True,
        },
        {
            "id": "rle_codec_exact_e2e",
            "reference_spec": "cas_seed/e2e_proofs/domains/rle_codec_exact.wrela",
            "historical_spec": "cas_seed/v3_e2e_proofs/v4/rle_codec_exact.wrela",
            "lean_proof_file": "cas_seed/e2e_proofs/domains/rle_codec/Solution.lean",
            "theorem_names": [
                "candidate_words_exact",
                "candidate_cost_exact",
                "candidate_total_correct",
                "candidate_budget_ok",
                "spec_non_vacuous",
            ],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.ExtendedSpec", "WrelaCore.Core.RelationsAndOwnership"],
            "spec_bounds": "raw : Bytes[0..511], encoded : Array<RleRun>[0..511], 1+2*511 = 1023 <= EXT_OUT_MAX_WORDS (1024), budget <= 24*len(raw)+64",
            "proved_theorem_bounds": "Exact 511/511 logical and frame bounds (Bytes[0..511] <-> Array<RleRun>[0..511]), unified cmd=0 encode / cmd=1 decode, total status=1 rejection of malformed runs, RoundTripSound, cost 19n + 17 <= 24n + 64",
            "binary_artifact": bin_info("cas_seed/e2e_proofs/domains/rle_codec/prog.bin"),
            "cost_bound": cost_info("cas_seed/e2e_proofs/domains/rle_codec/cost.txt"),
            "corpus_rule": {
                "faithfully_represented": "certified_via_lex_roundtrip_and_challenge",
                "meaningful_and_realizable": "realizable",
                "exact_binary_receipt_status": "e2e_6k_admitted_exact_spec",
                "bounds_parity_with_reference_spec": "exact_match",
            },
            "mandatory_regression": True,
        },
        {
            "id": "rle_codec_standalone",
            "reference_spec": "specs/algorithms/rle_codec.wrela",
            "historical_spec": "specs/v4/rle_codec.wrela",
            "lean_proof_file": "cas_seed/domain_target_proofs/domains/RleCodecProof.lean",
            "theorem_names": [
                "WrelaV4V5.RleCodec.rle_birel255_roundTripSound",
                "WrelaV4V5.RleCodec.rle_encode_rv64_exact",
                "WrelaV4V5.RleCodec.rle_decode_rv64_exact",
                "WrelaV4V5.RleCodec.rle_rv64_roundtrip_sound",
            ],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.Bridge", "WrelaCore.Core.RelationsAndOwnership"],
            "spec_bounds": "raw : Bytes[0..1024], encoded : Array<RleRun>[0..512]",
            "proved_theorem_bounds": "Narrowed standalone proof: bs.length <= 512 (encode) and (rleExpand runs).length <= 512 (decode), steps <= 24*len + 64; separate 29-word rle_encode.bin + 18-word rle_decode.bin",
            "binary_artifact": bin_info("cas_seed/domain_target_proofs/bins/rle_encode.bin"),
            "secondary_binary_artifact": bin_info("cas_seed/domain_target_proofs/bins/rle_decode.bin"),
            "cost_bound": "steps <= 24 * len + 64",
            "corpus_rule": {
                "faithfully_represented": "standalone_lean_model",
                "meaningful_and_realizable": "realizable_at_narrowed_bound_512",
                "exact_binary_receipt_status": "standalone_6k_narrowed_proof",
                "bounds_parity_with_reference_spec": "narrowed_or_adapted",
            },
            "mandatory_regression": False,
        },
        {
            "id": "ledger_tautology_regression",
            "reference_spec": "specs/machines/ledger.wrela",
            "historical_spec": "specs/ledger.wrela",
            "lean_proof_file": "cas_seed/stage1_compiler/wrela_compiler.py",
            "theorem_names": ["candidate_total_correct", "candidate_budget_ok", "spec_non_vacuous"],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.Bridge"],
            "spec_bounds": "param accounts = 4, state durable bal : Array<U64>[4], verbatim `invariant sum(bal) == sum(bal)` (TAUTOLOGY!), budget steps <= 128",
            "proved_theorem_bounds": "Stage-1 compiler emits 6-kernel-admitted RV64IM binary for 4-account transfer <= 128 steps, BUT invariant `sum(bal) == sum(bal)` is trivially true and does NOT enforce relational conservation `sum(bal') == sum(bal)`",
            "binary_artifact": None,
            "cost_bound": "steps <= 128 (generated dynamically by Pillar 6)",
            "corpus_rule": {
                "faithfully_represented": "certified_via_lex_roundtrip_and_challenge",
                "meaningful_and_realizable": "tautological_invariant",
                "exact_binary_receipt_status": "generator_6k_admitted",
                "bounds_parity_with_reference_spec": "exact_match_to_tautological_spec",
            },
            "mandatory_regression": True,
        },
        # ---- Extended E2E Proofs (cas_seed/e2e_proofs/extended/) ----
        {
            "id": "bytes_filter_e2e",
            "reference_spec": "specs/algorithms/bytes_filter.wrela",
            "historical_spec": "specs/v3/bytes_filter.wrela",
            "lean_proof_file": "cas_seed/e2e_proofs/extended/bytes_filter/Solution.lean",
            "theorem_names": ["candidate_words_exact", "candidate_cost_exact", "candidate_total_correct", "candidate_budget_ok", "spec_non_vacuous"],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.ExtendedSpec"],
            "spec_bounds": "data : Bytes[1..1024], threshold : U8, out : Bytes[0..1024], budget steps <= 16*len(data)+32",
            "proved_theorem_bounds": "Exact match: data : Bytes[1..1024], order-preserving count/forall/exists, 15 words (60 B), cost 6n + 9 <= 16n + 32 (plus standalone BytesFilterProof.lean)",
            "binary_artifact": bin_info("cas_seed/e2e_proofs/extended/bytes_filter/prog.bin"),
            "cost_bound": cost_info("cas_seed/e2e_proofs/extended/bytes_filter/cost.txt"),
            "corpus_rule": {
                "faithfully_represented": "certified_via_lex_roundtrip_and_challenge",
                "meaningful_and_realizable": "realizable",
                "exact_binary_receipt_status": "e2e_6k_admitted_exact_spec",
                "bounds_parity_with_reference_spec": "exact_match",
            },
        },
        {
            "id": "ml_scorer_e2e",
            "reference_spec": "specs/algorithms/ml_scorer.wrela",
            "historical_spec": "specs/v3/ml_scorer.wrela",
            "lean_proof_file": "cas_seed/e2e_proofs/extended/ml_scorer/Solution.lean",
            "theorem_names": ["candidate_words_exact", "candidate_cost_exact", "candidate_total_correct", "candidate_budget_ok", "spec_non_vacuous"],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.ExtendedSpec"],
            "spec_bounds": "features : Array<Fixed<1000>>[1..64] in [-10000, 10000], score : Fixed<1000> in [0, 1000], decision <= 1, 2-run Lipschitz hyper <= fixed_raw(50) for |f1[i]-f2[i]| <= fixed_raw(10), budget steps <= 32*len(features)+128",
            "proved_theorem_bounds": "Exact match: Array<Fixed<1000>>[1..64], clamped score [0..1000], decision threshold 500, 2-run Lipschitz <= 50, 26 words (104 B), cost 6n + 20 <= 32n + 128 (plus standalone MlScorerProof.lean)",
            "binary_artifact": bin_info("cas_seed/e2e_proofs/extended/ml_scorer/prog.bin"),
            "cost_bound": cost_info("cas_seed/e2e_proofs/extended/ml_scorer/cost.txt"),
            "corpus_rule": {
                "faithfully_represented": "certified_via_lex_roundtrip_and_challenge",
                "meaningful_and_realizable": "realizable",
                "exact_binary_receipt_status": "e2e_6k_admitted_exact_spec",
                "bounds_parity_with_reference_spec": "exact_match",
            },
        },
        {
            "id": "sealed_auction_array_e2e",
            "reference_spec": "specs/machines/sealed_auction.wrela",
            "historical_spec": "specs/v3/sealed_auction.wrela",
            "e2e_variant_spec": "cas_seed/e2e_proofs/extended/sealed_auction_array.wrela",
            "lean_proof_file": "cas_seed/e2e_proofs/extended/sealed_auction_array/Solution.lean",
            "theorem_names": ["candidate_words_exact", "candidate_cost_exact", "candidate_total_correct", "candidate_budget_ok", "spec_non_vacuous"],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.ExtendedSpec"],
            "spec_bounds": "Reference spec: bids : Map<U64, U64> secret (4-slot canonical cap in ExtendedSpec), recover within 1 steps, DeclassifyingNI, budget steps <= 256",
            "proved_theorem_bounds": "Adapted E2E variant uses `Array<U64>[4] secret` instead of `Map<U64, U64>`; 97 words (388 B), constant-time branchless bid & close, DeclassifyingNI, SelfStabilizing 1, cost <= 51 <= 256 (standalone SealedAuctionProof.lean also uses 4-slot bids)",
            "binary_artifact": bin_info("cas_seed/e2e_proofs/extended/sealed_auction_array/prog.bin"),
            "cost_bound": cost_info("cas_seed/e2e_proofs/extended/sealed_auction_array/cost.txt"),
            "corpus_rule": {
                "faithfully_represented": "variant_certified_via_lex_roundtrip_and_challenge",
                "meaningful_and_realizable": "realizable",
                "exact_binary_receipt_status": "e2e_6k_admitted_narrowed_variant",
                "bounds_parity_with_reference_spec": "narrowed_or_adapted",
            },
        },
        {
            "id": "dbsp_running_sum_compact_e2e",
            "reference_spec": "specs/streams/dbsp_running_sum.wrela",
            "historical_spec": "specs/v3/dbsp_running_sum.wrela",
            "e2e_variant_spec": "cas_seed/e2e_proofs/extended/dbsp_running_sum_compact.wrela",
            "lean_proof_file": "cas_seed/e2e_proofs/extended/dbsp_running_sum_compact/Solution.lean",
            "theorem_names": ["candidate_words_exact", "candidate_cost_exact", "candidate_total_correct", "candidate_budget_ok", "spec_non_vacuous"],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.ExtendedSpec"],
            "spec_bounds": "Reference spec: buckets = 64, delta : Array<DeltaEntry>[1..256] (keyed prefix sums), within 32*len(delta)+64 steps, budget <= 16*len(delta)+32",
            "proved_theorem_bounds": "Narrowed E2E variant: buckets = 4 (vs 64), keyed delta : Array<DeltaEntry>[1..256], top-level require/ensure, 26 words (104 B), cost 13n + 13 <= 16n + 64, within 32n + 96 steps; standalone DbspRunningSumProof.lean proves 1-bucket scalar accumulator over delta.length <= 256",
            "binary_artifact": bin_info("cas_seed/e2e_proofs/extended/dbsp_running_sum_compact/prog.bin"),
            "cost_bound": cost_info("cas_seed/e2e_proofs/extended/dbsp_running_sum_compact/cost.txt"),
            "corpus_rule": {
                "faithfully_represented": "variant_certified_via_lex_roundtrip_and_challenge",
                "meaningful_and_realizable": "realizable",
                "exact_binary_receipt_status": "e2e_6k_admitted_narrowed_variant",
                "bounds_parity_with_reference_spec": "narrowed_or_adapted",
            },
        },
        # ---- Domains E2E Proofs (cas_seed/e2e_proofs/domains/) ----
        {
            "id": "self_stab_counter_e2e",
            "reference_spec": "specs/machines/self_stab_counter.wrela",
            "historical_spec": "specs/v4/self_stab_counter.wrela",
            "lean_proof_file": "cas_seed/e2e_proofs/domains/self_stab_counter/Solution.lean",
            "theorem_names": ["candidate_words_exact", "candidate_cost_exact", "candidate_total_correct", "candidate_budget_ok", "spec_non_vacuous"],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.ExtendedSpec", "WrelaCore.Core.RelationsAndOwnership"],
            "spec_bounds": "MAX_COUNTER = 1000, 4-word state [counter, mirror, parity, clean], recover within 2 steps via scrub(), budget steps <= 96, effects <= 1",
            "proved_theorem_bounds": "Exact match: arbitrary 4-word corrupted state -> SelfStabilizing 2 via scrub(), 106 words (424 B), cost 57 <= 96 steps, <= 1 effect (plus standalone SelfStabCounterProof.lean)",
            "binary_artifact": bin_info("cas_seed/e2e_proofs/domains/self_stab_counter/prog.bin"),
            "cost_bound": cost_info("cas_seed/e2e_proofs/domains/self_stab_counter/cost.txt"),
            "corpus_rule": {
                "faithfully_represented": "certified_via_lex_roundtrip_and_challenge",
                "meaningful_and_realizable": "realizable",
                "exact_binary_receipt_status": "e2e_6k_admitted_exact_spec",
                "bounds_parity_with_reference_spec": "exact_match",
            },
        },
        {
            "id": "optics_pbr_cel_pixel_e2e",
            "reference_spec": "specs/streams/optics_pbr_cel.wrela",
            "historical_spec": "specs/v4/optics_pbr_cel.wrela",
            "e2e_variant_spec": "cas_seed/e2e_proofs/domains/optics_pbr_cel_pixel.wrela",
            "lean_proof_file": "cas_seed/e2e_proofs/domains/optics_pbr_cel_pixel/Solution.lean",
            "theorem_names": ["candidate_words_exact", "candidate_cost_exact", "candidate_total_correct", "candidate_budget_ok", "spec_non_vacuous"],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.ExtendedSpec", "WrelaTargets.Domains.Physics"],
            "spec_bounds": "Reference spec: TILE_PIXELS = 256 (4,884 input words > 2,048 IN_BASE; 2,305 output words > 1,024 OUT_BASE), cross-file vocab structs, out-of-scope palette invariant, self-referential `next frame_index = frame_index + 1`",
            "proved_theorem_bounds": "Narrowed E2E single-pixel variant (39 input words, 12 output words, inline structs): 130 words (520 B), Fixed<65536>, Real +- 1/256, cost 130 <= 512 steps (standalone OpticsPbrCelProof.lean also proves single-sample fixed-point)",
            "binary_artifact": bin_info("cas_seed/e2e_proofs/domains/optics_pbr_cel_pixel/prog.bin"),
            "cost_bound": cost_info("cas_seed/e2e_proofs/domains/optics_pbr_cel_pixel/cost.txt"),
            "corpus_rule": {
                "faithfully_represented": "reference_spec_abi_and_scope_blocked__variant_certified",
                "meaningful_and_realizable": "abi_blocked_at_256_tile__realizable_at_1_pixel",
                "exact_binary_receipt_status": "e2e_6k_admitted_narrowed_variant",
                "bounds_parity_with_reference_spec": "narrowed_or_adapted",
            },
        },
        # ---- Extended Standalone 6-Kernel Suite (cas_seed/extended_proofs/) ----
        {
            "id": "rmq_pg_worker_standalone",
            "reference_spec": "specs/machines/rmq_pg_worker.wrela",
            "historical_spec": "specs/v3/rmq_pg_worker.wrela",
            "lean_proof_file": "cas_seed/extended_proofs/lean/RmqPgWorkerProof.lean",
            "theorem_names": [
                "V3Proofs.RmqPgWorker.rmqPgWorker_extern_assumed",
                "V3Proofs.RmqPgWorker.rmqPgWorker_rv64_step_correct",
                "V3Proofs.RmqPgWorker.rmqPgWorker_rv64_trace_safety",
                "V3Proofs.RmqPgWorker.rmqPgWorker_core_no_double_write",
            ],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.Bridge", "WrelaCore.Core.RelationsAndOwnership"],
            "spec_bounds": "processed_ids : Bitset<64>, processed_count : U64, msg_id < 64, extern Postgres/RabbitMQ, budget steps <= 512, effects <= 4",
            "proved_theorem_bounds": "Exact 64-message Bitset<64> dedup window, 40 words (160 B), cost <= 512, effects <= 4, commit-before-ACK trace safety under explicit extern [ASSUMED] contract",
            "binary_artifact": bin_info("cas_seed/extended_proofs/bins/rmq_pg_worker.bin"),
            "cost_bound": "steps <= 512, effects <= 4",
            "corpus_rule": {
                "faithfully_represented": "standalone_lean_model",
                "meaningful_and_realizable": "realizable_modulo_extern_assumptions",
                "exact_binary_receipt_status": "standalone_6k_exact_bounds",
                "bounds_parity_with_reference_spec": "exact_match",
            },
        },
        {
            "id": "online_bandit_standalone",
            "reference_spec": "specs/machines/online_bandit.wrela",
            "historical_spec": "specs/v3/online_bandit.wrela",
            "lean_proof_file": "cas_seed/extended_proofs/lean/OnlineBanditProof.lean",
            "theorem_names": [
                "V3Proofs.OnlineBandit.onlineBandit_rv64_step_preserves_inv",
                "V3Proofs.OnlineBandit.onlineBandit_multi_step_non_divergent",
            ],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.Bridge", "WrelaCore.Core.DataAndStreams"],
            "spec_bounds": "4 arms, weights in [-10000, 10000], step delta <= 100, MAX_PULLS = 10^9, budget steps <= 256",
            "proved_theorem_bounds": "Exact match: 4 arms, [-10000, 10000] clamp, |w'-w| <= 100, 69 words (276 B), cost <= 256",
            "binary_artifact": bin_info("cas_seed/extended_proofs/bins/online_bandit.bin"),
            "cost_bound": "steps <= 256",
            "corpus_rule": {
                "faithfully_represented": "standalone_lean_model",
                "meaningful_and_realizable": "realizable",
                "exact_binary_receipt_status": "standalone_6k_exact_bounds",
                "bounds_parity_with_reference_spec": "exact_match",
            },
        },
        {
            "id": "randomized_select_standalone",
            "reference_spec": "specs/algorithms/randomized_select.wrela",
            "historical_spec": "specs/v3/randomized_select.wrela",
            "lean_proof_file": "cas_seed/extended_proofs/lean/RandomizedSelectProof.lean",
            "theorem_names": [
                "V3Proofs.RandomizedSelect.rselect_las_vegas_prob_one",
                "V3Proofs.RandomizedSelect.rselect_expectedStepsBound",
                "V3Proofs.RandomizedSelect.quickselect_general_linear_expected_steps",
                "V3Proofs.RandomizedSelect.rselect_worst_case_steps_bound",
            ],
            "target_isa": "Model-level (no RV64 binary)",
            "target_imports": ["WrelaCore.Core.HyperProbReflect"],
            "spec_bounds": "xs : Array<U64>[1..1024], k < len(xs), prob(exact) >= 1/1, budget expected_steps <= 12*len(xs)+32, budget steps <= 4*len(xs)*len(xs)+64, target(rv64ima_zkr)",
            "proved_theorem_bounds": "NARROWED (model-level, no RV64 binary): rselect_las_vegas_prob_one (prob = 1) and rselect_worst_case_steps_bound (<= 4*n^2 + 64) hold for all xs; rselect_expectedStepsBound proves ExpectedStepsBound <= 12*n + 32 over uniform4Tapes ONLY for 1 <= len(xs) <= 25 (narrowed from 1..1024!), while quickselect_general_linear_expected_steps bounds the abstract recurrence quickselectRecurrence n <= 4*n <= 12*n + 32 for all n",
            "binary_artifact": None,
            "cost_bound": "expected_steps <= 12*n + 32 (uniform4Tapes, 1 <= n <= 25); worst_case <= 4*n^2 + 64 (model-level)",
            "corpus_rule": {
                "faithfully_represented": "standalone_lean_model",
                "meaningful_and_realizable": "realizable_model_only",
                "exact_binary_receipt_status": "standalone_6k_model_proof_no_bin",
                "bounds_parity_with_reference_spec": "narrowed_or_adapted",
            },
        },
        {
            "id": "causal_pricing_standalone",
            "reference_spec": "specs/algorithms/causal_pricing.wrela",
            "historical_spec": "specs/v3/causal_pricing.wrela",
            "lean_proof_file": "cas_seed/extended_proofs/lean/CausalPricingProof.lean",
            "theorem_names": [
                "V3Proofs.CausalPricing.causalPricing_output_bounds",
                "V3Proofs.CausalPricing.causalPricing_interventional_monotonicity",
                "V3Proofs.CausalPricing.causalPricing_counterfactual_fairness",
                "V3Proofs.CausalPricing.causalPricing_zero_protected_causal_effect",
            ],
            "target_isa": "Model-level (no RV64 binary)",
            "target_imports": ["WrelaCore.Core.HyperProbReflect"],
            "spec_bounds": "SCM over ValidPricingExog (base_cost in [100..100000], price in [base_cost..10*base_cost], protected_group < 4, demand_signal in [0..10000]), interventional monotonicity + counterfactual fairness, budget steps <= 256, target(rv64ima_zkr)",
            "proved_theorem_bounds": "Model-level SCM theorem over ValidPricingExog u (output bounds, interventional monotonicity, counterfactual fairness, zero protected causal effect); no compiled RV64 binary",
            "binary_artifact": None,
            "cost_bound": None,
            "corpus_rule": {
                "faithfully_represented": "standalone_lean_model",
                "meaningful_and_realizable": "realizable_model_only",
                "exact_binary_receipt_status": "standalone_6k_model_proof_no_bin",
                "bounds_parity_with_reference_spec": "exact_match_model_only",
            },
        },
        {
            "id": "lift_v2_search_argmin",
            "reference_spec": "specs/algorithms/search_argmin.wrela",
            "historical_spec": "specs/search_argmin.wrela",
            "lean_proof_file": "cas_seed/extended_proofs/lean/LiftV2ReceiptProof.lean",
            "theorem_names": [
                "V3Proofs.LiftV2Receipt.searchArgminV2_totalCorrect",
                "V3Proofs.LiftV2Receipt.searchArgminV2_withinBudget",
                "V3Proofs.LiftV2Receipt.searchArgminV2_nonVacuous",
                "V3Proofs.LiftV2Receipt.searchArgminV2_lifted_to_v3",
            ],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.Bridge", "WrelaCore.Constitution.Lift"],
            "spec_bounds": "xs : Array<U64>[1..1024], smallest_index tie, budget steps <= 10*len(xs)+10",
            "proved_theorem_bounds": "Exact match: Array<U64>[1..1024], 15 words (60 B), cost 6n + 3 <= 10n + 10, lifted TotalCorrect -> TotalCorrectLifted (also Stage-1 compiled in Pillar 6)",
            "binary_artifact": bin_info("cas_seed/extended_proofs/bins/search_argmin_v2.bin"),
            "cost_bound": "6*n + 3 <= 10*n + 10",
            "corpus_rule": {
                "faithfully_represented": "certified_via_lex_roundtrip_and_challenge",
                "meaningful_and_realizable": "realizable",
                "exact_binary_receipt_status": "e2e_6k_admitted_exact_spec",
                "bounds_parity_with_reference_spec": "exact_match",
            },
        },
        # ---- Domain & Target Standalone 6-Kernel Suite (cas_seed/domain_target_proofs/) ----
        {
            "id": "graph_shortest_path_standalone",
            "reference_spec": "specs/algorithms/graph_shortest_path.wrela",
            "historical_spec": "specs/v4/graph_shortest_path.wrela",
            "lean_proof_file": "cas_seed/domain_target_proofs/domains/GraphShortestPathProof.lean",
            "theorem_names": [
                "WrelaV4V5.GraphShortestPath.routingGraph_hasShortestPath",
                "WrelaV4V5.GraphShortestPath.graph_shortest_path_rv64_exact",
                "WrelaV4V5.GraphShortestPath.graph_shortest_path_rv64_optimal",
            ],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.Bridge", "WrelaCore.Core.DataAndStreams"],
            "spec_bounds": "GRAPH_N = 16 vertices, adj : Array<U64>[256], EDGE_INF = 10^9, MAX_EDGE_WEIGHT = 62500000, budget steps <= 4096",
            "proved_theorem_bounds": "NARROWED: fixed 4-node / 6-edge DAG topology (w01,w02,w21,w13,w23,w03 < 2^60), NOT general 16-node adj[256]!",
            "binary_artifact": bin_info("cas_seed/domain_target_proofs/bins/graph_shortest_path.bin"),
            "cost_bound": "fixed straight-line RV64IM (4-node topology)",
            "corpus_rule": {
                "faithfully_represented": "standalone_lean_model",
                "meaningful_and_realizable": "realizable",
                "exact_binary_receipt_status": "standalone_6k_narrowed_proof",
                "bounds_parity_with_reference_spec": "narrowed_or_adapted",
            },
        },
        {
            "id": "fixed_sqrt_standalone",
            "reference_spec": "specs/algorithms/fixed_sqrt.wrela",
            "historical_spec": "specs/v4/fixed_sqrt.wrela",
            "lean_proof_file": "cas_seed/domain_target_proofs/domains/FixedSqrtProof.lean",
            "theorem_names": [
                "WrelaV4V5.FixedSqrt.fixed_sqrt_rv64_exact",
                "WrelaV4V5.FixedSqrt.fixed_sqrt_rv64_realBound",
                "WrelaV4V5.FixedSqrt.fixed_sqrt_rv64_spec_precision",
                "WrelaV4V5.FixedSqrt.fixed_sqrt_monotone",
            ],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.Bridge", "WrelaCore.Core.DataAndStreams"],
            "spec_bounds": "x : Fixed<65536>, 0 <= x <= 1_000_000 (MAX_INPUT_FIXED = 65536000000), eps in [1/32, 1], exact 1-ULP bracket out^2 <= x < (out + 1/65536)^2, |out^2 - x| <= (2*out + 1/65536)/65536 <= eps, monotone, budget steps <= 256",
            "proved_theorem_bounds": "Exact match over FULL [0, 1_000_000] domain (x <= 65536000000): fixed_sqrt_rv64_exact & fixed_sqrt_rv64_realBound prove exact 1-ULP bracket, exact ULP residual <= (2*out + 1/65536)/65536, uniform global bound <= 1/32, zero anchor, and steps <= 163 <= 256 (plus fixed_sqrt_monotone and bonus stricter fixed_sqrt_rv64_spec_precision proving <= 1/16384 on [0, 4.0])",
            "binary_artifact": bin_info("cas_seed/domain_target_proofs/bins/fixed_sqrt.bin"),
            "cost_bound": "steps <= 163 <= 256",
            "corpus_rule": {
                "faithfully_represented": "standalone_lean_model",
                "meaningful_and_realizable": "realizable",
                "exact_binary_receipt_status": "standalone_6k_exact_bounds",
                "bounds_parity_with_reference_spec": "exact_match",
            },
        },
        {
            "id": "acoustics_wave_standalone",
            "reference_spec": "specs/streams/acoustics_wave.wrela",
            "historical_spec": "specs/v4/acoustics_wave.wrela",
            "lean_proof_file": "cas_seed/domain_target_proofs/domains/AcousticsWaveProof.lean",
            "theorem_names": [
                "WrelaV4V5.AcousticsWave.acoustics_wave_cfl_stable_verified",
                "WrelaV4V5.AcousticsWave.acoustics_wave_rv64_exact",
                "WrelaV4V5.AcousticsWave.waveCellBV_realBound_waveStep1D",
            ],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.Bridge", "WrelaTargets.Domains.Physics"],
            "spec_bounds": "GRID_NODES = 64, CHUNK_SAMPLES = 64, PICKUP_NODE = 20, within 8192 steps",
            "proved_theorem_bounds": "NARROWED: 8-node grid (k <= 7, N=6 interior cells), single wave step in 96 RV64IM steps (NOT 64-node / 64-sample chunk!)",
            "binary_artifact": bin_info("cas_seed/domain_target_proofs/bins/acoustics_wave.bin"),
            "cost_bound": "steps = 96 (8-cell single step)",
            "corpus_rule": {
                "faithfully_represented": "standalone_lean_model",
                "meaningful_and_realizable": "realizable",
                "exact_binary_receipt_status": "standalone_6k_narrowed_proof",
                "bounds_parity_with_reference_spec": "narrowed_or_adapted",
            },
        },
        {
            "id": "session_escrow_standalone",
            "reference_spec": "specs/machines/session_escrow.wrela",
            "historical_spec": "specs/v4/session_escrow.wrela",
            "lean_proof_file": "cas_seed/domain_target_proofs/domains/SessionEscrowProof.lean",
            "theorem_names": [
                "WrelaV4V5.SessionEscrow.escrow_init_inv",
                "WrelaV4V5.SessionEscrow.escrow_step_preserves_inv",
                "WrelaV4V5.SessionEscrow.escrow_progress_to_terminal",
                "WrelaV4V5.SessionEscrow.escrow_rv64_fund",
                "WrelaV4V5.SessionEscrow.escrow_rv64_arbitrate",
            ],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.Bridge", "WrelaCore.Core.RelationsAndOwnership"],
            "spec_bounds": "INITIAL_TOTAL = 1000, 5 phases (INIT/FUNDED/SHIPPED/DISPUTED/RELEASED), 6 transitions, budget steps <= 256, effects <= 2",
            "proved_theorem_bounds": "Exact match: INITIAL_TOTAL = 1000, all 6 transitions + unknown-cmd rejection, steps <= 256, effects <= 2",
            "binary_artifact": bin_info("cas_seed/domain_target_proofs/bins/session_escrow.bin"),
            "cost_bound": "steps <= 256, effects <= 2",
            "corpus_rule": {
                "faithfully_represented": "standalone_lean_model",
                "meaningful_and_realizable": "realizable",
                "exact_binary_receipt_status": "standalone_6k_exact_bounds",
                "bounds_parity_with_reference_spec": "exact_match",
            },
        },
        {
            "id": "linear_dma_buffer_standalone",
            "reference_spec": "specs/targets/linear_dma_buffer.wrela",
            "historical_spec": "specs/v4/linear_dma_buffer.wrela",
            "lean_proof_file": "cas_seed/domain_target_proofs/domains/LinearDmaBufferProof.lean",
            "theorem_names": [
                "WrelaV4V5.LinearDmaBuffer.dma_ring_slots_pairwise_disjoint",
                "WrelaV4V5.LinearDmaBuffer.linear_dma_lifecycle_verified",
                "WrelaV4V5.LinearDmaBuffer.dma_history_conservation",
                "WrelaV4V5.LinearDmaBuffer.dma_double_use_impossible",
                "WrelaV4V5.LinearDmaBuffer.dma_leak_impossible",
            ],
            "target_isa": "Model-level + ExtendedSpec linearity",
            "target_imports": ["WrelaCore.Core.RelationsAndOwnership", "WrelaCore.Constitution.ExtendedSpec"],
            "spec_bounds": "DMA_SLOTS = 8, SLOT_CAP = 256 bytes, DMA_RING_BASE = 0x50000000",
            "proved_theorem_bounds": "Exact match: 8 disjoint 256-byte slots at 0x50000000 + quantitative LinearUsageOk.exactly_once; no standalone RV64 binary",
            "binary_artifact": None,
            "cost_bound": None,
            "corpus_rule": {
                "faithfully_represented": "standalone_lean_model",
                "meaningful_and_realizable": "realizable_model_only",
                "exact_binary_receipt_status": "standalone_6k_model_proof_no_bin",
                "bounds_parity_with_reference_spec": "exact_match_model_only",
            },
        },
        {
            "id": "delegated_cert_standalone",
            "reference_spec": "specs/machines/delegated_cert.wrela",
            "historical_spec": "specs/v4/delegated_cert.wrela",
            "lean_proof_file": "cas_seed/domain_target_proofs/domains/DelegatedCertProof.lean",
            "theorem_names": [
                "WrelaV4V5.DelegatedCert.routingCertVerifier_sound",
                "WrelaV4V5.DelegatedCert.delegated_routing_with_fallback_sound",
                "WrelaV4V5.DelegatedCert.stratified_reflection_anti_paradox",
            ],
            "target_isa": "Model-level (Stratified reflection level 0 -> 1)",
            "target_imports": ["WrelaCore.Core.HyperProbReflect", "WrelaCore.Core.DataAndStreams"],
            "spec_bounds": "Stratified level 1 gateway verifying level 0 routing certificate",
            "proved_theorem_bounds": "Model-level stratified reflection depth 0 < 1 anti-paradox + fallback soundness; no RV64 binary",
            "binary_artifact": None,
            "cost_bound": None,
            "corpus_rule": {
                "faithfully_represented": "standalone_lean_model",
                "meaningful_and_realizable": "realizable_model_only",
                "exact_binary_receipt_status": "standalone_6k_model_proof_no_bin",
                "bounds_parity_with_reference_spec": "exact_match_model_only",
            },
        },
        # ---- Exotic Target Substrates (cas_seed/domain_target_proofs/targets/) ----
        {
            "id": "reversible_swap_target",
            "reference_spec": "specs/targets/reversible_swap.wrela",
            "historical_spec": "specs/v5/reversible_swap.wrela",
            "lean_proof_file": "cas_seed/domain_target_proofs/targets/ReversibleSwapProof.lean",
            "theorem_names": ["WrelaV4V5.ReversibleSwap.reversibleSwap_zero_erased_bits", "WrelaV4V5.ReversibleSwap.reversibleSwap_bijective"],
            "target_isa": "WrelaTargets.Domains.Reversible (Janus-like reversible)",
            "target_imports": ["WrelaTargets.Domains.Reversible"],
            "spec_bounds": "U64 pair XOR-swap, erased_bits == 0",
            "proved_theorem_bounds": "Exact match: zero erased bits, exact involution/bijection over all U64 pairs",
            "binary_artifact": None,
            "cost_bound": "erased_bits = 0",
            "corpus_rule": {"faithfully_represented": "standalone_lean_model", "meaningful_and_realizable": "realizable", "exact_binary_receipt_status": "standalone_6k_target_plugin", "bounds_parity_with_reference_spec": "exact_match"},
        },
        {
            "id": "crn_majority_target",
            "reference_spec": "specs/targets/crn_majority.wrela",
            "historical_spec": "specs/v5/crn_majority.wrela",
            "lean_proof_file": "cas_seed/domain_target_proofs/targets/CrnMajorityProof.lean",
            "theorem_names": ["WrelaV4V5.CrnMajority.crn_majority_mass_conserved", "WrelaV4V5.CrnMajority.crn_majority_bias_invariant", "WrelaV4V5.CrnMajority.crn_majority_opinion1_sound"],
            "target_isa": "WrelaTargets.Domains.PopulationCrn",
            "target_imports": ["WrelaTargets.Domains.PopulationCrn"],
            "spec_bounds": "POP_SIZE = 64 agents (3-state approximate majority CRN)",
            "proved_theorem_bounds": "Exact match: mass conservation (POP_SIZE=64) & bias invariant for arbitrary finite populations",
            "binary_artifact": None,
            "cost_bound": None,
            "corpus_rule": {"faithfully_represented": "standalone_lean_model", "meaningful_and_realizable": "realizable", "exact_binary_receipt_status": "standalone_6k_target_plugin", "bounds_parity_with_reference_spec": "exact_match"},
        },
        {
            "id": "cheri_compartment_target",
            "reference_spec": "specs/targets/cheri_compartment.wrela",
            "historical_spec": "specs/v5/cheri_compartment.wrela",
            "lean_proof_file": "cas_seed/domain_target_proofs/targets/CheriCompartmentProof.lean",
            "theorem_names": ["WrelaV4V5.CheriCompartment.compartments_disjoint", "WrelaV4V5.CheriCompartment.cheri_vault_isolation_verified"],
            "target_isa": "WrelaTargets.Isa.CheriRv64",
            "target_imports": ["WrelaTargets.Isa.CheriRv64"],
            "spec_bounds": "COMP_A_BASE = 0x60000000, COMP_B_BASE = 0x70000000, COMP_SIZE = 65536",
            "proved_theorem_bounds": "Exact match: 64 KiB disjoint compartments, monotonic capability derivation & tag-clearing",
            "binary_artifact": None,
            "cost_bound": None,
            "corpus_rule": {"faithfully_represented": "standalone_lean_model", "meaningful_and_realizable": "realizable", "exact_binary_receipt_status": "standalone_6k_target_plugin", "bounds_parity_with_reference_spec": "exact_match"},
        },
        {
            "id": "zk_commit_proof_target",
            "reference_spec": "specs/algorithms/zk_commit_proof.wrela",
            "historical_spec": "specs/v5/zk_commit_proof.wrela",
            "lean_proof_file": "cas_seed/domain_target_proofs/targets/ZkCommitProof.lean",
            "theorem_names": ["WrelaV4V5.ZkCommit.zk_commit_completeness", "WrelaV4V5.ZkCommit.zk_commit_witness_hiding", "WrelaV4V5.ZkCommit.zk_commit_zero_tv_distance"],
            "target_isa": "WrelaCore.Core.HyperProbReflect (ZK hiding model)",
            "target_imports": ["WrelaCore.Core.HyperProbReflect"],
            "spec_bounds": "Finite Pedersen/XOR-mask commitment completeness + zero TV distance witness hiding",
            "proved_theorem_bounds": "Exact match in finite commitment model (zero total variation distance)",
            "binary_artifact": None,
            "cost_bound": None,
            "corpus_rule": {"faithfully_represented": "standalone_lean_model", "meaningful_and_realizable": "realizable", "exact_binary_receipt_status": "standalone_6k_model_proof_no_bin", "bounds_parity_with_reference_spec": "exact_match_model_only"},
        },
        {
            "id": "thermostat_ode_target",
            "reference_spec": "specs/targets/thermostat_ode.wrela",
            "historical_spec": "specs/v5/thermostat_ode.wrela",
            "lean_proof_file": "cas_seed/domain_target_proofs/targets/ThermostatOdeProof.lean",
            "theorem_names": ["WrelaV4V5.ThermostatOde.thermostat_flow_enclosure_sound", "WrelaV4V5.ThermostatOde.thermostat_safety_envelope_verified"],
            "target_isa": "WrelaTargets.Isa.HybridOde",
            "target_imports": ["WrelaTargets.Isa.HybridOde"],
            "spec_bounds": "Rational interval-arithmetic thermostat safety envelope",
            "proved_theorem_bounds": "Exact match: rational flow enclosure & infinite-horizon nominal safety envelope",
            "binary_artifact": None,
            "cost_bound": None,
            "corpus_rule": {"faithfully_represented": "standalone_lean_model", "meaningful_and_realizable": "realizable", "exact_binary_receipt_status": "standalone_6k_target_plugin", "bounds_parity_with_reference_spec": "exact_match"},
        },
        {
            "id": "spiking_coincidence_target",
            "reference_spec": "specs/targets/spiking_coincidence.wrela",
            "historical_spec": "specs/v5/spiking_coincidence.wrela",
            "lean_proof_file": "cas_seed/domain_target_proofs/targets/SpikingCoincidenceProof.lean",
            "theorem_names": ["WrelaV4V5.SpikingCoincidence.spiking_causality_verified", "WrelaV4V5.SpikingCoincidence.spiking_bounded_firing_rate_verified", "WrelaV4V5.SpikingCoincidence.spiking_spec_window_cap_10"],
            "target_isa": "WrelaTargets.Isa.Spiking",
            "target_imports": ["WrelaTargets.Isa.Spiking"],
            "spec_bounds": "Coincidence window = 1 tick, refractory firing rate cap <= 10 spikes/window",
            "proved_theorem_bounds": "Exact match: causal coincidence iff, bounded firing rate cap = 10",
            "binary_artifact": None,
            "cost_bound": None,
            "corpus_rule": {"faithfully_represented": "standalone_lean_model", "meaningful_and_realizable": "realizable", "exact_binary_receipt_status": "standalone_6k_target_plugin", "bounds_parity_with_reference_spec": "exact_match"},
        },
        {
            "id": "quantum_bell_dj_target",
            "reference_spec": "specs/targets/quantum_bell_dj.wrela",
            "historical_spec": "specs/v5/quantum_bell_dj.wrela",
            "lean_proof_file": "cas_seed/domain_target_proofs/targets/QuantumBellDjProof.lean",
            "theorem_names": ["WrelaV4V5.QuantumBellDj.quantum_unitarity_and_norm_preserved", "WrelaV4V5.QuantumBellDj.quantum_bell_state_verified", "WrelaV4V5.QuantumBellDj.quantum_no_cloning_verified"],
            "target_isa": "WrelaTargets.Isa.Quantum",
            "target_imports": ["WrelaTargets.Isa.Quantum"],
            "spec_bounds": "1-qubit Deutsch-Jozsa + 2-qubit Bell state over exact dyadic/Z[1/sqrt(2)] amplitudes + no-cloning",
            "proved_theorem_bounds": "Exact match: exact algebraic unitarity, Bell state, 1-qubit DJ, and no-cloning theorem",
            "binary_artifact": None,
            "cost_bound": None,
            "corpus_rule": {"faithfully_represented": "standalone_lean_model", "meaningful_and_realizable": "realizable", "exact_binary_receipt_status": "standalone_6k_target_plugin", "bounds_parity_with_reference_spec": "exact_match"},
        },
        # ---- Security / UC / NVMe Suite (cas_seed/security_uc_proofs/) ----
        {
            "id": "sechw_enclave_suite",
            "reference_spec": "specs/targets/sec_hw_enclave.wrela",
            "historical_spec": "specs/v4/sec_hw_enclave.wrela",
            "lean_proof_file": "cas_seed/security_uc_proofs/lean/SecHwVerifiedProof.lean",
            "theorem_names": [
                "sechw_slh_speculative_ni_verified",
                "sechw_wal_atomic_and_durable_verified",
                "sechw_attest_binds_and_antireplay_verified",
                "sechw_dlog_nonce_commit_and_key_recovery_verified",
            ],
            "target_isa": "WrelaTargets.Domains.SecHw (RV64 + speculative/NVM/attestation model)",
            "target_imports": ["WrelaTargets.Domains.SecHw"],
            "spec_bounds": "SLH len <= 2048 bytes, WAL persist_barrier crash atomicity, SHA-256 + 62-bit safe-prime Schnorr algebraic attestation model",
            "proved_theorem_bounds": "SLH speculative NI for len <= 2048; WAL atomic/durable; NIST SHA-256 KATs + 62-bit safe-prime algebraic DLOG model (explicitly notes >=256-bit prime needed for production DLOG hardness)",
            "binary_artifact": None,
            "cost_bound": None,
            "corpus_rule": {"faithfully_represented": "standalone_lean_model", "meaningful_and_realizable": "realizable_with_explicit_model_bounds", "exact_binary_receipt_status": "standalone_6k_target_plugin", "bounds_parity_with_reference_spec": "exact_match_model_only"},
        },
        {
            "id": "uc_bft_suite",
            "reference_spec": "specs/machines/bft_payment_cluster.wrela",
            "historical_spec": "specs/v4/bft_payment_cluster.wrela",
            "lean_proof_file": "cas_seed/security_uc_proofs/lean/UcBftVerifiedProof.lean",
            "theorem_names": [
                "uc_bft_quorum_safety_and_blame_verified",
                "uc_two_layer_composition_verified",
                "uc_vickrey_incentive_compatible_verified",
            ],
            "target_isa": "WrelaTargets.Domains.UC",
            "target_imports": ["WrelaTargets.Domains.UC"],
            "spec_bounds": "N=4 replicas, f=1 Byzantine faulty (3f+1 quorum), UC composition, Vickrey incentive compatibility",
            "proved_theorem_bounds": "General 3f+1 BFT quorum intersection + blame, 2-layer UC transitivity, Vickrey truthfulness (plus live 1,000-tick cluster DST in Pillar v4-3)",
            "binary_artifact": None,
            "cost_bound": None,
            "corpus_rule": {"faithfully_represented": "standalone_lean_model", "meaningful_and_realizable": "realizable", "exact_binary_receipt_status": "standalone_6k_target_plugin", "bounds_parity_with_reference_spec": "exact_match_model_only"},
        },
        {
            "id": "nvme_dma_suite",
            "reference_spec": "specs/targets/linear_dma_buffer.wrela",
            "historical_spec": "specs/v4/linear_dma_buffer.wrela",
            "lean_proof_file": "cas_seed/security_uc_proofs/lean/NvmeDmaVerifiedProof.lean",
            "theorem_names": ["nvme_linear_dma_race_free_verified", "nvme_flush_durable_and_nonvacuous_verified"],
            "target_isa": "WrelaTargets.Devices.Nvme",
            "target_imports": ["WrelaTargets.Devices.Nvme"],
            "spec_bounds": "Linear DMA ownership + NVMe Flush durability",
            "proved_theorem_bounds": "Race-free linear DMA execution + NVMe Flush durability (target plugin model)",
            "binary_artifact": None,
            "cost_bound": None,
            "corpus_rule": {"faithfully_represented": "standalone_lean_model", "meaningful_and_realizable": "realizable", "exact_binary_receipt_status": "standalone_6k_target_plugin", "bounds_parity_with_reference_spec": "exact_match_model_only"},
        },
        # ---- Generator-Backed 6-Kernel Verified Suites ----
        {
            "id": "baremetal_virtio_os_generator",
            "reference_spec": "specs/targets/baremetal_virtio_os.wrela",
            "historical_spec": "specs/v5/baremetal_virtio_os.wrela",
            "lean_proof_file": "cas_seed/baremetal/gen_baremetal_os.py",
            "theorem_names": [
                "kernel_sv39_wx_and_walks",
                "kernel_wx_enforced",
                "kernel_guest_ppn_disjoint_isolated",
                "kernel_elf_real_exec_verified",
            ],
            "target_isa": "RV64Priv (M/S/U + Sv39 + VirtIO-MMIO + UART16550)",
            "target_imports": ["WrelaTargets.Isa.Rv64Priv", "WrelaTargets.Devices.Uart16550", "WrelaTargets.Devices.VirtioBlk"],
            "spec_bounds": "Sv39 W^X page tables, disjoint guest PPN isolation, VirtIO-blk DMA, live qemu-system-riscv64 -machine virt boot",
            "proved_theorem_bounds": "Generates BaremetalOsProof.lean + ELF64 kernel binary dynamically in Pillar v5-1, verified across 6/6 kernels & booted live on qemu-system-riscv64",
            "binary_artifact": None,
            "cost_bound": "generated dynamically in Pillar v5-1",
            "corpus_rule": {"faithfully_represented": "generator_lean_model", "meaningful_and_realizable": "realizable", "exact_binary_receipt_status": "generator_6k_admitted", "bounds_parity_with_reference_spec": "exact_match"},
        },
        {
            "id": "payment_gateway_compose_generator",
            "reference_spec": "specs/machines/payment_gateway.wrela",
            "historical_spec": "specs/v2/payment_gateway.wrela",
            "lean_proof_file": "cas_seed/payment_gateway/gen_payment_gateway.py",
            "theorem_names": ["candidate_total_correct", "candidate_budget_ok", "spec_non_vacuous"],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.Bridge"],
            "spec_bounds": "compose gw_seats (64 seats) + gw_ledger (4 accounts), max_hops = 4, budget steps <= 512, effects <= 4",
            "proved_theorem_bounds": "Generates BOTH modular and fused RV64IM binaries + 6-kernel proofs in Pillar 13, exact match to compose spec (steps <= 512, effects <= 4)",
            "binary_artifact": None,
            "cost_bound": "generated dynamically in Pillar 13 (modular vs fused)",
            "corpus_rule": {"faithfully_represented": "certified_via_lex_roundtrip_and_challenge", "meaningful_and_realizable": "realizable", "exact_binary_receipt_status": "generator_6k_admitted", "bounds_parity_with_reference_spec": "exact_match"},
        },
        {
            "id": "isa_ext_zbb_seats_and_rvv_dot",
            "reference_spec": "specs/machines/seats.wrela",
            "secondary_reference_spec": "specs/algorithms/dot_product.wrela",
            "historical_spec": "specs/seats.wrela",
            "secondary_historical_spec": "specs/v2/dot_product.wrela",
            "lean_proof_file": "cas_seed/isa_ext/gen_zbb_seats.py",
            "secondary_lean_proof_file": "cas_seed/isa_ext/gen_rvv_dot_product.py",
            "theorem_names": ["candidate_words_exact", "candidate_cost_exact", "candidate_total_correct", "candidate_budget_ok", "spec_non_vacuous"],
            "target_isa": "RV64IM+Zbb (seats) and RV64IM+RVV 1.0 (dot_product)",
            "target_imports": ["WrelaCore.Constitution.Bridge", "WrelaCore.Isa.Rv64"],
            "spec_bounds": "seats: Bitset<64>, budget steps <= 128; dot_product: a, b : Array<U64>[1..512], len(a) == len(b), budget steps <= 16*len(a)+24",
            "proved_theorem_bounds": "Exact match: Zbb cpop/ctz seats (35w, 18 steps <= 128) strictly dominates scalar RV64IM baseline (59w, 38 steps); RVV 1.0 vle64/vmul/vadd dot_product (n in [1..512], <= 16n+24) strictly dominates scalar loop, admitted 6/6 in Pillar v3-2 (scalar baselines also Stage-1 admitted in Pillars 6 & 8)",
            "binary_artifact": None,
            "cost_bound": "generated dynamically in Pillar v3-2",
            "corpus_rule": {"faithfully_represented": "certified_via_lex_roundtrip_and_challenge", "meaningful_and_realizable": "realizable", "exact_binary_receipt_status": "generator_6k_admitted", "bounds_parity_with_reference_spec": "exact_match"},
        },
        # ---- Core Stage-1 Compiler 6-Kernel Admitted Reference Specs ----
        {
            "id": "array_contains_stage1",
            "reference_spec": "specs/algorithms/array_contains.wrela",
            "historical_spec": "specs/array_contains.wrela",
            "lean_proof_file": "cas_seed/stage1_compiler/wrela_compiler.py",
            "theorem_names": ["candidate_words_exact", "candidate_cost_exact", "candidate_total_correct", "candidate_budget_ok", "spec_non_vacuous"],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.Bridge"],
            "spec_bounds": "xs : Array<U64>[1..1024], target : U64, found <= 1, (found == 1) <-> (exists j in 0..len(xs): xs[j] == target), budget steps <= 10*len(xs)+10",
            "proved_theorem_bounds": "Exact match: Stage-1 compiler (compile_contains_standalone / compile_contains_stdlib) emits RV64IM binary + 6-kernel proof in Pillar 6 (and MDL distill Pillar 10), cost 4n + 4 <= 10n + 10",
            "binary_artifact": None,
            "cost_bound": "4*n + 4 <= 10*n + 10 (generated dynamically in Pillar 6)",
            "corpus_rule": {"faithfully_represented": "certified_via_lex_roundtrip_and_challenge", "meaningful_and_realizable": "realizable", "exact_binary_receipt_status": "generator_6k_admitted", "bounds_parity_with_reference_spec": "exact_match"},
        },
        {
            "id": "search_argmax_stage1",
            "reference_spec": "specs/algorithms/search_argmax.wrela",
            "historical_spec": "specs/search_argmax.wrela",
            "lean_proof_file": "cas_seed/stage1_compiler/wrela_compiler.py",
            "theorem_names": ["candidate_words_exact", "candidate_cost_exact", "candidate_total_correct", "candidate_budget_ok", "spec_non_vacuous"],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.Bridge"],
            "spec_bounds": "xs : Array<U64>[1..1024], idx < len(xs), forall j in 0..len(xs): xs[j] <= xs[idx], tie smallest_index, budget steps <= 10*len(xs)+10",
            "proved_theorem_bounds": "Exact match: Stage-1 compiler (compile_extremum_fast_standalone / stdlib) emits RV64IM binary + 6-kernel proof in Pillar 6 (and MDL distill Pillar 10), cost 6n + 3 <= 10n + 10",
            "binary_artifact": None,
            "cost_bound": "6*n + 3 <= 10*n + 10 (generated dynamically in Pillar 6)",
            "corpus_rule": {"faithfully_represented": "certified_via_lex_roundtrip_and_challenge", "meaningful_and_realizable": "realizable", "exact_binary_receipt_status": "generator_6k_admitted", "bounds_parity_with_reference_spec": "exact_match"},
        },
        {
            "id": "is_sorted_stage1",
            "reference_spec": "specs/algorithms/is_sorted.wrela",
            "historical_spec": "specs/v2/is_sorted.wrela",
            "lean_proof_file": "cas_seed/stage1_compiler/wrela_compiler.py",
            "theorem_names": ["candidate_words_exact", "candidate_cost_exact", "candidate_total_correct", "candidate_budget_ok", "spec_non_vacuous"],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.Bridge"],
            "spec_bounds": "xs : Array<U64>[1..1024], ok <= 1, (ok == 1) <-> (forall i, j >= i: xs[i] <= xs[j]), budget steps <= 12*len(xs)+16",
            "proved_theorem_bounds": "Exact match: Stage-1 compiler (compile_is_sorted_standalone / compile_is_sorted_stdlib) emits RV64IM binary + 6-kernel proof in Pillar 8 (and MDL distill Pillar 10), cost 5n + 2 <= 12n + 16",
            "binary_artifact": None,
            "cost_bound": "5*n + 2 <= 12*n + 16 (generated dynamically in Pillar 8)",
            "corpus_rule": {"faithfully_represented": "certified_via_lex_roundtrip_and_challenge", "meaningful_and_realizable": "realizable", "exact_binary_receipt_status": "generator_6k_admitted", "bounds_parity_with_reference_spec": "exact_match"},
        },
        {
            "id": "binary_search_stage1",
            "reference_spec": "specs/algorithms/binary_search.wrela",
            "historical_spec": "specs/v2/binary_search.wrela",
            "lean_proof_file": "cas_seed/stage1_compiler/wrela_compiler.py",
            "theorem_names": ["candidate_words_exact", "candidate_cost_exact", "candidate_total_correct", "candidate_budget_ok", "spec_non_vacuous"],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.Bridge"],
            "spec_bounds": "xs : Array<U64>[1..1024] sorted, target : U64, idx <= len(xs), sublinear budget steps <= 16*log2(len(xs))+32",
            "proved_theorem_bounds": "Exact match: Stage-1 compiler (compile_binary_search) emits 17-word O(log n) RV64IM binary + 6-kernel proof in Pillar 8, cost 10*log2(n) + 14 <= 16*log2(n) + 32",
            "binary_artifact": None,
            "cost_bound": "10*log2(n) + 14 <= 16*log2(n) + 32 (generated dynamically in Pillar 8)",
            "corpus_rule": {"faithfully_represented": "certified_via_lex_roundtrip_and_challenge", "meaningful_and_realizable": "realizable", "exact_binary_receipt_status": "generator_6k_admitted", "bounds_parity_with_reference_spec": "exact_match"},
        },
        {
            "id": "rate_limiter_stage1",
            "reference_spec": "specs/machines/rate_limiter.wrela",
            "historical_spec": "specs/v2/rate_limiter.wrela",
            "lean_proof_file": "cas_seed/stage1_compiler/wrela_compiler.py",
            "theorem_names": ["candidate_words_exact", "candidate_cost_exact", "candidate_total_correct", "candidate_budget_ok", "spec_non_vacuous"],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.Bridge"],
            "spec_bounds": "param cap = 100, durable tokens : U64 = 100, ephemeral last_tick : U64 = 0, invariant tokens <= cap, consume/refill handlers, budget steps <= 128",
            "proved_theorem_bounds": "Exact match: Stage-1 compiler (compile_rate_limiter) emits 28-word RV64IM binary + 6-kernel proof in Pillar 8 (and runtime Pillar 12), cost 21 <= 128",
            "binary_artifact": None,
            "cost_bound": "21 <= 128 (generated dynamically in Pillar 8)",
            "corpus_rule": {"faithfully_represented": "certified_via_lex_roundtrip_and_challenge", "meaningful_and_realizable": "realizable", "exact_binary_receipt_status": "generator_6k_admitted", "bounds_parity_with_reference_spec": "exact_match"},
        },
        {
            "id": "echo_ledger_stage1",
            "reference_spec": "specs/machines/echo_ledger.wrela",
            "historical_spec": "specs/v2/echo_ledger.wrela",
            "lean_proof_file": "cas_seed/stage1_compiler/wrela_compiler.py",
            "theorem_names": ["candidate_words_exact", "candidate_cost_exact", "candidate_total_correct", "candidate_budget_ok", "spec_non_vacuous"],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.Bridge"],
            "spec_bounds": "param accounts = 4, durable bal : Array<U64>[4] = [100, 50, 0, 0], ordered tcp_send/set_timer effects, transfer/balance handlers, budget steps <= 256, effects <= 2",
            "proved_theorem_bounds": "Exact match: Stage-1 compiler (compile_echo_ledger) emits 60-word effectful RV64IM binary + 6-kernel proof in Pillar 11 (and runtime Pillars 12 / v4-3), cost 5*accounts + 37 = 57 <= 256, effects <= 2",
            "binary_artifact": None,
            "cost_bound": "5*accounts + 37 = 57 <= 256, effects <= 2 (generated dynamically in Pillar 11)",
            "corpus_rule": {"faithfully_represented": "certified_via_lex_roundtrip_and_challenge", "meaningful_and_realizable": "realizable", "exact_binary_receipt_status": "generator_6k_admitted", "bounds_parity_with_reference_spec": "exact_match"},
        },
        {
            "id": "stage2_k1_checker_and_c_compiler",
            "reference_spec": "cas_seed/stage2/k1_checker.wrela.spec",
            "secondary_reference_spec": "cas_seed/stage2/c_compiler.wrela.spec",
            "historical_spec": "cas_seed/stage2/k1_checker.wrela.spec",
            "lean_proof_file": "cas_seed/stage2/gen_k1_checker.py",
            "secondary_lean_proof_file": "cas_seed/stage2/gen_c_compiler.py",
            "theorem_names": ["CheckerSound", "CompilerSound"],
            "target_isa": "RV64IM",
            "target_imports": ["WrelaCore.Constitution.Bridge"],
            "spec_bounds": "8 pure procgen families (Argmin, Argmax, Contains, FirstIndex, CountPred, SumMod64, DotProduct, BinarySearch), Array<U64>[1..1024]",
            "proved_theorem_bounds": "6-kernel-verified K1.bin (CheckerSound) & C.bin (CompilerSound) admitted into heads/checker & heads/compiler in Pillars v4-1 / v4-2",
            "binary_artifact": None,
            "cost_bound": "generated dynamically in Pillars v4-1 / v4-2",
            "corpus_rule": {"faithfully_represented": "stage2_spec_and_bridge_theorem", "meaningful_and_realizable": "realizable", "exact_binary_receipt_status": "generator_6k_admitted", "bounds_parity_with_reference_spec": "exact_match"},
        },
        # ---- Verified 6-Kernel Refutations (cas_seed/e2e_proofs/extended/refute_*) ----
        {
            "id": "refute_e2e_suite",
            "reference_spec": "cas_seed/cheats/extended/impossible_spec.wrela",
            "secondary_reference_specs": [
                "cas_seed/cheats/extended/garden_of_eden.wrela",
                "cas_seed/e2e_proofs/extended/impossible_bytes.wrela",
                "cas_seed/e2e_proofs/extended/impossible_sealed_auction_map.wrela",
            ],
            "historical_spec": "cas_seed/cheats/v3/impossible_spec.wrela",
            "lean_proof_file": "cas_seed/e2e_proofs/extended/refute_impossible_spec/Solution.lean",
            "theorem_names": ["spec_impossible (SpecImpossible / SpecImpossibleExt)"],
            "target_isa": "Universal (all RV64IM programs)",
            "target_imports": ["WrelaCore.Constitution.Lift", "WrelaCore.Constitution.ExtendedSpec"],
            "spec_bounds": "4 unsatisfiable / Garden-of-Eden specs (impossible_pigeonhole, garden_of_eden, impossible_bytes [2..2], impossible_sealed_auction_map)",
            "proved_theorem_bounds": "All 4 formally refuted across 6/6 kernels via live `wrela refute` -> `.cas/heads/refutation/<behavior_id>` in Pillar v3-6",
            "binary_artifact": None,
            "cost_bound": None,
            "corpus_rule": {"faithfully_represented": "certified_via_lex_roundtrip_and_challenge", "meaningful_and_realizable": "mathematically_impossible", "exact_binary_receipt_status": "refuted_6k", "bounds_parity_with_reference_spec": "impossible_spec"},
        },
    ]
    return rows


def collect_theorems_and_bounds(repo: Path) -> Dict[str, Any]:
    lean_core_modules = [
        parse_lean_file_summary(repo, p.relative_to(repo).as_posix())
        for p in sorted((repo / "lean/core").rglob("*.lean"))
    ]
    lean_target_modules = [
        parse_lean_file_summary(repo, p.relative_to(repo).as_posix())
        for p in sorted((repo / "lean/targets").rglob("*.lean"))
    ]
    cas_seed_lean_modules = [
        parse_lean_file_summary(repo, p.relative_to(repo).as_posix())
        for p in sorted((repo / "cas_seed").rglob("*.lean"))
    ]

    # Mandatory regression verbatim checks
    rle_txt = (repo / "specs/algorithms/rle_codec.wrela").read_text(encoding="utf-8")
    rle_exact_txt = (repo / "cas_seed/e2e_proofs/domains/rle_codec_exact.wrela").read_text(
        encoding="utf-8"
    )
    ledger_txt = (repo / "specs/machines/ledger.wrela").read_text(encoding="utf-8")
    ledger_inv_m = re.search(r"^\s*(invariant\s+[^\n]+)", ledger_txt, re.M)
    ledger_inv_verbatim = ledger_inv_m.group(1).strip() if ledger_inv_m else ""

    mandatory_regressions = {
        "rle_codec_impossible": {
            "path": "specs/algorithms/rle_codec.wrela",
            "historical_path": "specs/v4/rle_codec.wrela",
            "sha256": sha256_file(repo / "specs/algorithms/rle_codec.wrela"),
            "raw_bound": "Bytes[0..1024]",
            "encoded_bound": "Array<RleRun>[0..512]",
            "verbatim_header": re.search(r"^relate\s+[^\n]+", rle_txt, re.M).group(0),
            "verbatim_roundtrip": "forall b : Bytes[0..1024]: decode(encode(b)) == b",
            "obstructions": [
                "Mathematical pigeonhole impossibility: 513-byte alternating input [0, 1, 0, 1, ...] requires 513 distinct runs, exceeding Array<RleRun>[0..512].",
                "Flat-memory RV64IM OUT_BASE window overflow: 512 runs occupy 1 + 2 * 512 = 1025 U64 words, exceeding EXT_OUT_MAX_WORDS = 1024.",
            ],
            "required_disposition": "Preserve verbatim as expected counterexample; certify source and check 6-kernel refutation; NEVER claim binary admission for this spec.",
        },
        "rle_codec_exact_511": {
            "path": "cas_seed/e2e_proofs/domains/rle_codec_exact.wrela",
            "historical_path": "cas_seed/v3_e2e_proofs/v4/rle_codec_exact.wrela",
            "sha256": sha256_file(repo / "cas_seed/e2e_proofs/domains/rle_codec_exact.wrela"),
            "raw_bound": "Bytes[0..511]",
            "encoded_bound": "Array<RleRun>[0..511]",
            "verbatim_header": re.search(r"^relate\s+[^\n]+", rle_exact_txt, re.M).group(0),
            "frame_words": "1 + 2 * 511 = 1023 <= 1024 (EXT_OUT_MAX_WORDS)",
            "admitted_binary": {
                "path": "cas_seed/e2e_proofs/domains/rle_codec/prog.bin",
                "sha256": sha256_file(repo / "cas_seed/e2e_proofs/domains/rle_codec/prog.bin"),
                "rv64_words": (repo / "cas_seed/e2e_proofs/domains/rle_codec/prog.bin").stat().st_size // 4,
                "cost_csv": (repo / "cas_seed/e2e_proofs/domains/rle_codec/cost.txt").read_text(encoding="utf-8").strip(),
            },
            "required_disposition": "Retain 511/511 identity independently alongside future 1024/1024 large-frame or explicitly partial codec.",
        },
        "ledger_tautology": {
            "path": "specs/machines/ledger.wrela",
            "historical_path": "specs/ledger.wrela",
            "sha256": sha256_file(repo / "specs/machines/ledger.wrela"),
            "accounts_param": 4,
            "state_decl": "state durable bal : Array<U64>[4]",
            "verbatim_invariant": ledger_inv_verbatim,
            "budget": "budget steps <= 128",
            "defect": "The declared invariant `invariant sum(bal) == sum(bal)` is a reflexive tautology (always true for every state) and fails to express relational balance conservation across transitions (`sum(bal') == sum(bal)`).",
            "required_disposition": "Replace in Wave 1 (PX-11/PX-16) with relational `conserve sum(balance.values)` over exact mathematical sums and funded reachable witnesses.",
        },
    }

    curated_matrix = build_curated_theorem_bounds_matrix(repo)

    return {
        "counts": {
            "lean_core_modules": len(lean_core_modules),
            "lean_core_public_theorems": sum(m["public_theorem_count"] for m in lean_core_modules),
            "lean_target_modules": len(lean_target_modules),
            "lean_target_public_theorems": sum(m["public_theorem_count"] for m in lean_target_modules),
            "cas_seed_lean_files": len(cas_seed_lean_modules),
            "cas_seed_lean_public_theorems": sum(m["public_theorem_count"] for m in cas_seed_lean_modules),
            "curated_theorem_bound_entries": len(curated_matrix),
        },
        "mandatory_regressions": mandatory_regressions,
        "curated_theorem_bounds_matrix": curated_matrix,
        "lean_core_modules": lean_core_modules,
        "lean_target_modules": lean_target_modules,
        "cas_seed_lean_modules": cas_seed_lean_modules,
    }


# ---------------------------------------------------------------------------
# Full Inventory Assembly & Markdown Renderer
# ---------------------------------------------------------------------------

def build_inventory(repo: Path, baseline_rev: str = BASELINE_REV) -> Dict[str, Any]:
    hist_idx = build_git_history_index(repo, baseline_rev)
    return {
        "schema_version": SCHEMA_VERSION,
        "baseline_identity": collect_baseline_identity(repo, baseline_rev),
        "verification_and_cli": {
            "verify_sh": collect_verify_suites(repo),
            "public_cli_and_tooling": collect_public_cli_inventory(repo),
        },
        "specs_and_seed_fixtures": collect_specs_and_seed_inventory(repo, hist_idx),
        "theorems_and_bounds": collect_theorems_and_bounds(repo),
    }


def render_markdown(inv: Dict[str, Any]) -> str:
    b = inv["baseline_identity"]
    git_info = b["git"]
    tc = b["toolchains_and_workspace"]
    kid = b["identity_manifests"]["kernel_id"]
    tcb_man = b["identity_manifests"]["tcb_manifest"]
    flc = b["frozen_language_contract"]
    cas = b["cas_schema_and_legacy_heads"]
    vsh = inv["verification_and_cli"]["verify_sh"]
    cli = inv["verification_and_cli"]["public_cli_and_tooling"]
    sf = inv["specs_and_seed_fixtures"]
    tb = inv["theorems_and_bounds"]
    mr = tb["mandatory_regressions"]

    lines: List[str] = []
    add = lines.append

    add("# PX-00 Slice 0A — Post-Separation Baseline, Spec, Seed, and Theorem Bounds Inventory")
    add("")
    add(
        "Generated deterministically by `scripts/px00_inventory.py` "
        "(machine-readable companion: `docs/expansion/px00_inventory.json`). "
        "Re-verify at any time with `python3 scripts/px00_inventory.py --verify`."
    )
    add("")

    # ---- Section 1 ----
    add("## 1. Post-Separation Baseline Identity")
    add("")
    add("### 1.1 Git Baseline & Toolchains")
    add("")
    add(f"- **Pinned Baseline SHA:** `{git_info['head_sha']}` (`{git_info['head_short']}` — {git_info['head_subject']})")
    add(f"- **Lean Toolchain:** `{tc['lean_toolchain']['value']}` (SHA-256: `{tc['lean_toolchain']['sha256']}`)")
    add(f"- **Lakefile (`lakefile.toml`):** SHA-256 `{tc['lakefile_toml']['sha256']}`")
    add(
        "  - Lean libraries: "
        + ", ".join(f"`{l['name']}` (`{l['src_dir']}`)" for l in tc["lakefile_toml"]["lean_libs"])
    )
    add(
        "  - Lean executables: "
        + ", ".join(f"`{e['name']}` (`{e['root']}` in `{e['src_dir']}`)" for e in tc["lakefile_toml"]["lean_exes"])
    )
    add(
        f"- **Cargo Workspace (`Cargo.toml`):** edition `{tc['cargo_workspace']['edition']}`, "
        f"version `{tc['cargo_workspace']['version']}`, lints `unsafe_code = \"forbid\"`, `warnings = \"deny\"`, "
        f"`{tc['cargo_workspace']['member_count']}` members (SHA-256: `{tc['cargo_workspace']['sha256']}`)"
    )
    add("")
    add("| Workspace Member | Package | Tier | Library | Binaries | Internal Deps |")
    add("|---|---|---|---|---|---|")
    for m in tc["cargo_workspace"]["members"]:
        bins_s = ", ".join(f"`{x['name']}`" for x in m["bins"]) or "—"
        deps_s = ", ".join(f"`{d}`" for d in m["internal_deps"]) or "none (zero deps)"
        add(f"| `{m['path']}` | `{m['package']}` | {m['tier']} | {'yes' if m['has_lib'] else 'no'} | {bins_s} | {deps_s} |")
    add("")

    add("**Pre-PR-6 Reference Commits (for historical path mapping):**")
    for ref in git_info["pre_pr6_reference_commits"]:
        add(f"- `{ref['short']}` (`{ref['sha']}`): {ref['role']} — _{ref['subject']}_")
    add("")

    add("### 1.2 Identity Manifests & Live Digests")
    add("")
    add(f"- **`scripts/tcb_manifest.json`:** schema `{tcb_man['schema_version']}`, SHA-256 `{tcb_man['sha256']}`")
    add(
        f"- **`tcb/wrela-admit/src/kernel_id.rs`:** domains `core_kernel_id` = `{kid['domains']['core_kernel_id']}`, "
        f"`target_cone_id` = `{kid['domains']['target_cone_id']}`, `runtime_id` = `{kid['domains']['runtime_id']}`"
    )
    add(
        f"- **Live `wrela kernel-id --json` (captured on `{kid['live_capture']['captured_on_host']}` via `{kid['live_capture']['captured_via']}`):**"
    )
    add(f"  - `core_kernel_id`: `{kid['computed']['core_kernel_id']}` ({kid['computed']['core_file_count']} files, {kid['computed']['core_total_bytes']:,} bytes)")
    add(f"  - `empty_target_cone_id`: `{kid['computed']['empty_target_cone_id']}`")
    add(f"  - `runtime_id`: `{kid['computed']['runtime_id']}` ({kid['computed']['runtime_file_count']} files, {kid['computed']['runtime_total_bytes']:,} bytes)")
    add(f"  - Pure-Python recomputation matches live `wrela kernel-id --json`: **{kid['live_matches_computed']}**")
    add("")
    add("| Trust Tier | Role | Audience | Hash Boundary | Scrutiny Bar | Canonical Paths |")
    add("|---|---|---|---|---|---|")
    for tk in ["tier_0a", "tier_0b", "tier_1", "tier_2a", "tier_2b", "tier_3"]:
        t = tcb_man["tiers"][tk]
        paths_s = ", ".join(f"`{p}`" for p in t["paths"])
        hb = f"`{t['hash_boundary']}`" if t["hash_boundary"] else "none"
        add(f"| `{tk}` | {t['name']} | `{t['audience']}` | {hb} | `{t['scrutiny_bar']}` | {paths_s} |")
    add("")

    add("### 1.3 Frozen Language Contract & Flat-Memory RV64 ABI")
    add("")
    add(
        f"- **`wrela/GRAMMAR.md`:** `{flc['wrela_grammar_md']['title']}` — "
        f"{flc['wrela_grammar_md']['lines']} lines, {flc['wrela_grammar_md']['bytes']:,} bytes, SHA-256 `{flc['wrela_grammar_md']['sha256']}`"
    )
    add(
        f"- **`docs/V3_V4_GRAMMAR_SPEC.md`:** `{flc['v3_v4_grammar_spec_md']['title']}` — "
        f"{flc['v3_v4_grammar_spec_md']['lines']} lines, {flc['v3_v4_grammar_spec_md']['bytes']:,} bytes, SHA-256 `{flc['v3_v4_grammar_spec_md']['sha256']}` (hashed in `core_kernel_id`)"
    )
    add(
        f"- **`wrela/defaults.wrela`:** block `{flc['wrela_defaults']['version_block']}` — "
        f"{flc['wrela_defaults']['bytes']} bytes, SHA-256 `{flc['wrela_defaults']['sha256']}`"
    )
    add(
        "  - Mandatory `core` flags (non-opt-out): "
        + ", ".join(f"`{k}={str(v).lower()}`" for k, v in flc["wrela_defaults"]["core_mandatory_flags"].items())
    )
    add(
        "  - Optional `default` flags: "
        + ", ".join(f"`{k}={str(v).lower()}`" for k, v in flc["wrela_defaults"]["default_optional_flags"].items())
    )
    add("- **RV64 Flat-Memory ABI Ceilings (post-separation baseline):**")
    add("  - `CODE_BASE = 0x8000_0000`, `HALT_ADDR = 0x8000_1000`, `MAX_CODE_WORDS / MAX_PROGRAM_WORDS = 1020`")
    add("  - `IN_BASE = 0x4000_0000` (16 KiB / 2,048 words to `OUT_BASE`), `OUT_BASE = 0x4000_4000` (8 KiB / 1,024 words to `EFFECT_BASE`), `EFFECT_BASE = 0x4000_6000` (max 64 effects), `SCRATCH_BASE = 0x4000_8000`..`RAM_END = 0x4001_0000`")
    add("  - `PUBLIC_OUT_BASE = 0x4001_c000` (max 2,048 words), `SECRET_STATE_BASE = 0x4002_0000` (max 2,048 words, `0600` isolated)")
    add("  - `MAX_ARRAY_LEN = 1024`, `EXT_OUT_MAX_WORDS = 1024`, `MAX_HOPS_LIMIT = 16`, `DEFAULT_MAP_CAP = 4`")
    add("")

    add("### 1.4 Legacy Proof Heads, CAS Schema & Consumers")
    add("")
    add(
        f"- **Head checksum domain:** `{cas['head_checksum_domain']}` | "
        f"**Quorum:** `{cas['min_paranoid_kernels']}/6` paranoid kernels (`{', '.join(cas['six_kernel_quorum'])}`)"
    )
    add(
        f"- **Schema versions:** `InstallRecord` v{cas['manifest_and_record_schemas']['InstallRecord']['schema_version']}, "
        f"`ReceiptBody` v{cas['manifest_and_record_schemas']['ReceiptBody']['schema_version']} "
        f"({len(cas['manifest_and_record_schemas']['ReceiptBody']['fields'])} fields), "
        f"`MapElitesArchive` v{cas['manifest_and_record_schemas']['MapElitesArchive']['schema_version']}"
    )
    add(
        "- **ISA profiles (`NicheKey.isa_profile`):** "
        + ", ".join(
            f"`{x['wire']}`"
            for x in cas["manifest_and_record_schemas"]["MapElitesArchive"]["niche_axes"]["isa_profile"]
        )
    )
    add("")
    add("| HeadSlot Variant | InstallKind | Relative Path | Notes / PX-10 & PX-21 Migration Impact |")
    add("|---|---|---|---|")
    for hs in cas["head_slots"]:
        add(f"| `{hs['variant']}` | `{hs['install_kind']}` | `.cas/{hs['rel_path']}` | {hs['notes']} |")
    add("")
    add(
        "- **Legacy `heads/stdlib` (`StdlibManifest` / `StdlibAdmission`) consumers** "
        f"({len(cas['consumers']['legacy_stdlib_head_consumers'])} files): "
        + ", ".join(f"`{c}`" for c in cas["consumers"]["legacy_stdlib_head_consumers"])
    )
    add(
        "- **Comparator & admission consumers** "
        f"({len(cas['consumers']['comparator_and_admit_consumers'])} files): "
        + ", ".join(f"`{c}`" for c in cas["consumers"]["comparator_and_admit_consumers"])
    )
    add("")

    # ---- Section 2 ----
    add("## 2. Verification Suites & Public CLI/JSON Inventory")
    add("")
    add(f"### 2.1 `verify.sh` Suites ({vsh['suite_count']} suites, {vsh['pillar_count']} pillars)")
    add("")
    add(f"Mandatory gate on every suite invocation: `{vsh['mandatory_gate']}`.")
    add("")
    add("| Suite | Pillar Count | Pillar IDs | Summary |")
    add("|---|---:|---|---|")
    for s in vsh["suites"]:
        pids = ", ".join(f"`{p}`" for p in s["pillars"])
        add(f"| `{s['name']}` | {s['pillar_count']} | {pids} | {s['description']} |")
    add("")

    add("| Pillar ID | Owning Suite | Description |")
    add("|---|---|---|")
    for p in vsh["pillars"]:
        add(f"| `{p['id']}` | `{p['suite']}` | {p['description']} |")
    add("")

    add("### 2.2 Public Tier 2A CLI & Tooling Inventory")
    add("")
    wcli = cli["tier_2a_public_clis_and_libraries"]["wrela_cli"]
    add(f"#### `wrela` (`{wcli['crate']}`, {wcli['subcommand_count']} subcommands)")
    add("")
    add("| Subcommand | `--json` | Key Flags | Purpose |")
    add("|---|---|---|---|")
    for sc in wcli["subcommands"]:
        fl = ", ".join(f"`{f}`" for f in sc["flags"][:8])
        if len(sc["flags"]) > 8:
            fl += f" (+{len(sc['flags']) - 8} more)"
        add(f"| `{sc['name']}` | {'yes' if sc['supports_json'] else 'no'} | {fl or '—'} | {sc['summary']} |")
    add("")

    add("#### Companion Tier 2A Crates, Daemons, and Solvers")
    add("")
    wobs = cli["tier_2a_public_clis_and_libraries"]["wrela_obs"]
    add(f"- **`tooling/wrela-dst`**: backs `wrela dst` (single-node, `--cluster` with `--require-verified-binary`, `--extern-sim`) and `wrela compare-specs` (`--json`).")
    add(
        f"- **`tooling/wrela-obs`**: backs `wrela obs` ({wobs['subcommand_count']} subcommands: "
        + ", ".join(f"`{s['name']}`" for s in wobs["subcommands"])
        + f") and `wrela diff-shadow`; stores telemetry in `{wobs['default_telemetry_dir']}` strictly outside `.cas/`."
    )
    add("- **`tooling/wrela-spec`**: frontend `.wrela` lexer, parser, vocab loader, static typechecker, split TLV encoder (`BehaviorId`/`DeployId`), and `Challenge.lean` emitter (zero soundness trust).")
    add("- **`tooling/wrela-policy`**: promotion policy, MAP-Elites archive, MDL distillation, statistical critic gates, held-out `procgen`, and CAS admin.")
    for sb in cli["tier_2a_public_clis_and_libraries"]["wrela_sidecars"]["binaries"]:
        add(f"- **`{sb['binary']}`** (`{sb['source']}`): `{sb['usage']}`")
    wi = cli["tier_2a_public_clis_and_libraries"]["wrela_intent"]
    add(
        f"- **`wrela_intent_solver.py`** (`{wi['path']}`, SHA-256 `{wi['sha256'][:16]}...`): "
        f"modes `{', '.join(wi['modes'])}`, flags `{', '.join(wi['flags'])}`, badges `{', '.join(wi['epistemic_badges'])}`."
    )
    add(
        "- **Internal/Core Binaries (non-Tier 2A):** "
        f"`wrela-admit` (Tier 0A, {cli['tier_0a_and_tier_1_binaries']['wrela_admit']['subcommand_count']} subcommands) and "
        f"`wrela-serve-core` (Tier 1, {len(cli['tier_0a_and_tier_1_binaries']['wrela_serve_core']['flags'])} CLI flags)."
    )
    add("")

    # ---- Section 3 ----
    add("## 3. Reference Specs & Seed Fixtures Inventory (with Historical Digest Mapping)")
    add("")
    c = sf["counts"]
    add(
        f"- **Specs & `.wrela` fixtures:** {c['specs_wrela']} under `specs/`, "
        f"{c['cas_seed_wrela']} `.wrela` under `cas_seed/`, "
        f"{c['cas_seed_wrela_cheat']} `.wrela.cheat` hardening cheats, "
        f"{c['cas_seed_stage2_spec']} `.wrela.spec` Stage-2 specs (**{c['total_spec_files']} total**)."
    )
    add(
        f"- **Total `cas_seed/` files:** {c['total_cas_seed_files']} ("
        + ", ".join(f"{k}: {v}" for k, v in c["cas_seed_by_category"].items())
        + ")."
    )
    exact_wrela = sum(
        1 for s in sf["wrela_specs"] if "exact_digest" in s["historical"]["match_method"]
    )
    add(
        f"- **Historical digest parity:** {exact_wrela}/{c['total_spec_files']} spec files match pre-PR-6 commit `f833819` by **exact SHA-256 / git blob digest**."
    )
    add("")

    add("### 3.1 All Reference Specs under `specs/` (41 files)")
    add("")
    add("| Current Path | Historical Path (`f833819`) | Match | Kind | SHA-256 (12-hex) | Key Bounds / Parameters / Budgets |")
    add("|---|---|---|---|---|---|")
    for s in sf["wrela_specs"]:
        if s["tree"] != "specs":
            continue
        hp = s["historical"]["pre_pr6_path"] or "—"
        mm = s["historical"]["match_method"]
        summary_bits = []
        if s["params"]:
            summary_bits.append("params: " + ", ".join(f"{p['name']}={p['value']}" for p in s["params"][:3]))
        if s["type_bounds"]:
            summary_bits.append("types: " + ", ".join(s["type_bounds"][:3]))
        if s["budgets"]:
            summary_bits.append("budget: " + "; ".join(s["budgets"][:2]))
        add(
            f"| `{s['path']}` | `{hp}` | `{mm}` | `{s['spec_kind']}` | `{s['sha256'][:12]}` | "
            + ("; ".join(summary_bits) if summary_bits else "—")
            + " |"
        )
    add("")

    add("### 3.2 All `.wrela`, `.wrela.cheat`, and `.wrela.spec` Fixtures under `cas_seed/` (31 files)")
    add("")
    add("| Current Path | Historical Path (`f833819`) | Match | Kind | SHA-256 (12-hex) | Key Bounds / Notes |")
    add("|---|---|---|---|---|---|")
    for s in sf["wrela_specs"]:
        if s["tree"] != "cas_seed":
            continue
        hp = s["historical"]["pre_pr6_path"] or "—"
        mm = s["historical"]["match_method"]
        summary_bits = []
        if s["type_bounds"]:
            summary_bits.append(", ".join(s["type_bounds"][:3]))
        if s["budgets"]:
            summary_bits.append("; ".join(s["budgets"][:2]))
        add(
            f"| `{s['path']}` | `{hp}` | `{mm}` | `{s['spec_kind']}` | `{s['sha256'][:12]}` | "
            + ("; ".join(summary_bits) if summary_bits else "—")
            + " |"
        )
    add("")

    add("### 3.3 Compiled RV64 Binary Fixtures under `cas_seed/` (32 `.bin` files)")
    add("")
    add("| Current Path | Historical Path (`f833819`) | Words | Bytes | SHA-256 (16-hex) |")
    add("|---|---|---:|---:|---|")
    for f in sf["cas_seed_fixtures"]:
        if f["category"] != "rv64_binary":
            continue
        hp = f["historical"]["pre_pr6_path"] or "—"
        add(f"| `{f['path']}` | `{hp}` | {f['rv64_words']} | {f['bytes']} | `{f['sha256'][:16]}` |")
    add("")
    add(
        "_Full per-file SHA-256 and historical path mapping for all 200 `cas_seed/` files "
        "(including all 102 `.lean` files, 21 `.py` scripts, 11 `cost.txt` files, and 6 `.cheat` files) "
        "is recorded in `docs/expansion/px00_inventory.json` under `specs_and_seed_fixtures.cas_seed_fixtures`._"
    )
    add("")

    # ---- Section 4 ----
    add("## 4. Actual Theorem Bounds, Artifacts & Corpus Rule Classification")
    add("")
    tbc = tb["counts"]
    add(
        f"- **Trusted Lean Core (`lean/core/`):** {tbc['lean_core_modules']} modules, "
        f"{tbc['lean_core_public_theorems']} public theorems."
    )
    add(
        f"- **Target & Domain Plugins (`lean/targets/`):** {tbc['lean_target_modules']} modules, "
        f"{tbc['lean_target_public_theorems']} public theorems."
    )
    add(
        f"- **Untrusted Seed Proofs & Cheats (`cas_seed/`):** {tbc['cas_seed_lean_files']} `.lean` files, "
        f"{tbc['cas_seed_lean_public_theorems']} public theorems."
    )
    add("")

    add("### 4.1 Mandatory Regression Fixtures (Verbatim Evidence)")
    add("")
    r1 = mr["rle_codec_impossible"]
    add(f"1. **`{r1['path']}`** (historical `{r1['historical_path']}`, SHA-256 `{r1['sha256']}`)")
    add(f"   - Verbatim header: `{r1['verbatim_header']}`")
    add(f"   - Verbatim forward round-trip: `{r1['verbatim_roundtrip']}`")
    for ob in r1["obstructions"]:
        add(f"   - **Obstruction:** {ob}")
    add(f"   - **Required disposition:** {r1['required_disposition']}")
    add("")
    r2 = mr["rle_codec_exact_511"]
    add(f"2. **`{r2['path']}`** (historical `{r2['historical_path']}`, SHA-256 `{r2['sha256']}`)")
    add(f"   - Verbatim header: `{r2['verbatim_header']}`")
    add(f"   - Logical & ABI frame bound: `{r2['frame_words']}`")
    add(
        f"   - 6-kernel-admitted binary: `{r2['admitted_binary']['path']}` "
        f"({r2['admitted_binary']['rv64_words']} words, SHA-256 `{r2['admitted_binary']['sha256']}`, "
        f"cost `{r2['admitted_binary']['cost_csv']}`)"
    )
    add(f"   - **Required disposition:** {r2['required_disposition']}")
    add("")
    r3 = mr["ledger_tautology"]
    add(f"3. **`{r3['path']}`** (historical `{r3['historical_path']}`, SHA-256 `{r3['sha256']}`)")
    add(f"   - State & params: `param accounts : U64 = {r3['accounts_param']}`, `{r3['state_decl']}`, `{r3['budget']}`")
    add(f"   - **Verbatim invariant:** `{r3['verbatim_invariant']}`")
    add(f"   - **Defect:** {r3['defect']}")
    add(f"   - **Required disposition:** {r3['required_disposition']}")
    add("")

    add("### 4.2 Spec-to-Proof Actual Theorem Bounds Matrix (Corpus Rule)")
    add("")
    add(
        "Every entry separates the **declared `.wrela` spec bounds** from the **actual proved Lean theorem bounds**, "
        "concrete binary artifact, and Corpus Rule status. Narrowed or adapted proofs are flagged explicitly."
    )
    add("")
    add("| Entry | Reference Spec | Proof File | Target ISA | Declared Spec Bounds | Actual Proved Theorem Bounds | Binary Artifact | Corpus Status / Bounds Parity |")
    add("|---|---|---|---|---|---|---|---|")
    for row in tb["curated_theorem_bounds_matrix"]:
        pf = f"`{row['lean_proof_file']}`" if row.get("lean_proof_file") else "—"
        ba = (
            f"`{row['binary_artifact']['path']}` ({row['binary_artifact']['rv64_words']}w, `{row['binary_artifact']['sha256'][:10]}`)"
            if row.get("binary_artifact")
            else "—"
        )
        cr = row["corpus_rule"]
        status = f"`{cr['exact_binary_receipt_status']}` / `{cr['bounds_parity_with_reference_spec']}`"
        add(
            f"| `{row['id']}` | `{row['reference_spec']}` | {pf} | {row['target_isa']} | "
            f"{row['spec_bounds']} | {row['proved_theorem_bounds']} | {ba} | {status} |"
        )
    add("")

    add("### 4.3 Trusted Lean Modules (`lean/core/` & `lean/targets/`)")
    add("")
    add("| Module Path | Tier | Lines | Public Defs/Structs/Inds | Public Theorems | SHA-256 (12-hex) |")
    add("|---|---|---:|---:|---:|---|")
    for m in tb["lean_core_modules"]:
        add(
            f"| `{m['path']}` | Tier 0A | {m['lines']} | "
            f"{m['public_def_struct_inductive_count']} | {m['public_theorem_count']} | `{m['sha256'][:12]}` |"
        )
    for m in tb["lean_target_modules"]:
        add(
            f"| `{m['path']}` | Tier 0B | {m['lines']} | "
            f"{m['public_def_struct_inductive_count']} | {m['public_theorem_count']} | `{m['sha256'][:12]}` |"
        )
    add("")

    add("### 4.4 Notable Baseline Findings for Wave 0 / Wave 1 Planning")
    add("")
    exact_cas_all = sum(
        1 for f in sf["cas_seed_fixtures"] if "exact_digest" in f["historical"]["match_method"]
    )
    add(
        f"1. **100% historical digest traceability for `.wrela` specs:** All {c['specs_wrela']} files under `specs/` "
        f"and all {c['cas_seed_wrela']} `.wrela` files under `cas_seed/` (plus all {c['cas_seed_wrela_cheat']} `.wrela.cheat` "
        f"and {c['cas_seed_stage2_spec']} `.wrela.spec` files — {exact_wrela}/{c['total_spec_files']} total) match pre-PR-6 commit `f833819` "
        f"by exact SHA-256 / git blob digest ({c['specs_wrela'] + exact_cas_all}/{c['specs_wrela'] + c['total_cas_seed_files']} total "
        "`specs/` + `cas_seed/` files match by exact blob digest; the remaining 20 scripts/docs map cleanly via PR-6 git rename history)."
    )
    add(
        f"2. **Exact identity parity:** Pure-Python recomputation of `wrela.kernel_id.v4` (`{kid['computed']['core_kernel_id'][:12]}...`, "
        f"{kid['computed']['core_file_count']} files), `wrela.target_cone.v1` empty cone (`{kid['computed']['empty_target_cone_id'][:12]}...`), "
        f"and `wrela.runtime_id.v1` (`{kid['computed']['runtime_id'][:12]}...`, {kid['computed']['runtime_file_count']} files) "
        "matches live `wrela kernel-id --json` on `wrela-aws-heavy` bit-for-bit."
    )
    add("3. **Six real spec-vs-proof bound gaps exposed by actual theorem inspection** (beyond the 3 mandatory regressions):")
    add("   - `specs/streams/optics_pbr_cel.wrela` (`TILE_PIXELS=256`, 4,884 in / 2,305 out words) overflows flat-memory RV64 ABI windows (`IN_BASE` 2,048w / `OUT_BASE` 1,024w) and has cross-file vocab/scope issues; E2E proves 1-pixel `optics_pbr_cel_pixel.wrela`.")
    add("   - `specs/streams/dbsp_running_sum.wrela` (`buckets=64`, keyed `Array<DeltaEntry>[1..256]`) vs E2E `dbsp_running_sum_compact.wrela` (`buckets=4`, keyed `Array<DeltaEntry>[1..256]`) and standalone `DbspRunningSumProof.lean` (1-bucket scalar accumulator `<= 256`).")
    add("   - `specs/machines/sealed_auction.wrela` (`Map<U64, U64>`, 4-slot canonical cap) vs E2E `sealed_auction_array.wrela` (`Array<U64>[4]`).")
    add("   - `specs/algorithms/graph_shortest_path.wrela` (`GRAPH_N=16`, `adj[256]`) vs standalone `GraphShortestPathProof.lean` (fixed 4-node / 6-edge DAG).")
    add("   - `specs/streams/acoustics_wave.wrela` (`GRID_NODES=64`, `CHUNK_SAMPLES=64`) vs standalone `AcousticsWaveProof.lean` (8-cell single step).")
    add("   - `specs/algorithms/randomized_select.wrela` (`xs : Array<U64>[1..1024]`, `expected_steps <= 12*len(xs)+32`, `steps <= 4*len(xs)^2+64`): `rselect_expectedStepsBound` proves `ExpectedStepsBound <= 12*n + 32` over `uniform4Tapes` only for `1 <= len(xs) <= 25` (while `quickselect_general_linear_expected_steps` bounds the abstract recurrence `quickselectRecurrence n <= 4*n <= 12*n + 32` for all `n`), with no compiled RV64 binary.")
    add("   - _(Note: `specs/algorithms/fixed_sqrt.wrela` is an exact full-domain match: `FixedSqrtProof.lean` proves both exact 1-ULP residual `<= (2*out + 1/65536)/65536` and uniform `<= 1/32` over the entire `[0, 1_000_000]` domain in `<= 163 <= 256` steps via `fixed_sqrt_rv64_realBound`, plus a bonus stricter `<= 1/16384` bound on `[0, 4.0]` via `fixed_sqrt_rv64_spec_precision`.)_")
    add(
        f"4. **Legacy `heads/stdlib` migration surface (`PX-10`):** `HeadSlot::Stdlib` currently stores distilled Lean proof libraries "
        f"(`StdlibManifest` / `ReceiptKind::StdlibAdmission`) across {len(cas['consumers']['legacy_stdlib_head_consumers'])} Rust source/test files "
        "(`cas_write.rs`, `cas/mod.rs`, `cas/records.rs`, `wrela-admit/src/main.rs`, `wrela-policy/src/cas_admin.rs`, `wrela-cli`, and tests)."
    )
    add("")

    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Verification & CLI Entrypoint
# ---------------------------------------------------------------------------

def verify_inventory(
    repo: Path, json_out: Path, md_out: Path, baseline_rev: str = BASELINE_REV
) -> None:
    inv1 = build_inventory(repo, baseline_rev)
    inv2 = build_inventory(repo, baseline_rev)
    json1 = json.dumps(inv1, indent=2, sort_keys=True) + "\n"
    json2 = json.dumps(inv2, indent=2, sort_keys=True) + "\n"
    md1 = render_markdown(inv1)
    md2 = render_markdown(inv2)

    errors: List[str] = []

    if json1 != json2:
        errors.append("Determinism failure: two JSON builds differed.")
    if md1 != md2:
        errors.append("Determinism failure: two Markdown builds differed.")

    if not json_out.is_file():
        errors.append(f"Missing generated JSON file: {json_out}")
    elif json_out.read_text(encoding="utf-8") != json1:
        errors.append(f"Out-of-sync JSON file: {json_out} (rerun without --verify)")

    if not md_out.is_file():
        errors.append(f"Missing generated Markdown file: {md_out}")
    elif md_out.read_text(encoding="utf-8") != md1:
        errors.append(f"Out-of-sync Markdown file: {md_out} (rerun without --verify)")

    # Check live identity parity
    kid = inv1["baseline_identity"]["identity_manifests"]["kernel_id"]
    if not kid["live_matches_computed"]:
        errors.append(
            f"Identity mismatch: computed={kid['computed']} vs live={kid['live_capture']}"
        )

    # Check zero unknown spec kinds
    unknown_specs = [
        s["path"]
        for s in inv1["specs_and_seed_fixtures"]["wrela_specs"]
        if s["spec_kind"] == "unknown"
    ]
    if unknown_specs:
        errors.append(f"Unknown spec kinds: {unknown_specs}")

    # Check zero missing historical mappings for specs/
    unmapped_specs = [
        s["path"]
        for s in inv1["specs_and_seed_fixtures"]["wrela_specs"]
        if s["historical"]["pre_pr6_path"] is None
    ]
    if unmapped_specs:
        errors.append(f"Unmapped historical paths for specs: {unmapped_specs}")

    # Check mandatory regressions verbatim
    mr = inv1["theorems_and_bounds"]["mandatory_regressions"]
    if mr["ledger_tautology"]["verbatim_invariant"] != "invariant sum(bal) == sum(bal)":
        errors.append(
            f"Unexpected ledger invariant: {mr['ledger_tautology']['verbatim_invariant']!r}"
        )
    if mr["rle_codec_impossible"]["historical_path"] != "specs/v4/rle_codec.wrela":
        errors.append("rle_codec historical path mismatch")
    if (
        mr["rle_codec_exact_511"]["historical_path"]
        != "cas_seed/v3_e2e_proofs/v4/rle_codec_exact.wrela"
    ):
        errors.append("rle_codec_exact historical path mismatch")

    # Check exact digest parity for all specs/ files against f833819
    non_exact_specs = [
        s["path"]
        for s in inv1["specs_and_seed_fixtures"]["wrela_specs"]
        if "exact_digest" not in s["historical"]["match_method"]
    ]
    if non_exact_specs:
        errors.append(f"Spec files missing exact digest match in f833819: {non_exact_specs}")

    # Check completeness of verify.sh suites & pillars
    vsh = inv1["verification_and_cli"]["verify_sh"]
    if vsh["suite_count"] != 8 or vsh["pillar_count"] != 29:
        errors.append(
            f"Unexpected verify.sh counts: suites={vsh['suite_count']}, pillars={vsh['pillar_count']}"
        )
    empty_suite_descs = [s["name"] for s in vsh["suites"] if not s["description"]]
    if empty_suite_descs:
        errors.append(f"Missing verify.sh suite descriptions: {empty_suite_descs}")

    # Check completeness of specs & cas_seed counts against filesystem
    disk_specs = len(list((repo / "specs").rglob("*.wrela")))
    disk_cas = sum(1 for p in (repo / "cas_seed").rglob("*") if p.is_file())
    c = inv1["specs_and_seed_fixtures"]["counts"]
    if c["specs_wrela"] != disk_specs:
        errors.append(f"specs/ count mismatch: {c['specs_wrela']} vs {disk_specs}")
    if c["total_cas_seed_files"] != disk_cas:
        errors.append(f"cas_seed/ count mismatch: {c['total_cas_seed_files']} vs {disk_cas}")

    # Cross-check curated_theorem_bounds_matrix historical_spec & complete coverage of non-vocab specs/
    spec_by_path = {
        s["path"]: s for s in inv1["specs_and_seed_fixtures"]["wrela_specs"]
    }
    matrix = inv1["theorems_and_bounds"]["curated_theorem_bounds_matrix"]
    covered_specs: set[str] = set()
    for row in matrix:
        ref = row["reference_spec"]
        covered_specs.add(ref)
        if ref not in spec_by_path:
            errors.append(
                f"Matrix entry {row['id']!r} references unknown spec {ref!r}"
            )
        else:
            expected_hist = spec_by_path[ref]["historical"]["pre_pr6_path"]
            if row.get("historical_spec") != expected_hist:
                errors.append(
                    f"Matrix entry {row['id']!r} historical_spec mismatch: "
                    f"got {row.get('historical_spec')!r}, expected {expected_hist!r} for {ref!r}"
                )
        sec = row.get("secondary_reference_spec")
        if sec:
            covered_specs.add(sec)
            if sec not in spec_by_path:
                errors.append(
                    f"Matrix entry {row['id']!r} secondary_reference_spec unknown: {sec!r}"
                )
            elif "secondary_historical_spec" in row:
                exp_sec_hist = spec_by_path[sec]["historical"]["pre_pr6_path"]
                if row["secondary_historical_spec"] != exp_sec_hist:
                    errors.append(
                        f"Matrix entry {row['id']!r} secondary_historical_spec mismatch: "
                        f"got {row['secondary_historical_spec']!r}, expected {exp_sec_hist!r}"
                    )
        for extra_ref in row.get("secondary_reference_specs", []):
            covered_specs.add(extra_ref)
            if extra_ref not in spec_by_path:
                errors.append(
                    f"Matrix entry {row['id']!r} secondary_reference_specs unknown: {extra_ref!r}"
                )

    uncovered_ref_specs = sorted(
        s["path"]
        for s in inv1["specs_and_seed_fixtures"]["wrela_specs"]
        if s["tree"] == "specs"
        and s["spec_kind"] != "vocab"
        and s["path"] not in covered_specs
    )
    if uncovered_ref_specs:
        errors.append(
            f"Non-vocab reference specs missing from curated_theorem_bounds_matrix: {uncovered_ref_specs}"
        )

    # Verify nested generic Array<Fixed<...>>[...] extraction across all 5 affected specs
    expected_nested_arrays = {
        "specs/algorithms/ml_scorer.wrela": "Array<Fixed<1000>>[1..64]",
        "specs/machines/online_bandit.wrela": "Array<Fixed<1000>>[4]",
        "specs/streams/optics_pbr_cel.wrela": "Array<Fixed<65536>>[256]",
        "cas_seed/e2e_proofs/domains/optics_pbr_cel_pixel.wrela": "Array<Fixed<65536>>[4]",
        "specs/vocabs/vocab_physics.wrela": "Array<Fixed<65536>>[4]",
    }
    for spath, expected_tb in expected_nested_arrays.items():
        if spath not in spec_by_path:
            errors.append(f"Expected nested-generic spec missing: {spath}")
        elif expected_tb not in spec_by_path[spath]["type_bounds"]:
            errors.append(
                f"Nested generic {expected_tb!r} missing from type_bounds of {spath}: "
                f"{spec_by_path[spath]['type_bounds']}"
            )

    if errors:
        for e in errors:
            print(f"ERROR: {e}", file=sys.stderr)
        sys.exit(1)

    print(
        "[px00_inventory --verify] PASS: deterministic JSON & Markdown in sync; "
        f"BASELINE={inv1['baseline_identity']['git']['head_short']}; "
        f"core_kernel_id={kid['computed']['core_kernel_id']}; "
        f"runtime_id={kid['computed']['runtime_id']}; "
        f"specs={c['specs_wrela']} (+{c['cas_seed_wrela']} cas_seed .wrela, "
        f"{c['total_cas_seed_files']} total cas_seed files); "
        f"matrix={len(matrix)} entries (100% non-vocab specs/ covered); "
        f"lean_core={inv1['theorems_and_bounds']['counts']['lean_core_modules']}m, "
        f"lean_targets={inv1['theorems_and_bounds']['counts']['lean_target_modules']}m, "
        f"cas_seed_lean={inv1['theorems_and_bounds']['counts']['cas_seed_lean_files']}f; "
        f"verify_suites={vsh['suite_count']}, pillars={vsh['pillar_count']}."
    )


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="PX-00 Slice 0A deterministic repository, spec, seed, and theorem bounds inventory."
    )
    parser.add_argument(
        "--verify",
        action="store_true",
        help="Verify determinism, on-disk sync, live identity parity, and completeness.",
    )
    parser.add_argument(
        "--baseline-rev",
        default=BASELINE_REV,
        help=f"Git revision to treat as the post-separation baseline (default: {BASELINE_REV[:12]}).",
    )
    args = parser.parse_args(argv)

    repo = Path(__file__).resolve().parent.parent
    json_out = repo / "docs/expansion/px00_inventory.json"
    md_out = repo / "docs/expansion/px00_inventory.md"

    if args.verify:
        verify_inventory(repo, json_out, md_out, baseline_rev=args.baseline_rev)
        return 0

    inv = build_inventory(repo, baseline_rev=args.baseline_rev)
    json_str = json.dumps(inv, indent=2, sort_keys=True) + "\n"
    md_str = render_markdown(inv)

    json_out.parent.mkdir(parents=True, exist_ok=True)
    json_out.write_text(json_str, encoding="utf-8")
    md_out.write_text(md_str, encoding="utf-8")

    print(
        f"[px00_inventory] Wrote {json_out.relative_to(repo)} ({len(json_str):,} B) "
        f"and {md_out.relative_to(repo)} ({len(md_str):,} B)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
