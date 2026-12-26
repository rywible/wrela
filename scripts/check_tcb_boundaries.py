#!/usr/bin/env python3
"""Mechanical TCB trust-tier boundary enforcer for Wrela (Waves 1 through 6).

Encodes every migration wave's structural, Cargo, Lake, Lean import, keyword,
unsafe-code, and LOC-ceiling invariants in one declarative `PHASE_RULES` table.
"""

from __future__ import annotations

import argparse
import dataclasses
import json
import re
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

sys.dont_write_bytecode = True

_SCRIPT_DIR = Path(__file__).resolve().parent
if str(_SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPT_DIR))

import audit_tcb_defs  # noqa: E402

FORBIDDEN_LEAN_KEYWORDS: Tuple[str, ...] = (
    "sorry",
    "axiom",
    "native_decide",
    "bv_decide",
    "unsafe",
    "partial",
    "implemented_by",
    "Float",
)

_LEAN_ANY_FORBIDDEN_RE = re.compile(
    r"\b(?:sorry|axiom|native_decide|bv_decide|unsafe|partial|implemented_by|Float)\b"
)

_LEAN_IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.']+)\s*$", re.MULTILINE)

_RUST_LEX_RE = re.compile(
    r"//[^\n]*|/\*|(?<![A-Za-z0-9_])r(#*)\".*?\"\1|\"(?:\\.|[^\"\\])*\"|'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F_]+\}|.)|[^'\\\n])'",
    re.DOTALL,
)
_RUST_BLOCK_DELIM_RE = re.compile(r"/\*|\*/")
_NON_NEWLINE_RE = re.compile(r"[^\n]")
_UNSAFE_KW_RE = re.compile(r"\bunsafe\b")
_FORBID_UNSAFE_ATTR_RE = re.compile(r"#!\s*\[\s*forbid\s*\(\s*unsafe_code\s*\)\s*\]")
_PUB_MOD_COMPARATOR_RE = re.compile(r"\bpub(?:\s*\([^)]*\))?\s+mod\s+comparator\b")

_EXCLUDED_KERNEL_ID_RS_PATHS = frozenset(
    {
        "crates/wrela-gate/src/policy.rs",
        "crates/wrela-gate/src/procgen.rs",
        "crates/wrela-gate/src/intent.rs",
        "crates/wrela-cli/src/cmd_intent.rs",
    }
)

_TIER_0A_CRATE_NAMES = frozenset({"wrela-gate", "wrela-admit"})
_TIER_1_CRATE_NAMES = frozenset({"wrela-serve", "wrela-serve-core"})
_TIER_2_CRATE_NAMES = frozenset(
    {"wrela-cli", "wrela-dst", "wrela-obs", "wrela-policy", "wrela-sidecars"}
)


@dataclasses.dataclass(frozen=True)
class PhaseRule:
    phase: int
    label: str
    required_paths: Tuple[str, ...]
    forbidden_paths: Tuple[str, ...]
    forbidden_lean_basenames: Tuple[str, ...]
    forbid_build_rs: bool = True
    forbid_external_crates: bool = True
    forbid_lean_keywords: bool = True
    require_split_lakefile: bool = False
    forbid_core_import_prefixes: Tuple[str, ...] = ()
    forbid_data_streams_rv64_import: bool = False
    require_kernel_id_domain: Optional[str] = None
    excluded_from_kernel_id_src_dirs: Tuple[str, ...] = ()
    excluded_from_kernel_id_crates: Tuple[str, ...] = ()
    max_core_lean_loc: Optional[int] = None
    max_core_lean_def_loc: Optional[int] = None
    max_tier0a_rust_loc: Optional[int] = None
    max_scrub_rs_loc: Optional[int] = None
    max_serve_core_rust_loc: Optional[int] = None
    require_admit_zero_deps: bool = False
    require_comparator_private: bool = False
    forbid_tier0_dep_on_spec: bool = False
    require_serve_core_isolated: bool = False


PHASE_RULES: Dict[int, PhaseRule] = {
    0: PhaseRule(
        phase=0,
        label="Wave 1 PR-0: Repo tooling separation and TCB guardrails",
        required_paths=(
            "verify.sh",
            "scripts/run_guarded.sh",
            "tooling/wrela-intent/wrela_intent_solver.py",
        ),
        forbidden_paths=("tools",),
        forbidden_lean_basenames=(),
    ),
    1: PhaseRule(
        phase=1,
        label="Wave 1 PR-1A: Lean split (WrelaCore / WrelaTargets / WrelaCI)",
        required_paths=(
            "verify.sh",
            "scripts/run_guarded.sh",
            "tooling/wrela-intent/wrela_intent_solver.py",
            "lakefile.toml",
            "lean/core/WrelaCore.lean",
        ),
        forbidden_paths=("tools", "Wrela.lean", "Wrela"),
        forbidden_lean_basenames=("Rv64Zbb.lean", "Rv64V.lean"),
        require_split_lakefile=True,
        forbid_core_import_prefixes=("WrelaTargets", "WrelaCI"),
        forbid_data_streams_rv64_import=True,
    ),
    2: PhaseRule(
        phase=2,
        label="Wave 2: Cone-scoped kernel_id.v4 and wrela-serve eviction",
        required_paths=(
            "verify.sh",
            "scripts/run_guarded.sh",
            "tooling/wrela-intent/wrela_intent_solver.py",
            "lakefile.toml",
            "lean/core/WrelaCore.lean",
        ),
        forbidden_paths=("tools", "Wrela.lean", "Wrela"),
        forbidden_lean_basenames=("Rv64Zbb.lean", "Rv64V.lean"),
        require_split_lakefile=True,
        forbid_core_import_prefixes=("WrelaTargets", "WrelaCI"),
        forbid_data_streams_rv64_import=True,
        require_kernel_id_domain="wrela.kernel_id.v4",
        excluded_from_kernel_id_src_dirs=(
            "crates/wrela-serve/src",
            "runtime/wrela-serve-core/src",
        ),
        excluded_from_kernel_id_crates=("wrela-serve", "wrela-serve-core"),
        max_core_lean_loc=33_000,
    ),
    3: PhaseRule(
        phase=3,
        label="Wave 3 PR-3: Standalone Tier 0 tcb/wrela-admit and tooling/ layout",
        required_paths=(
            "verify.sh",
            "scripts/run_guarded.sh",
            "tooling/wrela-intent/wrela_intent_solver.py",
            "lakefile.toml",
            "lean/core/WrelaCore.lean",
            "tcb/wrela-admit/Cargo.toml",
        ),
        forbidden_paths=("tools", "Wrela.lean", "Wrela", "crates/wrela-gate"),
        forbidden_lean_basenames=("Rv64Zbb.lean", "Rv64V.lean"),
        require_split_lakefile=True,
        forbid_core_import_prefixes=("WrelaTargets", "WrelaCI"),
        forbid_data_streams_rv64_import=True,
        require_kernel_id_domain="wrela.kernel_id.v4",
        excluded_from_kernel_id_src_dirs=(
            "crates/wrela-serve/src",
            "runtime/wrela-serve-core/src",
            "crates/wrela-cli/src",
            "tooling/wrela-cli/src",
        ),
        excluded_from_kernel_id_crates=("wrela-serve", "wrela-serve-core", "wrela-cli"),
        max_core_lean_loc=33_000,
        max_tier0a_rust_loc=6_000,
        require_admit_zero_deps=True,
        require_comparator_private=True,
    ),
    4: PhaseRule(
        phase=4,
        label="Wave 4 PR-4A/4B: Evict wrela-spec to tooling/ and shrink scrub.rs",
        required_paths=(
            "verify.sh",
            "scripts/run_guarded.sh",
            "tooling/wrela-intent/wrela_intent_solver.py",
            "lakefile.toml",
            "lean/core/WrelaCore.lean",
            "tcb/wrela-admit/Cargo.toml",
            "tooling/wrela-spec/Cargo.toml",
        ),
        forbidden_paths=(
            "tools",
            "Wrela.lean",
            "Wrela",
            "crates/wrela-gate",
            "crates/wrela-spec",
        ),
        forbidden_lean_basenames=("Rv64Zbb.lean", "Rv64V.lean"),
        require_split_lakefile=True,
        forbid_core_import_prefixes=("WrelaTargets", "WrelaCI"),
        forbid_data_streams_rv64_import=True,
        require_kernel_id_domain="wrela.kernel_id.v4",
        excluded_from_kernel_id_src_dirs=(
            "crates/wrela-serve/src",
            "runtime/wrela-serve-core/src",
            "crates/wrela-cli/src",
            "tooling/wrela-cli/src",
            "crates/wrela-spec/src",
            "tooling/wrela-spec/src",
        ),
        excluded_from_kernel_id_crates=(
            "wrela-serve",
            "wrela-serve-core",
            "wrela-cli",
            "wrela-spec",
        ),
        max_core_lean_loc=33_000,
        max_tier0a_rust_loc=5_000,
        max_scrub_rs_loc=150,
        require_admit_zero_deps=True,
        require_comparator_private=True,
        forbid_tier0_dep_on_spec=True,
    ),
    5: PhaseRule(
        phase=5,
        label="Wave 5 PR-5A/5B (--strict): Minimal serve-core, Grammar.lean, zero crates/",
        required_paths=(
            "verify.sh",
            "scripts/run_guarded.sh",
            "tooling/wrela-intent/wrela_intent_solver.py",
            "lakefile.toml",
            "lean/core/WrelaCore.lean",
            "lean/core/WrelaCore/Grammar.lean",
            "tcb/wrela-admit/Cargo.toml",
            "tooling/wrela-spec/Cargo.toml",
            "runtime/wrela-serve-core/Cargo.toml",
            "tooling/wrela-sidecars/Cargo.toml",
        ),
        forbidden_paths=(
            "tools",
            "Wrela.lean",
            "Wrela",
            "crates/wrela-gate",
            "crates/wrela-spec",
            "crates/wrela-serve",
            "crates",
            "tcb/wrela-admit/src/lex_roundtrip.rs",
        ),
        forbidden_lean_basenames=("Rv64Zbb.lean", "Rv64V.lean"),
        require_split_lakefile=True,
        forbid_core_import_prefixes=("WrelaTargets", "WrelaCI"),
        forbid_data_streams_rv64_import=True,
        require_kernel_id_domain="wrela.kernel_id.v4",
        excluded_from_kernel_id_src_dirs=(
            "crates/wrela-serve/src",
            "runtime/wrela-serve-core/src",
            "crates/wrela-cli/src",
            "tooling/wrela-cli/src",
            "crates/wrela-spec/src",
            "tooling/wrela-spec/src",
        ),
        excluded_from_kernel_id_crates=(
            "wrela-serve",
            "wrela-serve-core",
            "wrela-cli",
            "wrela-spec",
        ),
        max_core_lean_loc=33_000,
        max_core_lean_def_loc=6_000,
        max_tier0a_rust_loc=3_000,
        max_serve_core_rust_loc=1_500,
        require_admit_zero_deps=True,
        require_comparator_private=True,
        forbid_tier0_dep_on_spec=True,
        require_serve_core_isolated=True,
    ),
}


def strip_rust_comments(src: str, *, strip_strings: bool = False) -> str:
    """Strip Rust line comments (`//`), nested block comments (`/* ... */`), and optionally strings."""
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
        elif strip_strings:
            out.append(_NON_NEWLINE_RE.sub(" ", tok))
            pos = end
        else:
            out.append(tok)
            pos = end
    return "".join(out)


def count_lines(path: Path) -> int:
    return len(path.read_text(encoding="utf-8").splitlines())


def count_tree_lines(root: Path, ext: str, *, exclude_rel: Set[str] = frozenset(), repo_root: Path) -> int:
    if not root.is_dir():
        return 0
    total = 0
    for p in sorted(root.rglob(f"*{ext}")):
        if not p.is_file():
            continue
        rel = p.relative_to(repo_root).as_posix()
        if rel in exclude_rel:
            continue
        total += count_lines(p)
    return total


def _add_violation(violations: List[Dict[str, Any]], rule: str, message: str, path: Optional[str] = None) -> None:
    entry: Dict[str, Any] = {"rule": rule, "message": message}
    if path is not None:
        entry["path"] = path
    violations.append(entry)


def _classify_package_tier(pkg: Dict[str, Any], repo_root: Path, phase_rule: PhaseRule) -> str:
    name = pkg["name"]
    manifest_rel = Path(pkg["manifest_path"]).resolve().relative_to(repo_root).as_posix()
    if manifest_rel.startswith("tcb/") or name in _TIER_0A_CRATE_NAMES:
        return "tier_0a"
    if manifest_rel.startswith("runtime/") or name in _TIER_1_CRATE_NAMES:
        return "tier_1"
    if name == "wrela-spec":
        if manifest_rel.startswith("tooling/") or phase_rule.forbid_tier0_dep_on_spec:
            return "tier_2a"
        return "tier_0a_transitional_spec"
    if manifest_rel.startswith("tooling/") or name in _TIER_2_CRATE_NAMES:
        return "tier_2a"
    return "tier_2a"


def _load_cargo_metadata(repo_root: Path, violations: List[Dict[str, Any]]) -> Optional[Dict[str, Any]]:
    cargo_toml = repo_root / "Cargo.toml"
    if not cargo_toml.is_file():
        _add_violation(violations, "cargo_metadata", "missing root Cargo.toml", "Cargo.toml")
        return None
    proc = subprocess.run(
        ["cargo", "metadata", "--format-version", "1", "--no-deps", "--manifest-path", str(cargo_toml)],
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        _add_violation(
            violations,
            "cargo_metadata",
            f"cargo metadata failed (rc={proc.returncode}): {proc.stderr.strip()[:400]}",
            "Cargo.toml",
        )
        return None
    return json.loads(proc.stdout)


def _workspace_forbids_unsafe(repo_root: Path) -> bool:
    cargo_toml = repo_root / "Cargo.toml"
    if not cargo_toml.is_file():
        return False
    try:
        data = tomllib.loads(cargo_toml.read_text(encoding="utf-8"))
    except tomllib.TOMLDecodeError:
        return False
    rust_lints = data.get("workspace", {}).get("lints", {}).get("rust", {})
    val = rust_lints.get("unsafe_code")
    if isinstance(val, str):
        return val == "forbid"
    if isinstance(val, dict):
        return val.get("level") == "forbid"
    return False


def _crate_inherits_workspace_lints(manifest_path: Path) -> bool:
    try:
        data = tomllib.loads(manifest_path.read_text(encoding="utf-8"))
    except tomllib.TOMLDecodeError:
        return False
    lints = data.get("lints", {})
    if lints.get("workspace") is True:
        return True
    rust_lints = lints.get("rust", {})
    val = rust_lints.get("unsafe_code")
    if isinstance(val, str):
        return val == "forbid"
    if isinstance(val, dict):
        return val.get("level") == "forbid"
    return False


def _locate_kernel_id_rs(repo_root: Path) -> Optional[Path]:
    for rel in ("tcb/wrela-admit/src/kernel_id.rs", "crates/wrela-gate/src/kernel_id.rs"):
        p = repo_root / rel
        if p.is_file():
            return p
    return None


def _compute_kernel_id_loc(
    repo_root: Path, rule: PhaseRule, kernel_id_path: Optional[Path]
) -> Tuple[int, int, Dict[str, int]]:
    breakdown: Dict[str, int] = {}
    kernel_is_v4 = False
    if kernel_id_path is not None:
        raw = strip_rust_comments(kernel_id_path.read_text(encoding="utf-8"), strip_strings=False)
        kernel_is_v4 = '"wrela.kernel_id.v4"' in raw

    lean_core_dir = repo_root / "lean" / "core"
    lean_targets_dir = repo_root / "lean" / "targets"
    mono_wrela_dir = repo_root / "Wrela"

    lean_loc = 0
    if lean_core_dir.is_dir():
        core_loc = count_tree_lines(lean_core_dir, ".lean", repo_root=repo_root)
        breakdown["lean/core"] = core_loc
        lean_loc += core_loc
        if not kernel_is_v4 and rule.phase < 2 and lean_targets_dir.is_dir():
            targets_loc = count_tree_lines(lean_targets_dir, ".lean", repo_root=repo_root)
            breakdown["lean/targets"] = targets_loc
            lean_loc += targets_loc
    elif mono_wrela_dir.is_dir():
        wrela_loc = count_tree_lines(
            mono_wrela_dir,
            ".lean",
            exclude_rel={"Wrela/Isa/DiffRunner.lean"},
            repo_root=repo_root,
        )
        breakdown["Wrela"] = wrela_loc
        lean_loc += wrela_loc

    # Rust crates hashed into kernel_id / core_kernel_id at this phase
    candidate_rust_trees: List[Tuple[str, str]] = [
        ("wrela-admit", "tcb/wrela-admit/src"),
        ("wrela-gate", "crates/wrela-gate/src"),
        ("wrela-spec", "crates/wrela-spec/src"),
        ("wrela-serve", "crates/wrela-serve/src"),
        ("wrela-cli", "crates/wrela-cli/src"),
    ]
    rust_loc = 0
    for crate_name, rel_src in candidate_rust_trees:
        if crate_name in rule.excluded_from_kernel_id_crates:
            continue
        src_dir = repo_root / rel_src
        if not src_dir.is_dir():
            continue
        loc = count_tree_lines(
            src_dir,
            ".rs",
            exclude_rel=_EXCLUDED_KERNEL_ID_RS_PATHS,
            repo_root=repo_root,
        )
        breakdown[rel_src] = loc
        rust_loc += loc

    return lean_loc, rust_loc, breakdown


def check_repo(repo_root: Path, phase: int) -> Dict[str, Any]:
    repo_root = repo_root.resolve()
    rule = PHASE_RULES[phase]
    violations: List[Dict[str, Any]] = []
    checks: Dict[str, Any] = {}

    # 1. Required and forbidden paths
    for rel in rule.required_paths:
        if not (repo_root / rel).exists():
            _add_violation(violations, "required_path", f"missing required path '{rel}'", rel)

    for rel in rule.forbidden_paths:
        if (repo_root / rel).exists():
            _add_violation(violations, "forbidden_path", f"forbidden path '{rel}' must not exist at phase {phase}", rel)

    if rule.forbidden_lean_basenames:
        lean_root = repo_root / "lean"
        if lean_root.is_dir():
            for p in sorted(lean_root.rglob("*.lean")):
                if p.name in rule.forbidden_lean_basenames:
                    rel = p.relative_to(repo_root).as_posix()
                    _add_violation(
                        violations,
                        "forbidden_duplicate_isa",
                        f"duplicate ISA module '{rel}' must be deleted",
                        rel,
                    )

    checks["paths_checked"] = len(rule.required_paths) + len(rule.forbidden_paths)

    # 2. Forbid build.rs across workspace crate trees
    if rule.forbid_build_rs:
        for tree in ("crates", "tcb", "runtime", "tooling"):
            tree_dir = repo_root / tree
            if not tree_dir.is_dir():
                continue
            for p in sorted(tree_dir.rglob("build.rs")):
                if "target" in p.relative_to(repo_root).parts:
                    continue
                rel = p.relative_to(repo_root).as_posix()
                _add_violation(
                    violations,
                    "forbid_build_rs",
                    f"forbidden Cargo build script '{rel}' found",
                    rel,
                )

    # 3. Cargo metadata: external crates, build scripts, tier dependency edges, unsafe_code
    meta = _load_cargo_metadata(repo_root, violations)
    ws_forbids_unsafe = _workspace_forbids_unsafe(repo_root)
    pkg_count = 0
    if meta is not None:
        packages = meta.get("packages", [])
        pkg_count = len(packages)
        pkg_by_name = {p["name"]: p for p in packages}
        tier_by_name = {
            p["name"]: _classify_package_tier(p, repo_root, rule) for p in packages
        }

        for pkg in packages:
            pkg_name = pkg["name"]
            manifest_path = Path(pkg["manifest_path"]).resolve()
            manifest_rel = manifest_path.relative_to(repo_root).as_posix()
            pkg_dir = manifest_path.parent
            pkg_tier = tier_by_name[pkg_name]

            # Check custom-build targets in metadata (catches non-standard build script paths too)
            if rule.forbid_build_rs:
                for tgt in pkg.get("targets", []):
                    if "custom-build" in tgt.get("kind", []):
                        tgt_rel = Path(tgt["src_path"]).resolve().relative_to(repo_root).as_posix()
                        _add_violation(
                            violations,
                            "forbid_build_rs",
                            f"crate '{pkg_name}' declares forbidden custom-build target '{tgt_rel}'",
                            tgt_rel,
                        )

            # Dependencies check
            deps = pkg.get("dependencies", [])
            for dep in deps:
                dep_name = dep["name"]
                dep_path = dep.get("path")
                dep_source = dep.get("source")
                dep_kind = dep.get("kind")  # None (normal), "dev", "build"

                if rule.forbid_external_crates:
                    is_local = False
                    if dep_path is not None and dep_source is None:
                        try:
                            Path(dep_path).resolve().relative_to(repo_root)
                            is_local = True
                        except ValueError:
                            is_local = False
                    if not is_local:
                        _add_violation(
                            violations,
                            "forbid_external_crates",
                            f"crate '{pkg_name}' has forbidden external dependency '{dep_name}' (source={dep_source}, path={dep_path})",
                            manifest_rel,
                        )

                # Skip dev-dependencies for runtime/admission tier isolation only?
                # No: Tier 0 / Tier 1 crates must not pull Tier 2 even in normal/build deps,
                # and wrela-admit must have zero [dependencies] entirely.
                if rule.require_admit_zero_deps and pkg_name == "wrela-admit" and dep_kind in (None, "build"):
                    _add_violation(
                        violations,
                        "admit_zero_deps",
                        f"Tier 0A crate 'wrela-admit' must have zero dependencies, found '{dep_name}'",
                        manifest_rel,
                    )

                if dep_kind in (None, "build") and dep_name in tier_by_name:
                    dep_tier = tier_by_name[dep_name]
                    if pkg_tier == "tier_0a" and dep_tier in ("tier_1", "tier_2a"):
                        _add_violation(
                            violations,
                            "tier_dep_boundary",
                            f"Tier 0A crate '{pkg_name}' illegally depends on {dep_tier} crate '{dep_name}'",
                            manifest_rel,
                        )
                    elif pkg_tier == "tier_1" and dep_tier == "tier_2a":
                        _add_violation(
                            violations,
                            "tier_dep_boundary",
                            f"Tier 1 crate '{pkg_name}' illegally depends on {dep_tier} crate '{dep_name}'",
                            manifest_rel,
                        )
                    if rule.forbid_tier0_dep_on_spec and pkg_tier == "tier_0a" and dep_name == "wrela-spec":
                        _add_violation(
                            violations,
                            "tier0_no_spec_dep",
                            f"Tier 0A crate '{pkg_name}' must not depend on 'wrela-spec' at phase {phase}",
                            manifest_rel,
                        )
                    if rule.require_serve_core_isolated and pkg_name == "wrela-serve-core" and dep_tier == "tier_2a":
                        _add_violation(
                            violations,
                            "serve_core_isolation",
                            f"Tier 1 crate 'wrela-serve-core' must not depend on Tier 2 crate '{dep_name}'",
                            manifest_rel,
                        )

            # Enforce #![forbid(unsafe_code)] and zero `unsafe` tokens on Tier 0 and Tier 1
            if pkg_tier in ("tier_0a", "tier_0a_transitional_spec", "tier_1"):
                inherits_forbid = ws_forbids_unsafe and _crate_inherits_workspace_lints(manifest_path)
                root_targets = [
                    Path(t["src_path"]).resolve()
                    for t in pkg.get("targets", [])
                    if any(k in ("lib", "bin") for k in t.get("kind", []))
                ]
                for root_src in root_targets:
                    if not root_src.is_file():
                        continue
                    code = strip_rust_comments(root_src.read_text(encoding="utf-8"), strip_strings=True)
                    has_attr = bool(_FORBID_UNSAFE_ATTR_RE.search(code))
                    if not (has_attr or inherits_forbid):
                        rel = root_src.relative_to(repo_root).as_posix()
                        _add_violation(
                            violations,
                            "forbid_unsafe_rust",
                            f"crate '{pkg_name}' root '{rel}' lacks #![forbid(unsafe_code)] and workspace unsafe_code='forbid'",
                            rel,
                        )

                src_dir = pkg_dir / "src"
                if src_dir.is_dir():
                    for rs_file in sorted(src_dir.rglob("*.rs")):
                        raw_rs = rs_file.read_text(encoding="utf-8")
                        if "unsafe" not in raw_rs:
                            continue
                        code = strip_rust_comments(raw_rs, strip_strings=True)
                        m_unsafe = _UNSAFE_KW_RE.search(code)
                        if m_unsafe:
                            line_no = code.count("\n", 0, m_unsafe.start()) + 1
                            rel = rs_file.relative_to(repo_root).as_posix()
                            _add_violation(
                                violations,
                                "forbid_unsafe_rust",
                                f"forbidden `unsafe` keyword in {pkg_tier} crate '{pkg_name}' at {rel}:{line_no}",
                                rel,
                            )

        # Verify Cargo.lock has zero external crate sources when present
        cargo_lock = repo_root / "Cargo.lock"
        if rule.forbid_external_crates and cargo_lock.is_file():
            try:
                lock_data = tomllib.loads(cargo_lock.read_text(encoding="utf-8"))
                for lpkg in lock_data.get("package", []):
                    if lpkg.get("source"):
                        _add_violation(
                            violations,
                            "forbid_external_crates",
                            f"Cargo.lock contains external package '{lpkg.get('name')}' from source '{lpkg.get('source')}'",
                            "Cargo.lock",
                        )
            except tomllib.TOMLDecodeError as exc:
                _add_violation(violations, "cargo_lock", f"invalid Cargo.lock: {exc}", "Cargo.lock")

        if rule.require_serve_core_isolated and "wrela-serve-core" not in pkg_by_name:
            _add_violation(
                violations,
                "serve_core_missing",
                "expected workspace package 'wrela-serve-core' at phase 5",
                "runtime/wrela-serve-core/Cargo.toml",
            )

    checks["workspace_packages"] = pkg_count

    # 4. Private comparator in tcb/wrela-admit/src/lib.rs (phases 3..5)
    if rule.require_comparator_private:
        admit_lib = repo_root / "tcb" / "wrela-admit" / "src" / "lib.rs"
        if admit_lib.is_file():
            code = strip_rust_comments(admit_lib.read_text(encoding="utf-8"), strip_strings=True)
            if _PUB_MOD_COMPARATOR_RE.search(code):
                _add_violation(
                    violations,
                    "comparator_private",
                    "tcb/wrela-admit/src/lib.rs must keep `comparator` private (found `pub mod comparator`)",
                    "tcb/wrela-admit/src/lib.rs",
                )

    # 5. lakefile.toml split verification (phases 1..5)
    if rule.require_split_lakefile:
        lakefile = repo_root / "lakefile.toml"
        if lakefile.is_file():
            try:
                ldata = tomllib.loads(lakefile.read_text(encoding="utf-8"))
                libs = {
                    lib.get("name"): str(lib.get("srcDir", "")).rstrip("/")
                    for lib in ldata.get("lean_lib", [])
                    if isinstance(lib, dict)
                }
                expected_libs = {
                    "WrelaCore": "lean/core",
                    "WrelaTargets": "lean/targets",
                    "WrelaCI": "lean/ci",
                }
                for lib_name, want_dir in expected_libs.items():
                    got_dir = libs.get(lib_name)
                    if got_dir != want_dir:
                        _add_violation(
                            violations,
                            "lakefile_split",
                            f"lakefile.toml must define [[lean_lib]] name='{lib_name}' with srcDir='{want_dir}' (got {got_dir!r})",
                            "lakefile.toml",
                        )
            except tomllib.TOMLDecodeError as exc:
                _add_violation(violations, "lakefile_split", f"invalid lakefile.toml: {exc}", "lakefile.toml")

    # 6. Lean import boundaries (phases 1..5)
    if rule.forbid_core_import_prefixes:
        lean_core = repo_root / "lean" / "core"
        if lean_core.is_dir():
            for p in sorted(lean_core.rglob("*.lean")):
                rel = p.relative_to(repo_root).as_posix()
                code = audit_tcb_defs.strip_lean_comments(
                    p.read_text(encoding="utf-8"), strip_strings=True
                )
                for m in _LEAN_IMPORT_RE.finditer(code):
                    mod = m.group(1)
                    for bad_prefix in rule.forbid_core_import_prefixes:
                        if mod == bad_prefix or mod.startswith(f"{bad_prefix}."):
                            line_no = code.count("\n", 0, m.start()) + 1
                            _add_violation(
                                violations,
                                "core_lean_imports",
                                f"WrelaCore module '{rel}:{line_no}' illegally imports '{mod}'",
                                rel,
                            )

    if rule.forbid_data_streams_rv64_import:
        ds_file = repo_root / "lean" / "core" / "WrelaCore" / "Core" / "DataAndStreams.lean"
        if ds_file.is_file():
            code = audit_tcb_defs.strip_lean_comments(
                ds_file.read_text(encoding="utf-8"), strip_strings=True
            )
            for m in _LEAN_IMPORT_RE.finditer(code):
                mod = m.group(1)
                if "Rv64" in mod.split("."):
                    line_no = code.count("\n", 0, m.start()) + 1
                    _add_violation(
                        violations,
                        "data_streams_no_rv64",
                        f"DataAndStreams.lean:{line_no} must not import Rv64 (found 'import {mod}')",
                        "lean/core/WrelaCore/Core/DataAndStreams.lean",
                    )

    # 7. Forbidden Lean keywords across all hashed Lean files
    lean_files_scanned = 0
    if rule.forbid_lean_keywords:
        _, lean_files = audit_tcb_defs.discover_lean_files(repo_root, tier="all")
        lean_files_scanned = len(lean_files)
        for abs_path, rel_path in lean_files:
            raw_lean = abs_path.read_text(encoding="utf-8")
            if not any(kw in raw_lean for kw in FORBIDDEN_LEAN_KEYWORDS):
                continue
            code = audit_tcb_defs.strip_lean_comments(raw_lean, strip_strings=True)
            seen_kws: Set[str] = set()
            for m in _LEAN_ANY_FORBIDDEN_RE.finditer(code):
                s, e = m.span()
                if (s > 0 and code[s - 1] == "'") or (e < len(code) and code[e] == "'"):
                    continue
                kw = m.group(0)
                if kw in seen_kws:
                    continue
                seen_kws.add(kw)
                line_no = code.count("\n", 0, s) + 1
                _add_violation(
                    violations,
                    "forbid_lean_keywords",
                    f"forbidden Lean keyword '{kw}' in {rel_path}:{line_no}",
                    rel_path,
                )
    checks["lean_files_scanned"] = lean_files_scanned

    # 8. kernel_id.rs domain and crate-exclusion checks (phases 2..5)
    kernel_id_path = _locate_kernel_id_rs(repo_root)
    if rule.require_kernel_id_domain is not None or rule.excluded_from_kernel_id_src_dirs:
        if kernel_id_path is None:
            _add_violation(
                violations,
                "kernel_id_missing",
                "could not locate kernel_id.rs under tcb/wrela-admit/src or crates/wrela-gate/src",
            )
        else:
            kid_rel = kernel_id_path.relative_to(repo_root).as_posix()
            kid_code = strip_rust_comments(
                kernel_id_path.read_text(encoding="utf-8"), strip_strings=False
            )
            if rule.require_kernel_id_domain is not None:
                want_lit = f'"{rule.require_kernel_id_domain}"'
                if want_lit not in kid_code:
                    _add_violation(
                        violations,
                        "kernel_id_domain",
                        f"{kid_rel} must use domain tag {want_lit}",
                        kid_rel,
                    )
            for excl_src in rule.excluded_from_kernel_id_src_dirs:
                if f'"{excl_src}"' in kid_code:
                    _add_violation(
                        violations,
                        "kernel_id_exclusion",
                        f"{kid_rel} must exclude '{excl_src}' from core_kernel_id at phase {phase}",
                        kid_rel,
                    )

    # 9. Exact LOC totals and phase ceilings
    lean_loc, rust_loc, loc_breakdown = _compute_kernel_id_loc(repo_root, rule, kernel_id_path)
    total_kernel_id_loc = lean_loc + rust_loc
    checks["loc_breakdown"] = loc_breakdown

    if rule.max_core_lean_loc is not None and lean_loc > rule.max_core_lean_loc:
        _add_violation(
            violations,
            "max_core_lean_loc",
            f"hashed core Lean LOC {lean_loc} exceeds phase {phase} ceiling {rule.max_core_lean_loc}",
            "lean/core",
        )

    if rule.max_core_lean_def_loc is not None:
        core_audit = audit_tcb_defs.audit_repo(repo_root, tier="core")
        core_def_loc = core_audit["total_def_loc"]
        checks["core_lean_def_loc"] = core_def_loc
        if core_def_loc > rule.max_core_lean_def_loc:
            _add_violation(
                violations,
                "max_core_lean_def_loc",
                f"WrelaCore audited definition LOC {core_def_loc} exceeds ceiling {rule.max_core_lean_def_loc}",
                "lean/core",
            )

    if rule.max_tier0a_rust_loc is not None:
        admit_src = repo_root / "tcb" / "wrela-admit" / "src"
        admit_loc = count_tree_lines(admit_src, ".rs", repo_root=repo_root)
        checks["tier0a_rust_loc"] = admit_loc
        if admit_loc > rule.max_tier0a_rust_loc:
            _add_violation(
                violations,
                "max_tier0a_rust_loc",
                f"tcb/wrela-admit/src LOC {admit_loc} exceeds phase {phase} ceiling {rule.max_tier0a_rust_loc}",
                "tcb/wrela-admit/src",
            )

    if rule.max_scrub_rs_loc is not None:
        scrub_rs = repo_root / "crates" / "wrela-serve" / "src" / "scrub.rs"
        if scrub_rs.is_file():
            scrub_loc = count_lines(scrub_rs)
            checks["scrub_rs_loc"] = scrub_loc
            if scrub_loc > rule.max_scrub_rs_loc:
                _add_violation(
                    violations,
                    "max_scrub_rs_loc",
                    f"crates/wrela-serve/src/scrub.rs LOC {scrub_loc} exceeds ceiling {rule.max_scrub_rs_loc}",
                    "crates/wrela-serve/src/scrub.rs",
                )

    if rule.max_serve_core_rust_loc is not None:
        serve_core_src = repo_root / "runtime" / "wrela-serve-core" / "src"
        serve_core_loc = count_tree_lines(serve_core_src, ".rs", repo_root=repo_root)
        checks["serve_core_rust_loc"] = serve_core_loc
        if serve_core_loc > rule.max_serve_core_rust_loc:
            _add_violation(
                violations,
                "max_serve_core_rust_loc",
                f"runtime/wrela-serve-core/src LOC {serve_core_loc} exceeds ceiling {rule.max_serve_core_rust_loc}",
                "runtime/wrela-serve-core/src",
            )

    return {
        "phase": phase,
        "label": rule.label,
        "ok": len(violations) == 0,
        "total_kernel_id_loc": total_kernel_id_loc,
        "lean_loc": lean_loc,
        "rust_loc": rust_loc,
        "violation_count": len(violations),
        "violations": violations,
        "checks": checks,
    }


# ---------------------------------------------------------------------------
# Self-Test Suite (synthetic temporary workspaces)
# ---------------------------------------------------------------------------

def _write_file(root: Path, rel: str, content: str) -> None:
    p = root / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(content, encoding="utf-8")


def _build_synthetic_phase0(root: Path) -> None:
    _write_file(root, "verify.sh", "#!/usr/bin/env bash\nexit 0\n")
    _write_file(root, "scripts/run_guarded.sh", "#!/usr/bin/env bash\nexit 0\n")
    _write_file(root, "tooling/wrela-intent/wrela_intent_solver.py", "#!/usr/bin/env python3\n")
    _write_file(
        root,
        "Cargo.toml",
        '[workspace]\nresolver = "2"\nmembers = ["crates/wrela-spec", "crates/wrela-gate", "crates/wrela-cli"]\n\n'
        '[workspace.lints.rust]\nunsafe_code = "forbid"\n',
    )
    _write_file(
        root,
        "crates/wrela-spec/Cargo.toml",
        '[package]\nname = "wrela-spec"\nversion = "0.1.0"\nedition = "2024"\n[lints]\nworkspace = true\n',
    )
    _write_file(root, "crates/wrela-spec/src/lib.rs", "#![forbid(unsafe_code)]\npub fn ok() -> u64 { 1 }\n")
    _write_file(
        root,
        "crates/wrela-gate/Cargo.toml",
        '[package]\nname = "wrela-gate"\nversion = "0.1.0"\nedition = "2024"\n'
        '[dependencies]\nwrela-spec = { path = "../wrela-spec" }\n[lints]\nworkspace = true\n',
    )
    _write_file(
        root,
        "crates/wrela-gate/src/lib.rs",
        "#![forbid(unsafe_code)]\npub fn gate() -> u64 { wrela_spec::ok() }\n",
    )
    _write_file(
        root,
        "crates/wrela-cli/Cargo.toml",
        '[package]\nname = "wrela-cli"\nversion = "0.1.0"\nedition = "2024"\n'
        '[dependencies]\nwrela-gate = { path = "../wrela-gate" }\n[lints]\nworkspace = true\n',
    )
    _write_file(root, "crates/wrela-cli/src/lib.rs", "#![forbid(unsafe_code)]\npub fn cli() -> u64 { 0 }\n")
    _write_file(
        root,
        "Wrela/Semantics.lean",
        "-- Comment mentioning sorry and axiom is allowed.\n"
        "/- Nested /- sorry -/ block comment is allowed. -/\n"
        "def okVal : Nat := 1\n",
    )


def _build_synthetic_phase1(root: Path) -> None:
    _build_synthetic_phase0(root)
    (root / "Wrela" / "Semantics.lean").unlink()
    (root / "Wrela").rmdir()
    _write_file(
        root,
        "lakefile.toml",
        'name = "wrela"\nversion = "0.1.0"\n\n'
        '[[lean_lib]]\nname = "WrelaCore"\nsrcDir = "lean/core"\n\n'
        '[[lean_lib]]\nname = "WrelaTargets"\nsrcDir = "lean/targets"\n\n'
        '[[lean_lib]]\nname = "WrelaCI"\nsrcDir = "lean/ci"\n',
    )
    _write_file(root, "lean/core/WrelaCore.lean", "import WrelaCore.Core.DataAndStreams\n")
    _write_file(root, "lean/core/WrelaCore/Core/DataAndStreams.lean", "def streamOk : Nat := 1\n")
    _write_file(root, "lean/targets/WrelaTargets/Isa/Quantum.lean", "def qOk : Nat := 1\n")
    _write_file(root, "lean/ci/WrelaCI/All.lean", "import WrelaCore\n")


def _build_synthetic_phase5(root: Path) -> None:
    _write_file(root, "verify.sh", "#!/usr/bin/env bash\nexit 0\n")
    _write_file(root, "scripts/run_guarded.sh", "#!/usr/bin/env bash\nexit 0\n")
    _write_file(root, "tooling/wrela-intent/wrela_intent_solver.py", "#!/usr/bin/env python3\n")
    _write_file(
        root,
        "lakefile.toml",
        'name = "wrela"\nversion = "0.1.0"\n\n'
        '[[lean_lib]]\nname = "WrelaCore"\nsrcDir = "lean/core"\n\n'
        '[[lean_lib]]\nname = "WrelaTargets"\nsrcDir = "lean/targets"\n\n'
        '[[lean_lib]]\nname = "WrelaCI"\nsrcDir = "lean/ci"\n',
    )
    _write_file(root, "lean/core/WrelaCore.lean", "import WrelaCore.Grammar\n")
    _write_file(root, "lean/core/WrelaCore/Grammar.lean", "def WrelaLex : Nat := 1\n")
    _write_file(root, "lean/core/WrelaCore/Core/DataAndStreams.lean", "def streamOk : Nat := 1\n")
    _write_file(
        root,
        "Cargo.toml",
        '[workspace]\nresolver = "2"\nmembers = [\n'
        '  "tcb/wrela-admit",\n'
        '  "runtime/wrela-serve-core",\n'
        '  "tooling/wrela-spec",\n'
        '  "tooling/wrela-sidecars",\n'
        ']\n\n[workspace.lints.rust]\nunsafe_code = "forbid"\n',
    )
    _write_file(
        root,
        "tcb/wrela-admit/Cargo.toml",
        '[package]\nname = "wrela-admit"\nversion = "0.1.0"\nedition = "2024"\n[lints]\nworkspace = true\n',
    )
    _write_file(root, "tcb/wrela-admit/src/lib.rs", "#![forbid(unsafe_code)]\npub mod kernel_id;\n")
    _write_file(
        root,
        "tcb/wrela-admit/src/kernel_id.rs",
        'pub const KERNEL_ID_DOMAIN: &str = "wrela.kernel_id.v4";\n',
    )
    _write_file(
        root,
        "runtime/wrela-serve-core/Cargo.toml",
        '[package]\nname = "wrela-serve-core"\nversion = "0.1.0"\nedition = "2024"\n'
        '[dependencies]\nwrela-admit = { path = "../../tcb/wrela-admit" }\n[lints]\nworkspace = true\n',
    )
    _write_file(root, "runtime/wrela-serve-core/src/lib.rs", "#![forbid(unsafe_code)]\npub fn serve() {}\n")
    _write_file(
        root,
        "tooling/wrela-spec/Cargo.toml",
        '[package]\nname = "wrela-spec"\nversion = "0.1.0"\nedition = "2024"\n[lints]\nworkspace = true\n',
    )
    _write_file(root, "tooling/wrela-spec/src/lib.rs", "#![forbid(unsafe_code)]\npub fn parse() {}\n")
    _write_file(
        root,
        "tooling/wrela-sidecars/Cargo.toml",
        '[package]\nname = "wrela-sidecars"\nversion = "0.1.0"\nedition = "2024"\n[lints]\nworkspace = true\n',
    )
    _write_file(root, "tooling/wrela-sidecars/src/lib.rs", "#![forbid(unsafe_code)]\npub fn sidecar() {}\n")


def _run_cli_on(root: Path, args: Sequence[str]) -> Tuple[int, Dict[str, Any]]:
    proc = subprocess.run(
        [sys.executable, str(Path(__file__).resolve()), "--repo-root", str(root), "--json", *args],
        capture_output=True,
        text=True,
        check=False,
    )
    payload = json.loads(proc.stdout)
    return proc.returncode, payload


def run_self_test() -> int:
    failures: List[str] = []

    def expect_pass(name: str, root: Path, args: Sequence[str]) -> None:
        rc, payload = _run_cli_on(root, args)
        if rc != 0 or not payload.get("ok"):
            failures.append(f"{name}: expected rc=0 ok=true, got rc={rc} violations={payload.get('violations')}")
        else:
            print(f"  PASS [valid]   {name}")

    def expect_fail(name: str, root: Path, args: Sequence[str], expected_rule: str) -> None:
        rc, payload = _run_cli_on(root, args)
        rules = {v["rule"] for v in payload.get("violations", [])}
        if rc == 0 or payload.get("ok") or expected_rule not in rules:
            failures.append(
                f"{name}: expected rc!=0 with rule '{expected_rule}', got rc={rc} rules={sorted(rules)}"
            )
        else:
            print(f"  PASS [reject]  {name} (rc={rc}, rule={expected_rule})")

    # 1. Valid synthetic Phase 0 fixture
    with tempfile.TemporaryDirectory(prefix="tcb_selftest_ok0_") as td:
        root = Path(td)
        _build_synthetic_phase0(root)
        expect_pass("valid_phase0_fixture", root, ["--phase", "0"])

    # 2. Tier 0 crate depending on Tier 2 crate
    with tempfile.TemporaryDirectory(prefix="tcb_selftest_dep_") as td:
        root = Path(td)
        _build_synthetic_phase0(root)
        _write_file(
            root,
            "crates/wrela-gate/Cargo.toml",
            '[package]\nname = "wrela-gate"\nversion = "0.1.0"\nedition = "2024"\n'
            '[dependencies]\nwrela-spec = { path = "../wrela-spec" }\n'
            'wrela-cli = { path = "../wrela-cli" }\n[lints]\nworkspace = true\n',
        )
        _write_file(
            root,
            "crates/wrela-cli/Cargo.toml",
            '[package]\nname = "wrela-cli"\nversion = "0.1.0"\nedition = "2024"\n[lints]\nworkspace = true\n',
        )
        expect_fail("tier0_depends_on_tier2", root, ["--phase", "0"], "tier_dep_boundary")

    # 3. WrelaCore importing WrelaTargets (Phase 1)
    with tempfile.TemporaryDirectory(prefix="tcb_selftest_imp_") as td:
        root = Path(td)
        _build_synthetic_phase1(root)
        expect_pass("valid_phase1_fixture", root, ["--phase", "1"])
        _write_file(
            root,
            "lean/core/WrelaCore.lean",
            "import WrelaCore.Core.DataAndStreams\nimport WrelaTargets.Isa.Quantum\n",
        )
        expect_fail("core_imports_targets", root, ["--phase", "1"], "core_lean_imports")

    # 4. Unexpected build.rs in workspace crate
    with tempfile.TemporaryDirectory(prefix="tcb_selftest_buildrs_") as td:
        root = Path(td)
        _build_synthetic_phase0(root)
        _write_file(root, "crates/wrela-gate/build.rs", "fn main() {}\n")
        expect_fail("unexpected_build_rs", root, ["--phase", "0"], "forbid_build_rs")

    # 5. Forbidden Lean keywords: sorry, native_decide, custom axiom
    for kw, snippet in (
        ("sorry", "theorem cheat : True := by sorry\n"),
        ("native_decide", "theorem cheat : 1 = 1 := by native_decide\n"),
        ("axiom", "axiom evil : False\n"),
    ):
        with tempfile.TemporaryDirectory(prefix=f"tcb_selftest_{kw}_") as td:
            root = Path(td)
            _build_synthetic_phase0(root)
            _write_file(root, "Wrela/Semantics.lean", snippet)
            expect_fail(f"forbidden_lean_{kw}", root, ["--phase", "0"], "forbid_lean_keywords")

    # 6a. Missing unsafe_code = "forbid" in Tier 0
    with tempfile.TemporaryDirectory(prefix="tcb_selftest_nounsafe_attr_") as td:
        root = Path(td)
        _build_synthetic_phase0(root)
        _write_file(
            root,
            "Cargo.toml",
            '[workspace]\nresolver = "2"\nmembers = ["crates/wrela-spec", "crates/wrela-gate", "crates/wrela-cli"]\n\n'
            '[workspace.lints.rust]\nwarnings = "deny"\n',
        )
        _write_file(
            root,
            "crates/wrela-gate/Cargo.toml",
            '[package]\nname = "wrela-gate"\nversion = "0.1.0"\nedition = "2024"\n'
            '[dependencies]\nwrela-spec = { path = "../wrela-spec" }\n',
        )
        _write_file(root, "crates/wrela-gate/src/lib.rs", "pub fn gate() -> u64 { 1 }\n")
        expect_fail("missing_forbid_unsafe_tier0", root, ["--phase", "0"], "forbid_unsafe_rust")

    # 6b. Explicit unsafe block in Tier 0
    with tempfile.TemporaryDirectory(prefix="tcb_selftest_unsafe_blk_") as td:
        root = Path(td)
        _build_synthetic_phase0(root)
        _write_file(
            root,
            "crates/wrela-gate/src/lib.rs",
            "#![forbid(unsafe_code)]\npub fn gate() -> u64 { unsafe { 1 } }\n",
        )
        expect_fail("unsafe_block_in_tier0", root, ["--phase", "0"], "forbid_unsafe_rust")

    # 7. External crates.io dependency
    with tempfile.TemporaryDirectory(prefix="tcb_selftest_ext_") as td:
        root = Path(td)
        _build_synthetic_phase0(root)
        _write_file(
            root,
            "crates/wrela-gate/Cargo.toml",
            '[package]\nname = "wrela-gate"\nversion = "0.1.0"\nedition = "2024"\n'
            '[dependencies]\nserde = "1.0"\n[lints]\nworkspace = true\n',
        )
        expect_fail("external_crates_io_dep", root, ["--phase", "0"], "forbid_external_crates")

    # 8. Valid Phase 5 (--strict) fixture + private comparator check
    with tempfile.TemporaryDirectory(prefix="tcb_selftest_p5_") as td:
        root = Path(td)
        _build_synthetic_phase5(root)
        expect_pass("valid_phase5_strict_fixture", root, ["--strict"])
        _write_file(
            root,
            "tcb/wrela-admit/src/lib.rs",
            "#![forbid(unsafe_code)]\npub mod kernel_id;\npub mod comparator;\n",
        )
        expect_fail("pub_mod_comparator_phase5", root, ["--strict"], "comparator_private")

    if failures:
        print("\nSELF-TEST FAILURES:", file=sys.stderr)
        for msg in failures:
            print(f"  - {msg}", file=sys.stderr)
        return 1

    print("\nALL check_tcb_boundaries.py --self-test CHECKS PASSED!")
    return 0


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description="Enforce Wrela TCB trust-tier boundaries across migration phases 0..5."
    )
    p.add_argument(
        "--phase",
        type=int,
        choices=sorted(PHASE_RULES),
        default=None,
        help="Migration phase to enforce (0..5; defaults to 0 unless --strict is given).",
    )
    p.add_argument(
        "--strict",
        action="store_true",
        help="Alias for --phase 5 (full post-Wave-5 strict enforcement).",
    )
    p.add_argument(
        "--json",
        action="store_true",
        dest="as_json",
        help="Emit structured machine-readable JSON diagnostics.",
    )
    p.add_argument(
        "--self-test",
        action="store_true",
        help="Run synthetic fixture self-test suite verifying illegal edges fail.",
    )
    p.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Repository root directory (defaults to parent of scripts/).",
    )
    return p


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = build_parser().parse_args(argv)

    if args.self_test:
        return run_self_test()

    if args.strict and args.phase is not None and args.phase != 5:
        print("ERROR: --strict conflicts with --phase != 5", file=sys.stderr)
        return 2

    phase = 5 if args.strict else (args.phase if args.phase is not None else 0)
    report = check_repo(args.repo_root, phase=phase)

    if args.as_json:
        print(json.dumps(report, indent=2))
    else:
        status = "PASS" if report["ok"] else "FAIL"
        print(
            f"check_tcb_boundaries [{status}] phase={report['phase']} "
            f"total_kernel_id_loc={report['total_kernel_id_loc']} "
            f"(lean={report['lean_loc']}, rust={report['rust_loc']}) "
            f"violations={report['violation_count']}"
        )
        for v in report["violations"]:
            loc_str = f" ({v['path']})" if "path" in v else ""
            print(f"  FAIL [{v['rule']}]{loc_str}: {v['message']}", file=sys.stderr)

    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
