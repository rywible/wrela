#!/usr/bin/env python3
"""Mechanical TCB trust-tier boundary enforcer for Wrela.

Enforces structural, Cargo, Lake, Lean import, forbidden keyword, unsafe-code,
kernel-identity exclusion, formatting (`cargo fmt --check`), and informational
LOC telemetry in one strict declarative policy.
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
    r"//[^\n]*|/\*|(?<![A-Za-z0-9_])(?:[bc])?r(#*)\".*?\"\1|\"(?:\\.|[^\"\\])*\"|'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F_]+\}|.)|[^'\\\n])'",
    re.DOTALL,
)
_RUST_SCAN_RE = re.compile(
    r'(?<![A-Za-z0-9_])(?:[bc])?r(#*)".*?"\1'
    r'|"(?:\\.|[^"\\])*"'
    r"|'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F_]+\}|.)|[^'\\\n])'"
    r"|[{}()\[\];]",
    re.DOTALL,
)
_RUST_BLOCK_DELIM_RE = re.compile(r"/\*|\*/")
_NON_NEWLINE_RE = re.compile(r"[^\n]")
_WS_RE = re.compile(r"\s*")
_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
_STR_LIT_RE = re.compile(r'"(?:\\.|[^"\\])*"', re.DOTALL)
_CFG_ATTR_RE = re.compile(r"^#\s*\[\s*cfg\s*\((.*)\)\s*\]$", re.DOTALL)
_UNSAFE_KW_RE = re.compile(r"\bunsafe\b")
_FORBID_UNSAFE_ATTR_RE = re.compile(r"#!\s*\[\s*forbid\s*\(\s*unsafe_code\s*\)\s*\]")
_PUB_MOD_COMPARATOR_RE = re.compile(r"\bpub(?:\s*\([^)]*\))?\s+mod\s+comparator\b")

_CORE_KERNEL_ID_ENTRY_FNS = frozenset(
    {
        "compute_core_kernel_identity",
        "compute_kernel_identity",
        "core_kernel_identity_digest",
        "kernel_identity_digest",
    }
)
_RUNTIME_IDENTITY_FNS = frozenset(
    {
        "runtime_identity_digest",
        "compute_runtime_identity",
    }
)
_CORE_KERNEL_ID_ALWAYS_CONSTS = frozenset(
    {
        "FIXED_TCB_FILES",
        "CORE_TCB_FILES",
        "CORE_FIXED_TCB_FILES",
        "WORKSPACE_CRATES",
    }
)

_TIER_0A_CRATE_NAMES = frozenset({"wrela-admit"})
_TIER_1_CRATE_NAMES = frozenset({"wrela-serve-core"})
_TIER_2_CRATE_NAMES = frozenset(
    {"wrela-spec", "wrela-cli", "wrela-dst", "wrela-obs", "wrela-policy", "wrela-sidecars"}
)


@dataclasses.dataclass(frozen=True)
class BoundaryPolicy:
    label: str
    required_paths: Tuple[str, ...]
    forbidden_paths: Tuple[str, ...]
    forbidden_lean_basenames: Tuple[str, ...]
    forbid_build_rs: bool = True
    forbid_external_crates: bool = True
    forbid_lean_keywords: bool = True
    require_split_lakefile: bool = True
    forbid_core_import_prefixes: Tuple[str, ...] = ("WrelaTargets", "WrelaCI")
    forbid_data_streams_rv64_import: bool = True
    require_kernel_id_domain: str = "wrela.kernel_id"
    excluded_from_kernel_id_src_dirs: Tuple[str, ...] = (
        "runtime/wrela-serve-core/src",
        "tooling/wrela-cli/src",
        "tooling/wrela-spec/src",
    )
    excluded_from_kernel_id_crates: Tuple[str, ...] = (
        "wrela-serve-core",
        "wrela-cli",
        "wrela-spec",
    )
    require_admit_zero_deps: bool = True
    require_comparator_private: bool = True
    forbid_tier0_dep_on_spec: bool = True
    require_serve_core_isolated: bool = True
    require_cargo_fmt_check: bool = True


STRICT_POLICY = BoundaryPolicy(
    label="Canonical TCB trust-tier boundary policy",
    required_paths=(
        "verify.sh",
        "scripts/run_guarded.sh",
        "tooling/wrela-intent/wrela_intent_solver.py",
        "lakefile.toml",
        "lean/core/WrelaCore.lean",
        "lean/core/WrelaCore/Grammar.lean",
        "lean/core/WrelaCore/Core/Canonical.lean",
        "lean/core/WrelaCore/Core/ElaborationWitness.lean",
        "lean/core/WrelaCore/Core/ResidentDelta.lean",
        "lean/core/WrelaCore/TargetMachine.lean",
        "tcb/wrela-admit/Cargo.toml",
        "tcb/wrela-admit/src/canon_roundtrip.rs",
        "wrela/GRAMMAR.md",
        "wrela/defaults.wrela",
        "tooling/wrela-spec/Cargo.toml",
        "runtime/wrela-serve-core/Cargo.toml",
        "tooling/wrela-sidecars/Cargo.toml",
    ),
    forbidden_paths=(
        "tools",
        "Wrela.lean",
        "Wrela",
        "crates",
        "tcb/wrela-admit/src/lex_roundtrip.rs",
        "wrela/GRAMMAR_V4.md",
        "docs/MIGRATING_STDLIB_TO_PROOFLIB.md",
    ),
    forbidden_lean_basenames=("Rv64Zbb.lean", "Rv64V.lean"),
)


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


def _find_matching_delim(code: str, open_pos: int, open_ch: str, close_ch: str, end: int) -> int:
    depth = 1
    for m in _RUST_SCAN_RE.finditer(code, open_pos + 1, end):
        tok = m.group(0)
        if tok == open_ch:
            depth += 1
        elif tok == close_ch:
            depth -= 1
            if depth == 0:
                return m.end()
    return end


def _find_semi_depth0(code: str, start: int, end: int) -> int:
    brace = 0
    paren = 0
    bracket = 0
    for m in _RUST_SCAN_RE.finditer(code, start, end):
        tok = m.group(0)
        if tok == "{":
            brace += 1
        elif tok == "}":
            brace = max(0, brace - 1)
        elif tok == "(":
            paren += 1
        elif tok == ")":
            paren = max(0, paren - 1)
        elif tok == "[":
            bracket += 1
        elif tok == "]":
            bracket = max(0, bracket - 1)
        elif tok == ";" and brace == 0 and paren == 0 and bracket == 0:
            return m.end()
    return end


def _find_block_or_semi(code: str, start: int, end: int) -> Tuple[Optional[int], int]:
    paren = 0
    bracket = 0
    for m in _RUST_SCAN_RE.finditer(code, start, end):
        tok = m.group(0)
        if tok == "(":
            paren += 1
        elif tok == ")":
            paren = max(0, paren - 1)
        elif tok == "[":
            bracket += 1
        elif tok == "]":
            bracket = max(0, bracket - 1)
        elif paren == 0 and bracket == 0:
            if tok == "{":
                close_end = _find_matching_delim(code, m.start(), "{", "}", end)
                return m.start(), close_end
            if tok == ";":
                return None, m.end()
    return None, end


def _split_top_level_commas(expr: str) -> List[str]:
    parts: List[str] = []
    depth = 0
    start = 0
    for idx, ch in enumerate(expr):
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            parts.append(expr[start:idx].strip())
            start = idx + 1
    parts.append(expr[start:].strip())
    return parts


def _is_cfg_test_attr(attr_text: str) -> bool:
    m = _CFG_ATTR_RE.match(attr_text.strip())
    if not m:
        return False
    inner = m.group(1).strip()
    if inner == "test":
        return True
    if inner.startswith("all(") and inner.endswith(")"):
        return any(arg == "test" for arg in _split_top_level_commas(inner[4:-1]))
    return False


@dataclasses.dataclass(frozen=True)
class _RustItem:
    kind: str  # "fn", "const", "static", "mod", "impl", "other"
    name: str
    start: int
    end: int
    is_cfg_test: bool
    in_impl: bool = False


def _parse_rust_items(
    code: str, start: int = 0, end: Optional[int] = None, *, in_impl: bool = False
) -> List[_RustItem]:
    if end is None:
        end = len(code)
    items: List[_RustItem] = []
    pos = start

    while pos < end:
        pos = _WS_RE.match(code, pos, end).end()
        if pos >= end:
            break
        if code[pos] == ";":
            pos += 1
            continue

        item_start: Optional[int] = None
        is_cfg_test = False
        while pos < end and code[pos] == "#":
            cur = _WS_RE.match(code, pos + 1, end).end()
            is_inner = False
            if cur < end and code[cur] == "!":
                is_inner = True
                cur = _WS_RE.match(code, cur + 1, end).end()
            if cur < end and code[cur] == "[":
                attr_end = _find_matching_delim(code, cur, "[", "]", end)
                if not is_inner:
                    if item_start is None:
                        item_start = pos
                    if _is_cfg_test_attr(code[pos:attr_end]):
                        is_cfg_test = True
                else:
                    item_start = None
                    is_cfg_test = False
                pos = _WS_RE.match(code, attr_end, end).end()
            else:
                break

        if pos >= end:
            break
        if item_start is None:
            item_start = pos

        kw = ""
        cur = pos
        while cur < end:
            m_id = _IDENT_RE.match(code, cur, end)
            if not m_id:
                break
            word = m_id.group(0)
            nxt = _WS_RE.match(code, m_id.end(), end).end()
            if word == "pub":
                if nxt < end and code[nxt] == "(":
                    nxt = _find_matching_delim(code, nxt, "(", ")", end)
                    nxt = _WS_RE.match(code, nxt, end).end()
                cur = nxt
                continue
            if word in ("default", "unsafe", "async"):
                cur = nxt
                continue
            if word == "const":
                m_peek = _IDENT_RE.match(code, nxt, end)
                if m_peek and m_peek.group(0) in ("fn", "unsafe", "extern"):
                    cur = nxt
                    continue
                kw = "const"
                cur = nxt
                break
            if word == "extern":
                after_extern = nxt
                m_abi = _STR_LIT_RE.match(code, after_extern, end)
                if m_abi:
                    after_extern = _WS_RE.match(code, m_abi.end(), end).end()
                m_peek = _IDENT_RE.match(code, after_extern, end)
                if m_peek and m_peek.group(0) == "fn":
                    cur = after_extern
                    continue
                kw = "extern"
                cur = after_extern
                break
            kw = word
            cur = nxt
            break

        if kw in ("const", "static"):
            if kw == "static":
                m_mut = _IDENT_RE.match(code, cur, end)
                if m_mut and m_mut.group(0) == "mut":
                    cur = _WS_RE.match(code, m_mut.end(), end).end()
            m_name = _IDENT_RE.match(code, cur, end)
            name = m_name.group(0) if m_name else ""
            item_end = _find_semi_depth0(code, cur, end)
            items.append(
                _RustItem(
                    kind=kw,
                    name=name,
                    start=item_start,
                    end=item_end,
                    is_cfg_test=is_cfg_test,
                    in_impl=in_impl,
                )
            )
            pos = max(item_end, pos + 1)
        elif kw in ("use", "type"):
            item_end = _find_semi_depth0(code, cur, end)
            items.append(
                _RustItem(
                    kind="other",
                    name="",
                    start=item_start,
                    end=item_end,
                    is_cfg_test=is_cfg_test,
                    in_impl=in_impl,
                )
            )
            pos = max(item_end, pos + 1)
        elif kw == "fn":
            m_name = _IDENT_RE.match(code, cur, end)
            name = m_name.group(0) if m_name else ""
            _, item_end = _find_block_or_semi(code, cur, end)
            items.append(
                _RustItem(
                    kind="fn",
                    name=name,
                    start=item_start,
                    end=item_end,
                    is_cfg_test=is_cfg_test,
                    in_impl=in_impl,
                )
            )
            pos = max(item_end, pos + 1)
        elif kw == "mod":
            m_name = _IDENT_RE.match(code, cur, end)
            name = m_name.group(0) if m_name else ""
            brace_pos, item_end = _find_block_or_semi(code, cur, end)
            items.append(
                _RustItem(
                    kind="mod",
                    name=name,
                    start=item_start,
                    end=item_end,
                    is_cfg_test=is_cfg_test,
                    in_impl=in_impl,
                )
            )
            if brace_pos is not None and not is_cfg_test and item_end > brace_pos + 1:
                items.extend(_parse_rust_items(code, brace_pos + 1, item_end - 1, in_impl=False))
            pos = max(item_end, pos + 1)
        elif kw == "impl":
            brace_pos, item_end = _find_block_or_semi(code, cur, end)
            header = code[cur:brace_pos] if brace_pos is not None else code[cur:item_end]
            items.append(
                _RustItem(
                    kind="impl",
                    name=header.strip(),
                    start=item_start,
                    end=item_end,
                    is_cfg_test=is_cfg_test,
                    in_impl=in_impl,
                )
            )
            if brace_pos is not None and not is_cfg_test and item_end > brace_pos + 1:
                items.extend(_parse_rust_items(code, brace_pos + 1, item_end - 1, in_impl=True))
            pos = max(item_end, pos + 1)
        else:
            _, item_end = _find_block_or_semi(code, cur, end)
            items.append(
                _RustItem(
                    kind="other",
                    name="",
                    start=item_start,
                    end=item_end,
                    is_cfg_test=is_cfg_test,
                    in_impl=in_impl,
                )
            )
            pos = max(item_end, pos + 1)

    return items


def _blank_spans(code: str, spans: Sequence[Tuple[int, int]]) -> str:
    if not spans:
        return code
    merged: List[Tuple[int, int]] = []
    for s, e in sorted(spans):
        if s >= e:
            continue
        if merged and s <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(merged[-1][1], e))
        else:
            merged.append((s, e))
    out: List[str] = []
    cur = 0
    for s, e in merged:
        if s > cur:
            out.append(code[cur:s])
        out.append(_NON_NEWLINE_RE.sub(" ", code[s:e]))
        cur = e
    if cur < len(code):
        out.append(code[cur:])
    return "".join(out)


def _is_runtime_identity_fn(name: str) -> bool:
    return (
        name in _RUNTIME_IDENTITY_FNS
        or name.startswith("compute_runtime_identity")
        or name.startswith("runtime_identity_")
    )


def _is_exclusion_helper(kind: str, name: str) -> bool:
    if kind == "fn":
        return name.startswith("is_excluded")
    if kind in ("const", "static"):
        return name.startswith("EXCLUDED_")
    return False


def _extract_core_kernel_id_scope(kid_code: str) -> Tuple[str, List[str], List[str]]:
    """Return `(non_test_code, core_fn_texts, core_const_texts)` for `kernel_id.rs` checks."""
    items = _parse_rust_items(kid_code)
    test_spans = [(it.start, it.end) for it in items if it.is_cfg_test]
    non_test_code = _blank_spans(kid_code, test_spans)

    all_live_fns: Dict[str, List[str]] = {}
    free_live_fns: Dict[str, List[str]] = {}
    live_consts: Dict[str, List[str]] = {}

    for it in items:
        if it.is_cfg_test or not it.name:
            continue
        snippet = kid_code[it.start:it.end]
        if it.kind == "fn":
            all_live_fns.setdefault(it.name, []).append(snippet)
            if not it.in_impl:
                free_live_fns.setdefault(it.name, []).append(snippet)
        elif it.kind in ("const", "static"):
            if not it.in_impl or it.name in _CORE_KERNEL_ID_ALWAYS_CONSTS:
                live_consts.setdefault(it.name, []).append(snippet)

    has_core_entry = any(name in all_live_fns for name in _CORE_KERNEL_ID_ENTRY_FNS)
    if has_core_entry:
        core_fn_texts: List[str] = []
        core_const_texts: List[str] = []
        visited: Set[Tuple[str, str]] = set()
        worklist: List[Tuple[str, str, List[str]]] = []

        for name in sorted(_CORE_KERNEL_ID_ENTRY_FNS):
            if name in all_live_fns:
                visited.add(("fn", name))
                worklist.append(("fn", name, all_live_fns[name]))
        for name in sorted(_CORE_KERNEL_ID_ALWAYS_CONSTS):
            if name in live_consts:
                visited.add(("const", name))
                worklist.append(("const", name, live_consts[name]))

        while worklist:
            kind, _, texts = worklist.pop()
            if kind == "fn":
                core_fn_texts.extend(texts)
            else:
                core_const_texts.extend(texts)
            for txt in texts:
                no_str = strip_rust_comments(txt, strip_strings=True)
                for ident in _IDENT_RE.findall(no_str):
                    if (
                        ident in free_live_fns
                        and not _is_runtime_identity_fn(ident)
                        and not _is_exclusion_helper("fn", ident)
                        and ("fn", ident) not in visited
                    ):
                        visited.add(("fn", ident))
                        worklist.append(("fn", ident, free_live_fns[ident]))
                    if (
                        ident in live_consts
                        and not _is_exclusion_helper("const", ident)
                        and ("const", ident) not in visited
                    ):
                        visited.add(("const", ident))
                        worklist.append(("const", ident, live_consts[ident]))

        return non_test_code, core_fn_texts, core_const_texts

    fallback_exclude_spans = list(test_spans)
    for it in items:
        if it.is_cfg_test:
            continue
        if it.kind == "fn" and (
            _is_runtime_identity_fn(it.name) or _is_exclusion_helper("fn", it.name)
        ):
            fallback_exclude_spans.append((it.start, it.end))
        elif it.kind in ("const", "static") and _is_exclusion_helper("const", it.name):
            fallback_exclude_spans.append((it.start, it.end))
    fallback_code = _blank_spans(kid_code, fallback_exclude_spans)
    always_consts = [
        txt
        for name in sorted(_CORE_KERNEL_ID_ALWAYS_CONSTS)
        for txt in live_consts.get(name, ())
    ]
    return non_test_code, [fallback_code], always_consts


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


def _classify_package_tier(pkg: Dict[str, Any], repo_root: Path) -> str:
    name = pkg["name"]
    manifest_rel = Path(pkg["manifest_path"]).resolve().relative_to(repo_root).as_posix()
    if manifest_rel.startswith("tcb/") or name in _TIER_0A_CRATE_NAMES:
        return "tier_0a"
    if manifest_rel.startswith("runtime/") or name in _TIER_1_CRATE_NAMES:
        return "tier_1"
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
    p = repo_root / "tcb" / "wrela-admit" / "src" / "kernel_id.rs"
    return p if p.is_file() else None


def _compute_kernel_id_loc(repo_root: Path) -> Tuple[int, int, Dict[str, int]]:
    breakdown: Dict[str, int] = {}
    lean_core_dir = repo_root / "lean" / "core"
    lean_loc = 0
    if lean_core_dir.is_dir():
        core_loc = count_tree_lines(lean_core_dir, ".lean", repo_root=repo_root)
        breakdown["lean/core"] = core_loc
        lean_loc += core_loc

    admit_src = repo_root / "tcb" / "wrela-admit" / "src"
    rust_loc = 0
    if admit_src.is_dir():
        loc = count_tree_lines(admit_src, ".rs", repo_root=repo_root)
        breakdown["tcb/wrela-admit/src"] = loc
        rust_loc += loc

    return lean_loc, rust_loc, breakdown


def check_repo(
    repo_root: Path,
    *,
    policy: BoundaryPolicy = STRICT_POLICY,
    skip_fmt: bool = False,
) -> Dict[str, Any]:
    repo_root = repo_root.resolve()
    violations: List[Dict[str, Any]] = []
    checks: Dict[str, Any] = {}

    # 1. Required and forbidden paths
    for rel in policy.required_paths:
        if not (repo_root / rel).exists():
            _add_violation(violations, "required_path", f"missing required path '{rel}'", rel)

    for rel in policy.forbidden_paths:
        if (repo_root / rel).exists():
            _add_violation(violations, "forbidden_path", f"forbidden path '{rel}' must not exist", rel)

    if policy.forbidden_lean_basenames:
        lean_root = repo_root / "lean"
        if lean_root.is_dir():
            for p in sorted(lean_root.rglob("*.lean")):
                if p.name in policy.forbidden_lean_basenames:
                    rel = p.relative_to(repo_root).as_posix()
                    _add_violation(
                        violations,
                        "forbidden_duplicate_isa",
                        f"duplicate ISA module '{rel}' must be deleted",
                        rel,
                    )

    checks["paths_checked"] = len(policy.required_paths) + len(policy.forbidden_paths)

    # 2. Forbid build.rs across workspace crate trees
    if policy.forbid_build_rs:
        for tree in ("tcb", "runtime", "tooling"):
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
        tier_by_name = {p["name"]: _classify_package_tier(p, repo_root) for p in packages}

        for pkg in packages:
            pkg_name = pkg["name"]
            manifest_path = Path(pkg["manifest_path"]).resolve()
            manifest_rel = manifest_path.relative_to(repo_root).as_posix()
            pkg_dir = manifest_path.parent
            pkg_tier = tier_by_name[pkg_name]

            if policy.forbid_build_rs:
                for tgt in pkg.get("targets", []):
                    if "custom-build" in tgt.get("kind", []):
                        tgt_rel = Path(tgt["src_path"]).resolve().relative_to(repo_root).as_posix()
                        _add_violation(
                            violations,
                            "forbid_build_rs",
                            f"crate '{pkg_name}' declares forbidden custom-build target '{tgt_rel}'",
                            tgt_rel,
                        )

            for dep in pkg.get("dependencies", []):
                dep_name = dep["name"]
                dep_path = dep.get("path")
                dep_source = dep.get("source")
                dep_kind = dep.get("kind")

                if policy.forbid_external_crates:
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

                if policy.require_admit_zero_deps and pkg_name == "wrela-admit" and dep_kind in (None, "build"):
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
                    if policy.forbid_tier0_dep_on_spec and pkg_tier == "tier_0a" and dep_name == "wrela-spec":
                        _add_violation(
                            violations,
                            "tier0_no_spec_dep",
                            f"Tier 0A crate '{pkg_name}' must not depend on 'wrela-spec'",
                            manifest_rel,
                        )
                    if policy.require_serve_core_isolated and pkg_name == "wrela-serve-core" and dep_tier == "tier_2a":
                        _add_violation(
                            violations,
                            "serve_core_isolation",
                            f"Tier 1 crate 'wrela-serve-core' must not depend on Tier 2 crate '{dep_name}'",
                            manifest_rel,
                        )

            if pkg_tier in ("tier_0a", "tier_1"):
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

        cargo_lock = repo_root / "Cargo.lock"
        if policy.forbid_external_crates and cargo_lock.is_file():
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

        if policy.require_serve_core_isolated and "wrela-serve-core" not in pkg_by_name:
            _add_violation(
                violations,
                "serve_core_missing",
                "expected workspace package 'wrela-serve-core'",
                "runtime/wrela-serve-core/Cargo.toml",
            )

    checks["workspace_packages"] = pkg_count

    # 4. Private comparator in tcb/wrela-admit/src/lib.rs
    if policy.require_comparator_private:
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

    # 5. lakefile.toml split verification
    if policy.require_split_lakefile:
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

    # 6. Lean import boundaries
    if policy.forbid_core_import_prefixes:
        lean_core = repo_root / "lean" / "core"
        if lean_core.is_dir():
            for p in sorted(lean_core.rglob("*.lean")):
                rel = p.relative_to(repo_root).as_posix()
                code = audit_tcb_defs.strip_lean_comments(
                    p.read_text(encoding="utf-8"), strip_strings=True
                )
                for m in _LEAN_IMPORT_RE.finditer(code):
                    mod = m.group(1)
                    for bad_prefix in policy.forbid_core_import_prefixes:
                        if mod == bad_prefix or mod.startswith(f"{bad_prefix}."):
                            line_no = code.count("\n", 0, m.start()) + 1
                            _add_violation(
                                violations,
                                "core_lean_imports",
                                f"WrelaCore module '{rel}:{line_no}' illegally imports '{mod}'",
                                rel,
                            )

    if policy.forbid_data_streams_rv64_import:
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

    # 7. Forbidden Lean keywords across all trusted Lean files
    lean_files_scanned = 0
    if policy.forbid_lean_keywords:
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

    # 8. kernel_id.rs domain and crate-exclusion checks
    kernel_id_path = _locate_kernel_id_rs(repo_root)
    if kernel_id_path is None:
        _add_violation(
            violations,
            "kernel_id_missing",
            "could not locate tcb/wrela-admit/src/kernel_id.rs",
            "tcb/wrela-admit/src/kernel_id.rs",
        )
    else:
        kid_rel = kernel_id_path.relative_to(repo_root).as_posix()
        kid_code = strip_rust_comments(
            kernel_id_path.read_text(encoding="utf-8"), strip_strings=False
        )
        non_test_kid_code, core_fn_texts, core_const_texts = _extract_core_kernel_id_scope(
            kid_code
        )
        want_lit = f'"{policy.require_kernel_id_domain}"'
        if want_lit not in non_test_kid_code:
            _add_violation(
                violations,
                "kernel_id_domain",
                f"{kid_rel} must use domain tag {want_lit}",
                kid_rel,
            )
        for excl_src in policy.excluded_from_kernel_id_src_dirs:
            quoted_dir = f'"{excl_src}"'
            quoted_prefix = f'"{excl_src}/'
            in_core_fn = any(quoted_dir in txt for txt in core_fn_texts)
            in_core_const = any(
                quoted_dir in txt or quoted_prefix in txt for txt in core_const_texts
            )
            if in_core_fn or in_core_const:
                _add_violation(
                    violations,
                    "kernel_id_exclusion",
                    f"{kid_rel} must exclude '{excl_src}' from core_kernel_id",
                    kid_rel,
                )

    # 9. Informational LOC and definition telemetry
    lean_loc, rust_loc, loc_breakdown = _compute_kernel_id_loc(repo_root)
    total_kernel_id_loc = lean_loc + rust_loc
    checks["loc_breakdown"] = loc_breakdown

    if (repo_root / "lean" / "core").is_dir():
        core_audit = audit_tcb_defs.audit_repo(repo_root, tier="core")
        checks["core_lean_def_loc"] = core_audit["total_def_loc"]
        checks["core_lean_def_count"] = core_audit["total_defs"]

    admit_src = repo_root / "tcb" / "wrela-admit" / "src"
    if admit_src.is_dir():
        checks["tier0a_rust_loc"] = count_tree_lines(admit_src, ".rs", repo_root=repo_root)

    serve_core_src = repo_root / "runtime" / "wrela-serve-core" / "src"
    if serve_core_src.is_dir():
        checks["serve_core_rust_loc"] = count_tree_lines(serve_core_src, ".rs", repo_root=repo_root)

    # 10. Read-only `cargo fmt --all -- --check` enforcement
    if policy.require_cargo_fmt_check and not skip_fmt:
        cargo_toml = repo_root / "Cargo.toml"
        if cargo_toml.is_file():
            fmt_proc = subprocess.run(
                [
                    "cargo",
                    "fmt",
                    "--manifest-path",
                    str(cargo_toml),
                    "--all",
                    "--",
                    "--check",
                ],
                cwd=repo_root,
                capture_output=True,
                text=True,
                check=False,
            )
            checks["cargo_fmt_checked"] = True
            checks["cargo_fmt_ok"] = fmt_proc.returncode == 0
            if fmt_proc.returncode != 0:
                detail = (fmt_proc.stdout + "\n" + fmt_proc.stderr).strip()
                first_lines = " | ".join(
                    ln.strip() for ln in detail.splitlines() if ln.strip()
                )[:400]
                _add_violation(
                    violations,
                    "cargo_fmt",
                    f"`cargo fmt --all -- --check` failed (rc={fmt_proc.returncode}): {first_lines}",
                    "Cargo.toml",
                )

    return {
        "label": policy.label,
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


def _build_synthetic_workspace(root: Path) -> None:
    _write_file(root, "verify.sh", "#!/usr/bin/env bash\nexit 0\n")
    _write_file(root, "scripts/run_guarded.sh", "#!/usr/bin/env bash\nexit 0\n")
    _write_file(root, "tooling/wrela-intent/wrela_intent_solver.py", "#!/usr/bin/env python3\n")
    _write_file(root, "wrela/GRAMMAR.md", "# Canonical Grammar\n")
    _write_file(root, "wrela/defaults.wrela", "defaults {}\n")
    _write_file(
        root,
        "lakefile.toml",
        'name = "wrela"\nversion = "0.1.0"\n\n'
        '[[lean_lib]]\nname = "WrelaCore"\nsrcDir = "lean/core"\n\n'
        '[[lean_lib]]\nname = "WrelaTargets"\nsrcDir = "lean/targets"\n\n'
        '[[lean_lib]]\nname = "WrelaCI"\nsrcDir = "lean/ci"\n',
    )
    _write_file(root, "lean/core/WrelaCore.lean", "import WrelaCore.Grammar\n")
    _write_file(
        root,
        "lean/core/WrelaCore/Grammar.lean",
        "-- Comment mentioning sorry and axiom is allowed.\n"
        "/- Nested /- sorry -/ block comment is allowed. -/\n"
        "def canonOk : Nat := 1\n",
    )
    _write_file(root, "lean/core/WrelaCore/Core/Canonical.lean", "def canonSpec : Nat := 1\n")
    _write_file(
        root,
        "lean/core/WrelaCore/Core/ElaborationWitness.lean",
        "def elabOk : Nat := 1\n",
    )
    _write_file(
        root,
        "lean/core/WrelaCore/Core/ResidentDelta.lean",
        "def residentDeltaOk : Nat := 1\n",
    )
    _write_file(
        root,
        "lean/core/WrelaCore/TargetMachine.lean",
        "def targetMachineOk : Nat := 1\n",
    )
    _write_file(root, "lean/core/WrelaCore/Core/DataAndStreams.lean", "def streamOk : Nat := 1\n")
    _write_file(root, "lean/targets/WrelaTargets/Isa/Quantum.lean", "def qOk : Nat := 1\n")
    _write_file(root, "lean/ci/WrelaCI/All.lean", "import WrelaCore\n")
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
    _write_file(
        root,
        "tcb/wrela-admit/src/lib.rs",
        "#![forbid(unsafe_code)]\npub mod canon_roundtrip;\npub mod kernel_id;\n",
    )
    _write_file(
        root,
        "tcb/wrela-admit/src/canon_roundtrip.rs",
        "pub fn verify_roundtrip() -> bool {\n    true\n}\n",
    )
    _write_file(
        root,
        "tcb/wrela-admit/src/kernel_id.rs",
        'pub const KERNEL_ID_DOMAIN: &str = "wrela.kernel_id";\n'
        'pub const FIXED_TCB_FILES: &[&str] = &["Cargo.toml", "tcb/wrela-admit/Cargo.toml"];\n'
        "pub fn compute_core_kernel_identity() -> &'static [&'static str] {\n"
        '    &["lean/core", "tcb/wrela-admit/src"]\n'
        "}\n"
        "pub fn runtime_identity_digest() -> &'static str {\n"
        '    let _brace_str = "}";\n'
        "    let _brace_chr = '}';\n"
        '    let _brace_raw = r#"}"#;\n'
        '    "runtime/wrela-serve-core/src"\n'
        "}\n"
        "#[cfg(test)]\n"
        "mod tests {\n"
        "    #[test]\n"
        "    fn serve_is_excluded() {\n"
        '        let _ = "runtime/wrela-serve-core/src";\n'
        "    }\n"
        "}\n",
    )
    _write_file(
        root,
        "runtime/wrela-serve-core/Cargo.toml",
        '[package]\nname = "wrela-serve-core"\nversion = "0.1.0"\nedition = "2024"\n'
        '[dependencies]\nwrela-admit = { path = "../../tcb/wrela-admit" }\n[lints]\nworkspace = true\n',
    )
    _write_file(
        root,
        "runtime/wrela-serve-core/src/lib.rs",
        "#![forbid(unsafe_code)]\npub fn serve() {}\n",
    )
    _write_file(
        root,
        "tooling/wrela-spec/Cargo.toml",
        '[package]\nname = "wrela-spec"\nversion = "0.1.0"\nedition = "2024"\n[lints]\nworkspace = true\n',
    )
    _write_file(
        root,
        "tooling/wrela-spec/src/lib.rs",
        "#![forbid(unsafe_code)]\npub fn parse() {}\n",
    )
    _write_file(
        root,
        "tooling/wrela-sidecars/Cargo.toml",
        '[package]\nname = "wrela-sidecars"\nversion = "0.1.0"\nedition = "2024"\n[lints]\nworkspace = true\n',
    )
    _write_file(
        root,
        "tooling/wrela-sidecars/src/lib.rs",
        "#![forbid(unsafe_code)]\npub fn sidecar() {}\n",
    )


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

    def expect_fail(
        name: str,
        root: Path,
        args: Sequence[str],
        expected_rule: str,
        also_rules: Sequence[str] = (),
    ) -> None:
        rc, payload = _run_cli_on(root, args)
        rules = {v["rule"] for v in payload.get("violations", [])}
        wanted = (expected_rule, *also_rules)
        missing = [r for r in wanted if r not in rules]
        if rc == 0 or payload.get("ok") or missing:
            failures.append(
                f"{name}: expected rc!=0 with rules {list(wanted)}, got rc={rc} rules={sorted(rules)}"
            )
        else:
            print(f"  PASS [reject]  {name} (rc={rc}, rule={expected_rule})")

    # 1. Valid synthetic canonical workspace fixture
    with tempfile.TemporaryDirectory(prefix="tcb_selftest_ok_") as td:
        root = Path(td)
        _build_synthetic_workspace(root)
        expect_pass("valid_canonical_fixture", root, ["--strict"])

    # 2. Tier 0A crate depending on Tier 2A crate (wrela-spec)
    with tempfile.TemporaryDirectory(prefix="tcb_selftest_dep_") as td:
        root = Path(td)
        _build_synthetic_workspace(root)
        _write_file(
            root,
            "tcb/wrela-admit/Cargo.toml",
            '[package]\nname = "wrela-admit"\nversion = "0.1.0"\nedition = "2024"\n'
            '[dependencies]\nwrela-spec = { path = "../../tooling/wrela-spec" }\n[lints]\nworkspace = true\n',
        )
        expect_fail(
            "tier0_depends_on_spec",
            root,
            ["--strict"],
            "tier_dep_boundary",
            also_rules=("admit_zero_deps", "tier0_no_spec_dep"),
        )

    # 3. WrelaCore importing WrelaTargets
    with tempfile.TemporaryDirectory(prefix="tcb_selftest_imp_") as td:
        root = Path(td)
        _build_synthetic_workspace(root)
        _write_file(
            root,
            "lean/core/WrelaCore.lean",
            "import WrelaCore.Grammar\nimport WrelaTargets.Isa.Quantum\n",
        )
        expect_fail("core_imports_targets", root, ["--strict"], "core_lean_imports")

    # 4. Unexpected build.rs in workspace crate
    with tempfile.TemporaryDirectory(prefix="tcb_selftest_buildrs_") as td:
        root = Path(td)
        _build_synthetic_workspace(root)
        _write_file(root, "tcb/wrela-admit/build.rs", "fn main() {}\n")
        expect_fail("unexpected_build_rs", root, ["--strict"], "forbid_build_rs")

    # 5. Forbidden Lean keywords: sorry, native_decide, custom axiom
    for kw, snippet in (
        ("sorry", "theorem cheat : True := by sorry\n"),
        ("native_decide", "theorem cheat : 1 = 1 := by native_decide\n"),
        ("axiom", "axiom evil : False\n"),
    ):
        with tempfile.TemporaryDirectory(prefix=f"tcb_selftest_{kw}_") as td:
            root = Path(td)
            _build_synthetic_workspace(root)
            _write_file(root, "lean/core/WrelaCore/Grammar.lean", snippet)
            expect_fail(f"forbidden_lean_{kw}", root, ["--strict"], "forbid_lean_keywords")

    # 6a. Missing unsafe_code = "forbid" in Tier 0A
    with tempfile.TemporaryDirectory(prefix="tcb_selftest_nounsafe_attr_") as td:
        root = Path(td)
        _build_synthetic_workspace(root)
        _write_file(
            root,
            "Cargo.toml",
            '[workspace]\nresolver = "2"\nmembers = [\n'
            '  "tcb/wrela-admit",\n'
            '  "runtime/wrela-serve-core",\n'
            '  "tooling/wrela-spec",\n'
            '  "tooling/wrela-sidecars",\n'
            ']\n\n[workspace.lints.rust]\nwarnings = "deny"\n',
        )
        _write_file(
            root,
            "tcb/wrela-admit/Cargo.toml",
            '[package]\nname = "wrela-admit"\nversion = "0.1.0"\nedition = "2024"\n',
        )
        _write_file(
            root,
            "tcb/wrela-admit/src/lib.rs",
            "pub mod canon_roundtrip;\npub mod kernel_id;\n",
        )
        expect_fail("missing_forbid_unsafe_tier0", root, ["--strict"], "forbid_unsafe_rust")

    # 6b. Explicit unsafe block in Tier 0A
    with tempfile.TemporaryDirectory(prefix="tcb_selftest_unsafe_blk_") as td:
        root = Path(td)
        _build_synthetic_workspace(root)
        _write_file(
            root,
            "tcb/wrela-admit/src/canon_roundtrip.rs",
            "pub fn verify_roundtrip() -> bool {\n    unsafe { true }\n}\n",
        )
        expect_fail("unsafe_block_in_tier0", root, ["--strict"], "forbid_unsafe_rust")

    # 7. External crates.io dependency
    with tempfile.TemporaryDirectory(prefix="tcb_selftest_ext_") as td:
        root = Path(td)
        _build_synthetic_workspace(root)
        _write_file(
            root,
            "tooling/wrela-spec/Cargo.toml",
            '[package]\nname = "wrela-spec"\nversion = "0.1.0"\nedition = "2024"\n'
            '[dependencies]\nserde = "1.0"\n[lints]\nworkspace = true\n',
        )
        expect_fail("external_crates_io_dep", root, ["--strict"], "forbid_external_crates")

    # 8. Tier 1 serve-core isolation, kernel_id exclusion & domain, private comparator, forbidden legacy files
    with tempfile.TemporaryDirectory(prefix="tcb_selftest_strict_") as td:
        root = Path(td)
        _build_synthetic_workspace(root)
        _write_file(
            root,
            "runtime/wrela-serve-core/Cargo.toml",
            '[package]\nname = "wrela-serve-core"\nversion = "0.1.0"\nedition = "2024"\n'
            '[dependencies]\nwrela-admit = { path = "../../tcb/wrela-admit" }\n'
            'wrela-spec = { path = "../../tooling/wrela-spec" }\n[lints]\nworkspace = true\n',
        )
        expect_fail(
            "serve_core_depends_on_spec",
            root,
            ["--strict"],
            "tier_dep_boundary",
            also_rules=("serve_core_isolation",),
        )
        _write_file(
            root,
            "runtime/wrela-serve-core/Cargo.toml",
            '[package]\nname = "wrela-serve-core"\nversion = "0.1.0"\nedition = "2024"\n'
            '[dependencies]\nwrela-admit = { path = "../../tcb/wrela-admit" }\n[lints]\nworkspace = true\n',
        )
        _write_file(
            root,
            "tcb/wrela-admit/src/kernel_id.rs",
            'pub const KERNEL_ID_DOMAIN: &str = "wrela.kernel_id";\n'
            "pub fn compute_core_kernel_identity() -> &'static [&'static str] {\n"
            '    &["lean/core", "tcb/wrela-admit/src", "runtime/wrela-serve-core/src"]\n'
            "}\n",
        )
        expect_fail(
            "core_kernel_id_hashes_serve_core", root, ["--strict"], "kernel_id_exclusion"
        )
        _write_file(
            root,
            "tcb/wrela-admit/src/kernel_id.rs",
            'pub const KERNEL_ID_DOMAIN: &str = "wrela.kernel_id.legacy";\n'
            "pub fn compute_core_kernel_identity() -> &'static [&'static str] {\n"
            '    &["lean/core", "tcb/wrela-admit/src"]\n'
            "}\n",
        )
        expect_fail("wrong_kernel_id_domain", root, ["--strict"], "kernel_id_domain")
        _write_file(
            root,
            "tcb/wrela-admit/src/kernel_id.rs",
            'pub const KERNEL_ID_DOMAIN: &str = "wrela.kernel_id";\n'
            "pub fn compute_core_kernel_identity() -> &'static [&'static str] {\n"
            '    &["lean/core", "tcb/wrela-admit/src"]\n'
            "}\n",
        )
        _write_file(
            root,
            "tcb/wrela-admit/src/lib.rs",
            "#![forbid(unsafe_code)]\npub mod canon_roundtrip;\npub mod comparator;\npub mod kernel_id;\n",
        )
        expect_fail("pub_mod_comparator", root, ["--strict"], "comparator_private")
        _write_file(
            root,
            "tcb/wrela-admit/src/lib.rs",
            "#![forbid(unsafe_code)]\npub mod canon_roundtrip;\npub mod kernel_id;\n",
        )
        _write_file(root, "tcb/wrela-admit/src/lex_roundtrip.rs", "pub fn legacy() {}\n")
        expect_fail("forbidden_legacy_lex_roundtrip", root, ["--strict"], "forbidden_path")

    # 9. Read-only `cargo fmt --all -- --check` rejects unformatted Rust without mutating it
    with tempfile.TemporaryDirectory(prefix="tcb_selftest_fmt_") as td:
        root = Path(td)
        _build_synthetic_workspace(root)
        unformatted = "#![forbid(unsafe_code)]\npub fn   serve(   )   {   }\n"
        serve_lib = root / "runtime" / "wrela-serve-core" / "src" / "lib.rs"
        serve_lib.write_text(unformatted, encoding="utf-8")
        expect_fail("unformatted_rust_readonly", root, ["--strict"], "cargo_fmt")
        after = serve_lib.read_text(encoding="utf-8")
        if after != unformatted:
            failures.append(
                f"unformatted_rust_readonly: read-only check mutated {serve_lib}!"
            )
        else:
            print("  PASS [readonly] unformatted_rust_not_mutated")

    if failures:
        print("\nSELF-TEST FAILURES:", file=sys.stderr)
        for msg in failures:
            print(f"  - {msg}", file=sys.stderr)
        return 1

    print("\nALL check_tcb_boundaries.py --self-test CHECKS PASSED!")
    return 0


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description="Enforce Wrela TCB trust-tier boundaries."
    )
    p.add_argument(
        "--strict",
        action="store_true",
        help="Enforce full strict TCB trust-tier boundaries (default behavior).",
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
        "--skip-fmt",
        action="store_true",
        help="Skip `cargo fmt --all -- --check` (internal optimization when caller just ran cargo fmt --check).",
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

    report = check_repo(args.repo_root, skip_fmt=args.skip_fmt)

    if args.as_json:
        print(json.dumps(report, indent=2))
    else:
        status = "PASS" if report["ok"] else "FAIL"
        print(
            f"check_tcb_boundaries [{status}] "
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
