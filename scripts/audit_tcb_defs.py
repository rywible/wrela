#!/usr/bin/env python3
"""Deterministic Lean 4 TCB definition and signature auditor for Wrela.

Auto-detects pre-split (`Wrela/` excluding `Wrela/Isa/DiffRunner.lean`) vs
post-split (`lean/core/` and `lean/targets/`), accurately strips nested Lean
block comments (`/- ... -/`) and line comments (`-- ...`), and extracts every
top-level `def`, `structure`, `inductive`, `abbrev`, `opaque`, `axiom`, and
`theorem` declaration into deterministic sorted JSON.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

sys.dont_write_bytecode = True

PRE_SPLIT_CORE_FILES = frozenset(
    {
        "Wrela/Isa/Rv64.lean",
        "Wrela/Semantics.lean",
        "Wrela/Constitution/Defaults.lean",
        "Wrela/Constitution/Bridge.lean",
        "Wrela/Core/DataAndStreams.lean",
        "Wrela/Core/RelationsAndOwnership.lean",
        "Wrela/Core/HyperProbReflect.lean",
        "Wrela/Constitution/Lift.lean",
        "Wrela/Constitution/SpecBridge.lean",
        "Wrela/Constitution/V3Semantics.lean",
    }
)

PRE_SPLIT_EXCLUDED = frozenset({"Wrela/Isa/DiffRunner.lean"})

NON_THEOREM_KINDS = frozenset(
    {"def", "structure", "inductive", "abbrev", "opaque", "axiom"}
)

_LEAN_LEX_RE = re.compile(
    r"/-|--[^\n]*|(?<![A-Za-z0-9_'])'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^'\\\n])'|\"(?:\\.|[^\"\\])*\""
)
_BLOCK_DELIM_RE = re.compile(r"/-|-/")
_NON_NEWLINE_RE = re.compile(r"[^\n]")

_DECL_RE = re.compile(
    r"^(?P<indent> {0,2})"
    r"(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|scoped|local|partial|unsafe|nonrec)\s+)*"
    r"(?P<kind>def|structure|inductive|abbrev|opaque|axiom|theorem|lemma)\s+"
    r"(?P<name>[A-Za-z_][A-Za-z0-9_.']*)"
)

_NS_RE = re.compile(r"^namespace\s+([A-Za-z_][A-Za-z0-9_.']*)\s*$")
_SECTION_RE = re.compile(r"^section(?:\s+([A-Za-z_][A-Za-z0-9_.']*))?\s*$")
_MUTUAL_RE = re.compile(r"^mutual\s*$")
_END_RE = re.compile(r"^end(?:\s+([A-Za-z_][A-Za-z0-9_.']*))?\s*$")

_TRAILING_BOUNDARY_PREFIXES = (
    "end ",
    "namespace ",
    "section",
    "mutual",
    "open ",
    "set_option ",
    "attribute ",
    "variable ",
    "universe ",
    "import ",
    "export ",
    "notation",
    "macro",
    "syntax",
    "infix",
    "prefix",
    "postfix",
    "instance",
    "class ",
    "deriving ",
    "#",
)


def strip_lean_comments(src: str, *, strip_strings: bool = False) -> str:
    """Strip nested Lean block comments (`/- ... -/`) and line comments (`-- ...`).

    Preserves exact line numbers (`\n` characters are never removed). When
    `strip_strings=True`, also blanks string and char literals for keyword scans.
    """
    out: List[str] = []
    pos = 0
    n = len(src)

    while pos < n:
        m = _LEAN_LEX_RE.search(src, pos)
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
                cm = _BLOCK_DELIM_RE.search(src, cur)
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
        elif strip_strings and (tok.startswith('"') or tok.startswith("'")):
            out.append(_NON_NEWLINE_RE.sub(" ", tok))
            pos = end
        else:
            out.append(tok)
            pos = end

    return "".join(out)


def _find_top_level_assign(line: str, depth: int) -> Tuple[Optional[int], int]:
    """Find first top-level (bracket-depth 0) `:=` in a comment-stripped Lean line."""
    i = 0
    n = len(line)
    in_str = False
    while i < n:
        ch = line[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch in "({[⟨":
            depth += 1
        elif ch in ")}]⟩":
            if depth > 0:
                depth -= 1
        elif depth == 0 and ch == ":" and i + 1 < n and line[i + 1] == "=":
            return i, depth
        i += 1
    return None, depth


def _extract_signature_lines(block_lines: Sequence[str], kind: str) -> List[str]:
    """Extract normalized non-empty signature lines from a declaration block."""
    sig_lines: List[str] = []
    depth = 0

    for idx, raw_line in enumerate(block_lines):
        if not raw_line.strip():
            continue
        assign_pos, depth = _find_top_level_assign(raw_line, depth)
        if assign_pos is not None:
            head = raw_line[:assign_pos].rstrip()
            if head.strip():
                sig_lines.append(head)
            break

        stripped_r = raw_line.rstrip()
        sig_lines.append(stripped_r)

        if depth == 0 and re.search(r"\bwhere\s*$", stripped_r):
            break

        if depth == 0 and kind in ("def", "abbrev", "theorem"):
            # Pattern-matching declaration without `:=`: next non-empty line starts with `|`
            for nxt in block_lines[idx + 1 :]:
                ns = nxt.lstrip()
                if not ns:
                    continue
                if ns.startswith("|"):
                    return sig_lines
                break

    return sig_lines


def _apply_scope_line(scope_stack: List[Tuple[str, Optional[str]]], stripped: str) -> bool:
    """Update namespace/section/mutual stack for a top-level scope directive."""
    m = _NS_RE.match(stripped)
    if m:
        for seg in m.group(1).split("."):
            scope_stack.append(("namespace", seg))
        return True

    m = _SECTION_RE.match(stripped)
    if m:
        scope_stack.append(("section", m.group(1)))
        return True

    if _MUTUAL_RE.match(stripped):
        scope_stack.append(("mutual", None))
        return True

    m = _END_RE.match(stripped)
    if m:
        target = m.group(1)
        if not target:
            if scope_stack:
                scope_stack.pop()
            return True
        segs = target.split(".")
        for seg in reversed(segs):
            if scope_stack and scope_stack[-1][1] == seg:
                scope_stack.pop()
            else:
                break
        return True

    return False


def _qualify_name(scope_stack: Sequence[Tuple[str, Optional[str]]], raw_name: str) -> str:
    if raw_name.startswith("_root_."):
        return raw_name[len("_root_.") :]
    ns_parts = [name for kind, name in scope_stack if kind == "namespace" and name]
    if not ns_parts:
        return raw_name
    return ".".join([*ns_parts, raw_name])


def _is_boundary_line(line: str) -> bool:
    if not line or line[0].isspace():
        return False
    s = line.strip()
    if s in ("end", "section", "mutual"):
        return True
    return s.startswith(_TRAILING_BOUNDARY_PREFIXES)


def audit_lean_file(lean_path: Path, rel_path: str) -> List[Dict[str, Any]]:
    """Extract all top-level Lean declarations from a single file."""
    raw = lean_path.read_text(encoding="utf-8")
    code = strip_lean_comments(raw, strip_strings=False)
    lines = code.splitlines()

    scope_stack: List[Tuple[str, Optional[str]]] = []
    decls: List[Tuple[int, str, str]] = []

    for idx, line in enumerate(lines):
        if line and not line[0].isspace():
            stripped = line.strip()
            if _apply_scope_line(scope_stack, stripped):
                continue

        m = _DECL_RE.match(line)
        if not m:
            continue
        indent = m.group("indent")
        in_mutual = any(kind == "mutual" for kind, _ in scope_stack)
        if indent and not in_mutual:
            continue

        kind = m.group("kind")
        if kind == "lemma":
            kind = "theorem"
        full_name = _qualify_name(scope_stack, m.group("name"))
        decls.append((idx, kind, full_name))

    entries: List[Dict[str, Any]] = []
    for pos, (start_idx, kind, full_name) in enumerate(decls):
        end_idx = decls[pos + 1][0] if pos + 1 < len(decls) else len(lines)
        # Stop before any top-level scope/directive boundary following this declaration.
        for scan in range(start_idx + 1, end_idx):
            if _is_boundary_line(lines[scan]):
                end_idx = scan
                break

        raw_block = lines[start_idx:end_idx]
        non_empty_block = [ln.rstrip() for ln in raw_block if ln.strip()]
        sig_lines = _extract_signature_lines(raw_block, kind)
        if not sig_lines and non_empty_block:
            sig_lines = [non_empty_block[0]]

        signature_text = "\n".join(sig_lines)
        sig_sha = hashlib.sha256(signature_text.encode("utf-8")).hexdigest()

        body_sha: Optional[str] = None
        if kind in NON_THEOREM_KINDS:
            body_text = "\n".join(non_empty_block)
            body_sha = hashlib.sha256(body_text.encode("utf-8")).hexdigest()

        entries.append(
            {
                "name": full_name,
                "kind": kind,
                "file": rel_path,
                "start_line": start_idx + 1,
                "def_loc": len(sig_lines),
                "body_loc": len(non_empty_block),
                "signature_text": signature_text,
                "sha256_of_signature": sig_sha,
                "sha256_of_body": body_sha,
            }
        )

    return entries


def discover_lean_files(repo_root: Path, tier: str = "all") -> Tuple[str, List[Tuple[Path, str]]]:
    """Auto-detect pre-split vs post-split layout and return sorted `(abs_path, rel_path)` pairs."""
    core_dir = repo_root / "lean" / "core"
    targets_dir = repo_root / "lean" / "targets"
    mono_dir = repo_root / "Wrela"

    if core_dir.is_dir():
        layout = "split"
        found: List[Tuple[Path, str]] = []
        if tier in ("all", "core"):
            for p in sorted(core_dir.rglob("*.lean")):
                found.append((p, p.relative_to(repo_root).as_posix()))
        if tier in ("all", "targets") and targets_dir.is_dir():
            for p in sorted(targets_dir.rglob("*.lean")):
                found.append((p, p.relative_to(repo_root).as_posix()))
        found.sort(key=lambda pair: pair[1])
        return layout, found

    if mono_dir.is_dir():
        layout = "monolithic"
        found = []
        for p in sorted(mono_dir.rglob("*.lean")):
            rel = p.relative_to(repo_root).as_posix()
            if rel in PRE_SPLIT_EXCLUDED:
                continue
            if tier == "core" and rel not in PRE_SPLIT_CORE_FILES:
                continue
            if tier == "targets" and (rel in PRE_SPLIT_CORE_FILES or rel == "Wrela/All.lean"):
                continue
            found.append((p, rel))
        found.sort(key=lambda pair: pair[1])
        return layout, found

    return "unknown", []


def audit_repo(repo_root: Path, tier: str = "all") -> Dict[str, Any]:
    """Run deterministic definition and signature audit across the repository."""
    layout, files = discover_lean_files(repo_root, tier=tier)
    entries: List[Dict[str, Any]] = []
    for abs_path, rel_path in files:
        entries.extend(audit_lean_file(abs_path, rel_path))

    entries.sort(key=lambda e: (e["file"], e["start_line"], e["name"]))

    counts_by_kind: Dict[str, int] = {}
    for ent in entries:
        k = ent["kind"]
        counts_by_kind[k] = counts_by_kind.get(k, 0) + 1

    return {
        "layout": layout,
        "tier": tier,
        "files_scanned": len(files),
        "files": [rel for _, rel in files],
        "total_defs": len(entries),
        "total_def_loc": sum(e["def_loc"] for e in entries),
        "counts_by_kind": dict(sorted(counts_by_kind.items())),
        "entries": entries,
    }


def diff_audits(old_report: Dict[str, Any], new_report: Dict[str, Any]) -> Dict[str, Any]:
    """Compare two `audit_tcb_defs.py --json` reports deterministically."""

    def _index(report: Dict[str, Any]) -> Dict[Tuple[str, str], Dict[str, Any]]:
        out: Dict[Tuple[str, str], Dict[str, Any]] = {}
        for ent in report.get("entries", []):
            key = (ent["file"], ent["name"])
            out[key] = ent
        return out

    old_map = _index(old_report)
    new_map = _index(new_report)
    all_keys = sorted(set(old_map) | set(new_map))

    added: List[Dict[str, Any]] = []
    removed: List[Dict[str, Any]] = []
    signature_changed: List[Dict[str, Any]] = []
    body_changed: List[Dict[str, Any]] = []

    for key in all_keys:
        old_e = old_map.get(key)
        new_e = new_map.get(key)
        if old_e is None and new_e is not None:
            added.append(new_e)
        elif new_e is None and old_e is not None:
            removed.append(old_e)
        elif old_e is not None and new_e is not None:
            if (
                old_e.get("kind") != new_e.get("kind")
                or old_e.get("sha256_of_signature") != new_e.get("sha256_of_signature")
            ):
                signature_changed.append(
                    {
                        "file": key[0],
                        "name": key[1],
                        "old_kind": old_e.get("kind"),
                        "new_kind": new_e.get("kind"),
                        "old_start_line": old_e.get("start_line"),
                        "new_start_line": new_e.get("start_line"),
                        "old_signature": old_e.get("signature_text"),
                        "new_signature": new_e.get("signature_text"),
                        "old_sha256": old_e.get("sha256_of_signature"),
                        "new_sha256": new_e.get("sha256_of_signature"),
                    }
                )
            elif (
                old_e.get("sha256_of_body") is not None
                and old_e.get("sha256_of_body") != new_e.get("sha256_of_body")
            ):
                body_changed.append(
                    {
                        "file": key[0],
                        "name": key[1],
                        "kind": new_e.get("kind"),
                        "start_line": new_e.get("start_line"),
                        "old_body_loc": old_e.get("body_loc"),
                        "new_body_loc": new_e.get("body_loc"),
                        "old_sha256_of_body": old_e.get("sha256_of_body"),
                        "new_sha256_of_body": new_e.get("sha256_of_body"),
                    }
                )

    return {
        "old_files_scanned": old_report.get("files_scanned", 0),
        "new_files_scanned": new_report.get("files_scanned", 0),
        "old_total_defs": old_report.get("total_defs", 0),
        "new_total_defs": new_report.get("total_defs", 0),
        "old_total_def_loc": old_report.get("total_def_loc", 0),
        "new_total_def_loc": new_report.get("total_def_loc", 0),
        "delta_def_loc": new_report.get("total_def_loc", 0)
        - old_report.get("total_def_loc", 0),
        "added_count": len(added),
        "removed_count": len(removed),
        "signature_changed_count": len(signature_changed),
        "body_changed_count": len(body_changed),
        "added": added,
        "removed": removed,
        "signature_changed": signature_changed,
        "body_changed": body_changed,
    }


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description="Deterministic Lean 4 TCB definition and signature auditor."
    )
    p.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Repository root directory (defaults to parent of scripts/).",
    )
    p.add_argument(
        "--tier",
        choices=("all", "core", "targets"),
        default="all",
        help="Tier subset to audit (default: all).",
    )
    p.add_argument(
        "--json",
        action="store_true",
        dest="as_json",
        help="Emit deterministic structured JSON to stdout.",
    )
    p.add_argument(
        "--diff",
        nargs=2,
        metavar=("OLD_JSON", "NEW_JSON"),
        help="Diff two previously generated --json audit reports.",
    )
    return p


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = build_parser().parse_args(argv)

    if args.diff:
        old_path, new_path = Path(args.diff[0]), Path(args.diff[1])
        old_data = json.loads(old_path.read_text(encoding="utf-8"))
        new_data = json.loads(new_path.read_text(encoding="utf-8"))
        delta = diff_audits(old_data, new_data)
        if args.as_json:
            print(json.dumps(delta, indent=2))
        else:
            print(
                f"TCB def diff: +{delta['added_count']} added, "
                f"-{delta['removed_count']} removed, "
                f"~{delta['signature_changed_count']} signature_changed, "
                f"~{delta['body_changed_count']} body_changed "
                f"(def_loc delta={delta['delta_def_loc']:+d})"
            )
            for item in delta["signature_changed"]:
                print(f"  SIG  {item['file']}:{item['new_start_line']} {item['name']}")
            for item in delta["body_changed"]:
                print(f"  BODY {item['file']}:{item['start_line']} {item['name']}")
            for item in delta["added"]:
                print(f"  ADD  {item['file']}:{item['start_line']} {item['kind']} {item['name']}")
            for item in delta["removed"]:
                print(f"  DEL  {item['file']}:{item['start_line']} {item['kind']} {item['name']}")
        return 0

    report = audit_repo(args.repo_root.resolve(), tier=args.tier)
    if args.as_json:
        print(json.dumps(report, indent=2))
    else:
        print(
            f"audit_tcb_defs: layout={report['layout']} tier={report['tier']} "
            f"files={report['files_scanned']} total_defs={report['total_defs']} "
            f"total_def_loc={report['total_def_loc']} kinds={report['counts_by_kind']}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
