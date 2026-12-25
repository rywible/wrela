#!/usr/bin/env python3
"""Live QEMU `-machine virt` Bare-Metal RISC-V OS Boot & Formal Lean Proof Verifier.

Generates the Wrela v5+ bare-metal RV64IM+Priv kernel via `cas_seed/baremetal/gen_baremetal_os.py`,
boots it LIVE on `/usr/bin/qemu-system-riscv64 -machine virt -nographic -bios none` (testing
BOTH VirtIO MMIO v2 modern AND v1 legacy under real 4 KiB W^X Sv39 page tables!), and verifies:
  1. Exit code == 0 (clean SiFive Test Finisher 0x100000 <- 0x5555 shutdown),
  2. Exact NS16550A UART16550 serial output:
       WRELA-V5-OS-BOOT-OK
       WRELA-V5-SV39-OK
       WRELA-V5-VIRTIO-DMA-OK
  3. On-disk raw block image sector 0 holds the EXACT 512-byte pattern written via VirtIO DMA,
     with zero out-of-bounds writes past sector 0,
  4. By default (unless `--skip-lean` is passed):
     - Builds `Wrela.Isa.Rv64Priv`, `Wrela.Devices.Uart16550`, `Wrela.Devices.VirtioBlk`,
       and `Wrela.Devices.ITree` via `tools/run_guarded.sh lake build ...`,
     - Scans ALL core Lean modules and generated `BaremetalOsProof.lean` for ALL banned
       constructs (`sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`,
       `implemented_by`, `extern`, `opaque`, `Float`),
     - Elaborates `BaremetalOsProof.lean` via `tools/run_guarded.sh lake env lean` AND runs
       `#print axioms` on EVERY top-level theorem, enforcing strictly
       `axioms ⊆ {propext, Classical.choice, Quot.sound}`!
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Dict, List, Set, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "cas_seed" / "baremetal"))

import gen_baremetal_os as gen  # noqa: E402

QEMU_BIN = "/usr/bin/qemu-system-riscv64"

ALLOWED_AXIOMS: Set[str] = {"propext", "Classical.choice", "Quot.sound"}

BANNED_TOKENS: Tuple[str, ...] = (
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "bv_decide",
    "unsafe",
    "implemented_by",
    "extern",
    "opaque",
    "Float",
)

CORE_LEAN_MODULES: Tuple[str, ...] = (
    "Wrela.Isa.Rv64Priv",
    "Wrela.Devices.Uart16550",
    "Wrela.Devices.VirtioBlk",
    "Wrela.Devices.ITree",
)

CORE_LEAN_FILES: Tuple[Path, ...] = (
    REPO_ROOT / "Wrela" / "Isa" / "Rv64Priv.lean",
    REPO_ROOT / "Wrela" / "Devices" / "Uart16550.lean",
    REPO_ROOT / "Wrela" / "Devices" / "VirtioBlk.lean",
    REPO_ROOT / "Wrela" / "Devices" / "ITree.lean",
)


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip Lean line comments (`--`), nested block comments (`/- ... -/`),
    and string literals while preserving line structure for accurate banned-token scanning."""
    out: List[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        else:
            if ch == "/" and nxt == "-":
                block_depth = 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == '"':
                in_string = True
                out.append(" ")
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def scan_banned_constructs(lean_path: Path) -> None:
    """Fail immediately if ANY banned Lean construct appears in code of `lean_path`."""
    raw = lean_path.read_text(encoding="utf-8")
    code = strip_lean_comments_and_strings(raw)
    violations: List[str] = []
    for tok in BANNED_TOKENS:
        pattern = re.compile(rf"\b{re.escape(tok)}\b")
        for m in pattern.finditer(code):
            line_no = code.count("\n", 0, m.start()) + 1
            violations.append(f"{lean_path}:{line_no}: banned construct `{tok}`")
    if violations:
        raise RuntimeError(
            "Banned Lean constructs detected:\n  " + "\n  ".join(violations)
        )


def extract_top_level_theorems(lean_path: Path) -> List[str]:
    """Extract fully-qualified names of ALL non-private top-level `theorem`/`lemma` declarations."""
    code = strip_lean_comments_and_strings(lean_path.read_text(encoding="utf-8"))
    ns_stack: List[str] = []
    theorems: List[str] = []

    for line in code.splitlines():
        m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.']+)\s*$", line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r"^\s*end\s+([A-Za-z0-9_.']+)\s*$", line)
        if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
            ns_stack.pop()
            continue
        m_thm = re.match(r"^(?:@\[[^\]]*\]\s*)*(?:theorem|lemma)\s+([A-Za-z0-9_.']+)", line)
        if m_thm:
            short = m_thm.group(1)
            full = ".".join(ns_stack + [short]) if ns_stack else short
            theorems.append(full)

    if not theorems:
        raise RuntimeError(f"No top-level theorems found in {lean_path}!")
    return theorems


def run_qemu_boot(
    elf_path: Path,
    disk_path: Path,
    force_legacy: bool,
    timeout_s: float = 15.0,
) -> Tuple[int, str]:
    mode_label = "VirtIO-MMIO v1 (legacy)" if force_legacy else "VirtIO-MMIO v2 (modern)"
    disk_path.write_bytes(b"\x00" * 65536)

    cmd = [
        QEMU_BIN,
        "-machine", "virt",
        "-nographic",
        "-bios", "none",
        "-kernel", str(elf_path),
        "-drive", f"if=none,format=raw,file={disk_path},id=hd0",
        "-device", "virtio-blk-device,drive=hd0",
    ]
    if force_legacy:
        cmd.extend(["-global", "virtio-mmio.force-legacy=true"])

    print(f"\n=== Booting LIVE on {QEMU_BIN} [{mode_label}] ===")
    print("CMD:", " ".join(cmd))

    proc = subprocess.run(
        cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=timeout_s,
        check=False,
    )
    uart_text = proc.stdout.decode("utf-8", errors="replace").replace("\r\n", "\n")
    stderr_text = proc.stderr.decode("utf-8", errors="replace").strip()

    print(f"Exit code: {proc.returncode}")
    print("--- Captured Serial UART16550 Output ---")
    print(uart_text, end="" if uart_text.endswith("\n") else "\n")
    print("----------------------------------------")
    if stderr_text:
        print(f"QEMU stderr: {stderr_text}")

    if proc.returncode != 0:
        raise RuntimeError(f"[{mode_label}] QEMU exited with non-zero code {proc.returncode}")

    expected_uart = gen.MSG_FULL_TRACE
    if uart_text != expected_uart:
        raise RuntimeError(
            f"[{mode_label}] UART output mismatch!\n"
            f"Expected: {expected_uart!r}\n"
            f"Actual:   {uart_text!r}"
        )

    disk_bytes = disk_path.read_bytes()
    actual_sector0 = disk_bytes[:512]
    expected_sector0 = gen.build_sector0_pattern()
    if actual_sector0 != expected_sector0:
        raise RuntimeError(
            f"[{mode_label}] Disk sector 0 mismatch!\n"
            f"Expected sha256: {hashlib.sha256(expected_sector0).hexdigest()}\n"
            f"Actual sha256:   {hashlib.sha256(actual_sector0).hexdigest()}"
        )
    if any(b != 0 for b in disk_bytes[512:]):
        raise RuntimeError(f"[{mode_label}] Unexpected non-zero bytes past sector 0!")

    print(
        f"[{mode_label}] PASS: exit=0, UART exact ({len(uart_text)} bytes), "
        f"disk sector 0 verified (512/512 bytes, sha256={hashlib.sha256(actual_sector0).hexdigest()[:16]}..., "
        f"header={actual_sector0[:31].decode('ascii')!r})"
    )
    return proc.returncode, uart_text


def check_lean_stack_and_proof(lean_path: Path) -> None:
    print("\n=== Scanning Core Lean Modules & Generated Proof for Banned Constructs ===")
    for p in list(CORE_LEAN_FILES) + [lean_path]:
        scan_banned_constructs(p)
        print(f"  [CLEAN] {p}")

    print("\n=== Building Core Wrela Lean Modules via lake build ===")
    build_cmd = [
        "bash",
        str(REPO_ROOT / "tools" / "run_guarded.sh"),
        "lake", "build",
        *CORE_LEAN_MODULES,
    ]
    bproc = subprocess.run(
        build_cmd,
        cwd=str(REPO_ROOT),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    if bproc.returncode != 0:
        print(bproc.stdout.decode("utf-8", errors="replace"))
        print(bproc.stderr.decode("utf-8", errors="replace"), file=sys.stderr)
        raise RuntimeError(f"lake build failed (rc={bproc.returncode})")
    print("Core Lean modules built cleanly!")

    theorems = extract_top_level_theorems(lean_path)
    print(f"\n=== Elaborating & Auditing `#print axioms` on {len(theorems)} Top-Level Theorems ===")
    audit_path = lean_path.parent / "BaremetalOsProof_axiom_audit.lean"
    audit_src = (
        lean_path.read_text(encoding="utf-8")
        + "\n-- Auto-appended axiom audit checks\n"
        + "\n".join(f"#print axioms {thm}" for thm in theorems)
        + "\n"
    )
    audit_path.write_text(audit_src, encoding="utf-8")

    cmd = [
        "bash",
        str(REPO_ROOT / "tools" / "run_guarded.sh"),
        "lake", "env", "lean", str(audit_path),
    ]
    proc = subprocess.run(
        cmd,
        cwd=str(REPO_ROOT),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    stdout_text = proc.stdout.decode("utf-8", errors="replace")
    stderr_text = proc.stderr.decode("utf-8", errors="replace")
    if proc.returncode != 0:
        print(stdout_text)
        print(stderr_text, file=sys.stderr)
        raise RuntimeError(f"Lean elaboration / axiom audit failed for {lean_path} (rc={proc.returncode})")

    # Fail if Lean emitted any warnings (e.g. sorry, unused vars, deprecation)
    combined = stdout_text + "\n" + stderr_text
    if re.search(r"(?m)^warning:", combined):
        print(combined, file=sys.stderr)
        raise RuntimeError(f"Lean emitted warnings during elaboration of {lean_path}!")

    # Parse and verify `#print axioms` for EVERY single top-level theorem
    # (supports multi-line wrapped axiom lists emitted by Lean 4)
    observed: Dict[str, Set[str]] = {}
    for m_none in re.finditer(r"'([^']+)'\s+does not depend on any axioms", stdout_text):
        observed[m_none.group(1)] = set()
    for m_deps in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", stdout_text, re.DOTALL):
        axioms = {a.strip() for a in m_deps.group(2).split(",") if a.strip()}
        observed[m_deps.group(1)] = axioms

    for thm in theorems:
        if thm not in observed:
            print(stdout_text)
            raise RuntimeError(f"Missing `#print axioms` output for top-level theorem `{thm}`!")
        extra = observed[thm] - ALLOWED_AXIOMS
        if extra:
            raise RuntimeError(
                f"Theorem `{thm}` depends on forbidden axioms: {sorted(extra)} "
                f"(allowed: {sorted(ALLOWED_AXIOMS)})"
            )
        ax_list = ", ".join(sorted(observed[thm])) if observed[thm] else "none"
        print(f"  [AXIOM-CLEAN] {thm} ({ax_list})")

    print(
        f"All {len(theorems)} top-level theorems elaborated with 0 errors, 0 warnings, "
        f"and axioms ⊆ {sorted(ALLOWED_AXIOMS)}!"
    )


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Boot and verify Wrela v5+ bare-metal RV64 OS kernel on live qemu-system-riscv64."
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=None,
        help="Optional persistent output directory (defaults to temporary directory).",
    )
    parser.add_argument(
        "--check-lean",
        dest="check_lean",
        action="store_true",
        default=True,
        help="Build Lean modules, scan banned constructs, elaborate BaremetalOsProof.lean, "
             "and audit `#print axioms` (enabled by default).",
    )
    parser.add_argument(
        "--skip-lean",
        dest="check_lean",
        action="store_false",
        help="Skip Lean build, elaboration, and axiom audit checks (QEMU boot only).",
    )
    args = parser.parse_args()

    if not os.path.exists(QEMU_BIN):
        raise RuntimeError(f"Missing {QEMU_BIN}")

    if args.out_dir is not None:
        out_dir = args.out_dir
        out_dir.mkdir(parents=True, exist_ok=True)
        _run_all(out_dir, args.check_lean)
    else:
        with tempfile.TemporaryDirectory(prefix="wrela_baremetal_qemu_") as td:
            _run_all(Path(td), args.check_lean)

    print("\nALL LIVE QEMU BARE-METAL + FORMAL LEAN VERIFICATION CHECKS PASSED!")
    return 0


def _run_all(out_dir: Path, check_lean: bool) -> None:
    gen_cmd = [
        sys.executable,
        str(REPO_ROOT / "cas_seed" / "baremetal" / "gen_baremetal_os.py"),
        "--out-dir", str(out_dir),
    ]
    subprocess.run(gen_cmd, check=True)
    elf_path = out_dir / "wrela_v5_os.elf"
    lean_path = out_dir / "BaremetalOsProof.lean"

    # Boot & verify LIVE on VirtIO MMIO v2 (modern) with W^X 4 KiB Sv39
    run_qemu_boot(elf_path, out_dir / "disk_v2.img", force_legacy=False)
    # Boot & verify LIVE on VirtIO MMIO v1 (legacy) with W^X 4 KiB Sv39
    run_qemu_boot(elf_path, out_dir / "disk_v1.img", force_legacy=True)

    if check_lean:
        check_lean_stack_and_proof(lean_path)


if __name__ == "__main__":
    raise SystemExit(main())
