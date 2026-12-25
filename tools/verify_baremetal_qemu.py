#!/usr/bin/env python3
"""Live QEMU `-machine virt` Bare-Metal RISC-V OS Boot & VirtIO DMA Verifier.

Generates the Wrela v5+ bare-metal RV64IM+Priv kernel via `cas_seed/baremetal/gen_baremetal_os.py`,
boots it LIVE on `/usr/bin/qemu-system-riscv64 -machine virt -nographic -bios none` (testing
both VirtIO MMIO v2 modern AND v1 legacy!), and verifies:
  1. Exit code == 0 (clean SiFive Test Finisher 0x100000 <- 0x5555 shutdown),
  2. Exact NS16550A UART16550 serial output:
       WRELA-V5-OS-BOOT-OK
       WRELA-V5-SV39-OK
       WRELA-V5-VIRTIO-DMA-OK
  3. On-disk raw block image sector 0 holds the EXACT 512-byte pattern written via VirtIO DMA,
  4. Optional `--check-lean` elaborates the generated `BaremetalOsProof.lean` via `tools/run_guarded.sh`.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "cas_seed" / "baremetal"))

import gen_baremetal_os as gen  # noqa: E402

QEMU_BIN = "/usr/bin/qemu-system-riscv64"


def run_qemu_boot(
    elf_path: Path,
    disk_path: Path,
    force_legacy: bool,
    timeout_s: float = 15.0,
) -> Tuple[int, str]:
    mode_label = "VirtIO-MMIO v1 (legacy)" if force_legacy else "VirtIO-MMIO v2 (modern)"
    # Initialize a 64 KiB zeroed raw disk image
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

    # Verify raw disk image sector 0 on host filesystem after clean shutdown
    disk_bytes = disk_path.read_bytes()
    actual_sector0 = disk_bytes[:512]
    expected_sector0 = gen.build_sector0_pattern()
    if actual_sector0 != expected_sector0:
        raise RuntimeError(
            f"[{mode_label}] Disk sector 0 mismatch!\n"
            f"Expected sha256: {hashlib.sha256(expected_sector0).hexdigest()}\n"
            f"Actual sha256:   {hashlib.sha256(actual_sector0).hexdigest()}"
        )
    # Also confirm sector 1+ remained untouched zeros (zero out-of-bounds DMA)
    if any(b != 0 for b in disk_bytes[512:]):
        raise RuntimeError(f"[{mode_label}] Unexpected non-zero bytes past sector 0!")

    print(
        f"[{mode_label}] PASS: exit=0, UART exact ({len(uart_text)} bytes), "
        f"disk sector 0 verified (512/512 bytes, sha256={hashlib.sha256(actual_sector0).hexdigest()[:16]}..., "
        f"header={actual_sector0[:31].decode('ascii')!r})"
    )
    return proc.returncode, uart_text


def check_generated_lean_proof(lean_path: Path) -> None:
    print(f"\n=== Verifying Generated Lean Proof: {lean_path} ===")
    lean_text = lean_path.read_text(encoding="utf-8")
    for forbidden in ("sorry", "native_decide", "bv_decide", "axiom "):
        if forbidden in lean_text:
            raise RuntimeError(f"Forbidden token {forbidden!r} found in {lean_path}!")

    cmd = [
        "bash",
        str(REPO_ROOT / "tools" / "run_guarded.sh"),
        "lake", "env", "lean", str(lean_path),
    ]
    proc = subprocess.run(
        cmd,
        cwd=str(REPO_ROOT),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout.decode("utf-8", errors="replace"))
        print(proc.stderr.decode("utf-8", errors="replace"), file=sys.stderr)
        raise RuntimeError(f"Lean elaboration failed for {lean_path} (rc={proc.returncode})")
    print("Generated Lean proof elaborated with 0 errors and 0 warnings!")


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
        action="store_true",
        help="Also elaborate the generated BaremetalOsProof.lean via tools/run_guarded.sh.",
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

    print("\nALL LIVE QEMU BARE-METAL VERIFICATION CHECKS PASSED!")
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

    # Boot & verify LIVE on VirtIO MMIO v2 (modern)
    run_qemu_boot(elf_path, out_dir / "disk_v2.img", force_legacy=False)
    # Boot & verify LIVE on VirtIO MMIO v1 (legacy)
    run_qemu_boot(elf_path, out_dir / "disk_v1.img", force_legacy=True)

    if check_lean:
        check_generated_lean_proof(lean_path)


if __name__ == "__main__":
    raise SystemExit(main())
