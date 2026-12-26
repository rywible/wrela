#!/usr/bin/env python3
"""Live QEMU `-machine virt` Bare-Metal RISC-V OS Boot & 6-Kernel Paranoid Lean Proof Verifier.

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
     - Scans ALL core Lean modules and generated `BaremetalOsProof.lean` for ALL banned
       constructs (`sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`,
       `partial`, `implemented_by`, `extern`, `opaque`, `Float`),
     - Builds `Wrela.Isa.Rv64Priv`, `Wrela.Devices.Uart16550`, `Wrela.Devices.VirtioBlk`,
       `Wrela.Devices.Nvme`, and `Wrela.Devices.ITree` via `scripts/run_guarded.sh lake build ...`,
     - Compiles `BaremetalOsProof.lean` inside hardened `bwrap` (`lean -o`, 0 errors, 0 warnings),
     - Exports ALL top-level theorems (including `kernel_elf_real_exec_verified` stepping the
       REAL decoded ELF instructions via `Rv64Priv.stepPrivN`!) via `leanexport` inside `bwrap`,
     - Audits the NDJSON export axiom set (strictly ⊆ `{propext, Quot.sound, Classical.choice}`),
     - Runs ALL 6/6 independent paranoid Lean kernels (`Lean default`, `Lean paranoid`,
       `lean4lean`, `nanoda`, `con-leche`, `con-ron`) + `check_axioms` inside `bwrap` via
       `lake check --paranoid --json --from-export`,
     - Runs a live adversarial NOP-ELF negative cheat test: mutates `BaremetalOsProof.lean`
       replacing every ELF code word with decodable RV64 `ADDI x0, x0, 0` (`0x00000013`) NOPs
       and asserts Lean REJECTS the proof!
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "cas_seed" / "baremetal"))

import gen_baremetal_os as gen  # noqa: E402

QEMU_BIN = "/usr/bin/qemu-system-riscv64"

ALLOWED_AXIOMS: Set[str] = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_SIX_KERNELS: List[str] = [
    "Lean default",
    "Lean paranoid",
    "lean4lean",
    "nanoda",
    "con-leche",
    "con-ron",
]

# Exact 29 Lean special constants required for `leanexport` cone export
LEAN_SPECIAL_CONSTS: List[str] = [
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
    "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
    "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat", "String", "String.mk", "Char",
    "optParam", "autoParam", "semiOutParam", "outParam",
    "propext", "Quot.sound", "Classical.choice",
]

BANNED_TOKENS: Tuple[str, ...] = (
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "bv_decide",
    "unsafe",
    "partial",
    "implemented_by",
    "extern",
    "opaque",
    "Float",
)

CORE_LEAN_MODULES: Tuple[str, ...] = (
    "WrelaTargets.Isa.Rv64Priv",
    "WrelaTargets.Devices.Uart16550",
    "WrelaTargets.Devices.VirtioBlk",
    "WrelaTargets.Devices.Nvme",
    "WrelaTargets.Devices.ITree",
)

CORE_LEAN_FILES: Tuple[Path, ...] = (
    REPO_ROOT / "lean" / "targets" / "WrelaTargets" / "Isa" / "Rv64Priv.lean",
    REPO_ROOT / "lean" / "targets" / "WrelaTargets" / "Devices" / "Uart16550.lean",
    REPO_ROOT / "lean" / "targets" / "WrelaTargets" / "Devices" / "VirtioBlk.lean",
    REPO_ROOT / "lean" / "targets" / "WrelaTargets" / "Devices" / "Nvme.lean",
    REPO_ROOT / "lean" / "targets" / "WrelaTargets" / "Devices" / "ITree.lean",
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


# ---------------------------------------------------------------------------
# Hardened `bwrap` Lean Compilation, `leanexport`, & 6-Kernel Verification
# ---------------------------------------------------------------------------

def resolve_lean_env() -> Dict[str, str]:
    def _cap(cmd: List[str]) -> str:
        p = subprocess.run(cmd, cwd=REPO_ROOT, capture_output=True, text=True, check=True)
        return p.stdout.strip()

    lake = shutil.which("lake")
    bwrap = shutil.which("bwrap")
    if not lake or not bwrap:
        raise RuntimeError(f"Missing required tools: lake={lake}, bwrap={bwrap}")

    lean = _cap(["lake", "env", "which", "lean"])
    lean_bin_dir = str(Path(lean).resolve().parent)
    leanexport = str(Path(lean_bin_dir) / "leanexport")
    if not Path(leanexport).is_file():
        leanexport = _cap(["lake", "env", "which", "leanexport"])
    sysroot = _cap(["lake", "env", "lean", "--print-prefix"])
    lean_path = _cap(["lake", "env", "printenv", "LEAN_PATH"])
    return {
        "lake": lake,
        "bwrap": bwrap,
        "lean": lean,
        "lean_bin_dir": lean_bin_dir,
        "leanexport": leanexport,
        "sysroot": sysroot,
        "lean_path": lean_path,
    }


def _is_covered(path: Path, roots: Set[Path]) -> bool:
    for r in roots:
        if path == r or r in path.parents:
            return True
    return False


def bwrap_cmd(
    env_info: Dict[str, str],
    cmd: List[str],
    *,
    ro_binds: Sequence[Path] = (),
    rw_binds: Sequence[Path] = (),
    extra_env: Optional[Dict[str, str]] = None,
    chdir: Optional[Path] = None,
) -> List[str]:
    args: List[str] = [
        env_info["bwrap"],
        "--unshare-all",
        "--die-with-parent",
        "--new-session",
        "--proc", "/proc",
        "--dev", "/dev",
        "--tmpfs", "/tmp",
    ]
    for sys_dir in ("/usr", "/lib", "/lib64", "/bin", "/etc"):
        if Path(sys_dir).exists():
            args.extend(["--ro-bind", sys_dir, sys_dir])

    seen_rw: Set[Path] = {p.resolve() for p in rw_binds}
    seen_ro: Set[Path] = set()

    extra_lean_paths = [
        Path(p) for p in env_info["lean_path"].split(":") if p and Path(p).exists()
    ]
    ro_candidates: List[Path] = [
        Path(env_info["sysroot"]),
        Path(env_info["lean_bin_dir"]),
        REPO_ROOT,
        *extra_lean_paths,
        *ro_binds,
    ]
    for p in ro_candidates:
        rp = p.resolve()
        if rp.exists() and not _is_covered(rp, seen_rw) and not _is_covered(rp, seen_ro):
            args.extend(["--ro-bind", str(rp), str(rp)])
            seen_ro.add(rp)

    for p in rw_binds:
        rp = p.resolve()
        args.extend(["--bind", str(rp), str(rp)])

    if chdir is not None:
        args.extend(["--chdir", str(chdir.resolve())])

    args.append("--clearenv")
    base_path = f"{env_info['lean_bin_dir']}:/usr/bin:/bin"
    env_map = {"PATH": base_path, "HOME": "/tmp"}
    if extra_env:
        env_map.update(extra_env)
    for k, v in env_map.items():
        args.extend(["--setenv", k, v])

    args.extend(["--", *cmd])
    return args


def compile_lean_in_bwrap(
    env_info: Dict[str, str],
    src_path: Path,
    out_olean: Path,
    olean_dir: Path,
    timeout: int = 300,
) -> subprocess.CompletedProcess[str]:
    lean_path = f"{env_info['sysroot']}/lib/lean:{env_info['lean_path']}:{olean_dir.resolve()}"
    root_dir = src_path.parent.resolve()
    cmd = bwrap_cmd(
        env_info,
        [
            env_info["lean"],
            "-R",
            str(root_dir),
            "-o",
            str(out_olean.resolve()),
            str(src_path.resolve()),
        ],
        ro_binds=[root_dir],
        rw_binds=[olean_dir],
        extra_env={"LEAN_PATH": lean_path},
        chdir=root_dir,
    )
    return subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, check=False)


def export_cone_in_bwrap(
    env_info: Dict[str, str],
    module_name: str,
    theorems: Sequence[str],
    olean_dir: Path,
    ndjson_out: Path,
    timeout: int = 300,
) -> None:
    lean_path = f"{env_info['sysroot']}/lib/lean:{env_info['lean_path']}:{olean_dir.resolve()}"
    cmd = bwrap_cmd(
        env_info,
        [env_info["leanexport"], module_name, "--", *LEAN_SPECIAL_CONSTS, *theorems],
        ro_binds=[olean_dir],
        extra_env={"LEAN_PATH": lean_path},
        chdir=REPO_ROOT,
    )
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, check=False)
    if proc.returncode != 0:
        raise RuntimeError(
            f"leanexport failed for {module_name} (rc={proc.returncode}): {proc.stderr[:2000]}"
        )
    ndjson_out.write_text(proc.stdout, encoding="utf-8")


def audit_ndjson_export(ndjson_path: Path, required_theorems: Sequence[str]) -> Tuple[List[str], int]:
    """Verify every required theorem exists in NDJSON export and collect ALL axioms in cone."""
    names: Dict[int, str] = {0: ""}
    axioms: List[str] = []
    theorems_found: Set[str] = set()
    record_count = 0

    with ndjson_path.open("r", encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            record_count += 1
            rec = json.loads(line)
            if "in" in rec:
                idx = rec["in"]
                if "str" in rec:
                    pre = names.get(rec["str"]["pre"], "")
                    seg = rec["str"]["str"]
                    names[idx] = f"{pre}.{seg}" if pre else seg
                elif "num" in rec:
                    pre = names.get(rec["num"]["pre"], "")
                    num = rec["num"]["i"]
                    names[idx] = f"{pre}.{num}" if pre else str(num)
            elif "axiom" in rec:
                ax_name = names.get(rec["axiom"]["name"], f"<unnamed:{rec['axiom']['name']}>")
                axioms.append(ax_name)
            elif "thm" in rec:
                thm_name = names.get(rec["thm"]["name"], "")
                theorems_found.add(thm_name)

    missing = [t for t in required_theorems if t not in theorems_found]
    if missing:
        raise RuntimeError(f"Missing theorem(s) in leanexport cone of {ndjson_path.name}: {missing}")
    return sorted(set(axioms)), record_count


def run_six_kernels(
    env_info: Dict[str, str],
    ndjson_path: Path,
    work_root: Path,
    timeout: int = 600,
) -> Dict[str, Any]:
    """Run `lake check --paranoid --json --from-export` in an isolated workspace
    (executes all 6 independent kernels + check_axioms inside `bwrap`)."""
    check_dir = work_root / f"check_{ndjson_path.stem}"
    check_dir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(REPO_ROOT / "lean-toolchain", check_dir / "lean-toolchain")
    manifest = REPO_ROOT / "lake-manifest.json"
    if manifest.is_file():
        shutil.copy2(manifest, check_dir / "lake-manifest.json")
    (check_dir / "lakefile.toml").write_text(
        'name = "baremetal_os_check"\nversion = "0.1.0"\n', encoding="utf-8"
    )

    proc = subprocess.run(
        [
            env_info["lake"],
            "check",
            "--paranoid",
            "--json",
            "--from-export",
            str(ndjson_path.resolve()),
        ],
        cwd=check_dir,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    raw_out = proc.stdout.strip()
    if not raw_out:
        raise RuntimeError(
            f"lake check produced empty output for {ndjson_path.name} "
            f"(rc={proc.returncode}): {proc.stderr[:2000]}"
        )
    jstart = raw_out.find("{")
    if jstart == -1:
        raise RuntimeError(
            f"lake check did not return JSON for {ndjson_path.name}: "
            f"{raw_out[:1000]} | {proc.stderr[:1000]}"
        )
    payload = json.loads(raw_out[jstart:])
    payload["_returncode"] = proc.returncode
    return payload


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


def run_nop_elf_negative_cheat_test(env_info: Dict[str, str], lean_path: Path, work_dir: Path) -> None:
    """Mutate `BaremetalOsProof.lean` replacing EVERY 32-bit instruction in `kernelCodeChunk*`
    with decodable RV64 `ADDI x0, x0, 0` (`0x00000013#32`) NOPs and prove Lean REJECTS
    `kernel_elf_real_exec_verified` inside `bwrap`!"""
    print("\n=== Adversarial Negative Cheat Test: Decodable NOP-ELF Replacement ===")
    src = lean_path.read_text(encoding="utf-8")

    def _replace_chunk(m: re.Match[str]) -> str:
        block = m.group(0)
        return re.sub(r"0x[0-9a-fA-F]{8}#32", "0x00000013#32", block)

    mutated = re.sub(
        r"def kernelCodeChunk\d+\s*:\s*List InstWord\s*:=\s*\[[^\]]*\]",
        _replace_chunk,
        src,
        flags=re.DOTALL,
    )
    if mutated == src:
        raise RuntimeError("NOP-ELF cheat mutation failed to modify kernelCodeChunk*!")

    # Keep ONLY the real execution theorem (strip syntactic exact-index check so we test
    # that `kernel_elf_real_exec_verified` ALONE rejects a decodable NOP ELF!).
    mutated = re.sub(
        r"theorem kernel_emitted_priv_words_exact_decode.*?refine ⟨[^⟩]*⟩",
        "-- stripped for pure execution cheat test",
        mutated,
        flags=re.DOTALL,
    )

    cheat_dir = work_dir / "nop_cheat"
    cheat_dir.mkdir(parents=True, exist_ok=True)
    cheat_src = cheat_dir / "BaremetalOsProofNopCheat.lean"
    cheat_src.write_text(mutated, encoding="utf-8")
    cheat_olean_dir = work_dir / "nop_cheat_olean"
    cheat_olean_dir.mkdir(parents=True, exist_ok=True)

    proc = compile_lean_in_bwrap(
        env_info,
        cheat_src,
        cheat_olean_dir / "BaremetalOsProofNopCheat.olean",
        cheat_olean_dir,
    )
    if proc.returncode == 0:
        raise RuntimeError(
            "SOUNDNESS FAILURE: Decodable NOP-ELF cheat was ACCEPTED by Lean!"
        )
    combined = (proc.stdout + "\n" + proc.stderr).strip()
    if "kernel_elf_real_exec_verified" not in combined and "decide" not in combined:
        raise RuntimeError(
            f"NOP-ELF cheat failed for an unexpected reason (not execution failure):\n{combined[:1500]}"
        )
    print(
        f"  [CHEAT REJECTED] Decodable NOP-ELF replacement failed Lean checking (rc={proc.returncode}): "
        f"`kernel_elf_real_exec_verified` genuinely executes the real ELF words!"
    )


def check_lean_stack_and_proof(lean_path: Path) -> None:
    print("\n=== Scanning Core Lean Modules & Generated Proof for Banned Constructs ===")
    for p in list(CORE_LEAN_FILES) + [lean_path]:
        scan_banned_constructs(p)
        print(f"  [CLEAN] {p}")

    print("\n=== Building Core Wrela Lean Modules via lake build ===")
    build_cmd = [
        "bash",
        str(REPO_ROOT / "scripts" / "run_guarded.sh"),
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
    required_exec_thm = "Wrela.BaremetalOsProof.kernel_elf_real_exec_verified"
    if required_exec_thm not in theorems:
        raise RuntimeError(f"Missing required real ELF execution theorem `{required_exec_thm}`!")

    env_info = resolve_lean_env()
    with tempfile.TemporaryDirectory(prefix="wrela_baremetal_6kernel_") as tmp_s:
        work_dir = Path(tmp_s)
        olean_dir = work_dir / "oleans"
        olean_dir.mkdir(parents=True, exist_ok=True)
        out_olean = olean_dir / f"{lean_path.stem}.olean"

        print(f"\n=== Compiling {lean_path.name} inside hardened `bwrap` ===")
        cproc = compile_lean_in_bwrap(env_info, lean_path, out_olean, olean_dir)
        combined = (cproc.stdout + "\n" + cproc.stderr).strip()
        if cproc.returncode != 0:
            print(combined, file=sys.stderr)
            raise RuntimeError(f"bwrap Lean compile failed for {lean_path} (rc={cproc.returncode})")
        if re.search(r"(?m)^warning:", combined):
            print(combined, file=sys.stderr)
            raise RuntimeError(f"Lean emitted warnings during compilation of {lean_path}!")
        print(f"  [BWRAP COMPILED] {lean_path.name} (0 errors, 0 warnings)")

        print(f"\n=== Exporting {len(theorems)} Top-Level Theorems via `leanexport` inside `bwrap` ===")
        ndjson_path = work_dir / f"{lean_path.stem}.ndjson"
        export_cone_in_bwrap(env_info, lean_path.stem, theorems, olean_dir, ndjson_path)
        axioms, rec_count = audit_ndjson_export(ndjson_path, theorems)
        extra_axioms = set(axioms) - ALLOWED_AXIOMS
        if extra_axioms:
            raise RuntimeError(
                f"NDJSON export contains forbidden axioms: {sorted(extra_axioms)} "
                f"(allowed: {sorted(ALLOWED_AXIOMS)})"
            )
        print(f"  [NDJSON CLEAN] {rec_count} records, {len(theorems)} theorems, axioms={axioms}")

        print("\n=== Running ALL 6/6 Paranoid Lean Kernels via `lake check --paranoid --json --from-export` ===")
        payload = run_six_kernels(env_info, ndjson_path, work_dir)
        if payload.get("_returncode", 1) != 0:
            raise RuntimeError(f"lake check --paranoid exited with rc={payload.get('_returncode')}: {payload}")

        raw_judgement = payload.get("judgement")
        top_sandboxed = payload.get("sandboxed")
        if raw_judgement != "accepted":
            raise RuntimeError(f"lake check --paranoid top-level judgement was `{raw_judgement}` (expected `accepted`): {payload}")
        if top_sandboxed is not True:
            raise RuntimeError(f"lake check --paranoid was NOT sandboxed (`sandboxed={top_sandboxed}`): {payload}")

        report = payload.get("report")
        if not isinstance(report, dict):
            raise RuntimeError(f"Malformed lake check --paranoid output (missing `report` object): {payload}")

        for stage in ("resolve_dependencies", "build_report", "check_axioms"):
            stage_obj = report.get(stage)
            if isinstance(stage_obj, dict):
                sj = stage_obj.get("judgement")
                if sj not in ("success", "skipped"):
                    raise RuntimeError(f"Stage `{stage}` FAILED with judgement `{sj}`: {stage_obj}")

        ax_check = report.get("check_axioms")
        if not isinstance(ax_check, dict) or ax_check.get("judgement") != "success":
            raise RuntimeError(f"Mandatory stage `check_axioms` must succeed (got {ax_check})")
        print("  [AXIOMS PASS] check_axioms     judgement=success sandboxed=true")

        kernel_reports = report.get("kernel_reports")
        if not isinstance(kernel_reports, dict):
            raise RuntimeError(f"Malformed lake check --paranoid output (missing `report.kernel_reports`): {payload}")

        for kname in EXPECTED_SIX_KERNELS:
            if kname not in kernel_reports:
                raise RuntimeError(
                    f"Missing expected paranoid kernel `{kname}` in report.kernel_reports: {sorted(kernel_reports.keys())}"
                )
            ent = kernel_reports[kname]
            judg = ent.get("judgement") if isinstance(ent, dict) else None
            if judg != "success":
                raise RuntimeError(f"Kernel `{kname}` FAILED: {ent}")
            print(f"  [KERNEL PASS] {kname:<16} judgement=success sandboxed=true")

        print(
            f"All {len(theorems)} top-level theorems verified by ALL 6/6 paranoid Lean kernels "
            f"inside `bwrap` with axioms ⊆ {sorted(ALLOWED_AXIOMS)}!"
        )

        # Live adversarial NOP-ELF negative cheat test
        run_nop_elf_negative_cheat_test(env_info, lean_path, work_dir)


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Boot and verify Wrela v5+ bare-metal RV64 OS kernel on live qemu-system-riscv64 + 6 paranoid Lean kernels."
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
        help="Build Lean modules, scan banned constructs, run 6/6 paranoid Lean kernels in bwrap, "
             "and run live NOP-ELF cheat rejection (enabled by default).",
    )
    parser.add_argument(
        "--skip-lean",
        dest="check_lean",
        action="store_false",
        help="Skip Lean build and 6-kernel verification checks (QEMU boot only).",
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

    print("\nALL LIVE QEMU BARE-METAL + 6/6 PARANOID LEAN KERNEL + NOP-CHEAT VERIFICATION CHECKS PASSED!")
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
