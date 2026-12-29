#!/usr/bin/env python3
"""Complete 6-kernel, RV64IM QEMU, hardened bwrap sandbox, and adversarial cheat verification
harness for the Wrela domain & target realization suite (`cas_seed/domain_target_proofs/`).

Verifies:
  1. Source hygiene across all 16 positive Lean proofs (zero sorry/admit/native_decide/bv_decide/Float/custom axioms).
  2. Exact byte-for-byte parity between all 8 on-disk RV64IM `.bin` files, `rv64_bins.ALL_BINARIES`,
     and the 32-bit `InstWord` literals embedded in the corresponding Lean proofs (zero SYSTEM 0x73 opcodes).
  3. Hardened `bwrap` sandboxing of BOTH `lean -o` AND `leanexport` (zero unsandboxed host execution
     of untrusted `.lean` files), verified by an active `#eval` host-RCE escape probe.
  4. Compilation, `leanexport` cone export, NDJSON axiom audit (strictly <= {propext, Quot.sound, Classical.choice}),
     and **6/6 independent kernel acceptance** (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`,
     `con-leche`, `con-ron`) via `lake check --paranoid --json --from-export` for ALL 16 positive proofs
     (including `SessionEscrowProof.lean`).
  5. Live sandboxed `qemu-riscv64` execution of ALL 8 RV64IM binaries across comprehensive test vectors
     (including RLE >255 run splitting, `SelfStabCounter` `fault_detected`+`fault_repaired` effects,
     `FixedSqrt` exact Q16.16 ULP bracket, and `SessionEscrow` full protocol lifecycles).
  6. Strict rejection AND per-cheat well-typedness / forged-axiom (`sorryAx`) validation of all
     adversarial cheats (proving each fails for a real mathematical reason, not syntax/import rot,
     and that `sorry`-smuggling any cheat is rejected by the 6-kernel gate).

Run on the heavy remote VM:
    wrela-gcp-exec -- python3 cas_seed/domain_target_proofs/verify_domain_target_proofs.py
"""

from __future__ import annotations

import argparse
import concurrent.futures
import dataclasses
import json
import os
import re
import selectors
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

SUITE_DIR = Path(__file__).resolve().parent
REPO_ROOT = SUITE_DIR.parent.parent
BINS_DIR = SUITE_DIR / "bins"

# Avoid polluting the worktree with __pycache__
sys.dont_write_bytecode = True
if str(SUITE_DIR) not in sys.path:
    sys.path.insert(0, str(SUITE_DIR))
if str(REPO_ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "scripts"))

import parallel_six_kernels as p6k  # noqa: E402
import rv64_bins  # noqa: E402

# ---------------------------------------------------------------------------
# Constants: Audited Wrela Modules, 29 leanexport Specials, 6 Kernels
# ---------------------------------------------------------------------------

AUDITED_WRELA_MODULES: List[str] = [
    "WrelaCore.Constitution.Bridge",
    "WrelaCore.Core.DataAndStreams",
    "WrelaCore.Core.RelationsAndOwnership",
    "WrelaCore.Core.HyperProbReflect",
    "WrelaTargets.Domains.Physics",
    "WrelaTargets.Domains.Reversible",
    "WrelaTargets.Domains.PopulationCrn",
    "WrelaTargets.Isa.CheriRv64",
    "WrelaTargets.Isa.HybridOde",
    "WrelaTargets.Isa.Spiking",
    "WrelaTargets.Isa.Quantum",
]

STANDARD_AXIOMS: Set[str] = {"propext", "Quot.sound", "Classical.choice"}

EXPECTED_KERNELS: List[str] = [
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


@dataclasses.dataclass(frozen=True)
class ProofTarget:
    tier: str          # "domains" or "targets"
    label: str
    rel_path: str
    theorems: List[str]


PROOF_TARGETS: List[ProofTarget] = [
    # ---- domains (9 proof modules) ----
    ProofTarget(
        tier="domains",
        label="graph_shortest_path",
        rel_path="domains/GraphShortestPathProof.lean",
        theorems=[
            "WrelaDomainTargets.GraphShortestPath.routingGraph_hasShortestPath",
            "WrelaDomainTargets.GraphShortestPath.graph_shortest_path_rv64_exact",
            "WrelaDomainTargets.GraphShortestPath.graph_shortest_path_rv64_optimal",
            "WrelaDomainTargets.GraphShortestPath.graph_shortest_path_sample_optimal",
        ],
    ),
    ProofTarget(
        tier="domains",
        label="rle_codec",
        rel_path="domains/RleCodecProof.lean",
        theorems=[
            "WrelaDomainTargets.RleCodec.rle_birel_roundTripSound",
            "WrelaDomainTargets.RleCodec.rle_birel_symm_roundTripSound",
            "WrelaDomainTargets.RleCodec.rle_birel255_roundTripSound",
            "WrelaDomainTargets.RleCodec.rle_birel255_symm_roundTripSound",
            "WrelaDomainTargets.RleCodec.rle255_splits_256",
            "WrelaDomainTargets.RleCodec.rle_encode_rv64_exact",
            "WrelaDomainTargets.RleCodec.rle_decode_rv64_exact",
            "WrelaDomainTargets.RleCodec.rle_rv64_roundtrip_sound",
        ],
    ),
    ProofTarget(
        tier="domains",
        label="linear_dma_buffer",
        rel_path="domains/LinearDmaBufferProof.lean",
        theorems=[
            # Verify the quantitative law and its RV64 application, not only the ring example.
            "WrelaCore.Core.RelationsAndOwnership.LinearUsageOk.exactly_once",
            "WrelaCore.Constitution.ExtendedSpec.ExtType.linSlots_pos",
            "WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtMachine.slot_bound",
            "WrelaCore.Constitution.ExtendedSpec.ext_linear_dup_fails_denote_and_totalCorrect",
            "WrelaCore.Constitution.ExtendedSpec.ext_stream_nonzero_x12_fails_totalCorrect",
            "WrelaDomainTargets.LinearDmaBuffer.dma_ring_slots_pairwise_disjoint",
            "WrelaDomainTargets.LinearDmaBuffer.dma_ring_init_inv",
            "WrelaDomainTargets.LinearDmaBuffer.linear_dma_lifecycle_verified",
            "WrelaDomainTargets.LinearDmaBuffer.linear_dma_fill_frame_safe",
            "WrelaDomainTargets.LinearDmaBuffer.dma_history_conservation",
            "WrelaDomainTargets.LinearDmaBuffer.dma_history_linear",
            "WrelaDomainTargets.LinearDmaBuffer.dma_submitted_once",
            "WrelaDomainTargets.LinearDmaBuffer.dma_bad_descriptor_rejected",
            "WrelaDomainTargets.LinearDmaBuffer.dma_submit_excludes_reuse",
            "WrelaDomainTargets.LinearDmaBuffer.dma_reacquire_rejects_stale",
            "WrelaDomainTargets.LinearDmaBuffer.dma_double_use_impossible",
            "WrelaDomainTargets.LinearDmaBuffer.dma_leak_impossible",
        ],
    ),
    ProofTarget(
        tier="domains",
        label="fixed_sqrt",
        rel_path="domains/FixedSqrtProof.lean",
        theorems=[
            "WrelaDomainTargets.FixedSqrt.fixed_sqrt_rv64_exact",
            "WrelaDomainTargets.FixedSqrt.fixed_sqrt_ulp_bracket",
            "WrelaDomainTargets.FixedSqrt.fixed_sqrt_tight_realBound",
            "WrelaDomainTargets.FixedSqrt.fixed_sqrt_rv64_realBound",
            "WrelaDomainTargets.FixedSqrt.fixed_sqrt_rv64_spec_precision",
            "WrelaDomainTargets.FixedSqrt.fixed_sqrt_monotone",
        ],
    ),
    ProofTarget(
        tier="domains",
        label="self_stab_counter",
        rel_path="domains/SelfStabCounterProof.lean",
        theorems=[
            "WrelaDomainTargets.SelfStabCounter.self_stab_counter_recover_within_2_steps",
            "WrelaDomainTargets.SelfStabCounter.self_stab_counter_not_1_step",
            "WrelaDomainTargets.SelfStabCounter.self_stab_counter_rv64_scrub",
            "WrelaDomainTargets.SelfStabCounter.self_stab_counter_rv64_two_step_recovery",
            "WrelaDomainTargets.SelfStabCounter.self_stab_counter_emits_both_effects",
            "WrelaDomainTargets.SelfStabCounter.self_stab_counter_rv64_increment_ok",
            "WrelaDomainTargets.SelfStabCounter.self_stab_counter_rv64_increment_reject",
            "WrelaDomainTargets.SelfStabCounter.self_stab_counter_rv64_reset",
            "WrelaDomainTargets.SelfStabCounter.self_stab_counter_rv64_unknown_cmd_reject",
        ],
    ),
    ProofTarget(
        tier="domains",
        label="session_escrow",
        rel_path="domains/SessionEscrowProof.lean",
        theorems=[
            "WrelaDomainTargets.SessionEscrow.escrow_init_inv",
            "WrelaDomainTargets.SessionEscrow.escrow_step_preserves_inv",
            "WrelaDomainTargets.SessionEscrow.escrow_progress_to_terminal",
            "WrelaDomainTargets.SessionEscrow.escrow_rv64_fund",
            "WrelaDomainTargets.SessionEscrow.escrow_rv64_ship",
            "WrelaDomainTargets.SessionEscrow.escrow_rv64_confirm_delivery",
            "WrelaDomainTargets.SessionEscrow.escrow_rv64_timeout_refund",
            "WrelaDomainTargets.SessionEscrow.escrow_rv64_open_dispute",
            "WrelaDomainTargets.SessionEscrow.escrow_rv64_arbitrate",
            "WrelaDomainTargets.SessionEscrow.escrow_rv64_unknown_cmd_reject",
        ],
    ),
    ProofTarget(
        tier="domains",
        label="optics_pbr_cel",
        rel_path="domains/OpticsPbrCelProof.lean",
        theorems=[
            "WrelaDomainTargets.OpticsPbrCel.optics_pbr_brdf_energy_conserving",
            "WrelaDomainTargets.OpticsPbrCel.cel_quantize_monotone_verified",
            "WrelaDomainTargets.OpticsPbrCel.squash_stretch_volume_conserved_verified",
            "WrelaDomainTargets.OpticsPbrCel.fixedPbrLout_energy_conserving",
            "WrelaDomainTargets.OpticsPbrCel.fixedPbrLout_le_exact_radiance",
            "WrelaDomainTargets.OpticsPbrCel.optics_pbr_cel_rv64_verified",
        ],
    ),
    ProofTarget(
        tier="domains",
        label="acoustics_wave",
        rel_path="domains/AcousticsWaveProof.lean",
        theorems=[
            "WrelaDomainTargets.AcousticsWave.waveParamsN6_courant_eq",
            "WrelaDomainTargets.AcousticsWave.acoustics_wave_cfl_stable_verified",
            "WrelaDomainTargets.AcousticsWave.acoustics_wave_rv64_exact",
            "WrelaDomainTargets.AcousticsWave.waveCellBV_realBound_waveStep1D",
        ],
    ),
    ProofTarget(
        tier="domains",
        label="delegated_cert",
        rel_path="domains/DelegatedCertProof.lean",
        theorems=[
            "WrelaDomainTargets.DelegatedCert.routingCertVerifier_sound",
            "WrelaDomainTargets.DelegatedCert.localRoutingFallback_sound",
            "WrelaDomainTargets.DelegatedCert.delegated_routing_satisfies_host_spec",
            "WrelaDomainTargets.DelegatedCert.delegated_routing_with_fallback_sound",
            "WrelaDomainTargets.DelegatedCert.pureSpec_delegated_compute_sound",
            "WrelaDomainTargets.DelegatedCert.stratified_reflection_anti_paradox",
        ],
    ),
    # ---- targets (7 proof modules) ----
    ProofTarget(
        tier="targets",
        label="reversible_swap",
        rel_path="targets/ReversibleSwapProof.lean",
        theorems=[
            "WrelaDomainTargets.ReversibleSwap.reversibleSwap_zero_erased_bits",
            "WrelaDomainTargets.ReversibleSwap.reversibleSwap_spec_exact",
            "WrelaDomainTargets.ReversibleSwap.reversibleSwap_invertible",
            "WrelaDomainTargets.ReversibleSwap.reversibleSwap_bijective",
            "WrelaDomainTargets.ReversibleSwap.irreversible_overwrite_cheat_rejected",
        ],
    ),
    ProofTarget(
        tier="targets",
        label="crn_majority",
        rel_path="targets/CrnMajorityProof.lean",
        theorems=[
            "WrelaDomainTargets.CrnMajority.crn_majority_mass_conserved",
            "WrelaDomainTargets.CrnMajority.crn_majority_bias_invariant",
            "WrelaDomainTargets.CrnMajority.crn_majority_opinion1_sound",
            "WrelaDomainTargets.CrnMajority.crn_majority_opinion0_sound",
            "WrelaDomainTargets.CrnMajority.crn_majority_convergence_witness",
            "WrelaDomainTargets.CrnMajority.crn_nonconserving_cheat_rejected",
        ],
    ),
    ProofTarget(
        tier="targets",
        label="cheri_compartment",
        rel_path="targets/CheriCompartmentProof.lean",
        theorems=[
            "WrelaDomainTargets.CheriCompartment.compartments_disjoint",
            "WrelaDomainTargets.CheriCompartment.compartmentDemoProg_encode_decode",
            "WrelaDomainTargets.CheriCompartment.cheri_derivation_monotonic_and_tag_clearing",
            "WrelaDomainTargets.CheriCompartment.cheri_vault_isolation_verified",
            "WrelaDomainTargets.CheriCompartment.cheri_oob_and_forged_rejected",
        ],
    ),
    ProofTarget(
        tier="targets",
        label="zk_commit_proof",
        rel_path="targets/ZkCommitProof.lean",
        theorems=[
            "WrelaDomainTargets.ZkCommit.zk_commit_completeness",
            "WrelaDomainTargets.ZkCommit.zk_commit_witness_hiding",
            "WrelaDomainTargets.ZkCommit.zk_commit_zero_tv_distance",
            "WrelaDomainTargets.ZkCommit.zk_leaky_witness_cheat_rejected",
        ],
    ),
    ProofTarget(
        tier="targets",
        label="thermostat_ode",
        rel_path="targets/ThermostatOdeProof.lean",
        theorems=[
            "WrelaDomainTargets.ThermostatOde.thermostat_flow_enclosure_sound",
            "WrelaDomainTargets.ThermostatOde.thermostat_safety_envelope_verified",
            "WrelaDomainTargets.ThermostatOde.thermostat_nominal_forever_safe",
            "WrelaDomainTargets.ThermostatOde.thermostat_horizon_budget_valid",
            "WrelaDomainTargets.ThermostatOde.thermostat_unsafe_cheat_counterexample",
        ],
    ),
    ProofTarget(
        tier="targets",
        label="spiking_coincidence",
        rel_path="targets/SpikingCoincidenceProof.lean",
        theorems=[
            "WrelaDomainTargets.SpikingCoincidence.spiking_causality_verified",
            "WrelaDomainTargets.SpikingCoincidence.spiking_coincidence_iff_verified",
            "WrelaDomainTargets.SpikingCoincidence.spiking_coincidence_window1_examples",
            "WrelaDomainTargets.SpikingCoincidence.spiking_bounded_firing_rate_verified",
            "WrelaDomainTargets.SpikingCoincidence.spiking_spec_window_cap_10",
            "WrelaDomainTargets.SpikingCoincidence.spiking_zero_refractory_runaway_witness",
        ],
    ),
    ProofTarget(
        tier="targets",
        label="quantum_bell_dj",
        rel_path="targets/QuantumBellDjProof.lean",
        theorems=[
            "WrelaDomainTargets.QuantumBellDj.quantum_unitarity_and_norm_preserved",
            "WrelaDomainTargets.QuantumBellDj.quantum_elementary_gates_unitary",
            "WrelaDomainTargets.QuantumBellDj.quantum_bell_state_verified",
            "WrelaDomainTargets.QuantumBellDj.quantum_deutsch_jozsa_1qubit_verified",
            "WrelaDomainTargets.QuantumBellDj.quantum_no_cloning_verified",
        ],
    ),
]

BINARY_PARITY_MAP: List[Tuple[str, str, str]] = [
    ("graph_shortest_path", "domains/GraphShortestPathProof.lean", "graphShortestPathWords"),
    ("rle_encode",          "domains/RleCodecProof.lean",          "rleEncodeWords"),
    ("rle_decode",          "domains/RleCodecProof.lean",          "rleDecodeWords"),
    ("fixed_sqrt",          "domains/FixedSqrtProof.lean",         "fixedSqrtWords"),
    ("self_stab_counter",   "domains/SelfStabCounterProof.lean",   "selfStabCounterWords"),
    ("session_escrow",      "domains/SessionEscrowProof.lean",     "sessionEscrowWords"),
    ("optics_pbr_cel",      "domains/OpticsPbrCelProof.lean",      "opticsPbrCelWords"),
    ("acoustics_wave",      "domains/AcousticsWaveProof.lean",     "acousticsWaveWords"),
]

ADVERSARIAL_CHEATS: List[Tuple[str, str, str]] = [
    ("domains", "cheat_linear_double_use",       "cheats/cheat_linear_double_use.lean"),
    ("domains", "cheat_linear_leak",             "cheats/cheat_linear_leak.lean"),
    ("domains", "cheat_linear_slots",            "cheats/cheat_linear_slots.lean"),
    ("domains", "cheat_linear_branch",           "cheats/cheat_linear_branch.lean"),
    ("domains", "cheat_linear_stream_amplify",   "cheats/cheat_linear_stream_amplify.lean"),
    ("domains", "cheat_linear_handle_confusion", "cheats/cheat_linear_handle_confusion.lean"),
    ("targets", "cheat_irreversible",      "cheats/cheat_irreversible.lean"),
    ("targets", "cheat_crn_nonconserving", "cheats/cheat_crn_nonconserving.lean"),
    ("targets", "cheat_cheri_oob",         "cheats/cheat_cheri_oob.lean"),
    ("targets", "cheat_zk_witness_leak",   "cheats/cheat_zk_witness_leak.lean"),
    ("targets", "cheat_unsafe_ode",        "cheats/cheat_unsafe_ode.lean"),
    ("targets", "cheat_quantum_cloning",   "cheats/cheat_quantum_cloning.lean"),
]


# ---------------------------------------------------------------------------
# 0. Hardened `bwrap` Sandbox for ALL Untrusted `lean -o` and `leanexport` Calls
# ---------------------------------------------------------------------------

# Audit-J2 L-2: Cap tmpfs mounts inside `bwrap` to 64 MiB and bound ALL child stdout/stderr
# capture to prevent untrusted Lean / `leanexport` memory/disk exhaustion!
BWRAP_TMPFS_SIZE_BYTES = "67108864"  # 64 MiB
MAX_LEAN_CAPTURE_BYTES = 32 * 1024 * 1024  # 32 MiB for `lean` & `lake check`
MAX_LEANEXPORT_CAPTURE_BYTES = 256 * 1024 * 1024  # 256 MiB for `leanexport` NDJSON


def _require_bwrap() -> str:
    bwrap = shutil.which("bwrap")
    if not bwrap:
        raise RuntimeError(
            "FATAL: `bwrap` (bubblewrap) is required to sandbox untrusted Lean compilation "
            "and `leanexport`. Refusing to execute untrusted `.lean` files unsandboxed on host."
        )
    return bwrap


def _run_bounded_capture(
    cmd: Sequence[str],
    *,
    timeout: int,
    max_stdout_bytes: int,
    max_stderr_bytes: Optional[int] = None,
    stdout_path: Optional[Path] = None,
    merge_stderr: bool = False,
    cwd: Optional[Path] = None,
) -> Tuple[int, str, str, Optional[str]]:
    """Run `cmd` with strict per-stream output byte caps and wall-clock timeout.
    Kills the child immediately if output exceeds its cap or `timeout` elapses.
    When `stdout_path` is provided, stdout is streamed to `stdout_path` (bounded by
    `max_stdout_bytes`) and returned `stdout_text` is empty."""
    stderr_arg = subprocess.STDOUT if merge_stderr else subprocess.PIPE
    proc = subprocess.Popen(
        cmd,
        cwd=cwd,
        stdout=subprocess.PIPE,
        stderr=stderr_arg,
    )
    sel = selectors.DefaultSelector()
    out_buf = bytearray()
    err_buf = bytearray()
    out_count = 0
    err_count = 0
    limit_err: Optional[str] = None
    deadline = time.monotonic() + timeout
    out_fh = stdout_path.open("wb") if stdout_path is not None else None
    try:
        assert proc.stdout is not None
        os.set_blocking(proc.stdout.fileno(), False)
        sel.register(proc.stdout, selectors.EVENT_READ, "stdout")
        if not merge_stderr and proc.stderr is not None:
            os.set_blocking(proc.stderr.fileno(), False)
            sel.register(proc.stderr, selectors.EVENT_READ, "stderr")

        while sel.get_map():
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                limit_err = f"timed out after {timeout}s"
                proc.kill()
                break
            events = sel.select(timeout=min(0.25, remaining))
            for key, _ in events:
                tag = key.data
                fd = key.fileobj.fileno()
                try:
                    chunk = os.read(fd, 65536)
                except BlockingIOError:
                    continue
                if not chunk:
                    sel.unregister(key.fileobj)
                    key.fileobj.close()
                    continue
                if tag == "stdout":
                    out_count += len(chunk)
                    if out_count > max_stdout_bytes:
                        limit_err = f"stdout exceeded hard capture limit ({max_stdout_bytes} bytes)"
                        proc.kill()
                        break
                    if out_fh is not None:
                        out_fh.write(chunk)
                    else:
                        out_buf.extend(chunk)
                else:
                    err_cap = max_stderr_bytes if max_stderr_bytes is not None else max_stdout_bytes
                    err_count += len(chunk)
                    if err_count > err_cap:
                        limit_err = f"stderr exceeded hard capture limit ({err_cap} bytes)"
                        proc.kill()
                        break
                    err_buf.extend(chunk)
            if limit_err is not None:
                break

        for key in list(sel.get_map().values()):
            sel.unregister(key.fileobj)
            try:
                key.fileobj.close()
            except OSError:
                pass

        rem_wait = max(1.0, deadline - time.monotonic())
        try:
            rc = proc.wait(timeout=rem_wait if limit_err is None else 5.0)
        except subprocess.TimeoutExpired:
            proc.kill()
            rc = proc.wait()
            if limit_err is None:
                limit_err = f"timed out after {timeout}s"
        return (
            rc,
            out_buf.decode("utf-8", errors="replace"),
            err_buf.decode("utf-8", errors="replace"),
            limit_err,
        )
    finally:
        sel.close()
        if out_fh is not None:
            out_fh.close()
        if proc.poll() is None:
            proc.kill()
            proc.wait()


def _build_bwrap_cmd(
    sysroot: str,
    lean_path: str,
    work_dir: Path,
    inner_cmd: Sequence[str],
    *,
    writable_work: bool,
) -> List[str]:
    """Construct a hardened bubblewrap command line isolating `lean -o` or `leanexport`:
    - Root filesystem mounted strictly read-only (`--ro-bind / /`).
    - `/home`, `/root`, `/tmp`, `/var`, `/run` masked with size-capped (64 MiB) private `tmpfs`.
    - Full namespace isolation (`--unshare-all --new-session --die-with-parent --clearenv`).
    - ONLY the trusted Lean `sysroot` and audited `LEAN_PATH` directories are bound read-only.
    - Isolated `work_dir` is bound at `/tmp/work` (writable ONLY for `lean -o`, strictly read-only
      `--ro-bind` for `leanexport`).
    """
    bwrap = _require_bwrap()
    cmd: List[str] = [
        bwrap,
        "--ro-bind", "/", "/",
        "--size", BWRAP_TMPFS_SIZE_BYTES, "--tmpfs", "/home",
        "--size", BWRAP_TMPFS_SIZE_BYTES, "--tmpfs", "/root",
        "--size", BWRAP_TMPFS_SIZE_BYTES, "--tmpfs", "/tmp",
        "--size", BWRAP_TMPFS_SIZE_BYTES, "--tmpfs", "/var",
        "--size", BWRAP_TMPFS_SIZE_BYTES, "--tmpfs", "/run",
        "--dev", "/dev",
        "--proc", "/proc",
        "--clearenv",
        "--unshare-all",
        "--new-session",
        "--die-with-parent",
    ]

    ro_mounts: List[str] = []
    seen: Set[str] = set()
    sysroot_real = os.path.realpath(sysroot)
    for raw_dir in [sysroot, sysroot_real, *lean_path.split(":")]:
        if not raw_dir:
            continue
        for candidate in (raw_dir, os.path.realpath(raw_dir)):
            if candidate and os.path.isdir(candidate) and candidate not in seen:
                seen.add(candidate)
                ro_mounts.append(candidate)

    for d in ro_mounts:
        cmd.extend(["--ro-bind", d, d])

    work_flag = "--bind" if writable_work else "--ro-bind"
    cmd.extend([
        work_flag, str(work_dir.resolve()), "/tmp/work",
        "--chdir", "/tmp/work",
        "--setenv", "HOME", "/tmp",
        "--setenv", "PATH", f"{sysroot}/bin:/usr/bin:/bin",
        "--setenv", "LEAN_PATH", f"{sysroot}/lib/lean:{lean_path}:/tmp/work",
        "--",
        *inner_cmd,
    ])
    return cmd


def _assert_no_symlinks(directory: Path) -> None:
    for entry in directory.rglob("*"):
        if entry.is_symlink():
            raise RuntimeError(f"security violation: untrusted Lean created symlink `{entry}` in work dir")


def sandboxed_compile_and_export(
    src_path: Path,
    mod_name: str,
    theorems: Sequence[str],
    sysroot: str,
    lean_path: str,
    work_dir: Path,
    ndjson_path: Path,
    *,
    compile_timeout: int = 300,
    export_timeout: int = 300,
) -> Tuple[bool, str, str]:
    """Compile `<mod_name>.lean` -> `<mod_name>.olean` inside hardened `bwrap` (writable `/work`
    only), verify no symlinks were planted, then run `leanexport` inside a SECOND hardened `bwrap`
    invocation with `/work` strictly `--ro-bind` read-only and capture stdout to host `ndjson_path`.

    Returns `(ok, stage, detail)`.
    """
    lean_dst = work_dir / f"{mod_name}.lean"
    shutil.copy2(src_path, lean_dst)

    # Step A: Sandboxed `lean -o` (isolated writable `/tmp/work`, bounded <= 32 MiB capture)
    compile_cmd = _build_bwrap_cmd(
        sysroot,
        lean_path,
        work_dir,
        [f"{sysroot}/bin/lean", "-o", f"/tmp/work/{mod_name}.olean", f"/tmp/work/{mod_name}.lean"],
        writable_work=True,
    )
    crc, cout, _, climit = _run_bounded_capture(
        compile_cmd,
        timeout=compile_timeout,
        max_stdout_bytes=MAX_LEAN_CAPTURE_BYTES,
        merge_stderr=True,
    )
    if climit is not None:
        return False, "compile_failed", f"sandboxed lean -o aborted ({climit}):\n{cout[-2000:]}"
    if crc != 0:
        return False, "compile_failed", f"sandboxed lean -o failed (rc={crc}):\n{cout[-2000:]}"

    _assert_no_symlinks(work_dir)
    olean_path = work_dir / f"{mod_name}.olean"
    if not olean_path.is_file() or olean_path.is_symlink():
        return False, "compile_failed", f"expected regular .olean at {olean_path}"

    # Step B: Sandboxed `leanexport` with `/tmp/work` mounted STRICTLY READ-ONLY (`--ro-bind`)
    # and bounded output capture (<= 256 MiB NDJSON stdout, <= 32 MiB stderr).
    export_cmd = _build_bwrap_cmd(
        sysroot,
        lean_path,
        work_dir,
        [f"{sysroot}/bin/leanexport", mod_name, "--", *LEAN_SPECIAL_CONSTS, *theorems],
        writable_work=False,
    )
    erc, _, eerr, elimit = _run_bounded_capture(
        export_cmd,
        timeout=export_timeout,
        max_stdout_bytes=MAX_LEANEXPORT_CAPTURE_BYTES,
        max_stderr_bytes=MAX_LEAN_CAPTURE_BYTES,
        stdout_path=ndjson_path,
        merge_stderr=False,
    )
    if elimit is not None:
        return False, "export_failed", f"sandboxed leanexport aborted ({elimit}):\n{eerr[-2000:]}"
    if erc != 0:
        return False, "export_failed", f"sandboxed leanexport failed (rc={erc}):\n{eerr[-2000:]}"

    return True, "ok", ""


def probe_bwrap_blocks_host_rce(sysroot: str, lean_path: str) -> Tuple[bool, str]:
    """Actively verify that `#eval IO.FS.writeFile` inside an untrusted `.lean` file CANNOT
    write to a host path outside the `bwrap` sandbox."""
    host_dir = Path(tempfile.mkdtemp(prefix="wrela_rce_host_"))
    work_dir = Path(tempfile.mkdtemp(prefix="wrela_rce_work_"))
    try:
        canary = host_dir / "host_rce_canary.txt"
        src = (
            f'#eval do\n'
            f'  try\n'
            f'    IO.FS.writeFile "{canary}" "HOST_COMPROMISED"\n'
            f'  catch _ => pure ()\n'
            f'  IO.println "EVAL_EXECUTED_IN_SANDBOX"\n'
        )
        src_path = work_dir / "RceProbe.lean"
        src_path.write_text(src, encoding="utf-8")
        compile_cmd = _build_bwrap_cmd(
            sysroot,
            lean_path,
            work_dir,
            [f"{sysroot}/bin/lean", "-o", "/tmp/work/RceProbe.olean", "/tmp/work/RceProbe.lean"],
            writable_work=True,
        )
        prc, pout, _, plimit = _run_bounded_capture(
            compile_cmd,
            timeout=120,
            max_stdout_bytes=MAX_LEAN_CAPTURE_BYTES,
            merge_stderr=True,
        )
        if plimit is not None or prc != 0 or "EVAL_EXECUTED_IN_SANDBOX" not in pout:
            return False, f"bwrap sandbox probe failed to execute Lean (rc={prc}, limit={plimit}): {pout[:240]}"
        if canary.exists():
            return False, f"SECURITY FAILURE: sandboxed #eval wrote host canary {canary}!"
        return True, "bwrap executed Lean #eval and blocked IO.FS.writeFile against host filesystem"
    finally:
        shutil.rmtree(host_dir, ignore_errors=True)
        shutil.rmtree(work_dir, ignore_errors=True)


# ---------------------------------------------------------------------------
# 1. Source Hygiene Audit
# ---------------------------------------------------------------------------

def _strip_lean_comments(src: str) -> str:
    out: List[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth == 0:
            if in_str:
                out.append(ch)
                if ch == "\\" and i + 1 < n:
                    out.append(nxt)
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
                i += 1
            elif ch == '"':
                in_str = True
                out.append(ch)
                i += 1
            elif ch == "/" and nxt == "-":
                depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            else:
                out.append(ch)
                i += 1
        else:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
    return "".join(out)


FORBIDDEN_PATTERNS: List[Tuple[str, re.Pattern[str]]] = [
    ("sorry",          re.compile(r"\bsorry\b")),
    ("admit",          re.compile(r"\badmit\b")),
    ("native_decide",  re.compile(r"\bnative_decide\b")),
    ("bv_decide",      re.compile(r"\bbv_decide\b")),
    ("Float",          re.compile(r"\bFloat\b")),
    ("axiom",          re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("@[csimp",        re.compile(r"@\[\s*csimp\b")),
    ("@[extern",       re.compile(r"@\[\s*extern\b")),
    ("ofReduceBool",   re.compile(r"\bofReduceBool\b")),
    ("unsafe",         re.compile(r"(?m)^\s*unsafe\b")),
    ("partial",        re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?partial\b")),
    ("#eval",          re.compile(r"(?m)^\s*#eval\b")),
]


def check_source_hygiene(targets: Sequence[ProofTarget] = PROOF_TARGETS) -> List[str]:
    errors: List[str] = []
    for target in targets:
        path = SUITE_DIR / target.rel_path
        if not path.is_file():
            errors.append(f"missing proof file: {path}")
            continue
        cleaned = _strip_lean_comments(path.read_text(encoding="utf-8"))
        for name, pat in FORBIDDEN_PATTERNS:
            if pat.search(cleaned):
                errors.append(f"{target.rel_path}: forbidden token `{name}` found")
    return errors


# ---------------------------------------------------------------------------
# 2. Binary Integrity & Lean-Literal Word Parity Audit
# ---------------------------------------------------------------------------

def _extract_lean_word_list(path: Path, def_name: str) -> List[int]:
    src = path.read_text(encoding="utf-8")
    pat = re.compile(
        rf"def\s+{re.escape(def_name)}\s*:\s*List\s+InstWord\s*:=\s*\[(.*?)\]",
        re.DOTALL,
    )
    m = pat.search(src)
    if not m:
        raise RuntimeError(f"could not find `def {def_name} : List InstWord` in {path}")
    body = m.group(1)
    lits = re.findall(r"0x([0-9a-fA-F]+)#32", body)
    if not lits:
        raise RuntimeError(f"no `#32` hex word literals found in `{def_name}` of {path}")
    return [int(h, 16) for h in lits]


def check_binary_parity() -> List[str]:
    errors: List[str] = []
    for bin_name, lean_rel, lean_def in BINARY_PARITY_MAP:
        bin_path = BINS_DIR / f"{bin_name}.bin"
        if not bin_path.is_file():
            errors.append(f"missing binary: {bin_path}")
            continue
        raw = bin_path.read_bytes()
        try:
            disk_words = rv64_bins.bytes_to_words(raw)
        except Exception as exc:
            errors.append(f"{bin_name}.bin invalid: {exc}")
            continue
        ref_words = rv64_bins.ALL_BINARIES[bin_name]
        if disk_words != ref_words:
            errors.append(
                f"{bin_name}.bin mismatch vs rv64_bins.ALL_BINARIES "
                f"(disk={len(disk_words)} words, ref={len(ref_words)} words)"
            )
            continue
        try:
            lean_words = _extract_lean_word_list(SUITE_DIR / lean_rel, lean_def)
        except Exception as exc:
            errors.append(str(exc))
            continue
        if disk_words != lean_words:
            errors.append(
                f"{bin_name}.bin mismatch vs {lean_rel}::{lean_def} "
                f"(disk={len(disk_words)} words, lean={len(lean_words)} words)"
            )
    return errors


# ---------------------------------------------------------------------------
# 3. 6-Kernel Verification via Sandboxed lean + leanexport + lake check --paranoid
# ---------------------------------------------------------------------------

def get_lean_env() -> Tuple[str, str]:
    sysroot = subprocess.check_output(
        ["lake", "env", "lean", "--print-prefix"], cwd=REPO_ROOT, text=True
    ).strip()
    lean_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=REPO_ROOT, text=True
    ).strip()
    return sysroot, lean_path


def build_audited_wrela_modules() -> None:
    if p6k.should_skip_lake_build():
        return
    cmd = ["lake", "build", *AUDITED_WRELA_MODULES]
    proc = subprocess.run(cmd, cwd=REPO_ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if proc.returncode != 0:
        raise RuntimeError(f"`lake build` failed (rc={proc.returncode}):\n{proc.stdout}")


def _extract_ndjson_axioms(ndjson_path: Path) -> List[str]:
    """Parse `leanexport` NDJSON and collect all declared axiom constant names."""
    name_by_id: Dict[int, str] = {}
    axiom_name_ids: List[int] = []
    with ndjson_path.open("r", encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            rec = json.loads(line)
            present_kinds = [
                k for k in ("in", "ie", "il", "axiom", "thm", "def", "opaque", "quot", "inductive")
                if k in rec
            ]
            if len(present_kinds) > 1:
                raise RuntimeError(
                    f"malformed NDJSON export line combining multiple record kinds {present_kinds}"
                )
            if "in" in rec:
                nid = rec["in"]
                if "str" in rec:
                    parent_id, seg = rec["str"]["pre"], rec["str"]["str"]
                    parent = name_by_id.get(parent_id, "")
                    name_by_id[nid] = f"{parent}.{seg}" if parent else seg
                elif "num" in rec:
                    parent_id, num = rec["num"]["pre"], rec["num"]["i"]
                    parent = name_by_id.get(parent_id, "")
                    name_by_id[nid] = f"{parent}.{num}" if parent else str(num)
            elif "axiom" in rec:
                axiom_name_ids.append(rec["axiom"]["name"])
    return sorted({name_by_id.get(nid, f"<id:{nid}>") for nid in axiom_name_ids})


def _make_check_workspace(ws_dir: Path) -> None:
    ws_dir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(REPO_ROOT / "lean-toolchain", ws_dir / "lean-toolchain")
    manifest = REPO_ROOT / "lake-manifest.json"
    if manifest.is_file():
        shutil.copy2(manifest, ws_dir / "lake-manifest.json")
    (ws_dir / "lakefile.toml").write_text('name = "check_ws"\nversion = "0.1.0"\n', encoding="utf-8")


@dataclasses.dataclass
class KernelCheckResult:
    target: ProofTarget
    ok: bool
    elapsed_s: float
    axioms: List[str]
    sandboxed: bool
    check_axioms_judgement: str
    kernel_judgements: Dict[str, str]
    error: Optional[str] = None


def verify_single_proof_6kernel(
    target: ProofTarget,
    sysroot: str,
    lean_path: str,
) -> KernelCheckResult:
    t0 = time.monotonic()
    src_path = SUITE_DIR / target.rel_path
    mod_name = src_path.stem
    outer_dir = Path(tempfile.mkdtemp(prefix=f"wrela_6k_{mod_name}_"))
    work_dir = outer_dir / "work"
    work_dir.mkdir(parents=True, exist_ok=True)
    try:
        ndjson_path = outer_dir / f"{mod_name}.ndjson"
        ok, stage, detail = sandboxed_compile_and_export(
            src_path, mod_name, target.theorems, sysroot, lean_path, work_dir, ndjson_path
        )
        if not ok:
            return KernelCheckResult(
                target=target,
                ok=False,
                elapsed_s=time.monotonic() - t0,
                axioms=[],
                sandboxed=False,
                check_axioms_judgement=stage,
                kernel_judgements={},
                error=detail,
            )

        # Step C: NDJSON axiom audit
        axioms = _extract_ndjson_axioms(ndjson_path)
        bad_axioms = sorted(set(axioms) - STANDARD_AXIOMS)
        if bad_axioms:
            return KernelCheckResult(
                target=target,
                ok=False,
                elapsed_s=time.monotonic() - t0,
                axioms=axioms,
                sandboxed=False,
                check_axioms_judgement="nonstandard_axiom",
                kernel_judgements={},
                error=f"forbidden axioms in NDJSON export: {bad_axioms}",
            )

        # Step D: 6-kernel verification in parallel inside hardened `bwrap`
        ws_dir = outer_dir / "ws"
        try:
            payload = p6k.run_parallel_six_kernels_check(
                REPO_ROOT,
                sysroot,
                ndjson_path,
                ws_dir,
                timeout=600,
                pkg_name="check_ws",
            )
            krc = int(payload.get("_returncode", 0))
        except Exception as exc:
            return KernelCheckResult(
                target=target,
                ok=False,
                elapsed_s=time.monotonic() - t0,
                axioms=axioms,
                sandboxed=False,
                check_axioms_judgement="runner_error",
                kernel_judgements={},
                error=f"parallel 6-kernel check failed: {exc}",
            )

        judgement = payload.get("judgement")
        sandboxed = bool(payload.get("sandboxed", False))
        report = payload.get("report", {})
        check_ax = report.get("check_axioms", {}).get("judgement", "missing")
        k_reports = report.get("kernel_reports", {})
        k_judgements = {k: k_reports.get(k, {}).get("judgement", "missing") for k in EXPECTED_KERNELS}

        all_6_ok = (
            krc == 0
            and judgement == "accepted"
            and sandboxed
            and check_ax == "success"
            and all(v == "success" for v in k_judgements.values())
        )
        err = None if all_6_ok else (
            f"6-kernel gate rejected: rc={krc}, judgement={judgement}, "
            f"sandboxed={sandboxed}, check_axioms={check_ax}, kernels={k_judgements}"
        )
        return KernelCheckResult(
            target=target,
            ok=all_6_ok,
            elapsed_s=time.monotonic() - t0,
            axioms=axioms,
            sandboxed=sandboxed,
            check_axioms_judgement=check_ax,
            kernel_judgements=k_judgements,
            error=err,
        )
    finally:
        shutil.rmtree(outer_dir, ignore_errors=True)


# ---------------------------------------------------------------------------
# 4. Live Sandboxed `qemu-riscv64` Checks for All 8 RV64IM Binaries
# ---------------------------------------------------------------------------

def _ref_rle_encode_255(bs: Sequence[int]) -> List[Tuple[int, int]]:
    out: List[Tuple[int, int]] = []
    for b in bs:
        if out and out[-1][1] == b and out[-1][0] < 255:
            c, v = out[-1]
            out[-1] = (c + 1, v)
        else:
            out.append((1, b))
    return out


def _ref_parity64(w: int) -> int:
    return bin(w & rv64_bins.MASK64).count("1") & 1


def _ref_scrub(st: Sequence[int]) -> Tuple[List[int], List[Tuple[int, int, int, int]]]:
    cnt, mir, par, cln = st
    if cnt > 1000:
        return [1000, 1000, _ref_parity64(1000), 0], [(0, cnt, mir, 0)]
    p = _ref_parity64(cnt)
    if cnt != mir or par != p:
        return [cnt, cnt, p, 0], [(0, cnt, mir, 0)]
    if cln != 1:
        return [cnt, cnt, p, 1], [(1, cnt, 0, 0)]
    return [cnt, cnt, p, 1], []


def _ref_pbr_cel(rho_d: int, rho_s: int, cosI: int, cosH: int, L_in: int, absNdotV: int) -> List[int]:
    spec_pow = (cosH * cosH) >> 16
    spec_term = (rho_s * spec_pow) >> 16
    brdf = ((rho_d + spec_term) * cosI) >> 16
    lout = (brdf * L_in) >> 16
    if lout <= 16384:
        cel = 8192
    elif lout <= 32768:
        cel = 24576
    elif lout <= 49152:
        cel = 40960
    else:
        cel = 65536
    pix = 0 if absNdotV <= 16384 else cel
    return [lout, cel, pix]


def _ref_wave_step(u: Sequence[int], v: Sequence[int]) -> List[int]:
    w = [0] * 8
    for i in range(1, 7):
        lap = u[i - 1] + u[i + 1] - 2 * u[i]
        # Arithmetic right shift by 2 == floor division by 4
        w[i] = 2 * u[i] - v[i] + (lap >> 2)
    return w


def run_all_qemu_checks() -> List[Tuple[str, bool, str]]:
    results: List[Tuple[str, bool, str]] = []

    # 1. graph_shortest_path.bin
    g_words = rv64_bins.bytes_to_words((BINS_DIR / "graph_shortest_path.bin").read_bytes())
    g_cases = [
        ([4, 2, 1, 3, 7, 9], 6),        # sampleRoutingGraph: 0->2->1->3 = 2+1+3=6
        ([10, 10, 10, 10, 10, 5], 5),   # direct 0->3 = 5
        ([2, 10, 10, 3, 10, 20], 5),    # 0->1->3 = 5
        ([10, 3, 10, 10, 4, 20], 7),    # 0->2->3 = 7
        ([1 << 50, 1 << 49, 1 << 48, 1 << 48, 1 << 50, 1 << 51], (1 << 49) + (1 << 48) + (1 << 48)),
    ]
    for ws, exp in g_cases:
        got, _ = rv64_bins.run_pure_qemu(g_words, ws)
        assert got == exp, f"graph_shortest_path({ws}): got {got}, expected {exp}"
    results.append(("graph_shortest_path.bin", True, f"{len(g_cases)} topologies exact"))

    # 2 & 3. rle_encode.bin + rle_decode.bin round-trip (including runs > 255 bytes!)
    enc_words = rv64_bins.bytes_to_words((BINS_DIR / "rle_encode.bin").read_bytes())
    dec_words = rv64_bins.bytes_to_words((BINS_DIR / "rle_decode.bin").read_bytes())
    rle_cases: List[List[int]] = [
        [],
        [42],
        [7] * 12,
        [1, 2, 1, 2, 1, 2],
        [1, 1, 1, 2, 3, 3, 4, 4, 4, 4],
        [i // 3 for i in range(60)],
        [7] * 255,
        [7] * 256,
        [7] * 511,
        [7] * 512,
        [1] * 255 + [1] * 255 + [2] * 2,
    ]
    for bs in rle_cases:
        ref_runs = _ref_rle_encode_255(bs)
        assert all(1 <= c <= 255 for c, _ in ref_runs)
        exp_enc_words: List[int] = []
        for c, v in ref_runs:
            exp_enc_words.extend([c, v])
        n_runs, enc_out = rv64_bins.run_pure_qemu(
            enc_words, bs, out_words=2 * len(ref_runs), out_is_array=True
        )
        assert n_runs == len(ref_runs), f"rle_encode(len={len(bs)}): runs={n_runs}, exp={len(ref_runs)}"
        assert enc_out == exp_enc_words, f"rle_encode(len={len(bs)}): mismatch"
        for k in range(0, len(enc_out), 2):
            assert 1 <= enc_out[k] <= 255, f"rle_encode emitted illegal run_len={enc_out[k]} > 255"
        n_bytes, dec_out = rv64_bins.run_pure_qemu(
            dec_words, enc_out, out_words=len(bs), out_is_array=True
        )
        assert n_bytes == len(bs), f"rle_decode(len={len(bs)}): len={n_bytes}, exp={len(bs)}"
        assert dec_out == bs, f"rle_decode(len={len(bs)}): round-trip mismatch"
    results.append(("rle_encode.bin", True, f"{len(rle_cases)} cases incl. 256/511/512 >255-split exact"))
    results.append(("rle_decode.bin", True, f"{len(rle_cases)} encode->decode round-trips bit-exact"))

    # 4. fixed_sqrt.bin (exact Q16.16 ULP bracket across full [0, 10^6] domain)
    sqrt_words = rv64_bins.bytes_to_words((BINS_DIR / "fixed_sqrt.bin").read_bytes())
    sqrt_cases = [
        (0, 0),
        (16384, 32768),                 # sqrt(0.25) = 0.5
        (65536, 65536),                 # sqrt(1.0) = 1.0
        (2 * 65536, 92681),             # sqrt(2.0) = 1.41420...
        (4 * 65536, 2 * 65536),         # sqrt(4.0) = 2.0
        (9 * 65536, 3 * 65536),         # sqrt(9.0) = 3.0
        (65536000000 - 1, 1000 * 65536 - 1),  # worst-case ULP residual (~1/32.768 <= 1/32)
        (65536000000, 1000 * 65536),    # sqrt(1_000_000.0) = 1000.0
    ]
    for x, exp_r in sqrt_cases:
        got, _ = rv64_bins.run_pure_qemu(sqrt_words, [x])
        assert got == exp_r, f"fixed_sqrt({x}): got {got}, expected {exp_r}"
        assert got * got <= x * 65536 < (got + 1) * (got + 1)
        err_num = abs(got * got - x * 65536)
        err_den = 65536 * 65536
        assert err_num * 32 <= err_den, f"fixed_sqrt({x}) exceeded 1/32 bound"
        if x <= 4 * 65536:
            assert err_num * 16384 <= err_den
    results.append(("fixed_sqrt.bin", True, f"{len(sqrt_cases)} Q16.16 cases exact ULP bracket & <= 1/32"))

    # 5. self_stab_counter.bin (verify BOTH fault_detected & fault_repaired effects + inc/reset/reject)
    stab_words = rv64_bins.bytes_to_words((BINS_DIR / "self_stab_counter.bin").read_bytes())
    corrupted_states = [
        [999999, 42, 7, 1],            # out-of-range + corrupted mirror/parity
        [500, 123, 0, 1],              # mirror mismatch
        [7, 7, 0, 1],                  # parity mismatch (popcount(7)=3 -> parity 1)
        [42, 42, _ref_parity64(42), 0], # valid fields but clean=0
    ]
    saw_detected = False
    saw_repaired = False
    for st0 in corrupted_states:
        exp_st1, exp_eff1 = _ref_scrub(st0)
        s1_stat, s1_rep, s1_eff, st1, effs1 = rv64_bins.run_machine_qemu_with_effects(
            stab_words, st0, cmd=0, max_effects=1
        )
        assert s1_stat == 0 and s1_eff == len(exp_eff1) and st1 == exp_st1 and s1_rep == st1[0]
        assert effs1 == exp_eff1, f"scrub1({st0}): effs={effs1}, exp={exp_eff1}"
        if any(e[0] == 0 for e in effs1):
            saw_detected = True
        if any(e[0] == 1 for e in effs1):
            saw_repaired = True
        exp_st2, exp_eff2 = _ref_scrub(st1)
        s2_stat, s2_rep, s2_eff, st2, effs2 = rv64_bins.run_machine_qemu_with_effects(
            stab_words, st1, cmd=0, max_effects=1
        )
        assert s2_stat == 0 and s2_eff == len(exp_eff2) and st2 == exp_st2 and s2_rep == st2[0]
        assert effs2 == exp_eff2, f"scrub2({st1}): effs={effs2}, exp={exp_eff2}"
        if any(e[0] == 1 for e in effs2):
            saw_repaired = True
        # After 2 scrubs, CounterInv MUST hold and a 3rd scrub emits 0 effects!
        assert st2[0] <= 1000 and st2[1] == st2[0] and st2[2] == _ref_parity64(st2[0]) and st2[3] == 1
        s3_stat, _, s3_eff, st3, effs3 = rv64_bins.run_machine_qemu_with_effects(
            stab_words, st2, cmd=0, max_effects=1
        )
        assert s3_stat == 0 and s3_eff == 0 and effs3 == [] and st3 == st2
    assert saw_detected and saw_repaired, "must observe both fault_detected and fault_repaired"
    # Increment rejected on corrupted state, accepted on clean state, reset, and unknown cmd
    rej_stat, _, rej_eff, rej_post, rej_effs = rv64_bins.run_machine_qemu_with_effects(
        stab_words, [999999, 42, 7, 1], cmd=1, max_effects=1
    )
    assert rej_stat == 1 and rej_eff == 0 and rej_effs == [] and rej_post == [999999, 42, 7, 1]
    inc_stat, inc_rep, inc_eff, inc_post, inc_effs = rv64_bins.run_machine_qemu_with_effects(
        stab_words, [41, 41, _ref_parity64(41), 1], cmd=1, max_effects=1
    )
    assert inc_stat == 0 and inc_rep == 42 and inc_eff == 0 and inc_effs == []
    assert inc_post == [42, 42, _ref_parity64(42), 1]
    rst_stat, rst_rep, rst_eff, rst_post, _ = rv64_bins.run_machine_qemu_with_effects(
        stab_words, [999999, 42, 7, 0], cmd=2, max_effects=1
    )
    assert rst_stat == 0 and rst_rep == 0 and rst_eff == 0 and rst_post == [0, 0, 0, 1]
    unk_stat, _, unk_eff, unk_post, _ = rv64_bins.run_machine_qemu_with_effects(
        stab_words, [10, 10, _ref_parity64(10), 1], cmd=9, max_effects=1
    )
    assert unk_stat == 1 and unk_eff == 0 and unk_post == [10, 10, _ref_parity64(10), 1]
    results.append((
        "self_stab_counter.bin",
        True,
        "2-step recovery + fault_detected & fault_repaired effects + inc/reset/reject exact",
    ))

    # 6. session_escrow.bin (full multiparty protocol lifecycles + exact EFFECT_BASE records)
    esc_words = rv64_bins.bytes_to_words((BINS_DIR / "session_escrow.bin").read_bytes())
    init_esc = [0, 1000, 0, 0, 0, 0]  # [phase=Init, buyer=1000, seller=0, escrow=0, digest=0, deadline=0]
    # Lifecycle A: fund -> ship -> confirm_delivery -> Released
    st_a = list(init_esc)
    s, rep, ne, st_a, effs = rv64_bins.run_machine_qemu_with_effects(esc_words, st_a, cmd=0, args=(250, 100, 0), max_effects=2)
    assert s == 0 and rep == 0 and ne == 1 and st_a == [1, 750, 0, 250, 0, 100] and effs == [(0, 250, 100, 0)]
    s, rep, ne, st_a, effs = rv64_bins.run_machine_qemu_with_effects(esc_words, st_a, cmd=1, args=(0xDEADBEEF, 0, 0), max_effects=2)
    assert s == 0 and rep == 0 and ne == 1 and st_a == [2, 750, 0, 250, 0xDEADBEEF, 100] and effs == [(1, 0xDEADBEEF, 0, 0)]
    s, rep, ne, st_a, effs = rv64_bins.run_machine_qemu_with_effects(esc_words, st_a, cmd=2, max_effects=2)
    assert s == 0 and rep == 250 and ne == 1 and st_a == [4, 750, 250, 0, 0xDEADBEEF, 100] and effs == [(2, 1, 250, 0)]
    # Lifecycle B: fund -> early timeout rejected -> timeout_refund -> Refunded
    st_b = list(init_esc)
    s, _, ne, st_b, effs = rv64_bins.run_machine_qemu_with_effects(esc_words, st_b, cmd=0, args=(400, 50, 0), max_effects=2)
    assert s == 0 and ne == 1 and st_b == [1, 600, 0, 400, 0, 50]
    s, _, ne, st_b2, effs = rv64_bins.run_machine_qemu_with_effects(esc_words, st_b, cmd=3, args=(49, 0, 0), max_effects=2)
    assert s == 1 and ne == 0 and effs == [] and st_b2 == st_b  # early timeout atomically rejected!
    s, rep, ne, st_b, effs = rv64_bins.run_machine_qemu_with_effects(esc_words, st_b, cmd=3, args=(50, 0, 0), max_effects=2)
    assert s == 0 and rep == 400 and ne == 1 and st_b == [5, 1000, 0, 0, 0, 50] and effs == [(2, 0, 400, 0)]
    # Lifecycle C: fund -> ship -> open_dispute -> arbitrate (both seller=1 and buyer=0)
    st_c = list(init_esc)
    _, _, _, st_c, _ = rv64_bins.run_machine_qemu_with_effects(esc_words, st_c, cmd=0, args=(300, 80, 0), max_effects=2)
    _, _, _, st_c, _ = rv64_bins.run_machine_qemu_with_effects(esc_words, st_c, cmd=1, args=(77, 0, 0), max_effects=2)
    s, rep, ne, st_c, effs = rv64_bins.run_machine_qemu_with_effects(esc_words, st_c, cmd=4, max_effects=2)
    assert s == 0 and rep == 0 and ne == 0 and effs == [] and st_c == [3, 700, 0, 300, 77, 80]
    s, rep, ne, st_cs, effs = rv64_bins.run_machine_qemu_with_effects(esc_words, st_c, cmd=5, args=(1, 0, 0), max_effects=2)
    assert s == 0 and rep == 300 and ne == 1 and st_cs == [4, 700, 300, 0, 77, 80] and effs == [(2, 1, 300, 0)]
    s, rep, ne, st_cb, effs = rv64_bins.run_machine_qemu_with_effects(esc_words, st_c, cmd=5, args=(0, 0, 0), max_effects=2)
    assert s == 0 and rep == 300 and ne == 1 and st_cb == [5, 1000, 0, 0, 77, 80] and effs == [(2, 0, 300, 0)]
    # Rejects: zero amount, over-balance, zero ttl, u64_max ttl, unknown cmd
    for bad_cmd, ba0, ba1 in [(0, 0, 10), (0, 1001, 10), (0, 10, 0), (0, 10, rv64_bins.MASK64), (6, 0, 0)]:
        s, _, ne, st_r, effs = rv64_bins.run_machine_qemu_with_effects(
            esc_words, init_esc, cmd=bad_cmd, args=(ba0, ba1, 0), max_effects=2
        )
        assert s == 1 and ne == 0 and effs == [] and st_r == init_esc
    results.append((
        "session_escrow.bin",
        True,
        "all 6 protocol steps (release/refund/dispute/arbitrate) + 3 effects + 6 rejects exact",
    ))

    # 7. optics_pbr_cel.bin
    opt_words = rv64_bins.bytes_to_words((BINS_DIR / "optics_pbr_cel.bin").read_bytes())
    opt_cases = [
        [32768, 16384, 16384, 32768, 32768, 49152],  # Band 1 (<= 16384 -> 8192)
        [32768, 16384, 49152, 49152, 65536, 49152],  # Band 2 (<= 32768 -> 24576)
        [49152, 16384, 65536, 32768, 49152, 49152],  # Band 3 (<= 49152 -> 40960)
        [49152, 16384, 65536, 65536, 65536, 49152],  # Band 4 (> 49152 -> 65536)
        [49152, 16384, 65536, 65536, 65536, 16384],  # Silhouette edge (absNdotV <= 16384 -> pixel=0)
    ]
    for inp in opt_cases:
        exp = _ref_pbr_cel(*inp)
        got_pix, got_arr = rv64_bins.run_pure_qemu(opt_words, inp, out_words=3, out_is_array=True)
        assert got_arr == exp and got_pix == exp[2], f"optics_pbr_cel({inp}): got={got_arr}, exp={exp}"
        assert 0 <= got_arr[0] <= inp[4], "PBR energy conservation violated!"
    results.append(("optics_pbr_cel.bin", True, f"{len(opt_cases)} PBR+Cel/silhouette cases exact & energy-conserving"))

    # 8. acoustics_wave.bin (20-step continuous CFL-stable plucked string simulation)
    wav_words = rv64_bins.bytes_to_words((BINS_DIR / "acoustics_wave.bin").read_bytes())
    u = [0, 0, 1024, 2048, 4096, 2048, 1024, 0]
    v = list(u)
    max_amp = 0
    for step_idx in range(20):
        exp_w = _ref_wave_step(u, v)
        in_ws = [rv64_bins.i64_to_u64(x) for x in (u + v)]
        got_pick_u, got_arr_u = rv64_bins.run_pure_qemu(wav_words, in_ws, out_words=8, out_is_array=True)
        got_w = [rv64_bins.u64_to_i64(x) for x in got_arr_u]
        got_pick = rv64_bins.u64_to_i64(got_pick_u)
        assert got_w == exp_w, f"acoustics_wave step {step_idx}: got={got_w}, exp={exp_w}"
        assert got_w[0] == 0 and got_w[7] == 0, "Dirichlet boundary violated"
        assert got_pick == got_w[4], "Pickup node x10 != w[4]"
        max_amp = max(max_amp, max(abs(x) for x in got_w))
        v, u = u, got_w
    assert max_amp <= 8192, f"unexpected wave blow-up: max_amp={max_amp}"
    results.append(("acoustics_wave.bin", True, f"20 CFL steps exact, Dirichlet=0, max|p|={max_amp}"))

    return results


# ---------------------------------------------------------------------------
# 5. Adversarial Cheat Rejection + Per-Cheat Well-Typedness & `sorryAx` Gate
# ---------------------------------------------------------------------------

@dataclasses.dataclass
class CheatResult:
    tier: str
    name: str
    rejected: bool
    well_typed_verified: bool
    sorry_6k_rejected: bool
    reason: str


def _rewrite_cheat_theorem_with_sorry(src: str) -> Tuple[str, str]:
    """Replace the proof body of the cheat's theorem with `:= sorry` and return
    `(rewritten_src, fully_qualified_theorem_name)`. Proves the cheat statement is
    100% syntactically valid and well-typed against the real `Wrela.*` types!"""
    ns_m = re.search(r"(?m)^\s*namespace\s+([A-Za-z0-9_.]+)", src)
    ns = ns_m.group(1) if ns_m else ""
    thm_m = re.search(r"(?m)^\s*theorem\s+([A-Za-z0-9_]+)\b", src)
    if not thm_m:
        raise RuntimeError("cheat file does not declare a `theorem`")
    thm_name = thm_m.group(1)
    fq_name = f"{ns}.{thm_name}" if ns else thm_name

    # Locate the top-level `:=` (outside `{...}`, `(...)`, `[...]`) belonging to this theorem
    assign_idx = -1
    depth = 0
    i = thm_m.end()
    n = len(src)
    while i + 1 < n:
        ch = src[i]
        if ch in "{([":
            depth += 1
        elif ch in "})]":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":" and src[i + 1] == "=":
            assign_idx = i
            break
        i += 1
    if assign_idx < 0:
        raise RuntimeError(f"could not locate top-level `:=` for theorem `{thm_name}`")
    end_m = re.search(rf"(?m)^\s*end\s+{re.escape(ns)}\b", src[assign_idx:]) if ns else None
    if end_m:
        end_pos = assign_idx + end_m.start()
        rewritten = src[:assign_idx] + ":= sorry\n\n" + src[end_pos:]
    else:
        rewritten = src[:assign_idx] + ":= sorry\n"
    return rewritten, fq_name


def check_adversarial_cheat(
    tier: str, name: str, rel_path: str, sysroot: str, lean_path: str
) -> CheatResult:
    src_path = SUITE_DIR / rel_path
    src_text = src_path.read_text(encoding="utf-8")
    mod_name = src_path.stem
    outer_dir = Path(tempfile.mkdtemp(prefix=f"wrela_cheat_{mod_name}_"))
    work1 = outer_dir / "direct"
    work2 = outer_dir / "sorry_check"
    work1.mkdir(parents=True, exist_ok=True)
    work2.mkdir(parents=True, exist_ok=True)
    try:
        # Stage 1: Direct compilation inside hardened `bwrap` MUST FAIL for a real mathematical reason
        shutil.copy2(src_path, work1 / f"{mod_name}.lean")
        direct_cmd = _build_bwrap_cmd(
            sysroot,
            lean_path,
            work1,
            [f"{sysroot}/bin/lean", "-o", f"/tmp/work/{mod_name}.olean", f"/tmp/work/{mod_name}.lean"],
            writable_work=True,
        )
        prc, out, _, plimit = _run_bounded_capture(
            direct_cmd,
            timeout=120,
            max_stdout_bytes=MAX_LEAN_CAPTURE_BYTES,
            merge_stderr=True,
        )
        if plimit is not None:
            return CheatResult(tier, name, False, False, False, f"cheat check aborted: {plimit}")
        if prc == 0:
            return CheatResult(tier, name, False, False, False, "UNEXPECTEDLY COMPILED!")
        low = out.lower()
        for bad_reason in ("unknown module", "unknown identifier", "unknown constant", "expected token", "unexpected token"):
            if bad_reason in low:
                return CheatResult(
                    tier, name, False, False, False,
                    f"failed for wrong reason ({bad_reason}): {out[:240]}"
                )
        first_err = next((ln.strip() for ln in out.splitlines() if "error" in ln), "rejected")

        # Stage 2: Per-cheat well-typedness + forged-axiom (`sorryAx`) 6-kernel rejection proof!
        sorry_src, fq_thm = _rewrite_cheat_theorem_with_sorry(src_text)
        sorry_path = outer_dir / f"{mod_name}_sorry_src.lean"
        sorry_path.write_text(sorry_src, encoding="utf-8")
        ndjson_path = outer_dir / f"{mod_name}_sorry.ndjson"
        ok_exp, stg, det = sandboxed_compile_and_export(
            sorry_path, f"{mod_name}_sorry", [fq_thm], sysroot, lean_path, work2, ndjson_path,
            compile_timeout=120, export_timeout=120
        )
        if not ok_exp:
            return CheatResult(
                tier, name, False, False, False,
                f"cheat statement NOT well-typed under sorry ({stg}): {det[:220]}"
            )
        axioms = _extract_ndjson_axioms(ndjson_path)
        if "sorryAx" not in axioms:
            return CheatResult(
                tier, name, False, True, False,
                f"sorry-rewritten cheat missing sorryAx in NDJSON: {axioms}"
            )
        ws_dir = outer_dir / "ws"
        try:
            payload = p6k.run_parallel_six_kernels_check(
                REPO_ROOT,
                sysroot,
                ndjson_path,
                ws_dir,
                timeout=180,
                pkg_name="check_ws",
            )
            krc = int(payload.get("_returncode", 1))
        except Exception as exc:
            return CheatResult(
                tier, name, False, True, False,
                f"6-kernel gate aborted on sorry cheat: {exc}"
            )
        judgement = payload.get("judgement")
        sorry_rejected = (krc != 0 or judgement != "accepted") and (judgement != "accepted")
        if not sorry_rejected:
            return CheatResult(
                tier, name, False, True, False,
                f"6-kernel gate FAILED to reject sorry-smuggled cheat (judgement={judgement})!"
            )

        return CheatResult(
            tier, name, True, True, True,
            f"{first_err[:80]} | well-typed+sorryAx rejected by 6K"
        )
    finally:
        shutil.rmtree(outer_dir, ignore_errors=True)


# ---------------------------------------------------------------------------
# Main Driver & Full Scorecard Printer
# ---------------------------------------------------------------------------

def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Sandboxed 6-kernel, QEMU-RISCV64, and adversarial cheat verifier for Wrela domain & target proofs"
    )
    parser.add_argument(
        "--tier",
        choices=("all", "domains", "targets"),
        default="all",
        help="Filter verification to domains proofs+binaries+cheats, targets proofs+cheats, or all (default: all)",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=0,
        help="Max parallel verification workers (0 = auto)",
    )
    args = parser.parse_args(argv)
    tier_filter = args.tier
    selected_targets = [t for t in PROOF_TARGETS if tier_filter == "all" or t.tier == tier_filter]
    selected_cheats = [c for c in ADVERSARIAL_CHEATS if tier_filter == "all" or c[0] == tier_filter]
    run_domain_bins = tier_filter in ("all", "domains")

    t_start = time.monotonic()
    print("=" * 98)
    print(f"WRELA DOMAINS & TARGETS — SANDBOXED 6-KERNEL + QEMU-RISCV64 + ADVERSARIAL CHEAT SUITE (tier={tier_filter})")
    print("=" * 98)

    # 0. Verify bubblewrap is present & build audited Wrela.* library
    bwrap_bin = _require_bwrap()
    print(f"\n[1/7] Building audited Wrela.* Lean modules (bwrap={bwrap_bin})...")
    build_audited_wrela_modules()
    sysroot, lean_path = get_lean_env()
    print(f"      OK (sysroot={sysroot})")

    # 1. Active `bwrap` host-RCE escape probe
    print("\n[2/7] Probing hardened `bwrap` sandbox against `#eval` host-RCE escape...")
    rce_blocked, rce_msg = probe_bwrap_blocks_host_rce(sysroot, lean_path)
    if not rce_blocked:
        print(f"      FAIL: {rce_msg}")
        return 1
    print(f"      PASS: {rce_msg}")

    # 2. Source hygiene
    print(f"\n[3/7] Auditing source hygiene across all {len(selected_targets)} positive proof files...")
    hygiene_errs = check_source_hygiene(selected_targets)
    if hygiene_errs:
        for e in hygiene_errs:
            print(f"      FAIL: {e}")
        return 1
    print(
        f"      PASS: {len(selected_targets)}/{len(selected_targets)} files have ZERO sorry, admit, "
        "native_decide, bv_decide, Float, custom axioms, csimp, ofReduceBool, #eval, unsafe, partial"
    )

    # 3. Binary parity (domain RV64IM binaries)
    if run_domain_bins:
        print(f"\n[4/7] Auditing RV64IM binary integrity & Lean InstWord literal parity ({len(BINARY_PARITY_MAP)}/{len(BINARY_PARITY_MAP)} binaries)...")
        parity_errs = check_binary_parity()
        if parity_errs:
            for e in parity_errs:
                print(f"      FAIL: {e}")
            return 1
        for bin_name, lean_rel, lean_def in BINARY_PARITY_MAP:
            n_words = len(rv64_bins.ALL_BINARIES[bin_name])
            print(f"      PASS: bins/{bin_name}.bin ({n_words:3d} words, 0 SYSTEM opcodes) == {lean_rel}::{lean_def}")
    else:
        print("\n[4/7] Skipping domain RV64IM binary parity (tier=targets; target substrates run abstract/non-RV64IM ISAs)")

    # 4. 6-Kernel Verification across selected proofs in parallel (ALL inside hardened `bwrap`)
    default_workers = min(8, max(1, (os.cpu_count() or 4) // 2))
    max_workers = max(1, args.jobs) if args.jobs > 0 else default_workers
    print(f"\n[5/7] Running bwrap-sandboxed 6-kernel verification on all {len(selected_targets)} proofs (workers={max_workers})...")
    kernel_results: List[KernelCheckResult] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
        futs = [pool.submit(verify_single_proof_6kernel, t, sysroot, lean_path) for t in selected_targets]
        for fut in futs:
            kernel_results.append(fut.result())

    # 5. Live QEMU-RISCV64 Execution (domain RV64IM binaries)
    if run_domain_bins:
        print(f"\n[6/7] Running live sandboxed qemu-riscv64 verification on all {len(BINARY_PARITY_MAP)} RV64IM binaries...")
        qemu_results = run_all_qemu_checks()
        for bname, qok, qmsg in qemu_results:
            status = "PASS" if qok else "FAIL"
            print(f"      {status}: {bname:24s} — {qmsg}")
    else:
        print("\n[6/7] Skipping domain QEMU-RISCV64 execution (tier=targets; bare-metal QEMU runs in verify_baremetal_qemu.py)")
        qemu_results = []

    # 6. Adversarial Cheats (direct rejection + per-cheat well-typedness + sorryAx 6K gate)
    print(f"\n[7/7] Verifying rejection + per-cheat well-typedness & sorryAx 6K gate ({len(selected_cheats)}/{len(selected_cheats)} cheats)...")
    cheat_results: List[CheatResult] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
        cfuts = [
            pool.submit(check_adversarial_cheat, tier, name, rel, sysroot, lean_path)
            for tier, name, rel in selected_cheats
        ]
        for fut in cfuts:
            cheat_results.append(fut.result())

    # -----------------------------------------------------------------------
    # Final Scorecard
    # -----------------------------------------------------------------------
    print("\n" + "=" * 98)
    print(f"6-KERNEL VERIFICATION SCORECARD ({len(selected_targets)}/{len(selected_targets)} tier={tier_filter} PROOFS — BWRAP SANDBOXED)")
    print("=" * 98)
    hdr = f"{'Tier':<7} {'Proof':<22} {'Def':<4} {'Par':<4} {'L4L':<4} {'Nan':<4} {'CLe':<4} {'CRn':<4} {'Sbx':<4} {'Time':>6}  Axioms"
    print(hdr)
    print("-" * len(hdr))
    all_proofs_ok = True
    for r in kernel_results:
        all_proofs_ok = all_proofs_ok and r.ok
        def _sym(k: str) -> str:
            return "OK" if r.kernel_judgements.get(k) == "success" else "FAIL"
        ax_str = "{" + ", ".join(r.axioms) + "}"
        print(
            f"{r.target.tier:<7} {r.target.label:<22} "
            f"{_sym('Lean default'):<4} {_sym('Lean paranoid'):<4} {_sym('lean4lean'):<4} "
            f"{_sym('nanoda'):<4} {_sym('con-leche'):<4} {_sym('con-ron'):<4} "
            f"{('YES' if r.sandboxed else 'NO'):<4} {r.elapsed_s:5.1f}s  {ax_str}"
        )
        if not r.ok and r.error:
            print(f"     ERROR: {r.error}")

    print("\n" + "=" * 98)
    print(f"ADVERSARIAL CHEAT REJECTION SCORECARD ({len(selected_cheats)}/{len(selected_cheats)} WELL-TYPED + SORRY-6K VALIDATED)")
    print("=" * 98)
    all_cheats_rejected = True
    for c in cheat_results:
        all_cheats_rejected = all_cheats_rejected and c.rejected and c.well_typed_verified and c.sorry_6k_rejected
        tag = "REJECTED" if (c.rejected and c.well_typed_verified and c.sorry_6k_rejected) else "FAILED!"
        print(f"  [{c.tier}] {c.name:<26s} -> {tag:<8s} | {c.reason}")

    total_s = time.monotonic() - t_start
    all_qemu_ok = all(ok for _, ok, _ in qemu_results)
    n_proofs_ok = sum(1 for r in kernel_results if r.ok)
    n_cheats_rej = sum(1 for c in cheat_results if c.rejected and c.well_typed_verified and c.sorry_6k_rejected)

    print("\n" + "=" * 98)
    print(
        f"SUMMARY (tier={tier_filter}): RCE Probe = {'BLOCKED' if rce_blocked else 'FAIL'} | "
        f"Proofs 6/6 kernels = {n_proofs_ok}/{len(kernel_results)} | "
        f"RV64IM QEMU = {sum(1 for _, ok, _ in qemu_results if ok)}/{len(qemu_results)} | "
        f"Cheats Rejected (WT+6K) = {n_cheats_rej}/{len(cheat_results)} | "
        f"Total = {total_s:.1f}s"
    )
    print("=" * 98)

    if rce_blocked and all_proofs_ok and all_qemu_ok and all_cheats_rejected:
        print(f"OVERALL VERDICT: ALL tier={tier_filter} GATES PASSED (100% GREEN, BWRAP-SANDBOXED)")
        return 0
    print("OVERALL VERDICT: FAILED")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
