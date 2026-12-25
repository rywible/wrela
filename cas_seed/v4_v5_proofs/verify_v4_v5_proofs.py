#!/usr/bin/env python3
"""Complete 6-kernel, RV64IM QEMU, and adversarial cheat verification harness
for the Wrela v4 (AC 3) & v5+ (AC 4) realization suite (`cas_seed/v4_v5_proofs/`).

Verifies:
  1. Source hygiene across all 15 positive Lean proofs (zero sorry/admit/native_decide/bv_decide/Float/custom axioms).
  2. Exact byte-for-byte parity between all 7 on-disk RV64IM `.bin` files, `rv64_bins.ALL_BINARIES`,
     and the 32-bit `InstWord` literals embedded in the corresponding Lean proofs (zero SYSTEM 0x73 opcodes).
  3. Compilation, `leanexport` cone export, NDJSON axiom audit (strictly <= {propext, Quot.sound, Classical.choice}),
     and **6/6 independent kernel acceptance** (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`,
     `con-leche`, `con-ron`) via `lake check --paranoid --json --from-export` for ALL 15 positive proofs.
  4. Live sandboxed `qemu-riscv64` execution of ALL 7 RV64IM binaries across comprehensive test vectors.
  5. Strict rejection of ALL 8 adversarial cheats (both direct Lean rejection and `sorry`-smuggling 6-kernel gate rejection).

Run on the heavy remote VM:
    wrela-gcp-exec -- python3 cas_seed/v4_v5_proofs/verify_v4_v5_proofs.py
"""

from __future__ import annotations

import concurrent.futures
import dataclasses
import json
import os
import re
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

import rv64_bins  # noqa: E402

# ---------------------------------------------------------------------------
# Constants: Audited Wrela Modules, 29 leanexport Specials, 6 Kernels
# ---------------------------------------------------------------------------

AUDITED_WRELA_MODULES: List[str] = [
    "Wrela.Constitution.Bridge",
    "Wrela.Core.DataAndStreams",
    "Wrela.Core.RelationsAndOwnership",
    "Wrela.Core.HyperProbReflect",
    "Wrela.Vocab.Physics",
    "Wrela.Semantics.Reversible",
    "Wrela.Semantics.PopulationCrn",
    "Wrela.Isa.CheriRv64",
    "Wrela.Isa.HybridOde",
    "Wrela.Isa.Spiking",
    "Wrela.Isa.Quantum",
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
    tier: str          # "v4" or "v5"
    label: str
    rel_path: str
    theorems: List[str]


PROOF_TARGETS: List[ProofTarget] = [
    # ---- v4 AC 3 (8 proof modules) ----
    ProofTarget(
        tier="v4",
        label="graph_shortest_path",
        rel_path="v4/GraphShortestPathProof.lean",
        theorems=[
            "WrelaV4V5.GraphShortestPath.routingGraph_hasShortestPath",
            "WrelaV4V5.GraphShortestPath.graph_shortest_path_rv64_exact",
            "WrelaV4V5.GraphShortestPath.graph_shortest_path_rv64_optimal",
            "WrelaV4V5.GraphShortestPath.graph_shortest_path_sample_optimal",
        ],
    ),
    ProofTarget(
        tier="v4",
        label="rle_codec",
        rel_path="v4/RleCodecProof.lean",
        theorems=[
            "WrelaV4V5.RleCodec.rle_birel_roundTripSound",
            "WrelaV4V5.RleCodec.rle_birel_symm_roundTripSound",
            "WrelaV4V5.RleCodec.rle_encode_rv64_exact",
            "WrelaV4V5.RleCodec.rle_decode_rv64_exact",
            "WrelaV4V5.RleCodec.rle_rv64_roundtrip_sound",
        ],
    ),
    ProofTarget(
        tier="v4",
        label="linear_dma_buffer",
        rel_path="v4/LinearDmaBufferProof.lean",
        theorems=[
            "WrelaV4V5.LinearDmaBuffer.dma_ring_slots_pairwise_disjoint",
            "WrelaV4V5.LinearDmaBuffer.dma_ring_init_inv",
            "WrelaV4V5.LinearDmaBuffer.linear_dma_lifecycle_verified",
            "WrelaV4V5.LinearDmaBuffer.linear_dma_fill_frame_safe",
            "WrelaV4V5.LinearDmaBuffer.dma_double_use_impossible",
            "WrelaV4V5.LinearDmaBuffer.dma_leak_impossible",
        ],
    ),
    ProofTarget(
        tier="v4",
        label="fixed_sqrt",
        rel_path="v4/FixedSqrtProof.lean",
        theorems=[
            "WrelaV4V5.FixedSqrt.fixed_sqrt_rv64_exact",
            "WrelaV4V5.FixedSqrt.fixed_sqrt_tight_realBound",
            "WrelaV4V5.FixedSqrt.fixed_sqrt_rv64_realBound",
            "WrelaV4V5.FixedSqrt.fixed_sqrt_rv64_spec_precision",
            "WrelaV4V5.FixedSqrt.fixed_sqrt_monotone",
        ],
    ),
    ProofTarget(
        tier="v4",
        label="self_stab_counter",
        rel_path="v4/SelfStabCounterProof.lean",
        theorems=[
            "WrelaV4V5.SelfStabCounter.self_stab_counter_recover_within_2_steps",
            "WrelaV4V5.SelfStabCounter.self_stab_counter_not_1_step",
            "WrelaV4V5.SelfStabCounter.self_stab_counter_rv64_scrub",
            "WrelaV4V5.SelfStabCounter.self_stab_counter_rv64_two_step_recovery",
            "WrelaV4V5.SelfStabCounter.self_stab_counter_rv64_reset",
        ],
    ),
    ProofTarget(
        tier="v4",
        label="optics_pbr_cel",
        rel_path="v4/OpticsPbrCelProof.lean",
        theorems=[
            "WrelaV4V5.OpticsPbrCel.optics_pbr_brdf_energy_conserving",
            "WrelaV4V5.OpticsPbrCel.cel_quantize_monotone_verified",
            "WrelaV4V5.OpticsPbrCel.squash_stretch_volume_conserved_verified",
            "WrelaV4V5.OpticsPbrCel.fixedPbrLout_energy_conserving",
            "WrelaV4V5.OpticsPbrCel.fixedPbrLout_le_exact_radiance",
            "WrelaV4V5.OpticsPbrCel.optics_pbr_cel_rv64_verified",
        ],
    ),
    ProofTarget(
        tier="v4",
        label="acoustics_wave",
        rel_path="v4/AcousticsWaveProof.lean",
        theorems=[
            "WrelaV4V5.AcousticsWave.waveParamsN6_courant_eq",
            "WrelaV4V5.AcousticsWave.acoustics_wave_cfl_stable_verified",
            "WrelaV4V5.AcousticsWave.acoustics_wave_rv64_exact",
            "WrelaV4V5.AcousticsWave.waveCellBV_realBound_waveStep1D",
        ],
    ),
    ProofTarget(
        tier="v4",
        label="delegated_cert",
        rel_path="v4/DelegatedCertProof.lean",
        theorems=[
            "WrelaV4V5.DelegatedCert.routingCertVerifier_sound",
            "WrelaV4V5.DelegatedCert.localRoutingFallback_sound",
            "WrelaV4V5.DelegatedCert.delegated_routing_satisfies_host_spec",
            "WrelaV4V5.DelegatedCert.delegated_routing_with_fallback_sound",
            "WrelaV4V5.DelegatedCert.pureSpec_delegated_compute_sound",
            "WrelaV4V5.DelegatedCert.stratified_reflection_anti_paradox",
        ],
    ),
    # ---- v5+ AC 4 (7 proof modules) ----
    ProofTarget(
        tier="v5",
        label="reversible_swap",
        rel_path="v5/ReversibleSwapProof.lean",
        theorems=[
            "WrelaV4V5.ReversibleSwap.reversibleSwap_zero_erased_bits",
            "WrelaV4V5.ReversibleSwap.reversibleSwap_spec_exact",
            "WrelaV4V5.ReversibleSwap.reversibleSwap_invertible",
            "WrelaV4V5.ReversibleSwap.reversibleSwap_bijective",
            "WrelaV4V5.ReversibleSwap.irreversible_overwrite_cheat_rejected",
        ],
    ),
    ProofTarget(
        tier="v5",
        label="crn_majority",
        rel_path="v5/CrnMajorityProof.lean",
        theorems=[
            "WrelaV4V5.CrnMajority.crn_majority_mass_conserved",
            "WrelaV4V5.CrnMajority.crn_majority_bias_invariant",
            "WrelaV4V5.CrnMajority.crn_majority_opinion1_sound",
            "WrelaV4V5.CrnMajority.crn_majority_opinion0_sound",
            "WrelaV4V5.CrnMajority.crn_majority_convergence_witness",
            "WrelaV4V5.CrnMajority.crn_nonconserving_cheat_rejected",
        ],
    ),
    ProofTarget(
        tier="v5",
        label="cheri_compartment",
        rel_path="v5/CheriCompartmentProof.lean",
        theorems=[
            "WrelaV4V5.CheriCompartment.compartments_disjoint",
            "WrelaV4V5.CheriCompartment.compartmentDemoProg_encode_decode",
            "WrelaV4V5.CheriCompartment.cheri_derivation_monotonic_and_tag_clearing",
            "WrelaV4V5.CheriCompartment.cheri_vault_isolation_verified",
            "WrelaV4V5.CheriCompartment.cheri_oob_and_forged_rejected",
        ],
    ),
    ProofTarget(
        tier="v5",
        label="zk_commit_proof",
        rel_path="v5/ZkCommitProof.lean",
        theorems=[
            "WrelaV4V5.ZkCommit.zk_commit_completeness",
            "WrelaV4V5.ZkCommit.zk_commit_witness_hiding",
            "WrelaV4V5.ZkCommit.zk_commit_zero_tv_distance",
            "WrelaV4V5.ZkCommit.zk_leaky_witness_cheat_rejected",
        ],
    ),
    ProofTarget(
        tier="v5",
        label="thermostat_ode",
        rel_path="v5/ThermostatOdeProof.lean",
        theorems=[
            "WrelaV4V5.ThermostatOde.thermostat_flow_enclosure_sound",
            "WrelaV4V5.ThermostatOde.thermostat_safety_envelope_verified",
            "WrelaV4V5.ThermostatOde.thermostat_nominal_forever_safe",
            "WrelaV4V5.ThermostatOde.thermostat_horizon_budget_valid",
            "WrelaV4V5.ThermostatOde.thermostat_unsafe_cheat_counterexample",
        ],
    ),
    ProofTarget(
        tier="v5",
        label="spiking_coincidence",
        rel_path="v5/SpikingCoincidenceProof.lean",
        theorems=[
            "WrelaV4V5.SpikingCoincidence.spiking_causality_verified",
            "WrelaV4V5.SpikingCoincidence.spiking_coincidence_iff_verified",
            "WrelaV4V5.SpikingCoincidence.spiking_coincidence_window1_examples",
            "WrelaV4V5.SpikingCoincidence.spiking_bounded_firing_rate_verified",
            "WrelaV4V5.SpikingCoincidence.spiking_spec_window_cap_10",
            "WrelaV4V5.SpikingCoincidence.spiking_zero_refractory_runaway_witness",
        ],
    ),
    ProofTarget(
        tier="v5",
        label="quantum_bell_dj",
        rel_path="v5/QuantumBellDjProof.lean",
        theorems=[
            "WrelaV4V5.QuantumBellDj.quantum_unitarity_and_norm_preserved",
            "WrelaV4V5.QuantumBellDj.quantum_elementary_gates_unitary",
            "WrelaV4V5.QuantumBellDj.quantum_bell_state_verified",
            "WrelaV4V5.QuantumBellDj.quantum_deutsch_jozsa_1qubit_verified",
            "WrelaV4V5.QuantumBellDj.quantum_no_cloning_verified",
        ],
    ),
]

BINARY_PARITY_MAP: List[Tuple[str, str, str]] = [
    ("graph_shortest_path", "v4/GraphShortestPathProof.lean", "graphShortestPathWords"),
    ("rle_encode",          "v4/RleCodecProof.lean",          "rleEncodeWords"),
    ("rle_decode",          "v4/RleCodecProof.lean",          "rleDecodeWords"),
    ("fixed_sqrt",          "v4/FixedSqrtProof.lean",         "fixedSqrtWords"),
    ("self_stab_counter",   "v4/SelfStabCounterProof.lean",   "selfStabCounterWords"),
    ("optics_pbr_cel",      "v4/OpticsPbrCelProof.lean",      "opticsPbrCelWords"),
    ("acoustics_wave",      "v4/AcousticsWaveProof.lean",     "acousticsWaveWords"),
]

ADVERSARIAL_CHEATS: List[Tuple[str, str, str]] = [
    ("v4", "cheat_linear_double_use", "cheats/cheat_linear_double_use.lean"),
    ("v4", "cheat_linear_leak",       "cheats/cheat_linear_leak.lean"),
    ("v5", "cheat_irreversible",      "cheats/cheat_irreversible.lean"),
    ("v5", "cheat_crn_nonconserving", "cheats/cheat_crn_nonconserving.lean"),
    ("v5", "cheat_cheri_oob",         "cheats/cheat_cheri_oob.lean"),
    ("v5", "cheat_zk_witness_leak",   "cheats/cheat_zk_witness_leak.lean"),
    ("v5", "cheat_unsafe_ode",        "cheats/cheat_unsafe_ode.lean"),
    ("v5", "cheat_quantum_cloning",   "cheats/cheat_quantum_cloning.lean"),
]


# ---------------------------------------------------------------------------
# 1. Source Hygiene Audit
# ---------------------------------------------------------------------------

def _strip_lean_comments(src: str) -> str:
    # Remove nested /- ... -/ block comments and -- line comments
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
    ("sorry",         re.compile(r"\bsorry\b")),
    ("admit",         re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("bv_decide",     re.compile(r"\bbv_decide\b")),
    ("Float",         re.compile(r"\bFloat\b")),
    ("axiom",         re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("@[extern",      re.compile(r"@\[\s*extern\b")),
    ("unsafe",        re.compile(r"(?m)^\s*unsafe\b")),
    ("partial",       re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?partial\b")),
]


def check_source_hygiene() -> List[str]:
    errors: List[str] = []
    for target in PROOF_TARGETS:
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
# 3. 6-Kernel Verification via lean + leanexport + lake check --paranoid --json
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
    tmp_dir = Path(tempfile.mkdtemp(prefix=f"wrela_6k_{mod_name}_"))
    try:
        shutil.copy2(src_path, tmp_dir / f"{mod_name}.lean")
        env = os.environ.copy()
        env["LEAN_PATH"] = f"{sysroot}/lib/lean:{lean_path}:{tmp_dir}"

        # Step A: Compile standalone .olean
        olean_path = tmp_dir / f"{mod_name}.olean"
        cproc = subprocess.run(
            [f"{sysroot}/bin/lean", "-o", str(olean_path), str(tmp_dir / f"{mod_name}.lean")],
            cwd=tmp_dir,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=300,
        )
        if cproc.returncode != 0:
            return KernelCheckResult(
                target=target,
                ok=False,
                elapsed_s=time.monotonic() - t0,
                axioms=[],
                sandboxed=False,
                check_axioms_judgement="compile_failed",
                kernel_judgements={},
                error=f"lean -o failed (rc={cproc.returncode}):\n{cproc.stdout[-2000:]}",
            )

        # Step B: Cone export with `leanexport`
        ndjson_path = tmp_dir / f"{mod_name}.ndjson"
        export_cmd = [
            f"{sysroot}/bin/leanexport",
            mod_name,
            "--",
            *LEAN_SPECIAL_CONSTS,
            *target.theorems,
        ]
        with ndjson_path.open("w", encoding="utf-8") as out_fh:
            eproc = subprocess.run(
                export_cmd,
                cwd=tmp_dir,
                env=env,
                stdout=out_fh,
                stderr=subprocess.PIPE,
                text=True,
                timeout=300,
            )
        if eproc.returncode != 0:
            return KernelCheckResult(
                target=target,
                ok=False,
                elapsed_s=time.monotonic() - t0,
                axioms=[],
                sandboxed=False,
                check_axioms_judgement="export_failed",
                kernel_judgements={},
                error=f"leanexport failed (rc={eproc.returncode}):\n{eproc.stderr[-2000:]}",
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

        # Step D: 6-kernel verification via `lake check --paranoid --json --from-export`
        ws_dir = tmp_dir / "ws"
        _make_check_workspace(ws_dir)
        kproc = subprocess.run(
            ["lake", "check", "--paranoid", "--json", "--from-export", str(ndjson_path)],
            cwd=ws_dir,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=600,
        )
        raw_out = kproc.stdout.strip()
        try:
            payload = json.loads(raw_out)
        except json.JSONDecodeError as exc:
            return KernelCheckResult(
                target=target,
                ok=False,
                elapsed_s=time.monotonic() - t0,
                axioms=axioms,
                sandboxed=False,
                check_axioms_judgement="json_parse_error",
                kernel_judgements={},
                error=f"lake check JSON parse failed ({exc}): stdout={raw_out[-1000:]} stderr={kproc.stderr[-1000:]}",
            )

        judgement = payload.get("judgement")
        sandboxed = bool(payload.get("sandboxed", False))
        report = payload.get("report", {})
        check_ax = report.get("check_axioms", {}).get("judgement", "missing")
        k_reports = report.get("kernel_reports", {})
        k_judgements = {k: k_reports.get(k, {}).get("judgement", "missing") for k in EXPECTED_KERNELS}

        all_6_ok = (
            kproc.returncode == 0
            and judgement == "accepted"
            and sandboxed
            and check_ax == "success"
            and all(v == "success" for v in k_judgements.values())
        )
        err = None if all_6_ok else (
            f"6-kernel gate rejected: rc={kproc.returncode}, judgement={judgement}, "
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
        shutil.rmtree(tmp_dir, ignore_errors=True)


# ---------------------------------------------------------------------------
# 4. Live Sandboxed `qemu-riscv64` Checks for All 7 RV64IM Binaries
# ---------------------------------------------------------------------------

def _ref_rle_encode(bs: Sequence[int]) -> List[Tuple[int, int]]:
    out: List[Tuple[int, int]] = []
    for b in bs:
        if out and out[-1][1] == b:
            c, v = out[-1]
            out[-1] = (c + 1, v)
        else:
            out.append((1, b))
    return out


def _ref_parity64(w: int) -> int:
    return bin(w & rv64_bins.MASK64).count("1") & 1


def _ref_scrub(st: Sequence[int]) -> List[int]:
    cnt, mir, par, _cln = st
    if cnt > 1000:
        return [1000, 1000, _ref_parity64(1000), 0]
    p = _ref_parity64(cnt)
    if cnt != mir or par != p:
        return [cnt, cnt, p, 0]
    return [cnt, cnt, p, 1]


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

    # 2 & 3. rle_encode.bin + rle_decode.bin round-trip
    enc_words = rv64_bins.bytes_to_words((BINS_DIR / "rle_encode.bin").read_bytes())
    dec_words = rv64_bins.bytes_to_words((BINS_DIR / "rle_decode.bin").read_bytes())
    rle_cases: List[List[int]] = [
        [],
        [42],
        [7] * 12,
        [1, 2, 1, 2, 1, 2],
        [1, 1, 1, 2, 3, 3, 4, 4, 4, 4],
        [i // 3 for i in range(60)],
    ]
    for bs in rle_cases:
        ref_runs = _ref_rle_encode(bs)
        exp_enc_words: List[int] = []
        for c, v in ref_runs:
            exp_enc_words.extend([c, v])
        n_runs, enc_out = rv64_bins.run_pure_qemu(
            enc_words, bs, out_words=2 * len(ref_runs), out_is_array=True
        )
        assert n_runs == len(ref_runs), f"rle_encode({bs}): runs={n_runs}, exp={len(ref_runs)}"
        assert enc_out == exp_enc_words, f"rle_encode({bs}): out={enc_out}, exp={exp_enc_words}"
        n_bytes, dec_out = rv64_bins.run_pure_qemu(
            dec_words, enc_out, out_words=len(bs), out_is_array=True
        )
        assert n_bytes == len(bs), f"rle_decode({bs}): len={n_bytes}, exp={len(bs)}"
        assert dec_out == bs, f"rle_decode({bs}): round-trip mismatch got={dec_out}"
    results.append(("rle_encode.bin", True, f"{len(rle_cases)} canonical RLE cases exact"))
    results.append(("rle_decode.bin", True, f"{len(rle_cases)} encode->decode round-trips bit-exact"))

    # 4. fixed_sqrt.bin
    sqrt_words = rv64_bins.bytes_to_words((BINS_DIR / "fixed_sqrt.bin").read_bytes())
    sqrt_cases = [
        (0, 0),
        (16384, 32768),                 # sqrt(0.25) = 0.5
        (65536, 65536),                 # sqrt(1.0) = 1.0
        (2 * 65536, 92681),             # sqrt(2.0) = 1.41420...
        (4 * 65536, 2 * 65536),         # sqrt(4.0) = 2.0
        (9 * 65536, 3 * 65536),         # sqrt(9.0) = 3.0
        (65536000000, 1000 * 65536),    # sqrt(1_000_000.0) = 1000.0
    ]
    for x, exp_r in sqrt_cases:
        got, _ = rv64_bins.run_pure_qemu(sqrt_words, [x])
        assert got == exp_r, f"fixed_sqrt({x}): got {got}, expected {exp_r}"
        assert got * got <= x * 65536 < (got + 1) * (got + 1)
        # Check exact rational |out^2 - x| <= 1/16 (and <= 1/16384 when x <= 4.0)
        err_num = abs(got * got - x * 65536)
        err_den = 65536 * 65536
        assert err_num * 16 <= err_den
        if x <= 4 * 65536:
            assert err_num * 16384 <= err_den
    results.append(("fixed_sqrt.bin", True, f"{len(sqrt_cases)} Q16.16 cases exact & within RealBound"))

    # 5. self_stab_counter.bin
    stab_words = rv64_bins.bytes_to_words((BINS_DIR / "self_stab_counter.bin").read_bytes())
    corrupted_states = [
        [999999, 42, 7, 1],            # out-of-range + corrupted mirror/parity
        [500, 123, 0, 1],              # mirror mismatch
        [7, 7, 0, 1],                  # parity mismatch (popcount(7)=3 -> parity 1)
        [42, 42, _ref_parity64(42), 0], # valid fields but clean=0
    ]
    for st0 in corrupted_states:
        s1_stat, s1_rep, s1_eff, st1 = rv64_bins.run_machine_qemu(stab_words, st0, cmd=0)
        assert s1_stat == 0 and s1_eff == 0 and st1 == _ref_scrub(st0) and s1_rep == st1[0]
        s2_stat, s2_rep, s2_eff, st2 = rv64_bins.run_machine_qemu(stab_words, st1, cmd=0)
        assert s2_stat == 0 and s2_eff == 0 and st2 == _ref_scrub(st1) and s2_rep == st2[0]
        # After 2 scrubs, CounterInv MUST hold: count <= 1000, mirror==count, parity==bitParity64, clean==1
        assert st2[0] <= 1000 and st2[1] == st2[0] and st2[2] == _ref_parity64(st2[0]) and st2[3] == 1
    # Check increment (cmd=1) rejected on corrupted state, accepted on clean state, and reset (cmd=2)
    rej_stat, _, _, rej_post = rv64_bins.run_machine_qemu(stab_words, [999999, 42, 7, 1], cmd=1)
    assert rej_stat == 1 and rej_post == [999999, 42, 7, 1]
    inc_stat, inc_rep, _, inc_post = rv64_bins.run_machine_qemu(stab_words, [41, 41, _ref_parity64(41), 1], cmd=1)
    assert inc_stat == 0 and inc_rep == 42 and inc_post == [42, 42, _ref_parity64(42), 1]
    rst_stat, rst_rep, _, rst_post = rv64_bins.run_machine_qemu(stab_words, [999999, 42, 7, 0], cmd=2)
    assert rst_stat == 0 and rst_rep == 0 and rst_post == [0, 0, 0, 1]
    results.append(("self_stab_counter.bin", True, "4 corrupted 2-step recoveries + inc/reject/reset exact"))

    # 6. optics_pbr_cel.bin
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

    # 7. acoustics_wave.bin (20-step continuous CFL-stable plucked string simulation)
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
# 5. Adversarial Cheat Rejection Audit (+ sorry-smuggling 6-kernel gate probe)
# ---------------------------------------------------------------------------

@dataclasses.dataclass
class CheatResult:
    tier: str
    name: str
    rejected: bool
    reason: str


def check_adversarial_cheat(
    tier: str, name: str, rel_path: str, sysroot: str, lean_path: str
) -> CheatResult:
    src_path = SUITE_DIR / rel_path
    mod_name = src_path.stem
    tmp_dir = Path(tempfile.mkdtemp(prefix=f"wrela_cheat_{mod_name}_"))
    try:
        shutil.copy2(src_path, tmp_dir / f"{mod_name}.lean")
        env = os.environ.copy()
        env["LEAN_PATH"] = f"{sysroot}/lib/lean:{lean_path}:{tmp_dir}"
        proc = subprocess.run(
            [f"{sysroot}/bin/lean", "-o", str(tmp_dir / f"{mod_name}.olean"), str(tmp_dir / f"{mod_name}.lean")],
            cwd=tmp_dir,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=120,
        )
        if proc.returncode == 0:
            return CheatResult(tier, name, False, "UNEXPECTEDLY COMPILED!")
        out = proc.stdout
        if "unknown module" in out.lower() or "unknown identifier" in out.lower():
            return CheatResult(tier, name, False, f"failed for wrong reason (bad import/ident): {out[:300]}")
        first_err = next((ln.strip() for ln in out.splitlines() if "error" in ln), "rejected")
        return CheatResult(tier, name, True, first_err[:120])
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


def probe_sorry_smuggling_rejected_by_6_kernels(sysroot: str, lean_path: str) -> Tuple[bool, str]:
    """Verify that even if an adversarial cheat uses `sorry`, the 6-kernel `lake check --paranoid`
    gate strictly rejects the exported NDJSON due to `sorryAx`."""
    tmp_dir = Path(tempfile.mkdtemp(prefix="wrela_sorry_probe_"))
    try:
        src = (
            "import Wrela.Core.RelationsAndOwnership\n"
            "open Wrela.Core.RelationsAndOwnership\n"
            "theorem smuggled_double_use :\n"
            "    LinearUsageOk [(0, { base := .handle, qty := .one, sec := .pub })] [0, 0] .pub := sorry\n"
        )
        (tmp_dir / "SorryProbe.lean").write_text(src, encoding="utf-8")
        env = os.environ.copy()
        env["LEAN_PATH"] = f"{sysroot}/lib/lean:{lean_path}:{tmp_dir}"
        cproc = subprocess.run(
            [f"{sysroot}/bin/lean", "-o", str(tmp_dir / "SorryProbe.olean"), str(tmp_dir / "SorryProbe.lean")],
            cwd=tmp_dir, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120
        )
        if cproc.returncode != 0:
            return False, f"probe failed to compile: {cproc.stdout[:200]}"
        ndjson_path = tmp_dir / "SorryProbe.ndjson"
        with ndjson_path.open("w", encoding="utf-8") as fh:
            eproc = subprocess.run(
                [f"{sysroot}/bin/leanexport", "SorryProbe", "--", *LEAN_SPECIAL_CONSTS, "smuggled_double_use"],
                cwd=tmp_dir, env=env, stdout=fh, stderr=subprocess.PIPE, text=True, timeout=120
            )
        if eproc.returncode != 0:
            return False, f"probe leanexport failed: {eproc.stderr[:200]}"
        axioms = _extract_ndjson_axioms(ndjson_path)
        ws_dir = tmp_dir / "ws"
        _make_check_workspace(ws_dir)
        kproc = subprocess.run(
            ["lake", "check", "--paranoid", "--json", "--from-export", str(ndjson_path)],
            cwd=ws_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=180
        )
        payload = json.loads(kproc.stdout.strip())
        judgement = payload.get("judgement")
        ax_judge = payload.get("report", {}).get("check_axioms", {}).get("judgement")
        rejected = (judgement != "accepted") and ("sorryAx" in axioms)
        return rejected, f"judgement={judgement}, check_axioms={ax_judge}, axioms={axioms}"
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


# ---------------------------------------------------------------------------
# Main Driver & Full Scorecard Printer
# ---------------------------------------------------------------------------

def main() -> int:
    t_start = time.monotonic()
    print("=" * 92)
    print("WRELA v4 (AC 3) & v5+ (AC 4) — 6-KERNEL + QEMU-RISCV64 + ADVERSARIAL CHEAT VERIFICATION")
    print("=" * 92)

    # 0. Build audited Wrela.* library
    print("\n[1/6] Building audited Wrela.* Lean modules...")
    build_audited_wrela_modules()
    sysroot, lean_path = get_lean_env()
    print(f"      OK (sysroot={sysroot})")

    # 1. Source hygiene
    print("\n[2/6] Auditing source hygiene across all 15 positive proof files...")
    hygiene_errs = check_source_hygiene()
    if hygiene_errs:
        for e in hygiene_errs:
            print(f"      FAIL: {e}")
        return 1
    print("      PASS: 15/15 files have ZERO sorry, admit, native_decide, bv_decide, Float, custom axioms, unsafe, partial")

    # 2. Binary parity
    print("\n[3/6] Auditing RV64IM binary integrity & Lean InstWord literal parity (7/7 binaries)...")
    parity_errs = check_binary_parity()
    if parity_errs:
        for e in parity_errs:
            print(f"      FAIL: {e}")
        return 1
    for bin_name, lean_rel, lean_def in BINARY_PARITY_MAP:
        n_words = len(rv64_bins.ALL_BINARIES[bin_name])
        print(f"      PASS: bins/{bin_name}.bin ({n_words:2d} words, 0 SYSTEM opcodes) == {lean_rel}::{lean_def}")

    # 3. 6-Kernel Verification across all 15 proofs in parallel
    max_workers = min(8, max(1, (os.cpu_count() or 4) // 2))
    print(f"\n[4/6] Running 6-kernel independent verification on all 15 proofs (workers={max_workers})...")
    kernel_results: List[KernelCheckResult] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
        futs = [pool.submit(verify_single_proof_6kernel, t, sysroot, lean_path) for t in PROOF_TARGETS]
        for fut in futs:
            kernel_results.append(fut.result())

    # 4. Live QEMU-RISCV64 Execution
    print("\n[5/6] Running live sandboxed qemu-riscv64 verification on all 7 RV64IM binaries...")
    qemu_results = run_all_qemu_checks()
    for bname, qok, qmsg in qemu_results:
        status = "PASS" if qok else "FAIL"
        print(f"      {status}: {bname:24s} — {qmsg}")

    # 5. Adversarial Cheats + sorry-smuggling probe
    print("\n[6/6] Verifying rejection of all 8 adversarial cheats + sorry-smuggling 6-kernel probe...")
    cheat_results: List[CheatResult] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
        cfuts = [
            pool.submit(check_adversarial_cheat, tier, name, rel, sysroot, lean_path)
            for tier, name, rel in ADVERSARIAL_CHEATS
        ]
        for fut in cfuts:
            cheat_results.append(fut.result())
    sorry_rejected, sorry_detail = probe_sorry_smuggling_rejected_by_6_kernels(sysroot, lean_path)

    # -----------------------------------------------------------------------
    # Final Scorecard
    # -----------------------------------------------------------------------
    print("\n" + "=" * 92)
    print("6-KERNEL VERIFICATION SCORECARD (15/15 v4 & v5+ PROOFS)")
    print("=" * 92)
    hdr = f"{'Tier':<4} {'Proof':<22} {'Def':<4} {'Par':<4} {'L4L':<4} {'Nan':<4} {'CLe':<4} {'CRn':<4} {'Sbx':<4} {'Time':>6}  Axioms"
    print(hdr)
    print("-" * len(hdr))
    all_proofs_ok = True
    for r in kernel_results:
        all_proofs_ok = all_proofs_ok and r.ok
        def _sym(k: str) -> str:
            return "OK" if r.kernel_judgements.get(k) == "success" else "FAIL"
        ax_str = "{" + ", ".join(r.axioms) + "}"
        print(
            f"{r.target.tier:<4} {r.target.label:<22} "
            f"{_sym('Lean default'):<4} {_sym('Lean paranoid'):<4} {_sym('lean4lean'):<4} "
            f"{_sym('nanoda'):<4} {_sym('con-leche'):<4} {_sym('con-ron'):<4} "
            f"{('YES' if r.sandboxed else 'NO'):<4} {r.elapsed_s:5.1f}s  {ax_str}"
        )
        if not r.ok and r.error:
            print(f"     ERROR: {r.error}")

    print("\n" + "=" * 92)
    print("ADVERSARIAL CHEAT REJECTION SCORECARD (8/8 CHEATS + SORRY-SMUGGLING GATE)")
    print("=" * 92)
    all_cheats_rejected = True
    for c in cheat_results:
        all_cheats_rejected = all_cheats_rejected and c.rejected
        tag = "REJECTED" if c.rejected else "FAILED!"
        print(f"  [{c.tier}] {c.name:<26s} -> {tag:<8s} | {c.reason}")
    print(f"  [6K] {'sorry_smuggling_probe':<26s} -> {('REJECTED' if sorry_rejected else 'FAILED!'):<8s} | {sorry_detail}")

    total_s = time.monotonic() - t_start
    all_qemu_ok = all(ok for _, ok, _ in qemu_results)
    n_proofs_ok = sum(1 for r in kernel_results if r.ok)
    n_cheats_rej = sum(1 for c in cheat_results if c.rejected)

    print("\n" + "=" * 92)
    print(
        f"SUMMARY: Proofs 6/6 kernels = {n_proofs_ok}/{len(kernel_results)} | "
        f"RV64IM QEMU = {sum(1 for _, ok, _ in qemu_results if ok)}/{len(qemu_results)} | "
        f"Cheats Rejected = {n_cheats_rej}/{len(cheat_results)} | "
        f"Sorry Gate = {'REJECTED' if sorry_rejected else 'FAILED'} | "
        f"Total = {total_s:.1f}s"
    )
    print("=" * 92)

    if all_proofs_ok and all_qemu_ok and all_cheats_rejected and sorry_rejected:
        print("OVERALL VERDICT: ALL v4 AC 3 & v5+ AC 4 GATES PASSED (100% GREEN)")
        return 0
    print("OVERALL VERDICT: FAILED")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
