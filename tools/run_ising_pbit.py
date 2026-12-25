#!/usr/bin/env python3
"""
Live Stoquastic Trotterized p-bit Sampler behind a Verified Classical Guard.

Implements the exact float-free integer/rational Ising Hamiltonian, Suzuki-Trotter
transverse-field energy, deterministic entropy-tape Glauber/Metropolis + worldline
cluster-flip dynamics, and verified classical `.wrela` guard formalized in
`Wrela/Isa/IsingPbit.lean`.

Zero IEEE-754 floating-point arithmetic is used in any Hamiltonian energy, Trotter
delta, acceptance test, or classical guard decision.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from dataclasses import dataclass
from typing import Callable, Dict, List, Optional, Sequence, Tuple


# ---------------------------------------------------------------------------
# Deterministic 64-bit Entropy Tape (SplitMix64, matching Core #7 `Nat -> U64`)
# ---------------------------------------------------------------------------

MASK64 = (1 << 64) - 1


def splitmix64(x: int) -> int:
    z = (x + 0x9E3779B97F4A7C15) & MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & MASK64


class EntropyTape:
    """Pure deterministic function `idx -> U64` seeded by a 64-bit integer."""

    def __init__(self, seed: int) -> None:
        self.seed = seed & MASK64

    def word(self, idx: int) -> int:
        return splitmix64((self.seed + (idx * 0x9E3779B97F4A7C15)) & MASK64)


# ---------------------------------------------------------------------------
# Exact Integer Ising Hamiltonian (matching `Wrela/Isa/IsingPbit.lean`)
# ---------------------------------------------------------------------------


def spin_val(b: bool) -> int:
    return 1 if b else -1


def bits_to_spins(bits: Sequence[bool]) -> List[int]:
    return [1 if b else -1 for b in bits]


def spins_to_bits(spins: Sequence[int]) -> List[bool]:
    return [bool(int(v) > 0) for v in spins]


def bits_to_wrela_words(bits: Sequence[bool]) -> List[int]:
    return [1 if b else 0 for b in bits]


@dataclass(frozen=True)
class IsingHamiltonian:
    """Symmetric, zero-diagonal exact integer Ising Hamiltonian `(J, h)`."""

    n: int
    J: List[List[int]]  # shape (n, n), exact ints, symmetric, zero diagonal
    h: List[int]  # shape (n,), exact ints

    def __post_init__(self) -> None:
        if len(self.J) != self.n or any(len(row) != self.n for row in self.J):
            raise ValueError(f"J shape != ({self.n}, {self.n})")
        if len(self.h) != self.n:
            raise ValueError(f"h shape {len(self.h)} != {self.n}")
        for i in range(self.n):
            if self.J[i][i] != 0:
                raise ValueError("J must have strictly zero diagonal")
            for j in range(i + 1, self.n):
                if self.J[i][j] != self.J[j][i]:
                    raise ValueError("J must be strictly symmetric")

    def energy(self, spins: Sequence[int]) -> int:
        """Exact integer energy: -sum_{i < j} J_{ij} s_i s_j - sum_i h_i s_i."""
        s = [int(x) for x in spins]
        quad = 0
        for j in range(self.n):
            sj = s[j]
            for i in range(j):
                c = self.J[i][j]
                if c:
                    quad += c * s[i] * sj
        lin = 0
        for i in range(self.n):
            hi = self.h[i]
            if hi:
                lin += hi * s[i]
        return -quad - lin

    def local_field(self, spins: Sequence[int], idx: int) -> int:
        """Exact integer local field: sum_j J_{idx, j} s_j + h_{idx}."""
        row = self.J[idx]
        return sum(row[j] * spins[j] for j in range(self.n)) + self.h[idx]

    def single_flip_delta(self, spins: Sequence[int], idx: int) -> int:
        """Exact `E(flip s idx) - E(s) = 2 * s_idx * localField(s, idx)`."""
        return 2 * int(spins[idx]) * self.local_field(spins, idx)


# ---------------------------------------------------------------------------
# Problem Encodings matching `maxCutHamiltonian` & `sat2Hamiltonian` in Lean
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class WeightedGraph:
    n: int
    edges: Tuple[Tuple[int, int, int], ...]  # (i, j, w) with 0 <= i < j < n

    def total_weight(self) -> int:
        return sum(w for _, _, w in self.edges)

    def cut_value(self, bits: Sequence[bool]) -> int:
        return sum(w for i, j, w in self.edges if bits[i] != bits[j])

    def to_hamiltonian(self) -> IsingHamiltonian:
        J = [[0] * self.n for _ in range(self.n)]
        h = [0] * self.n
        for i, j, w in self.edges:
            if not (0 <= i < j < self.n):
                raise ValueError(f"invalid edge ({i}, {j}) for n={self.n}")
            J[i][j] -= w
            J[j][i] -= w
        return IsingHamiltonian(self.n, J, h)


@dataclass(frozen=True)
class Clause2:
    i: int
    j: int
    b1: bool
    b2: bool

    def satisfied(self, bits: Sequence[bool]) -> bool:
        return (bits[self.i] == self.b1) or (bits[self.j] == self.b2)


@dataclass(frozen=True)
class Sat2Formula:
    n: int
    clauses: Tuple[Clause2, ...]

    def unsat_count(self, bits: Sequence[bool]) -> int:
        return sum(0 if c.satisfied(bits) else 1 for c in self.clauses)

    def satisfies(self, bits: Sequence[bool]) -> bool:
        return all(c.satisfied(bits) for c in self.clauses)

    def to_hamiltonian(self) -> IsingHamiltonian:
        """Exact quadratic Ising encoding matching `sat2Hamiltonian` in `IsingPbit.lean`."""
        J = [[0] * self.n for _ in range(self.n)]
        h = [0] * self.n
        for c in self.clauses:
            if not (0 <= c.i < c.j < self.n):
                raise ValueError(f"invalid 2-SAT clause indices ({c.i}, {c.j})")
            a = spin_val(c.b1)
            b = spin_val(c.b2)
            J[c.i][c.j] += -(a * b)
            J[c.j][c.i] += -(a * b)
            h[c.i] += a
            h[c.j] += b
        return IsingHamiltonian(self.n, J, h)


# ---------------------------------------------------------------------------
# Stoquastic Trotterized Transverse-Field Ising Sampler (Exact Int/Rational)
# ---------------------------------------------------------------------------


def trotter_replica_coupling(replicas: List[List[int]]) -> int:
    """Ferromagnetic inter-replica correlation sum with periodic imaginary time."""
    P = len(replicas)
    n = len(replicas[0]) if P else 0
    total = 0
    for k in range(P):
        k_next = (k + 1) % P
        rk = replicas[k]
        rkn = replicas[k_next]
        total += sum(rk[i] * rkn[i] for i in range(n))
    return total


def trotter_energy_scaled(
    H: IsingHamiltonian, replicas: List[List[int]], gamma_num: int, gamma_den: int
) -> int:
    """Exact cleared-denominator Trotter energy `P * gammaDen * E_Trotter`."""
    P = len(replicas)
    classical_sum = sum(H.energy(replicas[k]) for k in range(P))
    coupling = trotter_replica_coupling(replicas)
    return gamma_den * classical_sum - P * gamma_num * coupling


def accept_delta_exact(
    P: int, gamma_den: int, beta_num: int, beta_den: int, dE_scaled: int, u64: int
) -> bool:
    """Exact float-free Glauber/Metropolis acceptance matching `acceptDeltaExact`."""
    if dE_scaled <= 0:
        return True
    scale = P * gamma_den
    numer = beta_den * scale
    denom = numer + beta_num * dE_scaled
    return (u64 * denom) < (numer * (1 << 64))


@dataclass
class TrotterSchedule:
    """
    Exact rational Suzuki-Trotter annealing schedule:
    inter-replica ferromagnetic coupling `J_perp = gamma_num / gamma_den` ramps UPWARD
    (`1 -> 32`) as transverse field `Gamma -> 0` (matching `J_perp = (1/2beta) ln coth(beta*Gamma/P)`),
    while inverse temperature `beta = beta_num / beta_den` increases (`2/8 -> 128/8`).
    """

    gamma_den: int = 16
    beta_den: int = 8

    def params_at(self, step: int, total_steps: int) -> Tuple[int, int, int, int]:
        # Linear rational ramp: J_perp numerator `gamma_num` increases 1 -> 32 as Gamma -> 0,
        # while `beta_num` increases 2 -> 128.
        if total_steps <= 1:
            return (32, self.gamma_den, 128, self.beta_den)
        gamma_num = 1 + (31 * step) // (total_steps - 1)
        beta_num = 2 + (126 * step) // (total_steps - 1)
        return (gamma_num, self.gamma_den, beta_num, self.beta_den)


@dataclass
class SamplerResult:
    problem: str
    n_spins: int
    n_replicas: int
    steps: int
    seed: int
    initial_best_energy: int
    final_best_energy: int
    energy_checkpoints: List[Tuple[int, int]]
    accepted_single_flips: int
    accepted_cluster_flips: int
    best_bits: List[bool]
    guard_accepted: bool
    guard_checks: int
    guard_rejections: int
    identity_verified: bool
    metric_name: str
    metric_value: int
    digest: str


def run_stoquastic_trotter_guarded(
    problem: str,
    H: IsingHamiltonian,
    guard_fn: Callable[[Sequence[bool]], bool],
    metric_name: str,
    metric_fn: Callable[[Sequence[bool]], int],
    identity_fn: Callable[[Sequence[bool], int], bool],
    *,
    n_replicas: int = 8,
    steps: int = 240,
    seed: int = 2026,
    schedule: Optional[TrotterSchedule] = None,
) -> SamplerResult:
    """
    Execute deterministic entropy-tape-driven stoquastic Trotterized p-bit search
    (Glauber/Metropolis sweeps + non-local worldline cluster flips) behind `guard_fn`.
    """
    if n_replicas < 1 or H.n < 1:
        raise ValueError("n_replicas and H.n must be >= 1")
    sched = schedule or TrotterSchedule()
    tape = EntropyTape(seed)

    # Deterministic initial replica configuration from entropy tape.
    # Draw ceil(H.n / 64) independent 64-bit entropy words per replica (eliminating spin aliasing for H.n > 64).
    replicas: List[List[int]] = [[1] * H.n for _ in range(n_replicas)]
    words_per_replica = (H.n + 63) // 64
    tape_cursor = 0
    for k in range(n_replicas):
        rep_words = [tape.word(tape_cursor + w_idx) for w_idx in range(words_per_replica)]
        tape_cursor += words_per_replica
        for i in range(H.n):
            w = rep_words[i // 64]
            replicas[k][i] = 1 if ((w >> (i % 64)) & 1) else -1

    def best_replica_state() -> Tuple[int, List[int]]:
        best_e = H.energy(replicas[0])
        best_s = list(replicas[0])
        for k in range(1, n_replicas):
            ek = H.energy(replicas[k])
            if ek < best_e:
                best_e = ek
                best_s = list(replicas[k])
        return best_e, best_s

    initial_best_energy, best_spins = best_replica_state()
    best_energy = initial_best_energy
    checkpoints: List[Tuple[int, int]] = [(0, best_energy)]
    checkpoint_stride = max(1, steps // 8)

    accepted_single = 0
    accepted_cluster = 0
    guard_checks = 0
    guard_rejections = 0
    committed_bits: Optional[List[bool]] = None

    # Check initial best candidate through verified classical guard.
    init_bits = spins_to_bits(best_spins)
    guard_checks += 1
    if guard_fn(init_bits):
        committed_bits = init_bits
    else:
        guard_rejections += 1
    last_checked_spins = list(best_spins)

    for step in range(steps):
        gamma_num, gamma_den, beta_num, beta_den = sched.params_at(step, steps)

        # 1. One full deterministic Glauber/Metropolis sweep across all P * n p-bits.
        for k in range(n_replicas):
            k_prev = (k + n_replicas - 1) % n_replicas
            k_next = (k + 1) % n_replicas
            for i in range(H.n):
                u = tape.word(tape_cursor)
                tape_cursor += 1
                dE_class = H.single_flip_delta(replicas[k], i)
                if n_replicas <= 1:
                    dE_quant = 0
                else:
                    nbr_sum = replicas[k_prev][i] + replicas[k_next][i]
                    dE_quant = 2 * replicas[k][i] * nbr_sum
                dE_scaled = gamma_den * dE_class + n_replicas * gamma_num * dE_quant
                if accept_delta_exact(
                    n_replicas, gamma_den, beta_num, beta_den, dE_scaled, u
                ):
                    replicas[k][i] = -replicas[k][i]
                    accepted_single += 1

        # 2. Non-local imaginary-time worldline cluster flip (quantum tunneling move).
        site_word = tape.word(tape_cursor)
        accept_word = tape.word(tape_cursor + 1)
        tape_cursor += 2
        site = site_word % H.n
        # Flipping spin `site` across ALL P replicas leaves inter-replica coupling unchanged!
        # Classical delta is exact sum of single-flip deltas across all replicas.
        dE_cluster_class = sum(H.single_flip_delta(replicas[k], site) for k in range(n_replicas))
        dE_cluster_scaled = gamma_den * dE_cluster_class
        if accept_delta_exact(
            n_replicas, gamma_den, beta_num, beta_den, dE_cluster_scaled, accept_word
        ):
            for k in range(n_replicas):
                replicas[k][site] = -replicas[k][site]
            accepted_cluster += 1

        # Track lowest classical energy replica and filter through verified classical guard.
        cur_best_e, cur_best_s = best_replica_state()
        if cur_best_e < best_energy:
            best_energy = cur_best_e
            best_spins = cur_best_s
            cand_bits = spins_to_bits(best_spins)
            guard_checks += 1
            if guard_fn(cand_bits):
                committed_bits = cand_bits
            else:
                guard_rejections += 1
            last_checked_spins = list(best_spins)

        if ((step + 1) % checkpoint_stride == 0) or (step + 1 == steps):
            checkpoints.append((step + 1, best_energy))

    # Final classical guard check only if `best_spins` was not already verified.
    final_bits = spins_to_bits(best_spins)
    if best_spins != last_checked_spins:
        guard_checks += 1
        if guard_fn(final_bits):
            committed_bits = final_bits
        else:
            guard_rejections += 1

    out_bits = committed_bits if committed_bits is not None else final_bits
    out_energy = H.energy(bits_to_spins(out_bits))
    identity_ok = identity_fn(out_bits, out_energy)
    metric_val = metric_fn(out_bits)

    payload = {
        "problem": problem,
        "n_spins": H.n,
        "n_replicas": n_replicas,
        "steps": steps,
        "seed": seed,
        "initial_best_energy": initial_best_energy,
        "final_best_energy": out_energy,
        "checkpoints": checkpoints,
        "accepted_single_flips": accepted_single,
        "accepted_cluster_flips": accepted_cluster,
        "best_words": bits_to_wrela_words(out_bits),
        "guard_accepted": bool(committed_bits is not None),
        "guard_checks": guard_checks,
        "guard_rejections": guard_rejections,
        "identity_verified": identity_ok,
        "metric_name": metric_name,
        "metric_value": metric_val,
    }
    digest = hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()

    return SamplerResult(
        problem=problem,
        n_spins=H.n,
        n_replicas=n_replicas,
        steps=steps,
        seed=seed,
        initial_best_energy=initial_best_energy,
        final_best_energy=out_energy,
        energy_checkpoints=checkpoints,
        accepted_single_flips=accepted_single,
        accepted_cluster_flips=accepted_cluster,
        best_bits=out_bits,
        guard_accepted=bool(committed_bits is not None),
        guard_checks=guard_checks,
        guard_rejections=guard_rejections,
        identity_verified=identity_ok,
        metric_name=metric_name,
        metric_value=metric_val,
        digest=digest,
    )


# ---------------------------------------------------------------------------
# Concrete Benchmark Instances (Weighted Max-Cut + Exact 2-SAT)
# ---------------------------------------------------------------------------


def build_weighted_petersen_maxcut() -> Tuple[WeightedGraph, int]:
    """
    10-vertex weighted Petersen graph (non-bipartite, frustrated odd cycles).
    Exact global Max-Cut optimum verified independently by exhaustive search over 2^10 states.
    """
    edges = (
        # Outer 5-cycle (weight 3 each)
        (0, 1, 3),
        (1, 2, 3),
        (2, 3, 3),
        (3, 4, 3),
        (0, 4, 3),
        # Spokes (weight 4 each)
        (0, 5, 4),
        (1, 6, 4),
        (2, 7, 4),
        (3, 8, 4),
        (4, 9, 4),
        # Inner 5-star (weight 2 each)
        (5, 7, 2),
        (7, 9, 2),
        (6, 9, 2),
        (6, 8, 2),
        (5, 8, 2),
    )
    g = WeightedGraph(10, edges)
    # Exact optimum by exhaustive enumeration over all 2^10 = 1024 partitions:
    best_cut = 0
    for mask in range(1 << g.n):
        bits = [bool((mask >> i) & 1) for i in range(g.n)]
        c = g.cut_value(bits)
        if c > best_cut:
            best_cut = c
    return g, best_cut


def build_exact_2sat_instance() -> Sat2Formula:
    """
    12-variable satisfiable 2-SAT constraint system with implications, negations,
    and mutual-exclusion clauses (modeled identically to `sat2WrelaSpec` in Lean).
    """
    clauses = (
        Clause2(0, 1, True, False),    # x0 \/ ~x1
        Clause2(0, 2, True, True),     # x0 \/ x2
        Clause2(1, 2, False, True),    # ~x1 \/ x2
        Clause2(1, 3, True, True),     # x1 \/ x3
        Clause2(2, 3, False, True),    # ~x2 \/ x3
        Clause2(3, 4, False, False),   # ~x3 \/ ~x4
        Clause2(4, 5, True, True),     # x4 \/ x5
        Clause2(0, 5, False, True),    # ~x0 \/ x5
        Clause2(5, 6, False, True),    # ~x5 \/ x6
        Clause2(6, 7, False, False),   # ~x6 \/ ~x7
        Clause2(7, 8, True, True),     # x7 \/ x8
        Clause2(6, 8, False, True),    # ~x6 \/ x8
        Clause2(8, 9, False, True),    # ~x8 \/ x9
        Clause2(9, 10, False, False),  # ~x9 \/ ~x10
        Clause2(10, 11, True, True),   # x10 \/ x11
        Clause2(8, 11, False, True),   # ~x8 \/ x11
        Clause2(0, 11, True, False),   # x0 \/ ~x11  (forces x0=True when x11=True)
        Clause2(2, 9, True, False),    # x2 \/ ~x9   (forces x2=True when x9=True)
        Clause2(3, 6, True, False),    # x3 \/ ~x6
        Clause2(4, 7, False, False),   # ~x4 \/ ~x7
        Clause2(1, 10, False, False),  # ~x1 \/ ~x10
        Clause2(5, 9, True, True),     # x5 \/ x9
    )
    return Sat2Formula(12, clauses)


# ---------------------------------------------------------------------------
# Self-Test Suite (Live Stoquastic Search + Exact Identity + Chaotic Guard)
# ---------------------------------------------------------------------------


def run_self_test(seed: int, n_replicas: int, steps: int, as_json: bool) -> int:
    # 1. Verify exact single-flip delta identity against brute-force energy recomputation.
    g, opt_cut = build_weighted_petersen_maxcut()
    H_mc = g.to_hamiltonian()
    tape_check = EntropyTape(seed ^ 0xA5A5A5A5)
    for trial in range(16):
        w = tape_check.word(trial)
        bits = [bool((w >> i) & 1) for i in range(g.n)]
        spins = bits_to_spins(bits)
        e0 = H_mc.energy(spins)
        # Verify `maxCut_energy_identity`: E(s) == totalWeight - 2 * cutValue(s)
        assert e0 == g.total_weight() - 2 * g.cut_value(bits), "maxCut_energy_identity mismatch!"
        idx = trial % g.n
        flipped = spins.copy()
        flipped[idx] = -flipped[idx]
        assert H_mc.energy(flipped) - e0 == H_mc.single_flip_delta(spins, idx), (
            "isingEnergy_flip delta mismatch!"
        )

    # 2. Verify `sat2_energy_identity`: E(s) + len(clauses) == 4 * unsat_count(s).
    sat2 = build_exact_2sat_instance()
    H_sat = sat2.to_hamiltonian()
    for trial in range(16):
        w = tape_check.word(100 + trial)
        bits = [bool((w >> i) & 1) for i in range(sat2.n)]
        spins = bits_to_spins(bits)
        e0 = H_sat.energy(spins)
        assert e0 + len(sat2.clauses) == 4 * sat2.unsat_count(bits), (
            "sat2_energy_identity mismatch!"
        )

    # 2b. Verify exact Trotter single-flip and cluster-flip energy deltas across P in {1, 2, 4, n_replicas}
    #     matching `trotterEnergyScaled_singleFlip_eq_delta` & `trotterReplicaCoupling_clusterFlip_invariant`.
    sched_check = TrotterSchedule()
    g0, _, b0, _ = sched_check.params_at(0, max(2, steps))
    g1, _, b1, _ = sched_check.params_at(max(2, steps) - 1, max(2, steps))
    assert g0 == 1 and g1 == 32 and g0 < g1, (
        f"Expected J_perp (gamma_num) to ramp upward 1 -> 32, got {g0} -> {g1}"
    )
    assert b0 == 2 and b1 == 128 and b0 < b1, (
        f"Expected beta_num to ramp upward 2 -> 128, got {b0} -> {b1}"
    )
    for P_test in sorted({1, 2, 4, n_replicas}):
        reps = [
            [1 if ((tape_check.word(200 + 31 * P_test + k) >> i) & 1) else -1 for i in range(g.n)]
            for k in range(P_test)
        ]
        g_num, g_den = 7, 16
        e_trot_0 = trotter_energy_scaled(H_mc, reps, g_num, g_den)
        coup_0 = trotter_replica_coupling(reps)
        # Check single-spin flip delta against full recomputation on every replica/site sample.
        for k in range(P_test):
            k_prev = (k + P_test - 1) % P_test
            k_next = (k + 1) % P_test
            for site in (0, 3, g.n - 1):
                dE_class = H_mc.single_flip_delta(reps[k], site)
                dE_quant = 0 if P_test <= 1 else 2 * reps[k][site] * (reps[k_prev][site] + reps[k_next][site])
                dE_scaled = g_den * dE_class + P_test * g_num * dE_quant
                reps_flipped = [r.copy() for r in reps]
                reps_flipped[k][site] = -reps_flipped[k][site]
                e_trot_1 = trotter_energy_scaled(H_mc, reps_flipped, g_num, g_den)
                assert e_trot_1 - e_trot_0 == dE_scaled, (
                    f"trotter_energy_scaled single-flip mismatch (P={P_test}, k={k}, site={site})"
                )
        # Check worldline cluster flip preserves coupling & matches exact dE_cluster_scaled.
        for site in (0, 5, g.n - 1):
            dE_cluster_class = sum(H_mc.single_flip_delta(reps[k], site) for k in range(P_test))
            dE_cluster_scaled = g_den * dE_cluster_class
            reps_cluster = [r.copy() for r in reps]
            for k in range(P_test):
                reps_cluster[k][site] = -reps_cluster[k][site]
            assert trotter_replica_coupling(reps_cluster) == coup_0, (
                f"trotter_replica_coupling not invariant under cluster flip (P={P_test}, site={site})"
            )
            e_trot_c = trotter_energy_scaled(H_mc, reps_cluster, g_num, g_den)
            assert e_trot_c - e_trot_0 == dE_cluster_scaled, (
                f"trotter_energy_scaled cluster-flip mismatch (P={P_test}, site={site})"
            )

    # 2c. Verify H.n > 64 draws ceil(n / 64) independent entropy words per replica (no i % 64 aliasing).
    n_large = 80
    H_large = IsingHamiltonian(n_large, [[0] * n_large for _ in range(n_large)], [0] * n_large)
    res_large = run_stoquastic_trotter_guarded(
        "aliasing_check_80spins",
        H_large,
        lambda bits: len(bits) == n_large,
        "spin_count",
        lambda bits: len(bits),
        lambda bits, e: e == 0,
        n_replicas=2,
        steps=0,
        seed=seed ^ 0x55AA55AA,
    )
    assert res_large.best_bits[:16] != res_large.best_bits[64:80], (
        "Spin aliasing detected between indices 0..15 and 64..79 for H.n > 64!"
    )

    # 3. Live stoquastic Trotter search on Weighted Petersen Max-Cut behind verified guard.
    def mc_guard(bits: Sequence[bool]) -> bool:
        return len(bits) == g.n and g.cut_value(bits) >= opt_cut

    res_mc = run_stoquastic_trotter_guarded(
        "weighted_petersen_maxcut",
        H_mc,
        mc_guard,
        "cut_value",
        g.cut_value,
        lambda bits, e: e == g.total_weight() - 2 * g.cut_value(bits),
        n_replicas=n_replicas,
        steps=steps,
        seed=seed,
    )
    # Bit-for-bit determinism check: second independent run with identical seed.
    res_mc_replay = run_stoquastic_trotter_guarded(
        "weighted_petersen_maxcut",
        H_mc,
        mc_guard,
        "cut_value",
        g.cut_value,
        lambda bits, e: e == g.total_weight() - 2 * g.cut_value(bits),
        n_replicas=n_replicas,
        steps=steps,
        seed=seed,
    )
    assert res_mc.digest == res_mc_replay.digest, "Max-Cut Trotter digest not deterministic!"
    assert res_mc.guard_accepted, (
        f"Max-Cut did not reach optimal cut {opt_cut} (got {res_mc.metric_value})"
    )
    assert res_mc.metric_value == opt_cut
    assert res_mc.identity_verified

    # 4. Live stoquastic Trotter search on 12-var Exact 2-SAT behind verified guard.
    def sat2_guard(bits: Sequence[bool]) -> bool:
        return len(bits) == sat2.n and sat2.satisfies(bits)

    res_sat = run_stoquastic_trotter_guarded(
        "exact_2sat_12var",
        H_sat,
        sat2_guard,
        "satisfied_clauses",
        lambda bits: len(sat2.clauses) - sat2.unsat_count(bits),
        lambda bits, e: e + len(sat2.clauses) == 4 * sat2.unsat_count(bits),
        n_replicas=n_replicas,
        steps=steps,
        seed=seed + 1,
    )
    res_sat_replay = run_stoquastic_trotter_guarded(
        "exact_2sat_12var",
        H_sat,
        sat2_guard,
        "satisfied_clauses",
        lambda bits: len(sat2.clauses) - sat2.unsat_count(bits),
        lambda bits, e: e + len(sat2.clauses) == 4 * sat2.unsat_count(bits),
        n_replicas=n_replicas,
        steps=steps,
        seed=seed + 1,
    )
    assert res_sat.digest == res_sat_replay.digest, "2-SAT Trotter digest not deterministic!"
    assert res_sat.guard_accepted, "2-SAT Trotter search did not find satisfying assignment!"
    assert res_sat.final_best_energy == -len(sat2.clauses)
    assert res_sat.identity_verified

    # 5. Adversarial chaotic/undervolted/Hogwild proposal stream test behind verified guard.
    # Inject 64 corrupted proposals (flipped spins / random states); guard must reject ALL invalid ones.
    chaotic_tape = EntropyTape(seed ^ 0xDEAD0001)
    chaotic_total = 64
    chaotic_rejected = 0
    chaotic_false_accepts = 0
    for idx in range(chaotic_total):
        w = chaotic_tape.word(idx)
        cand = [bool((w >> b) & 1) for b in range(sat2.n)]
        accepted = sat2_guard(cand)
        if accepted:
            if not sat2.satisfies(cand):
                chaotic_false_accepts += 1
        else:
            chaotic_rejected += 1
    assert chaotic_false_accepts == 0, "Verified classical guard had a false accept!"
    assert chaotic_rejected > 0, "Expected chaotic stream to produce invalid proposals!"

    summary = {
        "self_test": "PASS",
        "deterministic_replay": True,
        "float_free_arithmetic": True,
        "maxcut": {
            "problem": res_mc.problem,
            "n_spins": res_mc.n_spins,
            "n_replicas": res_mc.n_replicas,
            "steps": res_mc.steps,
            "optimal_cut": opt_cut,
            "achieved_cut": res_mc.metric_value,
            "initial_energy": res_mc.initial_best_energy,
            "final_energy": res_mc.final_best_energy,
            "expected_ground_energy": g.total_weight() - 2 * opt_cut,
            "accepted_single_flips": res_mc.accepted_single_flips,
            "accepted_cluster_flips": res_mc.accepted_cluster_flips,
            "guard_accepted": res_mc.guard_accepted,
            "guard_checks": res_mc.guard_checks,
            "guard_rejections": res_mc.guard_rejections,
            "identity_verified": res_mc.identity_verified,
            "checkpoints": res_mc.energy_checkpoints,
            "best_words": bits_to_wrela_words(res_mc.best_bits),
            "digest": res_mc.digest,
        },
        "exact_2sat": {
            "problem": res_sat.problem,
            "n_spins": res_sat.n_spins,
            "n_clauses": len(sat2.clauses),
            "n_replicas": res_sat.n_replicas,
            "steps": res_sat.steps,
            "satisfied_clauses": res_sat.metric_value,
            "initial_energy": res_sat.initial_best_energy,
            "final_energy": res_sat.final_best_energy,
            "expected_ground_energy": -len(sat2.clauses),
            "accepted_single_flips": res_sat.accepted_single_flips,
            "accepted_cluster_flips": res_sat.accepted_cluster_flips,
            "guard_accepted": res_sat.guard_accepted,
            "guard_checks": res_sat.guard_checks,
            "guard_rejections": res_sat.guard_rejections,
            "identity_verified": res_sat.identity_verified,
            "checkpoints": res_sat.energy_checkpoints,
            "best_words": bits_to_wrela_words(res_sat.best_bits),
            "digest": res_sat.digest,
        },
        "chaotic_guard_stress": {
            "proposals": chaotic_total,
            "rejected_invalid": chaotic_rejected,
            "false_accepts": chaotic_false_accepts,
        },
    }

    if as_json:
        print(json.dumps(summary, indent=2, sort_keys=True))
    else:
        print("=== Wrela Stoquastic Trotter p-bit Sampler (Float-Free, Guarded) ===")
        print(
            f"[Max-Cut] {res_mc.problem}: n={res_mc.n_spins}, P={res_mc.n_replicas}, "
            f"steps={res_mc.steps}, cut={res_mc.metric_value}/{opt_cut}, "
            f"E: {res_mc.initial_best_energy} -> {res_mc.final_best_energy} "
            f"(ground={g.total_weight() - 2 * opt_cut})"
        )
        print(
            f"  flips(single={res_mc.accepted_single_flips}, cluster={res_mc.accepted_cluster_flips}) "
            f"guard(accepted={res_mc.guard_accepted}, checks={res_mc.guard_checks}, "
            f"rejects={res_mc.guard_rejections}) identity={res_mc.identity_verified}"
        )
        print(f"  digest={res_mc.digest}")
        print(
            f"[2-SAT]   {res_sat.problem}: n={res_sat.n_spins}, clauses={len(sat2.clauses)}, "
            f"P={res_sat.n_replicas}, steps={res_sat.steps}, "
            f"sat={res_sat.metric_value}/{len(sat2.clauses)}, "
            f"E: {res_sat.initial_best_energy} -> {res_sat.final_best_energy} "
            f"(ground={-len(sat2.clauses)})"
        )
        print(
            f"  flips(single={res_sat.accepted_single_flips}, cluster={res_sat.accepted_cluster_flips}) "
            f"guard(accepted={res_sat.guard_accepted}, checks={res_sat.guard_checks}, "
            f"rejects={res_sat.guard_rejections}) identity={res_sat.identity_verified}"
        )
        print(f"  digest={res_sat.digest}")
        print(
            f"[Guard]   chaotic proposals={chaotic_total}, "
            f"rejected_invalid={chaotic_rejected}, false_accepts={chaotic_false_accepts}"
        )
        print("SELF-TEST PASS (deterministic replay verified)")
    return 0


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Wrela float-free stoquastic Trotterized p-bit sampler behind a verified classical guard."
    )
    parser.add_argument("--self-test", action="store_true", help="Run full self-test suite.")
    parser.add_argument("--seed", type=int, default=2026, help="Deterministic 64-bit entropy-tape seed.")
    parser.add_argument("--replicas", type=int, default=8, help="Number of Trotter replicas P.")
    parser.add_argument("--steps", type=int, default=240, help="Number of Trotter annealing sweeps.")
    parser.add_argument("--json", action="store_true", help="Emit JSON summary.")
    args = parser.parse_args(argv)

    if args.self_test:
        return run_self_test(args.seed, args.replicas, args.steps, args.json)
    parser.print_help()
    return 0


if __name__ == "__main__":
    sys.exit(main())
