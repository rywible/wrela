#!/usr/bin/env python3
"""Reserved 4-Split Seed Commitments & Sealed Split Access Control (AU-S1).

SECURITY / ISOLATION BOUNDARY:
  - This module belongs exclusively to the independent synthesis evaluation owner
    (Track S — AU-S1 / AU-S3).
  - Producer authors (`AU-S2`, `cas_seed/synthesis/s2_producer/`) MUST NOT import
    or read this module, nor receive any outputs from `private_qualification`,
    `promotion_panel`, or `final_sealed` outside an authorized blind evaluation job.
  - `public_calibration` is the ONLY split materialized under `cas_seed/synthesis/`.
  - `private_qualification`, `promotion_panel`, and `final_sealed` are generated strictly
    on demand from their reserved domain-separated seeds and verified against pinned
    SHA-256 commitments before scoring.
"""

from __future__ import annotations

import dataclasses
from typing import Dict, List, Optional, Tuple

from . import BENCHMARK_TARGETS, BENCHMARK_VERSION, REQUIRED_FAMILIES, SPLIT_NAMES
from .task_generator import GeneratedTask, domain_sha256, generate_split_tasks


@dataclasses.dataclass(frozen=True)
class SplitSpec:
    """Committed configuration and reserved seed metadata for one disjoint split."""

    split: str
    epoch: str
    release_scope: str
    sealed: bool
    authorized_seed_material: str
    satisfiable_count: int
    negative_count: int
    per_family_satisfiable: Dict[str, int]
    allow_g4_anchors: bool
    rotation_policy: str

    @property
    def seed_commitment_sha256(self) -> str:
        """Public cryptographic commitment to the split seed (safe to publish prior to unsealing)."""
        payload = f"{BENCHMARK_VERSION}|{self.split}|{self.epoch}|{self.authorized_seed_material}".encode("utf-8")
        return domain_sha256("wrela.au.s1.seed_commitment", payload)

    @property
    def derived_generator_seed_hex(self) -> str:
        """Deterministic 256-bit generator seed derived from the authorized preimage."""
        payload = f"{BENCHMARK_VERSION}|{self.split}|{self.epoch}|gen|{self.authorized_seed_material}".encode("utf-8")
        return domain_sha256("wrela.au.s1.generator_seed", payload)

    def public_commitment_summary(self, manifest_sha256: str) -> Dict[str, object]:
        """Safe public commitment record published before unsealing (contains ZERO seed preimages)."""
        return {
            "split": self.split,
            "epoch": self.epoch,
            "release_scope": self.release_scope,
            "sealed": self.sealed,
            "seed_commitment_sha256": self.seed_commitment_sha256,
            "manifest_sha256": manifest_sha256,
            "satisfiable_count": self.satisfiable_count,
            "negative_count": self.negative_count,
            "total_task_count": self.satisfiable_count + self.negative_count,
            "per_family_satisfiable": dict(self.per_family_satisfiable),
            "expected_targets": list(BENCHMARK_TARGETS),
            "allow_g4_anchors": self.allow_g4_anchors,
            "rotation_policy": self.rotation_policy,
        }


# ---------------------------------------------------------------------------
# Reserved 4-Split Seed Commitments (Independent, Disjoint, Pre-Committed)
# ---------------------------------------------------------------------------

_SPLIT_SPECS: Dict[str, SplitSpec] = {
    "public_calibration": SplitSpec(
        split="public_calibration",
        epoch="au-s1-epoch-1",
        release_scope="producer_development_and_g4_calibration",
        sealed=False,
        authorized_seed_material="wrela-au-s1-public-calibration-2026-e1-9f3a7c1d4b82e605",
        satisfiable_count=12,
        negative_count=3,
        per_family_satisfiable={
            "selection_with_ties": 4,
            "stable_sequence_transforms": 4,
            "bounded_state_machines": 4,
        },
        allow_g4_anchors=True,
        rotation_policy="public_regression_permanent_never_used_for_blind_claims",
    ),
    "private_qualification": SplitSpec(
        split="private_qualification",
        epoch="au-s1-epoch-1",
        release_scope="au_s1_sealed_baseline_and_s2_qualification",
        sealed=True,
        authorized_seed_material="wrela-au-s1-private-qual-sealed-2026-e1-4c81d2f9e0a63b74",
        satisfiable_count=30,
        negative_count=6,
        per_family_satisfiable={
            "selection_with_ties": 10,
            "stable_sequence_transforms": 10,
            "bounded_state_machines": 10,
        },
        allow_g4_anchors=False,
        rotation_policy="retire_after_qualification_campaign_rotate_epoch_seed_for_next_candidate",
    ),
    "promotion_panel": SplitSpec(
        split="promotion_panel",
        epoch="au-s1-epoch-1",
        release_scope="candidate_promotion_and_au_s3_comparison",
        sealed=True,
        authorized_seed_material="wrela-au-s1-promotion-panel-sealed-2026-e1-7a19e5c0b48d2f63",
        satisfiable_count=30,
        negative_count=6,
        per_family_satisfiable={
            "selection_with_ties": 10,
            "stable_sequence_transforms": 10,
            "bounded_state_machines": 10,
        },
        allow_g4_anchors=False,
        rotation_policy="disjoint_from_private_qualification_and_final_sealed_retire_on_use",
    ),
    "final_sealed": SplitSpec(
        split="final_sealed",
        epoch="au-s1-epoch-1",
        release_scope="r1_and_r4_final_release_qualification_reserved",
        sealed=True,
        authorized_seed_material="wrela-au-s1-final-release-sealed-2026-e1-d36b04f8a21c9e57",
        satisfiable_count=30,
        negative_count=6,
        per_family_satisfiable={
            "selection_with_ties": 10,
            "stable_sequence_transforms": 10,
            "bounded_state_machines": 10,
        },
        allow_g4_anchors=False,
        rotation_policy="strictly_reserved_for_r1_r4_release_claims_single_unseal_per_release",
    ),
}

# Reserved future-release seed commitments (unmaterialized epoch-2+ slots)
RESERVED_FUTURE_RELEASE_COMMITMENTS: List[Dict[str, str]] = [
    {
        "release_slot": "r1_post_rotation_epoch_2",
        "seed_commitment_sha256": domain_sha256(
            "wrela.au.s1.future_release_commitment",
            b"wrela-au-s1-future-r1-epoch-2-reserved-8b42f1c9a0d57e31",
        ),
        "status": "reserved_unopened",
    },
    {
        "release_slot": "r4_combined_handoff_epoch_2",
        "seed_commitment_sha256": domain_sha256(
            "wrela.au.s1.future_release_commitment",
            b"wrela-au-s1-future-r4-epoch-2-reserved-2e7d9a04c61f8b53",
        ),
        "status": "reserved_unopened",
    },
]


def get_split_spec(split: str) -> SplitSpec:
    if split not in _SPLIT_SPECS:
        raise ValueError(f"unknown split {split!r}; expected one of {SPLIT_NAMES}")
    return _SPLIT_SPECS[split]


def list_split_specs() -> List[SplitSpec]:
    return [_SPLIT_SPECS[name] for name in SPLIT_NAMES]


def materialize_split_on_demand(
    split: str,
    *,
    authorized_evaluator: bool = False,
    seed_override: Optional[str] = None,
) -> Tuple[SplitSpec, List[GeneratedTask]]:
    """Deterministically materialize tasks for `split` from its authorized seed.

    Fail-closed guard: sealed splits (`private_qualification`, `promotion_panel`,
    `final_sealed`) REQUIRE `authorized_evaluator=True` so accidental producer imports
    cannot silently unseal holdout contracts or reference oracles.
    """
    spec = get_split_spec(split)
    if spec.sealed and not authorized_evaluator:
        raise PermissionError(
            f"SEALED SPLIT ACCESS DENIED: split '{split}' is sealed; "
            f"producer code MUST NOT access sealed splits or holdout reference oracles."
        )
    seed_hex = (
        domain_sha256("wrela.au.s1.generator_seed", seed_override.encode("utf-8"))
        if seed_override is not None
        else spec.derived_generator_seed_hex
    )
    tasks = generate_split_tasks(split, seed_hex)

    # Structural sanity assertions on every generated split
    sat = [t for t in tasks if t.satisfiable]
    neg = [t for t in tasks if not t.satisfiable]
    assert len(sat) == spec.satisfiable_count, (
        f"split {split}: expected {spec.satisfiable_count} satisfiable tasks, got {len(sat)}"
    )
    assert len(neg) == spec.negative_count, (
        f"split {split}: expected {spec.negative_count} negative tasks, got {len(neg)}"
    )
    for fam in REQUIRED_FAMILIES:
        got = sum(1 for t in sat if t.family == fam)
        exp = spec.per_family_satisfiable[fam]
        assert got == exp, f"split {split}: family {fam} expected {exp} tasks, got {got}"
    if not spec.allow_g4_anchors:
        anchors = [t.task_id for t in tasks if t.is_g4_anchor]
        assert not anchors, f"split {split}: sealed split MUST contain 0 G4 anchors, found {anchors}"
        unseen_by_fam = {
            fam: sum(1 for t in sat if t.family == fam and t.unseen_structure)
            for fam in REQUIRED_FAMILIES
        }
        for fam, cnt in unseen_by_fam.items():
            assert cnt >= 2, (
                f"split {split}: family {fam} must include >=2 unseen structural templates, got {cnt}"
            )
    return spec, tasks
