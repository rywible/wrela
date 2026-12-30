"""Independent Blinded Synthesis Evaluation Harness (Track S — AU-S1).

Strict evaluator isolation invariant:
  - This package is owned exclusively by the independent synthesis evaluation steward.
  - Sealed split seeds, holdout generators, and reference oracles live strictly here
    and MUST NEVER be exported into producer input bundles, training outputs,
    telemetry streams, `cas_seed/synthesis/s2_producer/`, or `.cas/`.
"""

SCHEMA_VERSION_MANIFEST = "wrela.au.synthesis_manifest.v1"
SCHEMA_VERSION_SCORECARD = "wrela.au.synthesis_scorecard.v1"
SCHEMA_VERSION_SUBMISSION = "wrela.au.synthesis_submission.v1"
SCHEMA_VERSION_PRODUCER_BUNDLE = "wrela.au.synthesis_producer_bundle.v1"

BENCHMARK_VERSION = "au-s1-v1"
BENCHMARK_TARGETS = ("rv64im", "wasm_int")
REQUIRED_FAMILIES = (
    "selection_with_ties",
    "stable_sequence_transforms",
    "bounded_state_machines",
)
SPLIT_NAMES = (
    "public_calibration",
    "private_qualification",
    "promotion_panel",
    "final_sealed",
)
DISPOSITIONS = ("solved", "unsupported", "refuted", "timed_out", "failed")
