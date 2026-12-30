# AU-S1 Public Calibration Corpus (`public_calibration`)

This directory contains **only** the public calibration split for Track S producer development (`AU-S2`).

## Evaluator Isolation Boundary

- Sealed splits (`private_qualification`, `promotion_panel`, `final_sealed`), reserved seed preimages,
  hidden test vectors, and independent Python reference oracles are owned exclusively by the independent
  evaluation harness (`scripts/au_synthesis_eval/`) and are **never** materialized in `cas_seed/synthesis/`.
- `manifest.json` publishes cryptographic SHA-256 seed commitments and split manifest digests for all 4
  disjoint splits so independent reviewers can verify zero cherry-picking and byte-identical reproducibility.
- Anchor tasks (`publ_*_anchor_*`) calibrate the live G4 6-kernel toolchain across `rv64im` and `wasm_int`;
  submitting pre-known anchor digests on fresh blind tasks is automatically rejected by the lookup-only guard.
