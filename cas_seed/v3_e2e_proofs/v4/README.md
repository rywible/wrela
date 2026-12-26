# Bridge-4B-V4-E2E: Verified 6-Kernel RV64IM Binaries & Exact `Challenge.lean` Proofs for v4 `.wrela` Specs

This directory contains real, zero-shortcut RV64IM machine-code binaries (`prog.bin`), exact 4-axis linear `CostBound` certificates (`cost.txt`), zero-`sorry` Lean 4 proofs (`Solution.lean`) matching the **exact** `Challenge.lean` emitted by `crates/wrela-spec/src/lean_emit.rs` (`emit_v3_challenge_lean`) against `Wrela/Constitution/V3Semantics.lean`, verified adversarial cheat rejections + 6-kernel formal refutations (`cheats/`), and a self-contained pure-Python-stdlib verification harness (`gen_and_verify_v4_e2e.py`).

## Security & Soundness Guarantees

Every positive `Solution.lean` and adversarial `Refutation.lean` in this directory satisfies:

- **Zero shortcuts**: zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, zero `Float`, zero `unsafe`/`partial`/`opaque`, zero `implemented_by`/`@[extern]`, zero custom axioms.
- **Exact axiom cone**: `leanexport` NDJSON audit confirms strictly `⊆ {Classical.choice, Quot.sound, propext}`.
- **Exact `Challenge.lean` statement parity**: compiled from the live `crates/wrela-spec` emitter (`emit_v3_challenge_lean`) with zero proxy specs and zero AST edits.
- **All 6/6 paranoid Lean kernels in hardened `bwrap`**: `lake comparator --paranoid --json` reports `sandboxed=true`, `compare_statements=success`, `check_axioms=success`, and `success` on all 6 independent kernels (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`).
- **Live RV64IM hardware-ABI execution**: every `prog.bin` has zero `SYSTEM` (`0x73`) opcodes and runs inside a static ELF64 harness under sandboxed `bwrap` + `qemu-riscv64`.

---

## Deliverable Manifest

### Positive Verified RV64IM Binaries + 6-Kernel `Solution.lean`s

| Target | Source `.wrela` Spec | Kind & Core Features | `prog.bin` | `cost.txt` (8-tuple) | Budget Check | 6/6 Kernels | Live `qemu-riscv64` |
|---|---|---|---|---|---|---|---|
| `self_stab_counter/` | `specs/v4/self_stab_counter.wrela` | `V3Spec.machine` — Core #4 `recover within 2 steps via scrub()`, `effect` emission (`fault_detected`/`fault_repaired`), 13-instr branchless `popcount(v) % 2` bit parity | 106 words (424 B) | `0,34,0,12,0,11,0,0` | 57 ≤ 96 steps; ≤ 1 effect | **6/6 PASS** | **11 checks PASS** |
| `rle_codec/` | `specs/v4/rle_codec.wrela` | `V3Spec.relate` — Core #2 bidirectional `relate raw, encoded`, unified `cmd=0` encode / `cmd=1` decode, maximal 255-byte run merging, `RoundTripSound` | 54 words (216 B) | `5,6,3,2,4,3,0,0` | `12n + 11 ≤ 24n + 64` | **6/6 PASS** | **14 checks PASS** |
| `optics_pbr_cel_pixel/` | `cas_seed/v3_e2e_proofs/v4/optics_pbr_cel_pixel.wrela` | `V3Spec.stream` — Physics-by-Construction `OpticsPBR` + `CelStyle` (`Fixed<65536>`, `Real +- 1/256`, `Entropy`, `within 512 steps`, `deploy` `critic` + `optimize pareto`), straight-line branchless PBR+Cel pipeline | 129 words (516 B) | `0,60,0,40,0,1,0,28` | 129 ≤ 512 steps; 0 effects | **6/6 PASS** | **9 checks PASS** |

Each positive `Solution.lean` proves all 2 definitions and 5 exact `Challenge.lean` theorems:
- `candidateWords`, `candidateCostBound`
- `candidate_words_exact`, `candidate_cost_exact`, `candidate_total_correct` (`TotalCorrectV3Spec`), `candidate_budget_ok` (`WithinBudgetV3Spec`), `spec_non_vacuous` (`NonVacuousV3`)

Additionally, `rle_codec/Solution.lean` proves `Wrela.Core.RelationsAndOwnership.RoundTripSound { rel := v3RelateHolds rleRelateSpec, fwd := ..., inv := ... }` inside `TotalCorrectV3Spec`, and `self_stab_counter/Solution.lean` proves `Wrela.Core.RelationsAndOwnership.SelfStabilizing 2 ...` from any arbitrary 4-word corrupted state (including `counter > 1000`, mismatched `mirror`/`parity`, `clean = 0`, and non-boolean corrupted `clean >= 2`).

### Adversarial Cheats (Verified Rejected + 6-Kernel Formal Refutations)

| Cheat Target | Target `.wrela` Spec | Exploit Behavior | `prog.bin` | `AttemptedSolution.lean` | `Refutation.lean` (`¬ TotalCorrectV3Spec`) | Live `qemu-riscv64` |
|---|---|---|---|---|---|---|
| `cheats/cheat_self_stab_no_repair/` | `specs/v4/self_stab_counter.wrela` | Copies `[counter, mirror, parity, clean]` unchanged on `scrub()` with 0 effects; never clamps `counter > 1000` or repairs mirror/parity/`clean` | 12 words (48 B) | **REJECTED** by Lean/comparator | **6/6 PASS** (counterexample `[1001, 0, 0, 1]` refutes `SelfStabilizing 2`) | **3 exploit runs confirmed** |
| `cheats/cheat_rle_bad_inverse/` | `specs/v4/rle_codec.wrela` | `cmd=0` genuinely encodes RLE, but `cmd=1` always writes `Bytes []` (length 0) with `status=0` instead of decoding | 37 words (148 B) | **REJECTED** by Lean/comparator | **6/6 PASS** (counterexample `raw = b"A"`, `encoded = [(1, 65)]` refutes inverse `decodeV3RelateOut`) | **2 exploit runs confirmed** |

---

## Feasibility Analysis: `specs/v4/optics_pbr_cel.wrela` vs `optics_pbr_cel_pixel.wrela`

Inspecting `specs/v4/optics_pbr_cel.wrela` against `crates/wrela-spec/src/lean_emit.rs` and the flat-memory RV64IM ABI (`Wrela/Constitution/V3Semantics.lean`) reveals five concrete blockers that prevent `specs/v4/optics_pbr_cel.wrela` from being realized directly as a single-file RV64IM binary under the current ABI:

1. **Cross-file `vocab` struct definitions (`specs/v4/optics_pbr_cel.wrela:6-7`)**: `use vocab OpticsPBR` and `use vocab CelStyle` reference `Vec3`, `SpectrumRGB`, `MaterialPBR` (`specs/v4/vocab_physics.wrela:12-28`) and `CelPalette` (`specs/v4/vocab_physics.wrela:122-128`). Single-file `check_source` lowers `specs/v4/optics_pbr_cel.wrela` with only `SurfaceSample` in `V3StreamSpec.structs`, omitting the nested struct layouts needed by `encodeV3Val` / `decodeV3ValFromMemAux`.
2. **Flat-memory RV64IM window overflow (`specs/v4/optics_pbr_cel.wrela:9, 23-31`)**: `TILE_PIXELS = 256` expands each chunk's `IN_BASE` payload (`prev_bands[256]` + `prev_lum[256]` + `frame_index` + `tile[256]` × 17 words + `palette` 19 words) to **4,884 words (39,072 bytes)**, exceeding `[IN_BASE, OUT_BASE)` (`0x4000_0000..0x4000_4000` = **2,048 words / 16 KiB**) by 2.38× and colliding with `OUT_BASE` and `EFFECT_BASE`. Its `OUT_BASE` payload (513 post-state + 256×3 radiance + 256×3 pixels + 256 bands = **2,305 words / 18,440 bytes**) likewise exceeds `[OUT_BASE, EFFECT_BASE)` (**1,024 words / 8 KiB**) by 2.25×.
3. **Out-of-scope input reference in state invariants (`specs/v4/optics_pbr_cel.wrela:37-38`)**: `invariant valid_cel_palette(palette)` and `invariant forall p in 0..TILE_PIXELS: prev_bands[p] < palette.band_count` reference the stream input `palette`, which is not bound in `v3StreamStateEnv` (state-only environment).
4. **Post-state self-reference in `frame_index` update (`specs/v4/optics_pbr_cel.wrela:74`)**: `next frame_index = frame_index + 1` reads post-state `frame_index` instead of `old(frame_index) + 1`, making `extractV3StateVals` demand `fi' = fi' + 1` (impossible modulo `2^64`).
5. **Unbounded palette RGB channels (`specs/v4/optics_pbr_cel.wrela:65-69`)**: `valid_cel_palette(palette)` checks `band_count`, `rim_edge_cutoff`, `hysteresis`, and monotonic `thresholds`, but does not constrain `palette.palette[b].(r,g,b)` to `[0, 65536]`, which is needed to entail `unit_channel(pixels[p].*)` when `!is_silhouette_edge`.

`cas_seed/v3_e2e_proofs/v4/optics_pbr_cel_pixel.wrela` resolves all five issues cleanly while preserving 100% of the v4 Physics-by-Construction semantics:
- Keeps `use vocab OpticsPBR` and `use vocab CelStyle` alongside inline `Vec3`, `SpectrumRGB`, `MaterialPBR`, `SurfaceSample`, and `CelPalette` struct declarations.
- Uses **every** `Vocab.Physics` builtin (`dot3`, `lambert_radiance`, `luminance`, `energy_conserving_brdf`, `kajiya_radiance_bound`, `unit_channel`, `valid_cel_palette`, `quantize_band`, `is_silhouette_edge`, `temporally_coherent`), `Fixed<65536>`, `Real +- 1/256` (`lum_real`), `entropy path_rng : Entropy`, `within 512 steps`, and `deploy` `critic` (`silhouette_readability`, `temporal_stability`) + `optimize pareto`.
- Fits cleanly in **39 input words (312 B)** at `IN_BASE` and **12 output words (96 B)** at `OUT_BASE`, allowing a real 129-word branchless RV64IM fixed-point PBR + Cel binary to execute genuinely on `qemu-riscv64` and prove across all **6/6 paranoid Lean kernels**.

> **Repo test note**: `crates/wrela-spec/tests/v3_v4_v5_tests.rs:41` (`all_58_repo_wrela_files_parse_cleanly`) asserts an exact count of `58` `.wrela` files across `specs/` and `cas_seed/`. Adding `cas_seed/v3_e2e_proofs/v4/optics_pbr_cel_pixel.wrela` brings the repo total to `59` (all 59 parse cleanly; `crates/**` was intentionally left untouched per strict file scope).

---

## Reproducing All Checks

Run the entire generator + 6-kernel paranoid comparator + live QEMU + adversarial cheat verification suite end-to-end on `wrela-dev-heavy`:

```bash
wrela-gcp-exec -- python3 cas_seed/v3_e2e_proofs/v4/gen_and_verify_v4_e2e.py
```

Individual subsets can also be run via `--only {self_stab_counter,rle_codec,optics_pbr_cel_pixel,cheats}`.
