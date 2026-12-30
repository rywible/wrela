# Wrela Longitudinal Computational Economics Dashboard (`AU-P0`)

> **Governance & Non-Authority Notice:** This dashboard is deterministically rebuilt strictly from **immutable raw permitted evidence fragments** under [`docs/unification/dashboard/fragments/`](fragments/). It **NEVER** computes a composite score (`composite_score_forbidden=true`), **NEVER** acts as activation or installation authority (`activation_authority=false`, `authorizes_installation=false`), and missing experimental metrics are explicitly labeled `unavailable` (NEVER `0` and NEVER a blocker for Foundation gate `F5`).

## 1. Published Generation Snapshots & Pinned Environments

| Field | `gen0_g4_seed` ([`snapshot_gen0_g4.json`](snapshot_gen0_g4.json)) | `gen0_f0_calibrated` ([`snapshot_gen0_f0.json`](snapshot_gen0_f0.json)) |
|---|---|---|
| **Snapshot ID** | `snapshot_gen0_g4` | `snapshot_gen0_f0` |
| **Parent Snapshot** | `None` | `snapshot_gen0_g4` |
| **Revision SHA** | `db36f14a3ab1` | `52c7a7f50f64` |
| **Evaluation Epoch** | `epoch_g4_au00_2026_12` | `epoch_f0_live_probe_2026_12` |
| **Producer** | `g4_curated_reference_calibration` (`G4-762bef7`) | `g4_historical_baseline_probe` (`G4-on-F0-52c7a7f`) |
| **Panel Manifest** | `panel_g4_au00_calibration_v1` (`7` pos / `10` total) | `panel_f0_fresh_calibration_v1` (`5` pos / `6` total) |
| **Host Class** | `m7i.8xlarge` (32 vCPU, 123.8 GiB, `x86_64`) | `m7i.8xlarge` (32 vCPU, 123.8 GiB, `x86_64`) |
| **Resource Units** | `vcpu_hours`, `wall_seconds` (no CPU/GPU conversion) | `vcpu_hours`, `wall_seconds` (no CPU/GPU conversion) |
| **Cache State** | `warm_base_with_isolated_temp_cas` | `warm_olean_clean_temp_cas` |
| **Comparator** | `wrela-admit-6kernel-comparator` (`6/6`, sandboxed=`True`) | `wrela-admit-6kernel-comparator` (`6/6`, sandboxed=`True`) |
| **`core_kernel_id`** | `106e6b765a0feb0e...` | `106e6b765a0feb0e...` |
| **`runtime_id`** | `841d6e101b14c07e...` | `841d6e101b14c07e...` |
| **Snapshot Content SHA-256** | `da875c4f86c272e3...` | `8061f06d4a472320...` |
| **Independent Reconciliation** | `PASS` (337 fields, 0 diffs) | `PASS` (253 fields, 0 diffs) |

## 2. All 10 Mandatory Measures (Tracked Separately — Zero Composite Score)

| # | Measure | `gen0_g4_seed` | `gen0_f0_calibrated` |
|---:|---|---|---|
| 1 | `synthesis_productivity` | **`unavailable`** (blocks_f5=`false`; awaits `AU-S1, AU-S2, AU-S3, AU-P1`) | **`unavailable`** (blocks_f5=`false`; awaits `AU-S1, AU-S2, AU-S3, AU-P1`) |
| 2 | `cost_per_new_behavior` | **64.4945s** (`0.03583` vCPU-hr) / behavior (n=`6` distinct BehaviorIds, multi-target dedup=`1`, admitted-not-exec=`0`, campaign wall=`386.967s`) | **58.430667s** (`0.032461` vCPU-hr) / behavior (n=`3` distinct BehaviorIds, multi-target dedup=`1`, admitted-not-exec=`1`, campaign wall=`175.292s`) |
| 3 | `time_to_first_admission` | median=**22.73s** (reached=`True`, completion=`7/7` = `1.0`, timeouts=`0`) | median=**17.021s** (reached=`True`, completion=`5/5` = `1.0`, timeouts=`0`) |
| 4 | `marginal_verification_cost` | marginal check median=**22.73s** (n=`7`), storage median=`not_recorded`; cold setup=`159.977s` (7 items) | marginal check median=**17.019s** (n=`5`), storage median=`11090820.0 B`; cold setup=`87.617s` (3 items) |
| 5 | `cross_contract_proof_reuse` | **`unavailable`** (blocks_f5=`false`; awaits `AU-E1, AU-E2, AU-O3, AU-P2`) | **`unavailable`** (blocks_f5=`false`; awaits `AU-E1, AU-E2, AU-O3, AU-P2`) |
| 6 | `novel_abstractions_reused` | **`unavailable`** (blocks_f5=`false`; awaits `AU-O3, AU-P2, AU-L4`) | **`unavailable`** (blocks_f5=`false`; awaits `AU-O3, AU-P2, AU-L4`) |
| 7 | `mining_return` | **`unavailable`** (blocks_f5=`false`; awaits `AU-M1, AU-M6, AU-P6, AU-Y2`) | **`unavailable`** (blocks_f5=`false`; awaits `AU-M1, AU-M6, AU-P6, AU-Y2`) |
| 8 | `successor_improvement` | **`unavailable`** (blocks_f5=`false`; awaits `AU-L3, AU-L5, AU-P3, AU-X5`) | **`unavailable`** (blocks_f5=`false`; awaits `AU-L3, AU-L5, AU-P3, AU-X5`) |
| 9 | `transfer` | **`unavailable`** (blocks_f5=`false`; awaits `AU-L6, AU-X5, AU-Y4`) | **`unavailable`** (blocks_f5=`false`; awaits `AU-L6, AU-X5, AU-Y4`) |
| 10 | `trusted_complexity` | 0A=`28189` LOC / `1551` defs, 0B=`2197` defs, 1=`20572` LOC / `22` rec-edges; deltas=`0`, overruns=**`0`**, within_budget=`True` | 0A=`28189` LOC / `1551` defs, 0B=`2197` defs, 1=`20572` LOC / `22` rec-edges; deltas=`0`, overruns=**`0`**, within_budget=`True` |

## 3. Live Historical Producer Probe Breakdown (`gen0_f0_calibrated` on `panel_f0_fresh_calibration_v1`)

| Target | Positive Tasks | Completed | Timeouts | TTFA Survival Median (s) | Marginal Checking Median (s) | Marginal Validation Median (s) | Marginal CAS Storage Median (B) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `rv64im` | 4 | 4 | 0 | 16.813 | 16.811 | 0.018 | 10939643.5 |
| `wasm_int` | 1 | 1 | 0 | 19.081 | 19.079 | 0.019 | 12226889.0 |

## 4. Longitudinal Comparison (`gen0_g4_seed` vs `gen0_f0_calibrated`)

### 4.1 Full-Panel Comparison (Demonstrating `CHANGED_DENOMINATOR` Guard)

- **Hardware comparable:** `True` (both `m7i.8xlarge`, 32 vCPU, 123.8 GiB, `x86_64`, `vcpu_hours`, comparator=`6/6` sandboxed=`True`)
- **Denominator comparable:** `False` — `panel_g4_au00_calibration_v1` (7 pos / 10 total) vs `panel_f0_fresh_calibration_v1` (5 pos / 6 total)
- **Series splice allowed:** `False` (splicing blocked with `CHANGED_DENOMINATOR`!)
- **Detected Guard (`CHANGED_DENOMINATOR`):** Panel/denominator changed between 'snapshot_gen0_g4' (panel=panel_g4_au00_calibration_v1, pos=7) and 'snapshot_gen0_f0' (panel=panel_f0_fresh_calibration_v1, pos=5); panel-level rate splicing blocked.

### 4.2 Matched-Denominator Shared Anchor Comparison (`panel_shared_anchor_v1`: 3 tasks / 2 BehaviorIds)

- **Hardware comparable:** `True` | **Denominator comparable:** `True` | **Series splice allowed:** `True`
- **Composite score forbidden:** `True` | **Mixed outcome (gain alongside regression):** `False` | **Regression offset by gain:** `False`

| Measure | Direction | `gen0_g4_seed` | `gen0_f0_calibrated` | Delta | Rel % | Unit |
|---|---|---:|---:|---:|---:|---|
| `synthesis_productivity` | `unavailable` | — | — | — | — | — |
| `cost_per_new_behavior` | **`gain`** | 27.296 | 26.3195 | -0.976500 | -3.58% | `wall_seconds_per_behavior` |
| `time_to_first_admission` | **`gain`** | 17.11 | 17.021 | -0.089000 | -0.52% | `wall_seconds` |
| `marginal_verification_cost` | **`gain`** | 17.11 | 17.019 | -0.091000 | -0.53% | `wall_seconds` |
| `cross_contract_proof_reuse` | `unavailable` | — | — | — | — | — |
| `novel_abstractions_reused` | `unavailable` | — | — | — | — | — |
| `mining_return` | `unavailable` | — | — | — | — | — |
| `successor_improvement` | `unavailable` | — | — | — | — | — |
| `transfer` | `unavailable` | — | — | — | — | — |
| `trusted_complexity` | **`unchanged`** | 48761.0 | 48761.0 | +0.000000 | +0.00% | `trusted_rust_non_test_loc` |

## 5. Integrity, Reconciliation & Anomaly Detection Coverage

| Check / Detector | Mechanism | Enforcement |
|---|---|---|
| **Immutable Raw Fragments** | Canonical SHA-256 `payload_sha256` + upstream `source_provenance` SHA-256 + forbidden summary key scan + fail-closed panel registration | Fail-closed (`FRAGMENT_DIGEST_MISMATCH`, `EDITABLE_SUMMARY_FORBIDDEN`, `UNKNOWN_PANEL_MANIFEST`, `PANEL_MANIFEST_MISMATCH`) |
| **Independent Recomputation** | Separate pure-Python verifier sharing zero aggregation helpers (`--reconcile`), covering top-level totals plus `m2`/`m3`/`m4` sub-breakdowns | Exact reconciliation (`0` discrepancies on both snapshots) |
| **(1) Duplicated Solve** | Rejects duplicate `task_id` and `(behavior_id, target)` both within AND across fragments, prior-solved claimed as new, and multi-target double-count claims | Fail-closed (`DUPLICATED_SOLVE`) |
| **(2) Omitted Timeout** | Exact panel manifest task-ID + `task_role`/`target`/`behavior_id` bijection + `positive_task_count` parity + nonzero timeout cost + right-censored survival median (`median_reached=false` when <50%) | Fail-closed (`OMITTED_TIMEOUT`) |
| **(3) Changed Denominator** | Compares pinned `panel_id`, `panel_sha256`, `positive_task_count` before rate deltas | Blocks rate splicing (`CHANGED_DENOMINATOR`) |
| **(4) Incomparable Hardware** | Compares `instance_type`, `cpu_model`, `vcpus`, `ram_gib`, `arch`, `compute_unit`, `gpu_unit`, and `comparator.{quorum, sandboxed}`; forbids CPU/GPU conversion | Blocks series splicing (`INCOMPARABLE_HARDWARE`) |
| **(5) Regression Alongside Gain** | Per-measure signed directions (`gains` & `regressions` listed side-by-side, `mixed_outcome=true`, zero composite score, `offset_by_perf_wins=false`) | Enforced (`REGRESSION_ALONGSIDE_GAIN`) |

### 5.1 Deterministic Non-Collapsing Mixed-Outcome Demonstration (`--self-test` Fixture)

> *Note: Deterministic synthetic verification fixture computed directly by `compare_snapshots` (strictly separate from live Gen0 observations above) proving that gains and regressions on matched panel & hardware are displayed side-by-side without collapsing into a composite score or letting performance wins offset trusted complexity overruns.*

- `mixed_outcome=True`, `composite_score_forbidden=True`, `regression_offset_by_gain=False`, `trusted_complexity_offset_by_perf_wins=False`, `complexity_gate_violated=True`

| Measure | Direction | Baseline | Candidate | Delta | Rel % | Unit |
|---|---|---:|---:|---:|---:|---|
| `marginal_verification_cost` | **`gain`** | 18.0 | 13.0 | -5.000000 | -27.78% | `wall_seconds` |
| `time_to_first_admission` | **`regression`** | 40.0 | 55.0 | +15.000000 | +37.50% | `wall_seconds` |
| `cost_per_new_behavior` | **`regression`** | 136.0 | 153.5 | +17.500000 | +12.87% | `wall_seconds_per_behavior` |
| `trusted_complexity` | **`regression`** | 48761.0 | 48881.0 | +120.000000 | +0.25% | `trusted_rust_non_test_loc` |

## 6. Append-Only Corrections & Errata Provenance Ledger

- No corrections recorded yet (`docs/unification/dashboard/corrections.json`: 0 entries). Historical snapshots remain immutable; any future correction appends a signed provenance record without mutating prior snapshots.
