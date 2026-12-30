# AU-P7 (`EXP-7`): Can the Foundation Scale Without Spreading Trust?

- **Gate Verdict:** `QUALIFIED_WITH_SHARDED_INDEX_PARTITIONING` (`capability_blocked=False`)
- **Captured (UTC):** `2026-12-30T03:49:56Z`
- **Host:** `ip-172-31-3-39 (m7i.8xlarge)` (32 vCPUs, 123.8 GiB RAM, `leanprover/lean4:v4.37.1`)
- **Core Kernel ID (Tier 0A):** `1578f8c9891bdf60afcd5e1b0275acf3a9e4c338c73d715078cac2a58e5fbe1b` (`59` files, unchanged)
- **Runtime ID (Tier 1):** `6577473ce10a57882b80fb3dba1214c04f83d9fa1c1ebeb3f3308feac96285a5` (`16` files, unchanged)
- **Trusted Complexity (Constant O(1)):** Tier 0A Rust non-test LOC = `29327` (`evidence/` = `1137`), delta vs base = `0`, Tier 0/1/2A files modified = `0`
- **Percentile Method:** `nearest_rank_ceiling` (`idx = max(0, ceil(p * N) - 1) on sorted ascending samples`)

## 1. Executive Summary & Honest Scaling Limits

- **Zero oracle disagreements across all scales (1K to 1M nodes):** `false_negatives = 0`, `false_positives = 0` against 100% exhaustive Tier 0A forward recomputation (`wrela_admit::evidence::validate_admission_root`).
- **Zero trust in Tier 2A indexes:** Dropping, wiping, or poisoning `ReverseEvidenceIndex` produced `0` authoritative Tier 0A verdict divergences.
- **Zero oversized-closure escapes:** All `+1` limit probes (`RecordBytes`, `NodeCount`, `Depth`, `Fanout`, `TotalDecodedBytes`, and `HARD_LIMITS` bypass) were rejected fail-closed before uncontrolled work (`escapes = 0`, `uncontrolled_work_violations = 0`).
- **Non-register substrate isolation (`AU-T1` `DataflowWitness`):** Live `lake build WrelaTargets.Isa.DataflowWitness` succeeded with `0` transitive RV64 imports, `0` bad axioms, `0` generic Tier 0A evidence ISA leaks, and exact bidirectional scoped isolation.
- **Monolithic single-process index ceiling (`<= 512.0 MiB RSS`, `<= 2000.0 ms rebuild`):** Supported corpus sizes = `[1000, 10000, 100000]`; exceeded / unsupported monolithic sizes = `[1000000]`.
- **Cone-partitioned sharded tooling index (`<= 16384 nodes/shard`, `<= 256.0 MiB RSS`, `<= 500.0 ms/shard p99`):** Supported corpus sizes = `[100000, 1000000]`; unsupported = `[]`.

## 2. Corpus Scaling Sweep (`1,000` -> `1,000,000` Evidence Nodes)

### 2a. Monolithic Single-Process Tooling Index vs Exhaustive Tier 0A Forward Oracle

| Target Nodes | Actual Ev Nodes | Roots | Canonical Objects | Storage (MiB) | Max Closure Nodes | Max Closure WS (B) | Inc Val Median / p99 (us) | Cold Index Rebuild (ms) | Index RSS Delta (MiB) | Peak RSS HWM (MiB) | Oracle FN/FP | Monolithic Cap |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 1,000 | 1,000 | 62 | 1,514 | 0.67 | 21 | 4,808 | 92 / 117 | 4.90 | 0.98 | 5.75 | 0/0 | `SUPPORTED` |
| 10,000 | 10,000 | 625 | 15,102 | 6.70 | 21 | 4,808 | 97 / 129 | 56.29 | 9.86 | 22.29 | 0/0 | `SUPPORTED` |
| 100,000 | 100,000 | 6,250 | 150,945 | 67.00 | 21 | 4,808 | 174 / 227 | 1127.49 | 98.96 | 187.58 | 0/0 | `SUPPORTED` |
| 1,000,000 | 1,000,000 | 62,500 | 1,509,384 | 670.09 | 21 | 4,808 | 105 / 204 | 9493.69 | 989.24 | 1924.93 | 0/0 | `EXCEEDS_CAP (use sharded)` |

### 2b. Cone-Partitioned Sharded Tooling Index (`<= 16,384` Evidence Nodes/Shard)

| Target Nodes | Shards | Max Shard Nodes | Storage (MiB) | Peak RSS HWM (MiB) | Single-Shard Rebuild Med / p99 (ms) | All-Shards Stream Rebuild (ms) | Scoped SIMD Shards Loaded/Total | Scoped Dataflow Shards Loaded/Total | Oracle FN/FP | Sharded Cap |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 100,000 | 8 | 16,384 | 67.00 | 47.95 | 69.09 / 115.73 | 622.58 | 2/8 | 1/8 | 0/0 | `SUPPORTED` |
| 1,000,000 | 66 | 16,384 | 670.08 | 54.27 | 105.27 / 183.06 | 7378.33 | 14/66 | 10/66 | 0/0 | `SUPPORTED` |

## 3. Graph Validation: Deep Chains & Exponential-Path DAG Diamonds (O(V+E) Single Visit)

| Topology | Nodes | Paths (`2^k`) | Nodes Visited | Edge Checks | Max Depth | Decoded Bytes | Peak WS Bytes | Cold Med (us) | Warm Med / p99 (us) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Chain | 16 | 1 | 16 | 15 | 15 | 11,434 | 6,912 | 76 | 72 / 81 |
| Chain | 256 | 1 | 256 | 255 | 255 | 184,714 | 110,592 | 1248 | 1231 / 1249 |
| Chain | 4,096 | 1 | 4,096 | 4,095 | 4,095 | 2,957,194 | 1,769,472 | 22266 | 21910 / 22031 |
| Diamond | 16 | `2^5` | 16 | 20 | 10 | 12,079 | 5,456 | 80 | 76 / 89 |
| Diamond | 256 | `2^85` | 256 | 340 | 170 | 195,679 | 84,176 | 1334 | 1323 / 1344 |
| Diamond | 4,096 | `2^1365` | 4,096 | 5,460 | 2,730 | 3,133,279 | 1,343,696 | 23577 | 23458 / 23564 |

### Additional Graph Topologies Verified

- **Shared `prooflib` (2-level transitive):** 8 consumers invalidated, 8 disjoint roots untouched, FN/FP = `0/0`, undeclared indirect target rejected = `True`.
- **Alternative derivations + budget-only recheck:** same `RealizationId` (`True`), distinct roots (`True`), direct root survives prooflib cone rotation (`True`), budget-only recheck reuses `Refinement` + `CostBound` (`True`).
- **Multi-generation tools (`K1 <- CompilerC <- Elaborator`):** gen1+gen2 invalidated while gen0 preserved (`True`), conflicting `tool_artifact_digest` rejected (`True`).
- **Wide fan-out:** exact default `256` (`+1` rejected=`True`) and hard `1024` (`+1` rejected=`True`).
- **Supplier & scoped-model changes:** `6` dependent supplier roots invalidated, `12` disjoint roots untouched, FN/FP = `0/0`.

## 4. Mandatory Experiments 1–3: Scoped vs Global Invalidation & Index Loss/Corruption

| Experiment / Case | Total Roots | Oracle Invalidated | Index Invalidated | Unaffected | FN / FP | Notes |
|---|---:|---:|---:|---:|---:|---|
| Exp1 `scoped_target_cone_wasm_simd` | 68 | 16 | 16 | 52 | 0/0 | `errors={'TargetConeMismatch': 16}` |
| Exp1 `scoped_prooflib_clock_law` | 68 | 8 | 8 | 60 | 0/0 | `errors={'TargetConeMismatch': 8}` |
| Exp1 `scoped_supplier_journal_flush` | 68 | 8 | 8 | 60 | 0/0 | `errors={'TargetConeMismatch': 8}` |
| Exp1 `scoped_tool_compiler_c` | 68 | 8 | 8 | 60 | 0/0 | `errors={'MissingObject': 8}` |
| Exp2 `global_core_kernel_bump` | 68 | 68 | 68 | 0 | 0/0 | 100% `CoreKernelMismatch` |

### Experiment 3: Tier 2A Index Loss & Malicious Poisoning vs Tier 0A Authoritative Verdicts

| Tier 2A Index State | Untrusted SIMD Reported / Missed | Untrusted Prooflib Reported / Missed | Tier 0A Authoritative Verdict Divergences | Bit-for-Bit Identical |
|---|---:|---:|---:|---|
| `healthy_index` | 16 / 0 | 8 / 0 | 0 | `True` |
| `dropped_index_none` | 0 / 16 | 0 / 8 | 0 | `True` |
| `wiped_index_corrupt_clear` | 0 / 16 | 0 / 8 | 0 | `True` |
| `poisoned_drop_indirect_edges` | 16 / 0 | 0 / 8 | 0 | `True` |
| `poisoned_hide_wasm_simd` | 0 / 16 | 8 / 0 | 0 | `True` |

Cold rebuild recovery: `cold_rebuild_us = 2609 us`, `rebuilt_index_equals_original = True`.

## 5. Mandatory Experiment 4: Oversized Closure Early Rejection (Bounded Work)

| Probe ID | Limit Kind | Cap | Attempted | Graph Nodes | Store Loads | Bounded Cap | Exact Reject | Wall (us) |
|---|---|---:|---:|---:|---:|---:|---|---:|
| `max_record_bytes_default` | `RecordBytes` | 262,144 | 262,145 | 1 | 1 | 1 | `True` | 2 |
| `max_record_bytes_hard` | `RecordBytes` | 1,048,576 | 1,048,577 | 1 | 1 | 1 | `True` | 2 |
| `max_nodes_default` | `NodeCount` | 8,192 | 8,193 | 70,721 | 8,193 | 8,193 | `True` | 28369 |
| `max_nodes_hard` | `NodeCount` | 65,536 | 65,537 | 70,721 | 65,537 | 65,537 | `True` | 235696 |
| `max_depth_default` | `Depth` | 4,096 | 4,097 | 17,000 | 4,098 | 4,098 | `True` | 13505 |
| `max_depth_hard` | `Depth` | 16,384 | 16,385 | 17,000 | 16,386 | 16,386 | `True` | 57412 |
| `max_depth_asymmetric_diamond_cached_height` | `Depth` | 4 | 5 | 6 | 7 | 7 | `True` | 32 |
| `max_fanout_default` | `Fanout` | 256 | 257 | 258 | 1 | 1 | `True` | 2 |
| `max_fanout_hard` | `Fanout` | 1,024 | 1,025 | 1,026 | 1 | 1 | `True` | 2 |
| `max_total_decoded_bytes_default` | `TotalDecodedBytes` | 33,554,432 | 33,573,168 | 1,100 | 1,908 | 2,199 | `True` | 125392 |
| `hard_limits_bypass_attempt_1m_monolithic_closure` | `InvalidLimits` | 65,536 | 1,000,000 | 1,000,000 | 0 | 0 | `True` | 1 |

## 6. Mandatory Experiment 5: Non-Register `AU-T1` `DataflowWitness` & Zero Core Leakage

- **Target module:** `WrelaTargets.Isa.DataflowWitness` (`target_cone_id = 40413c072ce4e9b4c950182ed88c4c8378da8401ea6b3a5461c77c70651baab9`, single-module cone = `True`)
- **Canonical program image:** `affineFilterWindowDag` (`13` bytes `WDF1`, `sha256 = 5e8ff1f84e4fa6e5a2b238455f41c8b9bcdb41d730564988dd8338dfb82a1ad6`), cost model `wrela.cost.combinational_dataflow_3axis`
- **Live Lean verification:** `lake build WrelaTargets.Isa.DataflowWitness` ok = `True` (0.1397s); compiled `.olean` audit: `imports_rv64 = False`, `forbidden_imports = []`, `audited_decls = 268`, `bad_axioms = 0`, `axioms = ['Classical.choice', 'Quot.sound', 'propext']`
- **Scoped isolation:** Rotating `DataflowWitness` invalidates ONLY `DataflowWitness` (`True`, FN/FP = `0/0`); rotating `WasmSimd` leaves `DataflowWitness` untouched (`True`, FN/FP = `0/0`); undeclared `DataflowWitness` module rejected (`True`: `UndeclaredTargetModule(WrelaTargets.Isa.DataflowWitness)`).
- **Zero machine facts in generic Tier 0A evidence definitions:** Scanned `4` files in `tcb/wrela-admit/src/evidence/`; `machine_fact_leaks_count = 0`.

## 7. Explicit Unsupported Sizes & Architectural Conclusion

- **Explicitly unsupported single supplied closures:** Any closure exceeding `HARD_LIMITS` (`max_nodes > 65,536`, `max_depth > 16,384`, `max_fanout > 1,024`, `max_record_bytes > 1,048,576`, `max_total_decoded_bytes > 134,217,728`) is refused fail-closed before uncontrolled work.
- **Monolithic vs sharded tooling indexes:** Monolithic single-process reverse indexing scales cleanly through `100,000` nodes within the `512.0 MiB` / `2000.0 ms` envelope, and exceeds that envelope at `[1000000]`. Cone-partitioned sharded tooling indexes (`<= 16,384` nodes/shard) keep OS Peak RSS and per-shard rebuild latency strictly O(1) bounded all the way to `1,000,000` corpus nodes while preserving `0` false negatives, `0` false positives, and `0` Tier 0A TCB growth.
