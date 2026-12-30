# Gate F0 Baseline — Architectural Unification (`AU-00`)

Gate F0 pins the closed **G4** checkpoint (`762bef7`, reconciled at `0ef7fb1`) without modifying any Tier 0A, Tier 0B, or Tier 1 files. Both trusted cryptographic identities remain bit-for-bit unchanged:

| Identity | Tier | Domain | Live SHA-256 Digest | Files |
|---|---|---|---|---:|
| `core_kernel_id` | Tier 0A | `wrela.kernel_id` | `106e6b765a0feb0e85dc6aee8363ee94f0f91edcaf1d2647a0f33814bcc35043` | 51 |
| `runtime_id` | Tier 1 | `wrela.runtime_id` | `841d6e101b14c07ec53c2d78ed1cfedf7e508d95717f786f650dfb6152bbca09` | 13 |

## 1. Machine-Readable F0 Artifacts

- **Trusted Complexity Ledger & Budget Gate:** [`docs/unification/complexity_ledger_g4.json`](complexity_ledger_g4.json) · Generator/checker: [`scripts/au_complexity_ledger.py`](../../scripts/au_complexity_ledger.py)
- **G4 Baseline Inventory, Wasm→RV64 Dependency Trace & Calibration:** [`docs/unification/baseline_g4.json`](baseline_g4.json) · Generator/verifier: [`scripts/au_baseline_inventory.py`](../../scripts/au_baseline_inventory.py)
- **Populated G4 `.cas/` Fixture Manifest:** [`docs/unification/g4_cas_fixture_manifest.json`](g4_cas_fixture_manifest.json) · Reproducible builder & interrupted-restore test: [`scripts/au_build_g4_cas_fixture.py`](../../scripts/au_build_g4_cas_fixture.py)
- **Six PX Carryovers Reconciliation:** [`docs/unification/px_carryovers.json`](px_carryovers.json)
- **Minimal Cross-Track Deterministic Vectors:** [`docs/unification/vectors/minimal_vectors.json`](vectors/minimal_vectors.json)
- **Ownership Locks, Suite Ownership & Evidence Fragment Schema:** [`docs/unification/ownership_locks.json`](ownership_locks.json)
- **Initial O3 Typed Proof DAG Representation:** [`docs/unification/o3_proof_dag_schema.json`](o3_proof_dag_schema.json)
- **Research Governance & Protected Capacity:** [`docs/unification/research_governance.json`](research_governance.json)
- **Repository DAG Checker:** [`scripts/au_dag_check.py`](../../scripts/au_dag_check.py)
- **Live F0 End-to-End Verification Gate & Evidence Fragment:** [`scripts/au_verify_f0.py`](../../scripts/au_verify_f0.py) → [`.audit/architectural-unification/au-00.json`](../../.audit/architectural-unification/au-00.json)

## 2. Trusted Complexity Baseline & Gap vs. Design Targets

| Tier | Surface | Non-Test Rust LOC | Total `src/` Rust LOC | Lean Non-Thm Defs | Lean Theorems | Design Target (Rust) | Measured Gap |
|---|---|---:|---:|---:|---:|---|---|
| **Tier 0A** | `tcb/wrela-admit/src/` + `lean/core/` | **28,189** | 29,710 | 1,551 | 1,487 | 2,000–3,000 LOC | **+25,189 to +26,189 LOC** (9.4× upper target) |
| **Tier 0B** | `lean/targets/` (28 files, 8 registered target cones + domains/devices) | — | — | 2,197 | 2,166 | Scoped per cone | Scoped by `target_cone_id` |
| **Tier 1** | `runtime/wrela-serve-core/src/` | **20,572** | 21,338 | — | — | 1,000–1,400 LOC | **+19,172 to +19,572 LOC** (14.7× upper target) |

- **Containment & Reduction Policy:** Both Tier 0A and Tier 1 are already substantially over target-architecture design targets. F0 defaults to **zero unbudgeted growth** (`--check` fails on any unallocated overrun), publishes explicit per-package numeric allocations in `complexity_ledger_g4.json`, registers all **22 runner states** and **35 transitions (14 normal + 21 recovery)** mapped to **33 tracked enum variants**, **5 recovery functions**, and **52 verified Rust test citations**, and establishes concrete reduction phases moving reverse indexing, archive ranking, migration scheduling, offline trace comparators, benchmark harnesses, and embedded JS assets out of trusted cores into Tier 2A.

## 3. Honest Wasm→RV64 Dependency Trace (Contract A)

Traced on `cas_seed/targets/wasm/smoke/smoke_add_u64.wasm` (`wasm_int`):

1. **Behavior & Wasm Execution Semantics:** `WrelaTargets.Isa.Wasm.lean` already has **0 imports** (100% RV64-free). However, `WrelaTargets.Isa.WasmTarget.lean` currently reaches `WrelaCore.Isa.Rv64` along **15 transitive Lean import paths** through `WrelaCore.Core.Canonical` (which imports `Grammar`, `Constitution.Bridge`, `Refinement -> HyperProbReflect`, and `Rv64`) and `WrelaCore.TargetMachine`. Cutting these neutral-core edges is the exact scope of `AU-T1` / `AU-X1` (F1).
2. **Shared `core_kernel_id` Hash Boundary:** `WrelaCore/Isa/Rv64.lean`, `Constitution/Bridge.lean`, `Constitution/Defaults.lean`, and `tcb/wrela-admit/src/elf.rs` are hashed inside `core_kernel_id`. An edit to RV64 definitions or `elf.rs` currently invalidates Wasm receipts globally (physical extraction is explicitly out of scope for F1 per Contract A).
3. **Bootstrap, Checker Tools & Build Inputs:** `lakefile.toml` compiles `WrelaCore` as a single library containing `Rv64.lean`; `wrela-admit` compiles `elf.rs` into the shared binary; production 6-kernel Wasm admission uses the native sandboxed 6-kernel comparator (NOT RV64 `K1.bin`), while `cas_seed/stage2/` RV64 checker provenance is audited in `AU-T3`.

## 4. Six PX Carryovers Reconciled at `762bef7`

| Seam | Shipped in G4 (`762bef7`) | Remaining Gap for AU Owners | Owners |
|---|---|---|---|
| **PX-11** | Declarative `TransitionContract`, `Refines`/`TotalRefines`/`StutterRefines`, `DeclassifyingNI`, `FinDist`; legacy imperative evaluator retired. | Unified contract-derived refinement judgment, concurrent linearizability histories, conditional multi-draw handoff coupling, domain-rule extraction. | `AU-R1..R4` |
| **PX-20** | 6 parametric `TargetMachine` interfaces; `WrelaTargets.Isa.Wasm` RV64-free. | Cut 15 transitive `WrelaCore.Isa.Rv64` import paths out of neutral core & `WasmTarget`; non-register witness; explicit Stage-2 bootstrap chain. | `AU-T1..T3`, `AU-X1` |
| **PX-21** | `BehaviorId`/`DeployId`/`TargetId`/`TargetConeId`/`ExecutionPlanId`, scoped selection, hash-chained `InstallRecord`. | Decompose monolithic `ReceiptBody` into content-addressed Contract/Realization/Claim/Evidence/Root graph; move reverse indexing to Tier 2A; G4→F2 journaled migration. | `AU-E1..E4`, `AU-X2` |
| **PX-27** | `CanonicalCheckpoint`, `0600` secret handoff, `swap.journal` rollback/finalize on 2×2 seats/ledger/worker/lease. | Formal `Replaceable(A,B,boundary)` judgment, linear `N+N` cut-class theorem, mixed-history secrecy/lottery laws, bounded activation record, code-only & fenced activation protocol. | `AU-H1..H5`, `AU-X4` |
| **PX-30** | Crash-safe `outbox.wal`, `ResidentDeltaStore` + compaction journal, `0600` secret isolation, non-blocking sidecar sinks. | Closed 4-profile interaction registry (`durable`, `supersedable`, `best_effort`, `expiring`) over `Observe→Transition→Commit→Interact` + loopback validating receiver. | `AU-I1..I4`, `AU-X3` |
| **PX-40/41** | Dual-target `rmq_pg_worker` & `lease_timer`, `ClockMonitor`/`TemporalMonitor` 5-verdict separation, explicit `[ASSUMED]` hypotheses. | Canonical content-addressed port obligation descriptors, checked assume-guarantee supplier discharge, `wrela explain --receipt --json`, activation residual enforcement. | `AU-A1..A3`, `AU-X3` |

## 5. Repository DAG & Research Separation

- **61 packages** across **11 topological levels** (`L1:1, L2:10, L3:25, L4:7, L5:4, L6:2, L7:4, L8:3, L9:3, L10:1, L11:1`).
- **Foundation (`F5` / `AU-X6`):** **29 packages**, **0 research dependencies**, qualifies with `--research-disabled`.
- **Independent research gates:** Zero prerequisite path between `R1` (`AU-Y1`), `R2` (`AU-Y2`), and `R3` (`AU-X5`); `R4` (`AU-Y4`, 60 packages) joins `F5` + `R1`–`R3` + `L4` + `P0` + `P9`; optional `AU-L2` has zero release dependents.
- **Unfrozen schemas at F0:** Final evidence graph (`AU-E1`), activation record (`AU-H4`/`AU-A3`), miner protocol (`AU-O1`/`AU-L1`), and rollout policy (`AU-M1`/`AU-M3`) schemas are intentionally unfrozen at F0.
