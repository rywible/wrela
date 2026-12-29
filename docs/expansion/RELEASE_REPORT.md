# Wrela Greenfield Release Report & Hub Compatibility Checkpoint (Gate G4)

Machine-readable companion: [`docs/expansion/hub_handoff.json`](hub_handoff.json) (`schema_version: "wrela.hub_handoff"`).
Normative contracts: [`docs/expansion/contracts_spec.md`](contracts_spec.md) and [`docs/expansion/obligation_matrix.json`](obligation_matrix.json).

## 1. Live Trust Identities & Kernel-Input Boundary

| Identity | Domain | Live SHA-256 Digest | Hashed Files |
|---|---|---|---|
| `core_kernel_id` (Tier 0A) | `wrela.kernel_id` | `106e6b765a0feb0e85dc6aee8363ee94f0f91edcaf1d2647a0f33814bcc35043` | 51 |
| `runtime_id` (Tier 1) | `wrela.runtime_id` | `841d6e101b14c07ec53c2d78ed1cfedf7e508d95717f786f650dfb6152bbca09` | 13 |

> **Hash-boundary invariance:** `docs/` is strictly outside both `core_kernel_id` and `runtime_id`, so documentation updates do not alter either digest. Root `Cargo.toml`, `Cargo.lock`, and existing workspace crate manifests ARE in `FIXED_TCB_FILES`; downstream Hub crates must use an isolated workspace at `tooling/wrela-hub/`.

## 2. Registered Targets & Target Cones

| Target | Category | Arch / Profile | Memory Mode | Max Code / Mem | `TargetId` (prefix) | `TargetConeId` (prefix) | Cone Modules |
|---|---|---|---|---|---|---|---|
| `rv64im` | `application_target` | `rv64` / `standard_64k` | `private` | 4080 B / 65536 B | `0775587868e49479...` | `2875d2905c6e05f3...` | (empty — WrelaCore only) |
| `rv64im_standard_16m` | `application_target` | `rv64` / `standard_16m` | `private` | 65536 B / 16777216 B | `786d09c7ddee5986...` | `2875d2905c6e05f3...` | (empty — WrelaCore only) |
| `rv64im_bulk_64m` | `application_target` | `rv64` / `bulk_64m` | `private` | 262144 B / 67108864 B | `815f60913e86ac4c...` | `2875d2905c6e05f3...` | (empty — WrelaCore only) |
| `wasm_int` | `application_target` | `wasm32` / `wasm_standard` | `private` | 1048576 B / 2359296 B | `69d2e4cc367fae59...` | `ad676458052d6c50...` | WrelaTargets.Isa.Wasm, WrelaTargets.Isa.WasmTarget |
| `wasm_frame_adapter` | `restricted_host_adapter` | `wasm32` / `wasm_standard` | `private` | 65536 B / 2359296 B | `d5f9abf275c2e00b...` | `ad676458052d6c50...` | WrelaTargets.Isa.Wasm, WrelaTargets.Isa.WasmTarget |
| `wasm_simd128` | `application_target` | `wasm32` / `wasm_standard` | `private` | 1048576 B / 2359296 B | `40cfb36a3772b1de...` | `1bcb1ebe2cc05e82...` | WrelaTargets.Isa.Wasm, WrelaTargets.Isa.WasmSeqTarget, WrelaTargets.Isa.WasmSimd, WrelaTargets.Isa.WasmSimdTarget, WrelaTargets.Isa.WasmTarget |
| `wasm_shared_regions` | `application_target` | `wasm32` / `wasm_shared_64m` | `shared_regions` | 1048576 B / 67108864 B | `16e55767ac015c59...` | `b47adf6ae76085ba...` | WrelaTargets.Isa.Wasm, WrelaTargets.Isa.WasmSeqTarget, WrelaTargets.Isa.WasmSharedRegions, WrelaTargets.Isa.WasmSharedRegionsTarget, WrelaTargets.Isa.WasmSimd, WrelaTargets.Isa.WasmSimdTarget, WrelaTargets.Isa.WasmTarget |
| `wasm_shared_regions_simd128` | `application_target` | `wasm32` / `wasm_shared_64m` | `shared_regions` | 1048576 B / 67108864 B | `8e96511b345d02a8...` | `b47adf6ae76085ba...` | WrelaTargets.Isa.Wasm, WrelaTargets.Isa.WasmSeqTarget, WrelaTargets.Isa.WasmSharedRegions, WrelaTargets.Isa.WasmSharedRegionsTarget, WrelaTargets.Isa.WasmSimd, WrelaTargets.Isa.WasmSimdTarget, WrelaTargets.Isa.WasmTarget |

## 3. Checked `ExecutionPlanId` Interface & Runtime Controls

- **Supported modes (`wrela.exec_plan`):** `serial`, `independent`, `partitioned`, `split_join`, `shared_regions`.
- **Runtime controls:** `--workers 1|N|auto` and `--memory-mode auto|private|shared_regions`.
- **Capability & fallback laws:**
  - SIMD-disabled host may select a separately admitted compatible scalar receipt ONLY when the request, deployment, and lease permit fallback.
  - SIMD-mandatory request or profile-pinned lease MUST fail closed rather than silently widening or relabeling.
  - Auto memory mode may select an independently admitted private plan before dispatch when shared_regions is unsupported or ineligible.
  - Mandatory --memory-mode shared_regions MUST fail closed on unsupported hosts before touching .cas/.
  - Hard minimum worker count exceeding available schedulable CPUs MUST fail closed.
  - Failure after side-effecting dispatch MUST NEVER trigger a second side-effecting implementation.

## 4. Public CLI & Schema Examples

```sh
# Capability query
wrela capabilities --cas .cas --json

# Candidate selection (permitted scalar fallback vs strict SIMD refusal)
wrela select --behavior <behavior_id> --memory-mode auto --no-simd128 --cas .cas --json
wrela select --behavior <behavior_id> --target wasm_simd128 --no-simd128 --cas .cas --json

# Two-way live replacement (rv64im <-> wasm_int with pending outbox & 0600 secret handoff)
wrela checkpoint export --spec <spec.wrela> --state-file state.json --out checkpoint.json --secret-handoff handoff.secret --cas .cas --json
wrela checkpoint import --spec <spec.wrela> --state-file state_wasm.json --checkpoint checkpoint.json --target wasm_int --receipt <wasm_receipt_id> --secret-handoff handoff.secret --cas .cas --json
wrela checkpoint verify --spec <spec.wrela> --state-file state_wasm.json --checkpoint checkpoint.json --cas .cas --json
wrela checkpoint recover --spec <spec.wrela> --state-file state_wasm.json --cas .cas --json
```

## 5. Level 3 `shared_regions` Matrix Fixtures & Backing Evidence

All five matrix variants (`ref_scalar`, `priv_simd_worker`, `priv_split_join`, `l3_scalar`, `l3_simd`) share one canonical `BehaviorId`.

| Variant | Target | Memory Mode | Plan Kind | Spec Path |
|---|---|---|---|---|
| `ref_scalar` | `wasm_int` | `private` | `serial` | `cas_seed/targets/wasm/shared_regions_matrix/feature_mask_matrix_u32_ref_scalar.wrela` |
| `priv_simd_worker` | `wasm_simd128` | `private` | `serial` | `cas_seed/targets/wasm/shared_regions_matrix/feature_mask_matrix_u32_private_simd.wrela` |
| `priv_split_join` | `wasm_simd128` | `private` | `split_join` | `cas_seed/targets/wasm/shared_regions_matrix/feature_mask_matrix_u32_private_simd.wrela` |
| `l3_scalar` | `wasm_shared_regions` | `shared_regions` | `shared_regions` | `cas_seed/targets/wasm/shared_regions_matrix/feature_mask_matrix_u32_l3_scalar.wrela` |
| `l3_simd` | `wasm_shared_regions_simd128` | `shared_regions` | `shared_regions` | `cas_seed/targets/wasm/shared_regions_matrix/feature_mask_matrix_u32_l3_simd.wrela` |

- **Pinned runner:** `node v22.24.0 --no-liftoff` under `bubblewrap (bwrap) + pure-safe-Rust seccomp-bpf (io_uring -> ENOSYS)`.
- **Driver / Worker SHA-256:** `507bfcc837575947...` / `610b4b166b768499...`.

## 6. Support Matrix, Refutations, Deferrals & Waivers

### Supported Suites (14 Suites / 24 Pillars)

| Suite | Pillars | Evidence Classes |
|---|---|---|
| `roundtrip` | `roundtrip-parity`, `canonical-admit`, `certified-elab` | formal_lean_proof, 6_kernel_admission, differential_parity, negative_security_gates |
| `core-distilled` | `lean-core-oracle`, `workspace-ci`, `canonical-stdlib`, `corpus-distilled` | formal_lean_proof, 6_kernel_admission, qemu_differential_oracle, z3_self_test |
| `runtime` | `runtime-core` | live_tier1_execution, secret_isolation, outbox_durability, dst_fault_injection |
| `targets` | `baremetal-qemu`, `sechw-uc-nvme`, `exotic-targets` | formal_lean_proof, 6_kernel_admission, live_baremetal_qemu_boot |
| `wasm` | `wasm-diff-oracle`, `wasm-target-smoke` | formal_lean_proof, 4_engine_differential_oracle, 6_kernel_admission, live_isolated_wasm_exec |
| `wasm-simd` | `wasm-simd-oracle` | formal_lean_proof, 4_engine_simd_differential_oracle, 6_kernel_admission, capability_selection_gates |
| `ir` | `ir-rv64-pipeline`, `ir-wasm-pipeline`, `program-family` | formal_lean_proof, 5_way_cross_isa_parity, 6_kernel_admission, prooflib_immutability |
| `portability` | `portability-gate` | 6_kernel_admission, bidirectional_checkpoint_interchange, crash_cut_recovery, 1000_tick_multi_target_dst |
| `scale` | `scale-profiles` | formal_lean_proof, 6_kernel_admission, 1mib_3engine_parity, 65k_asymptotic_scaling_gate |
| `time` | `time-monitors` | formal_lean_proof, live_tier1_clock_monitor, 1000_tick_clock_fault_replays |
| `multicore` | `multicore-gate` | live_multi_cpu_overlap, simd_hotpath_verification, 1000_tick_multicore_dst |
| `shared-regions` | `shared-regions` | formal_lean_proof, 6_kernel_admission, 9_negative_gates, 16mib_shared_input_pss_gate |
| `worker` | `idempotent-worker` | formal_lean_proof, dual_target_6_kernel_admission, live_pending_outbox_swap, adapterd_sink_isolation |
| `lease` | `lease-service` | formal_lean_proof, dual_target_6_kernel_admission, live_expiry_boundary_and_recovery, 1000_tick_clock_fault_replays |

### Explicitly Refuted & Rejected Cases

- **`rle_impossible_1024_512` (refuted_in_cas):** Live 6-kernel wrela-admit refute produces CAS refutation receipt; binary admission is rejected.
- **`negative_security_and_semantic_gates` (rejected_fail_closed):** Adversarial cheats across roundtrip (14), certified elaboration (9), wasm/simd/shared-regions (9+ negative gates), hostile trampolines, secret-branch leaks, unverified binaries, and tamper probes all fail closed with 0 CAS leaks.

### Explicitly Deferred Tracks (Out of Release Scope)

- **D1 — Concurrent histories and distributed refinement:** Linearizability histories, arbitrary-N,f crash-fault registers, executable distributed correspondence, Byzantine/serializability/causal consistency.
- **D2 — Reactive UI and unbounded stochastic/continuous domains:** Bounded widget-tree UI sidecar (wrela-guid), unbounded stochastic processes, scheduler fairness, continuous domains.
- **D3 — Later profiles and native targets:** Level 4 wasm_threads with general shared mutation, native AArch64 and x86-64 targets, GPUs, IEEE-754 floats, blocking guest syscalls.

### Operator Greenfield Waivers

- Old-store migration from pre-greenfield CAS layouts is explicitly waived.
- Legacy-sugar preservation and dual-version rollback are explicitly waived.
- Compact compatibility-frame retention is explicitly waived.
- Historical baseline performance comparison gates are explicitly waived; all functional, security, 10 GiB peak-RSS, 65K scaling, W=4 parallelism, and 16 MiB shared-input gates remain strictly enforced.

## 7. Live Measured Results (`m7i.8xlarge` — 32 vCPUs / 16 Physical Cores / 123 GiB RAM)

- Pending live release verification capture (`--metrics-json`).

## 8. Remaining Runtime & External Assumptions

- Host Linux kernel, filesystem fsync semantics, bubblewrap (bwrap), seccomp-bpf, QEMU (qemu-riscv64), Wasmtime, and pinned Node (v22.24.0 --no-liftoff) are trusted host infrastructure outside the Lean proof kernel.
- External sink durability/idempotency contract for rmq_pg_worker (PostgreSQL/RabbitMQ via wrela-adapterd) is modeled explicitly as [ASSUMED], not proved inside the guest binary.
- Authoritative lease service proves safety (no stale holder authorized after expiry or epoch invalidation) without assuming prompt tick delivery; liveness/pending progress requires an explicit external prompt-tick assumption and is never reported as proved by bounded simulation.
- Observation models (rv64_step_obs, wasm_step_obs, wasm_simd_step_obs, wasm_shared_regions_obs) are proved at the declared ISA/ABI model level; no blanket constant-time claim is made for host CPU microarchitecture, JIT compilers, or network transport.
- Cryptographic hash collision resistance (SHA-256) and HMAC-SHA256 unforgeability are standard computational assumptions.

## 9. Hub Expectations Reconciliation (Flagged Before Hub Start)

1. **Greenfield versionless identifiers vs draft version-suffixed names in docs/WRELA_HUB_PLAN.md (`delta_1_versionless_identifiers`):**
   - *Shipped:* All shipped identifiers are versionless: wasm_int, wasm_simd128, wasm_shared_regions, wasm_shared_regions_simd128, private, shared_regions, wrela.behavior, wrela.deploy, wrela.kernel_id, wrela.target, wrela.exec_plan, wrela.receipt, wrela.install_record, wrela.checkpoint, wrela.elab_witness.
   - *Action for Hub:* Hub must consume the exact greenfield names from this manifest rather than legacy version-suffixed strings.
1. **FIXED_TCB_FILES hashes root Cargo.toml, Cargo.lock, and existing workspace crate manifests (`delta_2_separate_hub_cargo_workspace`):**
   - *Shipped:* Any edit to root Cargo.toml or Cargo.lock changes core_kernel_id.
   - *Action for Hub:* Hub MUST live in its own standalone Tier 2A Cargo workspace at tooling/wrela-hub/ with its own Cargo.toml and Cargo.lock, preserving core_kernel_id bit-for-bit.
1. **Level 3 shared_regions runner requirements vs edge Workers (`delta_3_level3_self_hosted_vs_edge`):**
   - *Shipped:* Self-hosted Level 3 requires pinned node v22.24.0 --no-liftoff inside bwrap + seccomp-bpf (io_uring -> ENOSYS). Cloudflare/edge deployments MUST use private ABI only (wasm_int and optionally wasm_simd128 where host supports it).
   - *Action for Hub:* Use private ABI on edge; enable shared_regions only on qualified self-hosted runners.
1. **Curated official stdlib SpecStdlibManifest boundary is live (`delta_4_official_stdlib_boundary`):**
   - *Shipped:* stdlib/manifest.json pins official spec packages into BehaviorId with maintainer-team ownership separation from open prooflib.
   - *Action for Hub:* Hub can register stdlib/auth_cap.wrela directly into stdlib/manifest.json under the existing SpecStdlibManifest contract.
1. **No native AArch64/x86-64 targets or Level 4 wasm_threads dependencies (`delta_5_no_native_or_level4_deps`):**
   - *Shipped:* Release ships two ISA families: RV64 (rv64im, rv64im_standard_16m, rv64im_bulk_64m) and WebAssembly (wasm_int, wasm_simd128, wasm_shared_regions, wasm_shared_regions_simd128).
   - *Action for Hub:* Hub operates exclusively over RV64 and WebAssembly targets with zero native or Level 4 prerequisites.
