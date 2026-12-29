# Wrela Architecture (Four-Tier Pure-Verified Core & Domain Layout)

Wrela separates the specification of *what* a program must compute from *how* an implementation computes it, isolating mathematical soundness and runtime safety into minimal zero-dependency trust cores.

## Four-tier trust boundary

Wrela enforces mechanical Cargo, Lake, and OS process boundaries (`scripts/check_tcb_boundaries.py --strict`, `scripts/tcb_manifest.json`), cryptographically separated into three independent identity hashes (`tcb/wrela-admit/src/kernel_id.rs`):

- **Tier 0A — Admission core (`core_kernel_id`, domain tag `wrela.kernel_id`):**
  - **Core Lean admission cone (`lean/core/`):**
    - `lean/core/WrelaCore/Isa/Rv64.lean`: unified 64-bit RISC-V (RV64IM + `Zbb`, `RVV 1.0`, `A`/`FENCE`, `Zkr`) semantics over raw 32-bit machine words, with `encode`/`decode` round-trip theorems, `IALIGN=32`, byte-exact little-endian memory (`IN_BASE`, `OUT_BASE`, `EFFECT_BASE`, `SCRATCH_BASE`), conservative `LR.D`/`SC.D` reservation tracking, and a four-axis monotone `CostVec` (`alu`, `mem`, `branch`, `mulDiv`). Validated differentially against `qemu-riscv64` via `scripts/diff_rv64_qemu.py`.
    - `lean/core/WrelaCore/Semantics.lean`: open-world denotational semantics (`WExpr`, `WPred`, `WrelaSpec.pure`, `WrelaSpec.machine`, `WrelaSpec.compose`) with zero imports of `WrelaCore.Isa.Rv64`, plus inherent pointwise and per-handler `specNonVacuous`.
    - `lean/core/WrelaCore/TargetMachine.lean`: law-carrying target machine abstraction (`TargetMachine`, `TotalCorrectAtTarget`, `WithinBudgetAtTarget`, `rv64TargetMachine`, `rv64Standard16mTarget`, `rv64Bulk64mTarget`).
    - `lean/core/WrelaCore/Core/`: distilled canonical semantic primitives:
      - `RelationalContract.lean`, `Refinement.lean`, `BoundedValues.lean`, `LeastFixedPoint.lean`, `TracesAndDist.lean`
      - `Canonical.lean`, `ElaborationWitness.lean`, `ResidentDelta.lean`
      - `DataAndStreams.lean`, `RelationsAndOwnership.lean`, `HyperProbReflect.lean`
    - `lean/core/WrelaCore/Constitution/{Defaults,Bridge}.lean`: ambient constitutional guarantees matching `wrela/defaults.wrela` and RV64 confinement/execution bridges.
    - `lean/core/WrelaCore/Grammar.lean`: declarative Lean specification of the canonical grammar, TLV wire format (`WRLBEH\0\0`, `WRLDEP\0\0`), and round-trip soundness, corpus-checked against `lean/ci/WrelaCI/Roundtrip.lean`.
  - **Standalone admission binary (`tcb/wrela-admit/`):** zero-dependency `#![forbid(unsafe_code)]` Rust binary owning `.cas/` verification and writes, `wrela.kernel_id` / `wrela.target_cone` / `wrela.runtime_id`, HMAC `.olean` freshness manifests, `bwrap` + safe-FD `seccomp-bpf` sandboxing, private 6-kernel `comparator`, canonical source-to-TLV round-trip verification (`tcb/wrela-admit/src/canon_roundtrip.rs`), certified elaboration witness checking, multi-target registration (`rv64im`, `rv64im_standard_16m`, `rv64im_bulk_64m`, `wasm_int`, `wasm_frame_adapter`, `wasm_simd128`, `wasm_shared_regions`, `wasm_shared_regions_simd128`), and `ExecutionPlanId` / `MemoryMode` binding.
  - **Frozen surface contract & build pins:** [wrela/GRAMMAR.md](../wrela/GRAMMAR.md), [wrela/defaults.wrela](../wrela/defaults.wrela), `.cargo/config.toml`, `Cargo.toml`, `Cargo.lock`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, and workspace crate manifests.

- **Tier 0B — Pluggable target & domain Lean plugins (`target_cone_id`, `lean/targets/`):**
  - **WebAssembly targets:** `Wasm.lean`, `WasmTarget.lean`, `WasmSeqTarget.lean`, `WasmSimd.lean`, `WasmSimdTarget.lean`, `WasmSharedRegions.lean`, `WasmSharedRegionsTarget.lean` (integer scalar, 128-bit integer SIMD conservative extension, and Level 3 `shared_regions` loader/isolation/join semantics).
  - **Non-base ISAs & substrates:** `Rv64Priv.lean`, `Rv64WeakMem.lean`, `CheriRv64.lean`, `HybridOde.lean`, `Spiking.lean`, `Quantum.lean`, `Simt.lean`, `Dataflow.lean`, `IsingPbit.lean`.
  - **Bare-metal devices:** `Uart16550.lean`, `VirtioBlk.lean`, `Nvme.lean`, `ITree.lean`.
  - **Domain extensions:** `ClockMonitor.lean`, `ParallelPlan.lean`, `UC.lean`, `SecHw.lean`, `Physics.lean`, `PhysicsBridge.lean`, `Reversible.lean`, `PopulationCrn.lean`.
  - Each `.cas/` receipt binds `(core_kernel_id, target_cone_id)` for only the transitive `WrelaTargets` modules imported by that proof, so target edits never invalidate unrelated RV64IM receipts.

- **Tier 1 — Execution core (`runtime_id`, `runtime/wrela-serve-core/`):**
  - Minimal zero-dependency `#![forbid(unsafe_code)]` execution micro-runner isolated from all Tier 2 crates: verifies `.cas/` receipts and `InstallRecord` hash chains, executes proved RV64 (`qemu-riscv64`) and Wasm (`wasmtime` private ABI, plus pinned `node --no-liftoff` isolated Level 3 `shared_regions` runner) inside `bwrap` + `seccomp-bpf`, manages resident incremental delta logs and compaction, performs atomic bidirectional cross-target canonical checkpoint interchange (`rv64im <-> wasm_int`), enforces durable clock/epoch & bounded temporal monitors, commits `outbox.wal` + durable state (`fsync` + dir `fsync`) before dispatching effects, enforces JSON capability allowlists, and isolates `SECRET_STATE_BASE` (`0600`) so secrets never leak to responses, logs, telemetry, or shadow pipes.

- **Tier 2A — Public Wrela product tooling (`tooling/`, `stdlib/`, `specs/`, `docs/` — zero soundness trust, excluded from `core_kernel_id`):**
  1. `tooling/wrela-spec/`: zero-dependency `.wrela` lexer, parser, authoring expander (`wrela expand` with `ElaborationWitness` generation), canonical parser/serializer, `stdlib/` and `specs/vocabs/` resolver, typechecker, linearity/secrecy/stratification validators, `compose` router/cycle validator, SHA-256 `BehaviorId`/`DeployId` separation, zoomable controlled-English audit projection, and Lean challenge/refutation emitters.
  2. `tooling/wrela-cli/`: public `wrela` developer CLI delegating admission, refutation, lifting, checkpointing, and round-trip checks to the adjacent `wrela-admit` binary (`.env_clear()`, never resolved via `PATH`).
  3. `tooling/wrela-dst/`: deterministic simulation tester (`wrela dst` single-node, `--extern-sim`, `--cluster`, clock-fault, and multicore fault injection with real verified RV64 and Wasm binaries, plus `wrela compare-specs`).
  4. `tooling/wrela-obs/`: content-addressed observability & deterministic time-travel replay CLI (`wrela obs top|diffs|replay|feed`) reading strictly from `--telemetry-dir`.
  5. `tooling/wrela-policy/`: anti-Goodharting promotion, MAP-Elites diversity archive, MDL stdlib distillation, statistical gates, and held-out `procgen`.
  6. `tooling/wrela-sidecars/`: OS-isolated unprivileged sidecar daemons (`wrela-telemetryd`, `wrela-shadowd`, `wrela-adapterd`) decoupled from the primary serving path.
  7. `tooling/wrela-intent/`: Z3-backed Intent Engine (`tooling/wrela-intent/wrela_intent_solver.py`) backing `wrela probe`, `wrela imply`, and `wrela lint-spec`.
  8. `stdlib/`: curated official `SpecStdlib` packages pinned into `BehaviorId` via `SpecStdlibManifest`.
  9. `specs/`: reference `.wrela` specifications organized by domain: `specs/algorithms/`, `specs/machines/`, `specs/streams/`, `specs/targets/`, and `specs/vocabs/`.

- **Tier 2B — Internal repo tooling & CI (`./verify.sh`, `scripts/`, `lean/ci/`, `.audit/`):**
  - `./verify.sh`: unified domain-suite verifier (`--suite <roundtrip|core-distilled|runtime|targets|wasm|wasm-simd|ir|portability|scale|time|multicore|shared-regions|worker|lease|all>`) covering 14 suites and 24 pillars, running mandatory `python3 scripts/check_tcb_boundaries.py --strict` on every invocation.
  - `scripts/`: `run_guarded.sh`, `check_tcb_boundaries.py`, `audit_tcb_defs.py`, `tcb_manifest.json`, `generate_hub_handoff.py`, `diff_rv64_qemu.py`, `verify_baremetal_qemu.py`, `run_ising_pbit.py`.
  - `lean/ci/`: `WrelaCI` modules (`All.lean`, `DiffRunner.lean`, `WasmDiffRunner.lean`, `WasmSimdDiffRunner.lean`, `Roundtrip.lean`, and CI theorem suites), never hashed into `core_kernel_id`.

- **Tier 3 — Untrusted artifacts (`cas_seed/`, `.scratch/`):**
  - Domain-organized untrusted compilers, shared untrusted `WrelaIR` + RV64/Wasm lowerings, seed proof suites, and adversarial cheats under `cas_seed/`. Never trusted without Tier 0 admission.

## Pure-verified `.cas/` vs. ephemeral `.scratch/` & runtime telemetry

Wrela enforces a strict physical separation between verified artifacts, untrusted compiler scratch work, and live telemetry (there is **no** `.cas/unverified/` tree):

- **`.cas/` (100% pure-verified; gatekeeper-only writes):** every object stored in `.cas/` has passed 6-kernel paranoid verification with an `InstallRecord` bound to `(core_kernel_id, target_cone_id)` (`wrela.kernel_id`):
  - `.cas/objects/<sha256>`: proved RV64IM / Wasm binaries, frame adapters, specs, and zstd-compressed cone-filtered proof exports.
  - `.cas/receipts/<sha256>.json`: immutable admission receipts (binding `BehaviorId`, `DeployId`, `TargetId`, `ExecutionPlanId`, `MemoryMode`, `core_kernel_id`, `target_cone_id`) and chained `InstallRecord` lineage (`prev_record_digest`).
  - `.cas/heads/app/<behavior_id>`: active proved candidate heads (`wrela run`, `wrela serve`, and `wrela dst` execute binaries strictly from `.cas/`).
  - `.cas/heads/archive/<behavior_id>`: MAP-Elites structural diversity archive and multi-target candidate index over verified receipts.
  - `.cas/heads/stdlib`: verified multi-module distilled Lean library DAG (`ProoflibManifest`).
- **`.scratch/` (ephemeral, `.gitignore`d, zero soundness trust):** temporary working directory for untrusted external compilers, `wrela try-proof`, draft binaries, SMT linting, and failed proofs. Deleted cleanly on exit; never trusted by `wrela serve`, `wrela run`, or `wrela dst`.
- **`.wrela-runtime/telemetry/` (configurable via `--telemetry-dir`):** live structured metrics, primary-vs-shadow semantic diffs, and secret-scrubbed deterministic replay slices written by `wrela-telemetryd` / `wrela-shadowd` and inspected by `wrela obs`. Strictly separate from `.cas/`.

Every read from `.cas/` verifies SHA-256 content digests, `InstallRecord` hash chains (`prev_record_digest`), `sandboxed == true`, a 6-kernel quorum, and `(core_kernel_id, target_cone_id)`.

## Base Specs, Canonical Specs & Extended Specs

Reference `.wrela` specifications span pure algorithms, stateful machines, streams, domain targets, and vocabularies across `specs/` (with an ownership-enforced payment gateway example in [docs/specs/payment_gateway_owned.wrela](specs/payment_gateway_owned.wrela)). Authored specifications using hygienic templates, refinements, views, comprehensions, and `best` selection elaborate via `wrela expand` (see [docs/AUTHORING_GUIDE.md](AUTHORING_GUIDE.md)) into normalized Canonical `.wrela` (`wrela/GRAMMAR.md`) accompanied by a linearly checkable `ElaborationWitness`.

## Verification and host execution pipeline

1. `wrela check-spec <file.wrela>` / `wrela expand <file.wrela>` parses, resolves `stdlib/` and `specs/vocabs/` imports, validates `compose` routing/cycles, linearity, secrecy, stratification, and budgets, computes SHA-256 `BehaviorId` (`wrela.behavior`) and `DeployId` (`wrela.deploy`), and renders the zoomable controlled-English audit projection (`[PROVED]`, `[ASSUMED]`, `[CRITIC]`).
2. `wrela compile <file.wrela>` invokes an untrusted compiler (or shared `WrelaIR` lowering) inside a hardened `bwrap` sandbox, writing draft outputs ephemerally into `.scratch/`.
3. `wrela admit` delegates to adjacent `tcb/wrela-admit/` (`wrela-admit`), which runs automatic canonical source-to-TLV round-trip verification (`tcb/wrela-admit/src/canon_roundtrip.rs`, matching `lean/core/WrelaCore/Grammar.lean`) and optional `ElaborationWitness` certification before Lean runs, verifies HMAC `.olean` freshness manifests, exports cone-filtered NDJSON with Lean's 29 required kernel-special constants inside hardened `bwrap` + `seccomp-bpf` (both `lean -o` and read-only `leanexport`), binds the exact artifact bytes, `TargetId`, `ExecutionPlanId`, and `CostBound` in `Challenge.lean`, and runs all six independent kernels (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) accepting only `{propext, Quot.sound, Classical.choice}`.
4. Accepted artifacts are written atomically to `.cas/objects/<sha256>` with immutable `InstallRecord` receipts in `.cas/receipts/` linked by `prev_record_digest` and bound to `(core_kernel_id, target_cone_id)`.
5. `wrela serve` runs `runtime/wrela-serve-core/` (with optional isolated `tooling/wrela-sidecars/` daemons `wrela-shadowd`, `wrela-telemetryd`, `wrela-adapterd`) over NDJSON streams or local TCP sockets, verifying host capabilities, selecting compatible admitted candidates (`--workers 1|N|auto`, `--memory-mode auto|private|shared_regions`), committing `outbox.wal` + `durable` state (`fsync`) strictly before firing outbound effects, and emitting secret-scrubbed telemetry to `--telemetry-dir`.
6. `wrela checkpoint export|import|verify|recover` performs atomic bidirectional cross-target and cross-representation state migration (`rv64im <-> wasm_int`) preserving pending outbox entries and `0600` secret handoffs.
7. `wrela dst` runs deterministic fault-injection simulation (packet drops, reorderings, duplicates, partitions, Byzantine faults, clock faults, worker turnover, and pre/post-`fsync` crash recovery) against real verified RV64 and Wasm binaries across reproducible seeds.

## Anti-goodharting policy (`tooling/wrela-policy/`)

Policy lives in Tier 2A (`tooling/wrela-policy/`), strictly outside `core_kernel_id`, so tuning promotion rules never alters the mathematical TCB:

- Monotone runtime dominance: promoting a new active head under `.cas/heads/app/` requires `new_cost <= old_cost` on every axis within a compatible target cost model across the representative and `[min_n, max_n]` domain, with strict improvement on at least one axis.
- MAP-Elites diversity archive: preserves top verified implementations per structural niche alongside the Pareto frontier under `.cas/heads/archive/`.
- Held-out procedural evaluation (`wrela eval-compiler`): generates fresh unseen `.wrela` specs with random bounds, comparators, and tie policies so lookup-table compilers fail, evaluating external `--compiler <cmd>` candidates in `.scratch/`.
- Wake-Sleep lemma distillation (`wrela distill`): admits shared proof libraries into `.cas/heads/stdlib` only when they pass 6-kernel verification and strictly reduce total description length across at least two distinct verified specs.
