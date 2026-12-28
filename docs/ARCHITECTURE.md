# Wrela Architecture (Four-Tier Pure-Verified Core & Domain Layout)

Wrela separates the specification of *what* a program must compute from *how* an implementation computes it, isolating mathematical soundness and runtime safety into minimal zero-dependency trust cores.

## Four-tier trust boundary

Wrela enforces mechanical Cargo, Lake, and OS process boundaries (`scripts/check_tcb_boundaries.py --strict`, `scripts/tcb_manifest.json`), cryptographically separated into three independent identity hashes (`tcb/wrela-admit/src/kernel_id.rs`):

- **Tier 0A — Admission core (`core_kernel_id`, domain tag `wrela.kernel_id.v4`):**
  - **Core Lean admission cone (`lean/core/`):**
    - `lean/core/WrelaCore/Isa/Rv64.lean`: unified 64-bit RISC-V (RV64IM + `Zbb`, `RVV 1.0`, `A`/`FENCE`, `Zkr`) semantics over raw 32-bit machine words, with `encode`/`decode` round-trip theorems, `IALIGN=32`, byte-exact little-endian memory (`IN_BASE`, `OUT_BASE`, `EFFECT_BASE`, `SCRATCH_BASE`), conservative `LR.D`/`SC.D` reservation tracking, and a four-axis monotone `CostVec` (`alu`, `mem`, `branch`, `mulDiv`). Validated differentially against `qemu-riscv64` via `scripts/diff_rv64_qemu.py`.
    - `lean/core/WrelaCore/Semantics.lean`: v2 open-world denotational semantics (`WExpr`, `WPred`, `WrelaSpec.pure`, `WrelaSpec.machine`, `WrelaSpec.compose`) with zero imports of `WrelaCore.Isa.Rv64`, plus inherent pointwise and per-handler `specNonVacuous`.
    - `lean/core/WrelaCore/Core/DataAndStreams.lean`, `lean/core/WrelaCore/Core/RelationsAndOwnership.lean`, `lean/core/WrelaCore/Core/HyperProbReflect.lean`: the core float-free data/stream, relational/ownership/secrecy, and hyperproperty/probability/reflection primitives.
    - `lean/core/WrelaCore/Constitution/ExtendedSpec.lean`: lossless v3/v4/v5 executable AST & constitutional semantics (`LoweredSpecV3`, `DeployBudgetV3Spec`, `V3Challenge`, `V3Refute`), paired with `lean/core/WrelaCore/Constitution/Lift.lean` (conservative v2 -> v3 lifting), `lean/core/WrelaCore/Constitution/Defaults.lean`, `lean/core/WrelaCore/Constitution/Bridge.lean`, and `lean/core/WrelaCore/Constitution/SpecBridge.lean`.
    - `lean/core/WrelaCore/Grammar.lean`: declarative Lean specification of `WrelaLex`, `WrelaUnprint`, `WrelaRoundtrip`, `WrelaRoundtripBundle`, and `RoundtripBinarySound`, corpus-checked against all 41 repo `.wrela` specs via `lean/ci/WrelaCI/Roundtrip.lean`.
  - **Standalone admission binary (`tcb/wrela-admit/`):** zero-dependency `#![forbid(unsafe_code)]` Rust binary owning `.cas/` verification and writes, `wrela.kernel_id.v4`, HMAC `.olean` freshness manifests, `bwrap` + safe-FD `seccomp-bpf` sandboxing, private 6-kernel `comparator`, and automatic source-to-TLV round-trip verification (`tcb/wrela-admit/src/lex_roundtrip.rs`).
    - *PR-5B deferral note:* `tcb/wrela-admit/src/lex_roundtrip.rs` remains active in Tier 0A alongside `lean/core/WrelaCore/Grammar.lean` and `lean/ci/WrelaCI/Roundtrip.lean`. Replacing it with a 6-kernel-verified `wrela_roundtrip.bin` is explicitly deferred (parked on branch `t3/pr5b-track-a-roundtrip-gen`) and will be superseded by the normalized canonical checker in Wave 1 (`PX-13`, `docs/PRODUCTION_EXPANSION_PLAN.md`).
  - **Frozen surface contract & build pins:** `wrela/GRAMMAR.md`, `wrela/defaults.wrela`, `.cargo/config.toml`, `Cargo.toml`, `Cargo.lock`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, and [docs/V3_V4_GRAMMAR_SPEC.md](V3_V4_GRAMMAR_SPEC.md).

- **Tier 0B — Pluggable target & domain Lean plugins (`target_cone_id`, `lean/targets/`):**
  - Non-base ISAs & substrates: `lean/targets/WrelaTargets/Isa/Rv64Priv.lean`, `lean/targets/WrelaTargets/Isa/Rv64WeakMem.lean`, `lean/targets/WrelaTargets/Isa/CheriRv64.lean`, `lean/targets/WrelaTargets/Isa/HybridOde.lean`, `lean/targets/WrelaTargets/Isa/Spiking.lean`, `lean/targets/WrelaTargets/Isa/Quantum.lean`, `lean/targets/WrelaTargets/Isa/Simt.lean`, `lean/targets/WrelaTargets/Isa/Dataflow.lean`, `lean/targets/WrelaTargets/Isa/IsingPbit.lean`.
  - Bare-metal devices: `lean/targets/WrelaTargets/Devices/Uart16550.lean`, `lean/targets/WrelaTargets/Devices/VirtioBlk.lean`, `lean/targets/WrelaTargets/Devices/Nvme.lean`, `lean/targets/WrelaTargets/Devices/ITree.lean`.
  - Domain extensions: `lean/targets/WrelaTargets/Domains/UC.lean`, `lean/targets/WrelaTargets/Domains/SecHw.lean`, `lean/targets/WrelaTargets/Domains/Physics.lean`, `lean/targets/WrelaTargets/Domains/PhysicsBridge.lean`, `lean/targets/WrelaTargets/Domains/Reversible.lean`, `lean/targets/WrelaTargets/Domains/PopulationCrn.lean`.
  - Each `.cas/` receipt binds `(core_kernel_id, target_cone_id)` for only the transitive `WrelaTargets` modules imported by that proof, so target edits never invalidate unrelated RV64IM receipts.

- **Tier 1 — Execution core (`runtime_id`, `runtime/wrela-serve-core/`):**
  - Minimal zero-dependency `#![forbid(unsafe_code)]` execution micro-runner isolated from all Tier 2 crates: verifies `.cas/` receipts and `InstallRecord` hash chains, executes proved RV64 binaries inside `bwrap`, commits `outbox.wal` + durable state (`fsync` + dir `fsync`) before dispatching effects, enforces JSON capability allowlists, and isolates `SECRET_STATE_BASE` (`0600`) so secrets never leak to responses, logs, telemetry, or shadow pipes.

- **Tier 2A — Public Wrela product tooling (`tooling/`, `specs/`, `docs/` — zero soundness trust, excluded from `core_kernel_id`):**
  1. `tooling/wrela-spec/`: zero-dependency `.wrela` lexer, LL(2) parser, `specs/vocabs/` resolver, v2/v3+ typechecker, linearity/secrecy/stratification validators, `compose` router/cycle validator, dead-guard precheck, SHA-256 `BehaviorId`/`DeployId` separation, zoomable controlled-English audit projection, and Lean challenge/refutation emitters.
  2. `tooling/wrela-cli/`: public `wrela` developer CLI delegating admission, refutation, lifting, and round-trip checks to the adjacent `wrela-admit` binary (`.env_clear()`, never resolved via `PATH`).
  3. `tooling/wrela-dst/`: deterministic simulation tester (`wrela dst` single-node, `--extern-sim`, and `--cluster` fault injection with real verified RV64 binaries, plus `wrela compare-specs`).
  4. `tooling/wrela-obs/`: content-addressed observability & deterministic time-travel replay CLI (`wrela obs top|diffs|replay|feed`) reading strictly from `--telemetry-dir`.
  5. `tooling/wrela-policy/`: anti-Goodharting promotion, MAP-Elites diversity archive, MDL stdlib distillation, statistical gates, and held-out `procgen`.
  6. `tooling/wrela-sidecars/`: OS-isolated unprivileged sidecar daemons (`wrela-telemetryd`, `wrela-shadowd`, `wrela-adapterd`) decoupled from the primary serving path.
  7. `tooling/wrela-intent/`: Z3-backed Intent Engine (`tooling/wrela-intent/wrela_intent_solver.py`) backing `wrela probe`, `wrela imply`, and `wrela lint-spec`.
  8. `specs/`: 41 reference `.wrela` specifications organized by domain: `specs/algorithms/` (14), `specs/machines/` (12), `specs/streams/` (3), `specs/targets/` (9), and `specs/vocabs/` (3).

- **Tier 2B — Internal repo tooling & CI (`./verify.sh`, `scripts/`, `lean/ci/`, `.audit/`):**
  - `./verify.sh`: unified domain-suite verifier (`--suite <core|extended|targets|stage2|roundtrip|cluster|runtime|all>`) running mandatory `python3 scripts/check_tcb_boundaries.py --strict` on every invocation.
  - `scripts/`: `run_guarded.sh`, `check_tcb_boundaries.py`, `audit_tcb_defs.py`, `tcb_manifest.json`, `diff_rv64_qemu.py`, `verify_baremetal_qemu.py`, `run_ising_pbit.py`.
  - `lean/ci/`: `WrelaCI` modules (`DiffRunner.lean`, `All.lean`, `Admission.lean`, `Roundtrip.lean`), never hashed into `core_kernel_id`.

- **Tier 3 — Untrusted artifacts (`cas_seed/`, `.scratch/`):**
  - Domain-organized untrusted compilers, seed proof suites, and adversarial cheats under `cas_seed/` (`stage1_compiler/`, `stage2/`, `isa_ext/`, `extended_proofs/`, `e2e_proofs/`, `domain_target_proofs/`, `security_uc_proofs/`, `baremetal/`, `payment_gateway/`, `stdlib_seed/`, `compiler_cheat_lut/`, `cheats/`). Never trusted without Tier 0 admission.

## Pure-verified `.cas/` vs. ephemeral `.scratch/` & runtime telemetry

Wrela enforces a strict physical separation between verified artifacts, untrusted compiler scratch work, and live telemetry (there is **no** `.cas/unverified/` tree):

- **`.cas/` (100% pure-verified; gatekeeper-only writes):** every object stored in `.cas/` has passed 6-kernel paranoid verification (or a proved Stage-2 `K1.bin` checker) with an `InstallRecord` bound to `(core_kernel_id, target_cone_id)` (`wrela.kernel_id.v4`):
  - `.cas/objects/<sha256>`: proved `prog.bin`, `K1.bin`, Stage-2 proved `C.bin`, specs, and zstd-compressed cone-filtered proof exports.
  - `.cas/receipts/<sha256>.json`: immutable admission receipts and chained `InstallRecord` lineage (`prev_record_digest`).
  - `.cas/heads/app/<behavior_id>`: active proved RV64IM binary heads (`wrela run`, `wrela serve`, and `wrela dst` execute binaries strictly from `.cas/`).
  - `.cas/heads/archive/<behavior_id>`: MAP-Elites structural diversity archive (`CompositionStyle::Standalone | Modular | Fused`) and 5-axis Pareto frontier over verified receipts.
  - `.cas/heads/checker/<id>`: proved Stage-2 fast proof checkers (`CheckerSound`).
  - `.cas/heads/compiler`: optional Stage-2 formally proved compiler (`CompilerSound`).
  - `.cas/heads/stdlib`: verified multi-module distilled Lean library DAG (`StdlibManifest.modules`).
- **`.scratch/` (ephemeral, `.gitignore`d, zero soundness trust):** temporary working directory for untrusted external Stage-1 compilers (`wrela compile --compiler <cmd>`), `wrela try-proof`, draft binaries, SMT linting, and failed proofs. Deleted cleanly on exit; never trusted by `wrela serve`, `wrela run`, or `wrela dst`.
- **`.wrela-runtime/telemetry/` (configurable via `--telemetry-dir`):** live structured metrics, primary-vs-shadow semantic diffs, and secret-scrubbed deterministic replay slices written by `wrela-telemetryd` / `wrela-shadowd` and inspected by `wrela obs`. Strictly separate from `.cas/`.

Every read from `.cas/` verifies SHA-256 content digests, `InstallRecord` hash chains (`prev_record_digest`), `sandboxed == true`, a 6-kernel quorum, and `(core_kernel_id, target_cone_id)`.

## Classic v2-Compatible Specs vs. Extended Specs

Classic v2-compatible `.wrela` specs (`specs/machines/ledger.wrela`, `specs/machines/echo_ledger.wrela`, `specs/machines/payment_gateway.wrela`, `specs/machines/seats.wrela`, `specs/machines/rate_limiter.wrela`, `specs/algorithms/search_argmin.wrela`, `specs/algorithms/search_argmax.wrela`, `specs/algorithms/array_contains.wrela`, `specs/algorithms/is_sorted.wrela`, `specs/algorithms/binary_search.wrela`, `specs/algorithms/dot_product.wrela`) preserve exact v2 state layouts and ABI compatibility (`cas_seed/stage1_compiler/`, `cas_seed/payment_gateway/`); `specs/machines/echo_ledger.wrela` and `specs/machines/payment_gateway.wrela` include explicit non-zero initial balances so they satisfy hardened `specNonVacuousInit`. Extended specs (such as [docs/specs/payment_gateway_owned.wrela](specs/payment_gateway_owned.wrela), adding `seat_owner` ownership enforcement on `cancel` and non-tautological `sum(bal) == INITIAL_SUPPLY`) live across the domain folders (`specs/algorithms/`, `specs/machines/`, `specs/streams/`, `specs/targets/`, `specs/vocabs/`), and v2 receipts lift conservatively via `lean/core/WrelaCore/Constitution/Lift.lean`.

## Verification and host execution pipeline

1. `wrela check-spec <file.wrela>` parses, resolves `specs/vocabs/` imports, validates `compose` routing/cycles, linearity, secrecy, stratification, and budgets, prints SHA-256 `BehaviorId` and `DeployId`, and renders the zoomable controlled-English audit projection (`[PROVED]`, `[ASSUMED]`, `[CRITIC]`).
2. `wrela compile <file.wrela>` dispatches to `.cas/heads/compiler` if a Stage-2 proved compiler is active, otherwise invokes an external Stage-1 untrusted compiler via `--compiler <cmd>` inside a hardened `bwrap` sandbox, writing draft outputs (`prog.bin`, `cost.txt`, `Solution.lean`) ephemerally into `.scratch/`.
3. `wrela admit` delegates to adjacent `tcb/wrela-admit/` (`wrela-admit`), which first runs automatic source-to-TLV round-trip verification (`tcb/wrela-admit/src/lex_roundtrip.rs`, matching `lean/core/WrelaCore/Grammar.lean`) before Lean runs, verifies HMAC `.olean` freshness manifests, exports cone-filtered NDJSON with Lean's 29 required kernel-special constants inside hardened `bwrap` + `seccomp-bpf` (both `lean -o` and read-only `leanexport`), binds the exact words of `prog.bin` and `CostBound` in `Challenge.lean` (`lean/core/WrelaCore/Semantics.lean` or `lean/core/WrelaCore/Constitution/ExtendedSpec.lean`), and runs all six independent kernels (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) accepting only `{propext, Quot.sound, Classical.choice}`.
4. Accepted artifacts are written atomically to `.cas/objects/<sha256>` with immutable `InstallRecord` receipts in `.cas/receipts/` linked by `prev_record_digest` and bound to `(core_kernel_id, target_cone_id)` (`wrela.kernel_id.v4`).
5. `wrela run` executes a single verified call on `qemu-riscv64` inside `bwrap`.
6. `wrela serve` runs `runtime/wrela-serve-core/` (with optional isolated `tooling/wrela-sidecars/` daemons `wrela-shadowd`, `wrela-telemetryd`, `wrela-adapterd`) over NDJSON streams or local TCP sockets, verifying capabilities against an explicit JSON allowlist, committing `outbox.wal` + `durable` state (`fsync`) strictly before firing outbound effects (`EFFECT_BASE`), and emitting secret-scrubbed telemetry to `--telemetry-dir`.
7. `wrela dst` runs deterministic fault-injection simulation (packet drops, reorderings, duplicates, partitions, Byzantine faults, timer skew, and pre/post-`fsync` crash recovery) against real verified RV64IM binaries across reproducible seeds.

## Anti-goodharting policy (`tooling/wrela-policy/`)

Policy lives in Tier 2A (`tooling/wrela-policy/`), strictly outside `core_kernel_id`, so tuning promotion rules never alters the mathematical TCB:

- Monotone runtime dominance: promoting a new active head under `.cas/heads/app/` requires `new_cost <= old_cost` on every axis of `(alu, mem, branch, mulDiv)` across the representative and `[min_n, max_n]` domain, with strict improvement on at least one axis.
- MAP-Elites diversity archive: preserves top verified implementations per structural niche (`control_style`, `isa_profile`, `size_bucket`, `reuse_bucket`, `composition_style`) alongside the 5-axis Pareto frontier under `.cas/heads/archive/`.
- Held-out procedural evaluation (`wrela eval-compiler`): generates fresh unseen `.wrela` specs with random bounds, comparators, and tie policies so lookup-table compilers fail, evaluating external `--compiler <cmd>` candidates in `.scratch/`.
- Wake-Sleep lemma distillation (`wrela distill`): admits shared proof libraries into `.cas/heads/stdlib` (supporting multi-module `--append` DAGs and parallel `--jobs <N>`) only when they pass 6-kernel verification and strictly reduce total description length across at least two distinct verified specs.
