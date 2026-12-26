# Wrela Architecture (v3+ Pure-Verified Core & v2 Compatibility)

Wrela separates the specification of *what* a program must compute from *how* an implementation computes it.

## Trust boundary

Everything in Git under the trusted computing base (TCB) is human-audited and read-only to untrusted agents, cryptographically bound into `kernel_identity_digest()` under domain separator `wrela.kernel_id.v3` (`crates/wrela-gate/src/kernel_id.rs`):

- **RISC-V & pluggable ISA semantics (`Wrela/Isa/`):**
  - `Wrela/Isa/Rv64.lean`: owned 64-bit RISC-V (RV64IM + `Zbb`, `RVV 1.0`, `A`/`FENCE`, `Zkr`) semantics over raw 32-bit machine words, with `encode`/`decode` round-trip theorems, `IALIGN=32`, byte-exact little-endian memory (`IN_BASE`, `OUT_BASE`, `EFFECT_BASE`, `SCRATCH_BASE`), conservative `LR.D`/`SC.D` reservation tracking, and a four-axis monotone `CostVec` (`alu`, `mem`, `branch`, `mulDiv`). Validated differentially against `qemu-riscv64`.
  - Specialized audited ISA & substrate modules: `Wrela/Isa/Rv64Zbb.lean`, `Wrela/Isa/Rv64V.lean`, `Wrela/Isa/Rv64A.lean`, `Wrela/Isa/Rv64Priv.lean` (Sv39 MMU, UART16550, VirtIO-blk), `Wrela/Isa/CheriRv64.lean`, `Wrela/Isa/HybridOde.lean`, `Wrela/Isa/Spiking.lean`, `Wrela/Isa/Quantum.lean`, `Wrela/Isa/Simt.lean`, `Wrela/Isa/Dataflow.lean`, and `Wrela/Isa/IsingPbit.lean`.
- **Pure open-world & v3+ semantics (`Wrela/Semantics.lean`, `Wrela/Core/`, `Wrela/Constitution/`):**
  - `Wrela/Semantics.lean`: v2 open-world denotational semantics (`WExpr`, `WPred`, `WrelaSpec.pure`, `WrelaSpec.machine`, `WrelaSpec.compose`) with zero imports of `Wrela.Isa.Rv64`, plus inherent pointwise and per-handler `specNonVacuous`.
  - `Wrela/Core/DataAndStreams.lean`, `Wrela/Core/RelationsAndOwnership.lean`, `Wrela/Core/HyperProbReflect.lean`, `Wrela/Semantics/Reversible.lean`, `Wrela/Semantics/PopulationCrn.lean`, `Wrela/Vocab/Physics.lean`: the 8 orthogonal Core primitives (exact float-free `WRat`/`Fixed<S>`/`RealBound`/productive streams, `BiRel`/`RoundTripSound`, graded linearity & secrecy, `SelfStabilizing`, `ConstantTimeNI`/`DeclassifyingNI`/`FinDist`/Pearl `do`-calculus/`ZkWitnessHiding`, stratified reflection, reversibility, and CRNs).
  - `Wrela/Constitution/V3Semantics.lean`: lossless v3/v4/v5 executable AST & constitutional semantics (`LoweredSpecV3`, `DeployBudgetV3Spec`, `V3Challenge`, `V3Refute`), paired with `Wrela/Constitution/Lift.lean` (conservative v2 -> v3 lifting), `Wrela/Constitution/UC.lean` (async actors, causal traces, BFT quorum intersection & forensic blame, game-theoretic incentives, UC refinement), `Wrela/Constitution/SecHw.lean` (crash-consistency `persist_barrier`, speculative leakage, remote attestation), `Wrela/Constitution/Defaults.lean`, `Wrela/Constitution/Bridge.lean`, and `Wrela/Constitution/SpecBridge.lean`.
- **Surface grammar & defaults:** `wrela/GRAMMAR.md`, `wrela/defaults.wrela`, and [docs/V3_V4_GRAMMAR_SPEC.md](V3_V4_GRAMMAR_SPEC.md).
- **6 disjoint `#![forbid(unsafe_code)]` Rust workspace crates (`Cargo.toml`):**
  1. `crates/wrela-spec/`: zero-dependency frontend (lexer, LL(2) parser, v2/v3+ checker, linearity/secrecy/stratification validators, `compose` router/cycle validator, dead-guard precheck, SHA-256 `BehaviorId`/`DeployId` separation, zoomable controlled-English audit projection, v2 `Challenge.lean` and v3+ `emit_v3_spec_lean` / `emit_v3_challenge_lean` / `emit_v3_refute_challenge_lean` emitters).
  2. `crates/wrela-gate/`: zero-dependency gatekeeper (`wrela admit`, `wrela refute`, `wrela try-proof`, `wrela distill`, `wrela eval-compiler`, `wrela-gate` pure-verified `.cas/` storage, `wrela.kernel_id.v3`, `bwrap` sandboxing, and anti-Goodharting policy excluded from `kernel_id`).
  3. `crates/wrela-serve/`: audited host runtime (`wrela serve`) with capability allowlists, pre-effect `fsync` durability, native zero-side-effect `--shadow` execution (`CAPTURE_ONLY` sink), automatic `secret` scrubbing, and structured telemetry capture.
  4. `crates/wrela-dst/`: deterministic simulation tester (`wrela dst` single-node & `--cluster` fault injection, crash-recovery, and `wrela compare-specs`).
  5. `crates/wrela-obs/`: built-in observability & deterministic time-travel replay CLI (`wrela obs top|diffs|replay|feed`) reading strictly from `--telemetry-dir`.
  6. `crates/wrela-cli/`: thin top-level `wrela` binary wiring all subcommands.

## Pure-verified `.cas/` vs. ephemeral `.scratch/` & runtime telemetry

Wrela enforces a strict physical separation between verified artifacts, untrusted compiler scratch work, and live telemetry (there is **no** `.cas/unverified/` tree):

- **`.cas/` (100% pure-verified; gatekeeper-only writes):** every object stored in `.cas/` has passed 6-kernel paranoid verification (or a proved Stage-2 `K1.bin` checker) with an `InstallRecord` bound to `kernel_identity_digest()` (`wrela.kernel_id.v3`):
  - `.cas/objects/<sha256>`: proved `prog.bin`, `K1.bin`, Stage-2 proved `C.bin`, specs, and cone-filtered proof exports.
  - `.cas/receipts/<sha256>.json`: immutable admission receipts and chained `InstallRecord` lineage (`prev_record_digest`).
  - `.cas/heads/app/<behavior_id>`: active proved RV64IM binary heads (`wrela run`, `wrela serve`, and `wrela dst` execute binaries strictly from `.cas/`).
  - `.cas/heads/archive/<behavior_id>`: MAP-Elites structural diversity archive (`CompositionStyle::Standalone | Modular | Fused`) and 5-axis Pareto frontier over verified receipts.
  - `.cas/heads/checker/<id>`: proved Stage-2 fast proof checkers (`CheckerSound`).
  - `.cas/heads/compiler`: optional Stage-2 formally proved compiler (`CompilerSound`).
  - `.cas/heads/stdlib`: verified multi-module distilled Lean library DAG (`StdlibManifest.modules`).
- **`.scratch/` (ephemeral, `.gitignore`d, zero soundness trust):** temporary working directory for untrusted external Stage-1 compilers (`wrela compile --compiler <cmd>`), `wrela try-proof`, draft binaries, SMT linting, and failed proofs. Deleted cleanly on exit; never trusted by `wrela serve`, `wrela run`, or `wrela dst`.
- **`.wrela-runtime/telemetry/` (configurable via `--telemetry-dir`):** live structured metrics, primary-vs-shadow semantic diffs, and secret-scrubbed deterministic replay slices written by `wrela serve` and inspected by `wrela obs`. Strictly separate from `.cas/`.

Every read from `.cas/` still verifies SHA-256 content digests, `InstallRecord` hash chains (`prev_record_digest`), `sandboxed == true`, and `kernel_identity_digest()`.

## Frozen v2 Specs vs. Hardened v3+ Specs

Legacy v2 `.wrela` specs (`specs/ledger.wrela`, `specs/v2/echo_ledger.wrela`, `specs/v2/payment_gateway.wrela`) preserve exact v2 state layouts and ABI compatibility (`cas_seed/compiler_v1/`, `cas_seed/payment_gateway/`); `specs/v2/echo_ledger.wrela` and `specs/v2/payment_gateway.wrela` include explicit non-zero initial balances so they satisfy hardened `specNonVacuousInit`. Hardened v3+ replacements (such as [docs/specs/payment_gateway_owned.wrela](specs/payment_gateway_owned.wrela), adding `seat_owner` ownership enforcement on `cancel` and non-tautological `sum(bal) == INITIAL_SUPPLY`) live alongside the v3/v4/v5 specification suite (`specs/v3/`, `specs/v4/`, `specs/v5/`), and v2 receipts lift conservatively via `Wrela/Constitution/Lift.lean`.

## Verification and host execution pipeline

1. `wrela check-spec <file.wrela>` parses, checks v2/v3+ rules, validates `compose` routing/cycles, linearity, secrecy, stratification, and budgets, prints SHA-256 `BehaviorId` and `DeployId`, and renders the zoomable controlled-English audit projection (`[PROVED]`, `[ASSUMED]`, `[CRITIC]`).
2. `wrela compile <file.wrela>` dispatches to `.cas/heads/compiler` if a Stage-2 proved compiler is active, otherwise invokes an external Stage-1 untrusted compiler via `--compiler <cmd>` inside a hardened `bwrap` sandbox, writing draft outputs (`prog.bin`, `cost.txt`, `Solution.lean`) ephemerally into `.scratch/`.
3. `wrela admit` exports cone-filtered NDJSON with Lean's 29 required kernel-special constants inside hardened `bwrap` (both `lean -o` and read-only `leanexport`), binds the exact words of `prog.bin` and `CostBound` in `Challenge.lean` (v2 `Wrela/Semantics.lean` or v3+ `Wrela/Constitution/V3Semantics.lean`), and runs `lake check --paranoid --json --from-export`. All six independent kernels (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) must accept with only `{propext, Quot.sound, Classical.choice}`, proving `TotalCorrect`, `WithinBudget`, and inherent pointwise or `init`-reachable per-handler `NonVacuous`.
4. Accepted artifacts are written atomically to `.cas/objects/<sha256>` with immutable `InstallRecord` receipts in `.cas/receipts/` linked by `prev_record_digest` and bound to `kernel_identity_digest()` (`wrela.kernel_id.v3`).
5. `wrela run` executes a single verified call on `qemu-riscv64` inside `bwrap`.
6. `wrela serve` runs a verified primary binary (and optional `--shadow` verified binaries under zero-side-effect `CAPTURE_ONLY` isolation) over NDJSON streams or local TCP sockets, verifying capabilities against an explicit JSON allowlist, committing `durable` state (`fsync`) strictly before firing outbound effects (`EFFECT_BASE`), and emitting secret-scrubbed telemetry to `--telemetry-dir`.
7. `wrela dst` runs deterministic fault-injection simulation (packet drops, reorderings, duplicates, partitions, Byzantine faults, timer skew, and pre/post-`fsync` crash recovery) against the real verified RV64IM binary across reproducible seeds.

## Anti-goodharting policy (`policy.rs`)

Policy lives outside `kernel_id` so tuning promotion rules does not alter the mathematical TCB:

- Monotone runtime dominance: promoting a new active head under `.cas/heads/app/` requires `new_cost <= old_cost` on every axis of `(alu, mem, branch, mulDiv)` across the representative and `[min_n, max_n]` domain, with strict improvement on at least one axis.
- MAP-Elites diversity archive: preserves top verified implementations per structural niche (`control_style`, `isa_profile`, `size_bucket`, `reuse_bucket`, `composition_style`) alongside the 5-axis Pareto frontier under `.cas/heads/archive/`.
- Held-out procedural evaluation (`wrela eval-compiler`): generates fresh unseen `.wrela` specs with random bounds, comparators, and tie policies so lookup-table compilers fail, evaluating external `--compiler <cmd>` candidates in `.scratch/`.
- Wake-Sleep lemma distillation (`wrela distill`): admits shared proof libraries into `.cas/heads/stdlib` (supporting multi-module `--append` DAGs and parallel `--jobs <N>`) only when they pass 6-kernel verification and strictly reduce total description length across at least two distinct verified specs.
