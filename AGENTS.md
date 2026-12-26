# Wrela agent and architecture guide

Wrela separates specifying what a system must do from proving how a binary implements it. Every file and folder in this repository sits in one of four trust tiers. Know which tier and which audience you are building for before you edit a line.

## The four trust tiers

Being maintained in Git is not the same as being in the TCB. We maintain Wrela product tooling and internal repo scripts to a high engineering bar, while isolating mathematical soundness and runtime safety to two tiny cores small enough for thorough intelligent scrutiny, whether performed by independent coding agents or by human eyes.

| Tier | Role | Audience | Failure mode if buggy | Hash boundary | Scrutiny bar |
|---|---|---|---|---|---|
| **Tier 0A: Admission core** | Mathematical proof gate | Public Wrela toolchain | An invalid binary enters `.cas/`. | `core_kernel_id` | Highest. Independent formal scrutiny (coding agent auditor or human eyes) on every diff. |
| **Tier 0B: Target and domain Lean plugins** | Pluggable ISA, device, and domain semantics | Public Wrela toolchain | A proof using *that specific target* is unsound. | Per-receipt `target_cone_id` | High. Independent formal scrutiny on touched targets. Never invalidates unrelated RV64IM receipts. |
| **Tier 1: Execution core** | Production host runner (`wrela-serve-core`) | Public Wrela toolchain | Runtime drops effects, breaks allowlists, or leaks secret memory. | `runtime_id` (separate from `core_kernel_id`) | High. Independent systems security scrutiny. Never invalidates `.cas/` proofs. |
| **Tier 2A: Wrela product tooling** | User-facing CLI, frontend diagnostics, DST, obs, sidecars, intent, policy | **Public Wrela users (including us)** | Bad error message, crash, slow search, or suboptimal promotion. Cannot admit an unsound binary. | Not hashed | High-bar CI (`clippy -D warnings`, tests, independent audit) and public UX discipline. |
| **Tier 2B: Internal repo tooling and CI** | Scripts and Lean CI purely for developing and auditing this repository | **Internal contributors and CI only** | Broken CI or local dev script. Never shipped as part of Wrela admission or runtime. | Not hashed | Repo CI and independent audit. |
| **Tier 3: Untrusted artifacts** | Compilers, agents, drafts, cheats | Adversarial test and synthesis inputs | Assumed actively hostile. | Zero trust | Sandboxed (`bwrap`). Outputs enter `.cas/` only through Tier 0. |

## Public Wrela toolchain vs. internal repo tooling

We use both layers, but only internal contributors run Tier 2B. Design each layer for its actual audience:

- **Tier 2A (Wrela language and toolchain tooling under `tooling/`): design for a public audience.** Anyone adopting Wrela invokes `wrela`, `wrela-spec`, `wrela-dst`, `wrela-obs`, `wrela-sidecars`, `wrela-policy`, and `tooling/wrela-intent/wrela_intent_solver.py`. Treat CLI flags, JSON schemas, exit codes, and diagnostics as public interfaces. Never hardcode paths inside this repository, never assume a local Git checkout exists, and write clear errors for users who have never read Wrela's internals.
- **Tier 2B (Internal repo tooling at `./verify.sh`, `scripts/`, `lean/ci/`, `.audit/`): design for internal maintainers and CI only.** Only contributors developing this repository run `./verify.sh`, `scripts/run_guarded.sh`, `scripts/check_tcb_boundaries.py`, `scripts/audit_tcb_defs.py`, `scripts/tcb_manifest.json`, `scripts/diff_rv64_qemu.py`, `scripts/verify_baremetal_qemu.py`, `scripts/run_ising_pbit.py`, and `WrelaCI`. Optimize these for fast, strict repo verification and auditability. They may assume this repository's layout and test fixtures, and no Tier 0, Tier 1, or Tier 2A crate may depend on them.

## Complete folder map

The migration from the `33449fc` layout to the full four-tier layout is tracked in `docs/TCB_SEPARATION_PLAN.md` (Waves 1 through 6, `PR-0` through `PR-6`). Every tracked and generated directory has one owner and one tier.

### Target repository folders (after Waves 1 through 6)

| Path | Tier | Audience | Purpose |
|---|---|---|---|
| `lean/core/` | Tier 0A | Public toolchain | `WrelaCore` Lean admission cone (`Rv64`, `Semantics`, `Defaults`, `Bridge`, `Core/*`, `Lift`, `SpecBridge`, `ExtendedSpec`, `Grammar`). Hashed into `core_kernel_id`. |
| `lean/targets/` | Tier 0B | Public toolchain | `WrelaTargets` pluggable ISAs, devices, and domain libraries. Cone-hashed per receipt into `target_cone_id`. |
| `tcb/wrela-admit/` | Tier 0A | Public toolchain | Standalone zero-dependency `#![forbid(unsafe_code)]` admission binary (~2,000 to 3,000 LOC Rust) with automatic lex and grammar round-trip verification (`PR-4A`) and verified `wrela_roundtrip.bin` execution (`PR-5B`). Hashed into `core_kernel_id`. |
| `wrela/` | Tier 0A | Public toolchain | Frozen language contract (`GRAMMAR.md`, `defaults.wrela`). Hashed into `core_kernel_id` and `BehaviorId`. |
| `runtime/wrela-serve-core/` | Tier 1 | Public toolchain | Minimal zero-dependency execution micro-runner (~1,000 to 1,400 LOC Rust): `.cas/` verification, RV64 execution, `outbox.wal`, capability allowlist, and `SECRET_STATE_BASE` isolation. Hashed into `runtime_id`. |
| `tooling/wrela-spec/` | Tier 2A | Public users | Ergonomic `.wrela` lexer, parser, vocab loader, typechecker, static diagnostics, and lowering. Zero soundness trust. |
| `tooling/wrela-cli/` | Tier 2A | Public users | Public `wrela` developer CLI delegating admission, refutation, and lifting to `tcb/wrela-admit/`. |
| `tooling/wrela-dst/` | Tier 2A | Public users | Deterministic simulation testing (`wrela dst`, `wrela compare-specs`, cluster and extern fault simulation). |
| `tooling/wrela-obs/` | Tier 2A | Public users | Content-addressed observability CLI (`wrela obs top`, `diffs`, `replay`, `feed`). |
| `tooling/wrela-policy/` | Tier 2A | Public users | Anti-Goodharting promotion, MAP-Elites diversity archive, MDL distillation, statistical gates, and held-out `procgen`. |
| `tooling/wrela-sidecars/` | Tier 2A | Public users | OS-isolated unprivileged sidecar daemons (`wrela-telemetryd`, `wrela-shadowd`, `wrela-adapterd`). |
| `tooling/wrela-intent/` | Tier 2A | Public users | User-facing Intent Engine (`wrela_intent_solver.py`) backing `wrela probe`, `imply`, and `lint-spec`. |
| `specs/` | Tier 2A | Public users | Reference and example `.wrela` specifications organized by domain (`algorithms/`, `machines/`, `streams/`, `targets/`, `vocabs/` after `PR-6`). |
| `docs/` | Tier 2A | Public and internal | Architecture docs, roadmaps, frozen grammar spec, and `TCB_SEPARATION_PLAN.md`. |
| `./verify.sh` | Tier 2B | Internal only | Single repo-root end-to-end verification command for contributors and CI. |
| `scripts/` | Tier 2B | Internal only | Repo build guards, boundary firewalls, definition auditors, TCB manifest, and QEMU or accelerator test scripts (`run_guarded.sh`, `check_tcb_boundaries.py`, `audit_tcb_defs.py`, `tcb_manifest.json`, `diff_rv64_qemu.py`, `verify_baremetal_qemu.py`, `run_ising_pbit.py`). |
| `lean/ci/` | Tier 2B | Internal only | `WrelaCI` Lean modules (`DiffRunner.lean`, `All.lean`) used only by internal CI and QEMU differential testing. |
| `.audit/` | Tier 2B | Internal only | Append-only internal engineering and audit logs (`v2-phase2.tsv`, `v3-plus.tsv`). |
| `.cargo/` | Tier 0A | Internal and public | Portable Cargo build configuration (`config.toml`). Hashed into `core_kernel_id`. Zero hardcoded host paths. |
| `cas_seed/` | Tier 3 | Internal and untrusted | Untrusted Stage-1 compilers, Stage-2 generators, seed proof suites, and adversarial cheats. Never trusted without Tier 0 admission. |

### Current folders on `33449fc` (transitional until Waves 1 through 6 land)

- `Wrela/` and `Wrela.lean` hold all 32 Lean modules together (splitting into `lean/core/`, `lean/targets/`, and `lean/ci/` and renaming `V3Semantics.lean` to `ExtendedSpec.lean` in `PR-1A`).
- `crates/` holds all six Rust crates together (`wrela-spec`, `wrela-gate`, `wrela-serve`, `wrela-dst`, `wrela-obs`, `wrela-cli`), currently totaling 162,305 hashed LOC with `Wrela/` (splitting into `tcb/`, `runtime/`, and `tooling/` across `PR-3`, `PR-4A`, and `PR-5A`).
- `tools/` mixes repo scripts (`verify_all.sh`, `run_guarded.sh`, `diff_rv64_qemu.py`, `verify_baremetal_qemu.py`, `run_ising_pbit.py`) with product intent tooling (`wrela_intent_solver.py`). `PR-0` moves each file to `./verify.sh`, `scripts/`, or `tooling/wrela-intent/` and deletes `tools/`.

### Runtime and build folders (gitignored, never committed)

| Path | Tier | Purpose |
|---|---|---|
| `.cas/` | Verified store | Pure content-addressed store holding only 6-kernel-verified objects, chained receipts, and heads. Never write drafts, logs, or telemetry here. |
| `.scratch/` | Tier 3 | Ephemeral untrusted workspace for Stage-1 compilers, failed proofs, and agent work. Always deleted on exit. |
| `.wrela-runtime/` | Runtime data | Local telemetry (`--telemetry-dir`) and caches, strictly outside `.cas/`. |
| `.lake/` | Build cache | Lean build outputs. `.olean` freshness is verified via HMAC manifests stored outside `.lake/`, never by `mtime`. |
| `target/` | Build cache | Cargo build outputs. |

## Where Lean modules belong

Never drop a new hardware backend, device model, or domain library into the core Lean admission cone.

1. **Core admission (`WrelaCore`, Tier 0A):** Only `Rv64.lean`, `Semantics.lean`, `Defaults.lean`, `Bridge.lean`, `DataAndStreams.lean`, `RelationsAndOwnership.lean`, `HyperProbReflect.lean`, `Lift.lean`, `SpecBridge.lean`, `ExtendedSpec.lean` (currently `V3Semantics.lean`), and `Grammar.lean` (added in `PR-5B`). `WrelaCore` may never import `WrelaTargets` or `WrelaCI`.
2. **Target and domain plugins (`WrelaTargets`, Tier 0B):** All non-base ISAs (`Rv64Priv`, `CheriRv64`, `Simt`, `Dataflow`, `IsingPbit`, `HybridOde`, `Spiking`, `Quantum`, `Rv64WeakMem`), bare-metal devices (`Uart16550`, `VirtioBlk`, `Nvme`, `ITree`), and domain extensions (`UC`, `SecHw`, `Physics`, `Reversible`, `PopulationCrn`). A proof's `Challenge.lean` imports only the targets it uses, and its `.cas/` receipt binds `(core_kernel_id, target_cone_id)`.
3. **Repo CI Lean modules (`WrelaCI`, Tier 2B):** `DiffRunner.lean` and `All.lean`. Never hashed into `core_kernel_id`.
4. **No duplicate ISA modules:** Unified `Rv64.lean` owns RV64IM plus Zbb, RVV 1.0, RV64A, FENCE, and Zkr encodings. Do not duplicate instruction decoders in separate files.

## Hard invariants for every tier

### Tier 0 (Admission TCB: Lean core, Lean targets, `wrela-gate` or `wrela-admit`)

- Zero `sorry`, zero custom `axiom` (only `{propext, Quot.sound, Classical.choice}`), zero `native_decide`, zero `bv_decide`, zero `unsafe`, zero `partial`, zero `implemented_by`, zero IEEE-754 floats.
- Zero `unsafe` Rust (`#![forbid(unsafe_code)]`), zero third-party Cargo crates, zero `build.rs` scripts.
- Never trust `mtime` for `.olean` freshness. Verify HMAC-authenticated content manifests stored outside `.lake/`, covering both `WrelaCore` and every transitive `WrelaTargets` `.olean` in a receipt's `target_cone_id`.
- Never execute untrusted Lean (`Solution.lean`, `--stdlib`, `leanexport`) or untrusted RV64 binaries outside `bwrap`. Install `seccomp-bpf` via `bwrap --seccomp <FD>` from pure safe Rust (zero `unsafe`). Never write host files into a directory that untrusted code had write access to.
- Never look up `wrela-admit` via `PATH`. Resolve it strictly adjacent to `std::env::current_exe()` (canonicalized regular non-symlink file) and spawn with `.env_clear()`.
- Never let a Tier 0 crate depend on Tier 1 (`wrela-serve-core`) or Tier 2 (`wrela-cli`, `wrela-dst`, `wrela-obs`, `wrela-policy`, `wrela-sidecars`, `wrela-intent`, `procgen`, `scripts/`).
- Never mark any unverified Z3 or Python output `[PROVED]`. Only 6-kernel Lean verification earns `[PROVED]`.

### Tier 1 (Execution core: `wrela-serve` or `wrela-serve-core`)

- Zero `unsafe` Rust and zero third-party Cargo crates.
- Load executable binaries strictly from `.cas/` after verifying SHA-256, `InstallRecord` hash chain, `sandboxed == true`, a 6-kernel quorum, and `(core_kernel_id, target_cone_id)`.
- Persist `outbox.wal` and `durable` state (`fsync` plus directory `fsync`) before dispatching any outbound effect.
- Keep secret state in `0600` storage (`SECRET_STATE_BASE`) and never emit secret words in TCP responses, `--events --json`, `--out-log`, telemetry, shadow pipes, or replay slices.
- Never block the primary request path on telemetry shipping or shadow execution.

### Tier 2A (Public Wrela product tooling)

- Design for external users: clean flags, stable JSON output, clear error messages, and zero dependence on internal repo paths or `scripts/`.
- Keep `cargo clippy --workspace --all-targets -- -D warnings` and `cargo test --workspace` green.
- Treat `wrela-spec` frontend checks as fast developer feedback, not the sole soundness gate. Mathematical soundness lives in Lean and Tier 0.

### Tier 2B (Internal repo tooling and CI)

- Never add mock fallbacks to `./verify.sh` (currently `tools/verify_all.sh`) pillars that claim live verified binary execution.
- Keep `.cargo/config.toml` portable (zero hardcoded host paths or mandatory wrappers).
- Keep internal repo scripts out of `tooling/` and out of every public binary's dependency graph.

### Tier 3 (Untrusted artifacts: `cas_seed/`, `.scratch/`)

- `.cas/` stores only mathematically verified artifacts. Never write drafts, logs, telemetry, or Stage-1 compiler outputs into `.cas/`.
- Stage temporary work in `.scratch/` and remove `.scratch/` on exit.
- Every new security or semantic rule ships with a concrete adversarial cheat that fails live against the real gate.

## Commands to run before finishing work

Run heavy builds through the memory guard so the host does not OOM (currently `tools/run_guarded.sh`, moving to `scripts/run_guarded.sh` in `PR-0`):

```sh
	bash tools/run_guarded.sh cargo clippy --workspace --all-targets -- -D warnings
	bash tools/run_guarded.sh cargo test --workspace
	bash tools/run_guarded.sh lake build Wrela
	python3 scripts/check_tcb_boundaries.py --strict   # once PR-0 lands
```

Before claiming a Tier 0 or Tier 1 fix is done, run the real affected pillar in `./verify.sh` (currently `tools/verify_all.sh`):

```sh
	bash tools/verify_all.sh --pillar <ID> --jobs 3    # ./verify.sh after PR-0
```

## Review policy: Greenfield TCB mode (active)

The TCB is currently in **greenfield mode** (until the operator explicitly switches out of greenfield mode). Keep shipping high-quality, non-vacuous code without multi-round review ceremony or bikeshedding:

- **Hard tier invariants still apply unconditionally** (zero `sorry`/custom `axiom`/`native_decide`/`bv_decide`/`unsafe`/`partial`/`implemented_by`/floats in Lean; `#![forbid(unsafe_code)]`, zero third-party crates, and zero `build.rs` in Tier 0 and Tier 1; `bwrap` + `seccomp`; fail-closed `.cas/` and secret isolation; zero mocks in `./verify.sh`).
- **Cap review at 1 adversarial review round plus fixes per PR.** Do not pause for human review and do not run multi-round audit loops.
- **What the 1 adversarial review checks:**
  1. Real bugs, soundness holes, or boundary violations (with live checks/probes).
  2. Complete, non-vacuous implementation of every acceptance criterion (AC) for the PR.
- Fix any real bugs or AC gaps found, verify all required automated gates (`clippy -D warnings`, tests, Lean build, `check_tcb_boundaries.py`, affected `./verify.sh` pillar), and land.

### Post-greenfield high-scrutiny TCB triggers (inactive while greenfield mode is active)

Once the operator switches out of greenfield mode, restore full multi-pass formal scrutiny (`scripts/audit_tcb_defs.py` diffs, deep adversarial probes, or human review) before landing any change that:

- Modifies `core_kernel_id`, `kernel_id.rs`, or the `.cas/` receipt schema.
- Changes a Lean `def`, `structure`, `inductive`, or top-level constitutional theorem statement in `WrelaCore` or `WrelaTargets`.
- Changes the RV64 memory layout, ELF trampoline, `bwrap` sandbox policy, or `seccomp` filter.
- Modifies durable commit ordering, capability checks, or secret isolation in Tier 1.
