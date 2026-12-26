# TCB separation and mechanical enforcement plan

This plan moves Wrela from one monolithic 162,305 LOC `kernel_id` to a four-tier trust architecture with mechanical Cargo, Lake, and OS process boundaries, ending with a 6-kernel-verified RV64IM lexer, TLV unprinter, and token-equality checker (`wrela_roundtrip.bin`) in `.cas/`. The purpose of shrinking the TCB is to concentrate intelligent scrutiny, whether performed by independent coding agents or human eyes, onto a small core that fits inside one thorough audit pass. The work is structured as 13 vertically integrated, file-disjoint PRs across 6 parallel waves so an orchestrator can swarm Feature Owners in isolated git worktrees and verify every PR autonomously with an independent Auditor Swarm that never wrote the code. You own the plan, not the code. Execute waves in order and check every box from live evidence before landing a PR.

## What changes

At commit `33449fc`, `compute_kernel_identity` in `crates/wrela-gate/src/kernel_id.rs` hashes 162,305 LOC across five trees into one global `kernel_id`:

- `Wrela/**/*.lean` excluding `DiffRunner.lean` has 85,523 LOC (31 files). Only 32,306 LOC across 11 files belong to core RV64 and spec semantics, and roughly 75 percent of that total is proof bodies that 6 independent kernels check.
- `crates/wrela-spec/src/` has 40,439 LOC (17 files), placing the entire lexer, parser, typechecker, static analyzers, lowering pass, and English renderer inside the TCB.
- `crates/wrela-gate/src/` has 18,023 hashed LOC (excluding `intent.rs`, `procgen.rs`, and `policy.rs`), including 3,471 LOC of `tcb_policy.rs`.
- `crates/wrela-serve/src/` has 11,778 LOC (7 files), placing telemetry, secret scrubbing, shadows, adapters, and topology inside the proof admission hash.
- `crates/wrela-cli/src/` has 6,542 hashed LOC (excluding `cmd_intent.rs`), linking unhashed `wrela-dst` and `wrela-obs` into the same binary.

Regenerate these exact counts at any commit with this command:

```sh
	find Wrela -name '*.lean' ! -name 'DiffRunner.lean' -print0 | xargs -0 wc -l | tail -n 1
	for d in wrela-spec wrela-gate wrela-serve wrela-cli; do
		echo "=== $d ==="
		find "crates/$d/src" -name '*.rs' -print0 | xargs -0 wc -l | tail -n 1
	done
```

After Wave 1 through Wave 6 land, the repository splits cleanly across four trust tiers plus an explicit boundary between Wrela product tooling and repo maintenance scripts:

- **Tier 0A (Admission core, `core_kernel_id`)** shrinks from 162,305 LOC to roughly 4,000 to 5,000 LOC of audited Lean definitions (including the declarative lexer and TLV unprinter relation) plus 2,000 to 3,000 LOC of standalone zero-dependency Rust (`tcb/wrela-admit/`), with source-to-TLV certification executed by 6-kernel-verified `wrela_roundtrip.bin` in `.cas/`.
- **Tier 0B (Target plugins, `target_cone_id`)** holds all 17 exotic ISA, device, crypto, and domain Lean modules (roughly 46,200 LOC). Each `.cas/` receipt hashes only the exact transitive modules imported by its own `Challenge.lean`.
- **Tier 1 (Execution core, `runtime_id`)** shrinks `wrela-serve` from 11,778 LOC to 1,000 to 1,400 LOC (`runtime/wrela-serve-core/`), completely outside `core_kernel_id`.
- **Tier 2A (Wrela product tooling, `tooling/`)** holds the blessed tools shipped to every Wrela user (including us): `tooling/wrela-spec/`, `tooling/wrela-cli/`, `tooling/wrela-policy/`, `tooling/wrela-dst/`, `tooling/wrela-obs/`, `tooling/wrela-sidecars/`, and `tooling/wrela-intent/` (`wrela_intent_solver.py`). Zero soundness trust, full CI quality bar.
- **Tier 2B (Repo maintenance and verification, `./verify.sh`, `scripts/`, `lean/ci/`)** holds infrastructure purely for developing, verifying, and auditing this repository: root `./verify.sh`, `scripts/run_guarded.sh`, `scripts/check_tcb_boundaries.py`, `scripts/audit_tcb_defs.py`, `scripts/diff_rv64_qemu.py`, `scripts/verify_baremetal_qemu.py`, `scripts/run_ising_pbit.py`, and `lean/ci/` (`WrelaCI`).
- **Tier 3 (Untrusted artifacts, `cas_seed/`, `.scratch/`)** holds assumed-hostile compilers, draft proofs, cheats, and agent workspaces.

## Swarm execution and audit protocol

Every PR follows Poteto's owner-plus-independent-auditor separation (`autopilot-full`, `autopilot-stack`, `feature`, `swarm`, and `worker.md`), plus strict anti-silo vertical integration rules:

1. **Root coordinator owns verdicts, wave barriers, and integration checks, never feature code.** The coordinator launches all PRs inside a wave in parallel, enforces file-ownership boundaries, triggers the Auditor Swarm once a Feature Owner reports a code-ready SHA, countersigns high-scrutiny TCB audits, and advances autonomously across all 6 waves with zero human review pauses.
2. **One Feature Owner subagent per PR in an isolated git worktree.**
   - Every Feature Owner kickoff starts with line 1: `Read /home/ryanwible/.agents/skills/poteto-mode/worker.md before anything else.`
   - The brief passes the exact base SHA, the PR's `Allowed files` boundary, the `Data shape and module contract`, any `Internal fan-out` slices, and the `Feature owner self-proof` commands.
   - Code-coupled PRs with multiple disjoint file groups (`PR-1A`, `PR-3`, `PR-5A`, `PR-5B`, `PR-6`) fan out internal helper workers only after the blocking contract step finishes.
   - **No-silo vertical-slice rule:** every PR must update its live callers and delete the legacy path it replaces in the same PR. Feature Owners may never add parallel `_v2` types, unused hooks, or compatibility shims to dodge updating callers.
   - Before declaring code-ready, the Feature Owner strips slop and stray comments, commits clean ordered units, runs its unit, live, and perf self-proofs under `run_guarded.sh`, and returns the `code-ready SHA` plus receipts.
3. **Independent Auditor Swarm at the code-ready SHA (never the author).** Once a PR reaches code-ready, the coordinator spawns fresh read-only auditor subagents in parallel against the exact `code-ready SHA`:
   - **Lane A (Boundary, static, anti-silo, and diff auditor):** inspects `git diff <base>..<sha>`, confirms zero edits outside `Allowed files`, verifies every newly introduced symbol has a live caller in the same PR (zero dead code, zero `_v2` parallel shims, zero unused hooks), verifies `AGENTS.md` tier invariants (zero forbidden Lean keywords or axioms, zero `unsafe` Rust or third-party crates in Tier 0 and Tier 1), and runs `cargo clippy --workspace --all-targets -- -D warnings`, `cargo test --workspace`, `lake build`, `scripts/check_tcb_boundaries.py`, and `scripts/audit_tcb_defs.py`.
   - **Lane B (Live and adversarial prover):** executes the PR's real live scenario and adversarial cheat probes on the real binaries, `.cas/`, `bwrap`, and `qemu-riscv64`. Never trusts the Feature Owner's self-report or unit mocks.
   - **Lane C (Perf and budget auditor):** measures the trunk baseline at `<base>` first, runs the PR's perf probe at `<sha>` with the named sample count, and records exact SHAs and raw measurements.
   - **Lane D (High-scrutiny TCB auditor, added on all `[HIGH-SCRUTINY]` PRs):** a fresh independent auditor (preferring a distinct model when available) performs a line-by-line intelligent scrutiny pass over `scripts/audit_tcb_defs.py` diffs and every touched Tier 0 or Tier 1 file, hunting for vacuity, tautologies, ABI drift, sandbox escapes, and soundness gaps.
   - Each lane returns `PASS`, `ISSUES` (every provable defect with failing command output), or `BLOCKED`. A missing SHA or method invalidates the lane result and triggers one respawn.
4. **Fix rounds, autonomous countersign, and wave-barrier integration check.** Any `ISSUES` result routes back to the Feature Owner for a surgical fix on the PR branch. Minor fixes re-run the affected auditor lane at the new head, and structural changes re-run the full auditor swarm. A PR advances autonomously once every required lane returns `PASS` at the exact landing SHA, plus a fresh coordinator countersign on the 7 `[HIGH-SCRUTINY]` TCB PRs (`PR-2A`, `PR-2B`, `PR-2C`, `PR-3`, `PR-4A`, `PR-4B`, `PR-5B`). No PR pauses for human review. After every wave's PRs merge onto the integration branch and before the next wave branches, the coordinator runs the wave-barrier integration gate: `bash scripts/run_guarded.sh cargo test --workspace && bash scripts/run_guarded.sh lake build WrelaCore WrelaTargets WrelaCI && python3 scripts/check_tcb_boundaries.py --phase <W>`.
5. **Memory guard rule for parallel local builds.** Run every `cargo` and `lake` build through `run_guarded.sh` (`scripts/run_guarded.sh` once `PR-0` lands). Cap concurrent heavy Lean builds to at most 2 worktrees at once so host RAM stays below the guard ceiling.

## Sequencing with the queued naming cleanup

`Stage2-K1-MultiFamily` (`1578fec`) and `Sync-V3-E2E-Live-Admit` (`33449fc`) are already on `main`. Wait only for the last in-flight worktree (`Sync-V4-E2E-Live-Admit`) to merge onto `main`, then branch Wave 1 (`PR-0`, `PR-1A`) directly from that commit.

Skip a separate repo-wide rename wave before `PR-0`. Running a standalone rename pass first would rewrite 160k LOC twice and would merge `policy.rs` into `tcb_policy.rs` right before `PR-2A` and `PR-3` evict promotion heuristics out of Tier 0 into `tooling/wrela-policy/`. Instead, fold every item of the naming cleanup directly into the PR that already moves those files:

| Rename cleanup item | Folded into PR | Why |
|---|---|---|
| Move `tools/verify_all.sh` to `./verify.sh`, fix `ensure_wrela_built`, split `tools/` into `scripts/` and `tooling/wrela-intent/` | `PR-0` | Touches scripts once, eliminates stale binary reuse immediately, and deletes `tools/`. |
| Rename `V3Semantics.lean` to `ExtendedSpec.lean` and drop `v2` and `v3` prefixes across `Defaults.lean`, `Lift.lean`, `SpecBridge.lean`, and `All.lean` (keeping real hardware names like RVV `v0..v31` and VirtIO v1 and v2) | `PR-1A` | `PR-1A` already moves all 32 Lean files and updates every proof import. |
| Delete `tcb_policy.rs`, move heuristics to `tooling/wrela-policy/`, drop singular replay fallback in `wrela-obs`, rename CLI lifecycle modules (`cmd_lifecycle.rs`, `EvalSuite::Core` and `Full`, domain test names) | `PR-2A` and `PR-3` | Avoids merging heuristics backward into `tcb_policy.rs` and touches each crate once as it moves to `tcb/` or `tooling/`. |
| Rename `wrela-spec` `v3*` internals (`checker/extended.rs`, `ExtendedSpecMeta`, `LoweredExtendedSpec`) | `PR-4A` | Happens in the same PR that moves `crates/wrela-spec/` to `tooling/wrela-spec/`. |
| Reorganize `specs/` and `cas_seed/` into domain folders and switch `./verify.sh` to domain-named `--suite` targets | `PR-6` | Keeps Wave 1 through Wave 5 diffs focused and lands full domain verification in one final pass. |

## Where every Lean file goes

Every `.lean` file in the repository at `33449fc` (32 files, 85,784 LOC) moves to one of four destinations:

| Current path (`33449fc`) | LOC | Destination library | Tier | Notes |
|---|---:|---|---|---|
| `Wrela.lean` | 4 | `WrelaCore` (`lean/core/WrelaCore.lean`) | Tier 0A | Root umbrella for core semantics only. |
| `Wrela/Isa/Rv64.lean` | 5,476 | `WrelaCore` (`lean/core/WrelaCore/Isa/Rv64.lean`) | Tier 0A | Unified 62 RV64IM plus 27 ext ops. |
| `Wrela/Semantics.lean` | 2,388 | `WrelaCore` (`lean/core/WrelaCore/Semantics.lean`) | Tier 0A | Frozen base semantics. |
| `Wrela/Constitution/Defaults.lean` | 564 | `WrelaCore` (`lean/core/WrelaCore/Constitution/Defaults.lean`) | Tier 0A | Constitutional defaults (drop `v2` and `v3` prefixes in `PR-1A`). |
| `Wrela/Constitution/Bridge.lean` | 3,529 | `WrelaCore` (`lean/core/WrelaCore/Constitution/Bridge.lean`) | Tier 0A | `TotalCorrect`, `CheckerSound`, `CompilerSound`. |
| `Wrela/Core/DataAndStreams.lean` | 2,108 | `WrelaCore` (`lean/core/WrelaCore/Core/DataAndStreams.lean`) | Tier 0A | Remove `import Wrela.Isa.Rv64`. |
| `Wrela/Core/RelationsAndOwnership.lean` | 2,589 | `WrelaCore` (`lean/core/WrelaCore/Core/RelationsAndOwnership.lean`) | Tier 0A | Keep ISA-free types and split RV64 frame bridge into `Bridge`. |
| `Wrela/Core/HyperProbReflect.lean` | 4,327 | `WrelaCore` (`lean/core/WrelaCore/Core/HyperProbReflect.lean`) | Tier 0A | Core hyperproperty, probability, reflection obligations. |
| `Wrela/Constitution/Lift.lean` | 1,786 | `WrelaCore` (`lean/core/WrelaCore/Constitution/Lift.lean`) | Tier 0A | Conservative base-to-extended lift and `SpecImpossible`. |
| `Wrela/Constitution/SpecBridge.lean` | 1,656 | `WrelaCore` (`lean/core/WrelaCore/Constitution/SpecBridge.lean`) | Tier 0A | Remove `import Wrela.Vocab.Physics` and move `TotalCorrectPhysics` to `WrelaTargets`. |
| `Wrela/Constitution/V3Semantics.lean` | 7,879 | `WrelaCore` (`lean/core/WrelaCore/Constitution/ExtendedSpec.lean`) | Tier 0A | Rename to `ExtendedSpec.lean` and remove unconditional `Vocab.Physics` and `PopulationCrn` imports via plugin evaluator hook. |
| *(new in PR-5B)* | ~600 | `WrelaCore` (`lean/core/WrelaCore/Grammar.lean`) | Tier 0A | Declarative `WrelaLex(bytes, tokens)`, `WrelaUnprint(tlv, tokens)`, and `WrelaRoundtrip(source_bytes, tlv_bytes)` for `wrela_roundtrip.bin`. |
| `Wrela/Isa/Rv64Zbb.lean` | 1,217 | Delete | Removed | Pure duplicate of `Rv64.lean` imported only by `All.lean`. |
| `Wrela/Isa/Rv64V.lean` | 2,474 | Delete (move `vecDotPairCost` lemma to `WrelaTargets` or `Rv64.lean`) | Removed | Pure duplicate of `Rv64.lean` imported only by `All.lean`. |
| `Wrela/Isa/Rv64A.lean` | 1,743 | Extract `stepWithARel` to `WrelaTargets/Isa/Rv64WeakMem.lean`, delete rest | Tier 0B | Encoding duplicates `Rv64.lean`. Keep only the relational weak-memory model. |
| `Wrela/Isa/Rv64Priv.lean` | 2,855 | `WrelaTargets` (`lean/targets/WrelaTargets/Isa/Rv64Priv.lean`) | Tier 0B | Cone-hashed only for bare-metal receipts. |
| `Wrela/Isa/CheriRv64.lean` | 2,294 | `WrelaTargets` (`lean/targets/WrelaTargets/Isa/CheriRv64.lean`) | Tier 0B | Cone-hashed only for CHERI receipts. |
| `Wrela/Isa/Simt.lean` | 2,620 | `WrelaTargets` (`lean/targets/WrelaTargets/Isa/Simt.lean`) | Tier 0B | Cone-hashed only for SIMT receipts. |
| `Wrela/Isa/Dataflow.lean` | 2,351 | `WrelaTargets` (`lean/targets/WrelaTargets/Isa/Dataflow.lean`) | Tier 0B | Cone-hashed only for Dataflow receipts. |
| `Wrela/Isa/IsingPbit.lean` | 3,315 | `WrelaTargets` (`lean/targets/WrelaTargets/Isa/IsingPbit.lean`) | Tier 0B | Cone-hashed only for Ising p-bit receipts. |
| `Wrela/Isa/HybridOde.lean` | 4,336 | `WrelaTargets` (`lean/targets/WrelaTargets/Isa/HybridOde.lean`) | Tier 0B | Cone-hashed only for hybrid ODE receipts. |
| `Wrela/Isa/Spiking.lean` | 1,128 | `WrelaTargets` (`lean/targets/WrelaTargets/Isa/Spiking.lean`) | Tier 0B | Cone-hashed only for spiking receipts. |
| `Wrela/Isa/Quantum.lean` | 3,111 | `WrelaTargets` (`lean/targets/WrelaTargets/Isa/Quantum.lean`) | Tier 0B | Cone-hashed only for quantum receipts. |
| `Wrela/Devices/Uart16550.lean` | 313 | `WrelaTargets` (`lean/targets/WrelaTargets/Devices/Uart16550.lean`) | Tier 0B | Bare-metal device model. |
| `Wrela/Devices/VirtioBlk.lean` | 3,466 | `WrelaTargets` (`lean/targets/WrelaTargets/Devices/VirtioBlk.lean`) | Tier 0B | Bare-metal block device model. |
| `Wrela/Devices/Nvme.lean` | 3,195 | `WrelaTargets` (`lean/targets/WrelaTargets/Devices/Nvme.lean`) | Tier 0B | NVMe DMA model. |
| `Wrela/Devices/ITree.lean` | 760 | `WrelaTargets` (`lean/targets/WrelaTargets/Devices/ITree.lean`) | Tier 0B | Capability ITree model. |
| `Wrela/Constitution/UC.lean` | 6,742 | `WrelaTargets` (`lean/targets/WrelaTargets/Domains/UC.lean`) | Tier 0B | Distributed UC and BFT domain module. |
| `Wrela/Constitution/SecHw.lean` | 4,362 | `WrelaTargets` (`lean/targets/WrelaTargets/Domains/SecHw.lean`) | Tier 0B | SLH, NVM WAL, and TEE domain module. |
| `Wrela/Vocab/Physics.lean` | 3,929 | `WrelaTargets` (`lean/targets/WrelaTargets/Domains/Physics.lean`) | Tier 0B | Plus `PhysicsBridge.lean` moved from `SpecBridge.lean`. |
| `Wrela/Semantics/Reversible.lean` | 1,445 | `WrelaTargets` (`lean/targets/WrelaTargets/Domains/Reversible.lean`) | Tier 0B | Landauer reversible semantics. |
| `Wrela/Semantics/PopulationCrn.lean` | 1,227 | `WrelaTargets` (`lean/targets/WrelaTargets/Domains/PopulationCrn.lean`) | Tier 0B | Population CRN semantics. |
| `Wrela/Isa/DiffRunner.lean` | 257 | `WrelaCI` (`lean/ci/WrelaCI/DiffRunner.lean`) | Tier 2B | Offline QEMU differential executable for repo CI. |
| `Wrela/All.lean` | 338 | `WrelaCI` (`lean/ci/WrelaCI/All.lean`) | Tier 2B | Repo CI axiom-audit umbrella, never hashed into `core_kernel_id`. |

## Where every current `tools/` file goes

Splitting `tools/` removes the mix between Wrela user tools and repo maintenance scripts:

| Current path (`33449fc`) | Destination | Tier | Why |
|---|---|---|---|
| `tools/verify_all.sh` | `./verify.sh` (repo root) | Tier 2B | Single obvious root verification command for contributors and CI. |
| `tools/run_guarded.sh` | `scripts/run_guarded.sh` | Tier 2B | Local build and CI memory guard for this repo. |
| `tools/diff_rv64_qemu.py` | `scripts/diff_rv64_qemu.py` | Tier 2B | Repo ISA differential test against QEMU. |
| `tools/verify_baremetal_qemu.py` | `scripts/verify_baremetal_qemu.py` | Tier 2B | Repo bare-metal boot verification script. |
| `tools/run_ising_pbit.py` | `scripts/run_ising_pbit.py` | Tier 2B | Repo Ising p-bit verification script. |
| `tools/wrela_intent_solver.py` | `tooling/wrela-intent/wrela_intent_solver.py` | Tier 2A | User-facing Wrela product tool invoked by `wrela probe`, `imply`, and `lint-spec`. |

All callers migrate and `tools/` is deleted in `PR-0` (no legacy wrapper copies left behind).

## Wave schedule, PR landing order, and parallel DAG

Landing order across 6 waves (13 vertically integrated PRs total, all required):

- **Wave 1 (2 parallel PRs off trunk):** `PR-0`, `PR-1A`
- **Wave 2 (5 parallel PRs after Wave 1):** `PR-2A`, `PR-2B`, `PR-2C`, `PR-2D`, `PR-2E`
- **Wave 3 (1 consolidation PR):** `PR-3`
- **Wave 4 (2 parallel PRs after `PR-3`):** `PR-4A`, `PR-4B`
- **Wave 5 (2 parallel PRs after Wave 4):** `PR-5A`, `PR-5B`
- **Wave 6 (1 final integration PR):** `PR-6`

```text
	trunk (post Sync-V4-E2E-Live-Admit)
	 │
	 ├── WAVE 1 (2 parallel PRs, 0 overlapping files)
	 │    ├── PR-0  (repo-tooling-and-guardrails)
	 │    └── PR-1A (lean-split-and-core-rename)
	 │         └─ [Wave 1 integration barrier]
	 │
	 ├── WAVE 2 (5 parallel PRs, 0 overlapping files, all vertical slices)
	 │    ├── PR-2A (kernel-id-cone-scoped)               [waits for PR-0, PR-1A]  [HIGH-SCRUTINY]
	 │    ├── PR-2B (lean-core-soundness-and-proof-sync)  [waits for PR-1A]        [HIGH-SCRUTINY]
	 │    ├── PR-2C (sechw-nonce-and-proof-sync)          [waits for PR-1A]        [HIGH-SCRUTINY]
	 │    ├── PR-2D (intent-certify-lean-honesty)         [waits for PR-0]
	 │    └── PR-2E (cluster-dst-live-binary-and-specs)   [waits for PR-0]
	 │         └─ [Wave 2 integration barrier]
	 │
	 ├── WAVE 3 (1 consolidation PR)
	 │    └── PR-3  (split-wrela-admit-and-tooling)       [waits for Wave 2]       [HIGH-SCRUTINY]
	 │         └─ [Wave 3 integration barrier]
	 │
	 ├── WAVE 4 (2 parallel PRs, 0 overlapping files, both full vertical slices)
	 │    ├── PR-4A (lex-roundtrip-and-evict-spec)        [waits for PR-3]         [HIGH-SCRUTINY]
	 │    └── PR-4B (abi-secrecy-end-to-end)              [waits for PR-3]         [HIGH-SCRUTINY]
	 │         └─ [Wave 4 integration barrier]
	 │
	 ├── WAVE 5 (2 parallel PRs, 0 overlapping files, both full vertical slices)
	 │    ├── PR-5A (serve-core-and-sidecars)             [waits for PR-4A, PR-4B]
	 │    └── PR-5B (verified-roundtrip-bin)              [waits for PR-4A]        [HIGH-SCRUTINY]
	 │         └─ [Wave 5 integration barrier]
	 │
	 └── WAVE 6 (1 final integration PR)
	      └── PR-6  (domain-layout-verify-and-docs)       [waits for Wave 5]
```

High-scrutiny TCB PRs (run Lane D dedicated TCB scrutiny plus autonomous coordinator countersign, zero human pause): `PR-2A`, `PR-2B`, `PR-2C`, `PR-3`, `PR-4A`, `PR-4B`, and `PR-5B`.

### Per-wave file ownership matrix (zero overlap inside every wave)

`PR-0` defines all phase checks (`--phase 0` through `--phase 5` and `--strict`) declaratively inside `scripts/check_tcb_boundaries.py` so later parallel PRs invoke the boundary checker without editing it. Every PR updates all live callers of anything it changes in the same PR.

| Wave | PR | Allowed write paths | Shared files in wave |
|---|---|---|---|
| Wave 1 | `PR-0` | `verify.sh`, `scripts/**`, `tooling/wrela-intent/wrela_intent_solver.py`, `tools/` (delete), `crates/wrela-gate/src/intent.rs`, `crates/wrela-gate/tests/v3_gate_tests.rs`, `crates/wrela-cli/tests/v3_v4_cli_tests.rs` | None |
| Wave 1 | `PR-1A` | `lakefile.toml`, `Wrela.lean`, `Wrela/**`, `lean/**`, `cas_seed/{v3_proofs,v3_e2e_proofs,v4_v5_proofs,v4_sechw_uc_proofs,baremetal}/**`, `crates/wrela-spec/src/lean_emit.rs`, `crates/wrela-gate/src/comparator/mod.rs` | None |
| Wave 2 | `PR-2A` | `crates/wrela-gate/src/{kernel_id,cas/*,comparator/mod,tcb_policy,policy}.rs`, `crates/wrela-gate/tests/{kernel_id,cas}_tests.rs` | None |
| Wave 2 | `PR-2B` | `lean/core/WrelaCore/Constitution/{ExtendedSpec,Lift,SpecBridge,Bridge}.lean`, `crates/wrela-spec/src/lean_emit.rs`, `cas_seed/{v3_proofs,v3_e2e_proofs,v4_v5_proofs}/**` | None |
| Wave 2 | `PR-2C` | `lean/targets/WrelaTargets/Domains/SecHw.lean`, `cas_seed/v4_sechw_uc_proofs/**` | None |
| Wave 2 | `PR-2D` | `tooling/wrela-intent/wrela_intent_solver.py`, `crates/wrela-gate/src/intent.rs`, `crates/wrela-cli/src/cmd_intent.rs`, `crates/wrela-cli/tests/v3_v4_cli_tests.rs` | None |
| Wave 2 | `PR-2E` | `specs/v4/{bft_payment_cluster,optics_pbr_cel}.wrela`, `crates/wrela-dst/src/cluster.rs`, `crates/wrela-dst/tests/**`, `verify.sh` (Pillar `v4-3` only) | None |
| Wave 3 | `PR-3` | `Cargo.toml`, `tcb/wrela-admit/**`, `crates/wrela-gate/` (delete), `tooling/{wrela-cli,wrela-policy,wrela-dst,wrela-obs}/**`, `crates/wrela-serve/Cargo.toml`, `crates/wrela-serve/src/*.rs` (mechanical imports only) | Single PR |
| Wave 4 | `PR-4A` | `Cargo.toml`, `tcb/wrela-admit/src/{main,lex_roundtrip,kernel_id}.rs`, `tooling/wrela-spec/**`, `crates/wrela-spec/` (delete), `tooling/*/Cargo.toml`, `crates/wrela-serve/Cargo.toml` | None |
| Wave 4 | `PR-4B` | `lean/core/WrelaCore/Constitution/{ExtendedSpec,SpecBridge}.lean` (ABI section), `tcb/wrela-admit/src/elf.rs`, `crates/wrela-serve/src/{lib,scrub}.rs`, `crates/wrela-serve/tests/**`, `cas_seed/v3_e2e_proofs/v3/sealed_auction_array/**` | None |
| Wave 5 | `PR-5A` | `Cargo.toml`, `runtime/wrela-serve-core/**`, `tooling/wrela-sidecars/**`, `crates/wrela-serve/` (delete), `tooling/wrela-obs/**`, `tooling/wrela-cli/{Cargo.toml,src/lib.rs}` | None |
| Wave 5 | `PR-5B` | `lean/core/WrelaCore/Grammar.lean`, `lean/core/WrelaCore.lean`, `cas_seed/stage2/gen_roundtrip.py`, `tcb/wrela-admit/src/{main,lex_roundtrip,cas}.rs` | None |
| Wave 6 | `PR-6` | `specs/**`, `cas_seed/**`, `verify.sh`, `docs/{ARCHITECTURE,V3_PLUS_ROADMAP,V3_V4_GRAMMAR_SPEC}.md`, `AGENTS.md` | Single PR |

---

## Wave 1 (2 parallel PRs off trunk)

### PR-0: Separate repo scripts from Wrela product tooling, fix `ensure_wrela_built`, and add boundary guardrails

- [ ] **Depends on:** `Sync-V4-E2E-Live-Admit` merged on `main`.
- [ ] **Audit bar:** standard 3-lane auditor swarm (adds scripts and relocates tooling with zero TCB behavior change).
- [ ] **Allowed files:** `verify.sh`, `scripts/{run_guarded.sh,check_tcb_boundaries.py,audit_tcb_defs.py,tcb_manifest.json,diff_rv64_qemu.py,verify_baremetal_qemu.py,run_ising_pbit.py}`, `tooling/wrela-intent/wrela_intent_solver.py`, `tools/` (delete), `crates/wrela-gate/src/intent.rs`, `crates/wrela-gate/tests/v3_gate_tests.rs`, `crates/wrela-cli/tests/v3_v4_cli_tests.rs`.
- [ ] **Data shape and module contract:** `scripts/check_tcb_boundaries.py` encodes every wave invariant in one declarative `PHASE_RULES` table (`--phase 0` through `--phase 5` plus `--strict`) checking `cargo metadata` crate edges, `lakefile.toml` libraries, Lean `import` statements, `build.rs` absence, and `kernel_id.rs` hashed LOC ceilings. `scripts/audit_tcb_defs.py` emits deterministic JSON listing every Lean `def`, `structure`, `inductive`, `abbrev`, and top-level `theorem` signature under Tier 0. `scripts/tcb_manifest.json` lists Tier 0A, Tier 0B, and Tier 1 paths that automatically trigger Lane D high-scrutiny TCB audits. `ensure_wrela_built` in `./verify.sh` checks source file timestamps against binary mtimes so stale binaries are never reused.
- [ ] **Internal fan-out:** single owner: file moves and boundary script creation are tightly coupled through `tools/` caller updates.
- [ ] **The one change it builds:** Move `tools/verify_all.sh` to root `./verify.sh` (fixing `ensure_wrela_built` immediately so every wave rebuilds fresh binaries), move repo-only scripts (`run_guarded.sh`, `diff_rv64_qemu.py`, `verify_baremetal_qemu.py`, `run_ising_pbit.py`) into `scripts/`, move user-facing `wrela_intent_solver.py` into `tooling/wrela-intent/`, update every internal caller, delete `tools/`, and add `scripts/check_tcb_boundaries.py`, `scripts/audit_tcb_defs.py`, and `scripts/tcb_manifest.json`.
- [ ] **Result you see:** `./verify.sh` sits at repo root as the single verification entrypoint and rebuilds whenever Rust source changes. Repo maintenance scripts live strictly in `scripts/`, product intent tooling lives in `tooling/wrela-intent/`, and `tools/` no longer exists.
- [ ] **Feature owner self-proof:**
  - Unit: `python3 scripts/check_tcb_boundaries.py --self-test` fails synthetic illegal edges (Tier 0 crate depending on Tier 2 crate, `WrelaCore` importing `WrelaTargets`, unexpected `build.rs`) with exit code 1, and `cargo test --workspace` passes with the new solver path.
  - Live: `python3 scripts/check_tcb_boundaries.py --phase 0 --json`, `python3 scripts/audit_tcb_defs.py --json`, and `./verify.sh --help` all exit 0, report `total_kernel_id_loc == 162305`, and `rg "tools/" verify.sh scripts/ crates/ tooling/` returns 0 live references.
  - Perf: combined wall time of `check_tcb_boundaries.py --phase 0` and `audit_tcb_defs.py` is under 3.0 s (baseline measured on trunk, expected under 1.0 s).
- [ ] **Independent auditor swarm:**
  - Lane A (Static and diff): verify zero edits outside `Allowed files`, `tools/` removed, `--self-test` rejects synthetic violations, and `cargo clippy --workspace --all-targets -- -D warnings` passes.
  - Lane B (Live): run `./verify.sh --help`, touch a Rust source file to confirm `ensure_wrela_built` triggers a rebuild, run `wrela probe` using `tooling/wrela-intent/wrela_intent_solver.py`, and confirm `audit_tcb_defs.py --json` covers all 31 hashed Lean files.
  - Lane C (Perf): run 3 timed samples of `check_tcb_boundaries.py --phase 0 && audit_tcb_defs.py` at the code-ready SHA and fail if median wall time exceeds 3.0 s.

### PR-1A: Split Lean into `WrelaCore`, `WrelaTargets`, and `WrelaCI`, rename `ExtendedSpec`, and delete duplicate ISA modules

- [ ] **Depends on:** `Sync-V4-E2E-Live-Admit` merged on `main` (parallel with `PR-0`).
- [ ] **Audit bar:** standard 3-lane auditor swarm (structural move, dead duplicate deletion, and symbol rename with theorem statements preserved).
- [ ] **Allowed files:** `lakefile.toml`, `Wrela.lean`, `Wrela/**`, `lean/**`, `cas_seed/{v3_proofs,v3_e2e_proofs,v4_v5_proofs,v4_sechw_uc_proofs,baremetal}/**`, `crates/wrela-spec/src/lean_emit.rs`, `crates/wrela-gate/src/comparator/mod.rs`.
- [ ] **Data shape and module contract:** `lakefile.toml` defines exactly three libraries (`WrelaCore` rooted at `lean/core/`, `WrelaTargets` rooted at `lean/targets/`, `WrelaCI` rooted at `lean/ci/`) plus the `rv64_diff_runner` executable. `ExtendedSpec.lean` takes an optional domain-builtin hook passed live by `lean_emit.rs` and `Challenge.lean` for `Physics` and `PopulationCrn` challenges so `WrelaCore` imports zero `WrelaTargets` or `WrelaCI` modules.
- [ ] **Internal fan-out:** blocking step moves `Wrela/` into `lean/{core,targets,ci}/`, deletes `Rv64Zbb.lean` and `Rv64V.lean`, extracts `Rv64WeakMem.lean`, and updates `lakefile.toml`. Then fan out 3 parallel helper workers on disjoint proof trees (`v3_proofs` plus `v3_e2e_proofs`, `v4_v5_proofs` plus `v4_sechw_uc_proofs`, and `baremetal` plus `lean_emit.rs` and `comparator/mod.rs`).
- [ ] **The one change it builds:** Split all 32 Lean modules into `WrelaCore`, `WrelaTargets`, and `WrelaCI`, delete duplicate `Rv64Zbb.lean` and `Rv64V.lean`, extract `stepWithARel` to `WrelaTargets/Isa/Rv64WeakMem.lean`, remove `import Wrela.Isa.Rv64` from `DataAndStreams.lean`, decouple `SpecBridge.lean` and `ExtendedSpec.lean` from `Vocab.Physics` and `PopulationCrn` with live hook callers updated in `lean_emit.rs` and `cas_seed/`, rename `V3Semantics.lean` to `ExtendedSpec.lean`, and drop `v2` and `v3` prefixes across `Defaults.lean`, `Lift.lean`, `SpecBridge.lean`, and `All.lean` (keeping real hardware names like RVV `v0..v31` and VirtIO v1 and v2 intact).
- [ ] **Result you see:** `lake build WrelaCore` builds only the 11 core Lean files (32,306 LOC total, roughly 5,000 LOC of definitions) with zero imports of `WrelaTargets` or `WrelaCI`, and both `Physics` and `PopulationCrn` proofs build live through the plugin hook.
- [ ] **Feature owner self-proof:**
  - Unit: `bash tools/run_guarded.sh lake build WrelaCore WrelaTargets WrelaCI rv64_diff_runner` exits 0, `#print axioms WrelaCI.All.wrela_all_sanity_check` prints only `{propext, Quot.sound, Classical.choice}`, and `cargo test --workspace` passes.
  - Live: `python3 tools/diff_rv64_qemu.py` reports 0 mismatches, live `Physics` and `PopulationCrn` proofs under `cas_seed/` elaborate cleanly via the new plugin hook, and editing a comment in `lean/targets/WrelaTargets/Isa/Quantum.lean` causes `lake build WrelaCore` to compile 0 files.
  - Perf: clean cold `lake build WrelaCore` is at least 2.0x faster than trunk cold `lake build Wrela.All` measured on the same machine.
- [ ] **Independent auditor swarm:**
  - Lane A (Static and diff): verify zero `sorry`, zero custom axioms, zero `native_decide`, zero `bv_decide`, zero imports from `WrelaCore` to `WrelaTargets` or `WrelaCI`, zero `Rv64` imports in `DataAndStreams.lean`, live callers exist for the plugin hook in `lean_emit.rs`, and zero edits outside `Allowed files`.
  - Lane B (Live): run `diff_rv64_qemu.py` live, run one `Physics` proof and one `PopulationCrn` proof live, touch `lean/targets/WrelaTargets/Isa/Quantum.lean`, and prove `lake build WrelaCore` compiles 0 files while `lake build WrelaTargets` rebuilds only the Quantum cone.
  - Lane C (Perf): wipe `.lake/build` on trunk (`lake build Wrela.All`) and on the code-ready SHA (`lake build WrelaCore`), report exact wall seconds and speedup ratio, and fail if under 2.0x.

---

## Wave 2 (5 parallel PRs after Wave 1 integration barrier)

### PR-2A: Cone-scoped `(core_kernel_id, target_cone_id)`, target `.olean` HMAC coverage, and eviction of `wrela-serve` and `tcb_policy` heuristics [HIGH-SCRUTINY]

- [ ] **Depends on:** `PR-0`, `PR-1A` (parallel with `PR-2B`, `PR-2C`, `PR-2D`, `PR-2E`).
- [ ] **Audit bar:** high-scrutiny 4-lane auditor swarm plus coordinator countersign (modifies `kernel_id.rs`, `.cas/` receipt schema, and `.olean` HMAC verification).
- [ ] **Allowed files:** `crates/wrela-gate/src/kernel_id.rs`, `crates/wrela-gate/src/cas/{mod,records}.rs`, `crates/wrela-gate/src/comparator/mod.rs`, `crates/wrela-gate/src/{tcb_policy,policy}.rs`, `crates/wrela-gate/tests/{kernel_id,cas}_tests.rs`.
- [ ] **Data shape and module contract:** Replace global `KernelId` with `CoreKernelId` (`wrela.kernel_id.v4`, hashing `lean/core/` plus Tier 0 Rust), `TargetConeId` (deterministic SHA-256 over sorted transitive `WrelaTargets` imports of `Challenge.lean`, empty digest for pure RV64IM proofs), and `RuntimeId` (hashing `crates/wrela-serve/src/`). Extend `OleanTarget` in `comparator/mod.rs` to key private `0700` HMAC-SHA256 manifests on `(core_kernel_id, target_cone_id)` and verify every transitive `WrelaTargets` `.olean`.
- [ ] **Internal fan-out:** single owner: `kernel_id.rs`, `cas/records.rs`, and `comparator/mod.rs` share the new digest types directly.
- [ ] **The one change it builds:** Bump domain tag to `wrela.kernel_id.v4`, replace blind `Wrela/` hashing with `(core_kernel_id, target_cone_id)`, extend the private `0700` HMAC-SHA256 `.olean` manifest to verify and purge every transitive `WrelaTargets` `.olean` in each receipt's cone, assign `crates/wrela-serve/src/` its separate `runtime_identity_digest()`, move promotion heuristics, MDL, and statistical gates out of `tcb_policy.rs` into non-TCB `policy.rs` (keeping only minimal `NicheKey` and `ArchiveReceiptRef` structs in `tcb_policy.rs`), and hash uncompressed export NDJSON for `ReceiptBody` digests.
- [ ] **Result you see:** Editing `Quantum.lean`, `crates/wrela-serve/src/telemetry.rs`, or `policy.rs` leaves `core_kernel_id` unchanged. Editing `Quantum.lean` invalidates only Quantum receipts, and flipping a byte in `Quantum.olean` fails HMAC verification.
- [ ] **Feature owner self-proof:**
  - Unit: `cargo test -p wrela-gate --test kernel_id_tests --test cas_tests` passes, covering: (1) `Quantum.lean`, `wrela-serve`, and `policy.rs` edits preserve `core_kernel_id`, (2) `Rv64.lean` edit changes `core_kernel_id`, (3) `WrelaTargets` edit invalidates only matching `target_cone_id` receipts, and (4) 1-byte flip in a cached `WrelaTargets` `.olean` triggers HMAC rejection and clean rebuild.
  - Live: admit `specs/search_argmin.wrela` into a temp `.cas/`, edit comments in `Quantum.lean` and `crates/wrela-serve/src/telemetry.rs`, and confirm `wrela run` executes from `.cas/` without re-admission.
  - Perf: hashed Lean LOC in `core_kernel_id` is at most 33,000 and `kernel_identity_digest()` runs under 50 ms.
- [ ] **Independent auditor swarm:**
  - Lane A (Static and diff): audit `kernel_id.rs`, `records.rs`, and `comparator/mod.rs` for zero symlink or `mtime` trust and zero unused legacy `KernelId` shims, run `python3 scripts/check_tcb_boundaries.py --phase 2`, and run `cargo test --workspace`.
  - Lane B (Live): run the comment-edit invariance test on `search_argmin.wrela` plus a live poisoned `Quantum.olean` attack and prove the gate purges and rebuilds the tampered `.olean`.
  - Lane C (Perf): time 10 runs of `wrela kernel-id --json` at base and code-ready SHA and fail if hashed Lean LOC exceeds 33,000 or median latency exceeds 50 ms.
  - Lane D (High-scrutiny TCB audit): fresh independent auditor inspects `kernel_id.rs`, `records.rs`, and `.olean` HMAC verification line by line for hash-coverage gaps, symlink bypasses, or unauthenticated target `.olean` reuse, then coordinator countersigns.

### PR-2B: Close `WrelaCore` soundness gaps and sync all `lean_emit.rs` and `cas_seed/` callers in one vertical slice [HIGH-SCRUTINY]

- [ ] **Depends on:** `PR-1A` (parallel with `PR-2A`, `PR-2C`, `PR-2D`, `PR-2E`).
- [ ] **Audit bar:** high-scrutiny 4-lane auditor swarm plus coordinator countersign (modifies core Lean definitions and constitutional theorem statements in `WrelaCore`).
- [ ] **Allowed files:** `lean/core/WrelaCore/Constitution/{ExtendedSpec,Lift,SpecBridge,Bridge}.lean`, `crates/wrela-spec/src/lean_emit.rs`, `cas_seed/{v3_proofs,v3_e2e_proofs,v4_v5_proofs}/**`.
- [ ] **Data shape and module contract:** `ExtendedSpec.lean` enforces `StructDecl.isLinear` and `Type.isLinear`, requires `x12 = 0` on effect-free streams, implements missing Core builtins or rejects unsupported builtins fail-closed, and adds `decodeBehaviorTlv` matching `encode_behavior_wire_tlv`. `Lift.secretFieldsObligation` and `SpecBridge.TotalCorrectConstantTime` universally quantify `(hwEnt, hwOpst)`. Every downstream emitter in `lean_emit.rs` and every affected seed proof in `cas_seed/` updates in-place (zero parallel `_v2` theorems).
- [ ] **Internal fan-out:** blocking step updates the 4 Lean files in `WrelaCore/Constitution` and `lean_emit.rs`. Then fan out 2 parallel helper workers if needed to sync `cas_seed/{v3_proofs,v3_e2e_proofs}/` and `cas_seed/v4_v5_proofs/`.
- [ ] **The one change it builds:** Close every residual soundness gap in `WrelaCore` so the Rust frontend carries zero soundness responsibility, and immediately sync `lean_emit.rs` plus every affected seed proof so zero proofs go stale across waves.
- [ ] **Result you see:** Every soundness obligation lives inside `WrelaCore` with zero `sorry`, only the three standard Lean axioms, and all live v3 and v4 E2E proof suites passing against the tightened definitions.
- [ ] **Feature owner self-proof:**
  - Unit: `bash scripts/run_guarded.sh lake build WrelaCore WrelaTargets WrelaCI` exits 0, `#print axioms WrelaCI.All.wrela_all_sanity_check` prints only `{propext, Quot.sound, Classical.choice}`, and `cargo test -p wrela-spec` passes.
  - Live: run the live v3 and v4 E2E proof suites (`cas_seed/v3_e2e_proofs/v3/gen_and_verify_v3_e2e.py` and the v4 suite) plus negative Lean witnesses proving linear-resource duplication and effect-free `x12 != 0` both fail.
  - Perf: `WrelaCore` audited definition LOC stays under 6,000 and `lake build WrelaCore` stays within 15 percent of `PR-1A` build time.
- [ ] **Independent auditor swarm:**
  - Lane A (Static and diff): diff `scripts/audit_tcb_defs.py --json` between base and code-ready SHA, audit every modified `def`, `structure`, `inductive`, and `theorem` for vacuity, confirm zero `_v2` parallel shims, confirm zero forbidden Lean keywords, and verify `WrelaCore` has zero `WrelaTargets` imports.
  - Lane B (Live): run the live v3 and v4 E2E proof suites and compile standalone negative Lean counterexamples in a scratch directory proving each tightened rule rejects cheats.
  - Lane C (Perf): compare `WrelaCore` definition LOC and cold build time against `PR-1A` baseline and fail if definition LOC exceeds 6,000 or build time regresses by more than 15 percent.
  - Lane D (High-scrutiny TCB audit): fresh independent auditor interrogates every modified `def`, `structure`, `inductive`, and `theorem` in `scripts/audit_tcb_defs.py` diffs for vacuity, hidden assumptions, or weakened postconditions, then coordinator countersigns.

### PR-2C: Harden `SecHw.dlogAttestScheme` with per-signature nonce commitments and sync `v4_sechw_uc_proofs` [HIGH-SCRUTINY]

- [ ] **Depends on:** `PR-1A` (parallel with `PR-2A`, `PR-2B`, `PR-2D`, `PR-2E`).
- [ ] **Audit bar:** high-scrutiny 4-lane auditor swarm plus coordinator countersign (modifies a Tier 0B cryptographic attestation definition in `WrelaTargets`).
- [ ] **Allowed files:** `lean/targets/WrelaTargets/Domains/SecHw.lean`, `cas_seed/v4_sechw_uc_proofs/**`.
- [ ] **Data shape and module contract:** `dlogAttestScheme.sign` takes a per-signature nonce commitment (replacing fixed `r = 1`) and pairs each signature with its commitment point so signing two distinct messages under fresh nonces reveals zero algebraic relation on `sk`. All `cas_seed/v4_sechw_uc_proofs/` callers migrate in the same PR.
- [ ] **Internal fan-out:** single owner: 1 Lean target file plus its matching seed proofs.
- [ ] **The one change it builds:** Replace fixed nonce `r = 1` in `SecHw.dlogAttestScheme.sign` with a per-signature nonce commitment, add a formal proof that a 1-query linear key-recovery attack fails to recover `sk`, and sync every affected proof in `cas_seed/v4_sechw_uc_proofs/`.
- [ ] **Result you see:** `SecHw` attestation proofs and `cas_seed/v4_sechw_uc_proofs/` build cleanly with zero `sorry` and reject the 1-query key-recovery attack.
- [ ] **Feature owner self-proof:**
  - Unit: `bash scripts/run_guarded.sh lake build WrelaTargets.Domains.SecHw WrelaCI` exits 0 and `#print axioms` prints only `{propext, Quot.sound, Classical.choice}`.
  - Live: run the `cas_seed/v4_sechw_uc_proofs/` verification script live and confirm `lake build WrelaCore` compiles 0 files after editing `SecHw.lean`.
  - Perf: `lake build WrelaTargets.Domains.SecHw` stays within 15 percent of `PR-1A` build time.
- [ ] **Independent auditor swarm:**
  - Lane A (Static and diff): audit the new `dlogAttestScheme` definition and theorems for vacuity and forbidden keywords, confirm zero edits outside `Allowed files`, and confirm `core_kernel_id` is untouched.
  - Lane B (Live): run `cas_seed/v4_sechw_uc_proofs/` live plus a negative Lean witness attempting the prior fixed-`r = 1` key recovery against the updated scheme and confirm it fails.
  - Lane C (Perf): measure `WrelaTargets.Domains.SecHw` build time against `PR-1A` baseline and fail if regression exceeds 15 percent.
  - Lane D (High-scrutiny TCB audit): fresh independent auditor scrutinizes the updated `dlogAttestScheme` nonce-commitment algebra and key-recovery impossibility proof for vacuity or nonce-reuse regressions, then coordinator countersigns.

### PR-2D: Wire `--certify-lean` in intent commands and downgrade remaining Z3-only `[PROVED]` badges

- [ ] **Depends on:** `PR-0` (parallel with `PR-2A`, `PR-2B`, `PR-2C`, `PR-2E`).
- [ ] **Audit bar:** standard 3-lane auditor swarm (Tier 2A developer tooling only, zero TCB change).
- [ ] **Allowed files:** `tooling/wrela-intent/wrela_intent_solver.py`, `crates/wrela-gate/src/intent.rs`, `crates/wrela-cli/src/cmd_intent.rs`, `crates/wrela-cli/tests/v3_v4_cli_tests.rs`.
- [ ] **Data shape and module contract:** `IntentOptions` carries `certify_lean: bool`, forwarded by `wrela probe`, `wrela imply`, and `wrela lint-spec` to `wrela_intent_solver.py --certify-lean`. Every solver path without real `bwrap` plus Lean 4 elaboration emits `[SMT-UNSAT-CORE]` or `[BOUNDED-SMT]`, never `[PROVED]`.
- [ ] **Internal fan-out:** single owner: Python solver plus thin Rust CLI flag pass-through.
- [ ] **The one change it builds:** Expose `--certify-lean` on `wrela probe`, `imply`, and `lint-spec`, and downgrade the 5 remaining Z3-only `[PROVED]` badge emissions in `tooling/wrela-intent/wrela_intent_solver.py`.
- [ ] **Result you see:** Uncertified Z3 queries never emit `[PROVED]`. Passing `--certify-lean` invokes `bwrap` plus Lean 4 before awarding `[PROVED]`.
- [ ] **Feature owner self-proof:**
  - Unit: `python3 tooling/wrela-intent/wrela_intent_solver.py --self-test` and `cargo test -p wrela-cli --test v3_v4_cli_tests` pass.
  - Live: run `wrela probe specs/search_argmin.wrela --json` (confirm 0 `[PROVED]` badges without `--certify-lean`) and `wrela probe specs/search_argmin.wrela --certify-lean --json` (confirm real `bwrap` plus Lean invocation before `[PROVED]`).
  - Perf: default `wrela probe` without `--certify-lean` stays within 10 percent of trunk latency.
- [ ] **Independent auditor swarm:**
  - Lane A (Static and diff): grep `wrela_intent_solver.py` for every `"[PROVED]"` literal and verify every single one is gated on real Lean certification, and verify zero edits outside `Allowed files`.
  - Lane B (Live): run `wrela probe`, `wrela imply`, and `wrela lint-spec` both with and without `--certify-lean` on live specs and confirm badge honesty.
  - Lane C (Perf): time 5 runs of `wrela probe specs/search_argmin.wrela --json` at base and code-ready SHA and fail if latency regresses by more than 10 percent.

### PR-2E: Fix v4 spec tautologies and wire live `.cas/` RV64 Cluster DST into `./verify.sh` Pillar `v4-3`

- [ ] **Depends on:** `PR-0` (parallel with `PR-2A`, `PR-2B`, `PR-2C`, `PR-2D`).
- [ ] **Audit bar:** standard 3-lane auditor swarm (Tier 2A DST, reference specs, and Tier 2B Pillar `v4-3` wiring, zero TCB change).
- [ ] **Allowed files:** `specs/v4/{bft_payment_cluster,optics_pbr_cel}.wrela`, `crates/wrela-dst/src/cluster.rs`, `crates/wrela-dst/tests/**`, `verify.sh` (Pillar `v4-3` only).
- [ ] **Data shape and module contract:** `wrela dst --cluster` accepts `--require-verified-binary` (failing closed if no `.cas/` RV64 binary is supplied instead of falling back to `BftPaymentLedger`), executes the verified RV64 binary per honest node (reusing a persistent QEMU worker pool if needed for 1,000-tick wall-time budgets), and reports exact `binary_executions > 0`. `./verify.sh` Pillar `v4-3` invokes `wrela dst --cluster --require-verified-binary --spec ... --cas ...` and asserts `binary_executions > 0`.
- [ ] **Internal fan-out:** single owner: 2 spec files, 1 Rust module plus tests, and Pillar `v4-3` in `verify.sh`.
- [ ] **The one change it builds:** Replace the remaining vacuous tautologies in `specs/v4/bft_payment_cluster.wrela` and `specs/v4/optics_pbr_cel.wrela`, enforce fail-closed live `.cas/` RV64 binary execution in `crates/wrela-dst/src/cluster.rs`, and wire `./verify.sh` Pillar `v4-3` directly to it so live Cluster DST runs on every verification pass starting in Wave 2.
- [ ] **Result you see:** `./verify.sh --pillar v4-3` runs 1,000-tick linearizable and causal BFT Cluster DST on real `.cas/` RV64 binaries with `binary_executions > 0` and zero mock fallback, and both v4 specs pass `wrela check` with non-vacuous postconditions.
- [ ] **Feature owner self-proof:**
  - Unit: `cargo test -p wrela-dst` and `cargo clippy -p wrela-dst --all-targets -- -D warnings` pass, including tests verifying `--require-verified-binary` rejects mock fallback and produces deterministic `trace_digest` with `binary_executions > 0`.
  - Live: run `./verify.sh --pillar v4-3` end-to-end and verify `binary_executions > 0`, `safety_violations == 0`, and identical `trace_digest` across repeated seeds.
  - Perf: `./verify.sh --pillar v4-3` wall time stays under 60 s.
- [ ] **Independent auditor swarm:**
  - Lane A (Static and diff): verify zero edits outside `Allowed files`, inspect both `.wrela` diffs to confirm tautologies are replaced by non-trivial invariants, and verify `verify.sh` Pillar `v4-3` passes `--require-verified-binary`.
  - Lane B (Live): run `./verify.sh --pillar v4-3` live, run `wrela check` on both edited specs, and inject a deliberately faulty binary into Cluster DST to confirm `safety_violations > 0` is detected.
  - Lane C (Perf): time 2 runs of `./verify.sh --pillar v4-3` at the code-ready SHA and fail if wall time exceeds 60 s.

---

## Wave 3 (consolidation PR after Wave 2 integration barrier)

### PR-3: Extract standalone Tier 0 `tcb/wrela-admit` binary and organize Tier 2A product crates under `tooling/` [HIGH-SCRUTINY]

- [ ] **Depends on:** `PR-2A`, `PR-2B`, `PR-2C`, `PR-2D`, `PR-2E` (Wave 2 integration barrier green).
- [ ] **Audit bar:** high-scrutiny 4-lane auditor swarm plus coordinator countersign (creates Tier 0 binary boundary, installs `bwrap --seccomp 0`, and hardens CLI spawn).
- [ ] **Allowed files:** `Cargo.toml`, `tcb/wrela-admit/**`, `crates/wrela-gate/` (delete), `tooling/{wrela-cli,wrela-policy,wrela-dst,wrela-obs}/**`, `crates/wrela-serve/Cargo.toml`, `crates/wrela-serve/src/*.rs` (mechanical `wrela_gate::` import updates only).
- [ ] **Data shape and module contract:**
  - `tcb/wrela-admit/` is a zero-dependency `#![forbid(unsafe_code)]` crate. `src/lib.rs` exports only read-only `pub mod cas; pub mod elf; pub mod json; pub mod kernel_id; pub mod sha256;`. `src/main.rs` keeps `mod comparator; mod challenge;` strictly private so Tier 2 crates can only admit, refute, or lift by executing the `wrela-admit` binary.
  - `tcb/wrela-admit/src/elf.rs` builds a Linux `seccomp-bpf` `Vec<u8>` in pure safe Rust attached as `Command::stdin(Stdio::from(file))` (FD 0, unused by `qemu-riscv64`) passed to `bwrap --seccomp 0`.
  - `tooling/wrela-policy/` owns `policy`, `procgen`, `intent`, `scratch`, and `zstd_codec` (`tcb_policy.rs` is deleted).
  - `tooling/wrela-cli/` resolves `wrela-admit` strictly adjacent to `std::env::current_exe()` (canonicalized regular non-symlink file in the same directory, never via `PATH`) and spawns it with `.env_clear()` (forwarding only an explicit allowlist of required variables).
- [ ] **Internal fan-out:** blocking step creates `tcb/wrela-admit/` plus root `Cargo.toml` workspace layout. Then fan out 3 parallel helper workers on disjoint crates (`tooling/wrela-policy/`, `tooling/wrela-cli/` with `cmd_lifecycle.rs` and `EvalSuite::Core` and `Full` renames, and `tooling/{wrela-dst,wrela-obs}/` dropping singular replay fallback plus mechanical `crates/wrela-serve/` import updates).
- [ ] **The one change it builds:** Split monolithic `crates/wrela-gate/` into Tier 0A `tcb/wrela-admit/` and Tier 2A `tooling/wrela-policy/`, move `wrela-cli`, `wrela-dst`, and `wrela-obs` under `tooling/`, install zero-`unsafe` `bwrap --seccomp 0`, harden `wrela-cli` to `wrela-admit` process invocation, delete `crates/wrela-gate/`, `tcb_policy.rs`, and dead `ensure_base_cone_cache`, and remove `wrela-cli` from `core_kernel_id`.
- [ ] **Result you see:** `cargo metadata` proves `wrela-admit` depends on zero third-party crates and zero Tier 1 or Tier 2 crates. `core_kernel_id` drops all 6,542 LOC of `wrela-cli` and roughly 10,000 LOC of non-admission gate code.
- [ ] **Feature owner self-proof:**
  - Unit: `cargo test --workspace`, `cargo clippy --workspace --all-targets -- -D warnings`, and `python3 scripts/check_tcb_boundaries.py --phase 3` pass, including a CLI test confirming a decoy `wrela-admit` earlier on `PATH` is ignored.
  - Live: run `wrela-admit --spec specs/search_argmin.wrela ...` directly on a clean `.cas/` (all 6 sandboxed kernels pass), then run the JOP `STUB_ECALL` exploit fixture under `bwrap --seccomp 0` (terminates with `SIGSYS` or `SIGILL`, writes 0 files).
  - Perf: 5-run timed `wrela admit` on `specs/search_argmin.wrela` stays within 10 percent of trunk baseline (10.43 s, fail above 11.5 s) and `tcb/wrela-admit/src/` stays at or under 6,000 LOC.
- [ ] **Independent auditor swarm:**
  - Lane A (Static and diff): verify `tcb/wrela-admit/` has `#![forbid(unsafe_code)]`, zero `[dependencies]`, zero `build.rs`, private `comparator`, `current_exe()` plus `.env_clear()` spawn, `crates/wrela-gate/` deleted, `python3 scripts/check_tcb_boundaries.py --phase 3` exits 0, and `cargo test --workspace` passes.
  - Lane B (Live): place a malicious decoy `wrela-admit` first on `PATH`, run `wrela admit`, confirm the adjacent binary executes instead, and execute the live JOP `STUB_ECALL` exploit under `bwrap --seccomp 0` proving syscall death with 0 side effects.
  - Lane C (Perf): run 5 timed admissions of `specs/search_argmin.wrela` and measure `wc -l tcb/wrela-admit/src/**/*.rs`. Fail if LOC exceeds 6,000 or median admit latency exceeds 11.5 s.
  - Lane D (High-scrutiny TCB audit): fresh independent auditor audits every file in `tcb/wrela-admit/` plus the `bwrap --seccomp 0` BPF filter and `current_exe()` spawn code for sandbox escapes, env leakage, or bypass paths, then coordinator countersigns.

---

## Wave 4 (2 parallel vertical PRs after Wave 3 integration barrier)

### PR-4A: Evict `wrela-spec` (40,439 LOC) into `tooling/wrela-spec/` behind automatic `lex_roundtrip.rs` verification [HIGH-SCRUTINY]

- [ ] **Depends on:** `PR-3` (parallel with `PR-4B`).
- [ ] **Audit bar:** high-scrutiny 4-lane auditor swarm plus coordinator countersign (removes 40,439 LOC of `wrela-spec` from `core_kernel_id` and adds Tier 0A `lex_roundtrip.rs`).
- [ ] **Allowed files:** `Cargo.toml`, `tcb/wrela-admit/src/{main,lex_roundtrip,kernel_id}.rs`, `tooling/wrela-spec/**`, `crates/wrela-spec/` (delete), `tooling/*/Cargo.toml`, `crates/wrela-serve/Cargo.toml`.
- [ ] **Data shape and module contract:** Private module `tcb/wrela-admit/src/lex_roundtrip.rs` (550 to 750 LOC) takes raw `.wrela` source bytes, resolved `vocab` source bytes, `ExtendedSpec` TLV (`encode_behavior_wire_tlv`), and `DeploySpec` TLV (`encode_deploy_wire`), returning `Result<VerifiedSpecDigest, RoundtripError>` before 6-kernel verification runs. `BehaviorId` hashes expanded `ExtendedSpec` TLV only (excluding `DeploySpec`).
- [ ] **Internal fan-out:** single owner: `lex_roundtrip.rs` directly consumes the canonical TLV emitted by `tooling/wrela-spec/`.
- [ ] **The one change it builds:** Move `crates/wrela-spec/` to Tier 2A `tooling/wrela-spec/`, apply its domain renames (`checker/extended.rs`, `ExtendedSpecMeta`, `LoweredExtendedSpec`), remove all 40,439 LOC from `core_kernel_id`, and add automatic lex and grammar round-trip verification in `tcb/wrela-admit/src/lex_roundtrip.rs`. On every admission, `lex_roundtrip.rs` automatically: (a) lexes raw `.wrela` bytes (rejecting non-ASCII code bytes and float literals, stripping comments and whitespace), (b) unprints both `ExtendedSpec` and `DeploySpec` TLV back into canonical token streams and verifies token-stream equality against the full source while excluding `DeploySpec` from `BehaviorId`, (c) normalizes optional or redundant parentheses via canonical operator-precedence bracketing so valid expressions like `(x + 1)` pass while any precedence mutation fails closed, and (d) round-trips each imported `vocab` block individually before deterministic expansion (inline, sibling `vocab_*.wrela`, and built-in standard vocabularies), rejecting unresolved or cyclic imports fail-closed and forbidding any `.cas/` reads during vocab resolution.
- [ ] **Result you see:** `core_kernel_id` no longer hashes `wrela-spec`. Every admission automatically rejects any mismatch between raw `.wrela` source tokens and the `ExtendedSpec` plus `DeploySpec` TLV handed to the 6 kernels.
- [ ] **Feature owner self-proof:**
  - Unit: `cargo test --workspace` and `python3 scripts/check_tcb_boundaries.py --phase 4` pass, including negative and edge-case tests verifying: (1) mutating `<` to `<=`, dropping a clause, flipping precedence, mutating a `deploy` field, injecting a float literal, or zeroing an initializer fails `lex_roundtrip.rs` before Lean runs, (2) optional parentheses like `(x + 1)` pass normalization, and (3) editing a `vocab_*.wrela` changes `BehaviorId` while unresolved `use vocab` fails closed with zero `.cas/` access.
  - Live: run `tooling/wrela-spec` to emit TLV for `specs/search_argmin.wrela` and `specs/v3/bytes_filter.wrela`, verify live 6-kernel admission via `wrela-admit`, feed a tampered TLV flipping one operator (must reject immediately), and edit `tooling/wrela-spec/src/parser.rs` (confirm `core_kernel_id` is unchanged).
  - Perf: `lex_roundtrip.rs` is at most 900 LOC and total Tier 0A Rust LOC in `core_kernel_id` is at most 5,000.
- [ ] **Independent auditor swarm:**
  - Lane A (Static and diff): audit every line of `lex_roundtrip.rs` for bypassable token comparisons, verify `wrela-spec` is absent from `kernel_id.rs` and `crates/wrela-spec/` is deleted, confirm `python3 scripts/check_tcb_boundaries.py --phase 4` exits 0, and verify zero edits outside `Allowed files`.
  - Lane B (Live): run all 41 repo `.wrela` specs through `lex_roundtrip.rs` (0 false positives), inject 5 adversarial TLV mutations (operator flip, precedence shift, dropped clause, `deploy` tamper, float injection), and prove all 5 fail before Lean starts.
  - Lane C (Perf): verify `lex_roundtrip.rs` LOC (at most 900), Tier 0A Rust LOC (at most 5,000), and measure 10-run round-trip latency on `specs/v3/bytes_filter.wrela` (baseline recorded for `PR-5B`).
  - Lane D (High-scrutiny TCB audit): fresh independent auditor scrutinizes `lex_roundtrip.rs` line by line for precedence ambiguity, `deploy` smuggling, float literal bypasses, or `.cas/` vocab leakage, then coordinator countersigns.

### PR-4B: End-to-end ABI-enforced `PUBLIC_OUT_BASE` and `SECRET_STATE_BASE` split (Lean, `elf.rs`, `wrela-serve`, and `scrub.rs` 40x shrink) [HIGH-SCRUTINY]

- [ ] **Depends on:** `PR-3` (parallel with `PR-4A`).
- [ ] **Audit bar:** high-scrutiny 4-lane auditor swarm plus coordinator countersign (defines disjoint ABI memory regions in `WrelaCore`, aligns `elf.rs`, and replaces `scrub.rs` with opaque secret-region isolation).
- [ ] **Allowed files:** `lean/core/WrelaCore/Constitution/{ExtendedSpec,SpecBridge}.lean` (ABI section), `tcb/wrela-admit/src/elf.rs`, `crates/wrela-serve/src/{lib,scrub}.rs`, `crates/wrela-serve/tests/**`, `cas_seed/v3_e2e_proofs/v3/sealed_auction_array/**`.
- [ ] **Data shape and module contract:** `ExtendedSpec.lean` and `SpecBridge.lean` define disjoint `PUBLIC_OUT_BASE` (proved secret-free modulo explicit `declassify` by `DeclassifyingNI`) and `SECRET_STATE_BASE` (opaque persisted secret region). `tcb/wrela-admit/src/elf.rs` aligns `V3_RAM_END`, `V3_INIT_SP`, `V3_ENTROPY_BASE`, `V3_BYTES_OUT_BASE`, `PUBLIC_OUT_BASE`, `SECRET_STATE_BASE`, and `x18` identically. `ServeRunRegions` in `crates/wrela-serve/` maps `public_out: PublicOutSlice` to `PUBLIC_OUT_BASE` and `secret_state: OpaqueSecretBlob` to `0600` `SECRET_STATE_BASE` disk files, never formatting `OpaqueSecretBlob` into TCP, JSON, or logs.
- [ ] **Internal fan-out:** single owner: one vertical slice tying Lean ABI constants, `elf.rs`, `wrela-serve`, and `sealed_auction_array` together with zero intermediate unwired state.
- [ ] **The one change it builds:** Land the complete `PUBLIC_OUT_BASE` and `SECRET_STATE_BASE` split across Lean, `tcb/wrela-admit/src/elf.rs`, `crates/wrela-serve/`, and the secret-bearing `sealed_auction_array` proof in one atomic vertical PR, delete the 1,999 LOC AST and regex JSON scrubber in `scrub.rs` (replacing it with a roughly 50 LOC opaque-secret-region guard), and fix `EventOutcome::to_json()` so secret words cannot leak over TCP or `--events --json`.
- [ ] **Result you see:** `wrela-serve` executes extended RV64 binaries natively, never parses `.wrela` files or regex-scrubs JSON at runtime, and keeps secret words strictly inside `0600` `SECRET_STATE_BASE` storage.
- [ ] **Feature owner self-proof:**
  - Unit: `bash scripts/run_guarded.sh lake build WrelaCore` and `cargo test -p wrela-serve -p wrela-admit` pass, including tests proving `EventOutcome::to_json()` never emits secret words and `elf.rs` matches `ExtendedSpec.lean` register-for-register on extended `Bytes` and `entropy` binaries.
  - Live: admit `sealed_auction_array` through 6 kernels, run `wrela serve` over loopback TCP with `--telemetry-dir` and `--out-log`, send bids carrying canary `0x5EC7_E700_CAFE_BABE`, and verify 0 occurrences outside the `0600` `SECRET_STATE_BASE` file.
  - Perf: `scrub.rs` is at most 150 LOC (down from 1,999 LOC) and 100-event batch latency stays within 10 percent of trunk.
- [ ] **Independent auditor swarm:**
  - Lane A (Static and diff): audit `ExtendedSpec.lean`, `SpecBridge.lean`, `elf.rs`, `lib.rs`, and `scrub.rs` together to confirm exact address agreement between Lean and Rust, zero forbidden Lean keywords, zero paths serializing `OpaqueSecretBlob`, and zero edits outside `Allowed files`.
  - Lane B (Live): admit `sealed_auction_array` fresh into a temp `.cas/`, run a live loopback TCP auction session with fresh secret canary `0xDEAD_BEEF_5EC7_1234`, inspect every file under `--telemetry-dir`, `--out-log`, and raw TCP wire captures, and verify 0 canary bytes outside the `0600` secret file.
  - Lane C (Perf): verify `wc -l crates/wrela-serve/src/scrub.rs` is at most 150 and time a 100-event batch against trunk baseline (fail if regression exceeds 10 percent).
  - Lane D (High-scrutiny TCB audit): fresh independent auditor verifies exact address and register agreement across `ExtendedSpec.lean`, `SpecBridge.lean`, `elf.rs`, and `wrela-serve`, and checks every output channel for undeclassified secret flow, then coordinator countersigns.

---

## Wave 5 (2 parallel vertical PRs after Wave 4 integration barrier)

### PR-5A: Shrink `wrela-serve` to a 1,200 LOC Tier 1 micro-runner with OS-isolated Tier 2A sidecars

- [ ] **Depends on:** `PR-4A`, `PR-4B` (parallel with `PR-5B`).
- [ ] **Audit bar:** standard 3-lane auditor swarm (preserves `PR-4B` durability and secrecy semantics while isolating telemetry, shadows, and adapters into OS processes).
- [ ] **Allowed files:** `Cargo.toml`, `runtime/wrela-serve-core/**`, `tooling/wrela-sidecars/**`, `crates/wrela-serve/` (delete), `tooling/wrela-obs/**`, `tooling/wrela-cli/{Cargo.toml,src/lib.rs}`.
- [ ] **Data shape and module contract:** `runtime/wrela-serve-core/` is a standalone zero-dependency `#![forbid(unsafe_code)]` Tier 1 micro-runner (1,000 to 1,400 LOC, bound solely to `runtime_id`) with four responsibilities: `.cas/` receipt verification, framed TCP event loop, sandboxed RV64 invocation, and `outbox.wal` plus capability allowlist dispatch. It publishes public `PUBLIC_OUT_BASE` frames over non-blocking unidirectional pipes or loopback sockets (`SidecarSink::try_emit`, drop-on-full, never blocking the request path) to three unprivileged Tier 2A daemons in `tooling/wrela-sidecars/`: `wrela-telemetryd`, `wrela-shadowd`, and `wrela-adapterd`.
- [ ] **Internal fan-out:** blocking step defines the `SidecarFrame` wire format and `runtime/wrela-serve-core/` skeleton. Then fan out 3 parallel helper workers for `wrela-telemetryd`, `wrela-shadowd`, and `wrela-adapterd` plus `tooling/wrela-obs/` consumer updates.
- [ ] **The one change it builds:** Extract `telemetry.rs` (2,303 LOC), `shadow.rs` (1,521 LOC), `topology.rs` (694 LOC), and `adapters.rs` (1,080 LOC) into separate OS-isolated Tier 2A sidecar binaries, trim `runtime/wrela-serve-core/` to roughly 1,200 LOC, migrate all `wrela-cli` and `wrela-obs` callers, delete `crates/wrela-serve/`, and bind `runtime_id` strictly to `runtime/wrela-serve-core/`.
- [ ] **Result you see:** Killing or freezing any sidecar process has zero effect on primary transaction latency, durability, or capability isolation.
- [ ] **Feature owner self-proof:**
  - Unit: `cargo test --workspace`, `cargo clippy --workspace --all-targets -- -D warnings`, and `python3 scripts/check_tcb_boundaries.py --phase 5` pass, proving `wrela-serve-core` has zero dependency on `wrela-sidecars`, `wrela-obs`, `wrela-dst`, `wrela-spec`, or `wrela-cli`.
  - Live: start `wrela-serve-core` with `wrela-shadowd` and `wrela-telemetryd`, send `SIGSTOP` to `wrela-shadowd` and `SIGKILL` to `wrela-telemetryd`, submit 50 live TCP transactions, `SIGKILL` `wrela-serve-core` mid-outbox, restart it, and verify all 50 transactions commit with 0 lost outbox effects.
  - Perf: `runtime/wrela-serve-core/src/` is at most 1,500 LOC (down from 11,778 LOC) and p99 primary latency degrades by at most 15 percent while `wrela-shadowd` is stopped via `SIGSTOP`.
- [ ] **Independent auditor swarm:**
  - Lane A (Static and diff): verify `runtime/wrela-serve-core/` has `#![forbid(unsafe_code)]`, zero third-party crates, zero Tier 2 dependencies, `crates/wrela-serve/` is deleted, and `outbox.wal` plus directory `fsync` precede every outbound dispatch, and confirm zero edits outside `Allowed files`.
  - Lane B (Live): run the live `SIGSTOP` plus `SIGKILL` chaos and crash-recovery scenario independently and confirm zero lost effects and zero secret bytes in sidecar pipes.
  - Lane C (Perf): verify `wc -l runtime/wrela-serve-core/src/*.rs` is at most 1,500 and measure p99 latency over 50 TCP events with vs without `SIGSTOP` on `wrela-shadowd` (fail if degradation exceeds 15 percent).

### PR-5B: Verify RV64IM `wrela_roundtrip.bin` in `.cas/heads/roundtrip` and retire Rust lexing and unprinting from Tier 0 [HIGH-SCRUTINY]

- [ ] **Depends on:** `PR-4A` (parallel with `PR-5A`).
- [ ] **Audit bar:** high-scrutiny 4-lane auditor swarm plus coordinator countersign (adds `WrelaCore.Grammar`, admits `wrela_roundtrip.bin` into `.cas/heads/roundtrip`, and deletes Rust `lex_roundtrip.rs` from Tier 0).
- [ ] **Allowed files:** `lean/core/WrelaCore/Grammar.lean`, `lean/core/WrelaCore.lean`, `cas_seed/stage2/gen_roundtrip.py`, `tcb/wrela-admit/src/{main,lex_roundtrip,cas}.rs`.
- [ ] **Data shape and module contract:** `lean/core/WrelaCore/Grammar.lean` (500 to 700 LOC) defines `WrelaLex(bytes, tokens)` (printable ASCII, comment stripping, zero float literals), `WrelaUnprint(tlv, tokens)` (covering both `ExtendedSpec` and `DeploySpec` TLV plus canonical grouping normalization), and `WrelaRoundtrip(source_bytes, tlv_bytes)` with proved unambiguous lexing and injective unprinting. `tcb/wrela-admit` certifies every `(source_bytes, tlv_bytes)` pair by executing 6-kernel-verified `.cas/heads/roundtrip` (`wrela_roundtrip.bin`) inside sandboxed `qemu-riscv64` (`bwrap --seccomp 0`).
- [ ] **Internal fan-out:** blocking step defines and builds `lean/core/WrelaCore/Grammar.lean`. Then fan out 2 parallel helper workers: Worker 1 builds `cas_seed/stage2/gen_roundtrip.py`, its RV64IM proof, and adversarial cheats, and Worker 2 wires `tcb/wrela-admit/src/{main,cas}.rs` to invoke `.cas/heads/roundtrip` and deletes `tcb/wrela-admit/src/lex_roundtrip.rs`.
- [ ] **The one change it builds:** Instead of proving a 3,000 to 8,000 word RV64IM LL(2) parser, verify the 5 to 10x smaller RV64IM lexer, TLV unprinter, and token-equality checker (`wrela_roundtrip.bin`) in `.cas/heads/roundtrip`, giving the identical soundness guarantee while retiring 100 percent of Rust lexing, parsing, and unprinting from Tier 0.
- [ ] **Result you see:** Zero Rust lexer, parser, or unprinter code remains in Tier 0. Untrusted `tooling/wrela-spec` emits TLV, and 6-kernel-verified `wrela_roundtrip.bin` certifies it inside `bwrap --seccomp 0`.
- [ ] **Feature owner self-proof:**
  - Unit: `bash scripts/run_guarded.sh lake build WrelaCore`, `cargo test --workspace`, and `python3 scripts/check_tcb_boundaries.py --phase 5` pass, and all 41 repo `.wrela` specs pass `WrelaRoundtrip`.
  - Live: admit `wrela_roundtrip.bin` with all 6 kernels into a clean `.cas/`, certify `specs/search_argmin.wrela`, `specs/v3/bytes_filter.wrela`, and `specs/v4/rle_codec.wrela` via `wrela-admit`, and confirm three adversarial failures: (1) tampered TLV swapping `<` to `<=` fails at runtime, (2) cheated binary accepting float `3.14` fails 6-kernel admission, and (3) cheated binary ignoring `deploy` tokens fails 6-kernel admission.
  - Perf: `wrela_roundtrip.bin` certifies `specs/v3/bytes_filter.wrela` in at most 200 ms per spec under sandboxed `qemu-riscv64` (10-run average) and total Tier 0A Rust LOC is at most 3,000.
- [ ] **Independent auditor swarm:**
  - Lane A (Static and diff): audit `WrelaCore/Grammar.lean` for vacuity and forbidden axioms, confirm `tcb/wrela-admit/src/lex_roundtrip.rs` is completely deleted, verify zero edits outside `Allowed files`, and verify `core_kernel_id` Lean definition LOC plus Rust LOC totals.
  - Lane B (Live): build `wrela_roundtrip.bin` fresh in a clean `.cas/`, certify all 41 repo `.wrela` specs, and run all 3 adversarial cheat tests live proving fail-closed rejection.
  - Lane C (Perf): measure 10-run average certification time on `specs/v3/bytes_filter.wrela`, record RV64IM word count and `IN_BASE` usage, and verify Tier 0A Rust LOC is at most 3,000 (fail above 200 ms or 3,000 LOC).
  - Lane D (High-scrutiny TCB audit): fresh independent auditor scrutinizes `lean/core/WrelaCore/Grammar.lean` (`WrelaLex`, `WrelaUnprint`, `WrelaRoundtrip`) and `tcb/wrela-admit` invocation of `.cas/heads/roundtrip` for vacuity, token-stream ambiguity, or fallback paths, then coordinator countersigns.

---

## Wave 6 (final integration PR after Wave 5 integration barrier)

### PR-6: Reorganize `specs/` and `cas_seed/` into domain folders, wire `./verify.sh --suite all`, and update docs

- [ ] **Depends on:** `PR-5A`, `PR-5B` (Wave 5 integration barrier green).
- [ ] **Audit bar:** standard 3-lane auditor swarm (Tier 2A and Tier 2B verification, layout, and docs integration with zero Tier 0 or Tier 1 logic changes).
- [ ] **Allowed files:** `specs/**`, `cas_seed/**`, `verify.sh`, `docs/{ARCHITECTURE,V3_PLUS_ROADMAP,V3_V4_GRAMMAR_SPEC}.md`, `AGENTS.md`.
- [ ] **Data shape and module contract:** `specs/` splits into `algorithms/`, `machines/`, `streams/`, `targets/`, and `vocabs/`. `cas_seed/` replaces version-numbered directories (`compiler_v1`, `v3_isa`, `v3_e2e_proofs`, `v3_proofs`, `v4_v5_proofs`, `v4_sechw_uc_proofs`, `cheats/v*`) with domain names. `./verify.sh` exposes domain-named `--suite` targets (`core`, `extended`, `targets`, `stage2`, `roundtrip`, `cluster`, `runtime`, `all`) running every proof suite via real `wrela-admit` plus mandatory `python3 scripts/check_tcb_boundaries.py --strict`.
- [ ] **Internal fan-out:** blocking step moves `specs/` and `cas_seed/` into domain folders. Then fan out 3 parallel helper workers for (1) syncing proof paths inside `cas_seed/`, (2) wiring `./verify.sh --suite` targets (live `wrela-admit` E2E, `wrela_roundtrip.bin`, live RV64 Cluster DST, `--strict` check), and (3) updating `docs/` and `AGENTS.md`.
- [ ] **The one change it builds:** Land the final domain directory layout for `specs/` and `cas_seed/`, re-verify every E2E proof suite against `ExtendedSpec.lean` and real `wrela-admit`, wire `./verify.sh --suite all` with zero standalone admission bypasses, update architecture docs and `AGENTS.md`, and prune stale worktrees and branches.
- [ ] **Result you see:** `./verify.sh --suite all --jobs 3` executes every suite end-to-end against real `wrela-admit`, `wrela_roundtrip.bin`, `wrela-serve-core`, live RV64 Cluster DST, and `scripts/check_tcb_boundaries.py --strict` with zero failures.
- [ ] **Feature owner self-proof:**
  - Unit: `cargo test --workspace`, `cargo clippy --workspace --all-targets -- -D warnings`, `python3 tooling/wrela-intent/wrela_intent_solver.py --self-test`, and `python3 scripts/check_tcb_boundaries.py --strict` all exit 0.
  - Live: `./verify.sh --suite all --jobs 3` passes every suite with all 6 sandboxed kernels on real `.cas/` receipts, Cluster DST reports `binary_executions > 0`, and `wrela_roundtrip.bin` suite passes including cheats.
  - Perf: cold core suite completes in at most 300 s (baseline 263 s) and peak RSS stays at or under 10 GiB (baseline 6.66 GiB).
- [ ] **Independent auditor swarm:**
  - Lane A (Static and diff): verify zero edits to `lean/core/`, `lean/targets/`, `tcb/wrela-admit/`, or `runtime/wrela-serve-core/`, confirm `scripts/check_tcb_boundaries.py --strict` exits 0, and verify zero broken file links in `docs/` and `AGENTS.md`.
  - Lane B (Live): run `./verify.sh --suite all --jobs 3` from a clean build and confirm zero mock fallbacks in any suite claiming verified binary execution.
  - Lane C (Perf): record `./verify.sh` wall-clock timings and `peak_ram_kb` across all suites and fail if cold core exceeds 300 s or peak RSS exceeds 10 GiB.

## What stays unproven until execution

- Exact cold build speedup of `WrelaCore` versus `Wrela.All` in `PR-1A` (depends on how cleanly `ExtendedSpec.lean` separates from `Vocab.Physics` and `PopulationCrn`).
- Exact `seccomp-bpf` syscall allowlist needed by Debian `qemu-riscv64` 8.2.2 inside `bwrap --seccomp 0` in `PR-3` (prototype and test live with `strace` before locking the BPF filter).
- Exact wall-time cost of 1,000-tick live RV64 Cluster DST in `PR-2E` (may require persistent QEMU worker reuse to stay under the 60 s target).
- Exact RV64IM word count of `wrela_roundtrip.bin` and extended `IN_BASE` buffer sizing for 8 to 16 KB `.wrela` specs in `PR-5B` (verify whether `wrela_roundtrip.bin` fits within 1,020 words or uses the extended code frame).
