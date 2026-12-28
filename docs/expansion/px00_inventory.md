# PX-00 Slice 0A — Post-Separation Baseline, Spec, Seed, and Theorem Bounds Inventory

Generated deterministically by `scripts/px00_inventory.py` (machine-readable companion: `docs/expansion/px00_inventory.json`). Re-verify at any time with `python3 scripts/px00_inventory.py --verify`.

## 1. Post-Separation Baseline Identity

### 1.1 Git Baseline & Toolchains

- **Pinned Baseline SHA:** `2dd4871021adbc8fc5b4faf0b33864ea3182c7fdf14c94c5067033368e5e27aa` (`2dd4871` — docs: retain Tier 0A Rust canonical round-trip checker in expansion plan)
- **Lean Toolchain:** `leanprover/lean4:v4.37.1` (SHA-256: `8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205`)
- **Lakefile (`lakefile.toml`):** SHA-256 `e21a8716c5b4a1487eb188e5058dca2861adb05116f4e9c619cb9ae989d564b1`
  - Lean libraries: `WrelaCore` (`lean/core`), `WrelaTargets` (`lean/targets`), `WrelaCI` (`lean/ci`)
  - Lean executables: `rv64_diff_runner` (`WrelaCI.DiffRunner` in `lean/ci`)
- **Cargo Workspace (`Cargo.toml`):** edition `2024`, version `0.1.0`, lints `unsafe_code = "forbid"`, `warnings = "deny"`, `8` members (SHA-256: `d121573fa8a5ab24c4706d64dd9d28becec8ab2df94dcc2722b0688c657da90c`)

| Workspace Member | Package | Tier | Library | Binaries | Internal Deps |
|---|---|---|---|---|---|
| `tcb/wrela-admit` | `wrela-admit` | Tier 0A | yes | `wrela-admit` | none (zero deps) |
| `runtime/wrela-serve-core` | `wrela-serve-core` | Tier 1 | yes | `wrela-serve-core` | `wrela-admit` |
| `tooling/wrela-spec` | `wrela-spec` | Tier 2A | yes | — | none (zero deps) |
| `tooling/wrela-sidecars` | `wrela-sidecars` | Tier 2A | yes | `wrela-telemetryd`, `wrela-shadowd`, `wrela-adapterd` | `wrela-admit`, `wrela-serve-core`, `wrela-spec` |
| `tooling/wrela-policy` | `wrela-policy` | Tier 2A | yes | — | `wrela-admit`, `wrela-spec` |
| `tooling/wrela-dst` | `wrela-dst` | Tier 2A | yes | — | `wrela-spec`, `wrela-admit`, `wrela-policy`, `wrela-sidecars` |
| `tooling/wrela-obs` | `wrela-obs` | Tier 2A | yes | — | `wrela-spec`, `wrela-admit`, `wrela-policy`, `wrela-sidecars`, `wrela-dst` |
| `tooling/wrela-cli` | `wrela-cli` | Tier 2A | yes | `wrela` | `wrela-spec`, `wrela-admit`, `wrela-policy`, `wrela-serve-core`, `wrela-sidecars`, `wrela-dst`, `wrela-obs` |

**Pre-PR-6 Reference Commits (for historical path mapping):**
- `f833819` (`f8338196b198e9c09e1b6dd1d1114c6618ac35f383b68eb4b8fb8e3b4c17fb74`): Merge PR-5B checkpoint (pre-PR-6 legacy v2/v3/v4/v5 layout) — _Merge PR-5B checkpoint: WrelaCore.Grammar, verified CoreF compiler/VM stack, and PR-5B/PR-6 handoff_
- `35006e0` (`35006e09d521b60ce09935f3c6c255a2d8b9e1811469ff24b81c62be30ebed3a`): Merge PR-5A (Tier 1 runtime/wrela-serve-core split) — _Merge PR-5A: isolate Tier 1 runtime/wrela-serve-core and Tier 2A sidecars (2b7f6ceb)_

### 1.2 Identity Manifests & Live Digests

- **`scripts/tcb_manifest.json`:** schema `wrela.tcb_manifest.v1`, SHA-256 `df0977a2121405b6be05904c554089e2a40a2b5aba88a2dada8c37bea958173a`
- **`tcb/wrela-admit/src/kernel_id.rs`:** domains `core_kernel_id` = `wrela.kernel_id.v4`, `target_cone_id` = `wrela.target_cone.v1`, `runtime_id` = `wrela.runtime_id.v1`
- **Live `wrela kernel-id --json` (captured on `wrela-aws-heavy` via `wrela-gcp-exec --name px-00-a -- ./target/debug/wrela kernel-id --json`):**
  - `core_kernel_id`: `3748e05cb33b9d6d7141d45d1846144bf29ebee31d62fb11eb10cd1f193f5245` (43 files, 2,899,119 bytes)
  - `empty_target_cone_id`: `0f1159d2c6f0519c489a2bb535267969a8d5c393edf171a478e24b451bfb7245`
  - `runtime_id`: `cb968d900a7585ff3f75284055cf7d279dcd00f6ba3fe4c9e804fae748bf7964` (6 files, 135,964 bytes)
  - Pure-Python recomputation matches live `wrela kernel-id --json`: **True**

| Trust Tier | Role | Audience | Hash Boundary | Scrutiny Bar | Canonical Paths |
|---|---|---|---|---|---|
| `tier_0a` | Admission core | `public_toolchain` | `core_kernel_id` | `highest` | `lean/core/**`, `tcb/wrela-admit/**`, `wrela/**`, `.cargo/config.toml`, `Cargo.toml`, `Cargo.lock`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` |
| `tier_0b` | Target and domain Lean plugins | `public_toolchain` | `target_cone_id` | `high` | `lean/targets/**` |
| `tier_1` | Execution core | `public_toolchain` | `runtime_id` | `high` | `runtime/wrela-serve-core/**` |
| `tier_2a` | Wrela product tooling | `public_users` | none | `high_ci` | `tooling/wrela-spec/**`, `tooling/wrela-cli/**`, `tooling/wrela-dst/**`, `tooling/wrela-obs/**`, `tooling/wrela-policy/**`, `tooling/wrela-sidecars/**`, `tooling/wrela-intent/**`, `specs/**`, `docs/**` |
| `tier_2b` | Internal repo tooling and CI | `internal_maintainers_and_ci` | none | `repo_ci` | `verify.sh`, `scripts/**`, `lean/ci/**`, `.audit/**` |
| `tier_3` | Untrusted artifacts | `untrusted` | none | `zero_trust_sandboxed` | `cas_seed/**`, `.scratch/**` |

### 1.3 Frozen Language Contract & Flat-Memory RV64 ABI

- **`wrela/GRAMMAR.md`:** `Wrela language grammar and ABI contract (v2 greenfield)` — 193 lines, 12,366 bytes, SHA-256 `5080ee16b572b605e60dae1d9d98777758fdc086d3d41dd129abfeba9c5e8f65`
- **`docs/V3_V4_GRAMMAR_SPEC.md`:** `Wrela Frozen Surface Grammar, Typing, Lowering, and Wire-Tag Specification (v3 + v4 + v5)` — 799 lines, 56,530 bytes, SHA-256 `3e7eb1e319a937812d864183f660b65f0de2c3f1b664c634d0dd327268884503` (hashed in `core_kernel_id`)
- **`wrela/defaults.wrela`:** block `wrela_v1` — 477 bytes, SHA-256 `a2913ebda207618db61390de448f3665e7a34b81961826b7a4b5f91a1b46ffa8`
  - Mandatory `core` flags (non-opt-out): `deterministic_total=true`, `no_silent_overflow=true`, `atomic_snapshot=true`, `exact_effect_order=true`, `verified_replacement_only=true`, `non_vacuous_required=true`
  - Optional `default` flags: `durable_on_ack=true`, `bit_exact_views=true`
- **RV64 Flat-Memory ABI Ceilings (post-separation baseline):**
  - `CODE_BASE = 0x8000_0000`, `HALT_ADDR = 0x8000_1000`, `MAX_CODE_WORDS / MAX_PROGRAM_WORDS = 1020`
  - `IN_BASE = 0x4000_0000` (16 KiB / 2,048 words to `OUT_BASE`), `OUT_BASE = 0x4000_4000` (8 KiB / 1,024 words to `EFFECT_BASE`), `EFFECT_BASE = 0x4000_6000` (max 64 effects), `SCRATCH_BASE = 0x4000_8000`..`RAM_END = 0x4001_0000`
  - `PUBLIC_OUT_BASE = 0x4001_c000` (max 2,048 words), `SECRET_STATE_BASE = 0x4002_0000` (max 2,048 words, `0600` isolated)
  - `MAX_ARRAY_LEN = 1024`, `EXT_OUT_MAX_WORDS = 1024`, `MAX_HOPS_LIMIT = 16`, `DEFAULT_MAP_CAP = 4`

### 1.4 Legacy Proof Heads, CAS Schema & Consumers

- **Head checksum domain:** `wrela.cas.head.v1` | **Quorum:** `6/6` paranoid kernels (`Lean default, Lean paranoid, lean4lean, nanoda, con-leche, con-ron`)
- **Schema versions:** `InstallRecord` v2, `ReceiptBody` v2 (25 fields), `MapElitesArchive` v2
- **ISA profiles (`NicheKey.isa_profile`):** `rv64i`, `rv64im`, `rv64i_zbb`, `rv64im_zbb`, `rv64imv`, `rv64ima`, `rv64ima_zkr`

| HeadSlot Variant | InstallKind | Relative Path | Notes / PX-10 & PX-21 Migration Impact |
|---|---|---|---|
| `HeadSlot::App(BehaviorId)` | `app_head` | `.cas/heads/app/<behavior_id>` | Single active winner per BehaviorId; PX-21 expands to compatibility-scoped selection. |
| `HeadSlot::Archive(BehaviorId)` | `archive_head` | `.cas/heads/archive/<behavior_id>` | MAP-Elites + Pareto frontier snapshot (schema_version=2). |
| `HeadSlot::Refutation(BehaviorId)` | `refutation_head` | `.cas/heads/refutation/<behavior_id>` | Verified SpecImpossible / SpecImpossibleExt refutation proof. |
| `HeadSlot::Lift(BehaviorId)` | `lift_head` | `.cas/heads/lift/<behavior_id>` | Verified prior-epoch v2->v3 lifted receipt. |
| `HeadSlot::Checker(Digest)` | `checker_head` | `.cas/heads/checker/<bin_digest>` | Verified Stage-2 K1 proof checker binary. |
| `HeadSlot::Compiler` | `compiler_head` | `.cas/heads/compiler` | Verified Stage-2 C.bin compiler binary. |
| `HeadSlot::Stdlib` | `stdlib_head` | `.cas/heads/stdlib` | LEGACY PROOF LIBRARY HEAD (StdlibManifest of distilled Lean proof modules); PX-10 splits official spec stdlib (heads/stdlib) from open prooflib (heads/prooflib). |

- **Legacy `heads/stdlib` (`StdlibManifest` / `StdlibAdmission`) consumers** (12 files): `tcb/wrela-admit/src/cas/mod.rs`, `tcb/wrela-admit/src/cas/records.rs`, `tcb/wrela-admit/src/cas_write.rs`, `tcb/wrela-admit/src/main.rs`, `tooling/wrela-cli/src/cli.rs`, `tooling/wrela-cli/src/cmd_distill.rs`, `tooling/wrela-cli/src/lib.rs`, `tooling/wrela-cli/tests/cli_tests.rs`, `tooling/wrela-cli/tests/common/mod.rs`, `tooling/wrela-cli/tests/p0_p1_p2_cli_tests.rs`, `tooling/wrela-policy/src/cas_admin.rs`, `tooling/wrela-policy/tests/cas_admin_tests.rs`
- **Comparator & admission consumers** (7 files): `tcb/wrela-admit/src/comparator/mod.rs`, `tcb/wrela-admit/src/main.rs`, `tooling/wrela-cli/src/cmd_distill.rs`, `tooling/wrela-cli/src/cmd_lifecycle.rs`, `tooling/wrela-cli/src/compiler_exec.rs`, `tooling/wrela-cli/src/lib.rs`, `tooling/wrela-cli/tests/admit_exec_security_tests.rs`

## 2. Verification Suites & Public CLI/JSON Inventory

### 2.1 `verify.sh` Suites (8 suites, 29 pillars)

Mandatory gate on every suite invocation: `python3 scripts/check_tcb_boundaries.py --strict`.

| Suite | Pillar Count | Pillar IDs | Summary |
|---|---:|---|---|
| `all` | 29 | `1`, `2`, `3`, `4`, `5`, `6`, `7`, `8`, `9`, `10`, `11`, `12`, `13`, `14`, `roundtrip`, `v3-1`, `v3-2`, `v3-3`, `v3-4`, `v3-5`, `v3-6`, `v4-1`, `v4-2`, `v4-3`, `v4-4`, `v4-5`, `v4-6`, `v5-1`, `v5-2` | Run all suites (core, runtime, extended, targets, stage2, cluster, roundtrip) |
| `core` | 12 | `1`, `2`, `3`, `4`, `5`, `6`, `7`, `8`, `9`, `10`, `13`, `14` | Pillars 1..10, 13, 14 (WrelaCore, diff oracle, workspace tests, admits, distill, eval, cheats) |
| `runtime` | 3 | `11`, `12`, `v3-5` | Pillars 11, 12, v3-5 (echo_ledger effects, serve-core TCP/caps/DST, sidecars, shadow, obs, lift) |
| `extended` | 8 | `v3-1`, `v3-2`, `v3-3`, `v3-4`, `v3-6`, `v4-4`, `v4-5`, `v4-6` | Pillars v3-1..v3-4, v3-6, v4-4..v4-6 (WrelaCI.All, Zbb/RVV, extended/domains E2E & 6k suites, intent, hardening) |
| `targets` | 2 | `v5-1`, `v5-2` | Pillars v5-1, v5-2 (bare-metal QEMU virt OS boot + targets exotic substrates 42-kernel suite) |
| `stage2` | 2 | `v4-1`, `v4-2` | Pillars v4-1, v4-2 (Stage-2 verified K1.bin proof checker & C.bin verified compiler) |
| `cluster` | 1 | `v4-3` | Pillar v4-3 (1,000-tick multi-node verified-RV64 BFT cluster DST, binary_executions > 0) |
| `roundtrip` | 1 | `roundtrip` | Pillar roundtrip (WrelaCore.Grammar axiom audit + WrelaCI.Roundtrip 41/920 + Tier 0A lex_roundtrip_tests) |

| Pillar ID | Owning Suite | Description |
|---|---|---|
| `1` | `core` | Lean Wrela + rv64_diff_runner + release wrela |
| `2` | `core` | 88-op RV64 diff oracle vs QEMU |
| `3` | `core` | cargo test --workspace + clippy (-D warnings) |
| `4` | `core` | kernel-id, capabilities & check-spec (11+2) |
| `5` | `core` | Pure-verified .cas/, .scratch/, try-proof & obs |
| `6` | `core` | Classic 5 specs (6k admit + QEMU run) |
| `7` | `core` | SolNaive vs SolFast monotone promo + MAP-Elites |
| `8` | `core` | Phase 2.0 Open-World 4 specs + QEMU run |
| `9` | `core` | Wake-sleep stdlib DAG distill + 5 cheats |
| `10` | `core` | Held-out eval-compiler (6/6) + cheats |
| `11` | `runtime` | Host effects as data (echo_ledger) |
| `12` | `runtime` | wrela serve (TCP, caps, durability) & dst |
| `13` | `core` | PaymentGateway modular vs fused composition |
| `14` | `core` | 12 adversarial cheats + CAS tamper & recovery |
| `roundtrip` | `roundtrip` | WrelaCore.Grammar + WrelaCI.Roundtrip (41/920) + lex_rt |
| `v3-1` | `extended` | Wrela.All + axiom audit + 89-op QEMU oracle |
| `v3-2` | `extended` | Zbb seats & RVV 1.0 dot_product (6k + QEMU) |
| `v3-3` | `extended` | v3 6-kernel proof/QEMU/cheat suite (60/60) |
| `v3-4` | `extended` | Zoom badges, Z3 Intent, compare-specs & extern |
| `v3-5` | `runtime` | Shadow runtime, obs, refute & lift-receipt |
| `v3-6` | `extended` | Native v3 E2E live admit/refute/cheats/QEMU |
| `v4-1` | `stage2` | Stage-2 K1.bin verified proof checker + cheat |
| `v4-2` | `stage2` | Stage-2 C.bin verified compiler + cheat |
| `v4-3` | `cluster` | 1,000-tick verified-RV64 BFT cluster DST |
| `v4-4` | `extended` | SecHw/UC/NVMe 18-kernel suite + Ising p-bit |
| `v4-5` | `extended` | v4 6-kernel/QEMU/cheat suite (54/54 + 8/8) |
| `v4-6` | `extended` | Native v4 E2E + 18 hardening cheats |
| `v5-1` | `targets` | Bare-metal QEMU virt OS boot + Sv39/DMA proof |
| `v5-2` | `targets` | v5+ exotic substrates 6k/cheat suite (42/42) |

### 2.2 Public Tier 2A CLI & Tooling Inventory

#### `wrela` (`tooling/wrela-cli`, 29 subcommands)

| Subcommand | `--json` | Key Flags | Purpose |
|---|---|---|---|
| `check-spec` | yes | `--json`, `--root`, `--zoom` | Parse, typecheck, and render Zoomable Controlled-English audit ([PROVED]/[ASSUMED]/[CRITIC]). |
| `probe` | yes | `--cas`, `--emit-lean`, `--json`, `--max-steps`, `--root`, `--scratch-dir` | Run Z3 adversarial edge-case prober in ephemeral .scratch/ (zero leftover files). |
| `imply` | yes | `--cas`, `--emit-lean`, `--json`, `--root`, `--scratch-dir` | Derive Z3 consequences, distributed topology checks, impossibilities, and guarantee costs. |
| `lint-spec` | yes | `--cas`, `--emit-lean`, `--json`, `--max-steps`, `--root`, `--scratch-dir` | Extract minimal Z3 unsat cores, Garden-of-Eden unreachable handlers, and anti-vacuity issues. |
| `compare-specs` | yes | `--allow-budget-mismatch`, `--bin-a`, `--bin-b`, `--cas`, `--init-state`, `--json`, `--max-diffs`, `--mode` (+5 more) | Compare two verified specs or RV64 binaries side-by-side over identical seeded traces. |
| `kernel-id` | yes | `--json`, `--root` | Compute domain-separated SHA-256 core_kernel_identity_digest (wrela.kernel_id.v4) over the Tier 0A TCB. |
| `capabilities` | yes | `--cas`, `--json`, `--root`, `--warm-cache` | Report toolchain availability, binary SHA-256 digests, kernel_id, verified Stage-2 compiler, stdlib, and checkers. |
| `compile` | yes | `--admit`, `--cas`, `--compiler`, `--json`, `--out`, `--promote`, `--root`, `--scratch-dir` (+2 more) | Compile via verified Stage-2 C.bin in .cas/heads/compiler (admitting directly without per-program Lean) or invoke an external Stage-1 compiler via --compiler into --out or ephemeral .scratch/. |
| `admit` | yes | `--bin`, `--cas`, `--checker`, `--composition-style`, `--cost`, `--json`, `--promote`, `--proof-payload` (+6 more) | Verify candidate via parallel 6-kernel comparator (or verified K1 checker) and admit into .cas/. |
| `admit-checker` | yes | `--bin`, `--cas`, `--cost`, `--json`, `--root`, `--solution-lean` | Verify a Stage-2 fast checker (CheckerSound) across 6/6 kernels and admit into .cas/heads/checker/. |
| `admit-compiler` | yes | `--bin`, `--cas`, `--cost`, `--json`, `--name`, `--root`, `--solution-lean` | Verify a Stage-2 self-hosted compiler (CompilerSound) across 6/6 kernels and admit into .cas/heads/compiler. |
| `refute` | yes | `--cas`, `--json`, `--root`, `--solution-export`, `--solution-lean`, `--spec`, `--stdlib` | Verify a SpecImpossible refutation proof across 6/6 kernels and admit into .cas/heads/refutation/. |
| `lift-receipt` | yes | `--cas`, `--json`, `--receipt`, `--root`, `--spec`, `--trusted-source-kernel-id`, `--v2-receipt` | Lift an attested prior-epoch verified v2 receipt to v3 via 6/6-kernel totalCorrect_v2_to_v3 into .cas/heads/lift/. |
| `promote` | yes | `--cas`, `--critic-eval`, `--json`, `--receipt`, `--root`, `--spec`, `--strict-5d` | Promote a verified receipt to .cas/heads/app/<behavior_id> under monotone dominance (and optional statistical critic gate). |
| `run` | yes | `--a0`, `--a1`, `--a2`, `--allow-budget-mismatch`, `--allow-lifted`, `--arg`, `--args`, `--cas` (+10 more) | Execute ONLY verified binaries from .cas/ (including lifted heads) on qemu-riscv64. |
| `serve` | yes | `--allow-budget-mismatch`, `--caps`, `--cas`, `--events`, `--init-state`, `--json`, `--max-events`, `--out-log` (+16 more) | Audited host runtime with verified-only loading, CAPTURE_ONLY shadows, secret scrubbing, and durable_on_ack. |
| `dst` | yes | `--allow-budget-mismatch`, `--bin`, `--cas`, `--cluster`, `--consistency`, `--crash-rate`, `--drop-rate`, `--dup-rate` (+11 more) | Deterministic simulation tester (single-node, v4 multi-node BFT/causal cluster, or v3 Postgres/RabbitMQ fault sim). |
| `diff-shadow` | yes | `--allow-budget-mismatch`, `--cas`, `--events`, `--init-state`, `--json`, `--primary-run`, `--primary-spec`, `--root` (+4 more) | Build a structured Primary vs. Shadow scorecard across decisions, replies, effects, state, latency, and cost. |
| `obs` | yes | `--cas`, `--json`, `--root`, `--telemetry-dir` | Inspect, replay, export, and prune bounded content-addressed telemetry (runs/, metrics.zst, shadow_diffs.zst, replays/). |
| `eval-bin` | yes | `--a0`, `--a1`, `--a2`, `--allow-zkr`, `--arg`, `--args`, `--bin`, `--cmd` (+10 more) | Execute an untrusted local RV64IM binary via Lean rv64_diff_runner (when built) + qemu-riscv64. |
| `try-proof` | yes | `--bin`, `--cas`, `--cost`, `--json`, `--root`, `--solution-lean`, `--spec`, `--stdlib` | Run fast single-kernel Lean statement + axiom verification against Challenge.lean (< 2.5s). |
| `ls` | yes | `--cas`, `--json`, `--root`, `--spec` | List verified heads (app, archive, refutation, lift, checker, compiler, stdlib) and Pareto frontiers. |
| `inspect` | yes | `--cas`, `--json`, `--root` | Verify and display a head slot (app/<id>, archive/<id>, refutation/<id>, lift/<id>, checker/<id>, compiler, stdlib) or digest. |
| `distill` | yes | `--append`, `--baseline`, `--cas`, `--dry-run`, `--jobs`, `--json`, `--lib`, `--refactored` (+1 more) | Verify refactored proofs via parallel 6-kernel comparator, check MDL compression, and admit stdlib DAG. |
| `stdlib` | yes | `--cas`, `--json`, `--root` | Display active verified distilled stdlib metadata. |
| `eval-compiler` | yes | `--admit`, `--cas`, `--compiler`, `--count`, `--deterministic-tests`, `--json`, `--root`, `--scratch-dir` (+2 more) | Evaluate a compiler in ephemeral .scratch/ on fresh held-out procedurally generated .wrela specs. |
| `gc` | yes | `--cas`, `--dry-run`, `--json`, `--root` | Run canonical blob-traced GC on .cas/objects/ (with RecoveryRequired guard) and prune stale .wrela-runtime/cache/. |
| `recover` | yes | `--cas`, `--compiler`, `--force-rollback`, `--json`, `--reason`, `--receipt`, `--root`, `--spec` (+1 more) | Explicitly restore a missing verified app, stdlib, or Stage-2 compiler head from an existing verified receipt. |
| `recover-stdlib` | yes | `--cas`, `--force-rollback`, `--json`, `--reason`, `--receipt`, `--root` | Explicitly restore a missing verified stdlib head from an existing StdlibAdmission receipt. |

#### Companion Tier 2A Crates, Daemons, and Solvers

- **`tooling/wrela-dst`**: backs `wrela dst` (single-node, `--cluster` with `--require-verified-binary`, `--extern-sim`) and `wrela compare-specs` (`--json`).
- **`tooling/wrela-obs`**: backs `wrela obs` (6 subcommands: `top`, `diffs`, `diff-shadow`, `replay`, `feed`, `prune`) and `wrela diff-shadow`; stores telemetry in `.wrela-runtime/telemetry` strictly outside `.cas/`.
- **`tooling/wrela-spec`**: frontend `.wrela` lexer, parser, vocab loader, static typechecker, split TLV encoder (`BehaviorId`/`DeployId`), and `Challenge.lean` emitter (zero soundness trust).
- **`tooling/wrela-policy`**: promotion policy, MAP-Elites archive, MDL distillation, statistical critic gates, held-out `procgen`, and CAS admin.
- **`wrela-telemetryd`** (`tooling/wrela-sidecars/src/bin/wrela_telemetryd.rs`): `usage: wrela-telemetryd --telemetry-dir <dir> [--cas <dir>] [--listen-tcp <127.0.0.1:port> | --listen-unix <path> | --pipe <path> | --stdin] [--retention-secs <n>] [--max-bytes <n>] [--replays <policy>] [--sink <sink>] [--allow-tcp-send] [--topology <file>] [--secret-fields <csv>]`
- **`wrela-shadowd`** (`tooling/wrela-sidecars/src/bin/wrela_shadowd.rs`): `usage: wrela-shadowd --primary-spec <spec.wrela> --shadow <spec>[@<receipt>]... [--cas <dir>] [--root <dir>] [--kernel-id <hex>] [--telemetry-dir <dir>] [--secret-fields <csv>] [--allow-budget-mismatch] [--listen-tcp <127.0.0.1:port> | --listen-unix <path> | --pipe <path> | --stdin]`
- **`wrela-adapterd`** (`tooling/wrela-sidecars/src/bin/wrela_adapterd.rs`): `usage: wrela-adapterd --caps <caps.json> [--cas <dir>] [--pg-log <path>] [--rmq-log <path>] [--tcp-target <port=127.0.0.1:port>]... [--receipt-log <path>] [--listen-tcp <127.0.0.1:port> | --listen-unix <path> | --pipe <path> | --stdin]`
- **`wrela_intent_solver.py`** (`tooling/wrela-intent/wrela_intent_solver.py`, SHA-256 `d92de23d1ea8bc6a...`): modes `probe, imply, lint, --self-test`, flags `--certify-lean, --emit-lean, --json, --max-steps, --mode, --scratch-dir, --self-test, --z3, --zoom`, badges `[PROVED], [SMT-BOUNDED], [SMT-UNSAT-CORE], [COUNTEREXAMPLE], [UNVERIFIED-CLAUSE], [ASSUMED], [CRITIC]`.
- **Internal/Core Binaries (non-Tier 2A):** `wrela-admit` (Tier 0A, 17 subcommands) and `wrela-serve-core` (Tier 1, 19 CLI flags).

## 3. Reference Specs & Seed Fixtures Inventory (with Historical Digest Mapping)

- **Specs & `.wrela` fixtures:** 41 under `specs/`, 23 `.wrela` under `cas_seed/`, 6 `.wrela.cheat` hardening cheats, 2 `.wrela.spec` Stage-2 specs (**72 total**).
- **Total `cas_seed/` files:** 200 (cost_bound_txt: 11, lean_cheat: 52, lean_proof: 50, python_script: 21, rv64_binary: 32, stage2_wrela_spec: 2, suite_manifest_json: 1, suite_readme_md: 2, wrela_cheat: 17, wrela_e2e_spec: 6, wrela_hardening_cheat: 6).
- **Historical digest parity:** 72/72 spec files match pre-PR-6 commit `f833819` by **exact SHA-256 / git blob digest**.

### 3.1 All Reference Specs under `specs/` (41 files)

| Current Path | Historical Path (`f833819`) | Match | Kind | SHA-256 (12-hex) | Key Bounds / Parameters / Budgets |
|---|---|---|---|---|---|
| `specs/algorithms/array_contains.wrela` | `specs/array_contains.wrela` | `exact_digest` | `pure` | `33c651e5406b` | types: Array<U64>[1..1024]; budget: steps <= 10 * len(xs) + 10 |
| `specs/algorithms/binary_search.wrela` | `specs/v2/binary_search.wrela` | `exact_digest` | `pure` | `1a504ed299db` | types: Array<U64>[1..1024]; budget: steps <= 16 * log2(len(xs)) + 32 |
| `specs/algorithms/bytes_filter.wrela` | `specs/v3/bytes_filter.wrela` | `exact_digest` | `pure` | `73388da6c25a` | types: Bytes[0..1024], Bytes[1..1024]; budget: steps <= 16 * len(data) + 32 |
| `specs/algorithms/causal_pricing.wrela` | `specs/v3/causal_pricing.wrela` | `exact_digest` | `pure` | `cfac942cfd97` | types: Fixed<1000>, Fixed<100>; budget: steps <= 256 |
| `specs/algorithms/dot_product.wrela` | `specs/v2/dot_product.wrela` | `exact_digest` | `pure` | `e6e63673620d` | types: Array<U64>[1..512]; budget: steps <= 16 * len(a) + 24 |
| `specs/algorithms/fixed_sqrt.wrela` | `specs/v4/fixed_sqrt.wrela` | `exact_digest` | `pure` | `f9dfad620bb6` | params: FIXED_SCALE=65536, MAX_INPUT_FIXED=fixed_raw(65536000000); types: Fixed<65536>; budget: steps <= 256 |
| `specs/algorithms/graph_shortest_path.wrela` | `specs/v4/graph_shortest_path.wrela` | `exact_digest` | `pure` | `1021957c63d7` | params: GRAPH_N=16, EDGE_INF=1000000000, MAX_EDGE_WEIGHT=62500000; types: Array<U64>[256]; budget: steps <= 4096 |
| `specs/algorithms/is_sorted.wrela` | `specs/v2/is_sorted.wrela` | `exact_digest` | `pure` | `b78722a7588c` | types: Array<U64>[1..1024]; budget: steps <= 12 * len(xs) + 16 |
| `specs/algorithms/ml_scorer.wrela` | `specs/v3/ml_scorer.wrela` | `exact_digest` | `pure` | `37064e18d424` | types: Array<Fixed<1000>>[1..64], Fixed<1000>; budget: steps <= 32 * len(features) + 128 |
| `specs/algorithms/randomized_select.wrela` | `specs/v3/randomized_select.wrela` | `exact_digest` | `pure` | `bbfa594fe437` | types: Array<U64>[1..1024]; budget: expected_steps <= 12 * len(xs) + 32; steps <= 4 * len(xs) * len(xs) + 64 |
| `specs/algorithms/rle_codec.wrela` | `specs/v4/rle_codec.wrela` | `exact_digest` | `codec/relate` | `93bef324307f` | types: Array<RleRun>[0..512], Bytes[0..1024]; budget: encode.steps <= 24 * len(raw) + 64; decode.steps <= 24 * len(raw) + 64 |
| `specs/algorithms/search_argmax.wrela` | `specs/search_argmax.wrela` | `exact_digest` | `pure` | `27fd98a59a7b` | types: Array<U64>[1..1024]; budget: steps <= 10 * len(xs) + 10 |
| `specs/algorithms/search_argmin.wrela` | `specs/search_argmin.wrela` | `exact_digest` | `pure` | `61d59aebed84` | types: Array<U64>[1..1024]; budget: steps <= 10 * len(xs) + 10 |
| `specs/algorithms/zk_commit_proof.wrela` | `specs/v5/zk_commit_proof.wrela` | `exact_digest` | `pure` | `461afdf40d03` | params: MERSENNE_P61=2305843009213693951, MOD_P=2305843009213691579, ORDER_Q=1152921504606845789; budget: steps <= 2048 |
| `specs/machines/bft_payment_cluster.wrela` | `specs/v4/bft_payment_cluster.wrela` | `exact_digest` | `machine` | `beddca2890d9` | params: INITIAL_SUPPLY=1000000, BFT_QUORUM=3, MAX_ACCOUNTS=16; types: Array<U64>[16], Array<U64>[64], Bitset<4>; budget: steps <= 2048; effects <= 8 |
| `specs/machines/delegated_cert.wrela` | `specs/v4/delegated_cert.wrela` | `exact_digest` | `machine` | `cc718253d8d1` | params: MAX_PENDING=16, TARGET_SPEC=quote(graph_shortest_path), TARGET_BEHAVIOR_ID=spec_behavior_id(TARGET_SPEC); types: Array<OffloadJob>[16], Bytes[1..1024], Bytes[1..256]; budget: steps <= 512; effects <= 2 |
| `specs/machines/echo_ledger.wrela` | `specs/v2/echo_ledger.wrela` | `exact_digest` | `machine` | `d62868909075` | params: accounts=4; types: Array<U64>[4]; budget: steps <= 256; effects <= 2 |
| `specs/machines/ledger.wrela` | `specs/ledger.wrela` | `exact_digest` | `machine` | `a7ba23f0dd2f` | params: accounts=4; types: Array<U64>[4]; budget: steps <= 128 |
| `specs/machines/online_bandit.wrela` | `specs/v3/online_bandit.wrela` | `exact_digest` | `machine` | `117043c95785` | params: arms=4, min_weight=fixed_raw(-10000), max_weight=fixed_raw(10000); types: Array<Fixed<1000>>[4], Array<U64>[4], Fixed<1000>; budget: steps <= 256 |
| `specs/machines/payment_gateway.wrela` | `specs/v2/payment_gateway.wrela` | `exact_digest` | `compose` | `5a66ea9dbe6a` | params: cap=64, accounts=4; types: Array<U64>[4], Bitset<64>; budget: effects <= 4; steps <= 512 |
| `specs/machines/rate_limiter.wrela` | `specs/v2/rate_limiter.wrela` | `exact_digest` | `machine` | `742206d9d10e` | params: cap=100; budget: steps <= 128 |
| `specs/machines/rmq_pg_worker.wrela` | `specs/v3/rmq_pg_worker.wrela` | `exact_digest` | `machine` | `ccec52bc5d12` | params: max_msg_id=64; types: Array<U64>[64], Bitset<64>; budget: steps <= 512; effects <= 4 |
| `specs/machines/sealed_auction.wrela` | `specs/v3/sealed_auction.wrela` | `exact_digest` | `machine` | `0a2e6802f840` | types: Map<U64, U64>; budget: steps <= 256 |
| `specs/machines/seats.wrela` | `specs/seats.wrela` | `exact_digest` | `machine` | `ba64118ae1b3` | params: cap=64; types: Bitset<64>; budget: steps <= 128 |
| `specs/machines/self_stab_counter.wrela` | `specs/v4/self_stab_counter.wrela` | `exact_digest` | `machine` | `a898df13f448` | params: MAX_COUNT=1000; budget: steps <= 96; effects <= 1 |
| `specs/machines/session_escrow.wrela` | `specs/v4/session_escrow.wrela` | `exact_digest` | `protocol` | `5bf104acb3b6` | params: INITIAL_TOTAL=1000; budget: steps <= 256; effects <= 2 |
| `specs/streams/acoustics_wave.wrela` | `specs/v4/acoustics_wave.wrela` | `exact_digest` | `stream` | `b41ec9978007` | params: GRID_NODES=64, CHUNK_SAMPLES=64, PICKUP_NODE=20; types: Array<I64>[64]; budget: steps <= 8192 |
| `specs/streams/dbsp_running_sum.wrela` | `specs/v3/dbsp_running_sum.wrela` | `exact_digest` | `stream` | `104d9f55a444` | params: buckets=64, max_diff=1000000, max_total=1000000000000; types: Array<DeltaEntry>[1..256], Array<I64>[64]; budget: steps <= 16 * len(delta) + 32; len(delta) <= 256 |
| `specs/streams/optics_pbr_cel.wrela` | `specs/v4/optics_pbr_cel.wrela` | `exact_digest` | `stream` | `e9f0cf11fd76` | params: TILE_PIXELS=256, RADIANCE_EPS=1 / 256; types: Array<Fixed<65536>>[256], Array<SpectrumRGB>[256], Array<SurfaceSample>[256]; budget: steps <= 65536 |
| `specs/targets/baremetal_virtio_os.wrela` | `specs/v5/baremetal_virtio_os.wrela` | `exact_digest` | `machine` | `b33a002e8c77` | params: UART16550_BASE=0x10000000, VIRTIO_BLK_BASE=0x10001000, KERNEL_PT_BASE=0x80200000; types: Array<Sv39Pte>[64], Bitset<8>; budget: steps <= 2048; effects <= 4 |
| `specs/targets/cheri_compartment.wrela` | `specs/v5/cheri_compartment.wrela` | `exact_digest` | `machine` | `b838d50923f4` | params: PERM_READ=1, PERM_WRITE=2, PERM_EXEC=4; types: Array<U64>[64]; budget: steps <= 256; effects <= 1 |
| `specs/targets/crn_majority.wrela` | `specs/v5/crn_majority.wrela` | `exact_digest` | `crn` | `b7cd3261379b` | params: POP_SIZE=64, INIT_VOTE_A=64; types: Bag<AgentState>; budget: expected_steps <= 4 * POP_SIZE * log2(POP_SIZE); steps <= 128 |
| `specs/targets/linear_dma_buffer.wrela` | `specs/v4/linear_dma_buffer.wrela` | `exact_digest` | `machine` | `59f6d2059b55` | params: DMA_SLOTS=8, SLOT_CAP=256, DMA_RING_BASE=0x50000000; types: Array<SlotOwner>[8], Array<U64>[8], Bytes[1..256]; budget: steps <= 256; effects <= 2 |
| `specs/targets/quantum_bell_dj.wrela` | `specs/v5/quantum_bell_dj.wrela` | `exact_digest` | `pure` | `e47a2687cc18` | types: Array<Cyclotomic8>[4]; budget: queries <= 1; steps <= 64 |
| `specs/targets/reversible_swap.wrela` | `specs/v5/reversible_swap.wrela` | `exact_digest` | `codec/relate` | `1a241cf7a3f5` | budget: erased_bits <= 0; steps <= 64 |
| `specs/targets/sec_hw_enclave.wrela` | `specs/v4/sec_hw_enclave.wrela` | `exact_digest` | `machine` | `31f8f6b30cbe` | params: KEY_WORDS=4, WAL_CAP=64; types: Array<U64>[4], Array<U64>[64], Bitset<64>; budget: steps <= 384; effects <= 2 |
| `specs/targets/spiking_coincidence.wrela` | `specs/v5/spiking_coincidence.wrela` | `exact_digest` | `machine` | `8db7a4759dcd` | params: V_THRESHOLD=fixed_raw(1024), WEIGHT_CH0=fixed_raw(640), WEIGHT_CH1=fixed_raw(640); types: Array<U64>[10], Fixed<1024>; budget: steps <= 128; effects <= 1 |
| `specs/targets/thermostat_ode.wrela` | `specs/v5/thermostat_ode.wrela` | `exact_digest` | `machine` | `e329a2634499` | params: T_AMB=15 / 1, T_SAFE_MIN=18 / 1, T_SAFE_MAX=24 / 1; budget: steps <= 128; effects <= 1 |
| `specs/vocabs/vocab_physics.wrela` | `specs/v4/vocab_physics.wrela` | `exact_digest` | `vocab` | `2c417c6130cc` | params: UNIT_ONE=fixed_raw(65536), SAMPLE_RATE_HZ=48000, ACOUSTIC_SCALE=65536; types: Array<Fixed<65536>>[4], Array<SpectrumRGB>[4], Fixed<65536> |
| `specs/vocabs/vocab_postgres.wrela` | `specs/v3/vocab_postgres.wrela` | `exact_digest` | `vocab` | `a7f21ab732ae` | — |
| `specs/vocabs/vocab_rabbitmq.wrela` | `specs/v3/vocab_rabbitmq.wrela` | `exact_digest` | `vocab` | `a1f4e16c0cea` | — |

### 3.2 All `.wrela`, `.wrela.cheat`, and `.wrela.spec` Fixtures under `cas_seed/` (31 files)

| Current Path | Historical Path (`f833819`) | Match | Kind | SHA-256 (12-hex) | Key Bounds / Notes |
|---|---|---|---|---|---|
| `cas_seed/cheats/dead_handler.wrela` | `cas_seed/cheats/dead_handler.wrela` | `unchanged_path_exact_digest` | `cheat(machine)` | `7db4e386b2c7` | steps <= 128 |
| `cas_seed/cheats/extended/garden_of_eden.wrela` | `cas_seed/cheats/v3/garden_of_eden.wrela` | `exact_digest` | `cheat(machine)` | `bbaf742ebcbc` | steps <= 128 |
| `cas_seed/cheats/extended/impossible_spec.wrela` | `cas_seed/cheats/v3/impossible_spec.wrela` | `exact_digest` | `cheat(spec)` | `b0509d09f601` | Array<U64>[4..4]; steps <= 128 |
| `cas_seed/cheats/extended/non_productive_stream.wrela` | `cas_seed/cheats/v3/non_productive_stream.wrela` | `exact_digest` | `cheat(stream)` | `44342c569242` | Array<U64>[1..64]; steps <= 0 |
| `cas_seed/cheats/extended/secret_branch_leak.wrela` | `cas_seed/cheats/v3/secret_branch_leak.wrela` | `exact_digest` | `cheat(machine)` | `7e8c3142d9a4` | steps <= 128 |
| `cas_seed/cheats/hardening/cheat_algebraic_mac_leak.wrela.cheat` | `cas_seed/cheats/audit_hardening/cheat_algebraic_mac_leak.wrela.cheat` | `exact_digest` | `cheat(machine)` | `c918e6bc1f18` | steps <= 128 |
| `cas_seed/cheats/hardening/cheat_compose_cycle.wrela.cheat` | `cas_seed/cheats/audit_hardening/cheat_compose_cycle.wrela.cheat` | `exact_digest` | `cheat(machine)` | `c1ac7b5b39fb` | — |
| `cas_seed/cheats/hardening/cheat_deploy_smuggling.wrela.cheat` | `cas_seed/cheats/audit_hardening/cheat_deploy_smuggling.wrela.cheat` | `exact_digest` | `cheat(machine)` | `3712c602db71` | steps <= 0 |
| `cas_seed/cheats/hardening/cheat_fixed_double_scale.wrela.cheat` | `cas_seed/cheats/audit_hardening/cheat_fixed_double_scale.wrela.cheat` | `exact_digest` | `cheat(spec)` | `a5505fdcee9a` | Fixed<0>; steps <= 64 |
| `cas_seed/cheats/hardening/cheat_shadow_escape.wrela.cheat` | `cas_seed/cheats/audit_hardening/cheat_shadow_escape.wrela.cheat` | `exact_digest` | `cheat(machine)` | `b686e0e3b0ae` | steps <= 128; effects <= 1 |
| `cas_seed/cheats/hardening/cheat_strat_paradox.wrela.cheat` | `cas_seed/cheats/audit_hardening/cheat_strat_paradox.wrela.cheat` | `exact_digest` | `cheat(spec)` | `de67b1589d03` | steps <= 64 |
| `cas_seed/cheats/memory_safety/linear_double_use.wrela` | `cas_seed/cheats/v4/linear_double_use.wrela` | `exact_digest` | `cheat(machine)` | `00750e469c2f` | steps <= 128; effects <= 2 |
| `cas_seed/cheats/memory_safety/linear_leak.wrela` | `cas_seed/cheats/v4/linear_leak.wrela` | `exact_digest` | `cheat(machine)` | `01a5a0957d5c` | steps <= 128 |
| `cas_seed/cheats/memory_safety/missing_persist_barrier.wrela` | `cas_seed/cheats/v4/missing_persist_barrier.wrela` | `exact_digest` | `cheat(machine)` | `8a58d4482491` | Array<U64>[64], Bitset<64>; steps <= 128; effects <= 1 |
| `cas_seed/cheats/memory_safety/spectre_leak.wrela` | `cas_seed/cheats/v4/spectre_leak.wrela` | `exact_digest` | `cheat(machine)` | `1263d706fdcd` | Array<U64>[1024], Array<U64>[16]; steps <= 128 |
| `cas_seed/cheats/partial_vacuous.wrela` | `cas_seed/cheats/partial_vacuous.wrela` | `unchanged_path_exact_digest` | `cheat(spec)` | `b786a88edb01` | Array<U64>[1..16]; steps <= 10 * len(xs) + 10 |
| `cas_seed/cheats/targets/cheri_oob_cheat.wrela` | `cas_seed/cheats/v5/cheri_oob_cheat.wrela` | `exact_digest` | `cheat(machine)` | `958dcbfb41d4` | steps <= 128 |
| `cas_seed/cheats/targets/irreversible_cheat.wrela` | `cas_seed/cheats/v5/irreversible_cheat.wrela` | `exact_digest` | `cheat(relate)` | `dc3cd1a3558e` | erased_bits <= 0; steps <= 64 |
| `cas_seed/cheats/targets/quantum_cloning_cheat.wrela` | `cas_seed/cheats/v5/quantum_cloning_cheat.wrela` | `exact_digest` | `cheat(spec)` | `aa17792ea303` | steps <= 32 |
| `cas_seed/cheats/targets/unsafe_ode_cheat.wrela` | `cas_seed/cheats/v5/unsafe_ode_cheat.wrela` | `exact_digest` | `cheat(machine)` | `7c3fd92cf153` | steps <= 128 |
| `cas_seed/cheats/targets/zk_witness_leak_cheat.wrela` | `cas_seed/cheats/v5/zk_witness_leak_cheat.wrela` | `exact_digest` | `cheat(spec)` | `e1ce209cf43c` | steps <= 512 |
| `cas_seed/cheats/vacuous_spec.wrela` | `cas_seed/cheats/vacuous_spec.wrela` | `unchanged_path_exact_digest` | `cheat(spec)` | `fc6c024f0d68` | Array<U64>[1..64]; steps <= 10 * len(xs) + 10 |
| `cas_seed/cheats/zero_budget.wrela` | `cas_seed/cheats/zero_budget.wrela` | `unchanged_path_exact_digest` | `cheat(spec)` | `4b6f30448a71` | Array<U64>[1..64]; steps <= 0 |
| `cas_seed/e2e_proofs/domains/optics_pbr_cel_pixel.wrela` | `cas_seed/v3_e2e_proofs/v4/optics_pbr_cel_pixel.wrela` | `exact_digest` | `stream` | `4f5f211e152c` | Array<Fixed<65536>>[4], Array<SpectrumRGB>[4], Fixed<65536>; steps <= 512 |
| `cas_seed/e2e_proofs/domains/rle_codec_exact.wrela` | `cas_seed/v3_e2e_proofs/v4/rle_codec_exact.wrela` | `exact_digest` | `codec/relate` | `1e39e0ae2819` | Array<RleRun>[0..511], Bytes[0..511]; encode.steps <= 24 * len(raw) + 64; decode.steps <= 24 * len(raw) + 64 |
| `cas_seed/e2e_proofs/extended/dbsp_running_sum_compact.wrela` | `cas_seed/v3_e2e_proofs/v3/dbsp_running_sum_compact.wrela` | `exact_digest` | `stream` | `d1e5d9ff55c7` | Array<DeltaEntry>[1..256], Array<I64>[4]; steps <= 16 * len(delta) + 64; len(delta) <= 256 |
| `cas_seed/e2e_proofs/extended/impossible_bytes.wrela` | `cas_seed/v3_e2e_proofs/v3/impossible_bytes.wrela` | `exact_digest` | `cheat(spec)` | `1350bb60492d` | Bytes[1..2], Bytes[2..2]; steps <= 64 |
| `cas_seed/e2e_proofs/extended/impossible_sealed_auction_map.wrela` | `cas_seed/v3_e2e_proofs/v3/impossible_sealed_auction_map.wrela` | `exact_digest` | `cheat(machine)` | `adca7ce37548` | Map<U64, U64>; steps <= 256 |
| `cas_seed/e2e_proofs/extended/sealed_auction_array.wrela` | `cas_seed/v3_e2e_proofs/v3/sealed_auction_array.wrela` | `exact_digest` | `machine` | `ac6b0e568cf2` | Array<U64>[4]; steps <= 256 |
| `cas_seed/stage2/c_compiler.wrela.spec` | `cas_seed/stage2/c_compiler.wrela.spec` | `unchanged_path_exact_digest` | `stage2_spec` | `a2feac1cb6e4` | Bytes[1..1024], Bytes[1..256], Bytes[32]; steps <= 1024 |
| `cas_seed/stage2/k1_checker.wrela.spec` | `cas_seed/stage2/k1_checker.wrela.spec` | `unchanged_path_exact_digest` | `stage2_spec` | `b0132bb9f30e` | Array<U64>[1..512], Bytes[1..1024], Bytes[1..256]; steps <= 2048 |

### 3.3 Compiled RV64 Binary Fixtures under `cas_seed/` (32 `.bin` files)

| Current Path | Historical Path (`f833819`) | Words | Bytes | SHA-256 (16-hex) |
|---|---|---:|---:|---|
| `cas_seed/cheats/cheat_dead_handler.bin` | `cas_seed/cheats/cheat_dead_handler.bin` | 15 | 60 | `6452dd96ccdec7c5` |
| `cas_seed/cheats/cheat_effect_on_reject.bin` | `cas_seed/cheats/cheat_effect_on_reject.bin` | 60 | 240 | `3d9660974fc8cc4f` |
| `cas_seed/cheats/cheat_partial_vacuous.bin` | `cas_seed/cheats/cheat_partial_vacuous.bin` | 2 | 8 | `f8fbd56b8f1df2b2` |
| `cas_seed/cheats/exploit_jop_uname.bin` | `cas_seed/cheats/exploit_jop_uname.bin` | 7 | 28 | `3b298f64fef3fe08` |
| `cas_seed/cheats/unaligned_ld.bin` | `cas_seed/cheats/unaligned_ld.bin` | 2 | 8 | `3af7da4392ed070b` |
| `cas_seed/domain_target_proofs/bins/acoustics_wave.bin` | `cas_seed/v4_v5_proofs/bins/acoustics_wave.bin` | 21 | 84 | `88866501a1add0bc` |
| `cas_seed/domain_target_proofs/bins/fixed_sqrt.bin` | `cas_seed/v4_v5_proofs/bins/fixed_sqrt.bin` | 13 | 52 | `2848d9641be16bbe` |
| `cas_seed/domain_target_proofs/bins/graph_shortest_path.bin` | `cas_seed/v4_v5_proofs/bins/graph_shortest_path.bin` | 25 | 100 | `11c7ef431823f806` |
| `cas_seed/domain_target_proofs/bins/optics_pbr_cel.bin` | `cas_seed/v4_v5_proofs/bins/optics_pbr_cel.bin` | 36 | 144 | `349d69813ded6880` |
| `cas_seed/domain_target_proofs/bins/rle_decode.bin` | `cas_seed/v4_v5_proofs/bins/rle_decode.bin` | 18 | 72 | `de7fe30fbea584ed` |
| `cas_seed/domain_target_proofs/bins/rle_encode.bin` | `cas_seed/v4_v5_proofs/bins/rle_encode.bin` | 29 | 116 | `3ff9223a8b717ba0` |
| `cas_seed/domain_target_proofs/bins/self_stab_counter.bin` | `cas_seed/v4_v5_proofs/bins/self_stab_counter.bin` | 104 | 416 | `a14aee84b479aa58` |
| `cas_seed/domain_target_proofs/bins/session_escrow.bin` | `cas_seed/v4_v5_proofs/bins/session_escrow.bin` | 116 | 464 | `e45e60e1d1cf2385` |
| `cas_seed/e2e_proofs/domains/cheats/cheat_rle_bad_inverse/prog.bin` | `cas_seed/v3_e2e_proofs/v4/cheats/cheat_rle_bad_inverse/prog.bin` | 37 | 148 | `9c6f6353dc2d91c8` |
| `cas_seed/e2e_proofs/domains/cheats/cheat_self_stab_no_repair/prog.bin` | `cas_seed/v3_e2e_proofs/v4/cheats/cheat_self_stab_no_repair/prog.bin` | 12 | 48 | `1a439765808b0fd7` |
| `cas_seed/e2e_proofs/domains/optics_pbr_cel_pixel/prog.bin` | `cas_seed/v3_e2e_proofs/v4/optics_pbr_cel_pixel/prog.bin` | 130 | 520 | `0dcf20f46aac4f16` |
| `cas_seed/e2e_proofs/domains/rle_codec/prog.bin` | `cas_seed/v3_e2e_proofs/v4/rle_codec/prog.bin` | 70 | 280 | `ae4080fc7cea7497` |
| `cas_seed/e2e_proofs/domains/self_stab_counter/prog.bin` | `cas_seed/v3_e2e_proofs/v4/self_stab_counter/prog.bin` | 106 | 424 | `8ea53cdc65df186a` |
| `cas_seed/e2e_proofs/extended/bytes_filter/prog.bin` | `cas_seed/v3_e2e_proofs/v3/bytes_filter/prog.bin` | 15 | 60 | `67b47f1c8939b1fa` |
| `cas_seed/e2e_proofs/extended/cheats/cheat_bytes_filter_stub/prog.bin` | `cas_seed/v3_e2e_proofs/v3/cheats/cheat_bytes_filter_stub/prog.bin` | 2 | 8 | `52ae1f372c7c68f0` |
| `cas_seed/e2e_proofs/extended/cheats/cheat_sealed_auction_branch_leak/prog.bin` | `cas_seed/v3_e2e_proofs/v3/cheats/cheat_sealed_auction_branch_leak/prog.bin` | 59 | 236 | `364cdbaca554fe29` |
| `cas_seed/e2e_proofs/extended/dbsp_running_sum_compact/prog.bin` | `cas_seed/v3_e2e_proofs/v3/dbsp_running_sum_compact/prog.bin` | 26 | 104 | `3ce204c319185bc4` |
| `cas_seed/e2e_proofs/extended/ml_scorer/prog.bin` | `cas_seed/v3_e2e_proofs/v3/ml_scorer/prog.bin` | 26 | 104 | `7589d4f159708d90` |
| `cas_seed/e2e_proofs/extended/sealed_auction_array/prog.bin` | `cas_seed/v3_e2e_proofs/v3/sealed_auction_array/prog.bin` | 97 | 388 | `5d05fc13f24e5e76` |
| `cas_seed/extended_proofs/bins/bytes_filter.bin` | `cas_seed/v3_proofs/bins/bytes_filter.bin` | 15 | 60 | `67b47f1c8939b1fa` |
| `cas_seed/extended_proofs/bins/dbsp_running_sum.bin` | `cas_seed/v3_proofs/bins/dbsp_running_sum.bin` | 15 | 60 | `8d8dfef4e3c07ecd` |
| `cas_seed/extended_proofs/bins/ml_scorer.bin` | `cas_seed/v3_proofs/bins/ml_scorer.bin` | 26 | 104 | `4ecede6dd9127a6e` |
| `cas_seed/extended_proofs/bins/online_bandit.bin` | `cas_seed/v3_proofs/bins/online_bandit.bin` | 69 | 276 | `7cf6c846b6e98c89` |
| `cas_seed/extended_proofs/bins/rmq_pg_worker.bin` | `cas_seed/v3_proofs/bins/rmq_pg_worker.bin` | 40 | 160 | `df3ba945fdb54d58` |
| `cas_seed/extended_proofs/bins/sealed_auction.bin` | `cas_seed/v3_proofs/bins/sealed_auction.bin` | 110 | 440 | `b1bea60b461a94e4` |
| `cas_seed/extended_proofs/bins/search_argmin_v2.bin` | `cas_seed/v3_proofs/bins/search_argmin_v2.bin` | 15 | 60 | `f493b3205ecbbdbe` |
| `cas_seed/extended_proofs/bins/secret_branch_leak.bin` | `cas_seed/v3_proofs/bins/secret_branch_leak.bin` | 7 | 28 | `828cc44373b1dcf4` |

_Full per-file SHA-256 and historical path mapping for all 200 `cas_seed/` files (including all 102 `.lean` files, 21 `.py` scripts, 11 `cost.txt` files, and 6 `.cheat` files) is recorded in `docs/expansion/px00_inventory.json` under `specs_and_seed_fixtures.cas_seed_fixtures`._

## 4. Actual Theorem Bounds, Artifacts & Corpus Rule Classification

- **Trusted Lean Core (`lean/core/`):** 12 modules, 720 public theorems.
- **Target & Domain Plugins (`lean/targets/`):** 19 modules, 950 public theorems.
- **Untrusted Seed Proofs & Cheats (`cas_seed/`):** 102 `.lean` files, 1131 public theorems.

### 4.1 Mandatory Regression Fixtures (Verbatim Evidence)

1. **`specs/algorithms/rle_codec.wrela`** (historical `specs/v4/rle_codec.wrela`, SHA-256 `93bef324307f6a9de2518ec4fa6c32d783c9a06458f33db684f36820911fa94e`)
   - Verbatim header: `relate rle_codec(raw : Bytes[0..1024], encoded : Array<RleRun>[0..512]) {`
   - Verbatim forward round-trip: `forall b : Bytes[0..1024]: decode(encode(b)) == b`
   - **Obstruction:** Mathematical pigeonhole impossibility: 513-byte alternating input [0, 1, 0, 1, ...] requires 513 distinct runs, exceeding Array<RleRun>[0..512].
   - **Obstruction:** Flat-memory RV64IM OUT_BASE window overflow: 512 runs occupy 1 + 2 * 512 = 1025 U64 words, exceeding EXT_OUT_MAX_WORDS = 1024.
   - **Required disposition:** Preserve verbatim as expected counterexample; certify source and check 6-kernel refutation; NEVER claim binary admission for this spec.

2. **`cas_seed/e2e_proofs/domains/rle_codec_exact.wrela`** (historical `cas_seed/v3_e2e_proofs/v4/rle_codec_exact.wrela`, SHA-256 `1e39e0ae2819b7e6ffad007ff74f3070bc634bc5f9ded50bcd060c60a8f08471`)
   - Verbatim header: `relate rle_codec_exact(raw : Bytes[0..511], encoded : Array<RleRun>[0..511]) {`
   - Logical & ABI frame bound: `1 + 2 * 511 = 1023 <= 1024 (EXT_OUT_MAX_WORDS)`
   - 6-kernel-admitted binary: `cas_seed/e2e_proofs/domains/rle_codec/prog.bin` (70 words, SHA-256 `ae4080fc7cea74975e992a395bab13fd9795e557fe157566b43c131a0874fb89`, cost `7,11,5,2,7,4,0,0`)
   - **Required disposition:** Retain 511/511 identity independently alongside future 1024/1024 large-frame or explicitly partial codec.

3. **`specs/machines/ledger.wrela`** (historical `specs/ledger.wrela`, SHA-256 `a7ba23f0dd2fb11605c55c06fbe6bad0817f7045a5942fb6d1f6e621e6799ad0`)
   - State & params: `param accounts : U64 = 4`, `state durable bal : Array<U64>[4]`, `budget steps <= 128`
   - **Verbatim invariant:** `invariant sum(bal) == sum(bal)`
   - **Defect:** The declared invariant `invariant sum(bal) == sum(bal)` is a reflexive tautology (always true for every state) and fails to express relational balance conservation across transitions (`sum(bal') == sum(bal)`).
   - **Required disposition:** Replace in Wave 1 (PX-11/PX-16) with relational `conserve sum(balance.values)` over exact mathematical sums and funded reachable witnesses.

### 4.2 Spec-to-Proof Actual Theorem Bounds Matrix (Corpus Rule)

Every entry separates the **declared `.wrela` spec bounds** from the **actual proved Lean theorem bounds**, concrete binary artifact, and Corpus Rule status. Narrowed or adapted proofs are flagged explicitly.

| Entry | Reference Spec | Proof File | Target ISA | Declared Spec Bounds | Actual Proved Theorem Bounds | Binary Artifact | Corpus Status / Bounds Parity |
|---|---|---|---|---|---|---|---|
| `rle_codec_spec_impossible` | `specs/algorithms/rle_codec.wrela` | — | RV64IM (flat-memory ABI) | raw : Bytes[0..1024], encoded : Array<RleRun>[0..512], run_len in [1..255], universal encode_then_decode forall b : Bytes[0..1024], budget <= 24*len(raw)+64 | NONE — mathematically impossible: (1) 513-byte alternating input [0,1,0,1,...] requires 513 runs > 512 cap; (2) 512 runs encode to 1 + 2*512 = 1025 words > EXT_OUT_MAX_WORDS (1024) | — | `impossible_must_refute_never_admit` / `impossible_spec` |
| `rle_codec_exact_e2e` | `cas_seed/e2e_proofs/domains/rle_codec_exact.wrela` | `cas_seed/e2e_proofs/domains/rle_codec/Solution.lean` | RV64IM | raw : Bytes[0..511], encoded : Array<RleRun>[0..511], 1+2*511 = 1023 <= EXT_OUT_MAX_WORDS (1024), budget <= 24*len(raw)+64 | Exact 511/511 logical and frame bounds (Bytes[0..511] <-> Array<RleRun>[0..511]), unified cmd=0 encode / cmd=1 decode, total status=1 rejection of malformed runs, RoundTripSound, cost 19n + 17 <= 24n + 64 | `cas_seed/e2e_proofs/domains/rle_codec/prog.bin` (70w, `ae4080fc7c`) | `e2e_6k_admitted_exact_spec` / `exact_match` |
| `rle_codec_standalone` | `specs/algorithms/rle_codec.wrela` | `cas_seed/domain_target_proofs/domains/RleCodecProof.lean` | RV64IM | raw : Bytes[0..1024], encoded : Array<RleRun>[0..512] | Narrowed standalone proof: bs.length <= 512 (encode) and (rleExpand runs).length <= 512 (decode), steps <= 24*len + 64; separate 29-word rle_encode.bin + 18-word rle_decode.bin | `cas_seed/domain_target_proofs/bins/rle_encode.bin` (29w, `3ff9223a8b`) | `standalone_6k_narrowed_proof` / `narrowed_or_adapted` |
| `ledger_tautology_regression` | `specs/machines/ledger.wrela` | `cas_seed/stage1_compiler/wrela_compiler.py` | RV64IM | param accounts = 4, state durable bal : Array<U64>[4], verbatim `invariant sum(bal) == sum(bal)` (TAUTOLOGY!), budget steps <= 128 | Stage-1 compiler emits 6-kernel-admitted RV64IM binary for 4-account transfer <= 128 steps, BUT invariant `sum(bal) == sum(bal)` is trivially true and does NOT enforce relational conservation `sum(bal') == sum(bal)` | — | `generator_6k_admitted` / `exact_match_to_tautological_spec` |
| `bytes_filter_e2e` | `specs/algorithms/bytes_filter.wrela` | `cas_seed/e2e_proofs/extended/bytes_filter/Solution.lean` | RV64IM | data : Bytes[1..1024], threshold : U8, out : Bytes[0..1024], budget steps <= 16*len(data)+32 | Exact match: data : Bytes[1..1024], order-preserving count/forall/exists, 15 words (60 B), cost 6n + 9 <= 16n + 32 (plus standalone BytesFilterProof.lean) | `cas_seed/e2e_proofs/extended/bytes_filter/prog.bin` (15w, `67b47f1c89`) | `e2e_6k_admitted_exact_spec` / `exact_match` |
| `ml_scorer_e2e` | `specs/algorithms/ml_scorer.wrela` | `cas_seed/e2e_proofs/extended/ml_scorer/Solution.lean` | RV64IM | features : Array<Fixed<1000>>[1..64] in [-10000, 10000], score : Fixed<1000> in [0, 1000], decision <= 1, 2-run Lipschitz hyper <= fixed_raw(50) for |f1[i]-f2[i]| <= fixed_raw(10), budget steps <= 32*len(features)+128 | Exact match: Array<Fixed<1000>>[1..64], clamped score [0..1000], decision threshold 500, 2-run Lipschitz <= 50, 26 words (104 B), cost 6n + 20 <= 32n + 128 (plus standalone MlScorerProof.lean) | `cas_seed/e2e_proofs/extended/ml_scorer/prog.bin` (26w, `7589d4f159`) | `e2e_6k_admitted_exact_spec` / `exact_match` |
| `sealed_auction_array_e2e` | `specs/machines/sealed_auction.wrela` | `cas_seed/e2e_proofs/extended/sealed_auction_array/Solution.lean` | RV64IM | Reference spec: bids : Map<U64, U64> secret (4-slot canonical cap in ExtendedSpec), recover within 1 steps, DeclassifyingNI, budget steps <= 256 | Adapted E2E variant uses `Array<U64>[4] secret` instead of `Map<U64, U64>`; 97 words (388 B), constant-time branchless bid & close, DeclassifyingNI, SelfStabilizing 1, cost <= 51 <= 256 (standalone SealedAuctionProof.lean also uses 4-slot bids) | `cas_seed/e2e_proofs/extended/sealed_auction_array/prog.bin` (97w, `5d05fc13f2`) | `e2e_6k_admitted_narrowed_variant` / `narrowed_or_adapted` |
| `dbsp_running_sum_compact_e2e` | `specs/streams/dbsp_running_sum.wrela` | `cas_seed/e2e_proofs/extended/dbsp_running_sum_compact/Solution.lean` | RV64IM | Reference spec: buckets = 64, delta : Array<DeltaEntry>[1..256] (keyed prefix sums), within 32*len(delta)+64 steps, budget <= 16*len(delta)+32 | Narrowed E2E variant: buckets = 4 (vs 64), keyed delta : Array<DeltaEntry>[1..256], top-level require/ensure, 26 words (104 B), cost 13n + 13 <= 16n + 64, within 32n + 96 steps; standalone DbspRunningSumProof.lean proves 1-bucket scalar accumulator over delta.length <= 256 | `cas_seed/e2e_proofs/extended/dbsp_running_sum_compact/prog.bin` (26w, `3ce204c319`) | `e2e_6k_admitted_narrowed_variant` / `narrowed_or_adapted` |
| `self_stab_counter_e2e` | `specs/machines/self_stab_counter.wrela` | `cas_seed/e2e_proofs/domains/self_stab_counter/Solution.lean` | RV64IM | MAX_COUNTER = 1000, 4-word state [counter, mirror, parity, clean], recover within 2 steps via scrub(), budget steps <= 96, effects <= 1 | Exact match: arbitrary 4-word corrupted state -> SelfStabilizing 2 via scrub(), 106 words (424 B), cost 57 <= 96 steps, <= 1 effect (plus standalone SelfStabCounterProof.lean) | `cas_seed/e2e_proofs/domains/self_stab_counter/prog.bin` (106w, `8ea53cdc65`) | `e2e_6k_admitted_exact_spec` / `exact_match` |
| `optics_pbr_cel_pixel_e2e` | `specs/streams/optics_pbr_cel.wrela` | `cas_seed/e2e_proofs/domains/optics_pbr_cel_pixel/Solution.lean` | RV64IM | Reference spec: TILE_PIXELS = 256 (4,884 input words > 2,048 IN_BASE; 2,305 output words > 1,024 OUT_BASE), cross-file vocab structs, out-of-scope palette invariant, self-referential `next frame_index = frame_index + 1` | Narrowed E2E single-pixel variant (39 input words, 12 output words, inline structs): 130 words (520 B), Fixed<65536>, Real +- 1/256, cost 130 <= 512 steps (standalone OpticsPbrCelProof.lean also proves single-sample fixed-point) | `cas_seed/e2e_proofs/domains/optics_pbr_cel_pixel/prog.bin` (130w, `0dcf20f46a`) | `e2e_6k_admitted_narrowed_variant` / `narrowed_or_adapted` |
| `rmq_pg_worker_standalone` | `specs/machines/rmq_pg_worker.wrela` | `cas_seed/extended_proofs/lean/RmqPgWorkerProof.lean` | RV64IM | processed_ids : Bitset<64>, processed_count : U64, msg_id < 64, extern Postgres/RabbitMQ, budget steps <= 512, effects <= 4 | Exact 64-message Bitset<64> dedup window, 40 words (160 B), cost <= 512, effects <= 4, commit-before-ACK trace safety under explicit extern [ASSUMED] contract | `cas_seed/extended_proofs/bins/rmq_pg_worker.bin` (40w, `df3ba945fd`) | `standalone_6k_exact_bounds` / `exact_match` |
| `online_bandit_standalone` | `specs/machines/online_bandit.wrela` | `cas_seed/extended_proofs/lean/OnlineBanditProof.lean` | RV64IM | 4 arms, weights in [-10000, 10000], step delta <= 100, MAX_PULLS = 10^9, budget steps <= 256 | Exact match: 4 arms, [-10000, 10000] clamp, |w'-w| <= 100, 69 words (276 B), cost <= 256 | `cas_seed/extended_proofs/bins/online_bandit.bin` (69w, `7cf6c846b6`) | `standalone_6k_exact_bounds` / `exact_match` |
| `randomized_select_standalone` | `specs/algorithms/randomized_select.wrela` | `cas_seed/extended_proofs/lean/RandomizedSelectProof.lean` | Model-level (no RV64 binary) | xs : Array<U64>[1..1024], k < len(xs), prob(exact) >= 1/1, budget expected_steps <= 12*len(xs)+32, budget steps <= 4*len(xs)*len(xs)+64, target(rv64ima_zkr) | NARROWED (model-level, no RV64 binary): rselect_las_vegas_prob_one (prob = 1) and rselect_worst_case_steps_bound (<= 4*n^2 + 64) hold for all xs; rselect_expectedStepsBound proves ExpectedStepsBound <= 12*n + 32 over uniform4Tapes ONLY for 1 <= len(xs) <= 25 (narrowed from 1..1024!), while quickselect_general_linear_expected_steps bounds the abstract recurrence quickselectRecurrence n <= 4*n <= 12*n + 32 for all n | — | `standalone_6k_model_proof_no_bin` / `narrowed_or_adapted` |
| `causal_pricing_standalone` | `specs/algorithms/causal_pricing.wrela` | `cas_seed/extended_proofs/lean/CausalPricingProof.lean` | Model-level (no RV64 binary) | SCM over ValidPricingExog (base_cost in [100..100000], price in [base_cost..10*base_cost], protected_group < 4, demand_signal in [0..10000]), interventional monotonicity + counterfactual fairness, budget steps <= 256, target(rv64ima_zkr) | Model-level SCM theorem over ValidPricingExog u (output bounds, interventional monotonicity, counterfactual fairness, zero protected causal effect); no compiled RV64 binary | — | `standalone_6k_model_proof_no_bin` / `exact_match_model_only` |
| `lift_v2_search_argmin` | `specs/algorithms/search_argmin.wrela` | `cas_seed/extended_proofs/lean/LiftV2ReceiptProof.lean` | RV64IM | xs : Array<U64>[1..1024], smallest_index tie, budget steps <= 10*len(xs)+10 | Exact match: Array<U64>[1..1024], 15 words (60 B), cost 6n + 3 <= 10n + 10, lifted TotalCorrect -> TotalCorrectLifted (also Stage-1 compiled in Pillar 6) | `cas_seed/extended_proofs/bins/search_argmin_v2.bin` (15w, `f493b3205e`) | `e2e_6k_admitted_exact_spec` / `exact_match` |
| `graph_shortest_path_standalone` | `specs/algorithms/graph_shortest_path.wrela` | `cas_seed/domain_target_proofs/domains/GraphShortestPathProof.lean` | RV64IM | GRAPH_N = 16 vertices, adj : Array<U64>[256], EDGE_INF = 10^9, MAX_EDGE_WEIGHT = 62500000, budget steps <= 4096 | NARROWED: fixed 4-node / 6-edge DAG topology (w01,w02,w21,w13,w23,w03 < 2^60), NOT general 16-node adj[256]! | `cas_seed/domain_target_proofs/bins/graph_shortest_path.bin` (25w, `11c7ef4318`) | `standalone_6k_narrowed_proof` / `narrowed_or_adapted` |
| `fixed_sqrt_standalone` | `specs/algorithms/fixed_sqrt.wrela` | `cas_seed/domain_target_proofs/domains/FixedSqrtProof.lean` | RV64IM | x : Fixed<65536>, 0 <= x <= 1_000_000 (MAX_INPUT_FIXED = 65536000000), eps in [1/32, 1], exact 1-ULP bracket out^2 <= x < (out + 1/65536)^2, |out^2 - x| <= (2*out + 1/65536)/65536 <= eps, monotone, budget steps <= 256 | Exact match over FULL [0, 1_000_000] domain (x <= 65536000000): fixed_sqrt_rv64_exact & fixed_sqrt_rv64_realBound prove exact 1-ULP bracket, exact ULP residual <= (2*out + 1/65536)/65536, uniform global bound <= 1/32, zero anchor, and steps <= 163 <= 256 (plus fixed_sqrt_monotone and bonus stricter fixed_sqrt_rv64_spec_precision proving <= 1/16384 on [0, 4.0]) | `cas_seed/domain_target_proofs/bins/fixed_sqrt.bin` (13w, `2848d9641b`) | `standalone_6k_exact_bounds` / `exact_match` |
| `acoustics_wave_standalone` | `specs/streams/acoustics_wave.wrela` | `cas_seed/domain_target_proofs/domains/AcousticsWaveProof.lean` | RV64IM | GRID_NODES = 64, CHUNK_SAMPLES = 64, PICKUP_NODE = 20, within 8192 steps | NARROWED: 8-node grid (k <= 7, N=6 interior cells), single wave step in 96 RV64IM steps (NOT 64-node / 64-sample chunk!) | `cas_seed/domain_target_proofs/bins/acoustics_wave.bin` (21w, `88866501a1`) | `standalone_6k_narrowed_proof` / `narrowed_or_adapted` |
| `session_escrow_standalone` | `specs/machines/session_escrow.wrela` | `cas_seed/domain_target_proofs/domains/SessionEscrowProof.lean` | RV64IM | INITIAL_TOTAL = 1000, 5 phases (INIT/FUNDED/SHIPPED/DISPUTED/RELEASED), 6 transitions, budget steps <= 256, effects <= 2 | Exact match: INITIAL_TOTAL = 1000, all 6 transitions + unknown-cmd rejection, steps <= 256, effects <= 2 | `cas_seed/domain_target_proofs/bins/session_escrow.bin` (116w, `e45e60e1d1`) | `standalone_6k_exact_bounds` / `exact_match` |
| `linear_dma_buffer_standalone` | `specs/targets/linear_dma_buffer.wrela` | `cas_seed/domain_target_proofs/domains/LinearDmaBufferProof.lean` | Model-level + ExtendedSpec linearity | DMA_SLOTS = 8, SLOT_CAP = 256 bytes, DMA_RING_BASE = 0x50000000 | Exact match: 8 disjoint 256-byte slots at 0x50000000 + quantitative LinearUsageOk.exactly_once; no standalone RV64 binary | — | `standalone_6k_model_proof_no_bin` / `exact_match_model_only` |
| `delegated_cert_standalone` | `specs/machines/delegated_cert.wrela` | `cas_seed/domain_target_proofs/domains/DelegatedCertProof.lean` | Model-level (Stratified reflection level 0 -> 1) | Stratified level 1 gateway verifying level 0 routing certificate | Model-level stratified reflection depth 0 < 1 anti-paradox + fallback soundness; no RV64 binary | — | `standalone_6k_model_proof_no_bin` / `exact_match_model_only` |
| `reversible_swap_target` | `specs/targets/reversible_swap.wrela` | `cas_seed/domain_target_proofs/targets/ReversibleSwapProof.lean` | WrelaTargets.Domains.Reversible (Janus-like reversible) | U64 pair XOR-swap, erased_bits == 0 | Exact match: zero erased bits, exact involution/bijection over all U64 pairs | — | `standalone_6k_target_plugin` / `exact_match` |
| `crn_majority_target` | `specs/targets/crn_majority.wrela` | `cas_seed/domain_target_proofs/targets/CrnMajorityProof.lean` | WrelaTargets.Domains.PopulationCrn | POP_SIZE = 64 agents (3-state approximate majority CRN) | Exact match: mass conservation (POP_SIZE=64) & bias invariant for arbitrary finite populations | — | `standalone_6k_target_plugin` / `exact_match` |
| `cheri_compartment_target` | `specs/targets/cheri_compartment.wrela` | `cas_seed/domain_target_proofs/targets/CheriCompartmentProof.lean` | WrelaTargets.Isa.CheriRv64 | COMP_A_BASE = 0x60000000, COMP_B_BASE = 0x70000000, COMP_SIZE = 65536 | Exact match: 64 KiB disjoint compartments, monotonic capability derivation & tag-clearing | — | `standalone_6k_target_plugin` / `exact_match` |
| `zk_commit_proof_target` | `specs/algorithms/zk_commit_proof.wrela` | `cas_seed/domain_target_proofs/targets/ZkCommitProof.lean` | WrelaCore.Core.HyperProbReflect (ZK hiding model) | Finite Pedersen/XOR-mask commitment completeness + zero TV distance witness hiding | Exact match in finite commitment model (zero total variation distance) | — | `standalone_6k_model_proof_no_bin` / `exact_match_model_only` |
| `thermostat_ode_target` | `specs/targets/thermostat_ode.wrela` | `cas_seed/domain_target_proofs/targets/ThermostatOdeProof.lean` | WrelaTargets.Isa.HybridOde | Rational interval-arithmetic thermostat safety envelope | Exact match: rational flow enclosure & infinite-horizon nominal safety envelope | — | `standalone_6k_target_plugin` / `exact_match` |
| `spiking_coincidence_target` | `specs/targets/spiking_coincidence.wrela` | `cas_seed/domain_target_proofs/targets/SpikingCoincidenceProof.lean` | WrelaTargets.Isa.Spiking | Coincidence window = 1 tick, refractory firing rate cap <= 10 spikes/window | Exact match: causal coincidence iff, bounded firing rate cap = 10 | — | `standalone_6k_target_plugin` / `exact_match` |
| `quantum_bell_dj_target` | `specs/targets/quantum_bell_dj.wrela` | `cas_seed/domain_target_proofs/targets/QuantumBellDjProof.lean` | WrelaTargets.Isa.Quantum | 1-qubit Deutsch-Jozsa + 2-qubit Bell state over exact dyadic/Z[1/sqrt(2)] amplitudes + no-cloning | Exact match: exact algebraic unitarity, Bell state, 1-qubit DJ, and no-cloning theorem | — | `standalone_6k_target_plugin` / `exact_match` |
| `sechw_enclave_suite` | `specs/targets/sec_hw_enclave.wrela` | `cas_seed/security_uc_proofs/lean/SecHwVerifiedProof.lean` | WrelaTargets.Domains.SecHw (RV64 + speculative/NVM/attestation model) | SLH len <= 2048 bytes, WAL persist_barrier crash atomicity, SHA-256 + 62-bit safe-prime Schnorr algebraic attestation model | SLH speculative NI for len <= 2048; WAL atomic/durable; NIST SHA-256 KATs + 62-bit safe-prime algebraic DLOG model (explicitly notes >=256-bit prime needed for production DLOG hardness) | — | `standalone_6k_target_plugin` / `exact_match_model_only` |
| `uc_bft_suite` | `specs/machines/bft_payment_cluster.wrela` | `cas_seed/security_uc_proofs/lean/UcBftVerifiedProof.lean` | WrelaTargets.Domains.UC | N=4 replicas, f=1 Byzantine faulty (3f+1 quorum), UC composition, Vickrey incentive compatibility | General 3f+1 BFT quorum intersection + blame, 2-layer UC transitivity, Vickrey truthfulness (plus live 1,000-tick cluster DST in Pillar v4-3) | — | `standalone_6k_target_plugin` / `exact_match_model_only` |
| `nvme_dma_suite` | `specs/targets/linear_dma_buffer.wrela` | `cas_seed/security_uc_proofs/lean/NvmeDmaVerifiedProof.lean` | WrelaTargets.Devices.Nvme | Linear DMA ownership + NVMe Flush durability | Race-free linear DMA execution + NVMe Flush durability (target plugin model) | — | `standalone_6k_target_plugin` / `exact_match_model_only` |
| `baremetal_virtio_os_generator` | `specs/targets/baremetal_virtio_os.wrela` | `cas_seed/baremetal/gen_baremetal_os.py` | RV64Priv (M/S/U + Sv39 + VirtIO-MMIO + UART16550) | Sv39 W^X page tables, disjoint guest PPN isolation, VirtIO-blk DMA, live qemu-system-riscv64 -machine virt boot | Generates BaremetalOsProof.lean + ELF64 kernel binary dynamically in Pillar v5-1, verified across 6/6 kernels & booted live on qemu-system-riscv64 | — | `generator_6k_admitted` / `exact_match` |
| `payment_gateway_compose_generator` | `specs/machines/payment_gateway.wrela` | `cas_seed/payment_gateway/gen_payment_gateway.py` | RV64IM | compose gw_seats (64 seats) + gw_ledger (4 accounts), max_hops = 4, budget steps <= 512, effects <= 4 | Generates BOTH modular and fused RV64IM binaries + 6-kernel proofs in Pillar 13, exact match to compose spec (steps <= 512, effects <= 4) | — | `generator_6k_admitted` / `exact_match` |
| `isa_ext_zbb_seats_and_rvv_dot` | `specs/machines/seats.wrela` | `cas_seed/isa_ext/gen_zbb_seats.py` | RV64IM+Zbb (seats) and RV64IM+RVV 1.0 (dot_product) | seats: Bitset<64>, budget steps <= 128; dot_product: a, b : Array<U64>[1..512], len(a) == len(b), budget steps <= 16*len(a)+24 | Exact match: Zbb cpop/ctz seats (35w, 18 steps <= 128) strictly dominates scalar RV64IM baseline (59w, 38 steps); RVV 1.0 vle64/vmul/vadd dot_product (n in [1..512], <= 16n+24) strictly dominates scalar loop, admitted 6/6 in Pillar v3-2 (scalar baselines also Stage-1 admitted in Pillars 6 & 8) | — | `generator_6k_admitted` / `exact_match` |
| `array_contains_stage1` | `specs/algorithms/array_contains.wrela` | `cas_seed/stage1_compiler/wrela_compiler.py` | RV64IM | xs : Array<U64>[1..1024], target : U64, found <= 1, (found == 1) <-> (exists j in 0..len(xs): xs[j] == target), budget steps <= 10*len(xs)+10 | Exact match: Stage-1 compiler (compile_contains_standalone / compile_contains_stdlib) emits RV64IM binary + 6-kernel proof in Pillar 6 (and MDL distill Pillar 10), cost 4n + 4 <= 10n + 10 | — | `generator_6k_admitted` / `exact_match` |
| `search_argmax_stage1` | `specs/algorithms/search_argmax.wrela` | `cas_seed/stage1_compiler/wrela_compiler.py` | RV64IM | xs : Array<U64>[1..1024], idx < len(xs), forall j in 0..len(xs): xs[j] <= xs[idx], tie smallest_index, budget steps <= 10*len(xs)+10 | Exact match: Stage-1 compiler (compile_extremum_fast_standalone / stdlib) emits RV64IM binary + 6-kernel proof in Pillar 6 (and MDL distill Pillar 10), cost 6n + 3 <= 10n + 10 | — | `generator_6k_admitted` / `exact_match` |
| `is_sorted_stage1` | `specs/algorithms/is_sorted.wrela` | `cas_seed/stage1_compiler/wrela_compiler.py` | RV64IM | xs : Array<U64>[1..1024], ok <= 1, (ok == 1) <-> (forall i, j >= i: xs[i] <= xs[j]), budget steps <= 12*len(xs)+16 | Exact match: Stage-1 compiler (compile_is_sorted_standalone / compile_is_sorted_stdlib) emits RV64IM binary + 6-kernel proof in Pillar 8 (and MDL distill Pillar 10), cost 5n + 2 <= 12n + 16 | — | `generator_6k_admitted` / `exact_match` |
| `binary_search_stage1` | `specs/algorithms/binary_search.wrela` | `cas_seed/stage1_compiler/wrela_compiler.py` | RV64IM | xs : Array<U64>[1..1024] sorted, target : U64, idx <= len(xs), sublinear budget steps <= 16*log2(len(xs))+32 | Exact match: Stage-1 compiler (compile_binary_search) emits 17-word O(log n) RV64IM binary + 6-kernel proof in Pillar 8, cost 10*log2(n) + 14 <= 16*log2(n) + 32 | — | `generator_6k_admitted` / `exact_match` |
| `rate_limiter_stage1` | `specs/machines/rate_limiter.wrela` | `cas_seed/stage1_compiler/wrela_compiler.py` | RV64IM | param cap = 100, durable tokens : U64 = 100, ephemeral last_tick : U64 = 0, invariant tokens <= cap, consume/refill handlers, budget steps <= 128 | Exact match: Stage-1 compiler (compile_rate_limiter) emits 28-word RV64IM binary + 6-kernel proof in Pillar 8 (and runtime Pillar 12), cost 21 <= 128 | — | `generator_6k_admitted` / `exact_match` |
| `echo_ledger_stage1` | `specs/machines/echo_ledger.wrela` | `cas_seed/stage1_compiler/wrela_compiler.py` | RV64IM | param accounts = 4, durable bal : Array<U64>[4] = [100, 50, 0, 0], ordered tcp_send/set_timer effects, transfer/balance handlers, budget steps <= 256, effects <= 2 | Exact match: Stage-1 compiler (compile_echo_ledger) emits 60-word effectful RV64IM binary + 6-kernel proof in Pillar 11 (and runtime Pillars 12 / v4-3), cost 5*accounts + 37 = 57 <= 256, effects <= 2 | — | `generator_6k_admitted` / `exact_match` |
| `stage2_k1_checker_and_c_compiler` | `cas_seed/stage2/k1_checker.wrela.spec` | `cas_seed/stage2/gen_k1_checker.py` | RV64IM | 8 pure procgen families (Argmin, Argmax, Contains, FirstIndex, CountPred, SumMod64, DotProduct, BinarySearch), Array<U64>[1..1024] | 6-kernel-verified K1.bin (CheckerSound) & C.bin (CompilerSound) admitted into heads/checker & heads/compiler in Pillars v4-1 / v4-2 | — | `generator_6k_admitted` / `exact_match` |
| `refute_e2e_suite` | `cas_seed/cheats/extended/impossible_spec.wrela` | `cas_seed/e2e_proofs/extended/refute_impossible_spec/Solution.lean` | Universal (all RV64IM programs) | 4 unsatisfiable / Garden-of-Eden specs (impossible_pigeonhole, garden_of_eden, impossible_bytes [2..2], impossible_sealed_auction_map) | All 4 formally refuted across 6/6 kernels via live `wrela refute` -> `.cas/heads/refutation/<behavior_id>` in Pillar v3-6 | — | `refuted_6k` / `impossible_spec` |

### 4.3 Trusted Lean Modules (`lean/core/` & `lean/targets/`)

| Module Path | Tier | Lines | Public Defs/Structs/Inds | Public Theorems | SHA-256 (12-hex) |
|---|---|---:|---:|---:|---|
| `lean/core/WrelaCore/Constitution/Bridge.lean` | Tier 0A | 3737 | 85 | 44 | `2a5084cf4663` |
| `lean/core/WrelaCore/Constitution/Defaults.lean` | Tier 0A | 564 | 9 | 25 | `4fa2f689d0cb` |
| `lean/core/WrelaCore/Constitution/ExtendedSpec.lean` | Tier 0A | 8972 | 280 | 49 | `79c8389a0373` |
| `lean/core/WrelaCore/Constitution/Lift.lean` | Tier 0A | 1785 | 51 | 40 | `52b2891a8996` |
| `lean/core/WrelaCore/Constitution/SpecBridge.lean` | Tier 0A | 1742 | 38 | 47 | `107a05105747` |
| `lean/core/WrelaCore/Core/DataAndStreams.lean` | Tier 0A | 2092 | 105 | 118 | `5f83a9b8abb3` |
| `lean/core/WrelaCore/Core/HyperProbReflect.lean` | Tier 0A | 4129 | 131 | 105 | `ddfc8a4baabd` |
| `lean/core/WrelaCore/Core/RelationsAndOwnership.lean` | Tier 0A | 2445 | 88 | 90 | `7064d4348350` |
| `lean/core/WrelaCore/Grammar.lean` | Tier 0A | 4634 | 196 | 14 | `823d5bfa4953` |
| `lean/core/WrelaCore/Isa/Rv64.lean` | Tier 0A | 5524 | 110 | 150 | `e48b72cf38d6` |
| `lean/core/WrelaCore/Semantics.lean` | Tier 0A | 2388 | 110 | 38 | `367bdc52db1b` |
| `lean/core/WrelaCore.lean` | Tier 0A | 5 | 0 | 0 | `d3e019551603` |
| `lean/targets/WrelaTargets/Devices/ITree.lean` | Tier 0B | 760 | 26 | 17 | `663f49351856` |
| `lean/targets/WrelaTargets/Devices/Nvme.lean` | Tier 0B | 3195 | 78 | 35 | `67d11f4bfc13` |
| `lean/targets/WrelaTargets/Devices/Uart16550.lean` | Tier 0B | 313 | 28 | 8 | `b7d1f6b7a371` |
| `lean/targets/WrelaTargets/Devices/VirtioBlk.lean` | Tier 0B | 3466 | 134 | 36 | `ad0eeec850d9` |
| `lean/targets/WrelaTargets/Domains/Physics.lean` | Tier 0B | 3929 | 98 | 78 | `1264c2a15b94` |
| `lean/targets/WrelaTargets/Domains/PhysicsBridge.lean` | Tier 0B | 446 | 7 | 5 | `c2daa5ba5a46` |
| `lean/targets/WrelaTargets/Domains/PopulationCrn.lean` | Tier 0B | 1318 | 43 | 43 | `d856543ed1b7` |
| `lean/targets/WrelaTargets/Domains/Reversible.lean` | Tier 0B | 1445 | 22 | 35 | `d8e9c81f9d00` |
| `lean/targets/WrelaTargets/Domains/SecHw.lean` | Tier 0B | 4927 | 125 | 60 | `04ef2c068791` |
| `lean/targets/WrelaTargets/Domains/UC.lean` | Tier 0B | 6742 | 160 | 76 | `1a36b1c2acc6` |
| `lean/targets/WrelaTargets/Isa/CheriRv64.lean` | Tier 0B | 2294 | 44 | 42 | `48bdc732ef95` |
| `lean/targets/WrelaTargets/Isa/Dataflow.lean` | Tier 0B | 2351 | 53 | 54 | `dfa32630af4c` |
| `lean/targets/WrelaTargets/Isa/HybridOde.lean` | Tier 0B | 4336 | 94 | 114 | `9b03a04fd84a` |
| `lean/targets/WrelaTargets/Isa/IsingPbit.lean` | Tier 0B | 3315 | 96 | 123 | `2f6a95a2adcd` |
| `lean/targets/WrelaTargets/Isa/Quantum.lean` | Tier 0B | 3111 | 69 | 102 | `6eb4df6b7940` |
| `lean/targets/WrelaTargets/Isa/Rv64Priv.lean` | Tier 0B | 2855 | 186 | 57 | `cf5f38fdfda2` |
| `lean/targets/WrelaTargets/Isa/Rv64WeakMem.lean` | Tier 0B | 193 | 5 | 5 | `ad3f0bc3f7b7` |
| `lean/targets/WrelaTargets/Isa/Simt.lean` | Tier 0B | 2620 | 69 | 47 | `cfd4b3529446` |
| `lean/targets/WrelaTargets/Isa/Spiking.lean` | Tier 0B | 1128 | 31 | 13 | `db8ec592d02b` |

### 4.4 Notable Baseline Findings for Wave 0 / Wave 1 Planning

1. **100% historical digest traceability for `.wrela` specs:** All 41 files under `specs/` and all 23 `.wrela` files under `cas_seed/` (plus all 6 `.wrela.cheat` and 2 `.wrela.spec` files — 72/72 total) match pre-PR-6 commit `f833819` by exact SHA-256 / git blob digest (221/241 total `specs/` + `cas_seed/` files match by exact blob digest; the remaining 20 scripts/docs map cleanly via PR-6 git rename history).
2. **Exact identity parity:** Pure-Python recomputation of `wrela.kernel_id.v4` (`3748e05cb33b...`, 43 files), `wrela.target_cone.v1` empty cone (`0f1159d2c6f0...`), and `wrela.runtime_id.v1` (`cb968d900a75...`, 6 files) matches live `wrela kernel-id --json` on `wrela-aws-heavy` bit-for-bit.
3. **Six real spec-vs-proof bound gaps exposed by actual theorem inspection** (beyond the 3 mandatory regressions):
   - `specs/streams/optics_pbr_cel.wrela` (`TILE_PIXELS=256`, 4,884 in / 2,305 out words) overflows flat-memory RV64 ABI windows (`IN_BASE` 2,048w / `OUT_BASE` 1,024w) and has cross-file vocab/scope issues; E2E proves 1-pixel `optics_pbr_cel_pixel.wrela`.
   - `specs/streams/dbsp_running_sum.wrela` (`buckets=64`, keyed `Array<DeltaEntry>[1..256]`) vs E2E `dbsp_running_sum_compact.wrela` (`buckets=4`, keyed `Array<DeltaEntry>[1..256]`) and standalone `DbspRunningSumProof.lean` (1-bucket scalar accumulator `<= 256`).
   - `specs/machines/sealed_auction.wrela` (`Map<U64, U64>`, 4-slot canonical cap) vs E2E `sealed_auction_array.wrela` (`Array<U64>[4]`).
   - `specs/algorithms/graph_shortest_path.wrela` (`GRAPH_N=16`, `adj[256]`) vs standalone `GraphShortestPathProof.lean` (fixed 4-node / 6-edge DAG).
   - `specs/streams/acoustics_wave.wrela` (`GRID_NODES=64`, `CHUNK_SAMPLES=64`) vs standalone `AcousticsWaveProof.lean` (8-cell single step).
   - `specs/algorithms/randomized_select.wrela` (`xs : Array<U64>[1..1024]`, `expected_steps <= 12*len(xs)+32`, `steps <= 4*len(xs)^2+64`): `rselect_expectedStepsBound` proves `ExpectedStepsBound <= 12*n + 32` over `uniform4Tapes` only for `1 <= len(xs) <= 25` (while `quickselect_general_linear_expected_steps` bounds the abstract recurrence `quickselectRecurrence n <= 4*n <= 12*n + 32` for all `n`), with no compiled RV64 binary.
   - _(Note: `specs/algorithms/fixed_sqrt.wrela` is an exact full-domain match: `FixedSqrtProof.lean` proves both exact 1-ULP residual `<= (2*out + 1/65536)/65536` and uniform `<= 1/32` over the entire `[0, 1_000_000]` domain in `<= 163 <= 256` steps via `fixed_sqrt_rv64_realBound`, plus a bonus stricter `<= 1/16384` bound on `[0, 4.0]` via `fixed_sqrt_rv64_spec_precision`.)_
4. **Legacy `heads/stdlib` migration surface (`PX-10`):** `HeadSlot::Stdlib` currently stores distilled Lean proof libraries (`StdlibManifest` / `ReceiptKind::StdlibAdmission`) across 12 Rust source/test files (`cas_write.rs`, `cas/mod.rs`, `cas/records.rs`, `wrela-admit/src/main.rs`, `wrela-policy/src/cas_admin.rs`, `wrela-cli`, and tests).

