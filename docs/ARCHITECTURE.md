# Wrela architecture (v2)

Wrela separates the specification of what a program must compute from how an implementation computes it.

## Trust boundary

Everything in Git under the trusted computing base is human-audited and read-only to untrusted agents:

- `Wrela/Isa/Rv64.lean`: owned RV64IM 64-bit RISC-V semantics over raw 32-bit machine words, with `encode`, `decode`, proved `decode_encode` and `encode_decode` round-trip theorems, `IALIGN=32`, byte-exact little-endian memory (`IN_BASE`, `OUT_BASE`, `EFFECT_BASE`, `SCRATCH_BASE`), and a four-axis monotone `CostVec` (`alu`, `mem`, `branch`, `mulDiv`). Validated differentially against `qemu-riscv64`.
- `Wrela/Semantics.lean`: pure mathematical open-world denotational semantics (`WExpr`, `WPred`, `WrelaSpec.pure`, `WrelaSpec.machine`, `WrelaSpec.compose`) with zero imports of `Wrela.Isa.Rv64`, plus inherent pointwise and per-handler `specNonVacuous`.
- `Wrela/Constitution/Defaults.lean` and `Wrela/Constitution/Bridge.lean`: ambient constitutional guarantees (`exact_effect_order`, `atomic_snapshot`), unified `CostBound`, flat-memory and relocatable ABI (`RelocatableFrame`, `TotalCorrectAtFrame`, `RelocatableContract`, `relocatable_call_lemma`), `TotalCorrect`, `WithinBudget`, `NonVacuous`, `CheckerSound`, and `CompilerSound`.
- `wrela/GRAMMAR.md` and `wrela/defaults.wrela`: surface grammar, ABI contract, and ambient defaults.
- `crates/wrela-spec/`: zero-dependency `#![forbid(unsafe_code)]` Rust frontend (lexer, parser, typechecker, compose router/cycle validator, dead-guard precheck, `BehaviorId`/`DeployId`, controlled-English audit projection, direct open-world Lean AST and `Challenge.lean` emitter).
- `crates/wrela-gate/`: zero-dependency `#![forbid(unsafe_code)]` Rust gatekeeper, host runtime (`wrela serve`), deterministic simulation tester (`wrela dst`), and CLI (`wrela`).

Everything outside Git lives in the content-addressed store (`.cas/`), split into two explicit top-level trees:

- `.cas/verified/` (gatekeeper-only writes; every object has passed six-kernel verification or a proved `K1.bin` checker with an `InstallRecord` bound to `kernel_identity_digest()`):
  - `.cas/verified/objects/<sha256>`: proved `prog.bin`, `K1.bin`, Stage-2 proved `C.bin`, specs, and proof exports.
  - `.cas/verified/receipts/<sha256>.json`: immutable admission receipts and chained `InstallRecord` lineage (`prev_record_digest`).
  - `.cas/verified/heads/app/<behavior_id>`: active proved RV64IM binary heads (`wrela run`, `wrela serve`, and `wrela dst` execute binaries only from `.cas/verified/`).
  - `.cas/verified/heads/archive/<behavior_id>`: MAP-Elites structural diversity archive (including `CompositionStyle::Standalone | Modular | Fused`) and 5-axis Pareto frontier over verified receipts.
  - `.cas/verified/heads/checker/<id>`: proved fast checkers (`CheckerSound`).
  - `.cas/verified/heads/compiler`: optional Stage-2 formally proved compiler (`CompilerSound`).
  - `.cas/verified/heads/stdlib`: verified multi-module distilled Lean library DAG (`StdlibManifest.modules`).
- `.cas/unverified/` (agent workspace; zero soundness trust; safe to prune independently and ready for read-only/read-write OS sandboxing):
  - `.cas/unverified/staging/`: draft binaries, failed proofs, and compiler temporary outputs before `wrela admit`.
  - `.cas/unverified/compilers/`: Stage-1 untrusted compilers empirically ranked by `wrela eval-compiler`, plus the active Stage-1 compiler pointer.
  - `.cas/unverified/tools/`: untrusted search indices, caches, and helper artifacts.

The folder split is additive defense-in-depth alongside cryptographic verification. Every read from `.cas/verified/` still verifies SHA-256 content digests, `InstallRecord` hash chains (`prev_record_digest`), `sandboxed == true`, and `kernel_identity_digest()`.

## Verification and host execution pipeline

1. `wrela check-spec <file.wrela>` parses, typechecks, validates `compose` routing and port signatures, rejects dead guards or zero budgets, prints `BehaviorId`, `DeployId`, and the controlled-English audit reading.
2. `wrela compile <file.wrela>` dispatches to `.cas/verified/heads/compiler` if a Stage-2 proved compiler is active, otherwise to the active Stage-1 untrusted compiler under `.cas/unverified/compilers/` inside a `bwrap` sandbox, writing draft outputs (`prog.bin`, `cost.txt`, `Solution.lean`) into `.cas/unverified/staging/`.
3. `wrela admit` exports cone-filtered NDJSON with Lean's 29 required kernel-special constants, writes `Challenge.lean` binding the exact words of `prog.bin` and the exact `CostBound`, and runs `lake comparator --paranoid --json --from-export` inside `bwrap`. All six independent kernels (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) must accept with only `{propext, Quot.sound, Classical.choice}`, proving `TotalCorrect`, `WithinBudget`, and inherent pointwise or per-handler `NonVacuous`.
4. Accepted artifacts are written atomically to `.cas/verified/objects/<sha256>` with immutable `InstallRecord` receipts in `.cas/verified/receipts/` linked by `prev_record_digest` and bound to `kernel_identity_digest()` (`wrela.kernel_id.v2`).
5. `wrela run` executes a single verified call on `qemu-riscv64` inside `bwrap`.
6. `wrela serve` runs a verified stateful or composed binary over NDJSON streams or local TCP sockets, verifying capabilities against an explicit JSON allowlist and committing `durable` state (`fsync`) strictly before firing outbound effects (`EFFECT_BASE`).
7. `wrela dst` runs deterministic fault-injection simulation (packet drops, reorderings, duplicates, timer skew, and pre/post-`fsync` crash recovery) against the real verified RV64IM binary across reproducible seeds.

## Anti-goodharting policy (`policy.rs`)

Policy lives outside `kernel_id` so tuning promotion rules does not alter the mathematical TCB:

- Monotone runtime dominance: promoting a new active head under `.cas/verified/heads/app/` requires `new_cost <= old_cost` on every axis of `(alu, mem, branch, mulDiv)` across the representative and `[min_n, max_n]` domain, with strict improvement on at least one axis.
- MAP-Elites diversity archive: preserves top verified implementations per structural niche (`control_style`, `isa_profile`, `size_bucket`, `reuse_bucket`, `composition_style`) alongside the 5-axis Pareto frontier under `.cas/verified/heads/archive/`.
- Held-out procedural evaluation (`wrela eval-compiler`): generates fresh unseen `.wrela` specs with random bounds, comparators, and tie policies so lookup-table compilers fail, ranking Stage-1 compilers under `.cas/unverified/compilers/`.
- Wake-Sleep lemma distillation (`wrela distill`): admits shared proof libraries into `.cas/verified/heads/stdlib` (supporting multi-module `--append` DAGs and parallel `--jobs <N>`) only when they pass 6-kernel verification and strictly reduce total description length across at least two distinct verified specs.
