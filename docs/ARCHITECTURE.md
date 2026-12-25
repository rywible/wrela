# Wrela architecture

Wrela separates the specification of what a program must compute from how an implementation computes it.

## Trust boundary

Everything in Git under the trusted computing base is human-audited and read-only to untrusted agents:

- `Wrela/Isa/Rv64.lean`: owned RV64IM 64-bit RISC-V semantics over raw 32-bit machine words, with `encode`, `decode`, a proved `decode_encode` round-trip theorem, byte-exact little-endian memory, and a four-axis monotone `CostVec` (`alu`, `mem`, `branch`, `mulDiv`). Validated differentially against `qemu-riscv64`.
- `Wrela/Semantics.lean`: pure mathematical denotational semantics of `WrelaSpec` with zero imports of `Wrela.Isa.Rv64`, plus general `NonVacuous` theorems.
- `Wrela/Constitution/Defaults.lean` and `Wrela/Constitution/Bridge.lean`: ambient constitutional guarantees, the flat-memory ABI bridge connecting `Wrela.Semantics` to `Wrela.Isa.Rv64`, `TotalCorrect`, `WithinBudget`, `NonVacuous`, and `CheckerSound` for future verified checkers.
- `wrela/GRAMMAR.md` and `wrela/defaults.wrela`: surface grammar, ABI contract, and ambient defaults.
- `crates/wrela-spec/`: zero-dependency `#![forbid(unsafe_code)]` Rust frontend (lexer, parser, typechecker, non-vacuity and dead-guard precheck, `BehaviorId`/`DeployId`, controlled-English audit projection, Lean challenge emitter).
- `crates/wrela-gate/`: zero-dependency `#![forbid(unsafe_code)]` Rust gatekeeper and CLI (`wrela`).

Everything outside Git lives in the content-addressed store (`.cas/`), split into two explicit top-level trees:

- `.cas/verified/` (gatekeeper-only writes; every object has passed six-kernel verification or a proved `K1.bin` checker with an `InstallRecord` bound to `kernel_identity_digest()`):
  - `.cas/verified/objects/<sha256>`: proved `prog.bin`, `K1.bin`, Stage-2 proved `C.bin`, specs, and proof exports.
  - `.cas/verified/receipts/<sha256>.json`: immutable admission receipts and chained `InstallRecord` lineage (`prev_record_digest`).
  - `.cas/verified/heads/app/<behavior_id>`: active proved RV64IM binary heads (`wrela run` executes binaries only from `.cas/verified/`).
  - `.cas/verified/heads/archive/<behavior_id>`: MAP-Elites structural diversity archive and 5-axis Pareto frontier over verified receipts.
  - `.cas/verified/heads/checker/<id>`: proved fast checkers (`CheckerSound`).
  - `.cas/verified/heads/compiler`: optional Stage-2 formally proved compiler (`CompilerSound`).
  - `.cas/verified/heads/stdlib`: proved distilled Lean lemma index.
- `.cas/unverified/` (agent workspace; zero soundness trust; safe to prune independently and ready for read-only/read-write OS sandboxing):
  - `.cas/unverified/staging/`: draft binaries, failed proofs, and compiler temporary outputs before `wrela admit`.
  - `.cas/unverified/compilers/`: Stage-1 untrusted compilers empirically ranked by `wrela eval-compiler`, plus the active Stage-1 compiler pointer (`wrela compile` dispatches here when no Stage-2 verified compiler is active, then pipes outputs through `wrela admit` into `.cas/verified/`).
  - `.cas/unverified/tools/`: untrusted search indices, caches, and helper artifacts.

The folder split is additive defense-in-depth alongside cryptographic verification. Every read from `.cas/verified/` still verifies SHA-256 content digests, `InstallRecord` hash chains (`prev_record_digest`), and `kernel_identity_digest()`.

## Verification pipeline

1. `wrela check-spec <file.wrela>` parses, typechecks, rejects dead guards or vacuous domains, prints `BehaviorId`, `DeployId`, and the controlled-English audit reading.
2. `wrela compile <file.wrela>` dispatches to `.cas/verified/heads/compiler` if a Stage-2 proved compiler is active, otherwise to the active Stage-1 untrusted compiler under `.cas/unverified/compilers/`, writing draft outputs (`prog.bin`, `cost.txt`, `Solution.lean`) into `.cas/unverified/staging/`.
3. `wrela admit` exports cone-filtered NDJSON with Lean's 29 required kernel-special constants, writes `Challenge.lean` binding the exact words of `prog.bin` and the exact `LinearCostBound`, and runs `lake comparator --paranoid --json --from-export` inside `bwrap`. All six independent kernels (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) must accept with only `{propext, Quot.sound, Classical.choice}`.
4. Accepted artifacts are written atomically to `.cas/verified/objects/<sha256>` with immutable `InstallRecord` receipts in `.cas/verified/receipts/` linked by `prev_record_digest` and bound to `kernel_identity_digest()`.
5. `wrela run` verifies SHA-256 integrity, `InstallRecord` lineage, and `kernel_identity_digest()`, wraps the exact verified bytes of `prog.bin` from `.cas/verified/` in a static ELF64 image, and executes it on `qemu-riscv64`.

## Anti-goodharting policy (`policy.rs`)

Policy lives outside the constitution so tuning promotion rules does not alter `kernel_id`:

- Monotone runtime dominance: promoting a new active head under `.cas/verified/heads/app/` requires `new_cost <= old_cost` on every axis of `(alu, mem, branch, mulDiv)` and strict improvement on at least one axis.
- MAP-Elites diversity archive: preserves top verified implementations per structural niche (`control_style`, `isa_profile`, `size_bucket`, `reuse_bucket`) alongside the 5-axis Pareto frontier under `.cas/verified/heads/archive/`.
- Held-out procedural evaluation (`wrela eval-compiler`): generates fresh unseen `.wrela` specs with random bounds, comparators, and tie policies so lookup-table compilers fail, ranking Stage-1 compilers under `.cas/unverified/compilers/`.
- Wake-Sleep lemma distillation (`wrela distill`): admits shared proof libraries into `.cas/verified/heads/stdlib` only when they strictly reduce total description length across at least two distinct verified specs (`size(L) + sum(own_size(P'_i)) < sum(own_size(P_i))`).

## Stage 1 and Stage 2 checker evolution

Stage 1 uses Lean's six paranoid kernels as the root checker (`--checker root`) while untrusted compilers in `.cas/unverified/compilers/` compete and evolve freely. The gatekeeper also provides `wrela admit-checker`, `.cas/verified/heads/checker/<id>`, `.cas/verified/heads/compiler`, and `--checker <k1_hash>` backed by `CheckerSound` in `Wrela/Constitution/Bridge.lean`, ready for Stage 2 when verified fast checkers or verified compilers are proved sound against the root kernel.
