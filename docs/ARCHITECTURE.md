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

Everything outside Git lives in the content-addressed store (`.cas/`) and is untrusted until verified.

## Verification pipeline

1. `wrela check-spec <file.wrela>` parses, typechecks, rejects dead guards or vacuous domains, prints `BehaviorId`, `DeployId`, and the controlled-English audit reading.
2. `wrela compile <file.wrela>` dispatches to the active untrusted compiler in `.cas/heads/compiler`, which produces raw RV64IM machine words (`prog.bin`), a claimed `LinearCostBound`, and a Lean proof module.
3. `wrela admit` exports cone-filtered NDJSON with Lean's 29 required kernel-special constants, writes `Challenge.lean` binding the exact words of `prog.bin` and the exact `LinearCostBound`, and runs `lake comparator --paranoid --json --from-export` inside `bwrap`. All six independent kernels (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) must accept with only `{propext, Quot.sound, Classical.choice}`.
4. Accepted artifacts are written atomically to `.cas/objects/<sha256>` with immutable `InstallRecord` receipts linked by `prev_record_digest` and bound to `kernel_identity_digest()`.
5. `wrela run` wraps the exact verified bytes of `prog.bin` in a static ELF64 image and executes it on `qemu-riscv64`.

## Anti-goodharting policy (`policy.rs`)

Policy lives outside the constitution so tuning promotion rules does not alter `kernel_id`:

- Monotone runtime dominance: promoting a new active head requires `new_cost <= old_cost` on every axis of `(alu, mem, branch, mulDiv)` and strict improvement on at least one axis.
- MAP-Elites diversity archive: preserves top verified implementations per structural niche (`control_style`, `isa_profile`, `size_bucket`, `reuse_bucket`) alongside the 5-axis Pareto frontier.
- Held-out procedural evaluation (`wrela eval-compiler`): generates fresh unseen `.wrela` specs with random bounds, comparators, and tie policies so lookup-table compilers fail.
- Wake-Sleep lemma distillation (`wrela distill`): admits shared proof libraries into `.cas/heads/stdlib` only when they strictly reduce total description length across at least two distinct verified specs (`size(L) + sum(own_size(P'_i)) < sum(own_size(P_i))`).

## Stage 1 and Stage 2 checker evolution

Stage 1 uses Lean's six paranoid kernels as the root checker (`--checker root`) while untrusted compilers in `.cas/heads/compiler` compete and evolve freely. The gatekeeper also provides `wrela admit-checker` and `--checker <k1_hash>` backed by `CheckerSound` in `Wrela/Constitution/Bridge.lean`, ready for Stage 2 when a verified fast checker is proved sound against the root kernel.
