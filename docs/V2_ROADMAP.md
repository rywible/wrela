# Wrela v2 Roadmap: Greenfield Open-World Semantics, Host Effects, and Machine Composition

> **Historical Baseline Note (superseded in v3+):** This document records the completed Wrela v2 baseline (`wrela.kernel_id.v2`, 2-crate workspace, `.cas/verified/` vs. `.cas/unverified/` layout). In v3+ (current HEAD; see [ARCHITECTURE.md](ARCHITECTURE.md), [V3_V4_GRAMMAR_SPEC.md](V3_V4_GRAMMAR_SPEC.md), and [V3_PLUS_ROADMAP.md](V3_PLUS_ROADMAP.md)):
> - `.cas/verified/` and `.cas/unverified/` were flattened into **pure-verified `.cas/`** (`objects/`, `receipts/`, `heads/{app,archive,checker,compiler,stdlib}`) plus `.gitignore`d ephemeral **`.scratch/`** for external `--compiler <cmd>` runs and **`.wrela-runtime/telemetry/`** for live telemetry.
> - The 2-crate workspace (`wrela-spec`, `wrela-gate`) was split into **6 disjoint crates** (`wrela-spec`, `wrela-gate`, `wrela-serve`, `wrela-dst`, `wrela-obs`, `wrela-cli`).
> - `kernel_id.rs` upgraded from `wrela.kernel_id.v2` to **`wrela.kernel_id.v3`**, and v3/v4/v5 executable semantics landed in `Wrela/Constitution/V3Semantics.lean` with conservative v2 receipt lifting in `Wrela/Constitution/Lift.lean`.
> - Legacy v2 specs (`specs/ledger.wrela`, `specs/v2/echo_ledger.wrela`, `specs/v2/payment_gateway.wrela`) preserve v2 state layouts and ABI compatibility, with `echo_ledger.wrela` and `payment_gateway.wrela` declaring explicit non-zero initial balances to satisfy hardened `specNonVacuousInit` (see [docs/specs/payment_gateway_owned.wrela](specs/payment_gateway_owned.wrela) for the hardened v3 buyer-owned + supply-conserving counterpart).

This document specifies Wrela v2 as a clean greenfield architecture across Phases 2.0 through 2D, built directly on the audited RV64IM ISA (`Wrela.Isa.Rv64`), 6-kernel paranoid Lean verification, and sandboxed `qemu-riscv64` execution. There is no v1/v2 dual-compatibility layer: v1's 8 fixed task shapes, `LinearCostBound`, and `TotalCorrectV2` split are replaced by one unified model.

---

## 0. Phase 2.0 — Open-World `.wrela` Semantics, Inherent Anti-Vacuity, and Richer Cost Bounds

1. **Unified Open-World AST in `Wrela/Semantics.lean` (zero RISC-V imports):**
   - Positional (de Bruijn) expression and predicate AST (`WExpr`, `WPred`) with total `evalExpr`, `evalPred`, computable `evalPredBool`, and proved `evalPredBool_eq_true_iff`.
   - One unified `WrelaSpec` type with three constructors:
     - `WrelaSpec.pure (def : PureSpecDef)` for arbitrary multi-array / multi-scalar / array-output pure specs with `require` preconditions, `ensures`, `tie`, and `BudgetExpr`.
     - `WrelaSpec.machine (def : MachineSpecDef)` for arbitrary stateful machines with `durable`/`ephemeral` fields, `old(x)` pre-state access, `invariants`, `effect` ports, `emit` statements, bounded `maxEffects`, and `BudgetExpr`.
     - `WrelaSpec.compose (def : ComposeSpecDef)` for multi-machine `compose` blocks with bounded deterministic routed effects, exposed handlers/effects, cross-machine invariants, and `BudgetExpr`.
2. **Inherent Anti-Vacuity in `Challenge.lean` (Zero `expect non_vacuous` Boilerplate):**
   - **Pointwise non-vacuity for pure specs:** `(∃ inp, pureDomain def inp) ∧ (∀ inp, pureDomain def inp → ∃ out, out.length = def.outWords ∧ ¬ denotePureValid def inp out)`. Combined with `TotalCorrect`, neither total vacuity nor partial "accept-everything on `n > 1`" loopholes can pass.
   - **Per-handler non-vacuity for machines and composites:** every individual `on` handler (and every `expose on` handler) must have at least one valid state where it accepts (`status = 0`), when guarded by `require`/`pick` at least one valid state where it rejects (`status = 1`), and at least one forbidden output. Dead handlers cannot enter `.cas/`.
3. **Extended Surface Grammar (`wrela/GRAMMAR.md`, `crates/wrela-spec/`):**
   - Pure spec `require` preconditions, `/`, `%`, bitwise `&`, `|`, `^`, `<<`, `>>`, `if ... then ... else ...`, `min(...)`, `max(...)`, `let x = e in body`, `sum(j in lo..hi: expr)`, `old(x)` in machines, `ephemeral` state, multiple input arrays, array/multi-word outputs, and contextual `ok` (usable as an identifier outside `reply`).
   - Direct open-world AST lowering in `crates/wrela-spec/` with zero shape pattern matching.
4. **Unified Rational and Non-Linear `CostBound`:**
   - One `CostBound` type storing four `AxisBound { linNum, linDen, logMul, quadMul, constVal }` structs (`linDen >= 1`), evaluated at `n` as `ceil(linNum * n / linDen) + logMul * natLog2(n) + quadMul * n^2 + constVal`.
   - Supports 2x/4x unrolling (`3/2 * n`), `O(log n)` binary search, and `O(n^2)` pairwise checks, while still parsing 8-field linear shorthand CSV (`a1,a0,m1,m0,b1,b0,md1,md0`), 20-field CSV, and readable named syntax (`alu=3/2*n+4,...`).
5. **Multi-Module Distilled Stdlib, Symbolic-Exec Pack, & Parallel Verification:**
   - `.cas/heads/stdlib` (historically `.cas/verified/heads/stdlib` in v2) stores a verified multi-module library DAG (`StdlibManifest.modules`), supporting composable libraries (`wrela distill --append`) and parallel refactored-proof verification (`wrela distill --jobs <N>`).
   - Seed library `cas_seed/stdlib_seed/WrelaSymExec.lean` provides reusable RV64IM symbolic-execution lemmas alongside `WrelaRv64Lib.lean`.

---

## 1. Phase 2A — Host Effects (Effects as Data)

Verified RV64IM binaries remain 100% pure, deterministic, total, and memory-sandboxed. They never invoke raw OS syscalls. OS and network interactions cross a typed, capability-bounded data boundary:

- **Inbound events** enter a `machine` as `on` handler calls.
- **Outbound effects** are emitted by `emit <port>(args...)` as a deterministic ordered `List EffectRecord`.
- **Automatic constitutional guarantees:**
  1. `exact_effect_order`: emitted `List EffectRecord` matches the exact `emit` sequence of the taken handler.
  2. `atomic_snapshot`: if any `require` or `pick` fails (`reject`), post-state equals pre-state **and** emitted effects are strictly `[]`.
  3. `durable_on_ack`: host runtime commits `durable` state (`fsync`) strictly before executing outbound effects.
  4. Static `budget effects <= N` (capped at `<= 64` records in `EFFECT_BASE = 0x40006000..0x40007fff`, 4 `U64` words per record: `(tag, arg0, arg1, arg2)`).

---

## 2. Phase 2B — Audited Host Runtime (`wrela serve`) and Deterministic Simulation Testing (`wrela dst`)

- **`wrela serve`:** thin audited host runner (originally in `crates/wrela-gate/src/serve.rs`, extracted in v3.0 to `crates/wrela-serve/`) that loads binaries strictly from `.cas/heads/app/<behavior_id>` (verifying SHA-256, `InstallRecord` lineage, `sandboxed == true`, and `kernel_id`), enforces an explicit JSON capability allowlist manifest (refusing ungranted ports/handles), atomically persists `durable` state (`atomic_write` + `sync_all`) before firing outbound effects, and supports both NDJSON event streams and real loopback TCP sockets (`127.0.0.1:0`).
- **`wrela dst`:** seeded deterministic simulation tester (originally in `crates/wrela-gate/src/dst.rs`, extracted in v3.0 to `crates/wrela-dst/`) executing the real verified RV64IM binary under simulated packet drops, reordering, duplicate deliveries, timer skew, and mid-write power loss (crash before and after `fsync`), asserting durability and safety invariants across reproducible seeds.

---

## 3. Phase 2C — Machine Composition and Relocatable ABI

- **`compose` blocks (`use`, `route`, `expose`, `invariant`, `max_hops`):** static port-signature matching, acyclicity/hop-bound checking, and canonical composite `BehaviorId` hashing wiring + child `BehaviorId`s (never child binary hashes).
- **Product-state routed semantics (`Wrela/Semantics.lean`):** deterministic depth-first bounded delivery of routed effects across child machines, atomic rollback across all children with zero external effects on any reject or hop overflow, preserving all child and composite invariants.
- **Relocatable ABI (`Wrela/Constitution/Bridge.lean`):** `RelocatableFrame`, `TotalCorrectAtFrame`, `RelocatableContract`, and `relocatable_call_lemma` parameterize code, input, output, effect, and scratch regions so independently verified child binaries compose safely over disjoint memory frames.

---

## 4. Phase 2D — Modular Reuse vs Cross-Boundary Fusion

CAS agents prove two competing realizations under the exact same composite `BehaviorId` (`specs/v2/payment_gateway.wrela`):

- **Mode A (`modular`):** assume-guarantee composition reusing independently verified child contracts (`gw_seats`, `gw_ledger`) over disjoint relocatable frames.
- **Mode B (`fused`):** single zero-copy fused RV64IM binary strictly dominating Mode A on `CostVec`.

`policy.rs` tracks `CompositionStyle` (`Standalone | Modular | Fused`) in MAP-Elites niches so clean modular builds remain archived alongside faster fused builds while monotone dominance governs active promotion.

---

## 5. Domain Separation

- `kernel_id.rs` originally used domain separator `wrela.kernel_id.v2` for the v2 baseline, and upgraded in v3.0 to **`wrela.kernel_id.v3`**, binding all verified receipts and heads to the exact audited TCB file set.
