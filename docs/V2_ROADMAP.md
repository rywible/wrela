# Wrela v2 Roadmap: Host Effects & Machine Composition

This document specifies the next two architectural milestones after v1 (standalone `spec` and `machine` verification over RV64IM):

1. **Host Effects (Pattern 1 — Effects as Data):** letting verified `.wrela` machines drive real networking, storage, and timers through a tiny audited host shell without ever executing raw OS syscalls.
2. **Machine Composition:** building larger systems by composing verified `.wrela` machines declaratively, enabling both scalable **assume-guarantee** verification and **cross-boundary zero-copy fusion** in the CAS.

---

## 1. Host Effects (Pattern 1: Pure Verified Core + Audited Host Shell)

### Core Principle

Verified RV64IM binaries remain 100% pure, deterministic, total, and memory-sandboxed. They never invoke raw Linux syscalls (`open`, `socket`, `epoll`, `ioctl`). Instead, OS and network interactions cross a **typed, capability-bounded data boundary**:

- **Inbound OS/network events** enter a `machine` as ordinary `on` handler calls.
- **Outbound effects** are emitted by the handler as a deterministic, ordered list of typed effect records.
- **An audited host runtime** owns the real file descriptors, sockets, timers, and disk syncs, translating between the OS and the verified binary.

This matches the constitutional guarantees already declared in `wrela/defaults.wrela` (`exact_effect_order`, `atomic_snapshot`, `durable_on_ack`).

### Surface Language Extensions (`wrela/GRAMMAR.md`, `crates/wrela-spec/`)

Add typed `effect` port declarations and `emit` statements to `machine` blocks:

```wrela
machine EchoLedger {
  state durable total: U64 = 0

  effect tcp_send(conn: U64, payload: U64)
  effect set_timer(deadline_ms: U64)

  on deposit(conn: U64, amount: U64) -> Result<U64, Reject> {
    require amount > 0
    require total + amount >= total
    next total = total + amount
    emit tcp_send(conn, total)
    reply ok(total)
  }
}
```

Automatic constitutional rules enforced without boilerplate:

1. **Exact effect order (`exact_effect_order`):** the emitted list of effects matches the exact order of `emit` statements along the taken handler path.
2. **Zero effects on rejection (`atomic_snapshot`):** if any `require` guard fails (`reject`), post-state equals pre-state **and** the emitted effect list is strictly empty (`[]`).
3. **Durability ordering (`durable_on_ack`):** unless explicitly opted out in the spec, the host runtime commits `durable` state (`fsync`) before executing outbound client/network effects.
4. **Effect-count budget:** `deploy` / `budget` bounds the maximum number of emitted effects per handler invocation so effect buffers remain statically bounded.

### Formal Semantics (`Wrela/Semantics.lean`)

`Wrela/Semantics.lean` stays completely independent of RISC-V and Linux:

- Machine transition semantics extend from:
  ```text
  (pre_state, event) -> (status, reply, post_state)
  ```
  to:
  ```text
  (pre_state, event) -> (status, reply, post_state, effects : List Effect)
  ```
- Proofs quantify universally over **all** well-typed inbound events (malformed packets, timeouts, out-of-order deliveries, error ACKs, retry storms). Neither the OS kernel nor network reliability is assumed or modeled inside Lean.

### Flat-Memory RV64IM ABI Extension (`Wrela/Constitution/Bridge.lean`)

Preserve v1's flat-memory sandbox and add a bounded outbound effect buffer:

- Pass `(effect_buf_ptr, effect_buf_cap)` in ABI registers (or carve a dedicated `EFFECT_BASE` slice within `RAM_BASE..RAM_END`), returning `effect_count` in a return register.
- Encode each emitted effect as a fixed canonical tagged record (`tag`, `arg0`, `arg1`, ... / length-prefixed bytes).
- `TotalCorrect` proves that every written effect record stays strictly within buffer bounds and decodes identically to `Wrela.Semantics`'s `effects : List Effect`.

### Audited Host Runtime (`wrela serve` in `crates/wrela-gate/`)

Add a small, audited host runner in Git outside the proof kernel:

1. **Verified load only:** loads the active binary strictly from `.cas/verified/heads/app/<behavior_id>`, verifying SHA-256 integrity, `InstallRecord` lineage, and `kernel_identity_digest()`.
2. **Event loop:** reads real OS events (TCP/UDP sockets, timers, storage completions), marshals them into `IN_BASE`, and executes the verified binary.
3. **Commit & dispatch:** if `durable_on_ack = true` and `status == ok`, persists updated `durable` state (`fsync`) first, then executes `[Effect_1, Effect_2, ...]` in exact order.
4. **Capability enforcement:** every effect port is bound at launch time to an explicit capability allowlist (e.g., specific bound socket/port or storage namespace). Emitted effects referencing ungranted handles are refused by the runtime.
5. **Deterministic Simulation Testing (DST):** provide a deterministic in-memory simulation driver using the exact same `(state, event) -> (state', effects)` interface to test packet loss, reordering, timer skew, and mid-write power loss under reproducible seeds before running on real OS sockets.

### Trust Boundary Summary

- **Mathematically proved (6 paranoid kernels):** state invariants, protocol state transitions, exact effect order, atomic rollback with zero emitted effects on rejection, memory safety, and worst-case step/cost bounds across all valid inputs.
- **Trusted at the outer edge (small & human-audited):** the thin host effect-driver shim translating typed `Effect` records to OS syscalls + capability checks, plus the underlying OS kernel and hardware.

---

## 2. Machine Composition

### Core Principle

Complex systems are specified as compositions of smaller, reusable `.wrela` `machine`s (and pure `spec`s). The `.wrela` file specifies **what** the wired system does; the CAS chooses **how** to compile it—either as modular separately-verified components or as a single fused binary.

### Surface Language Extensions (`wrela/GRAMMAR.md`, `crates/wrela-spec/`)

Add a `compose` block (or composite `machine`) that instantiates child machines, routes emitted effects to peer `on` handlers, exposes external boundary ports, and states cross-machine invariants:

```wrela
compose PaymentGateway {
  use seats  : Seats
  use ledger : Ledger

  route seats.charge_requested(from, to, amt) -> ledger.transfer(from, to, amt)
  route ledger.transfer_settled(id, ok)       -> seats.confirm(id, ok)

  expose on reserve_and_pay(...) -> seats.reserve(...)
  expose effect tcp_send

  invariant seats_backed_by_ledger: ...
}
```

Automatic frontend checks in `crates/wrela-spec/`:

1. **Port & signature matching:** every `route` matches emitted effect payload types to the target `on` handler parameters.
2. **Bounded dispatch / acyclicity:** synchronous routing graphs must be acyclic (or declare an explicit static hop bound so total step budgets remain provably finite).
3. **Automatic non-vacuity:** the composite system must remain non-vacuous under all cross-machine invariants.
4. **Canonical hashing:** a composite's `BehaviorId` hashes its canonical wiring graph, cross-machine invariants, and each child machine's `BehaviorId` (never child implementation hashes).

### Formal Semantics (`Wrela/Semantics.lean`)

Composite semantics remain pure mathematics with zero ISA dependencies:

- **Product state:** `State(C) = State(M_1) × State(M_2) × ... × State(M_k)`.
- **Routed step semantics:** an external event triggers its target child handler; routed internal effects are delivered deterministically according to the declared `route` edges until a bounded quiescent step returns `(post_state, external_effects)`.
- **Cross-machine invariants:** every composite transition must preserve all child invariants **and** every composite-level `invariant`.

### Two CAS Compilation Modes (Verified Against the Same Spec)

Because `.wrela` constrains only observable composite behavior, CAS agents can produce—and prove—two fundamentally different realizations:

#### Mode A: Modular Assume-Guarantee Composition (Verification Scalability)

For large systems (dozens of machines), re-proving every child's RV64IM instructions from scratch does not scale. Instead:

1. Reuse already-verified child binaries from `.cas/verified/objects/` (importing their proved contracts via `.cas/verified/heads/stdlib` or verified theorems).
2. Emit a small dispatch/glue binary wiring child calls together.
3. Prove only:
   - Each child binary satisfies its `BehaviorId` contract (already proved),
   - Child state/scratch regions are pairwise disjoint (no aliasing or clobbering),
   - The glue faithfully routes arguments, replies, rollback semantics, and effects, and
   - The sum of child + glue `CostVec` bounds meets the composite `deploy` budget.

#### Mode B: Cross-Boundary Fusion (Microkernel Specs, Monolithic Speed)

An optimizing CAS compiler or agent is also free to **inline and fuse** multiple composed machines into a **single zero-copy RV64IM binary**—eliminating intermediate marshaling, dispatch overhead, and redundant checks—provided it submits a valid proof that the fused binary satisfies `TotalCorrect` and `WithinBudget` for the composed `WrelaSpec`.

In `policy.rs`, the MAP-Elites diversity archive tracks `modular` vs. `fused` implementations in distinct structural niches so clean modular builds survive alongside aggressive fused builds while monotone dominance governs active promotion.

### ABI Readiness (`Wrela/Constitution/Bridge.lean`)

v1's calling convention (`a0` = `IN_BASE`, `a6` = `OUT_BASE`, `sp` = stack, `ra` = return address) already passes pointers in registers. To support in-process modular calls cleanly in v2:

- Parameterize `Bridge.lean` over relocatable code and data base addresses (`code_base`, `in_base`, `out_base`, `scratch_base`, `effect_base`) using PC-relative RV64IM addressing (`AUIPC`) and non-overlapping frame ranges.
- Support isolated address-space execution (e.g., separate sandboxes or future MMU virtual address spaces) where each child binary keeps fixed virtual bases and communicates across verified IPC buffers.

---

## 3. Compatibility & `kernel_id` Epoch Transition

- Adding v2 grammar constructs, `List Effect` / composite semantics, and the extended ABI updates the audited files hashed by `kernel_identity_digest()` (bumping the domain separator to `wrela.kernel_id.v2`).
- All v1 `.wrela` files remain valid v2 inputs (a v1 `machine` is simply a machine with zero `effect` declarations and empty emitted effect lists).
- Existing v1 receipts stay immutably preserved under `.cas/verified/receipts/` tagged with their v1 `kernel_id`; v2 admissions bind to the v2 `kernel_id`.

---

## 4. Phased Implementation Plan

- **Phase 2A (Effects core):** extend `wrela/GRAMMAR.md`, `crates/wrela-spec/`, `Wrela/Semantics.lean`, and `Wrela/Constitution/Bridge.lean` with `effect` declarations, `emit`, `List Effect` output buffers, and proved `exact_effect_order` + zero-effect-on-reject guarantees.
- **Phase 2B (Host runtime & DST):** add `wrela serve` and capability manifests in `crates/wrela-gate/`, plus the deterministic simulation testing harness for networked/durable machines.
- **Phase 2C (Composition core):** add `compose` syntax, static routing/acyclicity checks, product semantics in `Wrela/Semantics.lean`, and relocatable buffer framing in `Wrela/Constitution/Bridge.lean`.
- **Phase 2D (CAS modular + fused proofs):** prove a two-machine composite via assume-guarantee modular reuse first, then admit a competing cross-boundary fused binary that dominates on `CostVec`.

---

## Explicitly Deferred Beyond v2

- Bare-metal hardware/MMIO device drivers (`FENCE`, DMA ownership, hardware device models).
- Capability-based streaming `ECALL` / Interaction Tree semantics inside `Wrela/Isa/Rv64.lean`.
- Additional hardware ISA targets (e.g., `Wrela/Isa/AArch64.lean`).
- Stage-2 self-verified fast checkers (`K1.bin`) and once-verified compilers (`C.bin`), whose `.cas/verified/heads/` slots are already reserved by v1.
