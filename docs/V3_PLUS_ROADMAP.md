# Wrela v3+ Roadmap: The 8-Primitive Distilled Architecture

This document is the architectural fast-follow to [ARCHITECTURE.md](ARCHITECTURE.md) and [V2_ROADMAP.md](V2_ROADMAP.md).

**v2 baseline (assumed complete before v3 starts):**
- Unified open-world `WExpr`/`WPred` AST in `Wrela/Semantics.lean` (zero ISA imports) and inherent anti-vacuity in `Challenge.lean`.
- 62-instruction audited RV64IM ISA (`Wrela/Isa/Rv64.lean`) with proved `decode_encode` / `encode_decode` and 4-axis monotone `CostVec` / rational+log+quadratic `CostBound`.
- `.cas/verified/` vs. `.cas/unverified/` isolation, 6-kernel paranoid verification, multi-module distilled `stdlib`, and anti-Goodharting policy excluded from `kernel_id`.
- Pattern 1 host effects (`effect` / `emit` / `EFFECT_BASE`), audited `wrela serve` runtime, and seeded `wrela dst` simulator.
- Synchronous bounded `compose` with `RelocatableFrame` assume-guarantee modular reuse and cross-boundary fusion.

---

## Architectural Discipline

1. **Minimal orthogonal core:** Collapse overlapping concepts into **8 irreducible Core primitives** in `Wrela/Semantics.lean`. Everything else lives as surface desugaring, `deploy` contracts, pluggable `Wrela/Isa/*` targets, or untrusted CAS `"how"`.
2. **Eminent readability & Zoomable Controlled-English auditability:** No category-theory or PL-theory jargon leaks into `.wrela` syntax or `wrela check-spec` output. Large specs stay auditable through **composable domain vocabularies (`vocab`)** that desugar cleanly into the 8 Core primitives, letting a human read the 2-page design contract first (with explicit evidence badges: `[PROVED]` for `ensure`, `[ASSUMED]` for `extern` external-system contracts, `[CRITIC]` for `optimize`) and drill down into any subsystem's exact math on demand.
3. **Zero IEEE-754 floats in `.wrela`, forever:** `.wrela` uses exact math (`U64`, `I64`, `Fixed<scale>`, `Rat`, and error-bounded `Real`). Any hardware floating-point use stays strictly hidden in `.cas/` behind a proved `|out - exact| <= eps` bound with zero `NaN`.
4. **Strict `BehaviorId` vs. `DeployId` separation:** Resource budgets, statistical objectives, hardware targets, and **distributed deployment topologies** live strictly in `deploy` so changing how or where a system runs never alters `BehaviorId`.
5. **Non-breaking Core IR evolution:** Once v3 freezes the Core AST, surface ergonomics desugar into Core without changing `BehaviorId`, and additive core extensions lift prior receipts via a single conservative-embedding theorem (`TotalCorrect_vN → TotalCorrect_vN+1`). Policy (`policy.rs`, `procgen.rs`, `dst.rs`) remains excluded from `kernel_id`.

---

## Part 1 — The 8 Irreducible Core Primitives (`Wrela/Semantics.lean`)

### 1. Exact Float-Free Data, Inductive Structures, & Productive Streams
- **Core basis:** `U64`, `I64`, variable-length `Bytes` (`Array<U8>`) & dynamic output buffers, products/sums (`struct`/`enum`), exact `Rat`/`Real`, **inductive** finite definitions (graphs, trees, grammars), and **coinductive productive `stream`s** (replacing global halting with *producing each next chunk within $\le B$ steps, forever*).
- **Collapses without new core logic:** `Fixed<scale>` (scaled integer sugar), `Real ± eps` (ordinary inequality `|out - exact(in)| <= eps`), reusable named `def` predicates, live audio/video/sensor DSP pipelines, exact refining-digit reals, and parameterized memory frames beyond v2's 64 KiB / 1024-word cap.

### 2. Unified Relations (`spec` / `relate`)
- **Core basis:** First-order/higher-order predicates (`forall`, `exists`, `let`, `if`, `sum`, `count`) over general relations `R(a, b)`.
- **Collapses:** Directional `spec (in -> out)`, nondeterministic choice (`pick`), **symmetric bidirectional relations (`relate a, b`)** synthesizing both forward/inverse transforms (codecs, parsers/serializers, lenses) with automatic round-trip proofs, and invertible p-bit / reversible circuits.

### 3. Graded Ownership & Secrecy (`linear`, `secret`, Disjoint `*`)
- **Core basis:** One graded modal/separation core (semiring quantity `0 | 1 | ω`, confidentiality/integrity grade `public | secret`, and separating conjunction `*`), presented in plain surface keywords:
  - **`linear T`:** exclusive one-time ownership (zero-copy DMA/memory buffers, locks, handles, one-time crypto nonces, conserved assets, quantum no-cloning).
  - **`secret` / `public`:** data confidentiality and integrity tracking.
  - **Disjoint `*`:** modular non-aliasing memory framing (`RelocatableFrame`).
- **Collapses:** Replaces four separate type systems (linear types, information-flow labels, separation framing, and static capability coeffects) with one auditable mechanism.

### 4. Stateful Reactive Machines (`machine`: `state`, `on`, `emit`, `invariant`, `recover`)
- **Core basis:** v2's `machine` model (`durable`/`ephemeral` state, `on` handlers, ordered `emit` effects carrying real `Bytes` payloads, atomic zero-effect rollback on `reject`, invariants), extended with one core clause:
  - **`recover within K steps` (self-stabilization):** from *any* arbitrary corrupted state (transient bit-flips, undervolting glitches, corrupted disks), autonomously converges back into the valid invariant subspace within $\le K$ steps.
- **Collapses with zero extra core semantics:**
  - **Multiparty session protocols:** lightweight `protocol` surface sugar desugaring directly to a `state phase: Enum`, transition guards, and deadlock-freedom invariants.
  - **External APIs & services (`extern` / `assume` — Postgres, RabbitMQ, S3, Stripe, REST/gRPC):** modeled as typed `on`/`emit` ports (reusable via `vocab Postgres`, `vocab RabbitMQ`) paired with an explicit external failure/delivery contract marked **`[ASSUMED]`** (e.g., at-least-once duplicate deliveries, deadlocks, ambiguous commit timeouts). Wrela proves (`[PROVED]`) idempotency, exact effect order (never ACKing RabbitMQ before Postgres commits), parameterized injection-free queries, and secret isolation under *all* assumed failures. `deploy` binds abstract ports to real endpoints and capability allowlists; runtime uses either thin `wrela serve` adapters (+ fault-injecting `wrela dst` simulators) or pure verified `.wrela` wire-protocol codecs (Postgres v3 / AMQP 0-9-1) over raw TCP.
  - **Online learning:** `state durable weights` updated by `on observe(...)` with formally proved stability, boundedness, and non-divergence invariants.
  - **External / human oracles:** ordinary `emit ask_oracle(...)` / `on oracle_reply(...)` bounded by `budget queries <= k` in `deploy`.

### 5. Dynamic Composable Actors & Distributed Traces (`compose` + Channel Mobility + Trace Logic)
- **Core basis:** Generalizes v2's static synchronous `compose` with:
  - **Dynamic topology & link mobility ($\pi$-calculus):** first-class passable channel/capability handles, fresh private channels (`new`), and dynamic `spawn` (elastic clusters, OS processes, runtime capability delegation).
  - **Async unreliable channels:** arbitrary message delay, drop, duplication, reordering, asymmetric partitions, and independent node crash-recovery (`state durable` WAL), with v2's synchronous `compose` as the zero-delay/zero-loss special case.
  - **Causal partial order & liveness:** `happens-before` (`e1 ≺ e2`, CRDTs/CALM, no global lockstep clock) and temporal trace operators (`always`, `eventually`, `until`, `fair`).
  - **Fault models & principals:** `crash_stop`, `crash_recovery`, **Byzantine thresholds (`at_most f of N faulty`)**, `partial_synchrony`, **`principal P`** trust domains, **cryptographic accountability/blame** (non-repudiable evidence when $> f$ deviate), and **game-theoretic incentives** (`utility U_P`, `incentive_compatible`, `nash_equilibrium`).
- **Constitutional composition law (`Wrela/Constitution/`):** **Universal Composability (UC)** simulation-based refinement against ideal functionalities $\mathcal{F}$, ensuring verified distributed/cryptographic machines stay secure under arbitrary concurrent composition.

### 6. Multi-Run Hyperproperties (`forall run1, run2`)
- **Core basis:** Quantify invariants across **two (or more) executions** of a spec, machine, or composition.
- **Collapses seven distinct domains into one primitive:**
  1. **Constant-time crypto / side-channel immunity:** identical public outputs, branch PCs, memory addresses, and `CostVec` across secret inputs.
  2. **Declassification:** explicit *what/who/when/where* rules allowing controlled secret release (e.g., revealing an auction winner only on `close()`).
  3. **Differential privacy:** bounded distributional shift on adjacent inputs (`db1 ~ db2`).
  4. **Lipschitz stability & monotonicity:** bounded output sensitivity to input perturbations.
  5. **Epistemic knowledge (`knows(P, φ)`, `common_knowledge`):** derived directly as *"$\varphi$ holds in every run consistent with $P$'s local observations."*
  6. **Determinism.**
  7. **Zero-knowledge & UC indistinguishability.**

### 7. Probability & Structural Causality (`entropy` Tape + `do(x)` Intervention)
- **Core basis:**
  - **Pure entropy-tape semantics:** randomized binaries are pure deterministic functions of `(input, entropy_tape)`, with `Pr[...]` and `E[...]` defined as measures over an independent uniform `entropy_tape` (`Dist<T>`, `prob >= p`, KL/TV bounds). Guarantees 100% pure Lean semantics and deterministic seed replay in `wrela dst`.
  - **Interventional & counterfactual causality (Pearl's `do`-calculus):** `do(var = val)` (surgically overriding structural equations) and counterfactual twin-runs (*"what would $Y$ have been on this run had $X$ been $x'$?"*) for causal RL, fairness, and formal root-cause blame.
- **Also covers:** **Anonymous Multiset / Chemical & Swarm Compute** (Population Protocols / CRNs: ID-free unordered `Bag<State>` with stochastic interaction rules `A + B -> C + D` at rate $k$).

### 8. Stratified Reflection (`Spec` as Data + Runtime `verify_cert`)
- **Core basis:** Canonical quoted `Spec` AST bytes as first-class data with strictly stratified `satisfies(spec_ast, bin)` (preventing Gödel/Tarski self-reference paradoxes) plus runtime `verify_cert(behavior_id, in, out, cert)`.
- **Unlocks:**
  - Writing Wrela's own **Stage-2 verified compilers (`C.bin`)**, verified optimizers, and **fast proof checkers (`K1.bin`)** directly in `.wrela`.
  - **Runtime verifiable delegation:** letting running verified `.wrela` services offload heavy or chaotic compute to untrusted remote GPUs, cloud peers, or stochastic coprocessors and commit results only after verifying a succinct certificate.

---

### Specifying Whole Creative & Rich Systems: `vocab` Libraries & Physics-by-Construction

Rather than abandoning Wrela for external imperative code on complex creative systems (e.g., an entire video game, rich UI, or interactive simulation), `.wrela` combines **two clean specification modalities** inside one zoomable file:

1. **`ensure` `[PROVED]`:** exact rules, safety/fairness invariants, and **Physics-by-Construction**—expressing visuals, audio, and motion directly via physical laws without ever writing engine `"how"` code:
   - *Photorealistic visuals:* scene geometry + physical BRDF materials + **Kajiya's Rendering Equation** (`Real ± eps` over `entropy` Monte Carlo paths + `stream` + `within 8 ms` for 120 FPS). The CAS synthesizes BVHs, rasterizers, temporal reprojection, or denoisers on `Simt` GPUs.
   - *Physical acoustics:* **Wave Equation** ($\partial^2 p/\partial t^2 = c^2 \nabla^2 p$) + material stiffness/damping; the CAS synthesizes real-time 48 kHz modal/reverb DSP.
   - *Stylized aesthetics & feel:* physical laws composed with crisp mathematical filters (cel-shading luminance quantization, palette projection, silhouette edge rules, temporal flicker coherence, squash-and-stretch volume conservation, coyote time, jump buffering, provably dodgeable telegraphed attacks).
2. **`optimize` / `critic` `[CRITIC]`:** experiential, aesthetic, and playability objectives evaluated by playtest bots, perceptual judges, and human `oracle`s (e.g., flow-channel clear rates, variety, anti-cheese).

**Composable `vocab` libraries (`vocab OpticsPBR`, `vocab Acoustics`, `vocab Platformer2D`):** authored once and formally desugared into the 8 Core primitives, so rich applications stay ~2–3 pages of human-readable design prose at the top level while remaining drill-down auditable all the way to machine code.

### Controlled-English Auditability Example

Even combining secrecy, declassification, self-stabilization, and rollback, `.wrela` stays terse and its `wrela check-spec` English readout makes every guarantee unmistakable:

```wrela
machine SealedAuction {
  state durable bids: Map<U64, U64> secret
  state durable closed: Bool = false
  state durable winner: U64 = 0

  recover within 1 steps

  on bid(user: U64, amount: U64 secret) -> Result<Unit, Reject> {
    require !closed
    next bids[user] = amount
    reply ok(())
  }

  on close() -> Result<U64, Reject> {
    require !closed
    declassify argmax(bids)
    next closed = true
    next winner = argmax(bids)
    reply ok(winner)
  }
}
```

**Controlled-English audit projection:**
> - **State:** `bids` (durable, **secret**), `closed` (durable, public, init `false`), `winner` (durable, public, init `0`).
> - **Recovery:** Self-stabilizes from any arbitrary corrupted state to valid invariants within 1 step.
> - **Confidentiality (2-run rule):** Secret `bids` never leak to public outputs, branch traces, or `CostVec`—**except** `close()` explicitly declassifies `argmax(bids)` when `closed` transitions `false -> true`.
> - **Rollback:** Rejected calls leave all state unchanged and emit zero effects.

---

## Part 2 — Strictly in `deploy` (Zero Effect on `BehaviorId`)

Everything about **budgets, empirical quality, physical time, and deployment topology** lives exclusively in `deploy` (`DeployId`):

1. **Expanded resource & cost axes:**
   - Worst-case `steps` (`CostBound`), `effects`, `queries` (external/human oracle budget), `expected_steps` / quantiles (randomized algorithms), **`len(delta)` change-proportional budgets** (unlocks **DBSP** differential incremental circuits in the CAS with zero new language semantics!), `erased_bits` (Landauer thermodynamic reversibility), and **physical real-time deadlines** (`within 200 us`, `jitter <= 5 us`).
2. **Empirical `optimize` objectives & statistical promotion (`policy.rs`):**
   - For NP-hard search and AI/ML specs: minimize cross-entropy (bits/byte) on held-out distributions, maximize audited utility $U(x, y)$, or minimize **online regret** on unseen streams—gated by confidence intervals / sequential hypothesis tests so lucky seeds cannot Goodhart promotion.
   - **Offline training = untrusted CAS compilation** in `.cas/unverified/` emitting verified `(inference_bin + weights)` promoted into `.cas/verified/`.
3. **Distributed Deployment Topology & Spatial Locality:**
   - Binds an abstract `compose` graph to real clusters without touching `BehaviorId`:
     ```wrela
     deploy PaymentCluster {
       topology {
         nodes           = 5
         replicas        = { seats: 3, ledger: 5 }
         failure_domains = distinct_zones(min = 3)
         placement {
           ledger -> target(rv64im_zbb, durable_wal = true)
           scorer -> target(aarch64_metal_pbit, colocate_with = ledger)
         }
         transport {
           colocated  -> shared_mem_or_fused
           cross_node -> quic_mtls(max_rtt = 40 ms)
         }
       }
       require p99_latency <= 80 ms
       require availability >= 9999 / 10000 under single_zone_loss
       telemetry {
         retention = 7 days
         max_size  = 2 GiB
         replays   = on_divergence_or_reject
         sink      = local_ring  # or otlp / wrela_collector
       }
       optimize pareto(minimize p99_latency, minimize cross_zone_bytes, minimize total_cost)
     }
     ```
   - **Operational telemetry bounds in `deploy`:** retention period (`retention`), hard disk cap (`max_size`), replay capture policy, and optional remote sink live strictly in `deploy` (`DeployId`) so tuning observability storage or TTL never invalidates behavioral proofs (`BehaviorId`).
   - Supports **spatial / light-cone locality** (`coord`, `neighborhood(r)`, `wire_length`) for systolic/wafer-scale/swarm deployments.
   - **CAS topology optimization ("how"):** agents freely choose sharding, co-location, cross-boundary fusion, batching, pipelining, and quorum layout, proving all behavioral consistency, `at_most f`, capability, and durability contracts still hold under the declared `failure_domains`.
   - **Multi-node Cluster DST (`wrela dst --cluster`):** deterministic cluster simulator running the exact verified node binaries under reproducible seeds with asymmetric partitions, packet loss/reordering, clock skew, Byzantine peers, and mid-`fsync` power cuts.

---

## Part 3 — Pluggable Hardware & ISA Backends (`Wrela/Isa/*`)

Adding a hardware target adds a formally audited ISA module + bridge—never changing `.wrela` specs:

1. **RISC-V Extensions (`Wrela/Isa/Rv64.lean`, integer-first):**
   - **`Zbb`** (`CPOP`, `CTZ`, `CLZ`, `MINU`, `MAXU` — tiny, immediate win for existing Wrela ops).
   - **`RVV 1.0` integer SIMD vectors** (cannot be synthesized from scalar RV64IM; 4×–16× speedup on arrays, quantized AI, and bit-packed p-bits).
   - **`A` (`LR/SC`, `AMO*`) + `FENCE`** (true multicore atomics & memory ordering).
   - **`Zkr` (`SEED`) / `ENTROPY_BASE`** (hardware randomness).
   - **Hardware security & persistence extensions:** **`CHERI-RISC-V`** tagged capabilities `(base, bounds, perms)`, **speculative execution leakage contracts** (Spectre/Meltdown speculative non-interference), **`persist_barrier`** (instruction-level crash consistency beyond host `fsync`), and **`attest(nonce)`** (TEE/TPM measured-boot remote attestation binding runtime silicon to `kernel_id`).
   - *(Optional/deferred)* **`F`/`D`** floats (hidden strictly behind `Real ± eps` specs) and **Privileged ISA (`Sv39`/`Sv48`, traps, IRQs)**.
2. **Native ARM64 (`Wrela/Isa/AArch64.lean`):**
   - Fixed 32-bit integer+SIMD subset for zero-QEMU native execution on Apple Silicon (M4) and Raspberry Pi 5.
3. **Non-von-Neumann & Parallel Substrates:**
   - **`Wrela/Isa/Simt.lean` & `Dataflow.lean`:** SRAM-resident GPU (unified-memory Metal/CUDA) & spatial FPGA/systolic meshes.
   - **`Wrela/Isa/IsingPbit.lean` (Classical & Stoquastic Trotterized p-bits):** compiles `.wrela` specs to coupling graphs `(J, h, Γ, schedule)` with Lean ground-state / Boltzmann equivalence proofs. Behind a tiny verified classical shell, safely unleashes **non-local cluster moves, Hogwild lock-free races, deliberate undervolting, speculative bursts, and Darwinian live kernel mutation** on commodity SRAM GPUs/FPGAs or custom thermodynamic silicon.
   - *(Far horizon)* **Event-driven Spiking / Neuromorphic & Physical Reservoirs**, **Continuous Hybrid ODEs ($\dot{x} = f(x, u)$)**, **Hardware Device Specs (`devices/Virtio*.lean`, `Nvme.lean`)**, **Streaming Capability `ECALL` ITrees**, and **Non-Stoquastic Unitary Quantum (`Wrela/Isa/Quantum.lean`)**.

---

## Part 4 — Intent Engine, Native Telemetry, & Production Shadow Specs (Solving "What You Want")

All intent-discovery and analysis tools live outside the proof kernel (`.cas/unverified/tools/` and audited runtime observation hooks in `wrela serve`), adding zero bloat to the formal core:

1. **Adversarial "Evil Genie" Spec Interrogation (`wrela probe`):**
   - Hunts for the weirdest, most human-surprising behaviors that technically satisfy 100% of a draft `.wrela` spec and presents them as concrete plain-English scenarios (turning human *recognition* of bad edge cases into tightened formal invariants).
2. **Consequence & Trade-Off Pricer (`wrela imply`):**
   - Surfaces hidden logical implications across invariants, flags physically impossible requirements (e.g., speed-of-light quorum vs. latency conflicts), and previews the proved `CostVec` / latency price tag of each desired guarantee.
3. **Side-by-Side Compiled Simulation (`wrela compare-specs`):**
   - Compiles competing `.wrela` spec drafts and executes them side-by-side over identical `wrela dst` traces or live interactive sandboxes so humans can compare behavior, edge cases, and `CostVec` directly before committing.
4. **Native Zero-Side-Effect Production Shadow Specs (`wrela serve --shadow` + `wrela diff-shadow`):**
   - Runs **1 primary verified binary** alongside **N verified shadow binaries** (competing `.wrela` specs or competing CAS implementations) on the **exact same live production event stream**, safely by construction:
     - Every shadow binary is proved memory-safe and bounded by `CostBound` (cannot crash, hang, or starve primary).
     - Primary and shadow state buffers (`IN_BASE`/`OUT_BASE`) are strictly disjoint.
     - `wrela serve` binds shadow instances to a **zero-capability `CAPTURE_ONLY` sink**: shadows run their real state machines and produce full `(status, reply, postState, List EffectRecord)` outputs, while **zero** shadow effects ever execute against external systems (Postgres, RabbitMQ, TCP, durable WAL).
   - **Native semantic diffing (`wrela diff-shadow`):** compares primary vs. every shadow across **decisions (`ok`/`reject`)**, **emitted `EffectRecord` sequences**, **structured state divergence**, **live `CostVec` / hardware latency**, and **`[CRITIC]` scores** on real production traffic.
5. **Built-In Content-Addressed Observability Stack (`.cas/unverified/telemetry/` + `wrela obs`):**
   - Because every Wrela binary already has typed handlers, typed `EffectRecord`s, flat state snapshots, exact `CostVec`s, and `secret` grades, `wrela serve` captures **100% structured observability automatically** with zero manual logging boilerplate into a bounded, rotating local ring strictly isolated from `.cas/verified/`:
     - `.cas/unverified/telemetry/runs/<run_id>.json`: exact `(kernel_id, primary & shadow BehaviorIds, DeployIds, bin_hashes)`.
     - `.cas/unverified/telemetry/metrics.zst`: per-handler `ok`/`reject` counts, wall-clock p50/p99, `fsync` overhead, `CostVec` vs. `CostBound` headroom, and outbound effect rates.
     - `.cas/unverified/telemetry/shadow_diffs.zst`: structured Primary vs. Shadow diffs (decisions, `EffectRecord` sequences, state divergence, latency, `[CRITIC]` scores).
     - `.cas/unverified/telemetry/replays/<sha256>`: content-addressed minimal deterministic replay slices (`(pre_state, events, entropy_seed)`).
   - **Automatic `secret` scrubbing & `deploy`-bounded storage:** Core #3 `secret`-graded fields are redacted before any telemetry byte touches disk or network. `deploy` configures hard disk size bounds (`max_size`), TTL (`retention`), replay capture policy, and optional remote shipping to a central Wrela collector or standard OTLP/Prometheus sink—without ever altering `BehaviorId`.
   - **Native CLI/UI (`wrela obs`):** `wrela obs top` (live metrics & `CostBound` headroom), `wrela obs diffs` (Primary vs. Shadow live scorecard), `wrela obs replay <sha256>` (100% deterministic time-travel debugging in `wrela dst`, including testing new draft `.wrela` specs against real production incidents), and `wrela obs feed` (handing scrubbed divergences to `wrela probe` and workload shapes to CAS optimizers while keeping held-out promotion seeds strictly isolated). Longer-term, `wrela obs` rollup and anomaly queries can themselves run as verified `.wrela` streaming specs (`stream` + DBSP `len(delta)`).

---

## Part 5 — CAS, Spec Consistency at Scale, Checker, & Proof Format Evolution

- **Scaling spec contradiction detection (zero TCB bloat):**
  1. **Reachability-from-`init` non-vacuity:** strengthen `machineSpecNonVacuous` / `composeSpecNonVacuous` so accepting/rejecting witnesses include a concrete finite trace of valid handler calls starting from `init` (blocking unreachable "Garden-of-Eden" states).
  2. **Untrusted SMT unsat-core & witness linting (`wrela lint-spec` in `.cas/unverified/tools/`):** run Z3/Bitwuzla per-machine (linear in machine count) before compilation to pinpoint minimal conflicting clause sets (*unsat cores*) and auto-generate `NonVacuous` + `init`-reachability witnesses for Lean to check.
  3. **CAS Refutation Proofs (`spec_impossible`):** allow agents to submit a 6-kernel-verified proof that a `.wrela` spec is unsatisfiable (`∃ inp, domain inp ∧ ∀ out, ¬ valid inp out`), turning the CAS swarm into an active spec red-team rather than letting compilers spin on subtly impossible specs.
- **Faster proof checking:** zstd-compressed cones + shared base prefixes $\rightarrow$ compact binary wire format with parallelized Rust checkers (`con-ron`, `nanoda`, `con-leche`, `lean4lean`).
- **Stage-2 native checkers (`K1.bin`) & compilers (`C.bin`):** activate `.cas/verified/heads/checker/` and `.cas/verified/heads/compiler` via `CheckerSound` and `CompilerSound`, enabling compact custom certificate formats (MM0-style streams or RV64 Hoare certificates) and millisecond compiles while keeping Stage-1 per-program proofs open for bespoke superoptimizations.

---

## Explicit Non-Primitives (Always `"How"` in the CAS, Never in `.wrela`)

- IEEE-754 float semantics (`NaN`, `-0.0`, rounding modes)
- SIMD pragmas, GPU thread tiling, cache blocking, or memory-layout hints
- Graphics/audio/game-engine implementation internals (rasterizers, BVHs, shadow maps, Vulkan/Metal pipelines, shader code, enemy behavior trees)
- DBSP / incrementalization internals (only `len(delta)` cost budgets appear in `deploy`)
- Autodiff / backprop, SGD/AdamW training loops, or neural layer architectures
- Specific consensus algorithms (Raft/Paxos/PBFT), locking strategies, GC, or fusion hints
- Proof tactics, SMT solvers, e-graphs, or superoptimizer heuristics

---

## Phased Delivery Plan

| Phase | Focus | Core `"What"` & `deploy` Additions | Hardware, Distributed & CAS Additions |
|---|---|---|---|
| **v2** *(current)* | Open-world core, effects, sync `compose` | `WExpr`/`WPred`, inherent anti-vacuity, `CostBound`, `effect`/`emit`, sync `compose` | 62-op RV64IM, `.cas/verified/` vs `unverified/`, `wrela serve`, `wrela dst`, modular vs. fused proofs |
| **v3** | Real-world systems, parallelism, probabilistic core | **Core #1** (`Bytes`, dynamic outputs, `I64`/`Fixed`/`Rat`/`struct`/`enum`/`def`, productive `stream`), **Core #3** (`secret`/`public`), **Core #4** (`extern`/`assume` service ports), **Core #6** (2-run Hyperproperties + declassification), **Core #7** (`entropy` tape, `Dist`, `prob`, `expected_steps`), composable **`vocab` libraries + zoomable English audit (`[PROVED]`/`[ASSUMED]`/`[CRITIC]`)**, **`init`-reachable non-vacuity**, `deploy` (`optimize`, `queries`, `len(delta)` DBSP budgets, statistical gates), Core IR freeze + conservative lifting | RV64 **`Zbb` + integer `RVV 1.0` + `A`/`FENCE` + `Zkr`**, **`AArch64`** (M4 / Pi 5), **`wrela serve` external adapters + fault-injecting `wrela dst` + multi-shadow execution (`--shadow`, `diff-shadow`) + built-in `.cas/unverified/telemetry/` & `wrela obs` observability stack**, **Intent Engine (`probe`, `imply`, `compare-specs`)**, offline training as CAS compile + online `machine`, **untrusted SMT `lint-spec` + CAS `spec_impossible` refutation proofs**, compressed/binary parallel proof checking |
| **v4** | Distributed topology, ownership, reflection, non-von-Neumann | **Core #1** (inductive predicates, `Real ± eps`), **Core #2** (bidirectional `relate`), **Core #3** (`linear T`), **Core #4** (`recover` self-stabilization, `protocol` sugar), **Core #5** (dynamic channel/spawn `compose`, async/Byzantine/principals/accountability/incentives, `happens-before`, liveness, UC), **Core #7** (`do(x)` causality), **Core #8** (quoted `Spec` + `verify_cert`), **Physics-by-Construction `vocab` packs** (`OpticsPBR`, `Acoustics`, `CelStyle`), `deploy topology` + real-time deadlines + spatial locality | Multi-node **Cluster DST**, distributed sharding/fusion/transport binding, **speculative leakage / `persist_barrier` / `attest`**, **`Simt`/`Dataflow` & `IsingPbit`** (stoquastic SRAM p-bit + verified shell), Stage-2 **`K1.bin` & `C.bin`** |
| **v5+** | Bare-metal OS & exotic physical substrates | `erased_bits` reversibility axis, anonymous `Bag`/CRN swarm specs, ZK/MPC hiding, hybrid ODE control | `CHERI-RISC-V`, Privileged RISC-V (`Sv39`/IRQs), `VirtIO`/`NVMe` drivers, streaming `ECALL` ITrees, spiking/neuromorphic & reservoir substrates, unitary quantum targets |
