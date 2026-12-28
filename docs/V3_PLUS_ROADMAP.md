# Wrela v3+ Roadmap: Vision, Distilled Primitives, and Acceptance Criteria

This document is the single authoritative post-v2 roadmap following [ARCHITECTURE.md](ARCHITECTURE.md) and [V2_ROADMAP.md](V2_ROADMAP.md).

## Vision

Wrela reduces software and systems engineering to its two irreducible halves:

1. **Knowing *what* you want:** humans author concise, float-free, Zoomable Controlled-English `.wrela` specifications over **8 orthogonal Core primitives**—supported by an Intent Engine (`probe`, `imply`, `compare-specs`), live zero-side-effect **production shadow specs**, and a **built-in observability & deterministic replay stack** (`wrela obs` / `wrela dst`) that turns real-world behavior straight back into clearer invariants.
2. **Knowing *how* to get it:** untrusted compilers, optimizers, solvers, neural trainers, and AI agents compete wildly in ephemeral `.scratch/` space to produce real **RISC-V** (and eventually non-von-Neumann) implementations—admitted into a **100% formally verified `.cas/`** only after passing 6-kernel paranoid verification (or a proved Stage-2 checker `K1.bin`), monotone `CostVec` dominance, held-out anti-Goodharting evaluations, and Wake-Sleep lemma distillation.

**v2 baseline (completed on `main` @ `6f6aa40`, 14/14 live pillars passing; evolved into the post-PR-6 four-tier layout):**
- Unified open-world `WExpr`/`WPred` AST in `lean/core/WrelaCore/Semantics.lean` (zero ISA imports) and inherent anti-vacuity in `Challenge.lean`.
- Unified audited RV64IM+Zbb+RVV+A+Zkr ISA (`lean/core/WrelaCore/Isa/Rv64.lean`) with proved `decode_encode` / `encode_decode` and 4-axis monotone `CostVec` / rational+log+quadratic `CostBound`.
- Zero-dependency `#![forbid(unsafe_code)]` Rust TCB (`tcb/wrela-admit/` + `runtime/wrela-serve-core/`), 6-kernel paranoid verification, multi-module distilled `stdlib`, and anti-Goodharting policy (`tooling/wrela-policy/`) excluded from `core_kernel_id`.
- Pattern 1 host effects (`effect` / `emit` / `EFFECT_BASE`), audited `runtime/wrela-serve-core/` runtime, and seeded `tooling/wrela-dst/` simulator.
- Synchronous bounded `compose` with `RelocatableFrame` assume-guarantee modular reuse and cross-boundary fusion.
- **Target focus:** v3+ stays **100% RISC-V first** (`lean/core/WrelaCore/Isa/Rv64.lean` + `lean/targets/WrelaTargets/Isa/` + `qemu-riscv64` / `qemu-system-riscv64`) so ISA and differential-oracle effort stays unified.

---

## Prerequisite Foundation (v3.0): Fast, Crash-Proof Devloop & Pure-Verified `.cas/`

Before building v3+ features in parallel, make local iteration blazing fast and safe on a **12-thread / 13 GiB RAM** workstation:

- **Pure-verified `.cas/` + ephemeral `.scratch/`:** remove `.cas/unverified/`; `.cas/` stores **only** mathematically verified artifacts (`objects/`, `receipts/`, `heads/{app,archive,checker,compiler,stdlib}`). Stage-1 compilers run externally (`--compiler <cmd>`) into `.gitignore`d `.scratch/` (deleted on exit); live telemetry writes strictly to `--telemetry-dir` (default `.wrela-runtime/telemetry/`).
- **Disjoint trusted workspace crates (zero file collisions across parallel workstreams):** keep Tier 0A (`tcb/wrela-admit/`) and Tier 1 (`runtime/wrela-serve-core/`) zero-dep and separate public product tooling crates under `tooling/` (`wrela-spec`, `wrela-cli`, `wrela-dst`, `wrela-obs`, `wrela-policy`, `wrela-sidecars`), with all tests under `tests/`.
- **Portable, host-safe parallel builds:** `.cargo/config.toml` stays 100% machine-portable (zero hardcoded developer home paths or mandatory `sccache`/`mold` requirements; uses `line-tables-only` dev builds). `scripts/run_guarded.sh` optionally auto-detects `mold` and `sccache` when installed on the host and guards heavy `cargo`/`lake`/`lean` runs via per-user `flock` slots (`${XDG_RUNTIME_DIR:-/tmp}/wrela_builder_slots_$(id -u)`), `systemd-run --user` memory caps (with explicit warning + `ulimit -v` fallback when unavailable), `nice`/`ionice`, `CARGO_BUILD_JOBS=3`, and `LEAN_NUM_THREADS=2`.
- **Fast proof inner loop & cached-cone verification:** add non-admitting `wrela try-proof` (`< 3 s`), cache the exported `WrelaCore` base cone once per `core_kernel_id`, parallelize the 6 independent checkers inside `comparator` with `zstd` cone storage, and expose domain-named `--suite` / `--pillar` / bounded `--jobs` flags on `./verify.sh`.

---

## Architectural Discipline

1. **Minimal orthogonal core:** Collapse overlapping concepts into **8 irreducible Core primitives** in `lean/core/WrelaCore/Semantics.lean` and `lean/core/WrelaCore/Core/`. Everything else lives as surface desugaring, `deploy` contracts, pluggable `lean/targets/` plugins, or untrusted CAS `"how"`.
2. **Eminent readability & Zoomable Controlled-English auditability:** No category-theory or PL-theory jargon leaks into `.wrela` syntax or `wrela check-spec` output. Large specs stay auditable through **composable domain vocabularies (`vocab`)** that desugar cleanly into the 8 Core primitives, letting a human read the 2-page design contract first (with explicit evidence badges: `[PROVED]` for `ensure`, `[ASSUMED]` for `extern` external-system contracts, `[CRITIC]` for `optimize`) and drill down into any subsystem's exact math on demand.
3. **Zero IEEE-754 floats in `.wrela`, forever:** `.wrela` uses exact math (`U64`, `I64`, `Fixed<scale>`, `Rat`, and error-bounded `Real`). Any hardware floating-point use stays strictly hidden behind a proved `|out - exact| <= eps` bound with zero `NaN`.
4. **Pure-verified `.cas/` + Trusted Git Toolchain + Ephemeral `.scratch/`:**
   - **Git** contains only the human-audited trusted toolchain (zero "official unverified" crates).
   - **`.cas/`** stores **100% mathematically verified artifacts ONLY** (apps, specs, proofs, chained receipts, distilled `stdlib`, Stage-2 proved `K1.bin` / `C.bin`, and verified tools compiled from `.wrela`).
   - **`.scratch/`** is ephemeral, `.gitignore`d, and deleted when agents finish (drafts, failed proofs, external Stage-1 `--compiler <cmd>` scratch work).
   - Live runtime telemetry lives strictly in `--telemetry-dir` (default `.wrela-runtime/telemetry/`), never inside `.cas/`.
5. **Strict `BehaviorId` vs. `DeployId` separation:** Resource budgets, statistical objectives, hardware targets, telemetry retention, and **distributed deployment topologies** live strictly in `deploy` so changing how or where a system runs never alters `BehaviorId`.
6. **Non-breaking Core IR evolution:** Once v3 freezes the Core AST, surface ergonomics desugar into Core without changing `BehaviorId`, and additive core extensions lift prior receipts via a single conservative-embedding theorem (`TotalCorrect_vN → TotalCorrect_vN+1`). Policy (`policy.rs`, `procgen.rs`, `dst.rs`) remains excluded from `kernel_id`.

---

## Part 1 — The 8 Irreducible Core Primitives (`lean/core/WrelaCore/Semantics.lean`)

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
- **Constitutional composition law (`lean/targets/WrelaTargets/Domains/UC.lean`):** **Universal Composability (UC)** simulation-based refinement against ideal functionalities $\mathcal{F}$, ensuring verified distributed/cryptographic machines stay secure under arbitrary concurrent composition.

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
   - **Offline training = external/scratch CAS compilation:** external/agent training runs in `.scratch/` and submits `(inference_bin + weights, cost, proof)` to `wrela admit`; only the proved artifact enters `.cas/`.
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

## Part 3 — Pluggable Hardware & ISA Backends (`lean/targets/WrelaTargets/Isa/`)

Adding a hardware target adds a formally audited ISA module + bridge—never changing `.wrela` specs:

1. **RISC-V Extensions (`lean/core/WrelaCore/Isa/Rv64.lean`, integer-first):**
   - **`Zbb`** (`CPOP`, `CTZ`, `CLZ`, `MINU`, `MAXU` — tiny, immediate win for existing Wrela ops).
   - **`RVV 1.0` integer SIMD vectors** (cannot be synthesized from scalar RV64IM; 4×–16× speedup on arrays, quantized AI, and bit-packed p-bits).
   - **`A` (`LR/SC`, `AMO*`) + `FENCE`** (true multicore atomics & memory ordering).
   - **`Zkr` (`SEED`) / `ENTROPY_BASE`** (hardware randomness).
   - **Hardware security & persistence extensions:** **`CHERI-RISC-V`** tagged capabilities `(base, bounds, perms)`, **speculative execution leakage contracts** (Spectre/Meltdown speculative non-interference), **`persist_barrier`** (instruction-level crash consistency beyond host `fsync`), and **`attest(nonce)`** (TEE/TPM measured-boot remote attestation binding runtime silicon to `core_kernel_id`).
   - *(Optional/deferred)* **`F`/`D`** floats (hidden strictly behind `Real ± eps` specs) and **Privileged ISA (`Sv39`/`Sv48`, traps, IRQs)**.
2. **Additional classical CPU targets *(deferred; v3/v4 stay 100% RISC-V first)*:**
   - Optional future AArch64 target plugin under `lean/targets/WrelaTargets/Isa/` once the RISC-V full stack is complete.
3. **Non-von-Neumann & Parallel Substrates:**
   - **`lean/targets/WrelaTargets/Isa/Simt.lean` & `lean/targets/WrelaTargets/Isa/Dataflow.lean`:** SRAM-resident GPU (unified-memory Metal/CUDA) & spatial FPGA/systolic meshes.
   - **`lean/targets/WrelaTargets/Isa/IsingPbit.lean` (Classical & Stoquastic Trotterized p-bits):** compiles `.wrela` specs to coupling graphs `(J, h, Γ, schedule)` with Lean ground-state / Boltzmann equivalence proofs. Behind a tiny verified classical shell, safely unleashes **non-local cluster moves, Hogwild lock-free races, deliberate undervolting, speculative bursts, and Darwinian live kernel mutation** on commodity SRAM GPUs/FPGAs or custom thermodynamic silicon.
   - *(Far horizon)* **Event-driven Spiking / Neuromorphic & Physical Reservoirs**, **Continuous Hybrid ODEs ($\dot{x} = f(x, u)$)**, **Hardware Device Specs (`lean/targets/WrelaTargets/Devices/VirtioBlk.lean`, `lean/targets/WrelaTargets/Devices/Nvme.lean`)**, **Streaming Capability `ECALL` ITrees**, and **Non-Stoquastic Unitary Quantum (`lean/targets/WrelaTargets/Isa/Quantum.lean`)**.

---

## Part 4 — Intent Engine, Native Telemetry, & Production Shadow Specs (Solving "What You Want")

No "official unverified" crates live in Git, and no unverified blobs live in `.cas/`. Trusted runtime/comparison tooling lives cleanly in audited Rust crates, while any search/SMT heuristics run ephemerally in `.scratch/` and produce **self-certifying witnesses or Lean proofs** verified directly by the trusted `wrela` CLI:

1. **Adversarial "Evil Genie" Spec Interrogation (`wrela probe`):**
   - Searches in `.scratch/` for weird, human-surprising behaviors that technically satisfy 100% of a draft `.wrela` spec, **verifies every concrete witness trace against `lean/core/WrelaCore/Semantics.lean`**, and presents them as plain-English scenarios (turning human *recognition* of bad edge cases into tightened formal invariants).
2. **Consequence & Trade-Off Pricer (`wrela imply`):**
   - Surfaces proved/verified hidden logical implications across invariants, flags physically impossible requirements (e.g., speed-of-light quorum vs. latency conflicts), and previews the proved `CostVec` / latency price tag of each desired guarantee.
3. **Side-by-Side Compiled Simulation (`wrela compare-specs`):**
   - Purely deterministic trusted `wrela-dst` comparison: runs two compiled verified `.wrela` spec drafts side-by-side over identical DST traces or live interactive sandboxes so humans can compare behavior, edge cases, and `CostVec` directly before committing.
4. **Native Zero-Side-Effect Production Shadow Specs (`wrela serve --shadow` + `wrela diff-shadow`):**
   - Runs **1 primary verified binary** alongside **N verified shadow binaries** (competing `.wrela` specs or competing CAS implementations) on the **exact same live production event stream**, safely by construction:
     - Every shadow binary is proved memory-safe and bounded by `CostBound` (cannot crash, hang, or starve primary).
     - Primary and shadow state buffers (`IN_BASE`/`OUT_BASE`) are strictly disjoint.
     - `wrela serve` binds shadow instances to a **zero-capability `CAPTURE_ONLY` sink**: shadows run their real state machines and produce full `(status, reply, postState, List EffectRecord)` outputs, while **zero** shadow effects ever execute against external systems (Postgres, RabbitMQ, TCP, durable WAL).
   - **Native semantic diffing (`wrela diff-shadow`):** compares primary vs. every shadow across **decisions (`ok`/`reject`)**, **emitted `EffectRecord` sequences**, **structured state divergence**, **live `CostVec` / hardware latency**, and **`[CRITIC]` scores** on real production traffic.
5. **Built-In Content-Addressed Observability Stack (`--telemetry-dir` + `wrela obs`):**
   - Because every Wrela binary already has typed handlers, typed `EffectRecord`s, flat state snapshots, exact `CostVec`s, and `secret` grades, `wrela serve` captures **100% structured observability automatically** with zero manual logging boilerplate into a bounded, rotating local runtime directory (default `.wrela-runtime/telemetry/`, strictly separate from `.cas/`):
     - `runs/<run_id>.json`: exact `(kernel_id, primary & shadow BehaviorIds, DeployIds, bin_hashes)`.
     - `metrics.zst`: per-handler `ok`/`reject` counts, wall-clock p50/p99, `fsync` overhead, `CostVec` vs. `CostBound` headroom, and outbound effect rates.
     - `shadow_diffs.zst`: structured Primary vs. Shadow diffs (decisions, `EffectRecord` sequences, state divergence, latency, `[CRITIC]` scores).
     - `replays/<sha256>`: content-addressed minimal deterministic replay slices (`(pre_state, events, entropy_seed)`).
   - **Automatic `secret` scrubbing & `deploy`-bounded storage:** Core #3 `secret`-graded fields are redacted before any telemetry byte touches disk or network. `deploy` configures hard disk size bounds (`max_size`), TTL (`retention`), replay capture policy, and optional remote shipping to a central Wrela collector or standard OTLP/Prometheus sink—without ever altering `BehaviorId`.
   - **Native CLI/UI (`wrela obs`):** `wrela obs top` (live metrics & `CostBound` headroom), `wrela obs diffs` (Primary vs. Shadow live scorecard), `wrela obs replay <sha256>` (100% deterministic time-travel debugging in `wrela dst`, including testing new draft `.wrela` specs against real production incidents), and `wrela obs feed` (exporting scrubbed divergence slices to `.scratch/` for `wrela probe` or external CAS optimizers while keeping held-out promotion seeds strictly isolated). Longer-term, `wrela obs` rollup and anomaly queries can themselves run as verified `.wrela` streaming specs inside `.cas/`.

---

## Part 5 — CAS, Spec Consistency at Scale, Checker, & Proof Format Evolution

- **Scaling spec contradiction detection (zero TCB bloat):**
  1. **Reachability-from-`init` non-vacuity:** strengthen `machineSpecNonVacuous` / `composeSpecNonVacuous` so accepting/rejecting witnesses include a concrete finite trace of valid handler calls starting from `init` (blocking unreachable "Garden-of-Eden" states).
  2. **Self-certifying SMT unsat-core & witness linting (`wrela lint-spec`):** runs Z3/Bitwuzla ephemerally in `.scratch/` per-machine (linear in machine count) to pinpoint conflicting clauses (*unsat cores*) and generate concrete `NonVacuous` + `init`-reachability witnesses verified directly by the trusted Lean core.
  3. **CAS Refutation Proofs (`spec_impossible`):** allow agents to submit a 6-kernel-verified proof that a `.wrela` spec is unsatisfiable (`∃ inp, domain inp ∧ ∀ out, ¬ valid inp out`), turning agents into an active spec red-team rather than spinning on subtly impossible specs.
- **Faster proof checking & devloop:** cached base cones per `kernel_id`, fast non-admitting `wrela try-proof` inner loop, zstd-compressed cones, and parallelized 6-kernel checking (`con-ron`, `nanoda`, `con-leche`, `lean4lean`).
- **Stage-2 native checkers (`K1.bin`) & compilers (`C.bin`):** activate `.cas/heads/checker/` and `.cas/heads/compiler` via `CheckerSound` and `CompilerSound`. Stage-1 compilers run externally via `--compiler <cmd>` into `.scratch/`; **only** formally verified `C.bin` / `K1.bin` ever enter `.cas/`.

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
| **v2** *(done)* | Open-world core, effects, sync `compose` | `WExpr`/`WPred`, inherent anti-vacuity, `CostBound`, `effect`/`emit`, sync `compose` | 62-op RV64IM, `wrela serve`, `wrela dst`, modular vs. fused proofs, 14/14 live pillars |
| **v3** | Fast devloop, real-world systems, parallelism, probabilistic core (100% RISC-V) | **Core #1** (`Bytes`, dynamic outputs, `I64`/`Fixed`/`Rat`/`struct`/`enum`/`def`, productive `stream`), **Core #3** (`secret`/`public`), **Core #4** (`extern`/`assume` service ports), **Core #6** (2-run Hyperproperties + declassification), **Core #7** (`entropy` tape, `Dist`, `prob`, `expected_steps`), composable **`vocab` libraries + zoomable English audit (`[PROVED]`/`[ASSUMED]`/`[CRITIC]`)**, **`init`-reachable non-vacuity**, `deploy` (`optimize`, `queries`, `len(delta)` DBSP budgets, `telemetry`, statistical gates), Core IR freeze + conservative lifting | Pure-verified **`.cas/`** + ephemeral **`.scratch/`**, **`mold`/`sccache`/`systemd-run` turbo devloop**, RV64 **`Zbb` + integer `RVV 1.0` + `A`/`FENCE` + `Zkr`**, **`wrela serve` adapters + `--shadow` + `--telemetry-dir` & `wrela obs`**, self-certifying **`probe`/`imply`/`compare-specs`/`lint-spec` + `spec_impossible`**, cached-cone parallel proof checking |
| **v4** | Distributed topology, ownership, reflection, non-von-Neumann | **Core #1** (inductive predicates, `Real ± eps`), **Core #2** (bidirectional `relate`), **Core #3** (`linear T`), **Core #4** (`recover` self-stabilization, `protocol` sugar), **Core #5** (dynamic channel/spawn `compose`, async/Byzantine/principals/accountability/incentives, `happens-before`, liveness, UC), **Core #7** (`do(x)` causality), **Core #8** (quoted `Spec` + `verify_cert`), **Physics-by-Construction `vocab` packs** (`OpticsPBR`, `Acoustics`, `CelStyle`), `deploy topology` + real-time deadlines + spatial locality | Multi-node **Cluster DST**, distributed sharding/fusion/transport binding, **speculative leakage / `persist_barrier` / `attest`**, **`Simt`/`Dataflow` & `IsingPbit`** (stoquastic SRAM p-bit + verified shell), Stage-2 **`K1.bin` & `C.bin`** |
| **v5+** | Bare-metal OS & exotic physical substrates | `erased_bits` reversibility axis, anonymous `Bag`/CRN swarm specs, ZK/MPC hiding, hybrid ODE control | `CHERI-RISC-V`, Privileged RISC-V (`Sv39`/IRQs), `VirtIO`/`NVMe` drivers, streaming `ECALL` ITrees, spiking/neuromorphic & reservoir substrates, unitary quantum targets |

---

## Ground-Truth Implementation Status Matrix (HEAD)

The table below reconciles the roadmap phases above against exact landed modules and verification harnesses on `HEAD`:

| Track / Capability | Ground-Truth Status | Exact Module / Harness Pointers |
|---|---|---|
| **Four-Tier TCB Separation & Pure `.cas/`** | **Landed & Verified** | 8 workspace crates (`Cargo.toml`: Tier 0A `tcb/wrela-admit/`, Tier 1 `runtime/wrela-serve-core/`, Tier 2A `tooling/{wrela-spec,wrela-cli,wrela-dst,wrela-obs,wrela-policy,wrela-sidecars}`), cone-scoped `wrela.kernel_id.v4` (`tcb/wrela-admit/src/kernel_id.rs`), portable `.cargo/config.toml`, `scripts/run_guarded.sh`, `scripts/check_tcb_boundaries.py --strict` |
| **Source-to-TLV Roundtrip Gate** | **Active (`lex_roundtrip.rs` + `WrelaCore.Grammar`); PR-5B binary swap deferred** | `tcb/wrela-admit/src/lex_roundtrip.rs` remains active in Tier 0A alongside `lean/core/WrelaCore/Grammar.lean` and `lean/ci/WrelaCI/Roundtrip.lean` (`41 accepted, 920 mutations rejected`, verified in `./verify.sh --suite roundtrip`). PR-5B's `wrela_roundtrip.bin` swap is explicitly deferred on branch `t3/pr5b-track-a-roundtrip-gen` and will be superseded by the normalized canonical checker in Wave 1 `PX-13` (`docs/PRODUCTION_EXPANSION_PLAN.md`). |
| **v3/v4/v5 Frontend & `ExtendedSpec.lean`** | **Landed & Verified** | `tooling/wrela-spec/src/checker/extended.rs`, `tooling/wrela-spec/src/checker/v3_lower.rs`, `tooling/wrela-spec/src/canonical.rs` (SHA-256 `BehaviorId`/`DeployId`), `lean/core/WrelaCore/Constitution/ExtendedSpec.lean`, `lean/core/WrelaCore/Constitution/Lift.lean` |
| **Core #1–#8 Lean Primitives** | **Landed & Verified** | `lean/core/WrelaCore/Core/DataAndStreams.lean`, `lean/core/WrelaCore/Core/RelationsAndOwnership.lean`, `lean/core/WrelaCore/Core/HyperProbReflect.lean`, `lean/targets/WrelaTargets/Domains/UC.lean`, `lean/targets/WrelaTargets/Domains/SecHw.lean`, `lean/targets/WrelaTargets/Domains/Reversible.lean`, `lean/targets/WrelaTargets/Domains/PopulationCrn.lean`, `lean/targets/WrelaTargets/Domains/Physics.lean` |
| **RISC-V Extensions (`Zbb`, `RVV 1.0`, `A`/`FENCE`, `Zkr`)** | **Landed & Verified** | Unified `lean/core/WrelaCore/Isa/Rv64.lean`, `scripts/diff_rv64_qemu.py` (89/89 opcodes vs live `qemu-riscv64`), `cas_seed/isa_ext/` |
| **Runtime Core, Isolated Sidecars, Observability & Cluster DST** | **Landed & Verified** | `runtime/wrela-serve-core/` (`outbox.wal`, caps, `SECRET_STATE_BASE`), `tooling/wrela-sidecars/` (`wrela-telemetryd`, `wrela-shadowd`, `wrela-adapterd`), `tooling/wrela-obs/`, `tooling/wrela-dst/` (single-node, `--extern-sim`, & 1,000-tick verified-RV64 `--cluster` DST) |
| **Domain & Target 6-Kernel Proof + QEMU Suite** | **Landed & Verified (`bwrap`-sandboxed)** | `cas_seed/domain_target_proofs/verify_domain_target_proofs.py` (`--tier domains|targets|all`) — 16/16 6-kernel proofs, 8/8 RV64IM QEMU binaries, `bwrap` sandbox for `lean -o` & read-only `leanexport` + active `#eval` RCE containment probe, 12/12 well-typed+`sorryAx` cheats rejected |
| **Adversarial Hardening Cheat Suite** | **Landed & Verified (`bwrap`-sandboxed)** | `cas_seed/cheats/hardening/verify_hardening_cheats.py` — 18/18 adversarial cheats (all 14 hardening attack classes + all 4 domain/target semantic cheat specs) verified inside `bwrap` |
| **Stage-2 Native `K1.bin` & `C.bin`** | **Landed (Seed Scope)** | `cas_seed/stage2/` (`CheckerSound` / `CompilerSound` verified prototypes; verified in `./verify.sh --suite stage2`) |
| **Bare-Metal Sv39/VirtIO OS & Ising P-bit** | **Landed (Prototype / Research)** | `lean/targets/WrelaTargets/Isa/Rv64Priv.lean`, `cas_seed/baremetal/`, `scripts/verify_baremetal_qemu.py`, `lean/targets/WrelaTargets/Isa/IsingPbit.lean`, `scripts/run_ising_pbit.py`, `lean/targets/WrelaTargets/Isa/` (`Simt`, `Dataflow`, `CheriRv64`, `HybridOde`, `Spiking`, `Quantum`) |
| **Domain-Organized Specs (`specs/`)** | **Landed & Verified** | 41 specs across `specs/algorithms/` (14), `specs/machines/` (12), `specs/streams/` (3), `specs/targets/` (9), and `specs/vocabs/` (3); `specs/machines/echo_ledger.wrela` and `specs/machines/payment_gateway.wrela` include explicit non-zero initial balances (`specs/machines/ledger.wrela` stays v2-compatible), and the v3 buyer-ownership + supply-conservation counterpart lives at [docs/specs/payment_gateway_owned.wrela](specs/payment_gateway_owned.wrela) |

---

## Overall Goals & Falsifiable Acceptance Criteria (AC)

### Global Quality Gate (Applies to Every Milestone)
- **Zero cheats or shortcuts:** zero `sorry`, zero custom axioms (only `{propext, Quot.sound, Classical.choice}`), zero `unsafe` and zero third-party Cargo crates in Tier 0 (`tcb/wrela-admit/`) and Tier 1 (`runtime/wrela-serve-core/`), zero mocks in `./verify.sh`.
- **Adversarial verification:** every new primitive ships with concrete adversarial cheat cases that **must** be rejected live by `wrela check-spec`, `wrela admit`, `wrela eval-compiler`, `wrela distill`, or `wrela serve`.
- **Independent review & cumulative green suite:** every major track passes `cargo fmt --all -- --check`, `cargo clippy --workspace --all-targets -- -D warnings`, `cargo test --workspace`, `lake build WrelaCore WrelaTargets WrelaCI rv64_diff_runner`, `python3 scripts/check_tcb_boundaries.py --strict`, and cumulative `./verify.sh --suite all --jobs 3`.

### Milestone Acceptance Criteria

1. **Foundation / Devloop AC (v3.0):**
   - Pure `.cas/` contains zero unverified artifacts after all commands; `.scratch/` is cleanly removed on exit; all core pillars pass green.
   - `wrela try-proof` completes in `< 3 s` on `search_argmin`; cached-cone parallel `wrela admit` is $\ge 2\times$ faster than v2 baseline; `./verify.sh --suite core --jobs 3` runs in `< 300 s` under `scripts/run_guarded.sh` with peak RAM `< 10 GiB`.
   - Workspace separated into four trust tiers (`tcb/`, `runtime/`, `tooling/`) with tests outside `core_kernel_id`-hashed `src/`.

2. **v3 AC (Real-World Systems, Parallel RISC-V, Probabilistic Core, & Shadow Observability):**
   - **RISC-V extensions:** `Zbb`, integer `RVV 1.0`, `A`/`FENCE`, and `Zkr` pass 0-mismatch `qemu-riscv64` differential testing; verified `Zbb` (`seats`) and `RVV 1.0` (`dot_product`) binaries strictly dominate scalar RV64IM on `CostVec` across 6/6 kernels.
   - **Expressiveness & security:** `Bytes` + dynamic output specs (`bytes_filter`), `extern`/`assume` service specs (`rmq_pg_worker` passing fault-injecting `wrela dst` with zero double-writes and exact commit-before-ACK ordering), and 2-run constant-time + `declassify` specs (`sealed_auction`) pass 6/6 kernels while secret-branch leaks and Garden-of-Eden unreachable handlers fail.
   - **Intent, consistency, & shadow observability:** `wrela serve --shadow` executes primary + multiple verified shadows live with zero shadow side effects, scrubs `secret` fields, enforces `deploy telemetry { retention, max_size }`, and reproduces live divergences deterministically via `wrela obs replay`; `wrela probe` surfaces a verified underspecification loophole; `wrela refute` admits a 6-kernel `spec_impossible` proof; `Lift.lean` lifts a prior-epoch receipt.
   - **Probabilistic & streaming:** randomized (`expected_steps`), Pearl `do(x)` causal, quantized offline-compiled ML + online-learning `machine`, and productive DBSP `stream` (`len(delta)`) specs verify across 6/6 kernels and statistical confidence gates, while lucky-seed Goodharting and non-productive stream cheats fail.

3. **v4 AC (Distributed Clusters, Linear Ownership, Stage-2 Self-Hosting, & Non-von-Neumann):**
   - **Ownership, math, & physics:** `linear T` double-use/leak is rejected; inductive graph shortest-path, bidirectional `relate` round-trip codec, `Real ± eps` fixed-point math, `recover` self-stabilizing machine, and a fixed-point `OpticsPBR`/`CelStyle` Physics-by-Construction `vocab` spec all verify across 6/6 kernels.
   - **Distributed clusters:** dynamic async replicated services (`at_most f`, `linearizable` / `causal`) with `deploy topology` pass 1,000+ ticks of multi-node `wrela dst --cluster` under asymmetric partitions, crashes, and Byzantine fault injection with deterministic trace digests.
   - **Stage-2 native verification & compilation:** `K1.bin` passes `CheckerSound` (6/6 kernels) and verifies new binaries via `--checker <k1_hash>` in `< 100 ms`; `C.bin` passes `CompilerSound` and compiles held-out specs directly into `.cas/` without per-program Lean checks; always-reject `K1` and always-error `C` cheats fail.
   - **Stoquastic p-bits & hardware security:** `lean/targets/WrelaTargets/Isa/IsingPbit.lean` proves ground-state equivalence for a `.wrela` spec and runs live stoquastic Trotter search behind a verified RV64 guard; speculative leakage, `persist_barrier`, and `attest(nonce)` contracts verify cleanly.

4. **v5+ AC (Bare-Metal RISC-V OS & Exotic Physical Substrates):**
   - Verified bare-metal RISC-V image (`Rv64Priv.lean` + `Uart16550`/`VirtioBlk` linear DMA/FENCE drivers) boots cleanly on `qemu-system-riscv64 -machine virt` with zero page-table or DMA-ownership violations.
   - Live 6-kernel verified specs demonstrate `erased_bits = 0` reversibility, anonymous multiset/CRN swarm consensus, `CHERI-RISC-V` capability isolation, ZK witness hiding, hybrid ODE safety envelopes, spiking event dynamics, and small unitary quantum circuits.
