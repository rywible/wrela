# Wrela · System architecture

> **Proposed end state · excludes Wrela Hub.** This document describes the completed system in the present tense. The mathematical foundation is independent of RV64, which remains the reference machine and bootstrap route. This design does not change the current trust boundaries, wire formats, or admission rules.

**Wrela is a computing system whose unit of software is a behavior.** A `.wrela` contract describes a family of acceptable histories. A compiler proposes an implementation and proves that its executions belong to that family. A deployment selects a compatible implementation and establishes that it can take over the history already in progress.

The service can outlive every binary that has ever implemented it. [So can the miner](#12-a-miner-that-mines-itself) that finds those binaries.

This changes what a team maintains. It owns the meaning of its system, the assumptions it makes about the world, and the limits under which it will operate. Algorithms, data structures, instruction sequences, and even the choice of machine are open to continuous competition. The best implementation of a ten-year-old contract might be written tonight by an agent its author will never meet.

Wrela owns the vertical stack because a promise can be lost at any boundary: in translation, in the loader, across a crash, on the wire, or at a device. It keeps the stack modular because a team should be able to adopt a single verified function without adopting an operating system.

The [architectural unification plan](ARCHITECTURAL_UNIFICATION_PLAN.md) describes how to build this foundation after Production Expansion G4, with separate handoffs for the verified foundation (F5) and autonomous improvement (R4). Research starts early; adopting the foundation does not require a successful self-improvement experiment.

## 1. System map

| Concept | Architectural question | Result |
|---|---|---|
| [Intent](#3-from-human-intent-to-a-fixed-proof-obligation) | Which outcomes would surprise the owner? | Examples, counterexamples, and a reviewed decision about meaning. |
| [Contract](#2-the-semantic-architecture) | What must be observable, under which assumptions? | A canonical behavior independent of any implementation. |
| [Refinement](#4-refinement-connects-the-stack) | How does one system realize another? | A composable argument connecting their states, histories, and obligations. |
| [Evidence](#5-the-evidence-graph) | Why believe this claim about these bytes? | Independently checked proof dependencies and explicitly open assumptions. |
| [Execution](#7-the-interaction-boundary) | What may act here, now, given what has already happened? | An authorized activation and a continuing history of interactions. |

```mermaid
flowchart TB
    subgraph Authoring["Authoring and intent"]
        S[".wrela source + pinned contracts"] --> E["Expand, inspect, probe, compare"]
        E --> B["Canonical behavior + deployment constraints"]
    end
    subgraph Search["Open implementation search"]
        P["Compilers, agents, solvers, trainers"] --> I["Algorithms, representations, WrelaIR"]
        I --> C["Realizations + refinement proofs"]
    end
    B --> P
    S --> G
    B --> G
    C --> G
    M["WrelaCore + selected WrelaTargets"] --> G["wrela-admit"]
    G -->|checked evidence graph| A[("Verified .cas/")]
    A -->|prooflib and prior solutions| I
    A --> D["Compatibility, residual trust, ranking"]
    R["deploy.wrela + host capabilities"] --> D
    D -->|candidate| X["Execution core: activate or replace"]
    A -->|check evidence and load| X
    X --> W["Commit under the port contract"]
    W -->|authorized interactions| F["Adapters, devices, other services"]
    F -->|typed events| X
    X -.->|public observations| O["Shadow, replay, DST, observability"]
    O -.->|behavioral evidence| E
    O -.->|permitted profiles| P
    X -.->|authorized successor tools| P
```

The **build path** adds realizations and checked claims to the evidence graph. The **activation path** selects an admissible subgraph, checks remaining assumptions against policy, and establishes a recoverable choice of executable and state owner. The **interaction path** runs that choice without contacting a compiler, proof search, registry, or control plane.

Three feedback loops run at different speeds. A person uses counterexamples and real histories to revise a contract. Machines continuously improve implementations of a *fixed* contract. The third loop applies the same machinery to the search procedures, proof libraries and compilers themselves. An optimizer can propose a different promise, but it cannot promote that proposal as a faster implementation of the old one.

## 2. The semantic architecture

### A small foundation with an extensible language

The language has five layers. Each layer explains its meaning in terms of the one below it. Only a concept that cannot be expressed faithfully using existing rules justifies extending the foundation.

| Layer, from author to foundation | Responsibility |
|---|---|
| Surface language | Readable declarations, names, templates, and a controlled-English projection. |
| Specification libraries | Pinned domain vocabulary: ledgers, leases, codecs, widgets, and external service contracts. |
| Domain theories | Laws for linearizability, information flow, causality, physics, and protocols. A theory supplies definitions and proof obligations, not an oracle. |
| Behavioral calculus | Transitions, composition, histories, resource ownership, and distributions. |
| Mathematical foundation | Typed values, predicates, relations, observations, and the rules for composing refinements. |

A distributed register needs a theory of histories and real-time precedence. A byte filter does not. Derived theories can live in checked libraries; a theory introducing trusted semantics belongs to the scoped model dependencies of its users. Neither requires a new keyword or a change to every receipt.

### One logical model, several ways to write it

`WrelaCore` describes behavior without choosing an algorithm or machine. For a stateful component the essential interface is:

```text
Init(state)                                    legal starting facts
Domain(state, input)                           well-formed calls
Accept(state, input)                           which calls must succeed
Step(state, input, nextState, reply, effects)   allowed outcomes
Invariant(state)                               facts true at every committed state
```

These are mathematical relations, not callbacks. A contract can constrain an answer without giving a procedure for finding it. Additional obligations range over histories, pairs of runs, probability distributions, and recovery after faults.

| Form | Meaning | Surface uses |
|---|---|---|
| `transition` | A relation over an input and a change in logical state, with an ordered list of visible effects. | Pure functions use unit state and no effects. Machines have durable and ephemeral facts. Streams require continued production. Protocols constrain roles and phases. |
| `birel` | One relation with named forward and inverse domains, canonical forms, rejection rules, and explicit round trips. | Codecs, parsers and serializers, lenses, reversible transforms, schema migrations. |
| `compose` | A product of contracts with typed routing, visible and internal events, global invariants, and a failure model. | Synchronous transactions, asynchronous actors, distributed services, device interaction. |

The surface language supplies domain vocabulary. A bounded graph query denotes the least relation satisfying positive rules, not a traversal algorithm. A stream aggregate denotes a view of accepted history, not a requirement to retain or rescan that history. A shortest-path contract can expose cost, hop count, and a tie rule while hiding the witness path. `table`, `index`, `query`, `migration`, and `view` expand into the same underlying forms.

The value model uses exact integers and rationals, explicit bit widths, fixed-point scales, and stated approximation bounds instead of implicit IEEE-754 behavior. Products, sums, sequences, maps, bounded inductive values, structural folds, and finite least fixed points support rich specifications. An executable boundary requires a finite encoding and proved size limits. Logical capacity is not the size of a particular machine's scratch region.

### The constitution

The constitution is the set of obligations attached to a contract without requiring the author to restate them in every file.

- **Coverage and totality.** Every in-domain call receives a permitted outcome. Acceptance is two-sided: an implementation cannot reject inconvenient valid work. Faults, traps, timeouts, and malformed frames are distinct from business rejection. Streams make progress chunk by chunk.
- **Non-vacuity.** A pure domain has an inhabitant and excludes at least one wrong output for each legal input. Every exposed handler has reachable witnesses from initialization for success, rejection where applicable, and a forbidden outcome. No assumption can manufacture those witnesses.
- **Closed changes.** Unmentioned state is unchanged. An accepted call produces exactly the specified effects in order. A rejected call restores state and ownership and emits nothing. A failed synchronous route rolls back the entire product state.
- **Bounded realization.** The implementation respects its memory frame and proved resource bounds across the full declared input range. It cannot silently lower capacity or weaken a tie rule to fit a target.
- **Continuity.** Initialization, ordinary steps, recovery, and permitted replacement preserve the same logical facts and outstanding obligations. An explicit self-stabilization contract additionally requires repair from the specified corrupted states within its bound.

Other properties are orthogonal to those forms. They change what a proof must establish, not how an implementation must be written.

| Property | What the proof accounts for |
|---|---|
| **Ownership** · `linear` | Resource identities before and after a step, including authorized creation, transfer, destruction, rollback, and recovery. Reading a fact about a handle does not consume it. |
| **Secrecy** · `secret`, `declassify` | Paired runs with equal public inputs and permitted releases agree on declared public observations, including relevant control flow, memory accesses, lengths, cost, and termination. Release names the value, event, and audience. |
| **Time and progress** | Correlated triggers and responses, deadlines, cancellation, causal order, fairness, and recovery of pending obligations. A promise in delivered ticks is distinct from physical latency or an instruction budget. |
| **Chance and causality** | A computation is deterministic given its complete external inputs, including entropy. A distributional claim proves the induced law against a specified source. `choose any` implies neither probability nor fairness. Interventions and counterfactuals specify which inputs change and which remain fixed. |
| **Reflection** | A quoted `Spec<L>` contains canonical behavior, not deployment. Satisfaction checks refer strictly to lower levels. A running service can verify a certificate for delegated work without trusting its producer. |

### Example: what a booking means

The [owned payment gateway](specs/payment_gateway_owned.wrela) is a composition of seat allocation and a funded ledger. In relational form, its public contract reads approximately as follows. This is a projection of the meaning, not parser syntax.

```text
book(buyer) succeeds iff buyer is eligible, balance[buyer] ≥ 10,
                         and at least one of 64 seats is free

  seat                  = least free seat
  owner′                = owner extended with seat ↦ buyer
  balance′[buyer]       = balance[buyer] − 10
  balance′[treasury]    = balance[treasury] + 10
  reply                 = ok(seat)
  visible effects       = [payment_receipt(buyer, balance′[buyer])]

cancel(seat, buyer) requires that buyer owns the occupied seat
  release the seat, reverse the transfer, emit the updated receipt

always  sum(balance) = 1,000
always  balance[treasury] = 10 × number of occupied seats
```

The seat machine's charge and refund events are internal routes to the ledger. The customer observes the reply and payment receipt, not those routes. A modular implementation can call two independently proved binaries in disjoint frames. A fused implementation can update one compact representation without materializing an internal message. Both implement the same composite behavior.

There is a boundary even here. Comparing the supplied buyer ID with the recorded owner proves equality, not caller identity. The input port must obtain that ID from an authenticated principal. Wrela either composes the supplier's guarantee with this requirement or exposes it as an assumption. **A promise is only as strong as the obligations left at its open ports.**

## 3. From human intent to a fixed proof obligation

The authoring tools can evolve independently because admission checks their output rather than trusting their implementation. `wrela dev` gives immediate, isolated draft execution. `probe` searches for surprising but legal behavior. `imply` exposes consequences, `lint-spec` locates contradictions, and `compare-specs` replays identical histories against alternative contracts. The controlled-English view lets a reviewer move from a short description to the exact expanded predicates, assumptions, and evidence.

There are two libraries with different authority:

- **`stdlib` is reusable meaning.** It contains curated contracts for values, time, protocols, external services, UI, and other domains. A consumer pins the semantic digests of the definitions it imports. Source origin, raw digests, versions, and the import lock remain available for provenance.
- **`prooflib` is reusable implementation knowledge.** It contains algorithms, representation lemmas, proof modules, compilers, intermediate languages, and target lowerings. Anyone can propose a competing construction. Existing receipts identify the exact evidence they used; changing today's library head cannot change yesterday's contract.

`wrela expand` emits canonical text, a source map, resolved imports, instantiations, and an expansion derivation. Admission independently checks the authenticated source, scope, hygienic substitution, bounds, and preservation rules. It does not accept a frontend's syntax tree as evidence of what the author wrote.

```text
Authored bytes + pinned dependencies + arguments
    │  checked elaboration
    ▼
Canonical source
    │  verified lexer + wire unprinter + token correspondence
    ├── behavior encoding ──────► BehaviorId
    └── deployment encoding ────► DeployId, incorporating BehaviorId

Both checked encodings + defaults + exact artifact + target + plan
    └──► admission-generated Lean challenge
```

`wrela_roundtrip.bin` checks canonical source against **both** wire streams, including child bindings and deployment clauses. Its reference implementation is an admitted RV64 program. Its bootstrap connects the declarative grammar to a functional checker, a proved VM and compiler, and finally the exact executable words and cost. Another target can implement the same checker judgment. The choice affects the evidence for source certification, not the meaning of the language. A canonical-only check is explicitly narrower than certification of the original authored source.

The distinction matters when an expander changes `<` to `≤` and updates the wire encoding to match. The wire and its unprinted text agree. Only the independent link back to the author's source catches the changed promise.

## 4. Refinement connects the stack

**A refinement explains why a more concrete system can stand in for a more abstract one.** This is the common interface between a service and its protocol, an algorithm and its representation, a program and its machine, or a running implementation and its successor.

In the following schematic notation, the arrow points from the realization to the promise it fulfills:

```text
C ──[R, π, A, G]──► S

R   relates concrete and abstract states, including outstanding obligations
π   projects concrete events and histories onto the observations of S
A   names the assumptions required of the environment
G   records the guarantees established under those assumptions
```

If `C` refines `B` and `B` refines `S`, the composed relation uses an intermediate `B` state as a witness. The observation maps compose in the same order as the arrows. The proof must show that the intermediate guarantees meet the next layer's requirements, that hidden steps cannot conceal divergence, and that the end-to-end bounds still hold. Unmet environmental requirements remain visible. A stronger assumption cannot slip into a fixed contract through composition.

The interface is common; the proof rules depend on the claim. Sequential refinement can use step simulation. Concurrency requires a relation between histories. Secrecy requires preservation across paired runs. A probabilistic refinement must preserve the declared measure, not merely produce answers in its support. A physical device needs a model relating its interactions to the promised events.

### Compilation is one refinement chain

Wrela has no privileged compiler pipeline. Its common path looks like this:

```text
                            Behavioral contract
                                     ▲
                    algorithm and progress proof
                                     ▲
              concrete representation and update laws
                                     ▲
                 WrelaIR · structured, bounded operations
                   ▲           ▲           ▲          ▲
                 RV64       AArch64      x86-64      Wasm
                   ▲           ▲           ▲          ▲
               exact bytes, loader image, entry point, ABI
```

For ordinary stateful refinement, let `R(c, s)` mean that concrete state `c` represents logical state `s`. The implementation establishes `R` at initialization. Its central step obligation, shown schematically, is:

```text
For every reachable R(c, s), legal input i, and admissible environment e:

  execute(bytes, c, i, e) terminates within the required bound
  and produces (c′, reply, effects) such that some s′ satisfies

      Step(s, i, s′, reply, effects)  and  R(c′, s′).
```

The challenge also binds acceptance, observation projections, memory safety, recovery, and the applicable history and multi-run obligations. Target costs include framing, conversions, guards, and scratch use, not just the inner loop.

`WrelaIRSpecLib` carries reusable algorithm proofs. `WrelaIRToRv64`, `WrelaIRToArm64`, `WrelaIRToX86_64`, and `WrelaIRToWasm` discharge target-specific lowering obligations. The IR lives in `prooflib`, outside the admission core. A direct machine-code proof, a new IR, and a generated accelerator implementation can all compete without persuading the language designer to standardize their internals.

### Admission and self-hosting

`wrela-admit` fixes the goal. The producer supplies bytes, a cost certificate, and a proof, never a replacement statement of correctness. Direct admission requires agreement from six independent Lean checkers: Lean default, Lean paranoid, lean4lean, nanoda, con-leche, and con-ron. The allowed axioms are `propext`, `Quot.sound`, and `Classical.choice`.

The same mechanism admits tools that amortize proof work. A `CheckerSound` theorem establishes when acceptance by `K1.bin` implies the required judgment. A `CompilerSound` theorem connects successful output of `C.bin` to its input contract. Within those tools' proved domains, admission can apply the general theorem to the exact tool, input, and output instead of rediscovering the argument for every build. The receipt distinguishes this derivation from a direct proof and binds its six-kernel root evidence. Neither path waives the runner's quorum checks. No checker certifies its own bootstrap.

Admission can also establish **impossibility**. For example, [the run-length codec](../cas_seed/e2e_proofs/domains/README.md) cannot encode every 1,024-byte-or-shorter input into 512 runs: 513 alternating bytes already need 513 runs. A verified 511-byte implementation is useful evidence for another contract. A checked refutation is evidence about this one. Failure to find a proof establishes neither.

## 5. The evidence graph

The verified store is a content-addressed graph of immutable objects and checked claims. It separates **the contract**, **the realization**, **the evidence**, and **the activation**. A receipt is a root into the graph, not a container that makes all four things share a lifecycle.

```text
Contract B                              Realization R
    │                                        │
    └──────────► claim: R refines B ◄─────────┘
                       │
              direct proof OR IR proof
                       │
                       ▼
source binding ──► admission receipt ◄── cost proof + budget check
                       │
                       ▼
                 activation ◄── host + authority + handoff evidence
```

Each evidence node names its exact proposition, subjects, premises, checked export, and trusted dependencies. An edge identifies which claim a premise supplies. Two proofs can establish the same proposition about the same realization. A receipt pins one complete derivation; substituting another creates a new evidence root without changing the executable.

| Identity | Precisely what it names |
|---|---|
| `BehaviorId` | Versioned canonical behavior, constitutional defaults, imported meanings, child behaviors and wiring, domain, observations, choices, and external assumptions. |
| `DeployId` | A behavior plus normalized resource limits, deployment targets, physical deadlines, topology, host policy, telemetry policy, and optimization objectives. |
| `TargetId` | Machine profile, required features, exact format, loader and calling convention, memory mode and layout, observation and cost-model versions. |
| `ExecutionPlanId` | A serial plan or the component graph, partition and merge rules, worker range, retry bounds, and region ownership requirements. |
| Realization | Exact artifact digest and length, target, plan, entry point, and schema. Independent of which proof establishes correctness. |
| Admission receipt | References to the behavior, realization, deployment, and selected evidence for source binding, refinement, and bounds. Includes checker lineage, sandbox status, `core_kernel_id`, and `target_cone_id`. |
| Activation | Selected receipt and install chain, `runtime_id`, host, authority, accepted residual assumptions, state schema, owner epoch, and evidence for this handoff. |
| Run evidence | Activation reference, effective engine and workers, sequence, and permitted observations. Live state and telemetry are not admission objects. |

For the booking service, changing *lowest free* to *any free* changes behavior. Replacing a bitset with a sorted set changes the implementation and its evidence. Moving to Wasm changes the machine contract. Changing which compatible node serves the next request changes execution evidence. These are deliberately different operations.

For example, suppose the allocator has a checked upper bound of 80 steps. Tightening its budget from 100 to 90 changes `DeployId`. Admission reuses the source-independent refinement and cost proofs, checks the revised deployment source and `80 ≤ 90`, and issues a new receipt. A budget of 70 needs better evidence or another implementation. An upper bound of 80 does not prove that 70 is impossible.

### Reuse and invalidation

`.cas/objects` and `.cas/receipts` retain the evidence. Heads index verified candidates, archives, refutations, libraries, compilers, and checkers. Promotion advances a reference with recorded ancestry; it does not overwrite a proof. Old language epochs cross a version boundary by a checked conservative embedding, explicit migration, or re-admission. A familiar name is never permission to reinterpret old bytes.

### Trust is scoped by failure mode

| Tier | Components and authority | What a change affects |
|---|---|---|
| **0A · Admission** | The neutral foundation in `WrelaCore`, frozen language contract and `wrela-admit` define and check obligations. The RV64 reference implementation remains separately identifiable inside this trust boundary. | `core_kernel_id` binds all common trusted inputs, including RV64 while it remains in 0A. |
| **0B · Models** | `WrelaTargets` supplies additional machine, device, and trusted domain semantics. | `target_cone_id` binds the transitive scoped dependencies of a receipt, including those reached through proof libraries and admitted tools. |
| **1 · Execution** | `wrela-serve-core` verifies installation, isolates memory, enforces capabilities, and owns durable commit. | `runtime_id` identifies the runner separately. Changing it requires runtime qualification, not rewriting unrelated application proofs. |
| **2A / 2B · Tools** | Authoring, policy, simulation, sidecars, deployment and inspection are product tools. Repository CI and audits are separate. | Tools can advise, measure, and request actions. They cannot manufacture admission evidence. |
| **3 · Producers** | Compilers, agents, generated proofs, experiments, and adversarial fixtures. | Proposals have no authority until independently checked. |

Tooling constructs dependency closures, reverse indexes, migration plans and explanations. Admission checks the supplied forward closure; the runner checks a bounded record tied to the actual live cut, not the planner’s opinion. Neither trusted core needs a general-purpose planner.

A changed trusted definition invalidates dependent evidence for new use, not historical records. An alternative proof is usable only if its entire dependency graph still checks. A change to the common core has correspondingly broad impact. Granularity is limited by the authenticated dependency boundaries; no trusted input can be excluded just to preserve cache hits.

The dependency graph enforces these distinctions. Core does not import plugins or CI. Admission does not depend on the runner or public tools. The trusted Rust cores use safe Rust without third-party crates or build scripts. Trusted Lean excludes proof holes, custom axioms, unchecked decision shortcuts, and unsafe execution. Compiled proof caches are authenticated by content, not timestamps.

On Linux, untrusted compilation, proofs, and executable work run under `bwrap` with seccomp. Drafts and failed attempts live in disposable `.scratch/`. Live state and bounded telemetry live outside `.cas/`. Only admission writes verified artifacts. The runner rechecks digests, installation lineage, sandbox and proof evidence, and trusted identities before loading them.

## 6. A machine is a set of laws

The foundation knows nothing about registers, instruction encodings, endianness, or physical addresses. `TargetMachine` is the interface by which a model supplies execution semantics, program encoding and loading, memory layout, external ABI, observations, and costs. Each instance proves that these six pieces agree. For a CPU, that connects the exact bytes loaded at an entry point to the steps in the theorem. For a dataflow circuit, it connects a configured network and its ports to a stream of observations. Neither has to simulate the other.

**RV64 is a reference and bootstrap target, not the definition of execution.** The common calculus and Wasm application proofs do not depend on RV64 machine facts. An admission that uses an RV64 source checker still depends on that checker. While RV64 remains in the common hash, a change can invalidate even semantically independent evidence. Report all three boundaries honestly. Extract new abstractions from working machines as needed; defer a physical split or independent bootstrap until the benefits justify the migration.

| Target family | Realization of the contract |
|---|---|
| **RV64** | Reference integer machine with bit manipulation, vector, atomic, fence, and entropy extensions. Privileged operation, weak memory, tagged capabilities, and device semantics are separately scoped models. |
| **AArch64 and x86-64** | Native profiles with explicit feature baselines and optional extensions. Each has its own encoding, loading, observation, memory-order, and cost evidence. |
| **WebAssembly** | `wasm_int_v1` and `wasm_simd128` provide bounded integer execution. Private applications have no ambient imports. Shared-region and threaded execution have distinct ABI and synchronization obligations. The host adapter is bound separately from the application. |
| **Specialized substrates** | SIMT kernels, spatial dataflow and FPGA circuits, and probabilistic or physical machines use target-specific observations and refinement laws. A verified controller can instead delegate work and validate a result certificate before committing it. |

`Compact`, `Standard`, and `Bulk` memory profiles bound code, stack, scratch, input, public output, effects, entropy, and private state. A canonical logical encoding supports interchange. A physical ABI describes where those values live on one target. A private in-memory index is neither. A service can preserve a logical map across targets without requiring identical memory addresses or a full map transfer on every request.

Costs are properties of the designated machine. RV64's `CostVec` separates arithmetic, memory, branch, and multiply/divide work. Each axis admits a bound of the form `ceil(a·n/b) + c·floor(log₂ n) + d·n² + k`, with the logarithm term defined as zero at zero. A stream can budget work against the size of a delta rather than the size of its history. Wasm operations and RV64 instructions are not interchangeable clock units. Measured latency, tail behavior, memory pressure, and energy remain evidence about a specific deployment.

### Parallelism is a refinement, not a source directive

Independent calls run in isolated instances. Independent state partitions run concurrently under distinct owners when their state, effects, and durability domains are disjoint. Conflicting work is serialized or governed by a proved coordination protocol. A single request can also use an admitted split/worker/join plan.

For a keyed running sum, a chunk may contain the same key several times. Computing only the final totals is wrong if the contract exposes each prefix. A parallel implementation can compute local prefixes and per-key totals, derive each chunk's offset from preceding chunks, and gather corrected results in input order. The proof establishes the same ordered answers as the sequential view, including duplicate keys and empty chunks.

The plan names exact component realizations and their roles. Its admission evidence binds their receipts and proves coverage, order, resource bounds, and retry rules. The runner checks request, generation, and range identity. No partial join is visible. A state owner commits once; workers never dispatch effects independently.

Private copies are the portable default. `shared_regions_v1` lets workers of one pure public invocation read one frozen backing and write only their own output and scratch. Proofs cover actual byte accesses, including vector tails. The host freezes inputs before launch, waits for all writers before publication, and discards failed generations. General shared mutation requires separate race, synchronization, progress, and observation laws. SIMD, multicore scheduling, and shared memory remain independent choices.

## 7. The interaction boundary

```text
Observe  →  Transition  →  Commit  →  Interact
   ▲                                      │
   └────── typed outcomes and events ─────┘
```

The execution core observes an authorized input, runs an admitted transition, validates its proposed changes, and releases only the interactions permitted by the port contract. **Commit is the point at which a decision becomes authoritative.** What must survive a crash, what can be dropped, and when an interaction expires depend on what the contract promises.

| Interaction | Commit and visibility rule | Failure rule |
|---|---|---|
| Ledger transfer | Persist the state change and ordered payment receipt before acknowledgement or dispatch. | Recover pending work with its original identity. Never discard a committed payment. |
| Display frame | Publish a complete public command buffer for a particular frame generation. | A newer frame may supersede an unpresented one where the display contract permits it. |
| Telemetry sample | Offer a bounded public projection to a nonblocking sink. | Drop on saturation; never delay a business commit. |
| Actuator command | Validate authority, sequence, and validity window against the device's clock contract. | Refuse stale commands and follow the specified safe response. Never blindly replay a past command after restart. |

Each port specifies authority, ordering, durability, visibility, timing, and failure semantics. A runtime binding proves or explicitly assumes how it realizes those rules. The optimizer cannot turn a required receipt into best-effort telemetry, and a device deadline does not disappear because a message was durably queued.

### Durable transactions are one interaction profile

A verified service has no ambient operating-system authority. Its interface with the world consists of typed input frames and proposed output frames. For a durable service the execution path is:

```text
 event + logical state + explicit clock/entropy
                     │
                     ▼
           isolated admitted program
                     │
          validate frame and authority
                     │
       ┌─────────────┼──────────────────────┐
       ▼             ▼                      ▼
     fault         reject                 accept
   no commit    unchanged state     next state + ordered effects
                business reply               │
                                       durable commit
                                             │
                                   ┌─────────┴─────────┐
                                   ▼                   ▼
                              acknowledge       outbox dispatch
                                                       │
                                                correlated event
```

The runtime checks the current owner epoch, input version, output bounds, and capability allowlist. A successful decision binds the durable state delta, sequence, request and effect identities, clock epoch, and pending work. The file-backed runner syncs state, `outbox.wal`, and directories before acknowledgement or dispatch. Other storage bindings must establish the same recoverable ordering.

A crash before commit publishes no tentative effect. A crash after commit leaves recoverable work. A crash after a receiver acts but before its acknowledgement returns can cause redelivery. Exactly one *logical* external action requires a receiver guarantee such as durable deduplication. For a queue-to-database worker, emitting a commit request is not evidence of a committed transaction. The queue acknowledgement follows correlated durable success, even after an ambiguous timeout.

Secret state occupies `SECRET_STATE_BASE`, disjoint from `PUBLIC_OUT_BASE`, and is persisted as opaque owner-only data. Public output is a proved projection, not a serialized copy of state passed through a log scrubber. Telemetry, shadow processes, public replay, and network replies never receive raw secret state.

### Replacement is a verified transition

Two implementations can both refine a contract without being interchangeable at every instant. Suppose a lease service must respond within five delivered ticks. The old implementation has already consumed four. Restoring the account data and starting a fresh five-tick timer breaks the promise even if both binaries are correct from their own initial states.

`Replaceable(A, B, boundary)` is a directional judgment about a handoff, not an equality test on `BehaviorId`. A boundary identifies a consistent cut of the service history, the current owner, and the obligations still in force. For a transfer `T` from A's state to B's state, the proof has two parts:

```text
At the cut:     A's state and T(A's state) represent the same logical facts
                and the same obligations inherited from the history so far.

After the cut:  the observed prefix under A, the handoff, and every permitted
                continuation under B together satisfy the original contract.
```

That includes messages in flight, unacknowledged effects, issued capabilities, resource ownership, remaining deadlines, and recovery if the switch itself fails. Paired-run and distributional laws cover the mixed execution, including the choice of when to switch. A secret-dependent choice between two individually safe implementations can itself disclose information.

A reusable handoff proof states which cuts it covers. At activation the runner checks that the actual cut meets its preconditions. If not, it drains work to a supported boundary or refuses the switch. A proved summary can stand for the prefix; the runtime need not store the entire history. Repeated replacements preserve the same history invariant, and the rollout policy must not starve progress by switching indefinitely.

Within a compatible cut class, one proof of sound export and one of sound import per realization can replace a quadratic collection of pairwise conversion proofs. A class theorem must also preserve mixed histories, authority, timing, secrecy and progress. The common cut is logical: a code-only change can keep a compatible resident representation without scanning or copying it. Direct conversion, canonical transfer and incremental migration each need their own evidence and pause bounds.

### A live handoff

An implementation may maintain resident data, append small deltas, and compact them. Its proof connects each representation to logical state and establishes that replay and canonical export preserve that relation. A private resume image is bound to its implementation; a portable checkpoint is bound to the logical schema.

```text
RV64 / bitset          Checkpoint             Wasm / sorted set
─────────────          ──────────             ─────────────────
book(2) → seat 0       owner(0) = 2           fence old owner, restore
commit sequence 41     treasury = 10          resume effect 41 with same ID
crash before send ───► effect 41 pending ───► cancel(0, 3) → reject
                                              cancel(0, 2) → refund 10
```

The activation protocol verifies the replacement and schema, fences the old writer, restores the last consistent commit and pending work, then grants the new owner authority. Clock discontinuity suspends time-based grants until revalidation. A rollback needs the reverse judgment at the **current** boundary. It selects older code, not older facts. It does not undo a sale. A schema change needs a checked migration. A change of meaning needs a new contract and an explicit account of what happens to existing obligations.

## 8. From one machine to a distributed system

Synchronous `compose` has deterministic bounded routing, ordered external effects, and atomic rollback. Asynchronous composition instead describes actors, principals, transferable channel capabilities, and causally ordered events. The contract says which messages can be delayed, duplicated, lost, or reordered, which nodes can fail, and what progress requires of the environment.

### Assumptions are dependencies

An assumption names a predicate on a port's events, the relevant observation map, and the conditions under which it is required. Connecting a supplier creates a proof obligation: its guarantees must imply that predicate under the shared projection. Matching port names or data types is insufficient. Internal events can be hidden only after preserving visible order, durable boundaries, and progress.

```text
Booking service     requires acknowledged transactions to survive restart
    └─ WrelaStore   establishes that property given ordered persistent writes
         └─ WrelaOS establishes those writes given the block-device contract
              └─ NVMe binding requires the device to honor completed flushes
```

The **residual trust boundary** for a claim is the set of premises still open after following the selected evidence down through the actual deployment. Here, a device flush guarantee remains open unless device evidence discharges it. The separate assumption that a buyer ID identifies the caller is unaffected by the storage proof.

The resolver traverses checked dependencies, replacing a discharged premise with the supplier's own requirements. It reports each remaining predicate, the component relying on it, and the path to the claim. It rejects incompatible connections, impossible environments, and circular justifications without an independent invariant or progress argument. Policy can explicitly accept an external assumption or refuse activation; accepting it never turns it into a theorem.

### Distributed refinement

A replicated service refines a logical history. For linearizability, completed operations must fit a legal sequential history respecting real-time precedence. The proof connects actual node binaries, quorum actions, recovery, and network histories to that specification. Causal consistency, transactional serializability, and Byzantine accountability have different obligations. The domain libraries supply the relevant history, adversary, simulation, and evidence models.

`deploy.wrela` describes placement, replicas, failure domains, transport, resource budgets, and service objectives. The implementation chooses a protocol and proves it under the declared fault model. Co-location may eliminate a transport or permit fusion; it cannot delete a customer-visible durability or consistency guarantee. `WrelaStore` applies the same pattern to replicated persistent storage over modeled block devices.

## 9. Deployment and the physical trust boundary

`wrela deploy` resolves a behavior to compatible installed candidates. `wrela-noded` applies signed activation decisions. Selection filters by trust identities, target features, ABI, observation scope, plan, resources, residual assumptions, and authority **before** ranking. The runner rechecks the selected evidence, authority, and replacement boundary at activation. A host probe can disqualify a receipt; it cannot add a feature to one. A scalar fallback requires its own admission and permission before dispatch.

The same logical service runs under different host contracts. Selecting a different runtime reuses the behavior, not necessarily the executable or the proof about its host.

| Execution boundary | What runs there | What remains outside the application theorem |
|---|---|---|
| **Browser or edge isolate** | Admitted Wasm and a narrow frame adapter; a state owner can use transactional platform storage. | Engine/JIT, browser or provider isolation, storage and transport bindings. |
| **Linux sandbox** | `wrela-serve-core` launches a compatible native, emulated, or Wasm artifact with explicit resource and capability limits. | Linux, sandbox enforcement, engine or emulator, filesystem and device assumptions. |
| **Microkernel VM** | WrelaOS boots the admitted service with a small virtual device map under a microVM monitor or WrelaHV. | The particular hypervisor, virtual hardware, and host assumptions not covered by the selected proofs. |
| **Dedicated image** | WrelaOS boots directly on a board or dedicated machine with signed image selection and recovery. | Firmware, hardware conformance, and physical assumptions beyond the modeled platform. |

WrelaOS implements five narrow responsibilities: page isolation, timer preemption, journaled storage, framed network I/O, and entropy delivery. Privileged ISA and device models connect traps, page tables, interrupts, DMA ownership, barriers, VirtIO, and NVMe to those guarantees. Public HTTP, TLS, and certificate handling terminate at a separate edge proxy, even when the proxy is itself verified. The guest does not acquire a shell, package manager, or general-purpose network stack to run one service.

WrelaHV moves isolation below guest operating systems. At the hardware boundary, capability-aware RISC-V, verified silicon, measured boot, and attestation connect an installation to a particular platform under explicit root-of-trust assumptions. Self-hosted admission and a minimal independently bootstrapped checker reduce reliance on the original build toolchain. The purpose of each lower layer is to **discharge a named assumption of the layer above it**. An application receipt alone never certifies the entire stack.

## 10. The same architecture reaches the screen

A full application can describe its persistent model, backend transitions, client state, and presentation in one vocabulary. The client and server are separate machines with a typed protocol. The server remains authoritative for a booking even if the client renders an optimistic reservation.

```text
state + Theme + viewport + tick
    → view → bounded Widget tree → layout fold → public DrawCmd buffer
                                  └───────────→ semantic accessibility tree
```

The client owns input routing, focus, layout, animation state, and authorized presentation. Exact geometry and explicit ticks make a frame reproducible. A visual contract can require disjoint hitboxes, minimum target sizes, contrast, viewport containment, and masked output. A browser shell presents commands through WebGPU or Canvas2D and bridges text input, shaping, and accessibility. A desktop or embedded shell consumes the same logical scene. Headless tests compare command streams without a display.

This boundary extends to creative and scientific systems. A rendering contract can state a lighting equation and error tolerance without prescribing a rasterizer. A control system can state a safety envelope over a hybrid physical model. Probabilistic, population, spiking, and quantum models belong in scoped domain and target libraries with their own laws. A visual critic, a measured physical response, and a proved bound are different evidence. None requires an unrelated ledger to trust a graphics engine or a physics model.

## 11. Continuous verification and improvement

Compilation is a continuing search attached to a `BehaviorId`, not an event attached to a release. Each behavior has a population of realizations and a library of ways to prove them. Search can pause, resume, or run on other machines without interrupting the service. There is no global winner: an edge device may favor a small resident image while a batch service favors throughput. Both can use the same algorithm proof.

1. **Search.** Agents, conventional compilers, optimizers, and trainers work in isolation against a pinned `BehaviorId`. A candidate can change representation, fuse components, vectorize, shard, or synthesize a new algorithm. The output is always evidence for a concrete realization.
2. **Admit.** Check correctness and required bounds independently of novelty or speed. A valid but slower implementation remains valid. A promising benchmark cannot rescue an invalid implementation.
3. **Compare.** Keep a Pareto frontier within compatible cost models and workloads. Preserve structurally different solutions in a MAP-Elites archive. Monotone promotion requires no regression on protected axes and a strict improvement on at least one. Statistical objectives use held-out cases and confidence gates, not the optimizer's training samples.
4. **Exercise.** `wrela dst` runs actual admitted programs under seeded faults, crash cuts, partitions, and schedule changes. Differential tests compare models with real engines and hardware. A negative fixture must fail at the intended boundary. A finite run can expose a violation or leave an obligation pending; it cannot prove eventual progress.
5. **Roll out.** An isolated shadow evaluates permitted traffic with no external effect capabilities. Compare decisions, ordered effects, projected state, and cost. Where the contract permits choice, compare legality rather than bitwise equality. Canary policy proposes a signed activation. Passing a shadow trial does not prove `Replaceable`; the execution core still checks the handoff.
6. **Learn.** `wrela obs` ties bounded public telemetry and replay slices to precise run identities. Sidecars never block primary execution. Authorized workload profiles guide search; surprising histories return to the author. `wrela distill` extracts shared lemmas when the verified library plus rewritten proofs is smaller across multiple distinct contracts.

Within the verified store, two kinds of knowledge accumulate independently. **Executable knowledge** is the set of admitted ways to run a behavior. **Mathematical knowledge** is the set of reusable arguments that make the next realization cheaper to establish. A new ordered-scan lemma can improve the economics of hundreds of contracts without replacing a single running binary.

Experimental knowledge lives separately. Search trajectories, learned rankings, failed proofs and measurements can guide the next attempt but never discharge an obligation. Cheap isolated screening allocates verification capacity to promising candidates and exploration; only the ordinary independent gate can admit them. A change of objective re-ranks the surviving population rather than deleting it.

The evidence remains legible all the way through. **`[PROVED]`** identifies the exact kernel-checked theorem. **`[ASSUMED]`** identifies what a port, engine, or environment must supply. **`[CRITIC]`** identifies an empirical objective. Measurements, bounded solver results, unsupported cases, and pending obligations retain their own labels. A deployment can produce an audit record connecting the authored promise, admitted bytes, activation, and observed history without confusing those kinds of evidence.

## 12. A miner that mines itself

A deployment can reserve a fixed share of host compute for mining, lend idle capacity, or opt out. A supervisor outside the miner enforces one budget across profiling, synthesis, learning, proof checking, shadows and recursive jobs. Private fleets can divide the work. The service continues when every miner stops. Only approved workload summaries guide search; the contract still covers every legal input, including cases production has never seen.

The search procedure can itself be a search subject. Wrela exposes its editable representation without imposing a common implementation language. A Tier 3 heuristic can use learned models or external proposals under independently enforced privacy, resource and authority limits. Authorizing a job does not certify the searcher. Tools whose correctness is relied upon need independent evidence; an untrusted proposer can instead have every result checked. Replaying recorded proposals is not the same as reproducing stochastic discovery. One generation proposes another, and the accepted successor actually runs the next search. The same mechanism targets lowering, checkers, representation proofs, scheduling, learned models and proof distillation. Each tool has an explicit contract, evidence mode and replacement authority.

```text
miner 0 → better search procedure → miner 1
miner 1 → better search over successors → miner 2
miner 2 → new compiler or proof technique
        → retry eligible applications under their original contracts
        → feed newly admitted work into the next round of discovery
```

The design borrows the Gödel machine's central question: **is switching now better than letting the current system keep searching?** An optional proof-only policy requires a checked comparison under an explicit bounded model, utility, cost and remaining horizon. For a real workload, distinguish measured gains from that mathematical claim. The incumbent basis checks the successor; a miner cannot certify itself, alter its objective, multiply its budget or change the authority that decides whether to switch.

The Bitter Lesson shapes the engineering choice: invest in search and learning that can exploit more compute across many problems. A hand-written tactic is a useful seed, not a permanent limit. Qualify the seed against the strongest frozen alternatives, compare successive miners at equal compute and charge the work of discovering them. Distinguish a self-rewrite, a gain on new tasks and a net gain over continuing the incumbent search. Then measure whether more compute changes the result.

A tool improvement expands what is worth trying, not what is automatically safe to deploy. Each installation can revisit old contracts, including ones that did not previously use the tool, and independently verify new candidates. Preserve pins, history and rollback. Measure progress by the additional problems solved and the net cost saved on unseen work, not by how often the miner rewrites itself.

---

## The architectural invariant

A person can ask **“Why was this refund allowed?”** and follow the answer from the event to the activation that handled it, through any handoffs since the sale, and back to the ownership rule. The evidence shows which implementation enforced the rule, which component established caller identity, and what still had to be trusted. They do not need to understand the allocator, the compiler, the proof tactics, or the processor to review that decision. An independent reviewer can go further and inspect every one of them.

That is the point of the vertical architecture. **Make the promise easy to inspect, the implementation easy to replace, and the distance between the two independently checkable.**

### Design lineage

- [Architecture baseline](ARCHITECTURE.md) · [Authoring guide](AUTHORING_GUIDE.md)
- [Base grammar and ABI](../wrela/GRAMMAR.md) · [Canonical grammar and wire bindings](PRODUCTION_EXPANSION_PLAN.md#px-13--bind-canonical-grammar-wire-and-rv64-admission) · [Declarative refinement and execution](PRODUCTION_EXPANSION_PLAN.md)
- [Trust tiers](../AGENTS.md) · [Mechanical separation](TCB_SEPARATION_PLAN.md) · [Paired-run evidence](../cas_seed/e2e_proofs/extended/README.md)
- [Vertical stack and physical trust](WRELA_VERTICAL_VISION.md) · [Visual language and scanout](WRELA_VISUAL_UI_DESIGN.md)
