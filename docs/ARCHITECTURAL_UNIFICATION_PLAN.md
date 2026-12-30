# Architectural unification: verified replacement and a toolchain that improves itself

**Decision:** Start from [Production Expansion](PRODUCTION_EXPANSION_PLAN.md) **G4** (`PX-42`) on `main`. Turn the machinery on itself. An application, a compiler, a proof searcher, and the miner that proposes their replacements are all subjects of the same refinement and evidence system. Spend a bounded share of compute finding better implementations **and better ways to find them**. Feed verified discoveries back into existing applications without changing their contracts.

**Status:** In progress. Checked items record package work; only the corresponding integration gate establishes a release capability. Open items and research hypotheses are not verified results. This implements the **foundation** of [Wrela's target architecture](TARGET_ARCHITECTURE.md), not every product or physical platform it enables. It supersedes no G4 gate. RV64 stays the reference machine and bootstrap route. Separate mathematical independence from physical extraction and a second bootstrap, which are not release prerequisites.

**How to use this document:** Read the [release gates](#release-gates) and contracts A–H first. For mining and recursive self-improvement (RSI), start with [contract G](#design-contract-g--production-mining) and [contract H](#design-contract-h--a-toolchain-that-searches-itself). The [delivery graph](#delivery-plan-and-dependency-graph) assigns **60 work packages** across **11 topological levels** (9 levels / 28 packages to F5 / Hub) to ten implementation tracks, a parallel [research program](#track-p--permanent-research-experiments), one lean baseline gate (`AU-00`), and integration owners. Gate names (`R1`) and package IDs (`AU-R1`) are distinct. Dispatch by dependency, not section order. Each package names its write surface, deliverable, and live acceptance test. Names of new types, files, suites, and commands are proposed interfaces. Resolve actual paths against the pinned G4 checkout (`762bef7`) at F0. Clean breaking changes to G4 store layouts, receipt formats, digest encodings, and CLI/JSON schemas are explicitly approved to keep Tier 0A and Tier 1 minimal while retaining all verified G4 capabilities, regression suites, and Track H live hot-swap.

**Three programs, two releases here.** The foundation establishes what can safely change. Autonomous improvement discovers better ways to implement it. [Wrela Hub](WRELA_HUB_PLAN.md) distributes verified discoveries under separate authorization. Start research on G4 as soon as the experiment rules are in place. **F5 hands the foundation to Hub, backends and adopters without waiting for a single research result.** R4 qualifies autonomous improvement against that foundation without requiring Hub. Neither release may silently change the other's trusted inputs.

## Architectural invariant: producer independence

> **Wrela must never prescribe the intelligence required to improve Wrela.**

Fix the behavior, proof obligations and operational limits. Leave the method of discovery open. A human, compiler, external agent, recursive miner or future system can invent its own algorithms, representations, tools and proof strategies, bypass WrelaIR and submit machine code directly with the required evidence. Adding a producer that uses an existing evidence route must not require a trusted plugin, a new admission rule or a change to the contract.

An authorized contributor must be able to work from a scoped, read-only export of verified knowledge and submit a proposal through the installed toolchain **with the built-in miner, RSI and Hub absent**. External intelligence, accumulated knowledge and recursive improvement can each contribute independently. The foundation must remain useful even if autonomous search never pays for itself.

## Architectural invariant: discovery independence

> **Wrela must let computation expand its own vocabulary, representations, search procedures and learning mechanisms without expanding the trusted foundation.**

Producer independence leaves **who** discovers a solution open. Discovery independence leaves **how the space of solutions is defined and explored** open. A miner can invent an operation, change how it assigns credit for partial progress, or replace its entire search language. It must still answer the original question through an existing checked route. A new physical assumption or trusted judgment needs separate review; calling it a primitive does not make it true.

Prefer mechanisms that can use more computation to discover structure over permanently hardcoding the structure we expect. Treat this as a hypothesis to test, not a reason to discard a winning hand-written method. [Contract F](#discovery-problems-and-feedback) defines the interface, [contract H](#the-bitter-lesson-as-a-testable-design-rule) describes what can change, and [Track P](#discovery-experiments-within-track-p) tests whether those changes help.

## Which risks should we test first?

Start three comparisons on G4 as soon as their harnesses work. Use the [simplifier experiment](#au-p9--exp-9-close-the-first-self-hosting-loop) as the first concrete self-hosting target. Do the next hundred contracts get cheaper after learning from the first hundred? Does a miner improve its own search enough to repay the cost? Does the result help an unrelated family? All three can fail even when every generated artifact is correct.

| Risk | First experiment or check | Decision if the hypothesis fails |
|---|---|---|
| Synthesis does not scale | P1: verified solves per compute by difficulty | Keep bounded producers. Locate the limiting stage before buying more compute. |
| Abstractions do not transfer | P2: retained vs reset knowledge; O3 and L6: unseen consumers | Keep verified sharing. Do not promote the new library on compression alone. |
| Search is trapped in the original encoding | P8: cross original and learned representations with both search procedures | Retain the best verified path; measure translation overhead and lost coverage. |
| Failed attempts give too little useful feedback | EXP-10: compare feedback at equal total cost | Retain the simplest competitive signal. Never turn partial progress into partial admission. |
| An invented operation helps only its training examples | EXP-11: remove it and repeat on unseen families | Keep the original vocabulary; publish the limits of reuse. |
| A tool improves applications but never its own producer | P9: rebuild the generator with the pass it synthesized | Identify the first missing causal edge. Do not count a standalone speedup as self-hosting. |
| Search improves only a weak seed | P3: matched forks; L5/X5: champion and continuation controls | Keep the strongest qualified miner. Report mechanical wins separately. |
| Checking consumes the gains | P4: first and marginal proof costs | Reuse profitable mechanisms; keep direct admission everywhere else. |
| Live replacement is too costly | H1–H5: prove supported cuts; P5: measure pause and recovery | Limit deployment to covered cuts within budget. Missing mandatory witnesses still block F4. |
| Production interference or negative return | P6: cost ledger, then M6/Y2: real load and recovery | Stop live mining; retain approved offline work. |
| Evidence growth or machine coupling | E/T and P7: independent invalidation oracle and non-register witness | Bound closures, split indexes and report actual shared trust. Never hide a dependency. |
| Trusted cores grow unchecked | AU-00: ledger & ceilings; every integration: enforce allocations | Move construction out of trusted code or require a separate budget decision. |
| Scoring rewards the wrong behavior | S1: independent adversarial scoring; L6/X5: sealed transfer | Disqualify the affected result, retire leaked panels and repeat independently. |

## What should be possible at the end?

A team runs a booking service. It asks why a refund was authorized, what must still be trusted for that answer to be correct, and whether a newly synthesized Wasm implementation can replace the running RV64 binary **right now**. Wrela answers all three using the same evidence graph.

The replacement keeps a queued payment receipt, the caller's authority, and the remaining time on a lease. If the new implementation cannot honor that history, Wrela explains the missing condition and leaves the old owner in place. A shorter proof discovered tomorrow changes neither the binary nor yesterday's audit record. A tighter deployment budget reuses the functional proof. A change to who can claim the refund produces a new behavior.

Then the miner improves **its own search procedure**. Its successor finds a better proof strategy, and that strategy makes a customer’s unchanged contract cheaper to implement. An independent installation receives the tool improvement and repeats the search locally. Neither installation had to send anyone its private source or production traffic. Trace the entire result back to the parent generation, including what it cost and what would have happened had the incumbent kept searching.

**Architectural test:** Can a new implementation, domain law, interaction policy, or proof strategy enter through a checked interface without adding a special case to the common core? Require a working example and a rejected near miss for each answer.

### Release gates

| Gate | Must demonstrate | Not sufficient |
|---|---|---|
| F0 · Baseline | Reproduce G4, pin trust and complexity budgets, identity principles, ownership, minimal interoperability vectors, proof-mining representation and independent experiment rules. | Freezing ten speculative schemas or waiting for a research win. |
| F1 · Reference-machine boundary | Compose checked refinements through RV64 and Wasm. Show Wasm application correctness without RV64 execution semantics, then expose all actual RV64 bootstrap and identity dependencies. | Moving files, hiding shared trust inputs, or implementing Wasm by translating through RV64. |
| F2 · Reusable evidence | Two derivations for identical bytes; budget-only recheck; exact dependency invalidation; clean evidence-graph `.cas/` store, crash-safe root commits and runtime verification. | A JSON graph around an opaque old receipt or trusting cached proof status. |
| F3 · Open systems | Compute residual assumptions from checked provider bindings. Execute durable, supersedable, best-effort, and expiring interactions under distinct laws. | Matching names, accepting circular assumptions, or using a durable queue for every effect. |
| F4 · Lifetime correctness | Verify and execute directional replacements across representations, targets, and crashes, including time, outstanding effects, ownership, secrecy, and randomized histories. | Two correct binaries, a round-tripped checkpoint, or a passing shadow comparison. |
| F5 · Foundation handoff | Clean bootstrap and fresh-store re-admission, independent extension, measured trust and runtime budgets, support matrix and versioned consumer fixtures. | Waiting for RSI, or claiming Hub compatibility without checking the interface. |

**Autonomous improvement gates.** R1, R2 and R3 are independent qualifications, not sequential milestones. Publish each result and its exact scope as soon as it passes. Only R4 joins all three with F5 and requires a live, causally connected demonstration. Experiments can start on G4; qualification requires the named foundation interfaces. Negative evidence is a valid experiment result, not a capability pass.

| Gate | Must demonstrate | Not sufficient |
|---|---|---|
| R1 · Synthesis and knowledge | Blind two-target synthesis, automated abstraction discovery, real reuse and a measured gain on unseen work with F2 evidence. | Memorization, shrinking proofs without improving future work, or dropping coverage. |
| R2 · Production mining | With a fixed producer portfolio and allocation, autonomously discover, qualify and install a genuine improvement through F4 while serving. One integrated 24-hour soak, with drift and recovery. | Offline benchmarks alone or service dependence on the miner. |
| R3 · Recursive improvement | Offline on F2: two structural successor generations, net benefit over strong controls including continued search, and transfer to unseen contracts at an independent installation. | A weak seed, a precomputed winner, a faster microbenchmark or a claimed utility proof from measurements. |
| R4 · Improvement handoff | Combine R1–R3 on F5. Follow a workload shift through live replacement, recursive tool improvement and independent adoption. Reproduce recovery and operator controls. | Changing the foundation silently or requiring Hub for discovery. |

**Stop rules:** If F1 cannot isolate a real dependency, keep the dependency and block the isolation claim. If F2 cannot reconstruct a trusted judgment from its evidence, do not migrate the store. If F4 cannot preserve a history, refuse that handoff. If a miner cannot establish a gain, retain the incumbent and record the cost. Failure to demonstrate a research gain blocks the corresponding R gate, never F5 or production traffic. Keep shipping independently qualified capabilities with their actual limitations. R3 is not authorization to deploy a miner. Never compensate for a failed architecture gate with better benchmarks. A gate may be a useful stopping point without authorizing the next capability.

## Execution policy and trust boundaries

Follow the active [AGENTS.md](../AGENTS.md) and inherit G4's quality, sandbox, corpus, and measurement requirements. Greenfield mode means one independent adversarial review round per PR at the code-ready SHA, fixes, then automated re-verification. No repeated review loops. An ownership lock coordinates changes; it does not relax any invariant.

- **Tier 0A:** target-neutral mathematical definitions, the separately identified RV64 reference implementation, the frozen language contract, the designated challenge and source binding, evidence validation, and the minimal admission writer. No imports of target instances, CI, runner, product tooling, or untrusted proof libraries into the foundation. A proof may use verified library results; the library cannot choose the goal.
- **Tier 0B:** trusted target, device, and domain semantics in `lean/targets/WrelaTargets/`. Include the full transitive trusted closure, including references through tools and proof libraries. The existing RV64 reference is not a new plugin. Never duplicate a decoder or make a trusted dependency disappear by renaming it.
- **Tier 1:** `runtime/wrela-serve-core/` verifies installed evidence and live preconditions, enforces capabilities, isolation, ownership, and persistence. Keep `runtime_id` distinct. No miner, planner, shadow, telemetry, or network registry in the admission or request path. The gate checks supplied evidence; it does not search for it. No arbitrary callbacks from evidence.
- **Tier 2A:** public CLI, explanation, policy, search orchestration, authoring, DST, and observation. Stable JSON, exit codes, version diagnostics and installed operation outside Git. **Tier 2B:** `scripts/`, `lean/ci/`, `verify.sh`, and `.audit/`; no public dependency on these.
- **Tier 3:** candidate generators, IRs, proof authors, untrusted artifacts, and negative inputs. Run untrusted Lean, exporters and executable work only under the approved `bwrap` and live seccomp policy. Use isolated `.scratch/` and remove it on exit. Never write host data into formerly untrusted writable paths. No drafts, submissions, measurements, checkpoints, or logs in `.cas/`.
- **Hard rules:** only `propext`, `Quot.sound`, `Classical.choice`; no `sorry`, custom axioms, `native_decide`, `bv_decide`, `unsafe`, `partial`, `implemented_by` or IEEE floats in trusted Lean. Tier 0/1 Rust: `#![forbid(unsafe_code)]`, zero third-party crates and no `build.rs`. Keep adjacent canonical admission invocation with cleared environment, authenticated content manifests outside `.lake/`, and the full sandboxed six-kernel quorum. No new fast path based solely on signatures, hashes, a library theorem, one kernel, or a producer's assertion.
- **Evidence:** every new semantic or safety rule includes a concrete negative fixture rejected by the real owning boundary for the stated reason. Never install an invalid candidate to simulate a failure. Name the exact theorem, bytes, domain and environmental scope of every `[PROVED]` result. Solver findings, performance, finite runs, and accepted assumptions are not proofs.

### Trusted complexity budget

**Builders propose; small checkers decide.** Tier 2A builds closures, reverse indexes, explanations, migration schedules and activation plans. Tier 0A forward-checks a bounded supplied closure against the mandatory judgment and owns verified root publication. Tier 1 verifies the install chain, validates a bounded activation record against the actual cut and enforces durable single ownership. Neither trusted Rust core acquires a general planner, reverse index, policy engine or migration scheduler. An untrusted index may miss an opportunity; it must never establish validity.

- AU-00 measures the actual G4 baseline and publishes numeric per-tier ceilings and per-package allocations **before** additions. Use the guide's approximate 2–3k admission and 1–1.4k runner Rust LOC as design targets, not assertions about G4. Default to no growth over baseline until an allocation is approved. If already over target, publish the gap and a reduction plan.
- At every F and R gate report absolute, parent and G4 deltas for formatted Rust LOC, Lean definitions and theorem statements, trusted imports and public interfaces by 0A, each touched 0B cone and 1. Count parsers, durable formats, decision branches, runner states, normal/recovery edges and peak stack/memory. Publish the state transition table and the tests covering each edge. Include generated and transitively trusted code; moving a helper does not erase its cost.
- Block a new unbudgeted trusted surface, unexplained growth or cap breach. First move construction to tooling or an admitted procedure. A necessary increase requires a separate explicit budget decision, rationale, removed alternatives, identity impact and independent review **before** integration. No metric buys a trust exception. Exercise the ledger with a deliberately over-budget change and a new unregistered recovery transition.

### How to run each PR

Use `wrela-gcp-exec --name au-<package>-<worker> -- ...` on `wrela-dev-heavy` for all builds, proof checks, tests, benchmarks, and integration suites. Wrap heavy commands individually under `scripts/run_guarded.sh`. Local work is Git, editing, reads, and lightweight boundary or plan checks. Never share a live remote workspace between workers. Refresh the warm base at each integration gate, not during another worker's run. Record VM, toolchain, engine, allocation, base SHA, candidate SHA, cache and command. If capacity is unavailable, queue or report blocked; do not bypass the guard.

Run on the remote checkout for each PR, substituting the actual registered suite:

```sh
cargo fmt --check
bash scripts/run_guarded.sh cargo clippy --locked --workspace --all-targets -- -D warnings
bash scripts/run_guarded.sh cargo test --locked --workspace
bash scripts/run_guarded.sh lake build WrelaCore WrelaTargets WrelaCI
python3 scripts/check_tcb_boundaries.py --strict
python3 scripts/check_tcb_boundaries.py --self-test
bash scripts/run_guarded.sh ./verify.sh --suite <affected-suite> --jobs 3
```

Run the affected real pillar(s) for every Tier 0/1 change. Check `#print axioms` on the touched judgments and their compositions, not just the umbrella. Capture trusted definition and dependency diffs. Run a clean guarded `./verify.sh --suite all --jobs 3` at **every** F and R gate, including G4 suites, plus the applicable gate-specific checks below. Keep deterministic regression suites separate from scheduled research campaigns; a foundation build exercises all shipped code but has no dependency on an experimental score, soak or unpublished module. Rebuild and re-admit affected artifacts on the actual integration SHA. Do not reuse a green badge from a sibling branch. Register tests with their owner when the implementation lands. No inert public switches, optional skips counted as passes, or fake execution modes.

## Design contract A — refinement is the common interface

### One judgment, different preservation laws

Use the G4 relational calculus rather than creating a second interpreter. Names below denote obligations, not mandatory surface syntax.

```text
Concrete ──[state relation R, observation map π, assumptions A, laws L]──► Abstract

R(c, s)                  concrete facts represent the abstract state and obligations
π(history)               public observations, including ordering and commit boundaries
A(environment, history)  named premises on the environment
L                        obligations derived from the abstract contract and target
```

A refinement covers initialization, every legal input at reachable states, two-sided acceptance, closed frames, outcomes, ordered effects, resource ownership, recovery, and progress. The producer cannot select a weaker `L`. Define identity and composition. For `C → B → S`, compose state relations through an intermediate witness and observation maps in arrow order. Check that the first step supplies all premises of the second under the projection. Preserve remaining external requirements explicitly. Prove termination of hidden finite work or state and justify the fairness premise. Compose bounds in compatible units; never add raw Wasm and RV64 instruction counts as if identical.

| Claim | Additional evidence required |
|---|---|
| Synchronous composition | Disjoint frames or explicit shared-owner rules, typed routing, atomic rejection, exact visible effects, no lost resources. Demonstrate modular and fused forms. |
| Concurrent histories | Invocation and response IDs, pending calls, real-time precedence, linearization witness where claimed, and correspondence to actual steps. Use a bounded register and disjoint owners, not a general consensus claim. |
| Information flow | Paired executions preserve public observations modulo named releases. Cover timing-model observations, variable lengths, selection and recovery. Functional simulation is not a secrecy proof. |
| Probability | Preserve the induced finite distribution under the stated source, including conditional laws across a handoff. Matching support or testing many seeds is insufficient. |
| Time and recovery | Correlated triggers, outstanding deadlines, clock domain, progress under named assumptions, crash cuts, and no erasure of pending work by hidden transitions. |
| Device or host binding | Prove the map from a concrete interaction protocol to the port contract, or retain the exact external premise. A working emulator is not silicon evidence. |

**Small foundation rule:** inventory the existing trusted rules. Keep typed values, predicates, relations, observations, and composition in the common foundation; factor reusable behavioral laws above that basis. Put specialized theories in checked libraries or, where genuinely additional trusted semantics are needed, scoped Tier 0B modules. Authoring syntax expands by certified rules. Do not cut code to meet a constructor count. Prove conservative correspondence for migrated judgments, or issue a new version and record the reason. No weakened legacy challenge as a fallback.

### RV64 is a reference machine, not a mandatory intermediate language

There are three different independence claims. F1 requires the first two and reports the third honestly.

| Boundary | Required evidence |
|---|---|
| Behavior | No ISA, layout, instruction count, or target-specific execution premise in generic semantics. A change of target does not change the behavior. |
| Application refinement | Generic refinement and a Wasm application proof use no RV64 decoder, registers, cost axioms, or translation through RV64. Prove this on actual theorem dependencies, not directory names. |
| Bootstrap and trust | The verified RV64 checker may still certify the source. Record that edge and the current common hash boundary. A semantically disjoint proof can still require re-admission after a global identity change. |

Keep the single RV64 implementation in its G4 home and common hash. Enforce a neutral subgraph inside the existing packages. Extract a shared law when two working machines need it, retain genuinely local facts with their target, and prohibit new reference-specific dependencies above that boundary. Preserve G4's six `TargetMachine` interfaces: semantics, encoding/loader, layout, ABI, observations and costs. The common calculus can quantify over their laws, not assume a particular register, address, trampoline, engine or cost table. Keep machine selection and binding code within its actual trust boundary. A checker cannot certify its own bootstrap.

**Revisit physical extraction** when measured invalidation costs, an RV64-free installation requirement, or another substrate justifies it. That separate migration must update the actual trust inputs, callers, caches, receipts and guide together. Require an independently rooted equivalent checker path before advertising full RV64 independence. Do not make that migration a dependency of mining.

## Design contract B — content-addressed claims, not a monolithic receipt

### Identities and canonical bindings

Use one clean, domain-separated canonical encoding for `Contract`, `Realization`, `Claim`, `Evidence`, `AdmissionRoot`, and `Activation` (breaking cleanly with legacy G4 digest encodings and plan layouts rather than carrying dual-version shims). Separate proof derivation identity cleanly from the structural execution plan inside `Realization`, and keep full derivation references inside checked `Evidence`. Do not introduce a recursive hash between realization and receipt.

| Record | Required contents and authority |
|---|---|
| Contract | Canonical behavior, defaults and imported semantic closure. Environment premises, legal domain, release and interaction semantics are behavior. Authored provenance and source correspondence are separate evidence. |
| Realization | Exact bytes and length, target, designated entry, external and state schemas, structural plan with component realization digests, worker limits and ownership requirements. No proof choice, policy ranking, or actual execution address. |
| Claim | Versioned proposition, exact subjects, quantified domain, observations, assumptions and conclusion. Examples: source correspondence, refinement, absolute cost bound, budget comparison, composition, supplier discharge, handoff. A claim identifier is not evidence of truth. |
| Evidence | One derivation of one claim, ordered typed premise references, actual checked exports and proof dependencies, rule version, kernel/sandbox evidence and trusted closure. Bind referenced tools and their own evidence; include obligations reached through prooflib. |
| Admission root | Select one complete valid derivation per required goal. Bind source, behavior, deployment, target, plan, realization, trusted identities, exact bounds, and unresolved assumptions. Only Tier 0 can issue or install it. |
| Activation | Pin the selected root, installation chain, host/engine and `runtime_id`, accepted residual policy, capability scope, handoff judgment, schema, owner epoch, sequence, and snapshot version. Live state, addresses, secrets and telemetry stay outside the verified store. |

Use domain-separated, versioned canonical encodings with explicit lengths and numeric bounds. Pin byte vectors and malformed cases for every record. Verify referenced bytes before interpretation. Require acyclic, bounded dependencies with exact edge types, expected subjects, and complete reachable closure. Reject mixed schemas, unrecognized rules, cycles, duplicate/conflicting bindings, missing artifacts, excess work, or changes of predicate under a familiar label. A premise may only fill the designated slot. Logical recursion inside a proved invariant is not a cycle in the evidence graph.

**Judgment versus cache:** the trusted challenge defines the claim and its mandatory premises. A cached node can be reused only through a verified install chain and fresh identity, integrity, dependency and scope checks. Require six-kernel evidence for new root obligations and every new trusted theorem. A reused subproof does not waive G4 quorum checks. Keep any `K1.bin` or `C.bin` derivation explicitly identified and within its checked theorem; no change to production quorum policy in this plan.

### Invalidation and crash-safe store commits

| Change | Required outcome |
|---|---|
| Different proof, identical subjects | Same realization and behavior, new evidence root, old proof remains inspectable. |
| Budget 100 → 90, existing bound 80 | Same behavior, bytes and refinement node. New deployment source check, comparison and receipt. With budget 70 report insufficient evidence, not impossibility. |
| Lowest free seat → any free seat | New behavior; no old proof credited without a checked relationship to the new claim. |
| Scoped SIMD or domain definition changes | Invalidate every dependent path for new use, including indirect ones. A disjoint derivation remains eligible after validation. |
| Common trusted input changes, including RV64 while hashed in 0A | New `core_kernel_id`; invalidate affected roots globally. Never promise definition-level precision beneath a coarser authenticated boundary. |
| Runner, capabilities or ownership changes | Requalify activation. Do not rewrite the functional proof. Revoke stale authority at the decision boundary. |

Bump `.cas/` cleanly to the F2 evidence-graph format with zero legacy G4 store reader or migration shims; re-admit cleanly into fresh stores on format bump. Only the Tier 0A admission writer can commit a verified record under exclusive lock; it checks parent, format version, and head at every durable transition. Stage untrusted material strictly outside `.cas/`. Atomically publish verified new roots and heads (`fsync` plus directory `fsync`); test interruption around write/sync/head boundaries so no partial or corrupt root is ever executable. Keep store-format cleanliness distinct from replacing a **live service** (Contract E / Track H).

## Design contract C — assumptions are executable dependencies

Give every assumption a canonical predicate over a typed event projection with scope, quantifiers, trigger and time domain, correlation rules, and failure model. Give guarantees the same vocabulary. A supplier satisfies a requirement only through a checked implication after projection. Check that relevant environments and continuations exist. No assumption may require the consumer to make progress, assert its own state invariant, or discharge non-vacuity.

```text
Required:  acknowledged booking survives restart
  supplied by a checked storage adapter given ordered persistent writes
    supplied by a journal binding given persistent flush semantics
      residual: the named storage device honors completed flushes
  separate residual: the principal presented as buyer is authentic
```

For a selected claim and binding graph, traverse checked supplier edges. Replace each discharged requirement with the supplier's own open premises. Preserve distinct scopes and record every provenance path when deduplicating identical predicates. Reject circular self-support; a mutually dependent protocol needs one independently proved joint rule with explicit progress premises. Unknown binding is not the same as a declared external assumption. Unavailable proof, unknown predicate, missing required supplier, or incompatible projection fails closed. A named external premise is permitted only by explicit policy at activation.

Return a deterministic report of **what is proved, what remains assumed, what enforces each condition, and where the obligation came from**. Distinguish the mathematical TCB, provider assumptions and current operational observations. A log, signature, probe, or policy acceptance does not prove the provider's behavior. Recheck supplier identity, version and authorization at activation and on binding changes. Stop affected operations on invalidated premises; retain a safe path to recover already committed obligations.

## Design contract D — typed interactions and durable ownership

The common boundary is `Observe → Transition → Commit → Interact`. Commit is the decision that makes work authoritative, not necessarily a filesystem write. Each port describes payload, capability, visibility, order, delivery, deadline, acknowledgement, recovery and failure semantics. The trusted runtime implements a closed set of checked profiles, not arbitrary policy scripts. A new observable rule changes behavior. An endpoint, capacity or physical SLA that does not change semantics belongs to deployment.

| Profile and witness | Required law | Forbidden shortcut |
|---|---|---|
| Durable · booking receipt and G4 worker | One owner decides, persists state and ordered outbox with stable effect identity before ACK or dispatch. Correlate receiver success; preserve duplicate and ambiguous outcomes. | Treating an attempted send as durable receiver success or dropping a committed item under pressure. |
| Supersedable · public frame | Publish only a complete initialized generation after validation. A later eligible frame can supersede an unpresented one. | Publishing a partial join, stale pixels, padding, or losing an unrelated durable effect. |
| Best effort · public sample | Nonblocking bounded delivery with explicit permitted loss and drop accounting. | Backpressure on primary execution, silent widening of disclosure, or treating an audit requirement as optional telemetry. |
| Expiring · leased command | Bind owner, sequence, clock epoch and validity window. Validate at the last authoritative boundary. Prove the safe response on stale or unverifiable time. | Replaying an expired command after restart, comparing unrelated clock origins, or asserting an unmodeled physical response. |

A mixed transition validates every required effect before authority is granted. Commit all required durable work before any outward interaction belonging to that decision. Preserve the contract's cross-port order and allowed omissions. An optional observation cannot abort or authorize the transaction. An expiry after commit follows the declared expiry or compensation rule; do not silently delete a durable obligation. Reject incompatible cross-profile requirements before deployment.

Preserve G4 file and directory `fsync`, bounded deltas, canonical export, private resume binding, effect identities, generation fencing, secret isolation (`0600` and disjoint public/secret ABI regions), and nonblocking sidecars. Actuators use a bounded loopback device protocol with a real validating receiver. This is evidence about that protocol, not a claim about physical hardware.

## Design contract E — replacement preserves a lifetime

`Replaceable(A, B, boundary)` is directional. It is a checked refinement of a running system, not a property of two hashes. Separate a reusable theorem for a **class of cuts** from a small decision procedure checking the **current cut**. The procedure and transfer program are bound to the evidence and admitted for their own targets. Do not invoke Lean, a solver, search, or external policy evaluation on the interaction path.

```text
For every covered history prefix h ending at a reachable cut k of A:
  eligible(k) implies transfer(k) establishes B's representation of
    the same facts, obligations, authority limits and public history summary.
  Every permitted continuation from the transferred state, including crashes
    during handoff, projects to a legal continuation of h under the contract.
```

1. **Cut.** Bind old and new realizations and receipts, schema, logical facts, pending calls, outbox cursor and deduplication state, ownership and grants, remaining deadlines, clock/entropy policy, owner epoch, sequence and snapshot. Keep private state in protected storage. A finite summary needs a sufficiency proof, not a requirement to retain all history.
2. **Laws.** Transfer preserves linear resources and pending effects exactly once at the logical level, not necessarily once on the wire. Preserve all applicable paired-run, conditional probability, and observation laws across the mixed history, including the decision to switch. A secret-dependent switch can leak; repeated restarts of a lottery can bias it. Do not discharge these with ordinary state equality.
3. **Protocol.** Preflight compatibility and authority. Quiesce relevant work or prove an in-flight transfer. Fence the old writer, capture and validate the actual cut, stage the new state, persist one recoverable ownership decision, then enable the new owner. Revalidate the version at commit. Recovery selects exactly one authoritative decision; a failed attempt before commit resumes only through a valid fenced epoch. No second effect dispatcher and no unbounded unavailability hidden as safety.
4. **Progress.** Bound quiescence and retries. State the fairness and resource premises. Maintain a well-founded progress measure or a minimum service window across repeated replacements. An adversarial stream of improvements must not perpetually defer an accepted request.
5. **Rollback.** Require a reverse judgment at the current cut. Never restore an old business snapshot to roll code back. A schema change needs a proved migration; a behavior change is a reviewed transition to a new identity, not an optimization. Support a named one-way migration with deliberate rollback refusal.

### Linear proof reuse, not a universal state format

For each compatible logical cut class `C`, prove the composition rule once. A logical cut is a sufficient history summary, **not** a mandatory wire image. Bind a common behavioral epoch, summary schema, observations, environment and compatibility premises. Specify what a destination can import, including bounds.

```text
ExportSound(A, C) ∧ ImportSound(C, B) ∧ Compatible(A, C, B, policy)
  ∧ Covered(currentCut, C) ∧ MixedHistoryLaws(A, C, B, policy)
    ⇒ Replaceable(A, B, currentCut) via C
```

Factor the mixed-history laws into class laws and per-realization witnesses wherever possible. Prove that every eligible export satisfies the import domain, including inherited obligations, secrecy, timing and conditional distributions. The switch policy is part of the theorem. For N realizations in one compatible class require at most N export and N import certificates plus a fixed class theorem, not N(N−1) bespoke proofs. Instantiation still checks the particular direction, live cut, resources and authority. This is a bound on reusable proof count, not on tests, total bytes, heterogeneous classes or all possible pairs. If factorization fails, require an explicit directed theorem or refuse.

| Mode | Evidence and cost test |
|---|---|
| Code-only | Prove identity transfer for the actual resident representation, including layout, invariants, ownership, ABI and recovery. Rebind code under fencing without copying, rescanning or serializing business state. A matching schema label alone is insufficient. |
| Direct | Admit a specialized pairwise transfer when it beats canonical conversion or the pair falls outside the common class. Preserve direction and the same history laws. |
| Canonical | Compose through the logical cut. Materialize only the required parts. Charge conversion, pause, extra storage and recovery to the candidate. |
| Incremental | Prepare a shadow representation without effect rights, replay ordered deltas and fence at a bounded final catch-up. Prove snapshot/delta coverage and interruption recovery. Refuse if lag cannot converge under the declared budget. |

Qualify modes separately. F4 requires code-only, direct and canonical witnesses and one bounded incremental case using the existing delta workload. No general online migration claim. The planner compares total benefit after transition costs and can defer a faster binary.

| Witness | Decisive test |
|---|---|
| Seats × two representations × two targets | All directed pairs; reachable empty, partly full and full cuts, legal ties and rejection. Compare projected permission, not cross-ISA PCs. |
| Owned booking and idempotent worker | Swap after commit before dispatch, after receiver action before ACK, and with duplicate delivery. Preserve buyer, funds, precise receiver assumption, and pending receipt IDs. |
| G4 lease | Swap after four of five delivered ticks. Only one remains. Stalls, epoch changes and unrelated replies cannot renew the obligation. |
| Secret auction | Equal public inputs and releases across mixed runs. Reject a selector driven by private bids even if each candidate is safe alone. |
| Finite lottery | Prove the joint law of two correlated draws across a cut. Preserve the conditional remainder. Reject independent resampling that preserves only the marginals. |
| Parallel batch | Switch during a split. Drain or invalidate and join old writers before reuse. Late results cannot enter the next generation. |

## Design contract F — continuous search without continuous authority

[Producer independence](#architectural-invariant-producer-independence) applies before any search service exists. Publish a versioned, offline proposal format binding the pinned goal, target, exact candidate bytes or proof artifact, required dependencies and evidence. A contributor may request authorized contracts, existing realizations and reusable proofs, not a writable store or private operational state. Run untrusted work in isolation under the applicable resource and data policy. Only the ordinary admission path can establish verified status and write `.cas/`. Producer identity may govern access, quotas and attribution, never the truth of a claim. Admission grants no publication or activation rights.

Every pinned behavior has a persistent population of verified realizations and a separately reusable body of proof knowledge. Search itself is optional, bounded Tier 2A orchestration of Tier 3 work. It can be paused, restarted, disconnected or eliminated without disabling a service. Keep search queues, failure logs, profiles and holdout material out of `.cas/`. Keep proof workers and application workers separately limited.

```text
pin contract → propose → try proof → admit → qualify → rank → shadow
     ▲                                                        │
     └── public workload evidence / reusable lemmas       authorized handoff
```

Filter by exact target, plan, host, resources, residual assumptions, capabilities and candidate eligibility before ranking. Keep separate compatible Pareto groups and structurally diverse archive entries. Monotone promotion compares protected axes over the declared domain, with at least one strict improvement. Keep statistical objectives separate, use held-out samples and uncertainty gates. No cross-unit score masquerading as proof. Record the requested and selected policy, candidate IDs, reasons, observed costs and fallbacks.

Only an authorized activation may change who runs. Capture-only shadows receive permitted projections and cannot emit real effects. Do not infer legality from exact output equality where the contract allows choice. A successful canary does not establish `Replaceable`. A failing optimizer leaves the committed activation untouched. A cancellation after dispatch follows the service protocol, not a blind second dispatch.

**Synthesis is a permanent engineering track, not a promise of completeness.** Measure time to the first admitted implementation, proof reuse, manual intervention, response to a semantic edit and time to an admitted improvement. Require an automated bounded family, blind evaluation, a positive gain and honest unresolved rows. Do not require general automatic synthesis of arbitrary contracts as a condition of either release.

### Discovery problems and feedback

Use one question across O, S and L: **what may vary, what information may guide the search, and who decides whether the result counts?** Describe a discovery job using existing records and adapters, not a new public wire format or mandatory DSL.

| Fixed by the owner or independent evaluator | Chosen by the producer |
|---|---|
| Pinned objective, original obligations, permitted targets and observation boundary | Candidate space, representation, decomposition and search or learning procedure |
| Authorized knowledge snapshot, feedback policy and aggregate compute budget | Which allowed facts to retrieve, how to assign credit and what to remember within retention limits |
| Acceptance route, independent scorer, protected axes and activation authority | Proposed program, proof, operation, compiler or successor searcher, with evidence appropriate to its role |

Map a fresh synthesis problem, a missing lemma, an optimization and a successor search onto this description. O1's `ProducerAdapter` and `OfflineProposal` remain usable unchanged. A Tier 3 searcher may propose another searcher for isolated evaluation; only material submitted for an admitted role needs the corresponding admission judgment. No discovery trace is required for direct submission.

For example, a candidate can establish a representation invariant but fail on a duplicate key. Preserve the permitted counterexample and the exact invariant goal so another attempt can reuse the work. Neither a promising trace nor a local tactic success establishes a theorem. Reuse a verified subclaim only through its own independently checked evidence, bound to its premises, domain and version. A timeout is not a refutation.

Where available, join feedback outside the gate by proposal digest **and** attempt ID. Record parent transformations, obligation IDs and outcomes, permitted counterexamples, resource costs and any checked evidence references. Distinguish missing, withheld, unresolved, refuted and established. A producer's attribution of a win to one rewrite is a hypothesis until tested by removing that rewrite. Dropping the entire feedback store must not change a verdict.

### Two bodies of knowledge

- **Verified:** immutable admitted realizations, proved transformations, reusable lemmas, bounds and transfer procedures in `.cas/`. A new objective starts a new policy epoch: retain valid evidence and archive diversity, recheck eligibility and re-rank. Never inherit a promotion decision. Re-measure missing cost axes. A changed trust basis instead follows contract B.
- **Experimental:** bounded search traces, hypotheses, models, failed proofs, profiles, empirical costs and negative results in separate owner-scoped operational storage. Apply provenance, retention, deletion, visibility and export rules to derived data too. No sealed task or answer enters training. An approximate similarity or impact index guides search; it never fills a proof slot. Promote a discovery only by constructing a new independently checked artifact.

Experimental retention is itself a search choice. Compare retaining, compressing and forgetting failed attempts under equal storage and retrieval budgets. Scope negative examples to the precise goal and assumptions; never prune a whole family on the strength of one failed candidate. Enforce expiry and deletion independently of the learner. Keep private payloads, sealed solutions and evaluator-only signals out of producer feedback.

## Design contract G — production mining

**Mining is an opt-in deployment resource, not a business effect.** A service can reserve fixed capacity on its host, lend idle capacity, use a private fleet, or do none of these. The installed application does not spawn a compiler or wait for a learner. A separate supervisor meters the work, and a separate authority evaluates proposed activations. No Hub dependency.

Illustrative policy, not frozen syntax or universal sizing:

```text
mining {
  mode             = reserved
  cpu              = 5% of allocated CPU time per 1 s
  memory           = 2 GiB
  profile          = local_public_aggregates
  objective        = minimize total_cpu_seconds over 7 days
  pause_if         = p99_latency > 4 ms
  promotion        = automatic within signed policy
  minimum_gain     = 2%
}
```

### A fixed envelope shared by every generation

- Resolve percentages against the **allocated service capacity**, not the host's advertised core count. On eight allocated vCPUs, 5% allows 400 ms of aggregate CPU time per second, not 5% per process. Distinguish an actual reservation from a ceiling. Admit a reserved configuration only when the host can allocate the share and protect foreground headroom. Bound the quota period and burst. Record effective limits; never silently take the application's guaranteed capacity.
- Enforce the envelope outside candidate control. Charge profiling, worker descendants, search over search, model training and inference, proof construction, checking, distillation, evaluation, shadows, retries and failed work. Bound resident memory, storage, I/O, network, pending jobs, accelerator time and external spend independently. A child receives a slice, not a fresh allowance. Surviving a restart must not refill quotas. A job too large for the local allocation queues, moves to an explicitly authorized separately budgeted pool, or is refused. Never reduce the checker quorum to make it fit.
- Protect the foreground with admission limits and an independent stop controller. Specify percentile window, minimum samples, freshness, pause and lower resume thresholds, cooldown, emergency stop and maximum in-flight drain time. Pause on stale health or accounting. Include contention for caches, bandwidth and storage in actual measurements. A CPU quota alone does not establish isolation. If the host cannot enforce the policy, keep serving with mining off.
- Persist only bounded job state outside CAS. Key work by behavior, generation, candidate family, target, search interval, input snapshot and seed. Deduplicate proposals by actual content. A lost worker can cause bounded duplicate computation, never duplicate authority or publication.

### Spend admission capacity in two stages

1. **Untrusted screening.** Within Tier 3 filter structure, refute cheaply, run bounded sandbox benchmarks, attempt proofs and optionally precheck with a single kernel or `K1.bin`. These are estimates, never verified status. Store no screening output in CAS. Meter failures. Sample rejected candidates to estimate false negatives.
2. **Independent admission.** Send a bounded shortlist to the ordinary sandboxed six-kernel gate. Allocate explicit shares for predicted Pareto winners, distinct structures, reusable knowledge, uncertainty and random exploration. No screen can install or mark a result proved. Only then update the verified population, compare on independent data and request an authorized handoff.

A small local allocation need not fit a full proof job. Price the independent verification pool and transport separately and include both in the owner's total. Offload only approved inputs. If local installation requires re-admission, budget it too or defer installation. Report candidates, rejections, bytes, elapsed time and cost per stage, queue delay, false-negative estimates and useful admissions per unit of total compute.

### Production data guides search, never correctness

Use a nonblocking observation sidecar. Default to **no data export**. Opt in by service, owner, purpose, field, retention, and destination. Start with public size buckets, handler frequencies, occupancy and delta distributions, allowed operation sequences, and aggregate cost/latency. A derived feature can reveal a secret even if no raw value appears. Require a permitted observation or release rule for each feature, suppress small or identifying cohorts, and keep private state, credentials, raw requests and entropy out of miner inputs. Treat learned weights and proposed constants as private derivatives unless expressly cleared.

Pin the profile window and revision to the experiment, not to `BehaviorId`. Bind each sample to service, activation, behavior, realization, target and plan. Split windows at handoff rather than crediting the incoming implementation for work the incumbent did. Bound sample loss and expose staleness. Separate search feedback, promotion validation, and the sealed evaluation panel by time and task family. Use a fresh confirmation window before acting; never let a winner grade itself on the data that produced it. Freeze a distribution-shift rule. On drift, invalidate the ranking, not the proof. Exercise a deliberately rare valid input absent from every profile. A specialization must prove its guard, fast path and complete fallback over the original domain.

### Allocate compute by expected return

Search across instructions, algorithms, representations, incremental updates, fusion, partitioning, target choice and reusable proof work. Producers compete through one typed proposal protocol. Schedule three investment classes explicitly: application execution, reusable knowledge and improving the miner itself. Rank **jobs** by expected marginal value, separate from ranking **admitted implementations** for deployment. For one declared unit and horizon, estimate:

```text
expected job value =
    probability of a qualifying result × savings across eligible future work
  − search, measurement, proof, rollout and interference costs
```

Estimate savings against the incumbent under the same workload and capacity. Include the cost of finding failures and the useful lifetime of a result. Avoid double-crediting the same application saving to a compiler, a lemma, and a miner. Report compute, energy and money separately unless the policy supplies an explicit conversion. Preserve hard budgets and protected axes. Compare predicted payback with observed payback; a forecast is not a theorem. Keep a bounded exploration share for long-term knowledge work, decay unproductive searches, and return capacity when no policy-eligible work remains.

A private fleet assigns disjoint job ranges under expiring leases. Reserve each lease against the global allowance before dispatch. Bound disconnected work with a local spend limit and expiry; never reissue unsettled credit on timeout. Reconcile actual usage or conservatively charge the full reservation before retry. Nodes validate scope, generation, input privacy, target, budget and actual receipts locally. The coordinator can schedule and deduplicate, not install or widen a grant. A discovery can travel as verified evidence or a reproducible proposal for local admission. A customer's production profile does not travel with it. Partitions leave serving and local pinning intact.

## Design contract H — a toolchain that searches itself

**The unit of self-improvement is a versioned generation, not an in-place edit.** Verify what correctness depends on. Isolate and independently evaluate what merely proposes answers. Treat the whole Wrela toolchain as a portfolio of computations with contracts. A miner can propose a successor to any replaceable part, including the code that generates, prioritizes and evaluates search proposals. The next accepted generation runs the next search. There is no permanent hand-written optimizer above the optimizers that all future systems must imitate.

This is a **Gödel-machine-inspired** design. Pursue a formal comparison with continuing the current search in optional AU-L2, not as a prerequisite for empirical improvement. Do not conflate that proof with measured benefit on a changing production distribution. Neither establishes global optimality, unlimited improvement or a guarantee that more compute always wins.

### What can change and what judges the change?

| Subject | Search can propose | Required acceptance boundary |
|---|---|---|
| Programs and representations | New algorithms, data structures, plans, fusions, specialized implementations | Original behavioral contract, full admission, host policy and F4 handoff. |
| Search itself | Proposal language, mutations, proof tactics, learned models, allocation strategies, search schedulers, abstraction discovery and the miner's own implementation | Tier 3, with independent enforcement of isolation, privacy, quotas and job protocol. Require auditable lineage and independent selection, not a proof of heuristic quality or an RV64/Wasm implementation. |
| Compiler and proof machinery | Frontend expansion algorithms, canonicalization implementations, IR transforms, lowering, proof generators, lemma libraries, certified checkers and compilers | Where correctness is relied upon, require exact correspondence or soundness, progress and useful coverage through the incumbent six-kernel route. A generator whose every output is checked can remain an untrusted proposer. Preserve old proofs and independent verification. |
| Evaluation and operations | Faster evaluators, profilers, ranking implementations, replay engines, planners, runner implementations and deployment tools | Preserve scoring semantics, visibility, capabilities and operational laws. An evaluator candidate is evaluated by the prior independent reference, never by its own answer. |
| Trusted basis | Proposed improvements to admission, kernels, models or enforcement implementations | Offline proposal only under this plan. Any trusted change goes through separate repository review, new identity, clean bootstrap, requalification and explicit operator adoption. No automatic rewrite of the basis judging the current transition. |

The **contract** of a tool includes what outputs are valid, legal failure modes, resource and effect limits, and useful progress where applicable. An always-reject checker or compiler that always reports unsupported is not an improvement. Search heuristics need not themselves be trusted to reason correctly. They operate in isolation; every artifact crossing into an admitted role is checked. Record which parts are verified implementations, which are bounded untrusted proposers, and which are external assumptions. Do not brand the entire toolchain verified because one component passed.

**Evaluation independence is invariant.** The deployed generation cannot change the owner's objectives, the semantics of correctness, trusted roots, quota enforcement, private-data policy, active evaluator, sealed tasks, release thresholds or rollback authority. It can propose better *implementations* of these mechanisms under their frozen contracts. A change of objective or trust policy is an explicit new epoch. An owner changing CPU preference to memory reuses the verified population, not yesterday’s winner. Keep the independent stop and recovery path available even when every miner fails.

### A recursive transition, not a fixed tuning loop

In the experiments, `M0`, `M1` and `M2` name successive miner generations. Work packages such as `AU-M1` name deliverables, not generations.

```text
M0 searches over its own search program → proposal M1
    supervisor + independent utility decision → run M1 in isolation
M1 runs new search over the miner and proof machinery → proposal M2
    supervisor + independent utility decision → run M2 in isolation
M2 mines a compiler pass or proof abstraction → new tool generation
    affected contracts re-enter the queue → new admitted applications
```

Pin each generation's parent, tool contracts, immutable local executable and model digests, dependencies, search-space version, prooflib snapshot, evaluator and objective epochs, data provenance, ledger, state schema and recovery point. A generation can propose structural changes to its own search code, not just choose among packaged versions. Keep rejected attempts and private traces out of CAS. Check new relied-upon tools under independent earlier roots; never let a proposed checker certify itself.

**A searcher is not an admission root.** A fixed, independently enforced supervisor constrains descendants, spend, information flow and output channels. Admit any wrapper whose semantics are relied on, or enforce the boundary directly outside the worker. A new proposer needs authorization for an isolated job, not a theorem about its output. No arbitrary networking or credential access inside the sandbox. Explicitly authorized external inference uses a separate metered adapter with destination, data and retention controls.

Distinguish four reproducibility claims: rerunning deterministic discovery, replaying recorded proposals, rebuilding the selected bytes and rechecking their exact evidence. For stochastic, GPU or external jobs record permitted inputs, proposal bytes and order, provider/model revision as exposed, sampling settings, usage and unavailable internals. Never invent a weights digest. Keep sensitive transcripts scoped and expiring. Replay recorded proposals through the same gate and label what cannot be reproduced. If policy forbids the records needed for an experiment, exclude that provider from that experiment. Replay is not evidence of fresh discovery.

Switch at a checked job boundary. Drain or fence attempts, preserve spent budget, deduplication, outstanding leases and queue ownership, and revalidate any migrated state. A successor cannot manufacture credit by forgetting failed work. Keep an independently runnable prior generation. Roll back code against **current** accounting, not an earlier balance. If no migration is justified, discard optional caches and restart from an authorized clean search frontier without replaying effects.

### Two kinds of improvement evidence

1. **Proved switch (optional policy, AU-L2).** Freeze a finite task distribution or bounded transition model, remaining horizon, state, allowed observations, tool costs, and utility in exact units. Prove under the incumbent basis that `U(switch now, state, remaining) > U(continue incumbent search, state, remaining)`. The continuation includes discoveries and future switches the incumbent could make, not an idle baseline. Charge the elapsed search and checking time consistently, do not reset the horizon, and include transfer and future running costs. The state actually reached at activation must satisfy the theorem's preconditions. Require an independently enumerable small example where switching wins, a late switch loses, and continuing search beats a superficially faster candidate. A proof about this model is labeled with the model.
2. **Empirical switch (required for the research release).** For open-ended workloads, require the applicable role checks plus independently measured net improvement under a signed deployment policy. Use matched compute, fresh tasks, uncertainty bounds, a predeclared stopping rule and repeated-comparison control. Count failed attempts, training and evaluation. Label the gain empirical. A proof-only policy cannot silently fall back to this path.

Neither route grants authority. A separate activation owner checks the current objective, evidence type, generation, host eligibility, remaining budget and handoff. Without the required correctness and switch evidence, retain the incumbent. An explicit standing grant permits automatic activation **within** its scope, without a human in each iteration.

### The Bitter Lesson as a testable design rule

Invest in reusable representations, search, learning, evaluation and verification. Domain heuristics can seed search; do not hardwire a domain winner into the foundation. Compare a frozen hand-written baseline, more compute with the same search, the new search at equal compute, and the new search plus distilled knowledge. Publish scaling curves and failures. Prefer a general improvement that transfers under a fixed budget over an unexplained win on one fixture. No monotonic scaling claim without evidence.

Distinguish four places a discovery can help. Attribute a change by what it does, not by where its code lives. One change may affect several rows; count its downstream saving once.

| Layer | What changes | Controlled comparison |
|---|---|---|
| Execution | Bytes, data layout or implementation of a fixed operation | Same semantics and workload; measure resources per completed operation. |
| Search | Proposal, ordering, decomposition or learning algorithm | Same representation, library and budget; compare discoveries. |
| Representation | IR, grammar, proof encoding or transformation algebra that determines which candidates are easy to express | Same search and knowledge, alternative encodings; charge translation and proof work as well as discovery. |
| Knowledge | Reusable lemmas, invariants or components | Same search and encoding, with and without the learned artifact. |

**Freeze meaning, not the search language.** WrelaIR and O3's typed DAG are first working representations, not mandatory intermediates. A producer may invent a different vocabulary, encoding or decomposition. Translate back to the original independently fixed obligation and check the exact result. Prove the translation itself if relied upon instead of rechecking every instance. No new trusted syntax, relaxed goal, hidden evaluator or self-granted authority.

**A discovered operation is a library candidate, not a language amendment.** Extract a repeated computation, state its typed meaning and side conditions, check an implementation or expansion, then make it available to future search. Measure adoption and cost on unrelated contracts. An operation may become widely used without becoming a trusted builtin. [EXP-11](#exp-11--does-an-invented-operation-transfer) distinguishes a useful primitive from shorter notation.

Let a producer search jointly over algorithm, representation, substrate and mapping. Require the chosen target's actual observation and cost laws, not a fictional instruction stream. Use T1's non-register dataflow witness to check that the discovery description works without a PC or registers. This does not promise a new backend or waive physical assumptions.

Every accepted tool generation emits a typed impact record: which operations and contract families it can improve, on which targets and under which constraints. Index **opportunities**, not just historical imports: a new algorithm may help a behavior that never used the old tool. Revisit eligible pinned behaviors locally, including a bounded exploratory sweep for missed opportunities. Do not invalidate prior proofs or change behavior IDs just because a tool improved. A pin may allow background evaluation while forbidding automatic rollout. Report improved, no gain, incompatible, pinned, or deferred for every enrolled consumer. This is how a common discovery reaches everyone's code without pretending it benefits every workload.

## Delivery plan and dependency graph

The `Depends on` line of each package is authoritative. `G4` is the sole external root. Keep existing package IDs stable even when gate numbers change. **F0–F5** close at AU-00, X1, X2, X3, X4 and X6. **R1–R4** close at Y1, Y2, X5 and Y4. AU-L2 is an optional research endpoint, never a transitive prerequisite of either release. Short package IDs omit `AU-`. In the dispatch and ownership tables `R` denotes the refinement track, not a release gate.

```text
G4 → 00 (F0) → X1 (F1) → X2 (F2) → X3 (F3) → X4 (F4) → X6 (F5) → Hub / backends
        │          ▲                     ▲         ▲
        │          └─ R/T tracks         └─ A/I    └─ H5 (built in parallel with X2–X3)
        └─ Early labs & mining infra: O1, S1, L1, P0 → M1–M4 + P1–P9 on G4
                          │
         synthesis + F2  → Y1 (R1) ─┐
       live mining + F4  → Y2 (R2) ─┼─ with F5, L4, P0 and P9 → Y4 (R4)
       offline RSI + F2  → X5 (R3) ─┘
```

The sketch shows inputs, not barriers. Y1 and X5 share baseline tools and F2, not a required research result. Y2 can use conventional search on F4. Only Y4 needs F5. Upgrade the relevant adapters when F2 changes evidence formats; never delay foundation work for an experimental schema. Hub can design independent policy and UX earlier but pins its installation and distribution contract at F5.

### Dispatch sheet

Earliest topological levels, not mandatory batches or duration estimates. Start on delivery of the actual parents if the write surface and resources are free. The 60 packages include optional L2 (`AU-E4` dropped under the clean-break store simplification).

| Level | Earliest independent starts | Count |
|---:|---|---:|
| 1 | `00` | 1 |
| 2 | `R1` `T1` `E1` `A1` `I1` `H1` `L1` `S1` `O1` `P0` | 10 |
| 3 | `R2` `R3` `T2` `T3` `E2` `E3` `I2` `I3` `I4` `L2` `L3` `S2` `M1` `M2` `M3` `M4` `P1` `P2` `P3` `P4` `P5` `P6` `P7` `P8` `P9` | 25 |
| 4 | `R4` `A2` `H2` `H3` `O2` `O3` | 6 |
| 5 | `X1` `A3` `H4` `L4` | 4 |
| 6 | `X2` `H5` | 2 |
| 7 | `X3` `S3` `M5` `L5` | 4 |
| 8 | `X4` `Y1` `L6` | 3 |
| 9 | `X6` `M6` `X5` | 3 |
| 10 | `Y2` | 1 |
| 11 | `Y4` | 1 |

**Fast execution & PR batching:** Packages are dependency and verification units, not mandatory bureaucratic PR splits. A single owner (or agent) taking sequential packages on one uncontested track (for example `E1+E2`, `I1+I2`, or `M1+M3`) may stack or combine them into a single PR provided every acceptance criterion, negative fixture, and TCB complexity check is satisfied and attributed. During track work, run targeted affected suites and pillars; reserve full `--suite all` for integration gates (`F1`–`F5`, `R1`–`R4`).

**Critical paths & priority order:** If author slots are scarce, staff the **9-level Foundation critical path to F5 (Hub unlock)** first: `00 → R1 → R2/R3 → R4 → X1 → X2 → X3 → X4 → X6` (28 packages total, zero research dependencies), while keeping `T1–T3`, `E1–E3`, `A1–A3`, `I1–I4`, and `H1–H5` ahead of their respective joins (`X1`, `X2`, `X3`, `X4`). Notice that `H5` runs in parallel with `X2` and `X3`, and `M1–M4` plus all nine research experiments (`P1–P9`) can start at Level 3 on G4 without waiting for `X2`. The **11-level improvement chain** is `00 → R1 → R2/R3 → R4 → X1 → X2 → X3 → X4 → M6 → Y2 → Y4`. Recompute priorities from measured duration, not PR count.

**Keep cutovers small:** parallelize H5 journal, fencing and crash tests in parallel with X2–X3 behind H4+I2. X4 wires F3+H5 and fans out mixed histories. X6 fans out cold bootstrap, migration, extension, producer independence and CLI qualification. Reserve a quiet Y2 host and independent evaluation slots separately. Run X5's offline comparisons independently of the soak. Y4 must still establish one causal chain across all three capabilities. Each integration owner joins results on the actual candidate and checks dependencies.

### Parallel ownership and integration protocol

| Track | Exclusive primary write surface after F0 | Interface handed to other tracks |
|---|---|---|
| R · Refinement | `WrelaCore/Refinement/`, scoped theory proofs and `cas_seed/refinement/` | Composition laws, typed observation and obligation interfaces. |
| T · Targets | Existing RV64 reference, Wasm instance, bootstrap proofs and dependency checks | Neutral interfaces, instance laws and honest bootstrap provenance. |
| E · Evidence | `tcb/wrela-admit/` evidence codecs, graph and migration modules | Bounded graph validator, canonical vectors and checked root reader. |
| A · Assumptions | Port predicates and binding proofs, `tooling/` explanation modules | Checked supplier edges, deterministic residual report and policy inputs. |
| I · Interactions | Interaction laws, isolated profile modules under the runner and sidecar bindings | Profile descriptors, decision and recovery transitions. |
| H · Handoff | Handoff theorems, transfer programs and dedicated runner handoff modules | Cut predicate, transfer evidence and fenced activation protocol. |
| O · Optimization | `tooling/wrela-policy/`, observation consumers, distillation fixtures | Proposal and ranking API, no runtime mutation rights. |
| S · Synthesis | Isolated generator fixtures, evaluation scripts, public result schema | Budgeted producer protocol and sealed scorecards. |
| M · Production mining | Resource supervisor, public profile sidecar, private fleet and soak harness | Bounded job leases, profile revisions, cost ledger and stop conditions. |
| L · Recursive improvement | Tool manifests, meta-producers, switch theory, generation and consumer evaluation | Pinned parent/successor evidence, utility decision and impact record. |
| P · Experiments | Independent per-experiment harnesses, fixtures and ledgers in Tier 2B | Costed hypotheses, controls, failures and reusable regressions. |
| X/Y · Integration | Shared cutovers below, integrated tests, release records | One tested vertical path per gate, no parallel legacy bypass. |

**Sibling locks:** R2 owns histories and R3 owns coupling; T2 owns application instances and T3 owns the bootstrap chain; E2 owns traversal and E3 owns the obligation builder; I2, I3 and I4 own distinct profile modules. H2 owns transfer code and H3 owns the mixed-history theorems. O2 owns ranking and O3 owns library refactoring. M2 owns profile collection, M3 owns resource control and M4 owns fleet transport. L2 owns the utility model, L3 owns meta-search and L4 owns tool subjects. S1/S3 and L6 evaluators cannot author the producers they grade or expose the sealed panels. L6, X5 and Y4 use disjoint fresh panels. P0 owns aggregation only; P8 owns representations and P9 the simplifier and seed generator. P owners maintain distinct experiment directories and consume read-only vectors, not private evaluator data. P3 owns comparisons, L3 the producer; M6 owns the workload harness, Y2 the qualifying soak. X owns shared registration even for Y gates. Shared types and fixture manifests are read-only after their producing package lands. A sibling needing a change requests it from that producer instead of forking the type.

- **One writer per shared surface.** At F0 publish the shared file map and owners. Reserve disjoint module roots; decide internal filenames within each track. X owns `Cargo.toml`/lock, Lake roots, `AGENTS.md`, `wrela/` epochs, trust manifests, shared challenge/receipt dispatch, runner main loop, public CLI dispatch, `verify.sh`, suite registration and shared audit index. Track PRs supply focused registrations via a short serialized integration change with their tests. Reserve shared edits before coding. No two authors concurrently rewrite the same file.
- **Small serial cutovers, broad parallel proof work.** Each lane works in a distinct worktree and remote workspace from the exact prerequisite commits. Independently test against frozen positive and negative vectors. A vector is not a mock runtime. New modules need real consumers or a runnable proof/test path in the same package. Land cross-tier replacements atomically with caller updates and removal of the old authority. Never merge a second selectable, weaker admission path.
- **Contract change protocol.** The producing owner publishes a versioned interface, canonical examples and compatibility rule. Dependents pin the version. If it changes, list affected packages, invalidate their stale results, and rerun them before joining. Avoid speculative shared abstractions. When a package splits into PRs, retain its ID, publish subdependencies and keep its gate closed until all acceptance criteria pass.
- **Capacity is not parallelism.** Separate independent authorship from scarce guarded Lean, six-kernel, and measurement slots. Serialize measurements on a quiet pinned host. Use per-package append-only evidence fragments under `.audit/architectural-unification/`; the integration owner records their digests in the gate ledger. Failed attempts remain visible. Do not multiply simultaneous builds merely because the DAG permits independent work.

### Resuming work without changing assignments

Continue the existing dispatch sheet. **Do not reopen completed work, change an in-flight acceptance criterion or wait for a discovery experiment.** The following are reuse opportunities for the owning tracks, not new prerequisites. Use published outputs and development fixtures; if an adapter needs a schema change, record the gap and schedule a separate tooling change. No instrumentation in Tier 0 or Tier 1 for these experiments.

| Existing work | Reuse when available |
|---|---|
| E3, S2, P1 | Named obligations, permitted outcomes and stage costs for the same candidate. Keep proposal generation separable from scoring. |
| P2, O3 | Intermediate abstractions, failed generalizations and checked lemma references, with provenance and deletion rules. |
| L3, P3 | Separate a better search rule from a better encoding and from better feedback. Keep the evaluator independent. |
| T2, P8, L4 | Preserve the route from an invented operation or mapping to its original target obligation. |
| P9, L5, L6 | Track which generated tool executed, what it changed in the next producer and which downstream consumers benefited. |

### Protect research capacity

At F0 reserve people or agent slots **and** guarded compute windows independently. Start with 50% of engineering capacity for foundation and formal work, 30% for synthesis, proof discovery and RSI experiments, 10% for independent measurement and 10% for integration, operations and developer experience. These are adjustable allocations, not production CPU quotas. Set a separate numeric research compute reservation and spend ceiling from actual capacity. Never borrow serving headroom or weaken isolation.

Start knowledge, self-search, representation and self-hosting trials while the foundation is under construction. At each gate compare planned and actual author time, experiment hours, spend and queue delays. Record any reallocation, reason, owner and replacement slot. If a lab is blocked, run the next independent G4 experiment rather than deferring all research to F5. Require a measured bottleneck or failed experiment before expanding architectural scope.

### Package handoff and test ownership

Every package delivers a pinned commit or integration-ready patch against its parents, changed files, public interface and vector digests, positive and negative fixture IDs, commands, exact outcomes and proof scope, resource samples, and unresolved assumptions. Record the **first boundary that rejected** each negative case. A gate owner rejects a handoff with a missing dependency, crossed write lock, skipped acceptance criterion, or stale evidence.

Proposed suite names are `au-refinement`, `au-targets`, `au-evidence`, `au-assumptions`, `au-interactions`, `au-handoff`, `au-search`, `au-synthesis`, `au-mining`, `au-recursion`, `au-experiments` and `au-integration`. Each track supplies tests as it lands; X owns their registration. Before a shared cutover, exercise the candidate path in an isolated checkout and fresh test store using the actual gate and runner, not a production bypass or a simulated success. After cutover, repeat through the installed CLI. The release ledger distinguishes package evidence from integrated evidence.

## Wave 0 — lean baseline and track unlock

### AU-00 · Pin the G4 baseline, complexity ledger, carryovers, and locks

**Depends on:** G4. **Owners:** integration steward, `scripts/` measurement & DAG tooling, `.audit/` baseline data, minimal cross-track vectors.

- [x] **Baseline & complexity ledger:** Ingest the closed G4 checkpoint (`762bef7`, `docs/expansion/RELEASE_REPORT.md`, `docs/expansion/hub_handoff.json`) without redundant G4 archaeology. Record actual proof bounds, artifact digests, the Tier 0A/0B/1 trusted complexity ledger, numeric per-tier ceilings and per-package allocations, and measured throughput for campaign sizing. Inventory trusted imports, cached cone inputs, receipt kinds, activation and WAL schemas, public flags, and unsupported rows. Trace one Wasm receipt to every RV64 dependency, including checker tools and build inputs. Exercise clean-store admission and crash/corruption recovery on a reproducible test `.cas/` fixture (no G4-to-F2 store migration required).
- [x] **Carryovers, minimal vectors & ownership locks:** Reconcile all six PX carryovers below against actual `762bef7` code paths. Publish minimal cross-track deterministic vectors (including direct submission without a miner), public/private projections, failure categories, expected rejection stages, behavior-changing versus deployment-only edit rules, and independent reference oracles for G4-covered subsets; mark unsupported new cases as future obligations and let owning tracks (`R1`, `A1`, `I1`, `H1`) expand deep domain-specific histories alongside their contracts. Pin file-ownership locks, suite registration ownership, per-package evidence format, the initial structured proof representation for `O3`, and research dataset/evaluator separation, protected capacity and initial campaign envelopes (refinable in `AU-P0`/`AU-S1` without blocking Foundation). Do not freeze final miner, graph, activation or rollout schemas.
- [x] **DAG check & live F0 verification:** Provide a repository-only DAG check enforcing unique IDs, known parents, acyclicity, transitive gate ancestry and reachability from `X6`, `Y4` or optional `L2`; reject any research dependency of `F5`, any release dependency on `L2`, any prerequisite path between `R1`, `R2` and `R3`, or an `R4` missing `F5` or any of `R1`–`R3`. Run G4-covered vector subsets through real G4 tools, establish unchanged reference targets, exercise malformed vectors, interrupted G4 restore and DAG checker failures (missing owner, cycle, orphan, illegal edge), verify clean isolated workspaces and confirm Foundation can qualify with research disabled. Demonstrate an unavailable prerequisite is recorded as blocked. **F0.**

## Track R — refinement and language distillation

### AU-R1 · Factor the common judgment

**Depends on:** AU-00. **Owners:** `WrelaCore/Refinement/Basic`, `Composition`, and core proof tests.

- [x] Factor G4's initialization, domain, step, acceptance, framing, observation, cost and recovery obligations. Prove identity, transitivity, composition of observation maps, and preservation under compatible framing. Derive the required law set from the contract, not an optional producer flag.
- [x] **Live:** compose a three-step representation/algorithm/contract proof for seats and a keyed running sum. Reject a narrowed domain, invented rejection, lost visible event and hidden nontermination. Measure elaboration and exported proof size against direct G4 proofs.

### AU-R2 · Histories, concurrent refinement, and progress

**Depends on:** AU-R1. **Owners:** history and progress modules, scoped `WrelaTargets/Domains/Linearizability`, register fixtures.

- [x] Define histories with invocation, response, pending calls, external order, crash cuts and correlation. Prove legal projection, progress under stated assumptions and locality for disjoint owners. Connect a bounded register implementation and actual serialized same-key calls to an abstract sequential history.
- [x] **Live:** admit and exercise the register with at least two overlapping clients, disjoint owners and a contended key. Reject stale read after completed write, an omitted pending obligation, infinite internal stutter and a supposed proof of independent partitions with overlapping effects. Keep schedule samples distinct from the history theorem.

### AU-R3 · Paired-run and distributional preservation

**Depends on:** AU-R1. **Owners:** coupled-run and finite-measure proof modules, auction and lottery primitives.

- [x] Prove paired-run composition under explicit release and observation maps. Prove finite measure preservation by pushforward or coupling with named entropy and independence assumptions. Preserve universal safety separately. Supply lemmas for changes of representation and conditional continuation laws.
- [x] **Live:** verify an auction with authorized winner release and an exact finite two-draw example. Reject a same-winner trace with a different protected branch cost, early release, and a distribution with correct support but wrong weights. Measure reused proof terms across both targets.

### AU-R4 · Separate domain vocabulary from trusted primitives

**Depends on:** AU-R2, AU-R3. **Owners:** domain theories, `stdlib/` specification packages, certified expansion and `prooflib` fixtures. Coordinate changes to shared core exports through X1.

- [ ] Classify each touched G4 rule as foundational, derived behavioral law, theory, library or sugar. Move at least one genuinely domain-specific trusted rule to a scoped model or a checked derivation. Prove equivalence for the affected corpus, pin imported meanings, and remove redundant evaluators. Express an ordered query, lease, and codec without new general-purpose core callbacks.
- [ ] **Live:** certify authored expansion and admits on the actual supported targets. A new derived library definition must leave the core identity unchanged; an imported semantic edit must affect only consumers. Reject a capture-changing expansion and a library proposing a substitute goal. Preserve the historical impossible codec counterexample.

## Track T — machine neutrality and bootstrap

### AU-T1 · Find and cut concrete dependencies at the interface

**Depends on:** AU-00. **Owners:** target inventory, generic machine-law adapters and dependency checks; no decoder move.

- [x] Audit the complete Lean and Rust path from grammar, semantics, reflection, cost, bridge, default and checker judgments to concrete machine facts. Give every dependency a named destination and a proof obligation. Define a target-independent program/entry/observation interface capable of describing the G4 instances and a small non-register dataflow witness.
- [x] **Live:** instantiate a bounded combinational stream transform without fictional registers, PCs, or instruction memory. Check deterministic framing, costs and observations. Reject incompatible output ordering and an inconsistent loader view. Record remaining concrete dependencies rather than suppressing them.

### AU-T2 · Prepare exact RV64 and Wasm instance proofs

**Depends on:** AU-T1, AU-R1. **Owners:** machine instances and proof callers; X1 owns shared challenge wiring. Retain RV64 in its existing trust boundary.

- [ ] Prove correspondence of the generic obligations to the existing G4 RV64 and Wasm judgments, including loader, entry, framing, entropy, faults, resources and leakage observations. Reuse the single RV64 decoder. Update reference lowering and component proofs in a coordinated change set, not a compatible-looking wrapper that weakens the conclusion.
- [ ] **Live:** execute the seats matrix, ledger, extended byte frames, private scalar/SIMD and shared-region cases under the designated instances. Check target substitutions, trailing bytes, altered frames, omitted resource axes and missing adapter evidence fail for the intended reasons. Run existing differential oracles.

### AU-T3 · Make bootstrap provenance explicit

**Depends on:** AU-T1. **Owners:** `cas_seed/stage2/` bootstrap chain, exact checker inputs and reproducibility harness.

- [x] Enumerate the initial trusted basis and acyclic checker build sequence, including tool soundness, source encoding, helper libraries, VM, executable words, costs and their actual target closures. Rebuild the current checker from an empty store without an unverified fallback. Bind the checker receipt to consuming source evidence.
- [x] **Live:** demonstrate clean bootstrap twice. Reject a missing intermediate, altered deploy tokens, checker self-dependency, wrong grammar epoch and unauthenticated target cache. Record cold time, peak memory and the full trusted cone of a Wasm application certified through RV64.

## Track E — graph, admission, and store evolution

### AU-E1 · Freeze canonical graph records and structural identities

**Depends on:** AU-00. **Owners:** evidence record types, canonical codecs and independent vectors.

- [x] Implement one clean, domain-separated canonical encoding for contract, realization, claim, evidence, root, and activation references (no legacy G4 dual-version shims). Separate proof identity cleanly from the structural execution plan without weakening any soundness binding. Define maximum record size, node count, fanout, depth and decoded bytes. Enforce canonical ordering, lengths and edge kinds.
- [x] **Live:** round-trip the serial, private-parallel and shared-region fixtures. Verify identical realization IDs under changed proof authors and different IDs under changed bytes, entry, region contract or worker limits. Reject duplicate fields, unknown versions, malformed lengths and noncanonical references. Measure size per node.

### AU-E2 · Validate dependency closure and invalidate by evidence

**Depends on:** AU-E1. **Owners:** bounded read-only graph traversal, closure validation and cache integrity tests.

- [x] Resolve exact subjects and required slots, topologically validate evidence, enforce trust identities and authenticated compiled dependencies, pin the snapshot, and expose verified read-only results. Build the reverse index in Tier 2A only. Drop or corrupt the index and show identical admission decisions via forward verification, including all required slots and indirect dependencies.
- [x] **Live:** test diamond sharing, cycles, missing premises, stale tool receipts, a wrong claim with matching type, trusted dependencies reached through `prooflib`, and the first record beyond each limit. Modify a scoped model and demonstrate dependent versus disjoint results. Count visits, decoded bytes and peak memory.

### AU-E3 · Decompose the admission proof without decomposing authority

**Depends on:** AU-E1, AU-R1. **Owners:** named obligation builders, challenge proofs and alternative proof fixtures.

- [ ] Factor source correspondence, exact program, refinement, cost, deployment comparison and plan obligations. The trusted challenge requires every applicable node. Prove that the assembled conclusion implies the required behavioral and safety contract. Bind a direct proof and an IR proof to **identical executable bytes**, target, schema and plan.
- [ ] **Live:** run both six-kernel derivations. Show fresh deployment comparison with reused functional evidence and reject an unknown evidence rule, omitted non-vacuity, wrong claim scope and cost proof for another binary. Compare cold and reuse paths by actual checked artifacts, not filenames.

## Track A — suppliers and residual trust

### AU-A1 · Name port obligations and their projections

**Depends on:** AU-00. **Owners:** port declarations, typed obligation descriptors, controlled-English and wire examples.

- [x] Bind direction, predicate, scope, quantification, trigger, failure model, temporal basis and observation projection. Derive requirement IDs from meaning, not human labels or deployed provider names. Keep a source map and explicit external versus required-supplier distinction.
- [x] **Live:** represent buyer authentication, storage flush, receiver deduplication and tick advancement. Mutate scope, correlation key and deadline inclusivity independently; verify different obligations. Reject a claim that assumes its own success, unreachable input domain or non-vacuity. Preserve unrelated identities.

### AU-A2 · Prove supplier discharge and compute residuals

**Depends on:** AU-A1, AU-R2. **Owners:** assume-guarantee composition proofs, binding executor specification and supplier fixtures.

- [ ] Prove projection, implication, compatibility and admissible continuation laws. Produce a deterministic bounded residual set with all dependency paths. Prove that closing premises preserves the top-level conditional judgment. Supply a real storage adapter over a journal and an independently specified receiver.
- [ ] **Live:** demonstrate a three-level chain, a shared premise and two distinct obligations with the same description. Reject a visibility/order mismatch, circular support, hidden machine guarantee, impossible environment, and a crash model weaker than required. Replace a supplier and show precisely which assumptions return.

### AU-A3 · Explain and enforce the selected trust boundary

**Depends on:** AU-A2, AU-E2. **Owners:** residual graph binding, policy inputs, public explanation and JSON contract. X3 owns the shared dispatch.

- [ ] Implement `wrela explain --receipt <id> --json` and an activation-scoped query distinguishing TCB dependencies, discharged assumptions, residuals, provider identities and operational observations. Bind accepted external predicates and versions to policy; fail closed on stale supplier or expired authority. Keep resolution, explanation and policy planning in Tier 2A. Bind the complete checked residual set to a bounded activation record; reject a planner omitting a premise. Never put secrets in reasons or traces.
- [ ] **Live:** inspect the same booking claim under two storage bindings. Demonstrate permissive versus strict policy, changed buyer identity supplier, and a provider revision between planning and commit. Confirm denial names the exact missing premise and that pending work remains recoverable. Measure cached and cold resolution.

## Track I — interaction profiles

### AU-I1 · Define profile laws and the mixed-decision rule

**Depends on:** AU-00. **Owners:** interaction semantics, profile descriptors, mixed-decision examples and fixture ABI.

- [x] Define authority, status, publish point, payload bounds, order, acknowledgement, time, failure, loss and visibility. Prove projection to the G4 durable contract and atomic rejection. Freeze a closed profile registry with no executable user hook in the runtime. Separate observable laws from deployment settings.
- [x] **Live:** check a single transition emitting a business receipt and an optional sample. Reject contradictory deadlines and recovery rules, a lossy substitute for a required receipt and a capability-free adapter write. Check label and endpoint edits separately from semantic changes.

### AU-I2 · Preserve durable semantics through the new boundary

**Depends on:** AU-I1. **Owners:** durable profile, WAL/commit adapter, G4 worker and ledger runtime fixtures.

- [x] Route the real G4 transaction through Observe/Transition/Commit/Interact without adding a second authority. Preserve commit ordering, private resident state and bounded deltas. Bind dispatch identity and deduplication assumptions. Demonstrate an internal synchronous ledger rejection with no external work.
- [x] **Live:** inject crash before commit, after commit before dispatch and after receiver action before ACK, duplicate delivery, partial WAL record and stalled adapter. Verify committed facts, ordered work and receiver behavior under the declared contract. Measure no full-state copy or mandatory sidecar wait.

### AU-I3 · Supersedable frames and best-effort observation

**Depends on:** AU-I1. **Owners:** public generation and sample sinks, isolated sidecar consumers and stream fixtures.

- [x] Deliver a bounded public command stream and a nonblocking sample stream. Prove generation integrity, visibility and permitted omission under each profile. Validate complete initialization, disjoint data and lifetime; reuse G4 join rules. Keep frame presentation separate from verified command generation.
- [x] **Live:** saturate and stop both consumers, cancel a join, reorder completions, and exercise recovery with secret-bearing state. Require no partial frames, no leaked private bytes, explicit sample drops and no lost durable work. Measure latency, copy bytes and queue limits under pressure.

### AU-I4 · Expiring commands and a real receiving endpoint

**Depends on:** AU-I1. **Owners:** command profile, isolated loopback receiver, time and failure scenarios.

- [x] Bind command validity to the authoritative receiver's epoch, request, sequence and capability. Define deadline inclusivity, permissible skew, stale suppression and safe response. Require fresh evidence after clock discontinuity. If a device cannot enforce a required check, report the open assumption or refuse that binding.
- [x] **Live:** send admitted commands through the actual adapter to the receiver at the deadline, just after it, with stalled or regressing clocks, lost ACK, restart and delayed duplicate. Verify expiry at receipt, not only at enqueue. Record receiver calls, decisions and time overhead; do not claim physical device timing.

## Track H — lifetime refinement and replacement

### AU-H1 · Define the handoff judgment and cut descriptor

**Depends on:** AU-00. **Owners:** handoff boundary types, transition semantics, summary specification and cut generators.

- [x] Define covered histories, eligible cut, transfer relation, candidate and owner bindings, outstanding obligations and permitted visible transition. Separate theorem identity from private instance state. Specify a bounded validator and a replayable decision record with no secret payload. State the cut-class factorization and separate reusable, pair-specific and live premises. Classify stateless, quiescent, checkpoint, representation-changing, outstanding-effect, lease/concurrent, probabilistic/secret and distributed cuts; mark unsupported combinations explicitly.
- [x] **Live:** enumerate cuts for a small funded booking service, worker and lease. Show two equal public snapshots with different pending effects or elapsed ticks require different handoff decisions. Reject a descriptor that omits a required obligation or treats an unknown schema as empty.

### AU-H2 · Prove export, transfer, and recovery equivalence

**Depends on:** AU-H1, AU-I2. **Owners:** migration proofs, admitted export/import tools, cross-target service fixtures.

- [ ] Prove the abstraction relation through canonical checkpoints, private deltas, compaction, duplicate detection and replay. Deliver bidirectional seats transfers between bitset and sorted-set realizations on both targets, plus an effectful ledger/worker transfer. Prove a versioned schema migration and label a distinct one-way case.
- [ ] Prove the linear composition rule against H1’s shared class interface, conditional on the mixed-history laws proved in parallel by H3. H4 must instantiate both. For the four seats implementations show four export and four import proofs plus a shared theorem, and derive the 12 transitions without bespoke pair lemmas. Add a fifth implementation with only its own witnesses. Compare a specialized direct transfer against the canonical route. Reject an out-of-domain import and equal bytes with different live invariants.
- [ ] **Live:** run all 12 ordered nonidentity pairs of the four seats realizations, including empty/full and rejected calls. Test incompatible schemas, stale private resume images, outstanding receipt identity, interrupted compaction, insufficient destination size and a forbidden reverse migration. Record transferred bytes and restart work.

### AU-H3 · Prove the mixed-history laws

**Depends on:** AU-H1, AU-R2, AU-R3, AU-I1. **Owners:** temporal, paired-run and conditional-distribution handoff theorems.

- [ ] Establish the prefix/continuation rule, its composition over successive eligible cuts, and the progress condition for unbounded replacement attempts. Require selection policy to respect public observations and conditional entropy. Cover inherited grants, time and obligations after the switch, not just data conversion.
- [ ] **Live:** prove the five-tick lease, auction and two-draw examples in contract E. Reject deadline reset, stale capability, secret-conditioned switch, biased restart and an indefinitely preempting switch policy. Check exact finite weights and all small cut positions; do not count replay alone as a theorem.

### AU-H4 · Bind handoff evidence to an executable cut check

**Depends on:** AU-H2, AU-H3, AU-A2, AU-E2. **Owners:** handoff challenge, cut validator and activation record verification.

- [ ] Bind the old and new roots, transfer, proof class, owner, state schema, residual assumptions and exact eligibility predicate. Implement a bounded trusted check or admitted decision procedure with checked correspondence. Check a flat, size-bounded activation record derived from the verified closure, not a planner assertion. Prove correspondence to the full residual and cut judgment. Bind predicate and tool digest, all epochs, expiry and outstanding obligations; revalidate mutable facts at commit. Tier 1 must not traverse a general graph. Reject omitted conditions, excess work, a stale snapshot and a changed supplier after preflight. Require explicit initial activation versus resume versus replacement.
- [ ] **Live:** accept a covered cut, return a bounded drain decision for a recoverable one and refuse an incompatible one. Reject replaced transfer code, swapped direction, stale activation, missing evidence and changed supplier requirements. Confirm no kernel process or network lookup is invoked on a request. Measure per-cut work and summary size.

### AU-H5 · Execute the fenced activation protocol

**Depends on:** AU-H4, AU-I2. **Owners:** runner handoff state machine, recovery and fault-injection harness. Built in parallel with X2–X3; X4 owns the F3+H5 activation dispatch cutover and integrated booking/lease swap.

- [ ] Implement the single-owner protocol in contract E over AU-I2's durable commit layer. Pin or revalidate all revisions at the ownership decision. Recover each intermediate phase without mixed generations or a second dispatcher. Prove the protocol model and name assumptions on real storage and scheduling. Support cancellation, backpressure and bounded resumption of the old realization when safe.
- [ ] Demonstrate a code-only swap at three state sizes spanning at least 100×. Instrument state reads, writes, copies and pause p99. Require zero business-state migration bytes and no state-size-dependent cutover traversal, including hidden validation and recovery work. Count metadata and fencing separately. Exercise bounded incremental catch-up under mutations; interrupt during preparation and at the fence, reject missing deltas or excessive lag and recover one owner.
- [ ] **Live:** kill and restart at each transition, race two upgrades, cancel a multicore request, deliver late completions and interrupt rollback. Test unavailable replacement resources and a switch storm under sustained work. Require no stale authority, no partial join, no lost obligation and progress under the published assumptions. Measure interruption and recovery separately.

## Track O — a continuing population of realizations

### AU-O1 · Define the search and evaluation protocol

**Depends on:** AU-00. **Owners:** `tooling/wrela-policy/` search interfaces, worker accounting and isolation tests.

- [x] Define opt-in behavior queues, bounded producer jobs, deduplication, cancellation, retry and resume. Pin the contract and requested profile before dispatch. Separate raw proposals from admitted candidate references. Store scheduling state outside CAS with no activation capability. Adapt the offline proposal format to the S producer API and give O2 a ranking API. Queue metadata and search transcripts must not become prerequisites for direct submission. Tag unverified screening records separately from admitted candidates and enforce the experimental/verified storage split.
- [x] **Live:** run two bounded producers on a G4 behavior, cancel and restart the coordinator, replay a duplicate result and saturate the queue. Verify quotas and no effect on serving, admission quorum or active selection. Report queueing and total worker resources.

### AU-O2 · Rank by eligibility, then compare within a niche

**Depends on:** AU-O1, AU-E2. **Owners:** compatibility index consumer, archive policy, score reports and comparison fixtures.

- [x] Maintain nondominated candidates within compatible cost models and MAP-Elites niches. Support different latency, memory and energy preferences only where measured or proved as labeled. Separate cheap prefiltering from full eligibility, and promotion from authorization. Version statistical thresholds, held-out protocol and tie rules.
- [x] **Live:** retain modular and fused candidates, prefer different winners for two allowed policies and reject a faster incompatible candidate. Test incomplete plan closure, unknown residual status, unsupported SIMD, stale host evidence, empty eligible set and lucky-seed overfitting. Compare indexed lookup against exhaustive filtering. Change CPU preference to memory: retain both candidates and their proof digests, invalidate prior selection and re-rank with fresh measurements. Delete the experimental index and show no verified result is lost.

### AU-O3 · Distill reusable proof work

**Depends on:** AU-O1, AU-E3. **Owners:** `prooflib` DAGs, `wrela distill`, reusable proof and cost fixtures.

- [ ] Implement automated wake/sleep rounds. Start with typed WrelaIR/refinement proof DAGs: stable operator, typed binders, pre/postconditions, frames, invariant, representation relation, costs, premise slots and child edges. Normalize binders and share subgraphs, anti-unify compatible sketches with explicit substitutions and side conditions, emit a Lean statement and proof, then check every rewritten consumer independently. Test reuse first with an existing producer through O1, independently of S2. Feed reusable nodes to S2 for the combined S3 evaluation. Raw kernel-term mining is optional. Mine repeated proof structure across at least two distinct behaviors, infer an abstraction with explicit premises, prove it, and rewrite the consumers. Ordered scans, folds and representation changes are example families, not preselected answers. Discover at least one shared statement not supplied as a finished lemma. Compare total canonical description length including the library, rewritten proofs and new references. Keep old immutable proofs usable. Verify all new claims before advertising the improvement.
- [ ] **Live:** require one strict net reduction across distinct behaviors and demonstrate actual unchanged module reuse across targets. Reject an unused wrapper, a duplicated behavior counted twice, a changed goal, and a so-called compression hiding dependency bytes. Run a second wake phase on an unseen third contract. Require a measured reduction in proof attempts or generation cost against an equal-budget run without the learned lemma, with the same goal and admitted result. Record proof effort, exports, checker memory and cold/warm admission time; a smaller but unusable proof is not a promotion.

## Track M — mining a live service

### AU-M1 · Reserve and enforce production compute

**Depends on:** AU-O1. **Owners:** Tier 2A mining supervisor, deployment policy parser and host qualification suite.

- [x] Implement disabled, reserved and idle-only policies with actual host controls outside candidate jobs. Enforce contract G across all descendants, including meta-search and admission workers. Persist owner and job charges across restarts. Expose requested versus effective limits and unavailable reasons.
- [x] **Live:** qualify a self-hosted Linux runner. Run a service and simultaneous nested searches, saturate the budget, restart mid-window, exhaust memory and remove access to required controls. Check aggregate CPU against host counters, bounded queues and no launch on an unsupported host. Measure burst and intervention latency.

### AU-M2 · Derive privacy-scoped production profiles

**Depends on:** AU-O1. **Owners:** observation adapter and profile schema, distinct from the policy engine and sealed evaluator.

- [x] Implement opt-in sampling, feature authorization, independent revisions, retention, sample-loss and drift reports. Attribute summaries to realization and host class. Keep raw replays and unapproved features out of jobs, network traffic, and portable artifacts.
- [x] **Live:** drive an admitted service through three workload regimes. Compare allowed buckets to a reference, test profiling off, saturation, stale samples and paired inputs differing only in protected data. Reject an unauthorized derived feature. Check stored, worker, fleet and public outputs for secret canaries. Confirm unchanged behavior identity.

### AU-M3 · Schedule search by payback and protect the primary

**Depends on:** AU-O1. **Owners:** resource allocator, independent health controller and accounting fixtures.

- [x] Implement marginal-return estimates, exploration reserve, signed spending limits and diminishing-return backoff. Conserve allocations across nested jobs. Pause, shed, resume and stop independently of the miner. Keep the safety controller outside the self-replacement authority it constrains.
- [x] **Live:** show a hot operation receives work over a cold one, then shift demand and observe reallocation. Exercise diminishing returns, an unaffordable job, stale health, memory pressure and repeated threshold crossings. Publish predicted versus realized payback and foreground tail latency.

### AU-M4 · Partition mining across a private fleet

**Depends on:** AU-O1. **Owners:** private coordinator, worker lease client and isolated network harness.

- [x] Issue disjoint expiring search ranges with explicit scope, seed, generation, quota and content identity. Fence stale results, reconcile after partitions and verify discoveries locally. No shared writable store, unapproved profile export, shared host credentials or coordinator deployment rights.
- [x] Before expensive work enforce per-owner and per-worker rates, outstanding bytes, decoded and expanded size, depth, fan-out, elaboration steps, CPU, memory, wall time and bounded retry limits. Reserve verification credit before enqueue. Quarantine inputs outside CAS. Reject oversized, excessively expensive and repeated proposals at the intended boundary, charge attempts and demonstrate fair progress for an unrelated worker.
- [x] **Live:** use at least three isolated worker processes with independent job stores and two independently administered test installations. Kill the coordinator, partition a worker, expire a lease and return duplicate results. Confirm bounded total cost, no duplicate activation and uninterrupted local serving. Require separate hosts for network performance claims.

### AU-M5 · Mine a workload shift from scratch

**Depends on:** AU-M1, AU-M2, AU-M3, AU-O2, AU-X2. **Owners:** application producer portfolio, workload generator and candidate evaluation.

- [ ] Implement the two-stage funnel in G, including measured exploration quotas and a separately budgeted admission pool. Use conventional nonrecursive producers behind O1; neither S2 nor learned lemmas are required. Use profile evidence to allocate work across at least two search families, including a structural alternative to instruction tuning. Generate candidates against the pinned domain, including cold paths. Stage admission and capture-only comparisons through real tools. Keep deployment independent.
- [ ] **Live:** start with only a baseline realization and general tools. Generate a new proof and binary after demand changes; verify rare inputs and worst-case limits. Reject a tempting specialization that excludes unobserved legal cases. Compare against the same budget with profiles disabled. Record time to first eligible improvement and a no-gain decision after drift. Force the local allocation below one proof job; test permitted offload and fail-closed deferral. A preliminary pass that fails full admission must never reach the verified archive.

### AU-M6 · Prepare the integrated service qualification

**Depends on:** AU-M4, AU-M5, AU-X4. **Owners:** mining soak, interference and production observer isolation suites.

- [ ] Integrate the real F4 handoff with local and fleet jobs, drift, throttling and candidate delivery. Stage enablement: offline → approved aggregates offline → idle-only → reserved → preauthorized live switch → fleet. Each step requires the preceding isolation tests and can be disabled independently.
- [ ] **Live:** drive a short fault sequence through real serving, including quota exhaustion, checker failure, stale completion, pause and recovery with unchanged charges. Disable mining and confirm uninterrupted service. Deliver the instrumented workload and stop controls to Y2; only Y2 owns the full integrated soak.

## Track S — automatic synthesis as a permanent engineering program

### AU-S1 · Establish a blinded benchmark and baseline

**Depends on:** AU-00. **Owners:** independent evaluation owner, private fixture seeds and repository-only harness. Not the author of S2.

- [x] Commit to task generators, public calibration, private qualification, promotion and final splits, budgets and metrics before exposing tasks. Reserve independent seeds for future releases. Use an independent scoring implementation and rotate held-out families. Pin the G4 baseline, reference implementations for scoring only, negative cases and task IDs. Keep evaluation material out of producer inputs, training, telemetry feeds, and CAS except legitimate admissions after evaluation.
- [x] **Live:** run the actual G4 pipeline on a public calibration set and a separately sealed baseline. Verify lookup-only, easy-task-only, cost-hiding and coverage-reducing producers fail qualification. Reject a scorer that drops timeouts. Keep the original reference scorer outside the experiment. Reproduce task manifests from authorized seeds; report unsupported, refuted, timed out and solved rows separately.

### AU-S2 · Build a noninteractive bounded producer

**Depends on:** AU-S1, AU-O1. **Owners:** Tier 3 generator and proof synthesis fixtures; no access to holdout solutions or evaluation control.

- [ ] Consume certified contracts using the producer interface. Generate real executable bytes, bounds, and proof terms through the shared IR or a direct proof path. Cover parametric selection, ordered sequence processing and a bounded state machine. Support an assumption-preserving implementation improvement and a tie-rule edit requiring a new behavior.
- [ ] **Live:** on public cases produce admitted binaries on both targets without manual proof patches. Exercise changed bounds, empty/tie cases, one failed attempt with a useful explanation and a restart under budget. Compare with G4 on identical tasks. The generator must not write the store or select its own goal.

### AU-S3 · Run independent evaluation and publish the learning curve

**Depends on:** AU-S2, AU-X2, AU-O3. **Owners:** S1 evaluation owner, public scorecard and reproducibility fixtures.

- [ ] Freeze producer and prooflib versions before releasing fresh tasks to isolated jobs. Compare baseline, new generator and generator with distilled knowledge under matched budgets. Trace unchanged dependencies by digest and attribute every manual intervention. Release a reproducible public subset and reserve fresh seeds for future evaluations.
- [ ] **Live:** execute the blind matrix below with real F2 receipts and installed artifacts. Check proof reuse across a new behavior, an improvement against a previously admitted candidate, and refusal of a contradictory obligation. Record failures and confidence limits. Report the cost of proving and executing separately.

## Track L — recursive toolchain improvement

### AU-L1 · Map the toolchain into replaceable contracts

**Depends on:** AU-00. **Owners:** tool contract inventory, generation schema and dependency explorer.

- [x] Inventory the complete installed toolchain, including its own mining, learning and evaluation paths. For every component name the contract, observable effects, invariants, state transfer, current realization, verification mode, replacement authority and trusted inputs. Classify each as admitted replaceable implementation, isolated proposer or protected basis. No implicit privileged plugin class.
- [x] Define versioned proposal, generation, switch-evidence and impact records. Expose an editable search program or learning pipeline as data to successor search. The host budget bounds execution, not the choice of algorithm. Include parameter, structural, algorithmic, learned-weight and proof-library edits. Preserve a reproducible seed generation and independent recovery path.
- [x] **Live:** reconstruct tool lineage for one RV64 and one Wasm admission. Reject a cycle, missing parent, stale objective, unbound model digest and self-certified seed. Demonstrate the miner can propose work about its own search program through the ordinary interface.

### AU-L2 · Optional research: prove when to switch rather than keep searching

**Depends on:** AU-L1, AU-R1. **Owners:** scoped finite decision theory, utility proofs and independent enumeration oracle.

- [x] First prove local dominance for an equivalent compiler pass or checker with a strictly lower cost bound. Separately prove payback with a specified transition cost and workload. Neither is a general switch theorem. No release depends on this package; a proof-only policy stays unavailable until its particular judgment qualifies.
- [x] Implement contract H's comparison for a bounded search language with nontrivial successor opportunities and exact costs. Bind reward, task law, observation budget, current state and remaining horizon. Prove both branches using the incumbent chain and connect the result to an executable precondition check. Keep domain-specific utility outside the foundation.
- [x] **Live:** check the entire frozen small state space against an independent enumerator. Require wins, losses, ties retaining the incumbent, a counterexample to greedy switching and a switch refused after its horizon expires. Reject omitted verification cost, altered reward and a baseline forced to stop searching. Report decision cost and scope.

### AU-L3 · Search over the search procedure

**Depends on:** AU-L1, AU-O1, AU-S1. **Owners:** isolated meta-producer, adapter protocol and replay harness; no evaluator internals.

- [ ] Deliver a seed miner that synthesizes successor implementations of its own proposal or search strategy. Permit a new composition of operators, program structure or learned ranking rule. Provide inherited and cold-start modes. Allow e-graphs, SMT, learned ranking, evolutionary search, parallel tree search and authorized model proposals. Bind provenance and enforce contract H’s replay distinctions. Preserve quota, isolation and proof obligations.
- [ ] **Live:** generate a successor after the run starts, qualify it for an isolated job and record actual calls on fresh work. Rerun deterministic discovery and separately replay a recorded stochastic proposal stream through full artifact admission. Reject missing provenance, an unauthorized export and a transcript presented as a fresh solve. Show a changed search trajectory. Test resource exhaustion, invalid goals, a no-op rename and a successor that reports success without producing work. Choosing a prewritten strategy or changing a constant alone does not pass.

### AU-L4 · Mine a real tool and a reusable proof abstraction

**Depends on:** AU-L1, AU-O3, AU-S2, AU-T3. **Owners:** prooflib discovery fixtures and tool realization proofs separate from live bootstrap dispatch.

- [ ] Expose a real lowering or proof generator, plus a bounded checker or canonical encoder, as mining subjects. Produce a structurally different implementation of each, prove its designated contract, and compare full costs. Apply the O3 distiller to generated proof traces. An alternate checker operates under the pinned independent gate, never as its own verifier.
- [ ] **Live:** use a new lowering or generator to produce a fresh admission. Show useful coverage on valid and invalid inputs, reject always-error and always-accept substitutes, and verify old artifacts still run. Report net proof compression, generation and verification time, including failures. No automatic TCB cutover.

### AU-L5 · Execute two successive generations under independent control

**Depends on:** AU-L3, AU-X2, AU-S2, AU-P3. **Owners:** generation manager, incumbent comparison and reversible job-state transfer tests.

- [ ] Use the bounded O1 offline job harness with independent sandboxing, metering and cancellation. No production supervisor, profiles, live ownership or fleet required. Qualify M0 independently against the strongest frozen nonrecursive producers as specified below. Authorize each proposer under the fixed supervisor and an independent empirical decision. Verify artifacts separately. Enforce proof-only refusal when the corresponding theorem is unavailable.
- [ ] **Live:** run `M0 → M1 → M2` without human patches or precomputed successors. M1 must actually generate M2 using its changed search. Require two distinct qualified structural changes and productive outcomes on unseen work, not two admissions of search code. Interrupt transfer, restore old code against current accounting and reject changes to evaluator, quorum, quota or objective. Distinguish this job-boundary test from X5's end-to-end economic test.

### AU-L6 · Propagate gains beyond the miner's own benchmark

**Depends on:** AU-L5. **Owners:** impact resolver and consumer replay; independent evaluation owner controls the transfer panel.

- [ ] Index eligible behaviors by available operations and targets, not only old dependencies. Requeue on tool improvement, deduplicate by consumer and generation, and cap re-evaluation work. Transfer the tool and evidence closure by offline export to a clean second installation. Verify independently, then re-mine its private contracts locally. Use a checked transformation or directly verified outputs of an isolated proposer; do not require the O3 distiller, live fleet or R1 scorecard. Never import authority or activation state.
- [ ] **Live:** use the M2 line to discover a real tool or lemma improvement absent from its initial store. Run the transfer panel below on both installations with a withheld family, not just new parameters. Demonstrate net gain on unseen behaviors, including one without a prior dependency on the improved tool. Verify incompatible, pinned, regressing and no-gain cases leave local selections unchanged. Run admitted results in isolation; do not perform a live handoff. Show no export of either installation's private inputs.

## Track P — permanent research experiments

**Question:** given a fixed foundation, more compute and retained knowledge, does Wrela get better at producing correct software, including itself? Each EXP below is a maintained experiment, not a one-off demo. Start on pinned G4 tools and isolated fixtures as soon as its own inputs exist. Use public data or authorized local inputs. Never fake an unavailable interface. Record unsupported cells and rerun affected claims against the integrated path. These experiments own no public formats or production cutovers.

**What closes an experiment package:** publish a versioned executable protocol, hypothesis, controls, seeds, stopping and refutation rules, resource ledger, raw permitted observations, uncertainty and decision, including null and negative findings. An independent evaluator owns splits and scoring. Reproduce results on fresh tasks for a release claim. A negative result can complete an investigation; it cannot satisfy the associated positive R gate. On failure keep the simpler qualified path, diagnose the limiting stage and register a new experiment rather than changing a failed test. No P package blocks F5.

### Discovery experiments within Track P

P1–P9 remain the nine scheduled experiment packages. **EXP-10 and EXP-11 are optional follow-up protocols within the existing labs**, not package IDs, new release gates or additions to their parents' checklists. Run them under the existing research allocation after the relevant inputs are published. The lab owner records the protocol, inputs, costs and outcome separately from the original package verdict. Missing evidence means unavailable, never a pass or an invitation to fabricate feedback. Neither experiment blocks F5, Hub or R1–R4.

#### EXP-10 · Which feedback earns its cost?

**Owner:** P3 comparison lab with P1 timing data and an independent S1 evaluator. Use the [discovery feedback contract](#discovery-problems-and-feedback) on S2 development tasks and E3 obligation outcomes. Start with the signals already available. No new admission API.

1. Freeze task families, candidate operators, initial knowledge, paired seeds, stopping rule and total resources. Compare binary verdicts, then add one channel at a time: permitted counterexamples, obligation outcomes, transformation history and independently checked reusable subclaims. Finally compare learned credit assignment against a fixed rule with **identical** signals. Record any unavailable arm.
2. Charge collection, verification, learning, storage and retrieval. Evaluate on fresh tasks with no access to sealed answers or future attempts. Compare verified solves per compute-hour, coverage, time to first admission and transfer. Repeat with the winning channel withheld; reject credit from stale evidence, leaked answers or an uncharged cache.
3. Claim an improvement only if the preregistered gain survives the matched comparison and protected-axis checks. Otherwise keep the simpler policy. In every arm, partial success on an invalid candidate must still end in refusal.

#### EXP-11 · Does an invented operation transfer?

**Owner:** P8 representation lab with O3 and L4 artifacts; independent transfer evaluation using L6's method on a separate panel. P8 asks whether an encoding helps search. Here the question is whether a **specific new operation** earns its place in other producers' vocabularies.

1. Mine a repeated structure from authorized development traces without supplying the finished operation. Bind its typed semantics, constraints and implementation digest. Check correspondence under the original foundation. Reject a dropped premise, a renamed existing operator and a lookup table of evaluation answers.
2. Freeze the producer and library. Run matched arms with the operation unavailable, available as an expansion into existing operations, and available with its specialized implementation. Separate search savings from execution savings. Verify every winning artifact against its original goal and trace actual uses of the operation.
3. Require a net gain on previously unseen behaviors in at least two held-out families after charging discovery, translation, proof and evaluation. Remove the operation and repeat to test attribution. Publish losses and break-even reuse count. Shorter syntax alone is not a win; no new hardware, trusted primitive or default rollout is implied.

### AU-P0 · Maintain a longitudinal computational economics dashboard

**Depends on:** AU-00. **Owners:** independent measurement team, Tier 2B report generator and schema; each track supplies immutable input records.

- [x] Seed the [generation dashboard](#generation-dashboard) from AU-00. Generate the report from evidence fragments, not editable totals. Publish a snapshot at each major tool generation and release candidate. Missing experimental metrics are explicitly unavailable, never zero and never a blocker for F5. Retain old reports and append corrections with provenance.
- [x] **Live:** recompute two snapshots from raw permitted records, run a historical producer on a fresh panel, and reconcile totals with an independent calculation. Detect a duplicated solve, omitted timeout, changed denominator and incomparable hardware. Show one regression alongside a gain without collapsing them into a score.

### AU-P1 · EXP-1: does synthesis scale?

**Depends on:** AU-S1, AU-O1. **Owners:** independent synthesis lab, generated development corpus and producer adapters.

- [ ] Build an initial 100–300 task stream with public, fresh, structurally novel, edited, contradictory and unsupported cases. Grow a difficulty ladder: arithmetic → selection/folds → stable transformations → incremental machines → representation invariants → parsers/lowerings → concurrent ownership → synthesis tools. Publish counts by level; future levels are not implied coverage.
- [ ] **Live:** compare at least three different producers (for example enumeration, constraint-guided synthesis and component retrieval/composition) on identical budgets without manual repairs. Sweep compute by 1×, 2×, 4× and a diagnostic 10× point on a bounded subset. Plot new verified solves per total compute, coverage and marginal return. For failures separate representation, generation, refutation, proof and admission costs. If scaling stalls, retain bounded families and investigate the bottleneck, not just a larger cluster.

### AU-P2 · EXP-2: does knowledge compound?

**Depends on:** AU-S1, AU-O1. **Owners:** proof-mining lab, structured trace adapters and hidden-pattern corpus.

- [ ] Plant repeated relations, not finished lemmas. Compare exact sharing, parameterization, anti-unification, inferred invariants and cross-representation generalization. Charge the library, premises, references and rewritten proofs. Exercise wake → sleep → wake on two consecutive batches of 100 distinct tasks. No stage sees a future solution.
- [ ] **Live:** compare retained knowledge with a reset-library arm, fixed search code and equal cumulative budget. Measure the second hundred at matched coverage, including cost of learning on the first hundred. Withhold the discovered lemma and test an unseen family. Report changes in proof attempts, verified solves, generation/check time, peak memory and net description length. Reject goal drift. If novelty fails, retain checked sharing and parameterized reuse without claiming discovery.

### AU-P3 · EXP-3: can search improve search?

**Depends on:** AU-L1, AU-S1, AU-O1. **Owners:** isolated self-search laboratory and independent continuation evaluator.

- [ ] Start with an editable proposal program, then allow learned ranking and new operator compositions. Test mechanical improvements to implementation cost separately from algorithmic changes to ordering, decomposition, proof strategy and allocation. Use matched incumbent continuations and the controls in the recursive matrix. For early diagnostics freeze the strongest available G4 controls; these runs cannot qualify M0 for L5 before S2 exists. A small interpreter is a starting experiment, never a production restriction.
- [ ] **Live:** run bounded successor searches and record the first failed or successful generation, structural diff, actual calls, inherited state, discovery costs, held-out performance and break-even horizon. Include a deliberately weak seed as a negative control that must fail baseline qualification. Separate mechanical succession, productive improvement and net compounding. If the last fails, retain profitable individual tools or a fixed miner.

### AU-P4 · EXP-4: does marginal proof cost fall?

**Depends on:** AU-O1. **Owners:** evidence economics lab and independent workload timers.

- [ ] Use nested families of 1, 10, 100 and 1,000 related instances. Compare direct proofs, shared lemmas, parametric theorems, verified compiler/checker paths and incremental reuse. Match goals, bytes where comparing derivations, supported domain and quorum. Begin with G4 paths; add the F2 reuse arm at Y1.
- [ ] **Live:** report first-use and marginal cost, crossover size, cold/warm caches and sensitivity to small edits. Time generation, execution, rejection, proof search, elaboration, six checks, serialization, storage and subsequent validation separately. Include the general theorem and failed attempts. If setup never amortizes within the measured horizon, keep direct admission and publish the losing range.

### AU-P5 · EXP-5: which replacements are practical?

**Depends on:** AU-H1. **Owners:** independent interruption lab, workload generator and pause measurements.

- [x] Start with a stateless transformation, a stateful collection and a durable payment or lease owner. Cross the supported levels in H1 with contract E's transfer modes. Run G4-supported cuts first; at Y2 add the actual F4 modes. Track certificate count, transferred bytes, dirty rate, blackout, p99, progress and rollback eligibility as state and realization counts grow.
- [x] **Live:** sweep at least 1,000 seeded transitions per witness plus deterministic interruption boundaries. Compare mixed histories against the contract, include stale and unsupported cuts and measure correct refusal separately from successful transfers. A missed obligation blocks the affected capability; a missed pause bound disqualifies the mode for that workload. Retain safe lower levels.

### AU-P6 · EXP-6: when does production mining pay?

**Depends on:** AU-O1, AU-S1. **Owners:** workload economics lab and isolated service controls, not the production scheduler.

- [x] Start offline with synthetic profiles and replay, then test authorized local summaries. Compare fixed execution-only, knowledge-only, meta-search and adaptive portfolios with equal aggregate spend and an exploration reserve. Include a short-lived workload, recurring demand and regime reversal. Freeze price units, uncertainty, payback horizon and foreground limits before each run.
- [x] **Live:** compare forecasts to realized savings including failed jobs, verification, transition and contention. Reject a superficially faster but net-negative switch. Record an explicit stop-investing decision. Carry controls into Y2's single live soak; keep offline mining if isolation or payback fails. Never count projected future savings as observed.

### AU-P7 · EXP-7: can the foundation scale without spreading trust?

**Depends on:** AU-E1, AU-T1. **Owners:** independent graph generator, invalidation oracle and substrate stress fixtures.

- [x] Generate chains, diamonds, shared proof libraries, alternative derivations, tool generations, wide fan-out and supplier changes. Test thousands of nodes and scale the **corpus** toward a million within scheduled capacity. Keep each supplied closure bounded. Measure storage, peak memory, nodes visited, incremental validation, restart and invalidation against exhaustive recomputation.
- [x] **Live:** compare a scoped change, global identity change and index loss; reject an oversized closure before uncontrolled work. Exercise the T1 non-register witness without adding machine facts to generic definitions. Report actual limits, unsupported sizes and trusted complexity. If growth dominates, partition tooling indexes and cap supported sizes rather than trusting caches or weakening checks.

### AU-P8 · EXP-8: can the miner discover a better search space?

**Depends on:** AU-O1, AU-S1, AU-L1. **Owners:** representation lab, isolated candidate interpreters and independent equivalence fixtures.

- [ ] Start on G4 with a fixed typed expression grammar. Let the miner derive a new compositional operator, factorization or proof-obligation encoding from development traces. Record grammar and interpreter digests, binding and expansion rules, limits and the path back to the unchanged contract. Require a generated structural alternative, not selection from a menu of finished IRs. Bound recursion and expansion before executing proposals.
- [ ] **Live:** run a paired 2×2 comparison: original vs discovered representation crossed with original vs improved search. Keep knowledge, tasks, seeds and budgets matched. Charge representation discovery, adapters, decoding, proof and failed work. Count distinct legal candidates after expansion, verified solves, time to first admission and transfer to unseen compositions. Reject an expansion changing a side condition, a hidden exact answer and a rename presented as novelty. If a combination is impossible, report the interaction rather than claiming an isolated representation gain. Keep the incumbent on no gain.

### AU-P9 · EXP-9: close the first self-hosting loop

**Depends on:** AU-O1, AU-S1, AU-L1. **Owners:** bounded expression simplifier lab, seed builder and independent semantics oracle. Start alongside P3 and P8, not after production integration.

- [ ] Specify one total Wrela simplifier over bounded, well-typed pure expression trees with variables, constants, modular word addition and multiplication. Pin depth, size, overflow semantics and a well-formed output bound. Require semantic equality for **every** valuation, non-increasing size, progress on designated reducible shapes and a cost bound. Include irreducible inputs. Have a seed producer synthesize and admit the first pass A against this contract. Keep the gate and seed bootstrap independent.
- [ ] **Live:** run A on a different application's generated expressions and on the generator's own emitted candidate or scoring expressions. Rebuild the generator using that output, check its unchanged scoring semantics, then actually use the rebuilt generator to search for B under the same simplifier contract. Admit B independently and run it on fresh inputs. Preserve the chain of source, pass, transformed generator, jobs and outputs by digest. Reject an identity-only pass, a rewrite valid only on sampled valuations, a pass never called and a successor built by the unchanged generator.
- [ ] Compare against the same generator without A and a matched continuation using A. Measure end-to-end generation cost, verified candidates per compute-hour and downstream savings including bootstrap and proof costs. Distinguish closing the loop from improving it. A failed attempt yields a reproducible stopping point and stays open as a positive claim; neither this narrow witness nor a speedup here substitutes for R3. Feed discovered bottlenecks to L4 and the next experiment, not directly into the trusted core.

## Integration gates — the only shared cutovers

### AU-X1 · Reference-machine compatibility barrier and coupling audit

**Depends on:** AU-R4, AU-T2, AU-T3. **Owners:** integration steward with R/T; Lean roots, dependency guard, challenge dispatch and compatibility tests.

- [ ] Enforce the boundary in contract A. Keep RV64, its decoder, and all fixed trusted inputs covered. Check transitive imports and actual theorem dependencies for generic behavior, refinement, and Wasm execution separately from the end-to-end admission chain; audit Rust, manifest and cache inputs as well as Lean imports. Wire the actual target-specific application theorems to the common challenge and report reference-specific facts, bootstrap tools and shared identity inputs in separate columns. Keep one real RV64 checker path, re-admit affected tools and reference artifacts, and track re-admission time and affected roots for a reference-only edit.
- [ ] **Live:** build the neutral definitions and the Wasm application theorem without reference-machine imports, then run full source admission through the existing RV64 bootstrap from empty stores and show the dependency returns. Show unchanged behavior and shared algorithm proof across RV64 and Wasm, and demonstrate a second use of one extracted machine law while leaving an RV64-only law local. Reject a generic proof importing an RV64 cost law and a receipt dropping the checker edge. A scoped Wasm edit leaves unrelated RV64 evidence intact; a hashed 0A RV64 edit still changes common identity — verify required re-admission and report its cost. Run R/T and G4 replacement and differential suites. **F1.**

### AU-X2 · Switch the evidence writer, reader, and consumers

**Depends on:** AU-X1, AU-E2, AU-E3. **Owners:** integration steward with E; admission, install, CLI, runner, DST and policy readers. Own the offline export and direct proposal interface independently of O1.

- [ ] Switch all consumers cleanly to the validated F2 evidence graph and remove legacy G4 monolithic receipt readers, dual-version shims, and standalone verification bypasses. Test crash-safe atomic root/head publication and interruption recovery around write/sync/head transitions. Publish evidence inspection and recovery procedures, clean JSON schemas, and the exact invalidation matrix. Re-run S baseline compatibility where needed.
- [ ] **Live:** verify all contract B rows on a fresh F2 `.cas/` store, including clean re-admission of the verified corpus. Execute a real application through each of two derivations, rotate one proof and keep the original pinned root usable. Verify budget-only reuse by node digests and work counters. Reject stale, corrupt, and partial evidence on every load path. **F2.**

### AU-X3 · Bind suppliers, interactions, and activation policy

**Depends on:** AU-X2, AU-A3, AU-I2, AU-I3, AU-I4. **Owners:** integration steward with A/I; CLI, runner dispatch, shared ABI and mixed-profile suite.

- [ ] Wire certified port declarations through evidence, planning, runtime and public explanation. Run the four profiles in the same bounded service with explicit order. Keep G4 durable and private paths intact; remove the obsolete single-profile dispatch. Require actual authority and residual policy checks before commit.
- [ ] **Live:** execute an owned booking with a real supplier chain, frame supersession, an overloaded sample sink and an expired command. Kill sidecars and restart the owner with pending work. Verify unchanged ledger safety, correct losses, exact open assumptions, no secret leakage and refusal of a stale grant. **F3.**

### AU-X4 · Make every live replacement use the same judgment

**Depends on:** AU-X3, AU-H5. **Owners:** integration steward with H; activation, rollback, parallel coordinator and DST integration.

- [ ] Wire AU-H5's fenced activation protocol into full F3 multi-profile and supplier dispatch. Require `Replaceable` evidence at all upgrade, automatic selection, resume-with-different-bytes and rollback boundaries. No direct head flip over live state. Deliver the integrated booking/lease contract and admissions for both targets, reusing component proofs while proving the composition itself. Publish eligibility and refusal explanations. Run all contract E witnesses on the integrated path and repeat across controlled schedules.
- [ ] **Live:** use an admitted composition of the booking and lease witnesses, with explicit principal binding, a five-tick obligation and an idempotent receipt sink. From a real seat purchase, switch target with a pending receipt and a lease nearly due, reject cancellation by another buyer, accept the owner's cancellation, then roll back code against updated state. Verify the original effect ID and no duplicate logical write under its sink contract. Run the mixed-history suites and progress stress test. **F4.**

### AU-X6 · Clean release, independent extension, and operator handoff

**Depends on:** AU-X4. **Owners:** integration steward, fresh extension author, repository CI, public docs and release audit.

- [ ] From the published interfaces, have an engineer or agent outside the producing lanes implement a new bounded domain law and a different realization using existing machine/profile rules. Suggested witness: stable remove-duplicates preserving first occurrence, realized by a scan and a finite membership index. Require checked expansion, two admissions, a rejected order mutation, and no common trusted input change.
- [ ] **Live producer-independence test:** outside the checkout, with mining, RSI and Hub absent, give an independent producer only the authorized read-only export and published interface. Have it submit a new realization directly without WrelaIR or a registered producer plugin. Admit through the sandboxed six-kernel gate and execute the result. Require the same mathematical verdict when another authorized producer submits identical evidence. Reject an altered binary with the original proof. Verify neither producer can write the store or change the active selection. This tests the interface, not autonomous synthesis or a performance gain.
- [ ] Repeat both clean fresh-store re-admission without intermediate development caches and the full clean bootstrap. Reproduce the F1 separation and shared-hash tests and qualify the release with mining absent. Validate the portable consumer vectors independently of Hub code. Exercise every supported target/profile/plan, all new foundation suites, prior negative cases, installed CLI outside Git, and a reproducible activation trace from authored source through a cross-target replacement. Pin the exact evidence and publish the applicable foundation matrices below.
- [ ] **Live:** run all common gates against the final SHA. Fail for any missing required execution, stale receipt, unexplained regression, silent corpus shrink, unproved support claim, unregistered suite or weakened boundary. Check independent consumer fixtures against the machine-readable handoff, not an inferred schema or a running downstream service. **F5.**

### AU-Y1 · Qualify synthesis and reusable knowledge

**Depends on:** AU-S3, AU-O2, AU-P1, AU-P2, AU-P4. **Owners:** synthesis evaluation steward with O/S, corpus custodian and evidence economics lab.

- [ ] Reconcile the P1/P2/P4 reports with actual F2 receipts and incremental reuse. Qualify the O3 distiller and S2 producers with the sealed S3 scorecard. Publish costs, unresolved rows and failures. A smaller proof alone does not pass.
- [ ] **Live:** require the blind synthesis floor below, a newly inferred checked abstraction reused on a third unseen contract and a paired gain in proof work or verified solves at equal coverage. Recover the old library independently. **R1.**

### AU-Y2 · Qualify opt-in production mining

**Depends on:** AU-M6, AU-P5, AU-P6, AU-P7. **Owners:** production evaluation steward with M/H, operations and independent workload owner.

- [ ] Integrate the P5–P7 controls on the real F4 substrate. Publish budgets, thresholds, workload commitments and expected aborts. Run the mining soak below once on a frozen candidate, including a baseline without mining. This gate needs neither a learned proof library nor a self-modifying searcher. Keep the producers frozen throughout the soak.
- [ ] **Live:** start the service first. On a workload shift automatically propose, screen, fully admit, evaluate, shadow and install a new net-positive realization through a preauthorized F4 handoff. Preserve obligations, deny a stale grant and demonstrate safe refusal, pause, recovery and manual pinning. Report actual payback within the declared horizon. **R2.**

### AU-X5 · Qualify recursive improvement offline

**Depends on:** AU-L6, AU-P8. **Owners:** independent continuation evaluator and isolated experiment operator; no service integration.

- [ ] Freeze the qualified M0, matched continuation arms, library, objective, horizon and budgets before unsealing a fresh panel. Disable production profiling, fleet coordination and live activation. Audit the search, representation and knowledge contributions separately. No precomputed successor or human patch after start.
- [ ] **Live:** run the actual M0 → M1 → M2 lineage under the supervisor, use the successor to discover a new tool or strategy, and trace it through independently admitted results at both installations. Require the scaling, transfer and net-compounding tests below. Reject a replay passed off as discovery and a lineage with uncharged training. No credit for changing search syntax alone. **R3.**

### AU-Y4 · Combine the three capabilities on the released foundation

**Depends on:** AU-X6, AU-Y1, AU-Y2, AU-X5, AU-L4, AU-P0, AU-P9. **Owners:** improvement release steward, independent operator and evaluation owner with O/S/M/L.

- [ ] Bind the three independent reports to the exact F5 handoff. Compare artifact, trusted input, supervisor, workload, policy and host digests. Requalify affected dependencies. Freeze a fresh transfer panel, qualified initial tools, baseline application and signed budget, objective and standing grant. Run the following service, recursion and replication steps as **one causal run** with no precomputed winners or manual intervention. Separate passes do not substitute for integration.
- [ ] **Service:** start serving before mining. Shift demand. Within the envelope, profile, screen, fully admit, check compatibility and residuals, independently evaluate, shadow and install a strict improvement through F4. Reject behavior changes, forbidden disclosure, incompatible fast candidates, uncovered rollback and unauthorized promotion. Preserve payment and lease obligations. Pause, interrupt and resume without resetting spend, duplicating effects or publishing twice.
- [ ] **Recursion:** generate and actually run both successors under independent switch decisions. Trace the new search procedure to a compiler or proof improvement and a newly distilled abstraction used on another unseen contract. Exercise the L4 tools and connect every claimed saving to actual calls, proof nodes and matched controls. Repeat the continuation and transfer comparisons on this fresh run. Retain the R3 economic bar after charging integration costs.
- [ ] **Replication:** transfer the discovery to an independent installation with its own inputs and policy. Require local verification, a new admission and a covered live handoff for one eligible consumer. Keep another pinned. Publish permitted lineage, full scorecard including failures and separate improvement manifest.
- [ ] **Live:** on a clean installation with no Hub, replay selected proposals through independent admission, restore the last authorized generation with current spend and turn mining off without disturbing service. Verify the installed CLI outside Git, prior negative cases and continued F5 compatibility. Reject mismatched epochs and stale campaign evidence. **R4.**

## Measurement and failure policy

Treat these as proposed release criteria. Pin accounting and ceilings at F0. Freeze exact fixtures, clocks, environments, owners, methods and supported configurations before exposing each campaign to producers. Retain all stricter G4 requirements. Missing hardware, isolation, proof, or test infrastructure is blocked evidence. A timeout does not establish impossibility; an unrelated build failure does not satisfy a negative test.

### Shared evidence rules and foundation matrix

- **Reproducibility:** exact Git and toolchain digests, pinned engine/CPU allocation, cache state, artifact and input digests, suite commands, expected outcome, observed counters, raw samples, failure disposition and reviewer verdict. Record all attempts. Do not retain secret state or private replay payloads in the audit log.
- **Correctness:** check intended failures at source, admission, installation, activation, interaction and recovery boundaries separately. Zero unexplained oracle disagreements, lost required effects, stale writers, unauthorized releases or mock substitutions. Require positive execution counts per artifact, not a suite-wide total. Preserve the G4 corpus rows for source, non-vacuity, realizability, concrete receipt and actual-host execution separately.
- **Performance:** at least five cold runs, ten warmed runs and 1,000 measured events after warm-up for p99. Compare to G4 and immediate parent on the same host and workload. Retain the 10 GiB guarded full-suite ceiling at three jobs and G4 scale/copy/parallelism gates. Investigate repeatable >10% cold build/admission/DST or >5% unchanged steady-state regressions. Block unexplained regressions; record explicit budget decisions before acceptance. Do not turn proof cost into hidden per-request work.

| Experiment | Required observation and gate |
|---|---|
| Graph validation | Chains and diamonds at 16, 256 and 4,096 nodes and above the configured cap. Visit each reachable node once per snapshot and each edge a bounded number of times. Report decoded bytes, memory, cold/warm time, cache misses and early refusal. No uncontrolled recursive expansion. |
| Evidence reuse | Direct vs IR, source format edit, budget-only edit, prooflib head change and target-only change. Count newly elaborated and checked nodes. No functional proof regeneration for the unchanged 80-step example; require fresh checks on changed obligations. |
| Cut and recovery | All 12 seats pairs plus worker, lease, secret and probabilistic cases. At least 1,000 seeded ticks per target and a mixed run, every deterministic interruption boundary, and 100 successive authorized switches under load. Report pause, drain, recovery, replay work, rejected attempts, pending obligations and maximum service gap against the declared progress bound. |
| Interaction isolation | Normal, full, frozen and terminated sidecars. Report queue bounds, public bytes, drops, receipt IDs, dispatches and p99 primary latency. No synchronous sample/shadow dependency. Use the same durable workload and include storage costs. |
| Host execution | Retain G4 scalar/SIMD × serial/multicore, private/shared and disjoint/hot-owner checks. Require actual vector-path execution, CPU overlap, one frozen backing where claimed, and verified closure after migration; a worker flag or parallel proof jobs do not count. |
| Search interference (R2 and R4 only) | Identical service with search off, capped, saturated, cancelled and restarted. Measure serving latency, proof throughput, aggregate CPU/memory, queue depth, cancellations, held-out isolation and performance benefit. No miner-granted authority or hidden workload change. |

### Generation dashboard

**Question:** given the same machine, total budget and new tasks, what can today's toolchain accomplish that an earlier one could not? P0 owns a versioned, rebuildable internal report. Plot each metric separately by generation, family, difficulty and target, with sample sizes, uncertainty, losses, exclusions, timeouts and coverage. Never combine them into a score or use the report as activation authority.

| Measure | Definition and evidence |
|---|---|
| Synthesis productivity | Distinct fresh verified solves per allocated compute-hour, including failures. Separate target and resource classes; no implicit CPU/GPU conversion. |
| Cost per new behavior | Total campaign cost per distinct previously unsolved `BehaviorId` admitted and executed. Count multiple targets once. Show actual spend and units. |
| Time to first admission | From task release, including queue, generation and checking. Report median, completion fraction and censored timeouts; mark an unreached median. |
| Marginal verification cost | Additional checking, validation and storage per extra instance at fixed coverage, with cold setup separate. |
| Cross-contract proof reuse | Fraction of solved behaviors consuming an unchanged proof node established for another behavior, excluding common bootstrap and default imports. |
| Novel abstractions reused | Distinct new checked abstractions invoked by a different held-out behavior; report consumer count and measured benefit separately. |
| Mining return | Realized savings less incremental costs during the declared horizon per mining compute-hour. Separate projections and break-even estimates. |
| Successor improvement | Paired change versus the qualified incumbent at equal resources, before and after charging discovery. |
| Transfer | Gains, losses, coverage and inconclusive cases on withheld families and independent installations, not only winning consumers. |
| Trusted complexity | Per-tier ledger deltas, ceilings and overruns at the same revision, never offset by performance wins. |

Pin producer, tool and library digests, benchmark generator/version, task manifest, evaluation epoch, resource units, host class, cache state and comparator. Preserve historical benchmark versions and reproducible tool builds. Compare each major generation to its parent. At least quarterly rerun a historical baseline and the current version on the **same fresh** panel and allocation, including a six-month-old baseline once available. Run old code only under current isolation; old receipts do not authorize installation. Check comparable outputs against the same obligations and gate. Separate historical reproduction from new qualification. Label incompatible semantics, unavailable builds and undefined rates; never splice incomparable series. Use retired public panels for regression, not fresh blind evidence.

### Long-running discovery comparison

Use P0's existing measures to connect P1–P3, P8–P9 and any available EXP-10/11 results. This is a scheduled experiment, not an R4 prerequisite. Before starting, fix a horizon, resource ceilings, independent evaluation windows and a no-human-strategy-edit interval. Compare a frozen producer, continued search with retained knowledge, and a lineage permitted to change its search, vocabulary, feedback and retention policy. Track actual use of each change. A human strategy edit starts a new series; safety stops remain available throughout.

Report performance against **total compute**, **elapsed time** and **worker count** separately. Vary workers at fixed aggregate spend to isolate parallel efficiency. At matched checkpoints, reset knowledge or remove a learned mechanism to measure its contribution. Include flat periods, regressions, interventions and failed generations. An improvement at one budget is not evidence of indefinite scaling. Feed successful proposals back through the ordinary independent checks, not directly into deployment.

### Capacity and evaluation cadence

**Budget wall time as well as compute.** At F0 use G4 calibration jobs to estimate per-cell timing and guarded memory on `wrela-dev-heavy`; refine forecasts with pilots before booking a campaign. Publish a numeric deadline, authorized worker count, total CPU/GPU hours, external spend, retry reserve and quiet-host reservation for each campaign. Before launch enumerate every cell, seed, target, repeat, negative and fork. Estimate elapsed time from the longest serial chain plus batched work at the **available** concurrency, including setup, checking, queueing and recovery. Compare forecast to actuals after each run.

For sizing, the scaling panel alone has at least 45 runs (3 arms × 3 budgets × 5 seeds); blind synthesis has at least 90 positive task-arm pairs before targets and negatives. Three 12-task transfer panels with three frozen generations require at least 108 task-generation runs, before repeated seeds, training and the continuation forks. The 24-hour soak is indivisible. If the plan exceeds the booked ceiling, provision authorized equivalent guarded workers under the same isolation and accounting rules or mark the gate blocked. Never shrink a sealed panel, parallelize conflicting measurements or waive a gate to fit a VM.

| Cadence | Required work |
|---|---|
| Each relevant PR | Normal repository gates, real affected pillars, deterministic regression subset, small rejection and replay cases, complexity delta. No full learning campaign. |
| Scheduled | Public calibration, scaling and economic diagnostics, graph stress and long-running generation experiments. Publish negative curves as well as wins. |
| Candidate milestones | Independent sealed S3, L6, X5 and Y4 evaluations, matched controls, precommitted resource limits. Retire exposed panels; fresh seeds for a new candidate. |
| Integrated qualification | One Y2 production soak per unchanged qualified substrate, not one at M6 and another at X5. X5 is offline. Y4 exercises live handoffs with recursion enabled, checks the complete evidence set and repeats affected work. |

Every gate runs its deterministic suites on its own SHA. For long campaigns bind the producing SHA **and** a reproducible inventory of all inputs that can affect the result: executable and trusted closures, worker and scheduler versions, workload, hardware class, limits, controller, objectives, evaluator, dependencies, host and activation settings. Accept an earlier campaign only with demonstrated equality of relevant inputs and explicit attribution, never by branch name. A changed runtime, active search load outside the qualified envelope, weaker isolation or uncertain impact requires a new soak. Use isolated stores and charge each arm equally for discovery, training, inference and offloaded work. Keep PR and scheduled throughput separate from release claims.

### Blind synthesis matrix

- Use **at least 30 fresh satisfiable contracts**, ten per family: selection with ties, stable sequence transformations, and bounded state machines. Include unseen structures or clause combinations as well as parameter changes. Add at least six separate negative or unsupported cases, including a refutable requirement. Pin two-target expectations, deterministic seeds, per-job time/CPU/memory and proof-attempt budgets before unsealing. Keep assisted and unassisted runs separate.
- Evaluate the same tasks on G4, the new producer without new distilled artifacts, and the full producer. Use separate clean stores, pinned allowed libraries, matched resources, no cross-arm leakage and an evaluator independent of the generator. A solve requires certified authored source, exact six-kernel admission, and execution on the named target. A two-target solve requires both. Never count lookup of an existing exact answer as synthesis.
- Publish solved/attempted per family and target, time to first admission, proof effort, unchanged theorem digests, intervention count, edit recovery time, time to first eligible improvement, and costs including failures. Report uncertainty, censored timeouts, exclusions and every unresolved row. Repeat with fresh sealed seeds for subsequent releases.
- **Synthesis floor at R1:** at least one blind unassisted two-target solve per family, one new behavior reusing a checked component from another, and one strict verified implementation improvement. The covered live handoff belongs to R2, not this synthesis gate. Require at least one paired gain in solve count or measured proof work at equal coverage over the baseline without weakening any claim. Publish losses too. This is a floor for a real pipeline, not a claim of general automation or a statistically established product-wide speedup.

### Mining soak and recursive transfer matrix

At F0 set campaign ceilings. Commit the limits, workloads, thresholds and partitions for each experiment before tuning. The soak and drift rows qualify R2; recursive lineage, scaling, transfer and economics qualify R3. Run the candidate machinery inside the **same aggregate allocation** as the incumbent. A larger cluster, a warm answer cache, or extra retries are not evidence of better search. Reserve independent test capacity for the following experiments.

| Experiment | Minimum acceptance evidence |
|---|---|
| Live mining soak | At least 24 continuous wall-clock hours on a qualified host, three workload regimes, a declared fixed share, a disabled control, an idle-only comparison, and at least one saturation and recovery cycle. Record each quota window, service p99, stop latency, restarts, effective search work and every cost category. Require no unaccounted overrun outside declared enforcement granularity, no missed safety action and compliance with the foreground budget. A compressed trace is a regression aid, not the soak. |
| Safety under drift | Include rare legal inputs, a stale profile, the loss of a worker and a workload where the best action is **not** to promote. Require independent confirmation and a minimum dwell rule before another switch. Demonstrate no oscillation on noise and no application dependency on miner availability. |
| Recursive lineage | Replay generation parents, proposal and execution digests, incumbent evidence and actual job assignments. Demonstrate two consecutive machine-generated structural improvements without human patches, at least one change to the procedure that searches over successors, and no control-policy drift. If the optional proof-only policy is advertised, additionally verify its bounded theorem against all small oracle states. Record whether each gain is measured or proved, and whether observed offline or in production. |
| Compute scaling | Run a frozen producer, successor with the original library, and successor with additional checked knowledge at 1×, 2× and 4× a fixed search allowance, at least five matched seeds per cell. Vary total search time or credits, never the foreground cap. Compare new admissions, useful discoveries per compute unit, total cost per solution and time to first eligible gain. Include training, prior-generation costs and failed work, separately reporting amortization assumptions. Publish flat and negative curves. |
| Independent transfer | For each L6, X5 and Y4 panel use at least 12 new contracts across three families, including an unseen composition. Keep search, promotion and final test panels disjoint. Run all three frozen generations from matched stores, with equal total budgets and equivalent hardware. Demonstrate a strict net gain in at least two distinct behaviors across two families, one on the independent installation, without reducing required coverage. Report the entire panel, not only wins. |
| Economics and attribution | Compare with the incumbent allowed to continue searching under the same horizon. Re-run with the successor disabled and with new proof knowledge withheld. Show which tool actually generated the result. Require a positive aggregate gain on the preregistered transfer objective after charging search, verification and transition costs. Report raw cost and uncertainty; an inconclusive result is not promotion evidence. |

### Baseline integrity and compounding

**Qualify M0 before seeing final tasks.** An evaluator independent of the miner runs a public tournament and then a separate sealed qualification against the strongest available frozen S2 producer, other nonrecursive producers and any deployed incumbent. If no production miner exists, record that fact and retain the strongest offline incumbent. Requalify against any stronger deployed baseline at R4. Pin the scoring function, task weights, hardware, library, thresholds, mandatory families and coverage. M0 must match or beat the best eligible baseline at equal budget without losing required coverage. Use the winner as seed if necessary; if it cannot be exposed for self-search, qualify an editable peer or report blocked. Never disable a useful feature just for the baseline. Publish all contenders and preserve the original champion as a control.

**Separate the claims.** Mechanical succession means changed code actually ran. Productive succession means better results on paired unseen tasks. Economic compounding means the lineage outperformed the alternatives after paying for its own discovery. Report tool speedups at fixed search decisions separately from changes in the decisions themselves. Require an algorithmic change to the successor search for R3. Do not call two recompilations recursive learning.

On matched fresh tasks compare fixed search, fixed search with additional checked knowledge, one rewrite, recursive search without new library knowledge, and recursive search with the same knowledge. For offline R3, the knowledge arms may use a frozen independently prepared library increment, charging its construction cost; this tests reuse, not autonomous distillation. R4 must repeat with actual O3 discoveries and include their full cost. Include the strongest frozen alternatives and an executing incumbent allowed to continue its usual search and updates in the same environment as the candidate. Give each arm the same resources and initial information; a separate more-compute curve measures scaling, not an equal-cost win. Withhold each new tool or lemma in turn to identify the source of transfer. Report coverage, tail losses, cost per admission, total net utility and uncertainty for **all** arms. Keep the strongest alternative even when a different one wins after unsealing.

**Test for compounding, not just a successful final generation.** From the same initial resources, fork (a) M0 continuing application search, (b) M0 allowed to develop M1 and then freezing the search procedure, and (c) the full M0 → M1 → M2 loop. Let every arm keep using its remaining budget for useful work. Separately replay the fixed generations on paired fresh tasks with the same starting library and seeds. Require a strict improvement at each step on the preregistered search metric (for example, cost to first qualifying admission at equal coverage). Require the full loop to beat both truncated arms, the strongest frozen control, knowledge-only improvement and the live continuation on net downstream utility within the preregistered horizon. Compare recursive arms with and without the added knowledge; do not assume their combination wins. Show actual costs to obtain M1 and M2, break-even workload and time, sensitivity to service lifetime, realized versus projected savings and uncertainty; a win only after assuming unlimited future reuse fails. Neither truncated arm substitutes for the unrestricted continuation in a formal switch proof.

The 1×/2×/4× matrix is a controlled experiment, not three draws from the production service's quota. Use a separate calibration set for scaling. For empirical promotions pin the primary metric, signed minimum effect, confidence rule, maximum looks and regression limits before search. Use independent paired confirmation with a predeclared family-wise false-promotion budget (at most 5% per evaluation campaign); no repeated tuning on a failed panel. Publish no-gain, inconclusive and rollback outcomes. Passing R3 establishes a bounded instance of recursive improvement, not universal convergence.

## Handoff and explicit boundaries

Publish two independently consumable, versioned, machine-readable manifests. Each pins its SHA, input digests, tested commands, exact support matrix, limitations, operator instructions and explicit diagnostics for unsupported combinations.

- **F5 · Foundation (AU-X6):** trusted inputs, complexity ledger, bootstrap and target closures, language and evidence versions, canonical vectors, supported proof/import routes, installation and runtime identities, interaction and live-cut matrices, external premises, CLI/JSON examples, limits and clean-store recovery. Include a tutorial tracing a refund to activation, proof, handoff and buyer assumption. Include the offline export and proposal specification, a direct-submission example and the producer-independence test vectors. Give Hub and backends fixtures for a valid portable closure, missing premise, stale identity, incompatible plan and mandatory local re-admission. No miner, transcript or Hub account required.
- **R4 · Autonomous improvement (AU-Y4):** reference the exact F5 manifest; add tool and miner lineage with evidence modes, permitted replay material, independent evaluation and objective epochs, budgets, synthesis/transfer/soak/scaling results, failed arms, representation and self-hosting reports and the generation dashboard snapshot. Include runbooks for disabling mining, recovering a pinned generation against current spend and tracing a discovery through an independent consumer rebuild. Do not expose private transcripts or sealed panels.

**Downstream compatibility:** this is a successor to G4, not a silent rewrite of the G4 handoff. Consumers pinned to G4 must either remain on that release or explicitly negotiate the new versions and requalify. Do not alter an existing freeze baseline or claim a compatible import without evidence. Nothing in this plan implements Hub or authorizes a release freeze.

### Expansion carryovers

These are opportunities to reduce migration work if expansion is still open, not new prerequisites imposed on already-landed PRs. AU-00 records what actually shipped. The named owner closes any gap.

| Expansion seam | Preserve if available; otherwise deliver here | Follow-on owner |
|---|---|---|
| PX-11 | Extensible refinement laws rather than only a sequential evaluator | R1–R3 |
| PX-20 | No new concrete machine facts in generic interfaces | T1–T2, X1 |
| PX-21 | Structural realization identity and independently addressable evidence | E1–E3, X2 |
| PX-27 | Explicit cut, outstanding obligations and directional transfer | H1–H5, X4 |
| PX-30 | Durable outbox as one interaction profile | I1–I4, X3 |
| PX-40/41 | Identifiable external conditions, providers and residual trust | A1–A3, X3 |

### What neither release claims

- Native ARM64/x86-64, general shared mutation, a new accelerator backend, production distributed consensus, full UI, WrelaStore, WrelaOS, WrelaHV and silicon each require their own model, implementation and live evidence. The register, public frame, journal and device protocol are bounded witnesses of interfaces, not those products.
- Physical extraction of RV64 and an alternate independent bootstrap are separate decisions. No claim of RV64-free installation or precise invalidation beyond the authenticated hash boundary.
- R3 demonstrates bounded recursive self-improvement. It does not establish a globally optimal self-rewrite, indefinite compounding, guaranteed savings on every contract or permission to rewrite the trust basis.
- No universal compiler, arbitrary unbounded program synthesis, global timing proof for a JIT, physical device conformance, or proof that a contract captures human intent. A declared open premise stays open.
- No architecture is complete merely because its types exist. The foundation is complete when an independent extension can use the published rules, prove its own claims, explain its remaining assumptions, and take over a running history without expanding the trusted core for everyone else.
