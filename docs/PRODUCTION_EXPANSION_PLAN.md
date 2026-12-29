# Production expansion: declarative contracts, verified refinement, and WebAssembly

**Decision:** Retain RV64 as the reference. WebAssembly is the **only new ISA**, with two required integer profiles: `wasm_int_v1` and `wasm_simd128`. Ship **multicore execution** for independent requests, independent state partitions and a single partitionable computation. Keep private instances as the portable default. **Level 3 is required on a supported self-hosted Wasm runner:** workers read one immutable input snapshot and own disjoint writable regions. This is a checked memory contract, not another ISA or a user programming model. SIMD works within an instruction; multicore runs tasks across CPUs. AArch64, x86-64 and Level 4 (general shared mutation, guest atomics and thread management) remain out of scope. Start after `docs/TCB_SEPARATION_PLAN.md` Waves 1–6 and the final layout have landed on `main`; PR-5B's RV64IM `wrela_roundtrip.bin` swap is dropped in favor of keeping an audited, zero-dependency `#![forbid(unsafe_code)]` Rust canonical round-trip checker (`tcb/wrela-admit/src/lex_roundtrip.rs`) hashed into `core_kernel_id` and differentially verified against `WrelaCore.Grammar` (`WrelaCI.Roundtrip`).

**Status:** Proposed work, not verified results. All checkboxes are open. Paths are relative to the post-separation repository unless labeled historical. Code blocks showing new Wrela syntax are design examples, not claims about the current parser. This revision supersedes the 16-PR `EXP-*` schedule. The migration table at the end accounts for every original PR.

**How to use this document:** Read the [release gates](#release-gates) for scope. Contracts A–D define the obligations that PRs must preserve. The [delivery plan](#delivery-plan-and-dependency-graph) assigns 28 work packages, their dependencies and live tests. The [measurement policy](#measurement-and-failure-policy) and [deferrals](#independent-tracks-and-explicit-deferrals) distinguish requirements from experiments. The [revision ledger](#revision-ledger) maps the previous plan to this one.

## What should be possible at the end?

A customer writes a seat allocator in terms of available seats, not bitsets. Two authors build different representations. Both prove the same contract. One shared algorithm proof lowers to both RV64 and Wasm. An operator can replace one verified binary with another across targets, recover the same committed logical state, and continue processing requests under the same contract. No customer edits to the behavior, no shared compiler in the trusted base, no lost effects.

**Test for every language feature:** If two radically different implementations satisfy the user's intent, does this specification unnecessarily exclude one? If yes, move the restriction to an implementation, proof, or deployment policy. Conversely, do not remove a restriction the customer actually observes, such as tie-breaking, rejection, order, confidentiality, or a response deadline.

### Release gates

| Gate | Must demonstrate | Not sufficient |
|---|---|---|
| G0 · Contract baseline | Freeze obligations, migration inventory, wire examples, runner feasibility and measurement protocol. | Disjoint write paths or a type-constructor count. |
| G1 · Meaning on RV64 | A source-bound declarative language, independently checked elaboration, explicit corpus outcomes, and RV64 admissions preserving existing guarantees. | A parser accepting source, or a proof for a narrower spec. |
| G2 · Portability | Two representations, two targets, one behavior; at least one unchanged shared algorithm proof; six-kernel receipts, real dispatch, replay, checkpoint replacement in both directions. | Handwritten per-target proofs of different specifications or matching sample outputs. |
| G3 · Scale, time and parallel execution | Incremental state, large values, time, broader families, SIMD, real multicore overlap and a Level 3 request with one shared input and exclusive outputs. | A worker-count flag, a private input replica per worker, or disjoint outputs without a proof of all accesses. |
| G4 · Production handoff | Worker and lease reference services, clean full CI, compatibility and migration evidence, published support matrix. | Standalone Lean examples or a claim that every valid spec has a binary. |

**Stop at G2 if the abstraction fails.** Fix the boundary rather than multiplying backends. G2 is a usable portability milestone; G4 is the production handoff to Hub. Independent R&D below does not gate either. A new target after G4 needs a demonstrated user or deployment need and a concrete benchmark against this baseline.

### Why Wasm first?

Wasm has structured control flow, a stack and locals, validated modules, and linear memory. RV64 has registers, instruction addresses, and a different execution and packaging model. If an algorithm proof survives that difference, we learn more about the abstraction than from another similar register machine. Wasm also serves the intended Hub edge deployment. The tradeoff is explicit: this does **not** deliver native host speed, hardware timing assurance, direct Apple/Pi execution, or a verified JIT.

Earlier probes on `wrela-dev-heavy` reported `wat2wasm 1.0.34`, `wasmtime 52.0.0`, the W3C `wasm 3.0.0` reference interpreter, and Node `v22.24.0`. They demonstrated sample arithmetic and SIMD, not this ABI, the sandbox, or a Cloudflare deployment. Re-probe and pin the actual versions at G0. A browser or Workers claim requires testing that host, not extrapolating from Node.

## Execution policy and trust boundaries

Follow the active `AGENTS.md`, including Greenfield TCB mode until the operator changes it. One independent adversarial review round per PR against the code-ready SHA, then fixes and automated re-verification; no human review pauses or repeated audit loops. Review both correctness/boundaries and non-vacuous completion of the live, unit, and performance criteria. Restore the repository's high-scrutiny triggers if greenfield mode ends.

- **Tier 0A:** `lean/core/WrelaCore/`, `tcb/wrela-admit/`, frozen `wrela/` contract and other manifest inputs. Define what is proved; the untrusted elaborator, IR, and solver never choose the final obligation. No Tier 0 dependency on runtime, public tooling, or repo scripts.
- **Tier 0B:** `lean/targets/WrelaTargets/` for Wasm and domain semantics, with per-receipt transitive `target_cone_id`. Nothing in `WrelaCore` imports targets or CI. Keep the existing RV64 reference where the separation plan puts it. No duplicate decoders.
- **Tier 1:** `runtime/wrela-serve-core/` verifies installed receipts, executes only verified artifacts, isolates secrets, applies capability checks and enforces durability. `runtime_id` is distinct from proof identity. No synchronous telemetry/shadow dependency.
- **Tier 2A:** `tooling/`, official `stdlib/` sources, examples, public documentation. Stable CLI/JSON, diagnostics and exit codes; no assumed Git checkout, hardcoded repo paths or internal-script dependencies. **Tier 2B:** `scripts/`, `verify.sh`, `lean/ci/`, `.audit/`. Never ship these as public dependencies.
- **Tier 3:** `cas_seed/`, untrusted proof authors, compilers, drafts and tests. Untrusted Lean, proof libraries and executables run only inside `bwrap` with a live seccomp filter installed from a safe Rust FD. Stage temporary work under `.scratch/` and clean it on exit. Never write host files to formerly untrusted writable directories. No drafts, raw submissions or telemetry in `.cas/`. Keep runtime data outside it.
- **Hard rules:** zero `sorry`, custom axioms, `native_decide`, `bv_decide`, `unsafe`, `partial`, `implemented_by` or IEEE floats in trusted Lean; only `propext`, `Quot.sound`, `Classical.choice` permitted. Tier 0/1 Rust: `#![forbid(unsafe_code)]`, no third-party crates or `build.rs`. Resolve admission adjacent to the canonical current executable, never via PATH, and spawn with a cleared environment. Verify HMAC-authenticated content manifests outside `.lake/`, never mtimes. Never omit trusted code from an identity to make an isolation check pass.
- **Evidence:** Every new security or semantic rule ships with a concrete negative fixture rejected at its actual boundary. Use live gates, no mocks. A six-kernel proof establishes exactly its checked theorem; DST, differential tests, solver output, performance samples and provider assumptions are different evidence. No unverified `[PROVED]` labels.
- **Readability:** use `cargo fmt --check` and structural boundary enforcement. Replace remaining LOC failure thresholds with informational formatted LOC, audited definition counts and dependency changes. Do not autoformat during a read-only check, weaken a boundary check, or reward line packing.
- **Proof scalability & anti-grind rules (lessons from PR-5B):**
  - **Pre-proof budget gate:** Before writing proof lines for any verified binary or lowering, run a fast check on the unproved candidate verifying code-size headroom (`<= 50%` of the layout ceiling, never 99%+), worst-case heap/stack/fuel on adversarial max-size inputs, and per-module `.export` size (avoid heavy `omega`/typeclass chains early; fail fast if a single module adds `> 20 MiB` to `.export`).
  - **Witness checking & proof-producing translation:** Never hand-prove `> ~20` compiled functions for a generated checker or lowering. Keep trusted checkers small by verifying explicit, linearly checkable derivation witnesses from the untrusted frontend, authoring small checkers directly in a certified combinator DSL, or making any `Lean -> IR` translator genuinely proof-producing before scaling.
  - **Hard stop-and-split rule:** Split heavyweight packages (`PX-13`, `PX-15`, `PX-22`, `PX-23`, `PX-25`, `PX-34`, `PX-37`) into 2–4 small, independently mergeable PRs (e.g. spec + differential oracle → generic compiler/combinator lib → witness proofs + negative gates). If any single PR starts requiring `> ~20` hand-written function proofs or stalls past ~2 hours without closing a sub-milestone, stop and simplify/redesign rather than accumulating megabytes of manual Lean.

### How to run each PR

All builds, tests, Lean elaborations, admissions, differential oracles, benchmarks and verification suites run remotely on `wrela-aws-heavy` via `wrela-gcp-exec --name px-<id> -- ...` under `scripts/run_guarded.sh`. Local work is Git, edits, reads and lightweight boundary checks only. Refresh the warm remote base cache (`~/wrela-v3-base`) at each integration barrier. If preempted, restore the VM and SSH configuration using the established operator workflow; do not silently run heavy jobs locally. Record the base SHA, code-ready SHA, VM, toolchain/engine versions, cache state and command for reproducibility.

Run these on the remote checkout; wrap heavy commands individually. `--suite` names assume the separation plan's Wave 6 CLI. Register each new suite in its owning PR, not at the end. Until the new suite exists, run the relevant existing one. Replace the placeholder below with an actual suite name.

```sh
cargo fmt --check
bash scripts/run_guarded.sh cargo clippy --workspace --all-targets -- -D warnings
bash scripts/run_guarded.sh cargo test --workspace
bash scripts/run_guarded.sh lake build WrelaCore WrelaTargets WrelaCI
python3 scripts/check_tcb_boundaries.py --strict
python3 scripts/check_tcb_boundaries.py --self-test
bash scripts/run_guarded.sh ./verify.sh --suite <affected-suite> --jobs auto
```

For Tier 0/1 changes run the real affected pillar(s) as well, including existing regressions. Check `#print axioms` on touched constitutional, target and composed theorems, not just an aggregate theorem. At every gate run a clean `./verify.sh --suite all --jobs auto` under the guard. Re-admit affected artifacts after identity changes; stale successes do not count. Record results and failures append-only in `.audit/production-expansion.tsv`. No checkmark without the evidence for that exact commit.

## Design contract A — what the user can say

### One meaning, several presentations

Use a small semantic model of typed values, relations, and observations. Do not optimize for ten constructors: the previous list already had eleven with `quote`. Audit independent semantic rules and their proof obligations. Keep useful pure `let`, conditional expressions and exhaustive pattern matching; remove imperative statement execution from the new trusted specification path, not from compiler internals.

- **`transition`:** initial-state predicate, input domain, acceptance rule, `Step(s, input, s', reply, effects)`, invariants, external contracts, recovery, and optional trace, two-run and distributional obligations. A pure function has unit state and no effects. A stream additionally requires productivity; a protocol has role and phase constraints. A CRN needs explicit reaction and scheduling semantics, not just a renamed transition.
- **`birel`:** one relation, forward and inverse domains, canonicality, clean bounded rejection outside each domain, and the declared round trips on the actual implementations. Do not force a lossy normalization into a bijection.
- **`compose`:** linked contracts with typed event routing, a global invariant, visible and hidden events, and explicit failure semantics. Preserve bounded deterministic routing, ordered visible effects and atomic rollback for existing synchronous composition. Async delivery is a different contract.

Pure, machine, protocol, stream, codec and composition syntax can remain friendly. Provide a normative desugaring table and preservation proofs. Do not force authors to write generic relations by hand.

### State, frames and resources

```wrela
machine seats {
  type Seat = U64 where self < 64
  state durable taken : Set<Seat> = {}

  on reserve() -> Result<Seat, Full> {
    let free = All<Seat> - taken
    accept iff free != {}
    changes only taken
    ensure result == min(free)
    ensure taken' == taken union {result}
  }
}
```

Here `result` denotes the success payload; success clauses apply only when acceptance holds. The sole rejection reason is `Full`. The empty-set minimum is never evaluated. Exactly the least free seat is observable; bitsets, scans, trees and allocation policy are not. Expose the rationale for any mandatory tie break. A specification permitting any free seat is a different behavior.

1. **Domain is not acceptance.** State what constitutes a well-formed input, what is promised by the environment, and when a well-formed request must succeed or reject. `accept iff` is two-sided. A failed predicate evaluation, overflow, exhaustion, malformed ABI or execution trap is not a valid business rejection. Prove totality on the declared domain and reachable success/rejection witnesses where applicable; a single success never licenses rejecting all other valid calls.
2. **Frames are closed by default.** Everything outside `changes only` is unchanged. Every allowed change needs a constraint or explicit permitted choice. Require exact declared effect sequence, empty by default; rejection preserves state and ownership and emits nothing. Preserve current defaults for deterministic total execution, overflow protection, atomicity, exact effect order, non-vacuity, replacement and durable acknowledgments. A selected implementation must still respect deterministic replay given the same permitted external inputs.
3. **Conservation is relational.** `conserve sum(balance.values)` expands to equality before and after every covered action, with exact mathematical sums, not modular equality. For a transfer, frame only the source and destination, require distinct valid accounts, sufficient funds and representable results, and specify both balance deltas. State authorized mint/burn events separately. Also derive `unique`, `preserves`, `nondecreasing` and `nonincreasing`. Replace the tautology `sum(bal) == sum(bal)` in the historical ledger with a versioned, non-vacuous contract and reachable funded examples.
4. **Ownership is not mention count.** Logical inspection of a handle does not transfer it. Prove a disjoint resource-identity balance: before + linear arguments + authorized creation = after + linear returns + transfers + authorized destruction. Prohibit aliasing, duplication, loss, forged identity or reuse across epochs. Rejection restores input ownership. Cover nested sums, collections, match arms, routing, crash and recovery. Keep a fast frontend checker; the semantic obligation remains mandatory.
5. **Release is a policy, not a statement.** Declare named projections of authorized accepted transitions, including the event and audience. For the auction, only the winner on a successful close may be released. Prove termination-sensitive two-run noninterference with equal public inputs and permitted releases, including public state, replies, effects, relevant traces, lengths, costs and recovery. No release on an earlier call or rejection.

### Abstract state, derived views, and hiding

Separate durable **logical facts**, **views** determined by facts or history, and **concrete representations**. Views carry no mutable storage requirement. Internal transitions may be hidden only under an explicit projection preserving required observations and progress. History is mathematical, not a demand to retain a log forever.

```wrela
view total(k : Key) =
  sum(e.diff for e in accepted.entries where e.key == k)
```

For `dbsp_running_sum` retain the exact ordered per-entry prefix results, including repeated keys within one chunk, not merely the final map. A summary implementation proves at initialization and after every delta that its state denotes the same view; it must also restore that view after restart. Reuse `dbsp_group_incremental_eq` and the keyed update and integrate/diff lemmas in `Core/DataAndStreams.lean`. Require a bounded realization for admission to a bounded deployment. Do not impose history scans on the request path.

### Values, finite reasoning and declarative selection

| Author writes | Meaning and required boundary |
|---|---|
| `Int`, `Rat`, `BitVec<W>`, `Bool`, `Unit`, products, sums, `Seq`, `Map` | Exact logical arithmetic versus explicit machine-width arithmetic. Require finite ranges/widths or a proved finite encoding at runtime boundaries. Normalize rational signs and denominators; reject zero denominators, noncanonical encodings and out-of-range results. Specify division, remainder, shifts, signed overflow, indexing and slice bounds explicitly. Preserve existing total arithmetic rules; never silently inherit ISA traps or wrapping. |
| `type Account = U64 where self < accounts`; `Matrix<T,R,C> = Seq<Seq<T>[C]>[R]` | Hygienic predicate refinements and dependent bounds over parameters or earlier well-scoped inputs. Prove predicate definedness and required inhabitance. Do not shrink the domain via errors. Distinguish a type constraint from a recoverable user rejection. |
| `Map<K,V>[maxCap]`, `Seq<T>[min..max]`, bounded recursive `enum` | Remove the global four-slot map limit. Require canonical equality/order for admissible keys, unique sorted keys at interchange, explicit full-map behavior and checked total encoded size. Use bounded, strictly positive data, exhaustive `match` and structurally decreasing `fold`. Canonical preorder for trees with node/depth bounds. Define total slice/concat outcomes, including overflow and invalid ranges. No arena, allocation, UTF-8 or DMA type in the core. |
| `[b for b in data where b >= threshold]`; sets, images, joins, `group by`, `distinct`, `sum`, `count` | Bounded comprehensions and relational algebra with precise sequence order, duplicate, empty, grouping-key and overflow semantics. Preserve duplicates and stable order for `bytes_filter`. Use algebraic aggregation laws in `prooflib` for parallel and incremental implementations, not mandated evaluation order. |
| `best { p : Path where connects(p,src,dst) minimize (cost(p),hops(p)) tie lexicographic }` | Bounded feasible domain, optimality, tie policy and explicit empty result (`Option` or named rejection). Also support `maximize`, `any` and uniqueness. A witness path may be existential and hidden when the public result is only distance and hop count. Bound path length or prove an equivalent finite domain. |
| `ensure feasible(result) && cost(result) <= 11/10 * optimum` | An approximation guarantee is behavior, with a defined nonempty, nonnegative minimization domain here. `deploy optimize` selects a cheaper implementation of that same guarantee. Neither silently changes the other. |
| `linear`, `secret`, `Dist<T>`, stratified `Spec<L>` | Preserve distinct resource, information-flow, probability and reflection obligations. Quotation excludes deployment details; enforce strictly lower-level satisfaction checks. No general runtime closures. |

Use the smallest trusted basis that supports these meanings. For reusable templates, allow compile-time type and constant arguments, not executable code supplied as a type constraint. Elaborate `Bytes`, `Set`, `Bag`, `Option`, `Result`, `Fixed`, error intervals, codecs and collection vocabulary when the expansion is certified. Surface binders are not runtime callbacks. A higher-level form gets a core rule only when a smaller checked expansion is inadequate.

### Generalize reachability, not the number of built-ins

```wrela
least relation path(a : Node, b : Node) {
  edge(a,b) or exists m : Node: path(a,m) && edge(m,b)
}
```

Use least fixed points of monotone operators on **finite** relation domains. Start with syntactically positive recursive occurrences, no recursion through negation, antitone tests or unproved aggregates. Prove monotonicity, closure, leastness and a bound on strict growth by the number of possible facts. This is a semantic bound, not a request to enumerate the universe or run a particular algorithm. Provide induction principles and allow efficient witness proofs. No silent cutoff or arbitrary evaluation fuel.

The example is nonempty transitive closure. Add identity explicitly for reflexive closure. **Cyclic input graphs are valid**; unsupported recursive definitions are not. Derive `reachable`, recursive dependency queries and inheritance rules from this basis. Start with certified elaboration to a bounded relation or a small proved operator; do not ship an opaque graph oracle.

## Design contract B — traces, assumptions, and probability

### Assume-guarantee composition

Every external port declares typed inputs, visible requests, a correlation key and environmental assumptions. An assumption may constrain an external reply conditional on a past request; it may **not** require the machine to emit the request, establish an internal invariant, guarantee the machine's own success, or discharge non-vacuity. Require admissible input witnesses and compatible continuations. Expose all remaining assumptions to users.

For each connection, prove that the supplier's guarantees discharge the consumer's assumptions under the shared event projection. Reject incompatible ports, circular arguments without a proved progress rule, and traces with no admissible environment. Hide internal events only after checking these obligations. Preserve visible ordering, duplicates, causal dependencies and durable commit boundaries. Distinguish emitting `pg_commit(tx)` from receiving evidence of durable commit. An outbox alone is not an exactly-once external service.

### Time and progress

```wrela
whenever accepted(request(id)):
  within 5 ticks response(id)

whenever acquired(key, holder, epoch):
  exclusive(key, holder, epoch) until released_or_expired(key, epoch)
```

- Specify `Always`, `Eventually`, strong/weak `Until` and bounded response on traces, not as immediate booleans. Freeze trigger identity, correlation and reuse, simultaneous events, deadline inclusivity, cancellation, ordering, terminal traces and restart semantics. Make strong versus weak until explicit in the grammar. For the example tick window, count subsequent ticks; include a response at the deadline before closing that tick. A response for another request does not count.
- Separate logical transitions, delivered ticks, an explicit external clock input, physical deadlines and instruction budgets. A customer-visible five-tick promise is behavior; a bound on how many instructions implement a chunk, a physical latency SLA, jitter and optimization preferences are deployment. Preserve the stream productivity requirement independently of its numerical budget.
- A nondecreasing clock may stall. Timed progress needs explicit assumptions on tick delivery, scheduling and clock advancement. State separately that no expired lease authorizes use and under which assumptions expiry notification is timely. Model time as a port, not a new CPU or value type.
- Distinguish process restart during one boot from host reboot or migration. Persist the last accepted sample and clock epoch atomically with the transition. Reject a regressing sample in the same epoch; do not claim that clamping proves elapsed time. On epoch change, stop granting time-based authority until an explicit proved recovery/revalidation policy runs. Do not compare unrelated monotonic clock origins.
- A proof can quantify over infinite executions. A finite DST monitor reports satisfied, violated, or pending for each obligation and separately records assumption violations. An unseen future event is not evidence of eventuality. Use bounded monitor state or prove the sufficiency of a summary for live monitoring.

### Choice is not chance

| Contract | What must be established |
|---|---|
| `choose any` / `tie any` | Each chosen result is legal. Different implementations may resolve permitted choices differently. No implied fairness or probability. A fixed implementation replays deterministically given the same complete exogenous inputs. |
| Adversarial input or fault | Safety for every permitted input, tape, retry status and fault schedule. Explicitly quantify the adversary; do not assign it a convenient distribution. |
| `sample`, `Prob(P)`, `Expected(f)` | A normalized finite distribution with exact rational weights, explicit support and independence assumptions, and proof that the implementation realizes the claimed law under that source. Also prove required safety/termination independently of probabilities. |

Use `FinDist`, `probOf` and `expectedSteps` in `Core/HyperProbReflect.lean` as starting points. The declared law belongs to behavior, the expected-step budget to deployment. Specify pairwise/run alignment of entropy for security properties. Inject bounded entropy through the host ABI and record replay inputs securely; do not add hardware RNG instructions to Wasm.

A total deterministic computation over a fixed finite tape of fair bits cannot realize exact uniform thirds. Require a compatible source or different explicit contract; never round, assume uniformity, or retry without a termination argument. `Prob(eventually(P))` over an infinite process is **not** a finite `Dist` query. Keep existing evidence scoped accurately; introduce unbounded stochastic-process semantics only in the separate domain track. Reject unsupported claims before admission rather than substituting a bounded horizon.

## Design contract C — authoring, identity and proof

### Source of truth and the two libraries

```text
authored source + pinned imports + instantiation arguments
    |  Tier 2A suggests an expansion and evidence
    |  independently checked source/elaboration correspondence
canonical behavior + deployment source
    |  Tier 0A Rust round-trip checker (hashed in core_kernel_id, diff-tested vs WrelaCore.Grammar), canonical wire/ABI binding
behavior and deployment TLVs -> exact Challenge.lean obligations
    |  six sandboxed kernels check this artifact, target and contract
admission receipt -> compatible installed candidate -> verified execution
```

**No gap disguised as a proof.** During bring-up, only explicitly supplied canonical source is authoritative. Expose `wrela expand` with deterministic canonical text, source map, import lock, instantiations and an obligation summary. The CLI must distinguish “canonical source checked” from “authored source certified”; no silent authoring-mode fallback. A user must opt into a canonical-only admission, which makes no assertion about the template. G1 requires checked correspondence for every newly supported authoring form.

Bind the authenticated authored bytes and resolved import graph to checked syntax, scope, substitution, bounds, expansion rules and exact expanded bytes. The checker independently verifies the source-side parse/derivation and emitted canonical representation; it must not take a frontend-produced AST or hash as a premise. Require hygienic, acyclic elaboration, bounded expansion and defined binders; check all behavior **and** deploy clauses. Distinguish structural certificates from semantic preservation lemmas for derived operators. Reuse the Tier 0A canonical round-trip checker and six-kernel Lean elaboration proofs; no frontend code becomes trusted merely because it is deterministic. Test an internally consistent expansion and TLV that change the authored comparison, tie, bound, import, or budget.

- **Official `stdlib`, the what:** `stdlib/`, `SpecStdlibManifest`, `.cas/heads/stdlib`. Wrela-maintained namespace only. Pin the transitive imported **semantic** digests into `BehaviorId`. Preserve raw source digests, origin, version and lock graph separately for provenance. Do not invalidate all customers on an unrelated package edit, label change or formatting change. Other users may publish their own contracts under distinct identities, never the official namespace.
- **Open `prooflib`, the how:** `ProoflibManifest`, `.cas/heads/prooflib`, `--prooflib`. Anyone can submit competing IRs, proof DAGs, lemmas, compilers and binaries. Only verified library artifacts enter CAS. Record proof dependencies and exact checked exports for provenance and reproducibility, not as behavioral requirements. A later prooflib change must not invalidate a prior receipt. Preserve any trusted target dependencies used transitively by a proof. A library may never define a substitute goal for the final constitutional theorem.
- **Migration:** the old proof library already owns `heads/stdlib`. Use distinct versioned record/manifest kinds, a locked, crash-recoverable migration and explicit legacy verification. Never reinterpret an old proof head as a curated source head. Refuse mixed, orphaned or ambiguous heads. Update install, append, recovery, verification, CLI, tests and public diagnostics, including `cas_write.rs` and comparator consumers, not just `cas/`. Remove loose sibling `vocab_*.wrela` lookup only after all imports are migrated and pinned.

### A receipt is a statement about specific bytes

| Identity | Binds | Must not silently depend on |
|---|---|---|
| `BehaviorId` | Versioned canonical behavior, constitutional defaults, logical domains, state, observations, declared external assumptions, choice/release/temporal laws, imported semantic closure | Target, memory profile, implementation, private representation, prooflib, deployment budget, comments, labels |
| `DeployId` | `BehaviorId` and normalized requested constraints: resource limits, targets, physical SLAs, host policy requirements and optimization goals | The winning binary or accidental host capabilities |
| `TargetId` | Versioned compatible execution contract: architecture, required ISA features, exact artifact format, guest ABI and encoding, memory mode and layout limits, required engine features, observation and cost-model versions | Host discovery order, marketing names or unverified file extensions |
| Admission receipt | Behavior, deployment, target and `ExecutionPlanId` identities, canonical ABI/schema identifiers, exact executable bytes and length, checked challenge/proof exports, kernel quorum, sandbox, `core_kernel_id`, `target_cone_id`, provenance, cost bounds and evidence scope | Later changes to archive rankings or library heads |
| Runtime and activation | Verified install chain and selected receipt, compatible runner/engine policy and `runtime_id`, durable schema, migration evidence, active sequence and recovery epoch | A caller-supplied architecture string or an unverified cache |

Preserve existing wire contracts where possible. A new encoding gets a new domain/version and compatibility vectors, not a silent rehash. Preserve the distinction between logical interchange semantics and physical ABI layout. Record `target_arch`, `isa_profile` and `mem_profile` as verified projections for CLI/Hub clients. Bind them at proof/admission time; an `InstallRecord` alone cannot supply them.

The current `HeadSlot::App(BehaviorId)` is not adequate as the sole winner. Maintain an indexed set of verified candidates per behavior with activation scoped to compatible deployment/target requirements. Preserve history, rollback, orphan checks and concurrent head updates. Filter by **all** support constraints before ranking. Keep comparable Pareto cells per compatibility and cost model. Host capability probes may reject, never upgrade a receipt. Fail closed if none match. A preference is not authority to switch the state or effect ABI. Expose selection, rejection reasons and pinned receipt options through public CLI/JSON.

### Refinement is the architectural spine

```text
behavioral contract
    <- abstract algorithm
        <- concrete representation and incremental updates
            <- structured WrelaIR
                <- target program
                    <- loaded artifact and external ABI
```

Each arrow means “the right side implements the left under these stated assumptions.” The decomposition is optional: direct proofs remain valid. The final gate is the same concrete theorem either way.

| Proof obligation | Required result |
|---|---|
| Initialization and simulation | An abstraction relation links initial and successive concrete/abstract states. For **every** admitted input, the implementation terminates as required and its observable outcome is permitted. It may not narrow input coverage, accept less, add effects or manufacture rejection. |
| Hiding and composition | Specify projections of replies, effect order, durable facts and relevant traces. Compose simulations by an intermediate witness; prove reflexivity/transitivity and compatible framing. Internal steps cannot mask divergence. |
| Progress and recovery | A well-founded progress argument or explicit fairness premise justifies stuttering. Prove crash cuts, restart, recovery bounds, acknowledged durability and preservation of outstanding obligations. |
| Hyperproperties | Supply a paired-run preservation theorem under approved projections. Keep termination, variable-latency operands, costs and memory/control observations. Do not compare the literal PCs of different ISAs or derive secrecy from ordinary functional simulation. |
| Probability | Prove the induced output measure matches the declared one, for example by a pushforward/coupling argument. Identical support is insufficient. |
| Cost | Compose target-specific upper bounds including conversion, guards, register allocation, scratch and framing costs. Prove budgets independently of measured throughput. |

The contract determines which obligations are mandatory. The trusted checker supplies the binding to the designated machine, artifact and ABI, never the submitter. No proof about an easier relation, a smaller input domain, or a substituted target counts. Keep `NonVacuous`, `SpecImpossible`, behavior correctness and deployment compliance as separate goals.

## Design contract D — machines, execution and scale

### A machine is more than a list of callbacks

Factor the abstraction into the following interfaces and **proved laws**, with `TargetMachine` assembling compatible instances. Prefer a single execution semantics with derived views over multiple independent evaluators.

| Component | Laws / receipt binding |
|---|---|
| `MachineSemantics` | Initial state, transition and outcomes distinguish halt, reject, fault, timeout and divergence. Prove step composition, determinism under fixed external inputs, halt consistency and progress where required. |
| `ProgramEncoding` | Validate exact raw bytes, profile and loader image. Prove canonical encoding round trips, accepted decode/validation correspondence and consistency of the executable entry point. Reject trailing or unsupported content. A decoder round trip alone does not show that the bytes executed are the ones proved. |
| `MemoryLayout` | Bound code, RAM, stack, scratch, input, output, effects, entropy and secret regions. Prove non-overlap, alignment, bounds and checked size arithmetic. Derive limits from the selected layout, not universal constants. |
| `ExternalABI` | Canonical input, reply, public/secret state, ordered effects, checkpoints, malformed-input rejection and output lengths. Prove encode/decode laws, framing, limit checks and exact projection to the contract. |
| `ObservationModel` | Erasing observations gives the same execution. Track control, actual touched ranges/lanes, variable-latency operands, relevant traps, termination and declared costs. Prove preservation for a stated observation model, not all physical side channels. |
| `ResourceModel` | Derive costs from that execution, with additive/monotone laws. Keep `CostVec` where useful but version its interpretation; a Wasm operation and RV64 instruction are not interchangeable wall-clock units. |

Generalize `TotalCorrectAtTarget`, extended behavior/budget obligations, and the relevant `Bridge`, `Lift`, `SpecBridge`, `Defaults` and hyperproperty helpers. Instantiate RV64 first and prove correspondence with the prior judgments for unchanged contracts. Keep compatibility adapters only with explicit proofs and retirement dates.

**Isolation rule:** `tcb/wrela-admit/src/kernel_id.rs` currently covers all admission Rust. Introduce a generic, versioned raw-artifact/descriptor binding in Tier 0A once. Use the existing trusted RV64 flow and raw Wasm bytes with a checked Tier 0B loader/profile theorem; do not add per-ISA Rust packaging files to the global hash while claiming isolation. New trusted definitions must be covered by an approved trust identity. If a later backend really needs new Tier 0A code, record a global identity change and re-admission cost explicitly. Never hide it behind a dynamic plugin, untrusted manifest or hash exclusion. Test both initial migration churn and subsequent target-only isolation.

### Wasm release profiles

Both profiles are **required deliverables**. G2 proves portability with the scalar baseline; G3 adds the strict integer SIMD extension. Hosts need not support both. An unsupported SIMD host may select a separate compatible scalar receipt only if the deployment permits it. No opcode stripping, recompilation on trust, silent downgrade of a required profile, or change to the observable behavior. The following table and the SIMD extension describe the **private-memory ABI**. PX-37 adds a separately admitted `shared_regions_v1` ABI for these same integer profiles. Private modules remain import-free and must still reject shared-memory declarations.

| Area | `wasm_int_v1` |
|---|---|
| Artifact | Canonical binary module, validated integer-only subset, strict section and LEB rules, known exports and signatures, fixed bounded non-shared linear memory, bounded call stack; no start function, ambient imports, WASI, tables, indirect calls, threads, atomics, SIMD in this baseline, floats, memory growth or dynamic code in the **application**. |
| Operations | Needed `i32`/`i64` constants, locals, integer arithmetic, comparisons, shifts and bit operations, loads/stores, structured blocks, loops, branches, direct calls, select, return and explicit traps. Check stack types, indices, control targets, memory and effective addresses, not just opcodes. |
| Arithmetic | Freeze integer width, endianness and conversions. Differential cases include all zero divisors, signed minimum divided by −1 (trap), signed remainder of that pair (zero), shift masking and unaligned/in-range versus out-of-bounds access. Prove guards where Wrela semantics differ. |
| I/O | Export bounded memory and the designated entry function. Provide explicit input/state/clock/entropy frames. No challenge-selected host callbacks. The runner checks lengths and status, isolates secret regions and validates exact declared effects before commit. |
| Evidence | W3C reference interpreter, Wasmtime, Node/V8 on the same admitted application bytes and logical frames. Compare model-defined outcomes including traps. Distinguish rejection by the Wrela subset checker from rejection by a general Wasm engine, which may legally accept excluded instructions. |
| Assurance limit | Prove observations at the Wasm level only. Neither branchless `select` nor cross-engine output equality proves constant-time JIT code. Reject deployment requirements beyond the available evidence. No Wasm equivalent of shared-memory atomicity in this profile. |

**`wasm_simd128` (private ABI):** reuse the scalar decoder, stack/control rules, module/transport ABI and memory bounds. Extend the validated instruction subset in Tier 0B with `v128` values, `v128.load/store`, `v128.const`, integer bitwise operations, `i32x4.eq`, `i32x4.extract_lane`, and `i64x2.{splat,extract_lane,replace_lane,add,sub,mul,shl,shr_u}`. Specify exact lane numbering, endianness, widths, shift masks, lane-index validation and all 16 touched bytes. Exclude floating-point and relaxed SIMD, shared memory and atomics. No vector values cross the host ABI. Preserve scalar receipts when only SIMD definitions change. Bind the profile to `TargetId` and the receipt, validate the actual bytes and probe support in the actual engine. Do not infer availability from the host CPU name.

**Workloads:** a dot product over bounded `U16` inputs with an exact, non-overflowing `U64` sum and a stable ordered batch of `(required & available) == required` tests on `U32` masks. Widen dot-product inputs before lane multiplication and prove the maximum length × maximum product fits. The latter batch is reusable as a Hub prefilter, never final authorization or full compatibility. Use the same logical specs and reference oracles on RV64, scalar Wasm and SIMD Wasm. Prove vector lane and reduction semantics, tails without out-of-range reads, costs and observation scope. No `v128` or worker-count syntax in the behavioral source.

The private-memory app is not a WASI process. **Do not assume that invoking a CLI with a filename implements a linear-memory ABI.** At G0 demonstrate the actual data path. Preferred design: a pinned sandboxed Wasmtime CLI preloads the verified import-free module and runs a separate fixed, identity-bound frame adapter importing only the approved memory and function plus a minimal framed transport. Check compatibility of the installed CLI and its preload interface. The adapter is not candidate-supplied; specify and verify its projections, bound its trusted dependencies and disallow unrelated capabilities. Run the same app bytes directly through separate test harnesses in the other engines. If infeasible, stop and revise the runner contract before implementing it. Because the driver is not an application, give it its own restricted import profile, separate receipt and host-assumption theorem. An application cannot request that profile. Keep the application byte-for-byte unchanged across engines. No mock, arbitrary host-import escape hatch or third-party linkage into Tier 0/1.

Document and pin external engine, adapter, transport, OS and sandbox assumptions in the runtime evidence. A model proof is not a proof that V8, Wasmtime, QEMU or Linux implements the model. Preserve `bwrap` + seccomp for all real runs, with fail-closed launch configuration, resource ceilings and no secret-bearing logs. A future edge binding is a distinct host with its own evidence, not an implicit substitution for the Linux runner.

### Representation, interchange and persistence

1. **Logical state and interchange:** derive a canonical, bounded, versioned external encoding for inputs, outputs and checkpoints. It must be independently decodable across targets. Private state and pending effects remain distinct from publicly visible data.
2. **Private resident representation:** allow a persistent index, bitset, tree or aggregate summary under a proved abstraction relation. It is not a user-visible state type. Bind private resume artifacts to their implementation and schema. Never restore arbitrary cached memory as verified state.
3. **Incremental durability:** specify a bounded delta format and a replay theorem: applying a validated delta and then abstracting agrees with the logical step. Prove compaction, recovery, duplicate handling and checkpoint equivalence. Keep canonical full export for migration and periodic checkpoints, not as a mandatory per-call round trip. Measure work in the runner, codec, transport **and** persistence, not only guest steps.
4. **Crash path:** verify installed bytes, chain, sandboxed six-kernel receipt and both identities before launch. Persist the outbox and durable state with required file and directory fsync before dispatch. Bind request/effect identity, sequence, clock epoch and pending work to the commit. Recover consistently from every durable cut. Preserve `0600` isolation of secret storage and never emit secret words in TCP replies, logs, telemetry, replay slices, sidecar output or public windows. No exactly-once external claim without a receiver contract.
5. **Layouts:** retain the compact RV64 compatibility frame. Treat 16 MiB/256 KiB code (standard) and 64 MiB/1 MiB code (bulk) as initial sizing proposals, not universal ISA or language limits. Use Wasm page-aligned profiles with explicit ceilings. Prove actual usable regions, representation sizes and bounds. The 1 MiB byte-frame demonstration is required. End-to-end zero-copy is optional; the Level 3 gate separately requires **one physical input backing**, not a per-worker copy. Only enable mapped windows with immutable input snapshots, lifetimes, disjointness, padding/scrubbing and measured copy evidence. An 8 KiB threshold alone is not a correctness argument.

### Multicore execution contract

**Baseline to recheck at G0:** on `35006e0`, RV64A/FENCE and ordering events exist (`Isa/Rv64.lean` and `WrelaTargets/Isa/Rv64WeakMem.lean`); the latter's `stepWithARelN` relates machine states, not a multicore scheduler. Compiler and distillation jobs already use host workers. The TCP server spawns connection threads but `run_tcp_server` and `handle_tcp_conn` in `runtime/wrela-serve-core/src/lib.rs` guard `process_event` with a single runtime mutex. Neither parallel verification nor a concurrent socket test establishes parallel application execution.

| Mode | Unit of parallelism | Correctness boundary |
|---|---|---|
| Independent requests | Bounded pool of isolated RV64 or Wasm instances on different host CPUs | Independent pure calls overlap. Replies carry the right request identity; ordered batches restore input order. No shared scratch, entropy, secrets or ambient effects. |
| Partitioned services | One authoritative owner per independent state key/partition, with parallel owners | Prove disjointness of state **and** effect/durability domains or use a common serialized owner. Preserve each key's admitted transition order, fence stale owners by epoch, drain or reject stale work on migration. Never split an atomic transaction by hashing keys. |
| One logical computation | Divide one bounded input into disjoint logical ranges, execute pure chunks concurrently, then perform a verified join | Partition coverage, single inclusion, index/order preservation, deterministic merge, defined arithmetic, total resource bounds and equivalence to the unsplit specification. Ordered gather needs stable positions; reassociation requires proof and reordering additionally needs commutativity or equivalent evidence. |

- Keep **what** independent of schedule. The compiler can propose a parallel implementation. Admission checks a composition theorem for the exact split, worker and join programs, not just independent worker receipts. Bind a versioned `ExecutionPlanId` to their digests, compatible target/ABI, partition/merge rules, admitted worker range, retry and resource limits, and observation policy. A serial plan is a defined base case with no self-reference; composite plan dependencies form a DAG. Include the identifier in the admission receipt, activation, Hub bundle and transparency commitment. Physical concurrency requested by the operator is deployment policy; actual worker count is recorded run evidence. Neither changes `BehaviorId`.
- The execution core validates the plan, work ranges, request/attempt identity and complete accepted result set. Run only admitted programs through the same isolated execution path. The scheduler cannot invent a result. Discard stale/duplicate attempts; gaps, mismatched chunks, quota failure or a failed join never produce partial success. Pure retries are bounded. No shard worker independently dispatches external effects. A stateful owner validates the snapshot version and commits once through its durable outbox. Preserve linearity, secret isolation, time and externally visible reply/effect ordering; default to serial for unsupported contracts. The first within-request profile admits pure public inputs only.
- Expose `--workers 1|N|auto` on supported self-hosted runners with clear maximums, requested/selected plan and effective count in JSON. Bound workers by CPU allocation, memory per instance, declared caps and tenant quota; account for nested engine and verification threads, queue size, cancellation and backpressure. A hard requirement for more workers fails if unavailable. A request for one worker uses an admitted serial case. No unbounded thread-per-input policy.
- Edge parallelism uses independent requests, queues and distinct state owners; do not assume worker threads, `SharedArrayBuffer`, a guaranteed CPU allocation or concurrent mutation within one Durable Object. A live multicore claim requires evidence from a controlled multicore host. Measure cloud concurrency separately.

### Level 3 · Shared immutable inputs and exclusive writes

**`shared_regions_v1` is an execution choice, not a language feature.** Level 1 runs independent requests; Level 2 splits and joins using private copies. Level 3 refines Level 2 by letting all workers of **one** pure public invocation read the same frozen input, while each writes only its own output and scratch. It must realize the same `BehaviorId`, return order and rejection semantics. Do not expose memory addresses, ownership plumbing, lanes, locks or a worker count in the user's behavioral specification.

**Required witness:** a bounded matrix of feature-mask results. For each public host mask `h` and catalog row `j`, the result is `(required[j] & available[h]) == required[j]`, in host-major then catalog order. Every active worker scans the **same** catalog for different host rows. This tests real input reuse that a simple slice of a vector would not. Prove refinement to repeated ordered mask batches (PX-34). Compare serial, private split/join, and Level 3 implementations of the same matrix behavior. Keep the ordinary single-mask behavior distinct. The matrix is not an authorization decision.

| Phase | Required invariant |
|---|---|
| Prepare and freeze | For one tenant, invocation and generation, validate all sizes and ranges with checked arithmetic. Allocate bounded, zero-initialized storage. Populate input `I` once; freeze the bytes and metadata before releasing workers. No live mutation authority over the frozen input, overlapping host update, guest initializer, growth or backing replacement during execution. |
| Run | Worker `i` may read `I` and its initialized local regions only. Its writes must be confined to output `O_i` and scratch `S_i`. Those regions are disjoint from each other, from `I` and from **all** other workers' regions. No peer read, even after one worker finishes. No guest-visible synchronization state, effects, credentials, secret fields, private state, cross-request sharing or cross-tenant pooling. |
| Join and publish | After host completion synchronization and confirmed writer quiescence, validate the exact set of ranges and generations, prove full initialization and coverage of the logical result, then gather in declared order. Exclude padding and scratch. No partial publication, including on trap, cancellation, timeout or failed validation. |
| Retire | On failure invalidate the generation, stop and join all writers, then discard the backing. If termination is uncertain, quarantine it until teardown; never recycle on a timeout alone. Bounded pure retries start with a fresh generation and storage. Scrub before reuse; reject stale completions. |

**Proof boundary.** Derive a byte-level access theorem for every reachable instruction of each admitted worker, including stack spills, offset arithmetic, vector tails and the full 16 bytes of unaligned SIMD operations. Check half-open physical intervals, not just distinct logical indices. Assign packed boundary bytes to one writer or use separate padded rows; false sharing at cache-line granularity is a performance concern, not permission to share a writable byte. Prove noninterference, schedule independence, progress under stated host assumptions and join equivalence to the private-copy reference. Reuse the resource and separation lemmas in `Core/RelationsAndOwnership.lean`. A Wasm memory bound alone does **not** make a page read-only or prohibit peer access. The proof covers actual accesses; the runtime independently checks concrete ranges, ownership and lifetimes at launch.

**Host binding.** Require a separate Tier 0B loader/observation contract. The only guest import permitted here is one designated fixed-size shared linear memory with equal initial and maximum page counts. No guest-created threads, atomics, wait/notify, growth, start function, active data writes or ambient host calls. Use a separately pinned, sandboxed host driver with host-only start/completion synchronization establishing visibility before launch and after join. At G0 test a concrete binding such as a pinned Node/V8 host with built-in worker threads, one shared `WebAssembly.Memory` and separate instances. Each worker gets fixed entry arguments, never an untrusted layout. The host may need the engine's shared-memory feature even though guest atomic instructions are forbidden. Do not assume that separate Wasmtime CLI processes share pages. Do not accept user-supplied host scripts. Cover any new trusted driver code in the runtime identity, pin the external engine and record sandbox and synchronization assumptions; preserve safe, zero-third-party Tier 0/1 Rust and the private path. Infeasibility blocks this gate, not the sandbox.

**Selection and identity.** `TargetId` includes the memory ABI and required engine capability. `ExecutionPlanId` binds the worker and join receipts, checked region-layout function, ownership/access proofs, lifecycle, worker limits and retry rules. The concrete runtime binds the snapshot version, actual ranges and generation separately; never put ephemeral addresses in portable receipts. `DeployId` records any memory-mode constraints. Expose `--memory-mode auto|private|shared_regions_v1` with requested/selected mode and reason in JSON. Auto may choose a compatible independently admitted private plan **before dispatch**; an explicit Level 3 requirement fails closed if unsupported. Private ABI, scalar/SIMD, worker count and memory mode are distinct checks. Do not require a new ABI on RV64 or edge hosts. No automatic widening of credentials or deployment authority.

## Delivery plan and dependency graph

Five gates including a new Wave 0. The `PX-*` identifiers are work packages with acceptance criteria, not a demand to squeeze a semantic rewrite into one review. Split large packages into buildable PRs with the same parent gate. Paths name primary owners, not a promise that shared APIs can change concurrently. Before each PR, resolve the actual post-separation paths, importer/tests, and narrow write set. One owner at a time for wire tags, kernel inputs, receipt schema, shared CLI dispatch, `verify.sh` and manifests. Land shared contracts before consumers. Never disable a pillar to get a branch green.

```text
Wave 0   PX-00 -> PX-01                                             G0
Wave 1   PX-10 and PX-11 -> PX-12 -> PX-13 -> PX-14 -> PX-15 -> PX-16 G1
Wave 2   PX-20 -> PX-21 -> PX-22 (IR + RV64) -----+
                       |                           +-> PX-25 --+
                       +-> PX-23 -> PX-24 --------+           +-> PX-27  G2
                                      +-------------> PX-26 --+
Wave 3   PX-30 -> (PX-31 and PX-32) -> PX-33 --+
         G2 -> PX-34 -> PX-35 -----------------+-> PX-36 -> PX-37    G3
Wave 4   PX-40 and PX-41 off G3 -> PX-42                              G4
```

Every wave inherits all preceding gates. Only fan out tasks with stable interfaces and non-overlapping write sets. In Wave 3 resolve ownership of the transport tests before separating the scale and clock PRs. Independent workstreams may prototype earlier but do not claim production support or bypass gates.

## Wave 0 — establish contracts and baseline

### PX-00 · Inventory evidence and prove feasibility of the host path

**Depends on:** separation Wave 6. **Owners:** `docs/`, `scripts/`, `lean/ci/`, `.audit/`; isolated non-production probes.

- [x] Record the post-separation SHA, identity manifests, grammar and defaults versions, legacy proof heads, suite names, public CLI/JSON, and all reference specs and seed fixtures. Map historical filenames to the new layout by source digest. List each theorem's actual input bounds and artifact, not just its human label.
- [x] *(Waived by operator 2026-12-28 — Slice 0B baseline-benchmarking AC and later G0-baseline perf comparison gates waived; see `.audit/production-expansion.tsv`.)* Capture cold/warm build, round-trip, six-kernel admission, memory, RV64 runtime, current serialized bytes per transaction and 1,000-tick DST baselines using the measurement rules below. Confirm clean `--suite roundtrip` (differential verification of Tier 0A `lex_roundtrip.rs` against `WrelaCore.Grammar`) and `--suite all`.
- [x] Recheck existing application parallelism separately from compiler jobs, TCP threads and RV64 atomic semantics. Record CPU topology, cgroup quota, process isolation and memory for at least two usable vCPUs. Probe the integer SIMD subset in all three engines and freeze scalar/SIMD × serial/multicore workloads and instrumentation. Use a suitably provisioned guarded remote VM for multicore gates; lack of resources is blocked evidence, not a pass.
- [x] Probe the actual pinned engine interface and isolation using a trusted minimal framing fixture, not an unverified production run. Transfer an empty frame, a 1 MiB value, and a bounded state round trip; compare direct memory I/O to the isolated adapter. Confirm approval of the driver identity, exact capabilities and zero Tier 0/1 third-party linkage. Record unsupported engine features. If the framing path fails, resolve it before G0.
- [x] Demonstrate Level 3 feasibility on a controlled host: two sandboxed workers attach to a single frozen backing, write separate ranges, synchronize completion and tear down after forced cancellation. Confirm a realistic way to measure backing identity, copied bytes, host memory, CPU overlap and isolation. Record driver dependencies, allowed imports and trust scope. Freeze matrix dimensions, worker counts and accounting at G0. Private copies or engine support flags are not a substitute.

### PX-01 · Freeze semantics, examples and migration rules

**Depends on:** PX-00. **Owners:** `docs/`, `scripts/`, versioned test vectors. No silent change to the frozen `wrela/` contract here.

- [x] Publish the normative decisions in contracts A–D, including type/error tables, finite recursion, default frames, release projections, admissible assumptions, logical time, stochastic scope and source authority. Resolve every example to a precise acceptance relation and an intentionally forbidden outcome. Version the `BehaviorId`/`DeployId`, `TargetId`, ABI and receipt fixture sets.
- [x] Freeze the obligation matrix for old-to-new semantics: domain, totality, non-vacuity, unreachable guards, rejection, linearity, effects, secrecy, productivity, round trips, recovery, reflection, stochastic claims and budgets. Assign a preservation proof, explicit new identity or unsupported diagnostic to each case. Freeze explicit structural input caps, the minimal Tier 0A Rust canonical round-trip checker contract (hashed into `core_kernel_id` and differentially verified against `WrelaCore.Grammar` / `WrelaCI.Roundtrip`), and 6-kernel Lean witness checking for PX-15 authored elaboration derivations.
- [x] Freeze tiny positive and negative fixtures for seats, ledger, stable filter, keyed running sum, cyclic graph, RLE, auction and worker. Register evidence categories and performance thresholds. G0 exits with an owner, specified inputs, expected results and a test plan for each gate. Only the baseline and feasibility probes are required to run at G0; later PRs own implementation of their new tests.

### Corpus rule — permanent, not a one-time cleanup

Track these **separate** outcomes per source/instantiation and target. Store the source and semantic digests, evidence scope, actual bounds, tool version, proof/receipt IDs when present and a reason for every unsupported entry. The inventory lives in repo CI/audit data, not the verified store.

| Question | Required evidence |
|---|---|
| Is the text faithfully represented? | Parse/type diagnostics; separately, checked authored expansion, canonical round-trip and bound TLVs. |
| Is it meaningful and realizable? | Domain/coverage and non-vacuity evidence; separately, an actual realization or a checked impossibility proof. Unknown is not impossible; non-vacuity is not realizability. |
| Is this exact binary correct? | Concrete six-kernel receipt for those bytes, behavior, target and ABI. A theorem about a different example, narrower bound or related family is not evidence for this row. |
| Can I run it here? | Deployment/budget compatibility, verified installation and live execution on a named runtime. A proof, a DST sample and a hardware compatibility result are distinct. |

**Mandatory regression:** historical `specs/v4/rle_codec.wrela` permits 1,024 raw bytes, at most 512 runs and requires a universal forward round trip. A 513-byte alternating input needs 513 runs. Preserve this input as an expected counterexample, certify its source, and check a six-kernel refutation of the stated impossible guarantee. Do not report successful binary admission for it. The historical `cas_seed/v3_e2e_proofs/v4/rle_codec_exact.wrela` independently uses 511/511 for logical and frame reasons. Retain that identity. Also provide a corrected 1,024/1,024 bounded example on a sufficiently large frame, or a separately named partial codec with a precise rejection domain. Make the diagnostic explain both the mathematical and ABI constraints. Never silently narrow inputs to turn a row green.

## Wave 1 — establish meaning on the reference target

### PX-10 · Split spec packages from proof packages

**Depends on:** G0. **Owners:** `tcb/wrela-admit/src/{cas/**,cas_write.rs,main.rs,comparator/**}`, affected CLI and tooling, `stdlib/`, migration tests.

- [x] Implement typed, versioned manifests, locked head migration, import closure and recovery from contract C. Keep existing exact proof dependencies usable through explicit migration or verified re-admission. Publish migration/rescue instructions before replacing a head. Reserve official names without confusing namespace control with a proof of intent.
- [x] **Live:** start with both a fresh store and a populated legacy proof store. Interrupt migration at each commit boundary; verify deterministic restart, no aliasing, no lost history, correct append/recovery and rejection of mixed records. Check unauthorized official publication, stale parents, tampered dependencies and hard failures for unverified imports. Measure cold/warm dependency resolution. Schemas land before producers.

### PX-11 · Define the relational contract and refinement calculus

**Depends on:** G0. **Owners:** `lean/core/WrelaCore/{Semantics,Constitution/*,Core/*}.lean`, core theorem tests. No CAS schema edits in parallel with PX-10.

- [x] Establish the typed transition relation, acceptance/frame/resource/release laws, abstract views, event projections, `birel`, composition and assume-guarantee rules. Prove refinement reflexivity/transitivity and the additional progress, paired-run, measure and recovery obligations where relevant. Keep the old admission path operational until replacement is proved.
- [x] **Live:** exercise checked examples for seats, transfer conservation and a running-sum summary. Prove that illustrative over-rejection, out-of-frame changes, reordered effects, resource duplication/minting/loss, early release, nonproductive internal stutter and incompatible assumptions fail their actual obligations. Preserve the existing semantic regression suite. Record cold elaboration and theorem dependencies.

### PX-12 · Bounded values, fixed points, traces and distributions

**Depends on:** PX-10, PX-11. **Owners:** `lean/core/WrelaCore/Core/{DataAndStreams,RelationsAndOwnership,HyperProbReflect}.lean`, `Constitution/ExtendedSpec.lean`, new focused core modules as required.

- [x] Introduce the minimal checked basis for the values and binders in contract A. Prove canonical codec laws and size bounds, support a 256-entry map, bounded trees, structural folds, slices and concatenation. Prove the positive finite fixed-point rules and derive graph reachability. Preserve reflection stratification. Do not reintroduce a second ISA decoder or a global collection-size constant.
- [x] Formalize trace assumptions, response, productivity and recovery separately. Bind exact finite queries to a specified distribution and evaluator. Separate universal safety from distributional claims, including the entropy realization obligation.
- [x] **Live:** check cyclic graphs, unreachable pairs, shortest-path ties, invalid negative recursion, unbounded recursive descent, duplicate keys, mismatched bounds, malformed encodings, normalization, full maps, deadline boundaries, unmatched responses and non-normalized mass. Include exact uniform thirds as an incompatibility case for a fixed fair-bit source. Measure maximum-size well-formed and rejected fixtures.

### PX-13 · Bind canonical grammar, wire and RV64 admission

**Depends on:** PX-12. **Owners:** `wrela/GRAMMAR.md` and frozen contract inputs, `lean/core/WrelaCore/Grammar.lean` and bridges, `lean/ci/WrelaCI/Roundtrip.lean`, `tcb/wrela-admit/src/{lex_roundtrip,challenge,spec_bind,main}.rs`, `tooling/wrela-spec/`.

- [x] Version canonical syntax and TLVs, define exact obligation generation for the new relational representation, and wire the new canonical mode end to end on RV64. Keep canonical surface syntax already-normalized (no multi-pass paren-stripping or sugar normalization inside Tier 0A), shrinking `tcb/wrela-admit/src/lex_roundtrip.rs` into a small, audited, zero-dependency `#![forbid(unsafe_code)]` canonical round-trip checker hashed into `core_kernel_id` and differentially checked against `WrelaCore.Grammar` via `WrelaCI.Roundtrip` (no RV64IM round-trip binary bootstrap required). Pin the canonical checker and grammar version to `core_kernel_id` and the contract; preserve explicit version separation and rollback without any unchecked fallback.
- [x] **Live:** certify source/behavior/deploy pairs and admit one pure, machine and codec example. Reject mismatched source, wire, checker version, program or substituted challenge, including a dropped deployment constraint. Verify formatting/comment invariance and sensitivity to logical versus deployment-only changes. Measure certification latency, differential round-trip parity against `WrelaCore.Grammar`, and Tier 0A checker LOC/definitions.

### PX-14 · Provide the authoring language without trusting it

**Depends on:** PX-13. **Owners:** `tooling/wrela-spec/{src,tests}/`, `tooling/wrela-cli/src/` including dispatch, `tooling/wrela-intent/`, `docs/`.

- [x] Implement hygienic generics and const parameters, refinements, dependent bounds, views, comprehensions, grouping, selection/approximation, frames, conservation, monotonicity and assumption syntax. Emit canonical source, TLVs, source map, import lock, elaboration derivation and a readable list of accepted/rejected domains, exposed choices, effects, assumptions and required proofs. Test deterministic expansion and `expand(expand(x)) == expand(x)` for canonical input.
- [x] **Live:** expand two instantiations of a generic queue, a stable byte filter, a shortest-path objective, a typed transfer and an order-book view ordered by price then arrival, with an explicit policy for remaining ties. Reject circular templates, capture, uninstantiated bounds, runaway expansion and ambiguous empty objectives. Confirm Tier 2A changes alone leave kernel identity unchanged. Benchmark non-generic checking and ten instantiations. Clearly identify canonical-only results until PX-15.

### PX-15 · Certify the expansion and import chain

**Depends on:** PX-14. **Owners:** checked elaboration rules in `lean/core/`, witness checker and proof fixtures, admission source binding, CLI evidence presentation.

- [x] Implement independently verified source-side derivations for all supported expansion rules, including generics, names, package resolution, derived predicates and both wires. Verify the frontend's explicit, linearly checkable derivation witness directly inside the six-kernel Lean admission check (keeping the Tier 0A Rust round-trip checker strictly for the tiny canonical grammar rather than pulling generic elaboration into Tier 0A Rust or compiling an elaborator down to RV64IM). Reject unsupported surface forms explicitly. Require the authored program, pins and arguments used by the certificate to be exactly those requested. Re-admit affected contract artifacts and invalidate incompatible receipts as necessary.
- [x] **Live:** admit equivalent handwritten and generic declarations after checking the declared canonicalization and import policy. Mutate the expansion **and** matching TLV together while retaining the original input. Check comparison, tie, bound, assumption, ownership, import and budget changes are rejected. Test omission of the derivation. Compare certified expansion time with canonical-only time; emit provenance separately from behavior identity.

### PX-16 · Migrate the corpus and retire imperative trusted execution

**Depends on:** PX-15. **Owners:** `lean/core/`, `tooling/wrela-spec/`, `stdlib/`, `specs/`, `cas_seed/`, all actual proof and CLI callers, new `core-distilled` suite.

- [x] Migrate `std`, `utf8`, `time`, `postgres`, `rabbitmq` and `physics`. Provide checked lowerings for supported legacy sugar, including role guards, stream productivity, exact codecs, ownership, fault/recovery and finite CRN clauses. Classify unsupported advanced obligations explicitly, retaining legacy evidence without representing it as a new proof. Remove sibling-file discovery and the current imperative evaluator only after the preservation matrix and migration tooling pass. Do not leave bypasses through an older or parallel challenge. *(Greenfield cutover per operator policy: legacy v2/v3 parser/evaluator/migration/sibling-vocab retired cleanly in `PX-16A`, -51,376 net LOC.)*
- [x] **Live:** re-run affected six-kernel suites, check the entire inventory including the RLE refutation and corrected ledger, and admit at least seats, funded ledger, `search_argmin`, `bytes_filter`, bounded tree, 256-entry map, canonical UTF-8 and a keyed stream on RV64 with actual bounds recorded. Reject overlong UTF-8, surrogates and out-of-range scalars. Rebuild from a clean store; zero unexplained evidence regressions. Record cold core and round-trip measurements. **G1.**

## Wave 2 — demonstrate portability before optimizing it

### PX-20 · Introduce law-carrying machine interfaces and instantiate RV64

**Depends on:** G1. **Owners:** `lean/core/WrelaCore/TargetMachine.lean`, shared constitution and observation modules, `Isa/Rv64.lean`, `tooling/wrela-spec/src/lean_emit.rs`, core CI.

- [x] Implement contract D, including target-parameterized budget and non-vacuity plumbing, fixed logical ABI versus physical layout, and a single target-parametric challenge with an immutable designated instance. Define the compact and extensible frame contracts without changing logical capacity. Avoid a closed architecture switch in the mathematical core. *(Greenfield policy: compact legacy compat frame omitted; clean extensible `rv64im_standard_16m` & `rv64im_bulk_64m` profiles + profile-aware ELF layout shipped.)*
- [x] **Live:** prove equivalence on the RV64 compatibility fixtures, re-admit representative G1 binaries, exercise exact frame and code limits and verify a one-byte out-of-bounds case fails. Reject inconsistent observed/ordinary runs and incompatible layout projections. Compare replay and cost against G1. Log intentional core identity churn.

### PX-21 · Bind target identity and make selection compatibility-aware

**Depends on:** PX-20. **Owners:** `tcb/wrela-admit/src/{cas/**,cas_write.rs,challenge.rs,spec_bind.rs,kernel_id.rs,main.rs,elf.rs}`, runtime receipt checks, CLI/policy/DST consumers, `scripts/tcb_manifest.json` and boundary checks.

- [x] Implement generic artifact binding, `TargetId`, receipt and index versions, target-cone closure, deployment filtering, scoped promotion and recovery. Separate application bytes from packaging/launch policy. Require exact imported trusted definitions even when referenced through prooflib. Keep unrecognized targets unavailable until designated semantics and runner support are registered.
- [x] **Live:** store two real compatible/incompatible RV64 profile candidates for one behavior. Check concurrent promotion, pinned selection, rollback, migration and refusal of unsupported ABI, feature, memory, observation, budget and receipt combinations. Confirm a prooflib edit leaves prior admissions valid and a trusted dependency edit invalidates affected receipts. Time selection on a populated archive.
- [x] Reserve the checked `ExecutionPlanId` binding and strict serial default; reject unknown parallel plans until PX-35. Reserve a separately versioned memory-mode binding; permit only the private ABI until PX-37 establishes the additional loader and proof obligations. Freeze workload scheduling constraints apart from `TargetId` and performance metadata. Verify a missing component receipt or substituted plan cannot activate.

### PX-22 · Shared untrusted IR plus reusable RV64 lowering

**Depends on:** PX-21. **Owners:** `cas_seed/ir/{WrelaIR,WrelaIRSpecLib,WrelaIRToRv64}.lean`, `ir_compiler.py`, fixtures, `verify_ir_rv64.py`, `ir` suite.

- [x] Introduce only the portable operations needed by the initial examples: typed scalars, structured control and bounded loops, explicit memory/effects, selection, costs and observations. Keep algorithms, representation proofs, instruction selection and lowering certificates separate. No requirement to use this IR. Prove an RV64 simulation with progress, ABI, instruction selection, register allocation, observations and resource bounds.
- [x] **Live:** admit prooflib and actual `search_argmin`, funded ledger and seats artifacts through the shared pipeline. Prove **two** concrete seats representations (bitset and sorted finite set) against the identical contract. Record the digests of target-independent modules and proof terms. Reject a bad lowering and a hidden observable change. Change the IR after admission and confirm old receipts still execute. Compare direct versus IR-backed proof times and measure actual reuse; no assumed “80 percent” claim.

### PX-23 · Model and differentially test the Wasm subset

**Depends on:** PX-21. **Owners:** `lean/targets/WrelaTargets/Isa/Wasm.lean`, `lean/ci/WrelaCI/WasmDiffRunner.lean`, `scripts/diff_wasm_engines.py`, `lakefile.toml` and CI registration.

- [x] Implement the typed decoder, validator, execution, observations, trap and cost semantics for `wasm_int_v1`. Prove the encoding/validation, execution and observation laws. Add `wasm_diff_runner` and its real suite in this PR. Do not add a general WebAssembly implementation.
- [x] **Live:** compare at least 200 reproducibly generated well-typed programs plus directed edge cases on all three engines. Exercise every supported instruction class, structured branches, malformed binaries, out-of-bounds access, integer traps, and valid-but-out-of-profile modules. Compare only model-defined observables and outcomes; record exact bytes and seeds on disagreement. Require zero unexplained discrepancies. Edit a target comment and verify zero core rebuilds and unchanged `core_kernel_id`. Record cold build and oracle durations.

### PX-24 · Bind the Wasm target, verified adapter and admission path

**Depends on:** PX-23. **Owners:** `lean/targets/WrelaTargets/Isa/WasmTarget.lean`, `cas_seed/targets/wasm/{smoke,adapter}/`, approved descriptor/CLI integration, admission and isolation tests.

- [x] Prove the designated Wasm instance, memory bounds, loader, exported entry signature and ABI; use the generic receipt path. Admit the fixed adapter separately with its restricted transport contract and bind its exact identity to the runner policy. Ensure the application theorem and runtime refer to the same raw module. Keep trusted target semantics in the cone, not in a selectable untrusted option.
- [x] **Live:** six-kernel smoke admission and isolated framing via the actual preflight path. Reject unauthorized imports, wrong export type, extra memory, shared memory under the private ABI, floats, wrong profile, wrong adapter or artifact digest. Test authenticated Wasm `.olean` tamper handling and unaffected RV64 receipts. Record smoke admission and startup overhead.

### PX-25 · Lower the same IR to Wasm

**Depends on:** PX-22, PX-24. **Owners:** `cas_seed/targets/wasm/` lowering, `verify_wasm_suite.py` and assembled proof fixtures.

- [x] Prove structured loop/branch and local allocation, stack typing, arithmetic guards, memory framing, effect order, trap avoidance on valid inputs, termination and cost bounds. Require paired-run preservation where declared. Reuse the recorded target-independent algorithm and data-refinement proofs without source forks or target conditionals.
- [x] **Live:** admit `search_argmin`, funded ledger and **both** seats representations to Wasm. Check unchanged `BehaviorId` and shared proof digests versus PX-22, distinct target receipts, and the same application bytes in the three engines. Reject a wrong tie, a shifted frame, an omitted divisor guard on a relevant fixture and an unauthorized release. Measure proof reuse, size and runtime.

### PX-26 · Ship isolated execution and candidate activation

**Depends on:** PX-24. **Owners:** `runtime/wrela-serve-core/`, `tooling/wrela-cli/`, runtime and ABI tests. Use actual smoke receipts while PX-25 builds.

- [x] Dispatch through checked RV64/QEMU or Wasm/Wasmtime runtime policies, never by extension. Replace fixed-argument assumptions where variable-length frames are required. Pin launch dependencies, enforce sandbox and frame bounds, protect secrets, handle traps/timeouts without partial commits and preserve outbox/capability rules. Keep public errors and logs secret-free.
- [x] **Live:** execute real TCP transactions and a bounded effect through each runner. Exercise malformed responses, wrong target, incompatible host, missing engine and abrupt process restart. Confirm fail-closed execution, no unverified fallback, no skipped effects or secret canary bytes, and no primary-path dependency on sidecars. Measure cold start and 100-event steady state separately.

### PX-27 · Demonstrate interchange, recovery and deterministic DST

**Depends on:** PX-25, PX-26. **Owners:** `tooling/wrela-dst/`, activation/recovery integration fixtures and `portability` suite.

- [x] Generate the complete 2×2 seats matrix: RV64 and Wasm × bitset and sorted set. Check one exact public contract, two representation proofs, and the same target-independent proof for each representation across backends. Keep target-specific lowering and byte proofs separate. Use an additional effectful fixture with pending work so recovery is not vacuous.
- [x] **Live:** reserve/release to empty/full boundaries, export at several cuts, swap implementation and target, import, restart and continue **in both directions**. Test rejected actions, interrupted replacement, incompatible schemas, stale receipts and pending effects. Verify a common canonical checkpoint and public replies/effect order for deterministic cases. Compare admissibility rather than raw output equality for explicit choice; never demand equal cross-ISA PCs or costs.
- [x] Run real `wrela dst --cluster --require-verified-binary` for at least 1,000 ticks per target plus mixed replacement under repeated seeds. Require per-target binary counts, reproducible same-configuration traces, matching projected deterministic behavior and zero unexpected violations. Confirm a labeled negative fixture is detected without installing a faulty unverified binary. Measure DST time and trace volume. **G2.**

## Wave 3 — state, time, SIMD, multicore and shared regions

### PX-30 · Resident state and verified deltas

**Depends on:** G2. **Owners:** domain-independent refinement lemmas, `cas_seed/ir/` representation proofs, target-specific state fixtures, `runtime/wrela-serve-core/src/{lib,outbox,secret}.rs` and relevant runner code.

- [x] Implement private resident state and validated, versioned delta/sequence records for a bounded keyed service. Bind resume state to the exact implementation. Prove the abstraction commutes with applying deltas, exporting, importing, compaction and recovery. Re-establish the relation at runner restart and canonical migration. If the hosting mechanism must start a fresh process and transmit all state per call, report that as the full-copy baseline, not the resident path.
- [x] **Live:** compare full-copy and incremental behavior across both targets, including restart before and after durable cuts, repeated effects, truncated final record, reordered deltas, stale epochs and interrupted compaction. Demonstrate reconstruction without arbitrary private memory reuse. Verify secret isolation during compaction and transfer. Record bytes read, transmitted, encoded and persisted as well as CPU, latency and recovery time.

### PX-31 · Large-value profiles and asymptotic regression test

**Depends on:** PX-30. **Owners:** layout instances, bounded fixtures, shared ABI tests, `scripts/` measurement harness, `scale` suite. A new trusted layout must appear in the appropriate identity.

- [x] Exercise compact compatibility, an RV64 program beyond the former 1,020-word/192 KiB limits, a 1 MiB byte payload on both targets, and a single-key update on a map at 256, 4,096 and 65,536 occupied keys using the same logical operation. Include max-size, over-capacity, malformed and boundary cases. Prove actual profile and checkpoint capacities before running. *(Greenfield policy: compact 1,020-word compat frame waived; extensible `rv64im_standard_16m`, `rv64im_bulk_64m`, and 64 MiB `wasm_int` profiles verified.)*
- [x] **Live:** validate full state against a reference model after each batch, cross-target recovery and zero public-window secret bytes. Run at least 1,000 fixed-width, single-key replacements per size after warm-up, separate steady-state and compaction costs. Require no full-state transfer, serialization, or scan on the ordinary update path; instrument touched entries/bytes including the host. Enforce the scaling gate below. Report full checkpoint frequency and amortized cost to prevent hiding work. Compare copying with any optional mapped path; never require zero-copy for correctness.

### PX-32 · Clock port, temporal monitors and replay

**Depends on:** PX-30. **Owners:** `stdlib/time.wrela`, runtime clock/outbox, `tooling/wrela-dst/`, `time` suite. Use the landed delta/WAL schema and re-run both recovery suites on integration.

- [x] Implement the explicit clock/epoch policy, deterministic injected ticks and a trace monitor for the checkable assumption/response fragment. Preserve outstanding deadlines and correlation keys through restart. Distinguish a missing clock, failed environment assumption, pending response, violated guarantee and operational fault in CLI/JSON.
- [x] **Live:** test identical samples, stalled time, regression, skew, out-of-order and duplicated replies, exact deadline, unrelated IDs, partition, kill/restart, reboot and host migration. Run paired 1,000-tick replays on both targets. Include an actual violation witness, a pending eventuality and an inadmissible environment. Measure monitor memory versus trace length and clock persistence overhead.

### PX-33 · Broaden the program family, not the ISA

**Depends on:** PX-31, PX-32. **Owners:** `cas_seed/ir/` and target families, `stdlib/`, reference specs, differential and proof suites. Bounded-frame proof prototypes can start off G2; land with the real large-frame tests.

- [x] Admit stable filtering, UTF-8, a structural tree fold, keyed running sum, a finite-distribution example with a realizable source, a sequential counter and a secret auction with an explicit release policy on both targets. Preserve RV64-specific vector/atomic/entropy tests independently. A sequential counter is not a concurrency proof. Keep existing closed-form and incremental semantics equivalent.
- [x] **Live:** compare ordered results and recovery against golden behavior including duplicate keys, empty/tie cases and invalid codecs. Exercise a disclosure before close, secret-dependent observation, incorrect probability weights and an output violating approximation bounds. Require rejection or a checked refutation as appropriate. Verify runtime isolation and the precise scope of each observation theorem. Report admission, suite time, proof reuse and frame overhead.

### PX-34 · Verified integer SIMD profile and lowering

**Depends on:** G2. **Owners:** `lean/targets/WrelaTargets/Isa/` Wasm extension and profile bridge, `lean/ci/`, `scripts/diff_wasm_engines.py`, `cas_seed/ir/` and `cas_seed/targets/wasm/`, `wasm-simd` suite. Keep the existing scalar path; serialize shared IR/CI edits with PX-33.

- [x] Implement the integer `wasm_simd128` profile from contract D as a conservative extension, with a profile-specific theorem, decoder/validator laws and observation/cost proofs. Admit the two real vector workloads with instruction-selection and lane/loop proofs using the scalar algorithms' contract. Bind the exact bytes to SIMD receipts; the guest must execute the vector path on nontrivial inputs.
- [x] **Live:** six-kernel admissions for scalar and SIMD variants plus at least 200 directed/generated SIMD differential programs across W3C, Wasmtime and Node/V8. Exercise each supported group, lane boundaries, unaligned loads, last valid byte, overrun traps, maximal values, zero/odd lengths and remainder tails. Reject bad lanes, relaxed SIMD, vector code under a scalar receipt, wrong reductions or reordered output. Disable engine SIMD and verify permitted scalar selection versus mandatory-profile rejection. Confirm SIMD-only edits preserve unrelated receipts and the core identity.

### PX-35 · Verified parallel plans and isolated CPU workers

**Depends on:** PX-34. **Owners:** parallel composition semantics in a scoped `WrelaTargets` module, `cas_seed/ir/` proofs, generic admission bindings, `runtime/wrela-serve-core/`, CLI and DST. Serialize changes to runtime state with PX-30/PX-32; re-admit affected artifacts before integration.

- [x] Deliver the three modes in the multicore contract. Prove the single-request reduction and ordered gather for every permitted split and worker count, including uneven splits and more slots than items. Provide real RV64, scalar Wasm and SIMD Wasm component receipts and a verified composition. Verify work/span, aggregate memory and message bounds, not just per-worker costs. Exercise independent keyed owners and serialized same-key updates through real service calls.
- [x] **Live:** vary worker count, task order, cancellation, saturation, crash, stale epoch and missing/duplicate/reordered chunks. Reject coverage gaps, incompatible workers and unauthorized cross-partition effects. Show no partial commits, leaked frames or extra effects after restart. Replay the same logical workload with one and many workers and compare projected outcomes and eligible state histories, not internal completion order.

### PX-36 · Demonstrate CPU overlap, SIMD use and deterministic recovery

**Depends on:** PX-33, PX-35. **Owners:** `tooling/wrela-dst/`, `scripts/`, runtime integration fixtures, `multicore` suite and performance evidence.

- [x] **Live:** run the measurement matrix below. Require actual overlapping CPU execution on independent requests, disjoint state owners and two chunks of **one** large request. Show that one heavily contended key stays serialized. Exercise both Wasm profiles and the RV64 reference. Verify SIMD operations execute in the admitted hot path; spawned workers, SIMD feature flags and queued requests alone do not pass.
- [x] Run repeated seeded 1,000-tick tests with worker turnover, storage faults, target/profile changes and bounded queues. Preserve the G2 replacement laws, G3 delta/clock checks, request IDs, state and effect sequence. Include a hard-minimum worker rejection and unsupported-host scalar selection. Record per-mode evidence and overhead as the private-memory baseline for PX-37.

### PX-37 · Level 3 region proofs, runner and memory evidence

**Depends on:** PX-36 (including PX-31 and PX-35). **Owners:** `lean/targets/WrelaTargets/` scoped Wasm loader and region semantics, `cas_seed/ir/` and `cas_seed/targets/wasm/` proofs, `runtime/wrela-serve-core/`, CLI, DST and `shared-regions` suite. Use the generic binding from PX-21; record any necessary trusted identity changes and re-admit affected artifacts before G4.

- [x] Admit the matrix reference, private split/join and `shared_regions_v1` scalar and SIMD implementations under six kernels. Check exact worker bytes, allowed import, region proof, worker count, plan membership, entry arguments, memory limit and join. Keep the private G2 profile's refusal of shared imports intact. Verify meaningful scalar and vector paths, not one-worker or copied-input substitutes.
- [x] **Negative:** reject a store to the input, aliasing output/scratch, a peer read, a cross-boundary vector tail, integer wrap, two writers to one packed byte, incomplete output, wrong backing/plan and a relaxed or atomic guest instruction. Test pre-launch refusal, rejected proofs and runtime cancellation at their respective boundaries; do not install invalid binaries. Test empty partitions, odd sizes, quotas, worker timeouts, failed joins, stale generations, cancellation and restart. No leaked output before join.
- [x] **Live:** execute the shared-input measurement gate below, exercise permitted private selection and mandatory-mode refusal on an unsupported host, and replay the same inputs under varied schedules. Publish the checked loader and host assumptions, portable receipts, matrix fixtures and per-mode evidence. **G3 requires PX-30 through PX-37 integrated and green.**

## Wave 4 — production witnesses and handoff

### PX-40 · Idempotent external worker

**Depends on:** G3. **Owners:** `stdlib/{postgres,rabbitmq}.wrela`, `specs/machines/`, `cas_seed/machines/`, unprivileged adapters and `worker` suite.

- [x] Migrate the RabbitMQ/Postgres example using a logical processed-message view, durable deduplication key, correlated result events and a commit-before-ACK law. Separate request, durable success, ambiguous timeout, retry, duplicate delivery and externally assumed idempotence. Stable message identity is not a delivery tag. Demonstrate the two component guarantees discharge the declared assumptions where possible; publish what remains external.
- [x] **Live:** admit and execute both targets. Exercise duplicate delivery, reordering, deadlock, ambiguous commit, crash between commit and ACK, retry and target swap with a pending outbox. Check no premature ACK, no lost committed effect and no double logical write **under the declared sink contract**. Run real adapter/service integration for any advertised provider claim; keep deterministic fault experiments labeled DST. Report recovery and end-to-end cost separately.

### PX-41 · Lease service as a temporal witness

**Depends on:** G3. **Owners:** `specs/machines/lease_timer.wrela`, matching proof and DST fixtures, `lease` suite.

- [ ] Specify exclusivity, epoch validity, acceptance versus expiry and a triggered, bounded logical response. Prove safety without assuming prompt tick delivery; identify progress assumptions separately. A single authoritative clock/lease service is in scope, not distributed lease consensus.
- [ ] **Live:** admit both targets, test expiration at the boundary, stalled delivery, request reuse, recovery and migration, then run 1,000-tick deterministic replays with clock faults. Verify no stale holder is authorized after expiry or epoch invalidation and that pending progress is not reported as proved by simulation. Report deadline-monitor memory and service latency.

### PX-42 · Clean release and Hub compatibility checkpoint

**Depends on:** PX-40, PX-41. **Owners:** `verify.sh`, `lakefile.toml`, `lean/ci/WrelaCI/All.lean`, `scripts/{check_tcb_boundaries.py,tcb_manifest.json}`, `docs/`, `AGENTS.md`, `.audit/production-expansion.tsv`.

- [ ] Verify every new suite has already been registered and is in `--suite all`: `core-distilled`, `ir`, `wasm`, `wasm-simd`, `multicore`, `shared-regions`, `portability`, `scale`, `time`, `worker` and `lease` alongside prior suites. Register all required CI imports, theorem checks, declared trust inputs and documentation. Publish the actual support, evidence and migration matrices; keep unsupported, refuted and deferred claims visible.
- [ ] **Live:** from a clean checkout and store, run the common gates, `lake build WrelaCore WrelaTargets WrelaCI rv64_diff_runner wasm_diff_runner`, strict/self-test boundaries, `python3 tooling/wrela-intent/wrela_intent_solver.py --self-test`, clean-store re-admission, `--suite roundtrip`, and the full real suite. Repeat the old-store migration, target-only isolation and two-way replacement tests. No failed required pillars, unexplained oracle mismatches, hidden skips, regressions or broken repo documentation links.
- [ ] Publish measured results, remaining runtime assumptions and versioned public examples for capability queries, candidate selection, activation and recovery. Confirm downstream prerequisites below; flag any unreconciled Hub expectations before starting Hub implementation. **G4.**

## Measurement and failure policy

Performance numbers are experimental targets unless explicitly called gates. Do not treat absolute guesses about new proofs or a native-versus-QEMU speed ratio as correctness conditions. Preserve stricter existing repository or production gates. Do not change the workload, reduce the domain, or omit proof or persistence work to hit a number.

- **Reproducibility:** benchmark the same workload, seed, hardware, pinned engines and cache state on the parent baseline and candidate. Capture at least five cold samples for builds/admission and ten warmed runs for repeated tooling/runtime workloads. Record median, spread, peak RSS, fixture sizes and raw sample locations. For p99 claims use at least 1,000 measured events after warm-up and report sample count. Log cold start separately. Keep repeated measurements off the critical path of untrusted submissions.
- **Existing-path gates:** retain the 10 GiB peak-RSS ceiling for the guarded full suite at three jobs. Investigate cold `WrelaCore` or unchanged RV64 build/admission/DST median regressions over 10%, or unchanged non-generic checking/RV64 steady-state regressions over 5%. Repeat under controlled conditions. Block on repeatable unexplained regression; document any justified, explicitly budgeted baseline change before acceptance. Compare both with the immediate parent and the G0 baseline.
- **Parallelism gate:** on the same pinned host test `wasm_int_v1` and `wasm_simd128` each at 1, 2 and, where allocated, 4 workers; run RV64 at 1 and 2 as a reference. Match inputs, public outputs and total work. Record profile/plan digests, vector-path evidence, per-worker guest CPU time, process IDs, vCPU allocation, wall time, throughput, tail latency, queueing, RSS, failures and speedup vs the same profile at one worker. Warm engines first. For each multicore mode require overlapping execution on distinct schedulable CPUs and aggregate worker CPU time greater than elapsed time over a sustained CPU-bound interval, excluding compilation, admission, I/O wait and unrelated engine threads. Distinguish vCPUs from physical cores. Use a sufficiently large single request for split/join evidence. Never credit speedup to SIMD and multicore simultaneously without the separate baselines. Report which workloads actually benefit before changing default selection.
- **Shared-input gate:** compare the same fixed public matrix at 1, 2 and, when available, 4 workers with private replication and `shared_regions_v1`, scalar and SIMD. At 2+ workers require overlapping CPU work, at least two readers of the same nontrivial input bytes, one backing identity, and no per-worker catalog copies. Count end-to-end staging/copies, touched resident pages, aggregate proportional memory where available, per-worker scratch, outputs, padding, synchronization, throughput and tail latency. Cross-check allocation evidence with host measurements; summed RSS alone can double-count shared pages. With fixed input and total output, input backing bytes must stay one catalog as readers increase. Bound and report other costs separately. Require exact outputs, rejection and recovery equivalence. Publish regressions and crossover points rather than promising speedup or zero copies at every boundary.
- **Scaling gate:** with fixed-width replacements and matched workload, the largest map has 256× the entries of the smallest. Require the measured per-update p95 bytes crossing the host/guest boundary and p95 logical durable delta bytes to grow by no more than 4× between these sizes, alongside the no-full-scan/no-full-copy test. Count metadata and proofs. Report physical write amplification, compaction, checkpoint intervals, amortized bytes per update and replay time separately. A faster full rewrite does not pass. Freeze workload and measurement points at G0.
- **Initial tracking targets:** 200 ms per canonical round-trip, 50 ms per ten generic instantiations, 15 s sample IR admission, 60 s per 1,000 RV64 DST ticks and 2 ms median framing overhead for 1 MiB. Measure, explain misses and set evidence-based release budgets at G0. Record Wasm engine-specific timings, artifact size and maximum memory; no cross-target speedup floor. Report proof reuse using actual unchanged modules/theorem digests and target-specific proof effort.
- **No semantic tradeoffs:** proof, isolation, durability, ABI compatibility, obligation coverage, reproducible replay and exact bounds are mandatory regardless of measurement results. A negative test passes only for the intended reason, not a compilation failure, timeout, missing executable or unrelated rejection.

## Independent tracks and explicit deferrals

These items are **not** implied by G4. Open a separate scoped plan with its own proofs and gates when justified. Do not add their suites as required release dependencies until they have real implementations.

### D1 · Concurrent histories and distributed refinement

1. Define histories with invocation/response identity, incomplete operations and real-time order, parameterized by a sequential contract. Prove locality for disjoint objects under explicit hypotheses. Keep semantic definitions in `WrelaTargets.Domains.Linearizability`, reusable protocol proofs in `prooflib`.
2. Prove a crash-fault register with explicit quorum sizes, version order, write-back, network/adversary model and progress assumptions for arbitrary admissible `N,f`. Show intersection and availability; a node-count inequality alone is not a protocol proof.
3. Connect actual executable nodes, network events, replay and recovery to the abstract histories. Require verified binary correspondence and negative histories for stale reads and insufficient quorums.
4. Scope Byzantine protocols separately with precise fault, authentication, equivocation, quorum and liveness assumptions. Scope serializability and causal consistency separately; do not label them proved by linearizability. Preserve zero core imports and unchanged unrelated receipts.

### D2 · Reactive UI and additional domain semantics

- After G3, use a bounded widget tree, structural rendering laws, validated UTF-8, declared cursor bounds, logical ticks and a public scene/view contract. Keep rasterization, hardware presentation and transport out of the core. A `wrela-guid` sidecar sees only authorized public data; define the trusted input path before adding private fields. Verify deterministic frame hashes, sidecar crash isolation and absence of secret output. A 60-frame script is a functional smoke test, not a p99 benchmark. Measure at least 1,000 frames for a latency claim.
- Give unbounded stochastic processes, scheduler fairness, convergence probabilities and continuous domains their own semantics and evidence. Preserve existing compatible plugins. No silent equivalence between finite `Prob` and almost-sure liveness.

### D3 · Later profiles and native targets

- Level 4 (`wasm_threads` with general shared mutation) is deferred. PX-37 requires restricted shared backing under a distinct checked ABI. Overlapping accesses involving a write, guest atomics, wait/notify and guest thread management need separate synchronization, race, progress and observation laws. Neither Level 4 nor shared-memory capability is required on edge or private-ABI deployments.
- Revisit AArch64 or x86-64 individually after G4, on demonstrated deployment demand. Require a law-carrying target, scoped identity, loader/ABI proof, feature compatibility, host execution boundary, differential corpus, real-silicon evidence for native claims, and the same replacement test. Earlier Cortex-A76/QEMU and x86 host smoke probes are historical feasibility observations, not target proofs. No native ELF, CPU dispatch, native performance hurdle, weak-memory, extra hardware RNG or atomic parity work in the active DAG.
- Keep GPUs, floating-point semantics, blocking guest syscalls, general runtime closures and continuous transcendental math out of this core expansion. Advanced optimization/IR forks remain optional and untrusted.

## Hub handoff — G4 interface

`WRELA_HUB_PLAN.md` consumes this release after G4. Publish a machine-readable handoff with the G4 SHA, full kernel-input map, runtime and target identities, versioned bundle/receipt vectors, checked execution-plan interface, worker and memory-mode controls, PX-37 matrix fixtures, backing evidence and support matrix. Hub is a consumer, not a new admission authority. Native targets are not prerequisites.

| Hub consumer | Required integration |
|---|---|
| `HUB-0`, `HUB-1A`, `HUB-2A` | Pin G4. Self-host with Wasmtime or RV64/QEMU; verify scalar policy and registry against RV64. Use the SIMD mask batch as a real, separate, non-authoritative prefilter. No need to vectorize every scalar policy call. |
| `HUB-1B`, `HUB-1C` | Carry target, execution-plan, ABI, proof/receipt and trusted dependency closure through bundles and transparency. Validate on a clean independent client. Bound parallel admission by aggregate resources. |
| `HUB-2B`, `HUB-2C`, `HUB-2D`, `HUB-2E`, `HUB-3A`, `HUB-3B` | Discover two ISA families, two Wasm profiles and supported execution modes. Show effective worker count, selection evidence and reasons. Exercise replay, profile compatibility, saturation, self-hosted Level 3 lookup, private fallback and failover. |
| `HUB-3C`, `HUB-3D`, `HUB-4` | Protect all fixed kernel inputs, not just Lean. Test scalar and available SIMD paths on the actual edge host, with explicit permitted fallback. Verify the host binding, persistence and ownership semantics separately. No Linux sandbox, JIT timing or physical multicore claims based on edge concurrency. |

## Revision ledger

Original source fingerprint (SHA-256): `895cbe18c63789fceb575c480f4f4743c3d733e13a7a61d5888b8281a5418449`. Original `EXP-*` IDs below are historical references, not parallel work orders.

| Original | Disposition | Where and what changed |
|---|---|---|
| EXP-1A · TargetMachine, profiles, receipts | Split and reordered | PX-10, PX-20, PX-21, PX-30–31. Separate library migration, machine laws, identity/selection and scale; no mandatory zero-copy or global architecture enum. |
| EXP-1B · Generics and expand | Strengthened | PX-13–15. Canonical binding first, then broad authoring forms and independently checked elaboration; no implicit trust in expansion. |
| EXP-1C · ARM64 | Deferred | D3. Remove active ISA, weak-memory, QEMU/feature, ARM proof and hardware deliverables. |
| EXP-1D · x86-64 | Deferred | D3. Remove active variable-length ISA, native silicon, CPU-feature and profile deliverables. |
| EXP-1E · Wasm | Staged | PX-00, PX-23–24, PX-34. Scalar first, then required integer SIMD, three engines and a real isolated frame path. PX-37 adds restricted shared regions; general guest threads remain deferred. |
| EXP-2A · Distillation and stdlib | Split and expanded | PX-01, PX-10–16. Replace constructor quotas with preservation proofs, finite least fixed points, views, value/domain rules, declarative selection, frames, ownership, trace and source obligations. Classify the corpus; retain impossible RLE as a negative case. |
| EXP-2B · Multiarch admission | Replaced | PX-20–21, PX-24. Generic binding and scoped Wasm semantics, exact artifact and adapter evidence; no per-native-ISA Rust packagers. |
| EXP-2C · Serve and clock | Split | PX-26, PX-30–32, PX-35–37. RV64/Wasm, resident state, deltas, clock epochs, verified multicore plans and a restricted shared-region runner. |
| EXP-2D · Cluster DST | Expanded | PX-27, PX-32, PX-40–41. Real two-target replacement, correlation, fault evidence, pending liveness and separate assumption failures. |
| EXP-2E · IR and RV64 | Strengthened | PX-11, PX-22. Compositional proof obligations, two representations and measured sharing instead of a reuse percentage assumption. |
| EXP-2F · N-actor consistency | Independent | D1. History semantics → crash protocol → executable correspondence → separate Byzantine and other consistency work. |
| EXP-3A · ARM lowering | Deferred | D3. No ARM backend, family parity or live ARM requirement in the release. |
| EXP-3B · x86 lowering and 3× speed | Deferred | D3. Remove native lowering, native UI dependency and 3× gate; use same-workload measurements. |
| EXP-3C · UI, timer and bulk | Split | PX-31, PX-32, PX-41 keep bulk and lease witnesses; D2 moves UI out of the critical path. PX-40 adds the idempotent worker. |
| EXP-3D · Wasm lowering | Refocused | PX-25–27, PX-33–37. Shared algorithms, both representations, SIMD, parallel refinement and verified shared regions; no native timing or arbitrary shared mutation claim. |
| EXP-4 · Final integration | Distributed plus final gate | Register tests with each owner; PX-42 runs clean integration, evidence and migration checks and supplies the Hub handoff. |

**New cross-cutting work:** Wave 0 and its inventory; contracts A–D; five evidence gates in place of file-disjoint fan-out; two-way verified replacement; incremental-state scaling criteria; explicit support/assumption labels; staged future work and Hub reconciliation. Retain remote execution, hard tier rules, one review round, adversarial fixtures, real suites and telemetry. Nothing in this document is an admission receipt or an implementation result.
