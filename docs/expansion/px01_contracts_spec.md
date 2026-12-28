# PX-01 Normative Specification — Contracts A–D, Structural Caps, Tier 0A Round-Trip, PX-15 Witness Checking, and Gate Exit Plan

- **Work Package:** Wave 0 / `PX-01` (Slice 1A)
- **Branch / Base SHA:** `px/01-freeze-contracts` @ `14901a4`
- **Status:** Normative G0 Contract Freeze governing Waves 1–4 (`PX-10` through `PX-42`)
- **Machine-Readable Companion:** [`docs/expansion/px01_obligation_matrix.json`](px01_obligation_matrix.json) (`schema_version: "wrela.px01_obligation_matrix.v1"`)
- **Upstream Baselines:** [`docs/PRODUCTION_EXPANSION_PLAN.md`](../PRODUCTION_EXPANSION_PLAN.md), [`docs/expansion/px00_inventory.md`](px00_inventory.md), [`docs/expansion/px00_feasibility.md`](px00_feasibility.md)

## 0. Scope, Invariants, and Live-Codebase Alignment

1. **Frozen `wrela/` Contract Untouched in `PX-01`:** `wrela/GRAMMAR.md` (SHA-256 `5080ee16b572b605e60dae1d9d98777758fdc086d3d41dd129abfeba9c5e8f65`) and `wrela/defaults.wrela` (SHA-256 `a2913ebda207618db61390de448f3665e7a34b81961826b7a4b5f91a1b46ffa8`) are strictly unmodified at G0. Canonical grammar/wire updates land explicitly in `PX-13` with versioned domain separation.
2. **Collision-Free Identity Versioning (Live Codebase Audit):** Inspection of the post-separation baseline (`14901a4`) confirms that `wrela.behavior.v2` / `wrela.deploy.v2` (`tooling/wrela-spec/src/canonical.rs`), `wrela.behavior.v3` / `wrela.deploy.v3` (`tooling/wrela-spec/src/canonical.rs`, `tcb/wrela-admit/src/lex_roundtrip.rs`), and `ReceiptBody` `schema_version = 3` (`tcb/wrela-admit/src/cas_write.rs`) are **already live**. Per Contract C (*"A new encoding gets a new domain/version and compatibility vectors, not a silent rehash"*), this specification freezes:
   - New Wave 1 declarative relational wire domains: **`wrela.behavior.v4`** and **`wrela.deploy.v4`** (preserving `v2` and `v3` read-only compatibility).
   - New Wave 2 multi-target/execution-plan receipt schema: **`ReceiptBody` `schema_version = 4`** (preserving `schema_version = 2` and `schema_version = 3` RV64 receipts read-only).
   - New Wave 2 compatibility-scoped install record schema: **`InstallRecord` `schema_version = 3`** (current live codebase uses `schema_version = 2`, so `v3` is collision-free).
   - New identity domains: **`TargetId`** (`wrela.target.v1`), **`ExecutionPlanId`** (`wrela.exec_plan.v1`), **`MemoryMode`** (`private_v1` | `shared_regions_v1`), **`SpecStdlibManifest`** (`wrela.spec_stdlib_manifest.v1`), **`ProoflibManifest`** (`wrela.prooflib_manifest.v1`), and **`ElaborationWitness`** (`wrela.elab_witness.v1`).
3. **Operator Performance Gate Waiver (2026-12-28):** G0-baseline performance comparison gates (`PX-00` Slice 0B baseline benchmarking and subsequent G0-baseline regression comparisons) were explicitly waived by the operator. **All** functional, security, 10 GiB guarded-suite peak-RSS ceiling, scaling (`<= 4x` over `256x` map entries), parallelism (real multi-CPU overlap), and shared-input (`1x` catalog backing, zero per-worker catalog copies) gates remain mandatory and unmodified.

---

## 1. Contract A — Declarative Meaning

### 1.1 Core Semantic Basis & Normative Desugaring Table

The trusted semantic core (`WrelaCore`, Tier 0A) models specifications over typed mathematical values, relations, and observations using three core semantic forms:

1. **`transition`** — A relational state transition system `(S, In, Reply, Eff, Init, Domain, Accept, Step, Inv, Extern, Recover, Obs)` where:
   - `Init : S -> Prop` characterizes valid initial logical states.
   - `Domain : S -> In -> Prop` defines well-formed inputs (distinct from business acceptance).
   - `Accept : S -> In -> Prop` defines the exact two-sided business acceptance predicate (`accept iff P`).
   - `Step : S -> In -> S -> Reply -> List Eff -> Prop` relates pre-state and admitted input to legal post-state, reply, and exact ordered effect sequence.
   - `Inv : S -> Prop` is preserved by `Init` and every legal `Step`.
   - `Extern`, `Recover`, and `Obs` (trace, two-run hyperproperty, finite distributional) bind external contracts, crash/recovery cuts, and observation projections.
2. **`birel`** — A bidirectional relation `(A, B, Rel, DomFwd, DomInv, CanonFwd, CanonInv, RejectFwd, RejectInv)` requiring:
   - `Rel : A -> B -> Prop` with explicit forward domain `DomFwd : A -> Prop` and inverse domain `DomInv : B -> Prop`.
   - Canonical target subsets `CanonFwd : B -> Prop` and `CanonInv : A -> Prop`.
   - Clean bounded rejection outside `DomFwd` / `DomInv` (never traps or UB).
   - Round-trip laws proved on the actual implementations (`∀ a, DomFwd a → Rel a (fwd a) ∧ inv (fwd a) = ok a`, and symmetrically for `DomInv` when declared). Lossy normalizations are **never** forced into bijections; use `transition` or an explicit partial `birel` with exact rejection domain.
3. **`compose`** — Linked sub-contracts `(Children, Routes, GlobalInv, VisibleEvents, HiddenEvents, MaxHops, FailureMode)`:
   - Synchronous composition preserves bounded depth-first deterministic routing (`MaxHops <= 16`), exact ordered visible effects, and atomic product-state rollback on any routed child rejection or hop overflow.
   - Asynchronous delivery (`async` / `Chan`) is a distinct contract with explicit channel assumptions and buffering bounds; it never silently aliases synchronous `compose`.

Pure `let`, `if ... then ... else ...`, exhaustive `match`, and structurally decreasing `fold` remain first-class expressions. Imperative statement execution (`next` mutation sequences, stateful loops) is retired from the trusted specification path in `PX-16` only after the obligation preservation matrix passes (untrusted compiler internals are unaffected).

| Surface Form | Core Target | Normative Desugaring Obligation |
|---|---|---|
| `spec` (pure function) | `transition` | `S = Unit`, `Init = (fun _ => True)`, `effects = []`, `Accept = Domain` unless explicit `Result` rejection is declared. |
| `machine` | `transition` | Product of declared logical durable/ephemeral fields; each `on` handler maps to a tagged branch of `(Domain, Accept, Step)` with closed default frames and `effects = []` unless `emit` is declared. |
| `stream` | `transition` | `transition` over chunk inputs plus a separate **productivity** obligation (`∀ s chunk, Domain s chunk → ∃ s' out, Step s chunk s' out []` with finite bounded progress), strictly independent of any numeric step budget in `DeployId`. |
| `protocol` | `transition` | `transition` with explicit `phase` sum-state and role-authentication guards; out-of-phase or wrong-role transitions reject cleanly with unchanged state and `effects = []`. |
| `relate` / `codec` | `birel` | Single bidirectional relation with forward/inverse domains, canonicality predicates, explicit bounded rejection, and round-trip proofs on the actual compiled forward and inverse artifacts. |
| `compose` | `compose` | Product state of children, acyclic/hop-bounded deterministic event routing (`max_hops <= 16`), global invariant, explicit exposed/hidden event projection, atomic rollback on rejection. |
| `crn` | `WrelaTargets.Domains.PopulationCrn` | Explicit multiset reaction rules, stoichiometry/mass-conservation laws, and stochastic/fairness scheduling semantics in Tier 0B; **never** desugared as a renamed deterministic `transition`. |
| `Bytes[min..max]` | `Seq<U8>[min..max]` | Certified elaboration; UTF-8 strings add canonical scalar validity predicate (rejects overlong encodings, surrogates `0xD800..0xDFFF`, scalars `> 0x10FFFF`). |
| `Set<T>[maxCap]` / `Bag<T>[maxCap]` | `Map<T, Unit>[maxCap]` / `Map<T, U64>[maxCap]` | Certified elaboration with canonical key ordering; `Bag` counts strictly positive (`count >= 1`). |
| `Option<T>` / `Result<T, E>` | Canonical 2-variant `enum` | Tag `0 = None / Ok`, Tag `1 = Some / Err` (wire tags frozen per ABI version). |
| `Fixed<S>` | Refined `I64` (`raw / S`, `S >= 1`) | Certified elaboration to exact scaled integer arithmetic with explicit overflow guards; `S = 0` rejected at typecheck and Tier 0. |

### 1.2 Complete Type & Error Table

Zero IEEE-754 floats exist anywhere in Wrela (`1.5`, `1e-3`, `NaN`, `-0.0` are lexical errors). Zero arena, malloc, or raw DMA pointer types exist in Tier 0A core.

| Type | Mathematical Domain & Canonical Representation | Arithmetic, Overflow & Edge-Case Semantics | Wire / Boundary Rejection Rules |
|---|---|---|---|
| `Int` | Unbounded mathematical integer `ℤ` (spec-only unless bounded by refinement or proved finite encoding at ABI boundary). | Exact mathematical `+`, `-`, `*`, `<`, `<=`; Euclidean or explicit truncated `/` and `%` require divisor `!= 0`. Zero overflow. | Unbounded `Int` directly on an executable ABI boundary is rejected unless bounded by a refinement or proved finite codec. |
| `Rat` | Exact rational `p / q` with `p ∈ ℤ`, `q ∈ ℤ_{>0}`, `gcd(|p|, q) = 1`; sign always carried on numerator `p`; `0` canonicalized as `0 / 1`. | Exact rational `+`, `-`, `*`, `/`; division by `0/1` is an evaluation/domain error (must be proved guarded). | Reject `q <= 0`, non-coprime `(p, q)` (`gcd(|p|, q) != 1`), non-zero denominator with `p = 0` (`q != 1`), or out-of-range wire bounds. |
| `BitVec<W>` | Fixed-width bitvector of `W` bits (`1 <= W <= 256`). | Explicit modular `+`, `-`, `*` mod `2^W`; bitwise `&`, `|`, `^`, `~`; shifts mask count by `s mod W` (explicitly named `shl_mask`/`shr_mask`); unsigned `/` and `%` require divisor `!= 0` (must be guarded). | Wire width must equal `ceil(W / 8)` bytes; unused high padding bits in the top byte must be `0` (non-zero padding rejected). |
| `U64` | Unsigned 64-bit integer `[0, 2^64 - 1]`. | Under `core no_silent_overflow = true`: `+`, `-`, `*` in v4 relational specs are exact and require result `∈ [0, 2^64 - 1]` (silent wrap forbidden unless explicit `BitVec<64>` or `wrapping_*` op). Division/rem by `0` is a domain/proof error (legacy v2/v3 total `a/0=0, a%0=a` preserved strictly under `v2`/`v3` domains). Shift count requires `0 <= s < 64` (unless explicit masked shift). | Little-endian 8-byte wire encoding. |
| `I64` | Two's-complement signed 64-bit integer `[-2^63, 2^63 - 1]`. | Exact arithmetic with explicit overflow guards on `+`, `-`, `*`, unary `-INT64_MIN`, and `INT64_MIN / -1` (all forbidden without guard; `INT64_MIN / -1` traps on Wasm and overflows `I64`). Truncated signed remainder `INT64_MIN % -1 == 0` (non-trapping, explicitly distinguished from `/`). Division/rem by `0` forbidden without guard. Shift count requires `0 <= s < 64`. | Little-endian 8-byte two's-complement wire encoding. |
| `U8` | Unsigned 8-bit integer `[0, 255]`. | Exact arithmetic with overflow guards on `+`, `-`, `*`; div/rem by `0` forbidden; shift count requires `0 <= s < 8`. | Single raw byte. |
| `Bool` | `{false, true}`. | Short-circuiting or pure total boolean ops (`!`, `&&`, `||`, `->`, `<->`). | Canonical byte `0x00` (`false`) or `0x01` (`true`); any byte `>= 2` rejected on decode. |
| `Unit` | Singleton `{()}`. | Trivial equality. | 0 payload bytes. |
| `Fixed<S>` | Scaled exact rational `raw / S` with `raw : I64`, constant integer scale `S >= 1`. | `S = 0` rejected (`FixedScaleZero`). `+`/`-` check `I64` overflow; `*` computes exact `(a.raw * b.raw) / S` with explicit rounding/truncation & overflow guard; `/` requires `b.raw != 0` and checks `(a.raw * S) / b.raw` overflow. Never double-scales. | Little-endian 8-byte `raw : I64`; out-of-refinement-range values rejected. |
| Products (`struct`/tuple) | Ordered Cartesian product `(T1, ..., Tk)`. | Field projection `x.f` total on well-typed values; structural equality componentwise. | Canonical concatenation in declared field order; total encoded byte length checked against frame limit. |
| Sums (`enum`) | Tagged disjoint union `C_0(T_0) \| ... \| C_{k-1}(T_{k-1})`. | Exhaustive `match` mandatory; non-exhaustive matches rejected at check & Tier 0. | Canonical `u32`/`u8` discriminant `0..k-1` followed by payload; unknown discriminant rejected. |
| `Seq<T>[min..max]` | Bounded ordered sequence, `0 <= min <= max` (`max <= profile_cap`). | Indexing `xs[i]` requires `0 <= i < len(xs)`. Slice `xs[lo..hi]` requires `0 <= lo <= hi <= len(xs)`. `concat(a, b)` requires `len(a) + len(b) <= max` (checked arithmetic). Out-of-bounds index, inverted slice (`lo > hi`), or length overflow is a domain/proof error — never silent clamp, empty slice, or wrap. | Length prefix `u32` (must satisfy `min <= len <= max`) followed by `len` canonical elements; total byte size checked. |
| `Map<K,V>[maxCap]` | Finite partial function `K ⇀ V` with cardinality `<= maxCap` (`maxCap >= 1`, no global 4-slot limit). | `K` must have canonical equality and strict total order `cmp_K`. Lookup `m[k]` requires `k ∈ dom(m)` (or total `get(m, k) -> Option<V>`). Insert when `size(m) == maxCap ∧ k ∉ dom(m)` MUST be explicitly handled via `accept iff` / `Result` rejection (overwrite of existing `k ∈ dom(m)` preserves size). | Interchange encoding: `u32` entry count `<= maxCap` followed by `(K, V)` pairs in **strictly ascending canonical key order** (`k_0 < k_1 < ... < k_{n-1}`). Duplicate or unsorted keys rejected on decode. Total encoded bytes checked. |
| Bounded recursive `enum` | Strictly positive inductive algebraic data type with explicit `(max_nodes, max_depth)` bounds (`max_depth <= 32`). | Exhaustive `match` and structurally decreasing `fold` only (no general unbounded recursion). | Canonical **preorder** encoding: node discriminant tag + fixed child arity, serialized recursively left-to-right. Rejects cycles, trailing bytes, `nodes > max_nodes`, or `depth > max_depth`. |
| `linear T` | Resource-tracked value carrying a unique logical resource identity. | Disjoint resource-identity balance (Section 1.4). Logical inspection does not consume/transfer ownership. | Transfer across ABI binds exact ownership handoff; rejected transitions restore ownership; forged/duplicated/dropped IDs rejected. |
| `secret T` | Confidentiality-labeled value; cannot flow into public outputs, branches, addresses, or variable-latency operands except via named release projections. | Termination-sensitive two-run noninterference (`DeclassifyingNI`). | Stored exclusively in `0600` `SECRET_STATE_BASE`; strictly absent from TCP replies, `--out-log`, telemetry, shadow pipes, and replay slices. |
| `Dist<T>` | Finite discrete distribution (`FinDist T`) with exact `Rat` weights `w_i > 0` and `Σ w_i = 1`. | `prob(P)` and `expected(f)` evaluate exact rational sums over support. | Empty support, negative/zero weight entries in canonical support, or `Σ w_i != 1` rejected. |
| `Spec<L>` | Stratified quotation of a behavioral contract at reflection level `L : Nat`. | Quotes **behavior only** (`BehaviorId` / canonical behavior TLV — strictly excludes `DeployId` and budgets). Satisfaction/refinement predicates enforce strict level descent `L_inner < L_outer`. | Self-referential or equal/upward level reflection (`L_inner >= L_outer`) rejected (`StratificationViolation`). |
| Refinements & dependent bounds | `type T = Base where P(self)`; `Matrix<T,R,C> = Seq<Seq<T>[C]>[R]`. | Hygienic lexical scoping over parameters or earlier inputs only; executable code may NOT be passed as a type constraint. Must prove `P` is well-defined (no division by zero/OOB inside `P`) and required inhabitance. | Violating a refinement on input is outside `Domain` (ABI malformed-input rejection), strictly distinct from a recoverable business `Result::Err` on a well-formed input. Never shrink `Domain` by silently swallowing predicate errors. |

### 1.3 Finite Recursion (Least Fixed Points)

Declarative recursive relations take the form:

```wrela
least relation R(x1 : T1, ..., xk : Tk) {
  clause_1 or clause_2 or ...
}
```

1. **Syntactic Positivity:** Every recursive occurrence of `R` (or mutually recursive member in an SCC) MUST appear in a **strictly positive** position: permitted only under `&&`, `||`, and `exists`. Recursion is **strictly rejected** under `!`, on the left-hand side of `->`, anywhere under `<->`, inside antitone tests (e.g., `count(y : R(x, y)) <= c`, `forall y : R(x, y) -> ...`), or inside unproved aggregates (`sum`, `min`, `max` over `R`).
2. **Finite Carrier & Growth Bound:** Every argument type `T_i` must have a proved finite cardinality `|T_i|`, yielding finite fact universe `|D| = Π |T_i|`. The step operator `F : Set D -> Set D` is proved monotone (`A ⊆ B → F A ⊆ F B`). By Knaster-Tarski / Kleene iteration over finite `D`, `lfp F = F^{|D|}(∅)` stabilizes in at most `|D|` strict additions.
3. **Semantic Bound, Not an Evaluation Algorithm:** `|D|` is a mathematical termination/soundness bound, **not** an instruction to enumerate `D` or run fixed-fuel iteration. Implementations may use BFS, DFS, union-find, or witness certificates proved equivalent to `lfp F`. Silent depth cutoffs or arbitrary runtime fuel caps that drop reachable facts are forbidden.
4. **Induction Principle:** `∀ S : D → Prop, (∀ d, F S d → S d) → (∀ d, lfp F d → S d)`.
5. **Cycles & Reflexivity:** Cyclic input graphs are **valid inputs** whose least fixed point is well-defined and finite. Nonempty transitive closure `path(a,b) := edge(a,b) ∨ ∃ m, path(a,m) ∧ edge(m,b)` does not imply `path(a,a)` unless a directed cycle through `a` exists; reflexive closure adds `a == b` explicitly.

### 1.4 Default Frames, Conservation, Ownership, and Release Projections

1. **Two-Sided Acceptance vs Domain vs Trap:**
   - Every handler has `(Domain(s, inp), Accept(s, inp))`.
   - `accept iff P` is **two-sided**: whenever `Domain(s, inp)` holds, the implementation MUST return `Ok` if `P` holds and `Err` if `¬P` holds. A single reachable success never licenses rejecting other valid inputs (`partial_vacuous` blocked).
   - Predicate evaluation errors, integer overflow, memory/step exhaustion, malformed ABI frames, or ISA traps are **execution/domain faults**, NEVER legal business rejections (`Result::Err`).
   - Totality on `Domain` and per-handler reachable success/rejection witnesses (`NonVacuous`) are mandatory.
2. **Closed Frames & Default Effects:**
   - Every state variable NOT listed in `changes only ...` is implicitly constrained by `v' == v`.
   - Every variable listed in `changes only ...` must be constrained by an `ensure` clause or an explicit permitted choice (`choose any`).
   - Effects default to `[]` (empty). Accepted transitions must emit the **exact** declared effect sequence in order. Rejected transitions preserve all state and linear ownership and emit `[]`.
   - All `wrela/defaults.wrela` `core` flags (`deterministic_total`, `no_silent_overflow`, `atomic_snapshot`, `exact_effect_order`, `verified_replacement_only`, `non_vacuous_required`) and default flags (`durable_on_ack`, `bit_exact_views`) remain active.
3. **Relational Conservation & Monotonicity:**
   - `conserve sum(expr)` expands to **exact mathematical integer equality** (`ℤ`/`ℕ`) `sum(before) == sum(after)` across every covered transition — never modular `U64` equality and never a reflexive single-state tautology (`sum(bal) == sum(bal)`).
   - Authorized mint/burn transitions are excluded from strict conservation only when explicitly annotated with their exact delta (`conserve sum(bal) + minted - burned`).
   - Standard derived relational modifiers: `unique(f)`, `preserves(P)`, `nondecreasing(e)` (`e' >= e`), `nonincreasing(e)` (`e' <= e`).
4. **Linear Ownership (Disjoint Resource-Identity Balance):**
   - Ownership is a **disjoint multiset/set identity conservation law**, NOT syntactic mention counting:
     $$\text{Before} \uplus \text{LinearArgs} \uplus \text{AuthorizedCreate} \;=\; \text{After} \uplus \text{LinearReturns} \uplus \text{Transfers} \uplus \text{AuthorizedDestroy}$$
   - Read-only inspection of a linear handle in a predicate does not consume or transfer it.
   - Prohibits aliasing, duplication, silent loss/drop, forged resource identities, and cross-epoch reuse. Rejection restores all input linear resources to their pre-call owners.
   - Law applies uniformly across nested sums, collections, `match` arms, `compose` routing, crashes, and recovery.
5. **Release Projections & Termination-Sensitive Two-Run Noninterference:**
   - Secrecy declassification is declared solely as a **named release projection** attached to an authorized accepted transition, naming the event, audience, and exact released expression (e.g., `release winner_only on close() accepted to public = argmax_winner(bids)`).
   - Mandatory obligation: termination-sensitive two-run noninterference (`DeclassifyingNI` over the target's `ObservationModel`): for any two runs with equal public inputs, equal public initial state, and equal permitted release projections, both runs have identical termination behavior, identical public post-state, identical public replies, identical public effect sequences, identical trace lengths, identical observable costs/control/memory-access traces, and identical recovery projections.
   - Zero secret information may be released on earlier calls, rejected calls, or traps.

### 1.5 Abstract State, Derived Views, Declarative Selection, and Approximation

1. **Three-Layer State Separation:**
   - **Durable logical facts:** authoritative abstract state defining `BehaviorId` and cross-target canonical checkpoints.
   - **Derived `view`s:** pure functions of logical facts or accepted event history (e.g., `view total(k) = sum(e.diff for e in accepted.entries where e.key == k)`). Views impose zero mutable storage or history-scan requirement on the runtime path.
   - **Private resident representations:** implementation-private indices/bitsets/trees/summaries proved equivalent to the logical state and views via an abstraction relation at initialization, after every delta, and after restart (reusing `WrelaCore.Core.DataAndStreams.dbsp_group_incremental_eq` for keyed streams).
2. **Declarative Selection (`best`):**
   - Form: `best { x : T where P(x) minimize/maximize key(x) tie <lexicographic | smallest | largest | any | unique> }`.
   - Requires a proved finite/bounded feasible domain `{ x : T | P(x) }`, optimality (`∀ y, P(y) → key(res) <= key(y)`), and exact tie-breaking.
   - **Empty domain policy:** Every `best` expression MUST explicitly handle emptiness via `Option<T>` (`None` when infeasible) or a named rejection variant (`Result<T, Empty>`). Evaluating `best` over an unconstrained potentially empty set without an explicit empty handler is rejected at check and Tier 0.
   - Existential witnesses (e.g., an optimal path when the public output is `(distance, hops)`) may be hidden under an existential quantifier so implementations need not materialize paths unnecessarily.
3. **Approximation vs Deployment Optimization:**
   - `ensure feasible(result) && cost(result) <= (p / q) * optimum` (requiring a proved nonempty, nonnegative minimization domain) is part of **`BehaviorId`**.
   - `deploy optimize ...` selects a lower-cost verified implementation satisfying that exact same behavioral contract and affects **only `DeployId`**. Neither silently alters the other.

---

## 2. Contract B — Traces, Assumptions, Time, and Probability

### 2.1 Assume-Guarantee Port Schema

1. **Port Declaration:** Every `extern port` declares:
   - Typed inbound `event` signatures (from environment to machine).
   - Typed outbound `effect` / request signatures (from machine to environment).
   - Explicit `correlation_key` fields linking responses to prior requests.
   - Admissible `assume` clauses over traces.
2. **Admissible vs Forbidden Assumptions:**
   - **Permitted:** Constraining an external reply conditional on a prior visible outbound request (e.g., `always(pg_commit_result(tx, Committed) -> happens_before(pg_commit(tx), pg_commit_result(tx, Committed)))`).
   - **Strictly Forbidden:** Any assumption that (a) forces the machine to emit an effect, (b) asserts an internal state invariant of the machine, (c) asserts that a handler accepts/succeeds, or (d) discharges `NonVacuous`.
   - Every assumed environment must have a proved **admissible environment witness** (non-empty set of legal environment traces with compatible continuations).
3. **Composition, Non-Circularity & Hiding:**
   - When connecting supplier port `A` to consumer port `B`, admission requires proving that `A`'s guarantees discharge `B`'s assumptions under the shared event projection.
   - Circular assume-guarantee reasoning (`A` assumes `B` while `B` assumes `A`) is rejected unless accompanied by a proved well-founded progress induction (time-lagged or causal rank descent).
   - Internal routed events may be hidden **only after** assume-guarantee discharge succeeds.
   - Visible event ordering, duplicate deliveries, causal dependencies, and durable commit boundaries are preserved: emitting `pg_commit(tx)` is distinct from receiving `pg_commit_result(tx, Committed)`; an outbox alone never establishes an exactly-once external receiver contract.
   - All undischarged external assumptions are surfaced explicitly in CLI/JSON with `[ASSUMED]` badges.

### 2.2 Logical Time, Deadlines, Clocks, and DST Monitors

1. **Trace Temporal Operators (Never Immediate Booleans):**
   - `Always(P)`: `∀ t >= 0, P(trace, t)`.
   - `Eventually(P)`: `∃ t >= 0, P(trace, t)`.
   - Strong `Until(P, Q)` (`P until Q`): `∃ k >= t, Q(k) ∧ ∀ j ∈ [t, k), P(j)` (requires `Q` eventually occurs).
   - Weak `WeakUntil(P, Q)` (`P weak_until Q`): `(P until Q) ∨ Always(P)` (explicitly distinct keyword in grammar).
   - Bounded response `whenever trigger(k): within K ticks response(k)`:
     - **Deadline inclusivity:** Counts **subsequent** logical ticks after the trigger step `t_0`. Response at step `t_r` satisfies the obligation iff `t_0 <= t_r <= t_0 + K` (inclusive of responses arriving during tick `t_0 + K` before that tick closes).
     - **Correlation:** Matched strictly by declared `correlation_key` `k`; a response for `k' != k` never satisfies `k`.
     - **Key reuse:** Re-triggering an already-pending `k` is either rejected by handler acceptance or scoped to unique `(k, seq)` pairs; ambiguous reuse is rejected.
     - **Cancellation:** Closes a pending obligation only if explicitly enumerated in the clause (e.g., `until released_or_expired(key, epoch)`).
     - **Simultaneity:** If `trigger(k)` and `response(k)` occur in the same logical transition with `trigger` causally preceding `response`, `t_r - t_0 = 0 <= K` satisfies the bound; same-step trigger + cancel follows declared clause priority.
     - **Terminal traces & restart:** An unresolved obligation at the end of a finite trace is `pending` (never `satisfied`). Process restart persists all pending deadlines, correlation keys, last accepted clock sample, and `clock_epoch` atomically with durable state.
2. **Time-Domain Separation:**
   - Logical transitions, delivered ticks, and explicit external clock port inputs belong to **`BehaviorId`** (time is modeled as a typed `extern port`, never a CPU register or primitive value type).
   - Instruction step budgets, physical wall-clock SLAs (`ms`/`us`), jitter bounds, and optimization preferences belong strictly to **`DeployId`**.
   - Stream productivity belongs to **`BehaviorId`**, independent of numeric step budgets.
3. **Clock Epoch & Regression Policy:**
   - A nondecreasing clock may stall; timed liveness/progress requires explicit tick-delivery and clock-advancement assumptions (`[ASSUMED]`), separated from safety (`no expired lease authorizes use` holds unconditionally even if ticks stall).
   - Persist `(last_accepted_clock_sample, clock_epoch)` atomically on every committed state transition.
   - **Same-epoch regression (`sample < last_accepted_clock_sample`):** **Reject** the event cleanly; clamping to `last_accepted_clock_sample` is forbidden as proof of elapsed time.
   - **Epoch change (host reboot or migration):** Immediately suspend time-based authority grants until an explicit proved recovery/revalidation policy executes. Never compare monotonic samples from different epochs.
4. **Finite DST Monitor 3-Valued Semantics:**
   - Over any finite simulated trace, every temporal obligation evaluates to a 3-valued verdict: **`satisfied` | `violated` | `pending`**, paired with a **separate** `assumption_violated : bool` flag (and violation witnesses).
   - An unseen future event in a finite trace yields `pending` — never `satisfied` and never `[PROVED]`.
   - Live monitors must use bounded state (or a proved sufficient summary).

### 2.3 Choice vs Adversary vs Finite `Dist<T>`

| Construct | Semantic Quantification | Required Proof / Evidence |
|---|---|---|
| `choose any` / `tie any` | Existential permitted choice per implementation | Chosen output satisfies contract; fixed implementation replays deterministically given identical complete exogenous inputs; zero implied fairness or probability. |
| Adversarial input / fault / retry | Universal (`∀`) over all permitted inputs, tapes, retries, and fault schedules | Safety holds for every admissible adversary behavior; never replace an adversary with a convenient distribution. |
| `sample`, `Prob(P)`, `Expected(f)` | Finite discrete distribution (`WrelaCore.Core.HyperProbReflect.FinDist`, `probOf`, `expectedSteps`) | Exact rational weights (`w_i > 0, Σ w_i = 1`), explicit support & independence assumptions, pairwise/run entropy alignment for hyperproperties, and **entropy realization proof** (pushforward/coupling showing the binary induces the exact declared output measure under the bounded host entropy ABI — identical support is insufficient). Required safety and termination proved independently of probabilities. |

- **Declared Law vs Budget:** The output probability law belongs to `BehaviorId`; `expected_steps` belongs to `DeployId`. Bounded entropy enters strictly through the host ABI (recorded for replay; never hardware RNG instructions in Wasm).
- **Mandatory Explicit Rejections (before admission, never silently approximated):**
  1. **Exact uniform thirds (`1/3, 1/3, 1/3`) on a fixed finite fair-bit tape:** Impossible because `3` does not divide `2^k` for any finite bit-length `k`. Must be rejected as incompatible/refuted unless a compatible entropy source or explicit tolerance/rejection contract is declared. Never round, bias, or retry without a proved termination bound.
  2. **Unbounded `Prob(eventually(P))` over an infinite process:** Not expressible in finite `Dist<T>`. Rejected pre-admission as `unsupported_diagnostic` (deferred to independent track D2); never silently substituted with a bounded horizon.

---

## 3. Contract C — Source Authority, Two Libraries, Identities, Caps, Round-Trip, and PX-15 Witness Checking

### 3.1 Official `stdlib` vs Open `prooflib` and Locked Migration

| Dimension | Official `stdlib` (The What) | Open `prooflib` (The How) |
|---|---|---|
| **CAS Head & Slot** | `.cas/heads/stdlib` (`HeadSlot::SpecStdlib`, `InstallKind::SpecStdlibHead`) | `.cas/heads/prooflib` (`HeadSlot::Prooflib`, `InstallKind::ProoflibHead`, `--prooflib`) |
| **Manifest Record** | `record_type: "spec_stdlib_manifest"`, `schema_version: 1`, domain `wrela.spec_stdlib_manifest.v1` | `record_type: "prooflib_manifest"`, `schema_version: 1`, domain `wrela.prooflib_manifest.v1` |
| **Source Root & Authority** | `stdlib/` — Wrela-maintained official namespace only (third parties publish under distinct identities, never official names) | Open submissions: competing IRs, proof DAGs, lemmas, compilers, binaries (only 6-kernel-verified artifacts enter `.cas/`) |
| **Impact on `BehaviorId`** | Transitive imported **semantic digests** pinned into `BehaviorId`; raw source digests, origin, version, and lock graph stored separately for provenance | **Zero** impact on `BehaviorId`; recorded strictly in receipt provenance. Later `prooflib` updates never invalidate prior receipts. |
| **Trust / Isolation Invariant** | Unrelated package edits, label changes, or formatting edits never invalidate customer `BehaviorId`s. | Transitive `WrelaTargets` dependencies used by a proof remain bound in `target_cone_id`. A `prooflib` module may never substitute the final constitutional theorem goal. |

**Locked Crash-Recoverable Migration from Legacy Proof `heads/stdlib` (`PX-10`):**
1. Legacy stores hold a distilled Lean proof library at `.cas/heads/stdlib` (`ChecksummedHead` under `wrela.cas.head.v1` -> `InstallRecord` `schema_version = 2`, `kind = "stdlib_head"` -> `ReceiptBody` `kind = "stdlib_admission"` -> `StdlibManifest` `record_type = "stdlib_manifest"`, `schema_version = 2`).
2. Migration acquires an exclusive OS flock at `.cas/.migration.lock`, writes an atomic migration journal outside `.cas/objects/`, verifies the existing `stdlib_head` install chain and 6-kernel receipt, writes the migrated `ProoflibManifest` and `InstallRecord` (`kind = "prooflib_head"`, preserving `prev_record_digest` lineage) to `.cas/heads/prooflib` (`fsync` + dir-`fsync`), and only then atomically clears or replaces `.cas/heads/stdlib` with `kind = "spec_stdlib_head"` (`fsync` + dir-`fsync`).
3. **Anti-Aliasing Fail-Closed Rule:** All CAS readers check `(InstallKind, record_type, schema_version)`. A legacy `stdlib_head` / `stdlib_manifest` is **never** interpreted as a `SpecStdlibManifest`. Mixed, orphaned, or partially migrated heads fail closed with explicit recovery diagnostics until migration completes.
4. Loose sibling `vocab_*.wrela` filesystem discovery is retired in `PX-16` only after all imports are migrated and pinned via `SpecStdlibManifest`.

### 3.2 Normative Identity Definitions & Versioned Domain Registry

| Identity / Record | Normative Domain / Schema Version | Legacy Preserved | Bound Inputs | Strictly Excluded |
|---|---|---|---|---|
| `CoreKernelId` | `wrela.kernel_id.v4` | — | Tier 0A files (`lean/core/**`, `tcb/wrela-admit/src/**`, `wrela/**`, fixed manifests, `.cargo/config.toml`) | Tier 0B targets, Tier 1 runtime, Tier 2A/2B tooling, Tier 3 proofs |
| `TargetConeId` | `wrela.target_cone.v1` | — | Transitive `lean/targets/WrelaTargets/**` modules imported by `Challenge.lean` | Unrelated `WrelaTargets` modules, `WrelaCI` |
| `RuntimeId` | `wrela.runtime_id.v1` | — | Tier 1 `runtime/wrela-serve-core/src/**` + pinned Wasm adapter/driver identities (Waves 2–3) | Proof receipts, `.cas/` artifacts |
| `BehaviorId` | **`wrela.behavior.v4`** | `wrela.behavior.v2`, `wrela.behavior.v3` | `wrela/defaults.wrela` + canonical behavior TLV (`wrela.canon_tlv.v4`) + sorted transitive imported `SpecStdlib` semantic digests | Target, memory mode, implementation, private rep, `prooflib`, deploy budgets/SLAs, comments, whitespace, labels |
| `DeployId` | **`wrela.deploy.v4`** | `wrela.deploy.v2`, `wrela.deploy.v3` | `BehaviorId` + normalized deploy TLV (resource limits, target/profile constraints, `MemoryMode`, worker bounds, physical SLAs, host policies, optimization goals) | Winning binary digest, accidental host capabilities |
| `TargetId` | **`wrela.target.v1`** | — | Canonical JSON/TLV: `(schema_version=1, target_arch, isa_profile, artifact_format, guest_abi_version, memory_mode, layout_profile, layout_limits, required_engine_features, observation_model_version, cost_model_version)` | Host discovery order, marketing names, file extensions |
| `ExecutionPlanId` | **`wrela.exec_plan.v1`** | — | Canonical JSON/TLV: `(schema_version=1, plan_kind ∈ {"serial_v1", "parallel_split_join_v1", "partitioned_owners_v1"}, target_id, memory_mode, component_receipt_ids, region_layout_id, partition_merge_rule_id, min_workers, max_workers, max_retries, aggregate_resource_limits, observation_policy_id)`. `serial_v1` has empty `component_receipt_ids` (no self-reference); composite plans form an acyclic DAG. | Ephemeral host addresses, actual worker count at runtime, archive rankings |
| `MemoryMode` | Closed enum: **`private_v1`**, **`shared_regions_v1`** | — | Bound inside `TargetId`, `ExecutionPlanId`, `ReceiptBody` v4, and `DeployId` constraints | Implicit runtime upgrade |
| `ReceiptBody` | **`schema_version = 4`** | `schema_version = 2`, `schema_version = 3` (RV64) | All v3 fields + `target_id`, `target_arch`, `isa_profile`, `mem_profile`, `memory_mode`, `exec_plan_id`, `abi_schema_id`, `artifact_format`, `artifact_bytes_len`, `provenance_prooflib_digests`, `evidence_scope`, `elab_witness_digest` | Later archive rankings or library head changes |
| `InstallRecord` | **`schema_version = 3`** | `schema_version = 2` | All v2 fields + `target_id`, `deploy_id`, `exec_plan_id`, `memory_mode`, `activation_scope_key` (enabling compatibility-scoped candidate indexing per `BehaviorId`, preserving `prev_record_digest` lineage, rollback, and orphan checks) | Caller-supplied unverified target strings |
| `ElaborationWitness` | **`wrela.elab_witness.v1`** | — | Authored source bytes, resolved import lock, instantiation args, linear rule derivation trace, emitted canonical source bytes & TLV digests | Untrusted frontend AST hashes as premises |

**Candidate Activation Policy:** Filter all verified receipts for a `BehaviorId` by **every** deployment, target, ISA-profile, memory-mode, worker-range, ABI, and host-capability constraint **before** Pareto ranking. Host probes may reject incompatible candidates, never upgrade a receipt. Fail closed if no compatible receipt exists.

### 3.3 Structural Input Caps

| Cap Name | Frozen Value | Scope & Enforcement |
|---|---|---|
| `MAX_AST_DEPTH` | `64` | Maximum syntactic expression/type/statement nesting depth (Tier 2A + Tier 0A `lex_roundtrip.rs`). |
| `MAX_IDENT_LEN` | `128` bytes | ASCII `[A-Za-z_][A-Za-z0-9_]*` identifier ceiling. |
| `MAX_GENERIC_DEPTH` | `16` | Maximum nested generic/template instantiation depth (rejects circular/runaway templates). |
| `MAX_GENERIC_INSTANTIATIONS` | `256` | Maximum distinct generic instantiations per compilation unit. |
| `MAX_CANONICAL_SOURCE_BYTES` | `1_048_576` B (1 MiB) | Maximum canonical `.wrela` byte length accepted by Tier 0A. |
| `MAX_EXPANSION_RATIO` | `64x` (floor `4_096` tokens) | Maximum expanded-to-authored token ratio enforced in `PX-14`/`PX-15`. |
| `MAX_TLV_BYTES` | `1_048_576` B (1 MiB) | Maximum canonical behavior or deploy TLV size. |
| `MAX_MAP_CAP_COMPACT` | `256` entries | Removes legacy 4-slot global limit on `rv64_compact_v1` (legacy 4-slot fixtures remain valid). |
| `MAX_MAP_CAP_STANDARD` | `4_096` entries | Maximum map capacity under `standard_16m_v1`. |
| `MAX_MAP_CAP_BULK` | `65_536` entries | Maximum map capacity under `bulk_64m_v1` (supports `PX-31` 256× scaling gate). |
| `MAX_TREE_DEPTH` | `32` | Maximum bounded recursive `enum` depth. |
| `MAX_TREE_NODES_STANDARD` / `_BULK` | `4_096` / `65_536` | Maximum node count for bounded recursive `enum` values. |
| `MAX_COMPOSE_HOPS` | `16` | Maximum synchronous `compose` routing depth. |
| `MAX_EFFECTS_PER_STEP` | `64` | Maximum outbound `EffectRecord`s per single transition. |
| `FRAME_RV64_COMPACT_V1` | `64 KiB` RAM, `4_080 B` (`1_020` words) code | Preserved legacy RV64 flat-memory compatibility profile (`IN_BASE` 16 KiB, `OUT_BASE` 8 KiB = `1_024` words). |
| `FRAME_STANDARD_16M_V1` | `16 MiB` RAM (`256` Wasm pages), `256 KiB` max code | Standard Wave 2/3 profile; supports `>= 1 MiB` byte frames and `1024/1024` RLE. |
| `FRAME_BULK_64M_V1` | `64 MiB` RAM (`1_024` Wasm pages), `1 MiB` max code | Bulk Wave 3 profile; supports 65,536-entry maps and large streams. |
| `FRAME_SHARED_REGIONS_L3_V1` | `75 MiB` shared RAM (`1_200` Wasm pages, `initial == maximum == 1200`) | Frozen Level 3 profile hosting 8 MiB catalog `I` + 64 MiB output `O` + disjoint per-worker scratch `S_i`. |
| `PRE_PROOF_BUDGET_GATE` | Code `<= 50%` layout ceiling; Lean `.export` delta `<= 20 MiB`/module | Mandatory pre-proof scalability check before writing Lean proof lines. |

### 3.4 Tier 0A Rust Canonical Round-Trip Checker Contract

- **Location & Trust Boundary:** `tcb/wrela-admit/src/lex_roundtrip.rs`, private to the `wrela-admit` binary (`#![forbid(unsafe_code)]`, zero third-party crates, zero `build.rs`), hashed directly into `core_kernel_id`.
- **Canonical-Only Scope (`PX-13`):** Accepts **strictly already-normalized canonical `.wrela` syntax** (`wrela.canon_grammar.v4`) and canonical behavior/deploy TLVs (`wrela.canon_tlv.v4`). Performs **zero** multi-pass sugar stripping, zero parenthesis normalization, zero generic instantiation, and zero sibling-file lookup.
- **Verification Invariant:** Deterministically unprints untrusted Tier 2A TLVs into a canonical token stream and checks exact equality against the authenticated canonical `.wrela` source bytes and pinned `SpecStdlib` import closure, producing `VerifiedSpecDigest` **before** Lean executes.
- **Differential Verification:** Continuously checked against `lean/core/WrelaCore/Grammar.lean` via `lean/ci/WrelaCI/Roundtrip.lean` in `./verify.sh --suite roundtrip` (zero discrepancies permitted).
- **Explicit Source-Authority Labeling:** CLI and JSON outputs MUST distinguish `"canonical_only"` (Tier 0A checked canonical source only; makes no claim about authored templates) from `"authored_certified"` (`PX-15` 6-kernel witness check passed). Silent fallback from authoring mode to canonical-only mode is forbidden.

### 3.5 PX-15 Six-Kernel Lean Witness Checking Contract (Authored Elaboration Derivations)

1. **Division of Trust:** Tier 2A (`tooling/wrela-spec`) performs authoring elaboration and emits an explicit, linearly checkable `ElaborationWitness` (`wrela.elab_witness.v1`). Generic elaboration is **never** added to Tier 0A Rust and **never** compiled to an RV64IM bootstrap binary.
2. **Six-Kernel Checked Premise Binding:** `Challenge.lean` binds exact byte arrays/digests for:
   `(authored_source_bytes, resolved_import_lock, instantiation_args, canonical_source_bytes, behavior_tlv_bytes, deploy_tlv_bytes)`.
   The Lean witness checker in `WrelaCore` verifies linearly directly from `authored_source_bytes` and **never** takes a Tier 2A AST or frontend-computed hash as a premise.
3. **Linearly Checked Derivation Steps:**
   - Surface lexical & syntactic derivation from `authored_source_bytes`.
   - Exact import resolution against `resolved_import_lock` and verified `SpecStdlibManifest` semantic digests.
   - Hygienic alpha-conversion (capture-free substitution), acyclicity, and structural cap compliance (`MAX_GENERIC_DEPTH`, `MAX_GENERIC_INSTANTIATIONS`, `MAX_EXPANSION_RATIO`).
   - Rule-by-rule expansion covering **all** behavior clauses AND **all** `deploy` clauses (generics, const params, refinements, dependent bounds, views, comprehensions, grouping, `best`/approximation, frames, conservation, monotonicity, assumptions).
   - Byte-for-byte match of emitted canonical output with `canonical_source_bytes` (bound to the TLVs by Tier 0A `lex_roundtrip.rs`).
4. **Structural vs Semantic Separation:** Structural derivation witnesses prove syntactic/scoping correspondence; semantic preservation lemmas for derived operators (e.g., `Set`, `Fixed`, comprehensions, views) are proved Lean theorems in `WrelaCore`.
5. **Mandatory Adversarial Negatives:** Internally consistent mutated `(canonical_source_bytes, TLV)` altering an authored comparison, tie policy, bound, assumption, ownership balance, import pin, or deploy budget while keeping original `authored_source_bytes`; omitted witness; unsupported surface construct. All MUST be rejected at 6-kernel admission.

### 3.6 Refinement Spine

```text
behavioral contract <- abstract algorithm <- concrete representation & incremental updates
                    <- structured WrelaIR <- target program <- loaded artifact & external ABI
```

Decomposition is optional (direct proofs remain valid); the final 6-kernel admission gate checks the exact concrete artifact theorem either way. Mandatory simulation obligations:
- **Initialization & Simulation:** Abstraction relation holds initially and is preserved for **every** admitted input; zero input narrowing, zero over-rejection, zero extra effects, zero fabricated rejections.
- **Hiding & Composition:** Reflexive/transitive simulation composition with compatible framing; internal stuttering cannot mask divergence.
- **Progress & Recovery:** Well-founded progress measure or explicit fairness premise; crash cuts, bounded recovery, acknowledged durability, and preservation of pending temporal obligations.
- **Hyperproperties:** Paired-run simulation under approved projections preserving termination, control, touched memory ranges/lanes, variable-latency operands, and declared costs (never literal cross-ISA PC equality; never inferred from single-run functional simulation).
- **Probability & Cost:** Pushforward/coupling distribution equivalence (identical support insufficient); additive/monotone target-specific cost upper bounds including guards, framing, conversion, and scratch.

---

## 4. Contract D — TargetMachine, Wasm Profiles, Incremental State, Multicore, and Level 3

### 4.1 Six Law-Carrying Machine Interfaces (`TargetMachine`)

`WrelaCore.TargetMachine` factors target semantics into six law-carrying interfaces assembled from a **single** execution semantics with derived views (never divergent evaluators):

| Interface | Mandatory Proved Laws & Receipt Binding |
|---|---|
| `MachineSemantics` | Distinguishes `Halt`, `Reject`, `Fault`, `Timeout`, `Diverge`. Proved step composition, determinism under fixed exogenous inputs, halt consistency, and progress. |
| `ProgramEncoding` | Exact raw byte validation, profile membership, and loader image construction. Proved canonical encode/decode round trip, validation-execution correspondence, and entry-point consistency. Rejects trailing/unsupported bytes. |
| `MemoryLayout` | Bounds code, RAM, stack, scratch, input, output, effects, entropy, and secret regions. Proved pairwise non-overlap, alignment, checked size arithmetic, and profile-derived limits (no global hardcoded constants). |
| `ExternalABI` | Canonical input, reply, public/secret state, ordered effects, checkpoints, malformed-input rejection, and output lengths. Proved encode/decode laws, framing, limit checks, and exact projection to logical contract. |
| `ObservationModel` | Erasing observations recovers identical ordinary execution. Tracks control flow, actual touched byte ranges/lanes, variable-latency operands, traps, termination, and declared costs. |
| `ResourceModel` | Derives additive, monotone cost vectors from execution with versioned interpretation per target (`CostVec` units are target-scoped, never conflated across RV64 and Wasm). |

**Target-Only Isolation Rule:** Tier 0A introduces one generic, versioned raw-artifact/descriptor binding (`PX-21`). RV64 is instantiated first (`PX-20`) with proved equivalence to existing `TotalCorrect`. All Wasm semantics live strictly in Tier 0B (`lean/targets/WrelaTargets/Isa/Wasm*.lean`) hashed per-receipt into `target_cone_id`. Target-only edits in Tier 0B MUST leave `core_kernel_id` unchanged and trigger zero `WrelaCore` rebuilds.

### 4.2 Wasm Release Profiles (`wasm_int_v1` and `wasm_simd128`)

| Dimension | `wasm_int_v1` (Scalar Baseline, Private ABI) | `wasm_simd128` (Conservative Extension, Private ABI) |
|---|---|---|
| **Module Constraints** | Canonical binary, strict section order & canonical LEB128; **100% import-free** (`imports = []`); fixed bounded non-shared linear memory (`initial == maximum`); bounded call stack; exports strictly `(memory, entry_fn)`; zero start function, WASI, tables, indirect calls, threads, atomics, SIMD, floats, `memory.grow`, or active data segments. | Identical module, stack, control, ABI, and memory rules; adds `v128` value type and strictly bounded integer SIMD instructions below. Excludes floating-point SIMD, relaxed SIMD, shared memory, and atomics. No `v128` crosses the host ABI. |
| **Instruction Subset** | `i32`/`i64` constants, locals, integer arithmetic, comparisons, shifts (`mod 32`/`mod 64`), bitops (`clz`/`ctz`/`popcnt`/`rotl`/`rotr`), conversions (`wrap`/`extend`), loads/stores (unaligned allowed within bounds), structured `block`/`loop`/`if`/`br`/`br_if`/`call`/`select`/`return`/`unreachable`. | Reuses all `wasm_int_v1` ops plus strictly: `v128.load`, `v128.store`, `v128.const`, `v128.and`, `v128.or`, `v128.xor`, `v128.not`, `v128.andnot`, `i32x4.eq`, `i32x4.extract_lane`, `i64x2.{splat, extract_lane, replace_lane, add, sub, mul, shl, shr_u}`. Exact little-endian lane numbering, lane-index validation, shift mod 64, and full 16-byte touched bounds. |
| **Traps & Differential Parity** | 3-engine parity across W3C `wasm 3.0.0`, `wasmtime 52.0.1`, and `node v22.24.0` on exact same `.wasm` bytes: all 8 zero-divisor traps, `INT32_MIN / -1` and `INT64_MIN / -1` traps, non-trapping `INT_MIN % -1 == 0`, exact 1-byte OOB traps. | 3-engine parity across all Contract D SIMD ops, unaligned 16-byte loads/stores, last valid address `size - 16` vs 1-byte OOB `size - 15` trap. Node `v22.24.0` ships SIMD unconditionally (`--no-experimental-wasm-simd` unsupported), so **Tier 0B binary validation + receipt profile check** is mandatory; Wasmtime disables SIMD via `-W simd=n -W relaxed-simd=n` together. |
| **Workloads & Scope** | `search_argmin`, funded `ledger`, `seats` (bitset & sorted set), `bytes_filter`, UTF-8, tree fold, `dbsp_running_sum`, `FinDist`, `sealed_auction`, `rmq_pg_worker`, `lease_timer`. | `dot_u16` (`U16 × U16 -> U64` widened exact non-overflowing sum) and `feature_mask_batch` (ordered `(required[j] & available) == required[j]` prefilter, never final authorization). Wasm-level observation proofs only; JIT timing is an explicit host assumption. |

### 4.3 Isolated Private-Memory Framing Contract (`wasmtime --preload`)

Frozen from `PX-00` Slice 0C feasibility measurements on `wrela-aws-heavy`:
1. **Unchanged Import-Free Application:** The admitted `.wasm` application module has zero imports and runs byte-for-byte identically across W3C `wasm 3.0.0`, `wasmtime 52.0.1`, and `node v22.24.0`.
2. **Fixed Identity-Bound Frame Adapter (`frame_adapter.wasm`):** Separately admitted with its own restricted transport profile and pinned in `RuntimeId`. Imports strictly `wasi_snapshot_preview1.{fd_read, fd_write, proc_exit}` + `app.{memory, handle_frame}` and **re-exports `app.memory` as `(export "memory" (memory 0))`** (satisfying Wasmtime WASI preview1 with zero extra memory copy). Applications may never request this adapter profile.
3. **Mandatory Sandbox & CLI Flags:**
   - `bwrap --unshare-all --cap-drop ALL --new-session --die-with-parent --clearenv --seccomp <fd>` with `fd >= 3` (never `fd = 0`, preserving clean stdin/stdout framed binary transport) and strict x86_64 `seccomp-bpf` blocking network syscalls and writable `openat`.
   - `wasmtime run -C cache=n -C parallel-compilation=n -W threads=n -W shared-memory=n -W multi-memory=n -W memory64=n -S inherit-network=n -S inherit-env=n -S tcp=n -S udp=n -S allow-ip-name-lookup=n --preload app=<app.wasm> <adapter.wasm>` (plus `-W simd=n -W relaxed-simd=n` for `wasm_int_v1`).
4. **Warm-Resident Persistent Worker Pool:** `PX-00` measured cold spawn-per-call at `12.99–17.37 ms` vs warm-resident `wasmtime --preload` at `0.0135 ms` (empty) and `2.1688 ms` (1 MiB, only `+0.4792 ms` pipe framing delta over Node/V8 direct memory). `PX-26` and `PX-30` MUST use warm-resident persistent sandboxed worker processes torn down cleanly on trap, timeout, or generation retirement.

### 4.4 Incremental State, Durability, and Multicore Execution

1. **Incremental State (`PX-30`/`PX-31`):**
   - Canonical logical interchange encoding for cross-target migration/checkpoints; implementation-bound private resident state (never raw memory resume); bounded versioned delta records with proved replay commutation (`abstract(apply_delta(r, d)) == step(abstract(r))`), compaction, and crash recovery.
   - Crash path: verify SHA-256, install chain, `sandboxed == true`, 6/6 kernel quorum, `(core_kernel_id, target_cone_id)`, and `TargetId`/`ExecutionPlanId` before launch; `fsync` + dir-`fsync` on `outbox.wal` and durable state before outbound dispatch; `0600` secret isolation.
2. **Multicore Modes (`PX-35`/`PX-36`):**
   - **Mode 1 (Independent requests):** Bounded isolated RV64/Wasm worker pool across host CPUs; request-ID correlation; ordered batch gather; zero shared scratch/entropy/secrets/effects.
   - **Mode 2 (Partitioned keyed owners):** One authoritative owner per disjoint `(state, effect/durability)` partition; epoch fencing; stale-owner drain/rejection on migration; never split atomic multi-key transactions.
   - **Mode 3 (Single-request split/join):** Pure public inputs only; verified `ExecutionPlanId` binding split, worker, and join receipts, coverage/disjointness, deterministic ordered gather, and aggregate work/span/memory bounds.
   - Public controls: `--workers 1|N|auto`, `--memory-mode auto|private|shared_regions_v1`, reporting requested/selected plan, mode, and effective count in JSON.

### 4.5 Level 3 Shared-Regions Contract (`shared_regions_v1`, `PX-37`)

Frozen from `PX-00` Slice 0C feasibility probes:
1. **Execution Choice, Not Language Syntax:** Refines Level 2 private split/join for a single pure public invocation under the identical `BehaviorId`; zero addresses, lanes, locks, or worker counts appear in behavioral `.wrela` source.
2. **Pinned Host Driver & Sandbox:**
   - Pinned `node v22.24.0 --no-liftoff` (direct TurboFan codegen; eliminates V8 Liftoff cross-worker tiering contention measured in `PX-00`), running inside `bubblewrap 0.9.0` + strict x86_64 `seccomp-bpf` returning `SECCOMP_RET_ERRNO_ENOSYS` (`38`) for `io_uring_*` (`425..427`) so libuv falls back cleanly to `epoll` with zero `io_uring` allowlist surface.
   - Host driver code is pinned in `RuntimeId`; user-supplied host scripts are forbidden. V8 JIT, Linux VM/futex, and `bwrap`/`seccomp` are explicit runtime assumptions outside Lean.
3. **Frozen Witness Matrix & Memory Layout:**
   - Matrix: `H = 32` hosts × `J = 2,097,152` catalog rows (`8.00 MiB` frozen catalog `I` + `64.00 MiB` host-major output `O`), `W ∈ {1, 2, 4}`, single `WebAssembly.Memory({ initial: 1200, maximum: 1200, shared: true })` (`75.0 MiB` = `78,643,200 B`).
4. **Allowed Guest Profile (Tier 0B Checked):**
   - Strictly **one** import: `env.memory` (`shared = true`, `initial == maximum == 1200`).
   - Strictly **zero** guest atomics (`0xfe`), zero `memory.atomic.wait`/`notify`, zero `memory.grow` (`0x40`), zero start function, zero active data segments, zero guest thread creation, zero WASI/host callbacks.
   - Private `wasm_int_v1`/`wasm_simd128` profiles retain unconditional rejection of shared-memory imports.
5. **Four Mandatory Lifecycle Invariants & Byte-Level Proof Boundary:**
   - **Prepare & Freeze:** Checked arithmetic on all ranges; bounded zero-initialized backing; populate `I` once and freeze before host release barrier (`Atomics`).
   - **Run:** Tier 0B byte-level noninterference theorem proves every reachable instruction (including stack spills, address arithmetic, vector tails, and all 16 bytes of unaligned SIMD ops) reads only `I ∪ S_i` and writes only exclusive half-open disjoint `O_i ∪ S_i`. Zero peer reads even after a peer finishes; zero secrets/effects/cross-request sharing.
   - **Join & Publish:** Host completion barrier + confirmed writer quiescence -> `publishIfCommitted` validates exact generation, complete worker set, and full coverage before ordered gather. Zero partial publication on trap, timeout, cancellation, or mismatch.
   - **Retire:** Invalidate generation, call `worker.terminate()` and join all workers (quarantine backing if termination uncertain), scrub and zero-verify the entire `75.0 MiB` backing before discard, and start any bounded retry on a fresh generation and fresh backing.

---

## 5. Eight Reference Examples — Exact Acceptance Relations & Forbidden Outcomes

| # | Example | Domain & State | Exact Acceptance & Step Relation | Intentionally Forbidden Outcome (Negative Fixture) |
|---|---|---|---|---|
| 1 | **`seats`** | `Seat = U64 where self < 64`; durable `taken : Set<Seat> = {}`. | `on reserve() -> Result<Seat, Full>`: `free = All<Seat> - taken`, `accept iff free != {}`, `changes only taken`, `result == min(free)`, `taken' == taken ∪ {result}`, `effects == []`. `on release(s : Seat)`: `accept iff s ∈ taken`, `taken' == taken \ {s}`. (Bitset & sorted-set reps prove identical contract.) | Allocating any seat `> min(free)` (wrong tie), over-rejecting when `free != {}`, or leaving `taken` mutated on `Full`. |
| 2 | **`ledger`** (funded, non-tautological) | `Account = U64 where self < accounts`; durable `bal : Map<Account, U64>[accounts]` initialized with nonzero funded balances. | `on transfer(src, dst : Account, amt : U64) -> Result<Unit, TransferErr>`: `accept iff src != dst ∧ amt > 0 ∧ bal[src] >= amt ∧ bal[dst] + amt <= U64_MAX`, `changes only bal[src], bal[dst]`, `bal'[src] == bal[src] - amt`, `bal'[dst] == bal[dst] + amt`, relational **`conserve sum(bal.values)`** over exact `ℤ` (replacing historical tautology `sum(bal) == sum(bal)`). | Transfer that creates/destroys funds (violates `conserve sum`), mutates an unframed third account, wraps `U64` overflow, or accepts self-transfer/insufficient funds. |
| 3 | **`stable filter`** (`bytes_filter`) | Pure: `data : Bytes[1..max]`, `threshold : U8` (`max = 1024` compact; `1 MiB` large frame). | `out == [b for b in data where b >= threshold]`: exact subsequence preserving **both** element order and duplicate multiplicities; `len(out) <= len(data)`; `effects == []`. | Dropping duplicate bytes `>= threshold`, reordering retained bytes, or stub returning empty output when qualifying bytes exist. |
| 4 | **`keyed running sum`** (`dbsp_running_sum`) | Stream: `Key = U64 where self < buckets`; durable logical accepted history + `view total(k) = sum(e.diff for e in accepted where e.key == k)`; input chunk `delta : Seq<DeltaEntry>[1..256]` with checked bounds `|diff| <= max_diff`, `|total| <= max_total`. | Produces exact ordered **per-entry prefix outputs** `[total_after(delta[0..=i], delta[i].key) for i in 0..len(delta)]`, including repeated keys within one chunk; productive on every valid chunk; incremental summary proves `dbsp_group_incremental_eq` and restart view restoration. | Returning only the final deduplicated per-key map (losing intra-chunk prefix order for repeated keys), silent `I64` overflow, or violating stream productivity. |
| 5 | **`cyclic graph`** | Pure: finite `Node = U64 where self < N`, directed edge set `edge(a, b)` (cycles explicitly valid!), weighted nonnegative edges `w(a,b) <= MAX_W`. | `least relation path(a, b) { edge(a,b) or exists m: path(a,m) && edge(m,b) }`; shortest-path objective `best { p : Path where connects(p, src, dst) minimize (cost(p), hops(p)) tie lexicographic }` returning `Option<(Cost, Hops)>` (`None` iff `¬path(src, dst)`). | Diverging or truncating valid cyclic graphs via arbitrary fuel cutoff; negative recursion (`!path`); returning suboptimal cost or wrong `(cost, hops)` tie break; crashing on unreachable `(src, dst)`. |
| 6a | **`RLE` (impossible `1024/512`)** | `specs/algorithms/rle_codec.wrela`: `raw : Bytes[0..1024]`, `encoded : Seq<RleRun>[0..512]`, universal `∀ b, decode(encode(b)) == b`. | **Mathematically impossible:** 513-byte alternating input `[0,1,0,1,...]` requires `513 > 512` runs (pigeonhole), and `512` runs occupy `1 + 2*512 = 1025 > 1024` words in `OUT_BASE`. Must certify source and admit 6-kernel **`SpecImpossible` refutation**. | Claiming binary admission for `1024/512` or silently narrowing input length to `<= 512` to turn the row green. |
| 6b | **`RLE` (exact `511/511`)** | `cas_seed/e2e_proofs/domains/rle_codec_exact.wrela`: `raw : Bytes[0..511]`, `encoded : Seq<RleRun>[0..511]` (`1 + 2*511 = 1023 <= 1024`). | `birel` bijection between `Bytes[0..511]` and canonical non-empty maximal runs (`1 <= run.len <= 255`, adjacent runs distinct byte values, `sum(run.len) <= 511`); total round-trips `decode(encode(b)) == ok b` and `encode(decode(r)) == ok r`; clean `reject` on malformed runs. | Broken inverse (`cheat_rle_bad_inverse`), accepting `run.len == 0`, accepting adjacent identical byte runs, or trapping on malformed encoded input. |
| 6c | **`RLE` (corrected `1024/1024`)** | `standard_16m_v1` large-frame spec: `raw : Bytes[0..1024]`, `encoded : Seq<RleRun>[0..1024]` (or separately named partial `rle_codec_partial_512` with explicit `accept iff canonical_run_count(raw) <= 512`). | Exact `birel` bijection over full `0..1024` raw bytes and `0..1024` canonical runs on `standard_16m_v1` (zero ABI overflow); clean rejection of malformed encoded inputs. | Silently narrowing `raw` below `1024`, accepting non-canonical runs, or omitting run-length/total-length overflow checks. |
| 7 | **`auction`** (`sealed_auction`) | Durable `secret bids : Map<BidderId, U64>[maxCap]`, `closed : Bool = false`. | `on bid(b, amt)`: `accept iff !closed ∧ (b ∈ dom(bids) ∨ size(bids) < maxCap)`, updates `bids[b]`, releases **nothing** (`release = ∅`). `on close() -> Result<BidderId, Empty>`: `accept iff !closed ∧ size(bids) > 0`, sets `closed' = true`, named `release winner_only on close() accepted to public = argmax_tie_smallest_id(bids)`. Termination-sensitive two-run `DeclassifyingNI`. | Releasing any bid or leader during `bid()` or rejected `close()`; secret-dependent branch/memory/cost leak (`cheat_sealed_auction_branch_leak`); leaking secret bytes into telemetry/logs. |
| 8 | **`worker`** (`rmq_pg_worker`) | Durable logical `processed : Set<MsgId>[maxCap]` (keyed by stable `msg_id`, NOT ephemeral `delivery_tag`), `extern port pg_db`, `extern port rmq_broker`. | On `rmq_deliver(tag, msg_id, payload)`: if `msg_id ∉ processed`, emits `pg_begin` -> `pg_upsert_if_absent(msg_id, payload)` -> `pg_commit(tx)` and emits `rmq_ack(tag)` **only after** receiving correlated `pg_commit_result(tx, Committed)` (commit-before-ACK law); duplicate `msg_id ∈ processed` acknowledges idempotently without re-writing DB. External Postgres/RabbitMQ assumptions explicitly surfaced as `[ASSUMED]`. | Premature `rmq_ack` before `pg_commit_result(Committed)`, double logical DB write on duplicate delivery with new `delivery_tag`, or hiding undischarged external assumptions as `[PROVED]`. |

---

## 6. Evidence Categories & Gate Exit Plan (`G0 -> G1 -> G2 -> G3 -> G4`)

### 6.1 Registered Evidence Categories (Non-Substitutable)

| Category | Exact Meaning | Cannot Substitute For |
|---|---|---|
| `proved_6k` | 6/6 paranoid Lean kernels checked the exact constitutional theorem for the exact bytes, behavior, target, and ABI (`{propext, Quot.sound, Classical.choice}` only, `sandboxed == true`). | Live host execution, engine correctness, or performance. |
| `refuted_6k` | 6/6 paranoid Lean kernels checked `SpecImpossible` / `SpecImpossibleExt` refuting the stated specification (`wrela refute`). | Binary admission or `unsupported` (unknown is not refuted). |
| `diff_oracle` | Differential execution parity across independent reference engines (QEMU for RV64; W3C `wasm 3.0.0`, `wasmtime 52.0.1`, `node v22.24.0` for Wasm) on identical bytes. | Formal proof over all inputs (`∀`). |
| `dst_monitor` | Deterministic simulation testing with 3-valued temporal verdicts (`satisfied \| violated \| pending`) + separate `assumption_violated` tracking. | Infinite-horizon mathematical proof (`pending` ≠ `proved_6k`). |
| `live_runtime` | Real sandboxed execution (`bwrap` + `seccomp`), verified `.cas/` install chain, durable WAL/`fsync`, secret `0600` isolation, and crash/swap recovery on `wrela-serve-core`. | Formal proof or cross-host portability claims. |
| `perf_gate` | Measured scaling (`<= 4x` over 256× map size), CPU overlap (`CPU/Wall > 1.0`, distinct CPUs), `1x` shared catalog backing, and `<= 10 GiB` guarded-suite RSS. *(G0-baseline perf comparison waived by operator 2026-12-28.)* | Any functional, semantic, or security obligation. |
| `unsupported` | Explicit pre-admission diagnostic rejecting out-of-scope or unsupported features (e.g., uniform thirds on fair-bit tape, unbounded `Prob(eventually(P))`, Level 4 guest threads/atomics). | Refutation or silent fallback/approximation. |

### 6.2 Gate Exit Plan (`G0` through `G4`)

| Gate | Owning `PX-*` | Specified Inputs | Expected Results | Required Evidence Categories | Suites & Test Plan |
|---|---|---|---|---|---|
| **G0 · Contract Baseline** | `PX-00`, `PX-01` | Post-separation repo (`2dd4871` / `14901a4`), 41 `specs/` + 31 `cas_seed/` fixtures, `px00_wasm_probes.py`, frozen Contracts A–D, 14-category obligation matrix, 8 reference positive/negative fixture sets. | Exact baseline inventory + digest map (`72/72`), 3-engine scalar+SIMD parity (`46/46` + `16/16` + `16/16`), warm `wasmtime --preload` framing (`+0.48 ms` delta on 1 MiB), Level 3 `32×2M` overlap (`3.98x`/`3.96x`, `1x` catalog copy, `5.83 ms` cancel+scrub), frozen specs + JSON matrix + fixture vectors, zero TCB boundary violations, `wrela/` untouched. *(G0-baseline perf comparison waived.)* | `diff_oracle`, `live_runtime`, `perf_gate` *(feasibility only; G0 perf baseline waived)* | `python3 scripts/px00_inventory.py --verify`; `python3 scripts/px00_wasm_probes.py --no-write`; `python3 -m json.tool docs/expansion/px01_obligation_matrix.json`; `python3 scripts/check_tcb_boundaries.py --strict`. |
| **G1 · Meaning on RV64** | `PX-10`..`PX-16` | Legacy & fresh `.cas/` stores, canonical v4 specs + authored generic/view/refinement specs, full 41-spec corpus + mandatory `rle_codec` (`1024/512` & `511/511`), funded `ledger`, 256-entry map, bounded tree, UTF-8, keyed stream, negative elaboration-mutation fixtures. | Crash-safe `stdlib`/`prooflib` split; relational `WrelaCore` semantics + finite LFP + `FinDist` + traces; shrunk Tier 0A `lex_roundtrip.rs` (`wrela.canon_grammar.v4`, 100% parity with `WrelaCore.Grammar`); 6-kernel `PX-15` witness checks rejecting mutated expansion+TLV; `rle_codec` 6k-refuted; all G1 reference specs 6k-admitted on RV64; legacy imperative evaluator & sibling `vocab_*.wrela` retired cleanly. | `proved_6k`, `refuted_6k`, `diff_oracle`, `unsupported` | `--suite core`, `--suite roundtrip`, `--suite core-distilled`, `--suite all` on clean store; crash-cut migration tests; `#print axioms` audit on all touched theorems. |
| **G2 · Portability** | `PX-20`..`PX-27` | `TargetMachine` + RV64 equivalence fixtures, multi-target CAS index (`ReceiptBody` v4, `InstallRecord` v3, `TargetId`, `ExecutionPlanId` serial default), shared untrusted `WrelaIR`, `wasm_int_v1` (200+ generated + edge programs), fixed `frame_adapter.wasm`, 2×2 `seats` matrix (`{RV64, Wasm} × {bitset, sorted_set}`) + funded `ledger` + `search_argmin` + effectful pending-work fixture. | Unchanged `BehaviorId` & shared algorithm proof digests across RV64 and Wasm; 0 unexplained mismatches across 3 Wasm engines; Tier 0B Wasm edits keep `core_kernel_id` unchanged; 2-way cross-target checkpoint export/swap/import/restart in both directions; `wrela dst --cluster --require-verified-binary` >= 1,000 ticks/target + mixed replacement. | `proved_6k`, `diff_oracle`, `dst_monitor`, `live_runtime` | `--suite ir`, `--suite wasm`, `--suite portability`, `--suite runtime`, `--suite cluster`, `--suite all`; negative adapter/import/profile/tie/frame rejections. |
| **G3 · Scale, Time, SIMD, Multicore & Level 3** | `PX-30`..`PX-37` | Resident keyed state + delta WAL; `standard_16m_v1` / `bulk_64m_v1` profiles (`1 MiB` byte frame, `1024/1024` RLE, maps of `256` / `4,096` / `65,536` keys × 1,000 updates); clock/epoch fault traces; broadened program family (`bytes_filter`, UTF-8, tree fold, `dbsp_running_sum`, `FinDist`, `sealed_auction`); `wasm_simd128` (`dot_u16`, `feature_mask_batch`, 200+ SIMD diff progs); 3 multicore modes (`W ∈ {1,2,4}` Wasm, `{1,2}` RV64); Level 3 `shared_regions_v1` (`H=32 × J=2,097,152`, `W ∈ {1,2,4}`). | Delta replay/compaction/crash equivalence; **Scaling gate:** `<= 4x` p95 crossing & delta bytes across 256× map growth + no full scan/copy; clock regression rejection & 3-valued DST verdicts; 3-engine SIMD parity + live vector hot-path; **Parallelism gate:** real multi-CPU overlap (`CPU/Wall > 1.0`, distinct CPUs) across all 3 modes; **Shared-input gate:** 1 backing identity, `1x` catalog copy (`8 MiB`), overlap at `W ∈ {2,4}`, forced cancel + `publishIfCommitted` rejection + `75 MiB` scrub; all byte-level negative cheats rejected. | `proved_6k`, `refuted_6k`, `diff_oracle`, `dst_monitor`, `live_runtime`, `perf_gate`, `unsupported` | `--suite scale`, `--suite time`, `--suite wasm-simd`, `--suite multicore`, `--suite shared-regions`, `--suite all`; 10 GiB guarded peak-RSS ceiling enforced. |
| **G4 · Production Handoff** | `PX-40`..`PX-42` | Idempotent `rmq_pg_worker` on RV64 & Wasm; temporal `lease_timer` on RV64 & Wasm; clean checkout + clean `.cas/` store; legacy store migration repeat; target-only isolation repeat; two-way replacement repeat; Hub handoff manifest. | Commit-before-ACK & zero premature ACK under crash/duplicate/target-swap; lease safety without tick-progress assumptions + 1,000-tick clock-fault DST; every suite registered in `--suite all` passing cleanly from scratch; `wrela_intent_solver.py --self-test` green; published support, evidence, migration, and Hub handoff manifests with explicit unsupported/deferred items. | `proved_6k`, `refuted_6k`, `diff_oracle`, `dst_monitor`, `live_runtime`, `perf_gate`, `unsupported` | Clean `./verify.sh --suite all --jobs auto` under `scripts/run_guarded.sh`; `lake build WrelaCore WrelaTargets WrelaCI rv64_diff_runner wasm_diff_runner`; `check_tcb_boundaries.py --strict --self-test`; `.audit/production-expansion.tsv` updated. |
